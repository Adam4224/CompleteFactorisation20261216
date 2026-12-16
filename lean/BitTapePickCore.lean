module

public import Mathlib.Data.ZMod.Basic
public import BitTapeScaleRunCore
public import BitTapeCompile

@[expose] public section

/-! Stream an ordered archive and a list of validation bits. Pivot
records have a one-cell tag. Private records first give an absolute
low-first ID. Every record then carries an arbitrary delimited word. -/
namespace BitTape.Pick
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 16384
variable {X : Type}

abbrev L := List Cell
abbrev Answer := Option (List (ℕ × ZMod 2))

def header (W : ℕ) : Option ℕ → L
  | none => [.mark]
  | some i => maskRow (low i W)

def record (W : ℕ) (id : Option ℕ) (body : List Bool) := header W id ++ maskRow body

def incomingID (W i : ℕ) := pack (low i W) [] []

def batch (W : ℕ) (ids : List ℕ) := ids.flatMap (incomingID W)

def emit (W : ℕ) : Option ℕ → L
  | none => []
  | some i => incomingID W i

def archive (W : ℕ) (id : X → Option ℕ) (body : X → List Bool) (xs : List X) :=
  xs.flatMap (fun x => record W (id x) (body x))

def bodies (body : X → List Bool) (xs : List X) := xs.flatMap (fun x=>maskRow (body x))

def tags (rs : List (ℕ × ZMod 2)) := rs.flatMap fun r=>[Cell.bit (decide (r.2=1)),Cell.last]

def chosen (xs : List X) (rs : List (ℕ × ZMod 2)) :=
  (xs.zip rs).filterMap (fun x=>if x.2.2=1 then some x.1 else none)

theorem tags_length (rs : List (ℕ × ZMod 2)) : (tags rs).length=2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [show tags (r::rs)=.bit (decide (r.2=1))::.last::tags rs from rfl,List.length_cons,
      List.length_cons,List.length_cons,ih]
    omega

theorem header_len (W : ℕ) (id : Option ℕ) : (header W id).length ≤ W+1 := by
  cases id <;> simp [header,maskRow,bits,low]

theorem emit_len (W : ℕ) (id : Option ℕ) :
    (emit W id).length ≤ (header W id).length+2 := by
  cases id <;> simp [emit,header,incomingID,pack,maskRow,bits]

theorem chosen_length (xs : List X) (rs : List (ℕ × ZMod 2)) :
    (chosen xs rs).length ≤ xs.length := by
  unfold chosen
  apply (List.length_filterMap_le _ _).trans
  simp

namespace Filter
inductive Stack where
  | tags | data | rows | ids | save | rowRev | idRev
  deriving DecidableEq
instance : Fintype Stack :=
  ⟨{.tags,.data,.rows,.ids,.save,.rowRev,.idRev},by intro i; cases i <;> simp⟩

def bank {α : Type} (a m r i s t u : α) : Stack → α
  | .tags => a
  | .data => m
  | .rows => r
  | .ids => i
  | .save => s
  | .rowRev => t
  | .idRev => u

def setup (a m r i : L) : Store Stack Cell := bank a m r i [] [] []

inductive PC where
  | test | last (b : Bool) | tag (b : Bool) | sep (b : Bool) | finish (b : Bool)
  | body (b : Bool) | clear | restore | rows | ids | done
  deriving DecidableEq, Fintype

def idle : Stack → Cmd Cell := fun _=>.stay
def push (b : Bool) (c : Cell) : Cmd Cell := if b then .push c else .stay

def rule : Rule Stack Cell PC
  | .test,h =>
    match h .tags,h .data with
    | some (.bit b),some _ => (.last b,bank .pop .stay .stay .stay .stay .stay .stay)
    | _,_ => (.clear,idle)
  | .last b,_ => (.tag b,bank .pop .stay .stay .stay .stay .stay .stay)
  | .tag b,h =>
    match h .data with
    | some .mark => (.body b,bank .stay .pop .stay .stay (.push .mark) .stay .stay)
    | some .last => (.sep b,bank .stay .pop .stay .stay (.push .last) .stay (push b .mark))
    | some c => (.tag b,bank .stay .pop .stay .stay (.push c) .stay (push b c))
    | none => (.done,idle)
  | .sep b,_ => (.finish b,bank .stay .stay .stay .stay .stay .stay (push b .sep))
  | .finish b,_ => (.body b,bank .stay .stay .stay .stay .stay .stay (push b .last))
  | .body b,h =>
    match h .data with
    | some .last => (.test,bank .stay .pop .stay .stay (.push .last) (push b .last) .stay)
    | some c => (.body b,bank .stay .pop .stay .stay (.push c) (push b c) .stay)
    | none => (.done,idle)
  | .clear,h =>
    match h .tags with
    | some _ => (.clear,bank .pop .stay .stay .stay .stay .stay .stay)
    | none => (.restore,idle)
  | .restore,h =>
    match h .save with
    | some c => (.restore,bank .stay (.push c) .stay .stay .pop .stay .stay)
    | none => (.rows,idle)
  | .rows,h =>
    match h .rowRev with
    | some c => (.rows,bank .stay .stay (.push c) .stay .stay .pop .stay)
    | none => (.ids,idle)
  | .ids,h =>
    match h .idRev with
    | some c => (.ids,bank .stay .stay .stay (.push c) .stay .stay .pop)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

end Filter
end BitTape.Pick
#print axioms BitTape.Pick.Filter.stopped
