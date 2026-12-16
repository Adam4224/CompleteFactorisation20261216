module

public import BitTapeOrderAddMath

@[expose] public section

/-! A single low-first paired pass computes all signed sum candidates.
The reverse buffers permit high-zero trimming and input restoration. -/
namespace BitTape.Order.Add
open BitXHeap (subDigit)
open BitTape.Rect (addDigit)

inductive Work where
  | xBack | yBack | candidate (c : Choice)
  deriving Fintype, DecidableEq

abbrev Stack := Port ⊕ Work
abbrev Buffers := Choice → List Cell

def x : Stack := .inl .x
def y : Stack := .inl .y
def out : Stack := .inl .out
def xBack : Stack := .inr .xBack
def yBack : Stack := .inr .yBack
def entry (c : Choice) : Stack := .inr (.candidate c)

def mixed (a b c : List Cell) : Buffers
  | .add => a
  | .xy => b
  | .yx => c

def blank : Buffers := fun _ => []

def store (a b o ab bb : List Cell) (m : Buffers) : Store Stack Cell
  | .inl p => bank a b o p
  | .inr .xBack => ab
  | .inr .yBack => bb
  | .inr (.candidate c) => m c

def setup (a b o : List Cell) : Store Stack Cell := store a b o [] [] blank

theorem fill (a b o : List Cell) : setup a b o = Block.fill Work (bank a b o) := by
  funext i
  cases i with
  | inl => rfl
  | inr j => cases j <;> rfl

structure Mode where
  leftNeg : Bool
  rightNeg : Bool
  resultNeg : Bool
  select : Choice
  deriving Fintype, DecidableEq

def mode (a b : Bool) (c : Carry) : Mode :=
  ⟨a,b,chooseSign a b c,choice a b c⟩

inductive PC where
  | start
  | scan (a b : Bool) (c : Carry)
  | restoreX (u : Mode)
  | restoreY (u : Mode)
  | emit (u : Mode) (leading : Bool)
  | clear (u : Mode)
  | publish (u : Mode)
  | done
  deriving Fintype, DecidableEq

def digit : Option Cell → Bool
  | some (.bit b) => b
  | _ => false

def save : Option Cell → Cmd Cell
  | some c => .push c
  | none => .stay

def readBoth (v : View Stack Cell) (a b : Bool) (c : Carry) : Stack → Cmd Cell
  | .inl .x | .inl .y => .pop
  | .inr .xBack => save (v x)
  | .inr .yBack => save (v y)
  | .inr (.candidate .add) => .push (.bit (addDigit a b c.add).1)
  | .inr (.candidate .xy) => .push (.bit (subDigit a b c.xy).1)
  | .inr (.candidate .yx) => .push (.bit (subDigit b a c.yx).1)
  | _ => .stay

def rule : Rule Stack Cell PC
  | .start,v =>
    (.scan (digit (v x)) (digit (v y)) initial,fun i => if i=x ∨ i=y then .pop else .stay)
  | .scan a b c,v =>
    if (v x).isNone && (v y).isNone then
      (.restoreX (mode a b c), fun i => if i=entry .add then .push (.bit c.add) else .stay)
    else
      let p := digit (v x)
      let q := digit (v y)
      (.scan a b (advance p q c),readBoth v p q c)
  | .restoreX u,v =>
    match v xBack with
    | some c => (.restoreX u,fun i => if i=xBack then .pop else if i=x then .push c else .stay)
    | none => (.restoreY u,fun _ => .stay)
  | .restoreY u,v =>
    match v yBack with
    | some c => (.restoreY u,fun i => if i=yBack then .pop else if i=y then .push c else .stay)
    | none => (.emit u true,fun _ => .stay)
  | .emit u leading,v =>
    match v (entry u.select) with
    | some (.bit b) =>
      (.emit u (leading && !b),fun i =>
        if i=entry u.select then .pop
        else if i=out && (!leading || b) then .push (.bit b) else .stay)
    | _ => (.clear u,fun _ => .stay)
  | .clear u,v =>
    if (v (entry .add)).isNone && (v (entry .xy)).isNone && (v (entry .yx)).isNone
      then (.publish u,fun _ => .stay)
    else (.clear u,fun
      | .inr (.candidate _) => .pop
      | _ => .stay)
  | .publish u,v =>
    (.done,fun
      | .inl .x => .push (.bit u.leftNeg)
      | .inl .y => .push (.bit u.rightNeg)
      | .inl .out => .push (.bit (if (v out).isSome then u.resultNeg else false))
      | _ => .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

@[simp] theorem bits_len (s : List Bool) : (bits s).length=s.length := List.length_map _

def after (r : Raw) (m : Buffers) : Buffers := fun c => (bits (pick r c)).reverse ++ m c

end BitTape.Order.Add
