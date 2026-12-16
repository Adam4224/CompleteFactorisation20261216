module

public import BitTapePickScalar

@[expose] public section

/-! Insert the retained start value after each pair of scalar words.
Only one reversed prefix is stored, independently of the number
of records, and every rewind is included in the price. -/
namespace BitTape.Pick.Pairing
open ScaleRun (maskRow)
open Tickets (plain plain_cons plain_len)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000
variable {X : Type}
abbrev L := List Cell

def insert (a : X) : List X → List X
  | [] => []
  | [x] => [x]
  | x::y::xs => x::y::a::insert a xs

theorem length (a : X) : ∀ xs : List X, (insert a xs).length ≤ 2*xs.length
  | [] => by simp [insert]
  | [_] => by simp [insert]
  | x::y::xs => by
    have h := length a xs
    simp only [insert,List.length_cons]
    omega

theorem mapped (a : X) {Y : Type} (f : X → Y) :
    ∀ xs : List X, (insert a xs).map f=insert (f a) (xs.map f)
  | [] => rfl
  | [_] => rfl
  | x::y::xs => by simp only [insert,List.map_cons,mapped a f xs]

theorem prod [CommMonoid X] (a : X) :
    ∀ xs : List X, (insert a xs).prod=a^(xs.length/2)*xs.prod
  | [] => by simp [insert]
  | [_] => by simp [insert]
  | x::y::xs => by
    simp only [insert,List.prod_cons,List.length_cons,prod a xs]
    rw [show (xs.length+1+1)/2=xs.length/2+1 by omega,pow_succ]
    ac_rfl

inductive Stack where
  | src | base | save | tmp
  deriving DecidableEq
instance : Fintype Stack := ⟨{.src,.base,.save,.tmp},by intro i;cases i <;> simp⟩

inductive PC where
  | take (second : Bool) | copy | back | rewind | done
  deriving DecidableEq
instance : Fintype PC :=
  ⟨{.take false,.take true,.copy,.back,.rewind,.done},by
    intro i
    cases i with
    | take b => cases b <;> simp
    | _ => simp⟩

def bank {Y : Type} (s a z t : Y) : Stack → Y
  | .src => s
  | .base => a
  | .save => z
  | .tmp => t

def idle : Stack → Cmd Cell := fun _=>.stay
def next (b : Bool) : PC := if b then .copy else .take true
def rule : Rule Stack Cell PC
  | .take b,h =>
    match h .src with
    | some .last => (next b,bank .pop .stay (.push .last) .stay)
    | some c => (.take b,bank .pop .stay (.push c) .stay)
    | none => (.rewind,idle)
  | .copy,h =>
    match h .base with
    | some c => (.copy,bank .stay .pop (.push c) (.push c))
    | none => (.back,bank .stay .stay (.push .last) .stay)
  | .back,h =>
    match h .tmp with
    | some c => (.back,bank .stay (.push c) .stay .pop)
    | none => (.take false,idle)
  | .rewind,h =>
    match h .save with
    | some c => (.rewind,bank (.push c) .stay .pop .stay)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem take (b : Bool) (xs : List Bool) (s a z : L) :
    Runs rule (.take b) (bank (maskRow xs++s) a z [])
      (next b) (bank s a ((maskRow xs).reverse++z) []) (xs.length+1) := by
  induction xs generalizing z with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons x xs ih =>
    rw [show maskRow (x::xs)=.bit x::maskRow xs from rfl,List.cons_append,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit x::z))).mono (by omega)

theorem copy (s a z t : L) :
    Runs rule .copy (bank s a z t) .back
      (bank s [] (.last::(a.reverse++z)) (a.reverse++t)) (a.length+1) := by
  induction a generalizing z t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c a ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::z) (c::t))).mono (by omega)

theorem back (s a z t : L) :
    Runs rule .back (bank s a z t) (.take false)
      (bank s (t.reverse++a) z []) (t.length+1) := by
  induction t generalizing a with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::a))).mono (by omega)

theorem rewind (s a z : L) :
    Runs rule .rewind (bank s a z []) .done
      (bank (z.reverse++s) a [] []) (z.length+1) := by
  induction z generalizing s with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c z ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::s))).mono (by omega)

end BitTape.Pick.Pairing
#print axioms BitTape.Pick.Pairing.prod
