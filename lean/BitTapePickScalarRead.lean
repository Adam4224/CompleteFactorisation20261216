module

public import BitTapePickScalarCore
public import BitTapeTickets
public import BitTapeSubcall

@[expose] public section

/-! Peel off and reverse exactly one scalar, discarding its terminator.
The inner loop can thus invoke a bare fixed-width multiplier. -/
namespace BitTape.Pick.Scalar
open ScaleRun (maskRow)
open Tickets (plain plain_cons)
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000
abbrev L := List Cell
abbrev Stack := Port ⊕ Unit

def bank (a b n xs : L) : Store Stack Cell
  | .inl i => setup a b n i
  | .inr _ => xs

def frame (a n xs : L) := bank a [] n xs

namespace Read

inductive I where
  | src | tmp | dst
  deriving DecidableEq
instance : Fintype I := ⟨{.src,.tmp,.dst}, by intro i;cases i <;> simp⟩

inductive Q where
  | take | send | done
  deriving DecidableEq
instance : Fintype Q := ⟨{.take,.send,.done}, by intro i;cases i <;> simp⟩

def triple {X : Type} (a b c : X) : I → X
  | .src => a
  | .tmp => b
  | .dst => c

def rule : Rule I Cell Q
  | .take,h =>
    match h .src with
    | some (.bit b) => (.take,triple .pop (.push (.bit b)) .stay)
    | _ => (.send,triple .pop .stay .stay)
  | .send,h =>
    match h .tmp with
    | some c => (.send,triple .stay .pop (.push c))
    | none => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem take (z : List Bool) (x t : L) :
    Runs rule .take (triple (bits z++ .last::x) t []) .send
      (triple x ((bits z).reverse++t) []) (z.length+1) := by
  induction z generalizing t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons b z ih =>
    simp only [bits,List.map_cons,List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (.bit b::t))).mono (by omega)

theorem send (x t y : L) :
    Runs rule .send (triple x t y) .done (triple x [] (t.reverse++y)) (t.length+1) := by
  induction t generalizing y with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::y))).mono (by omega)

theorem run (w b : ℕ) (x : L) :
    Runs rule .take (triple (maskRow (low b w)++x) [] []) .done (triple x [] (num w b)) (2*w+2) := by
  have h := take (low b w) x []
  rw [List.append_nil] at h
  have g := send x (bits (low b w)).reverse []
  rw [List.reverse_reverse,List.append_nil] at g
  rw [maskRow,List.append_assoc,List.singleton_append]
  exact (h.trans g).mono (by simp [bits,low]; omega)
end Read

def readLink : Link Read.I Stack where
  toSlot
    | .src => some (.inr ())
    | .tmp => none
    | .dst => some (.inl .mult)
  fromSlot
    | .inr _ => some .src
    | .inl .mult => some .dst
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (j|j) i h <;> cases j <;> cases h <;> rfl

def mulLink : Link Port Stack where
  toSlot i := some (.inl i)
  fromSlot
    | .inl i => some i
    | .inr _ => none
  forward := by intro i j h;cases h;rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

def take := readLink.call Read.rule .take .done Read.stopped

def step (mul : Block Port) := take.seq (mulLink.subcall mul)
def program (mul : Block Port) := (step mul).loop (.inr ())

theorem read (w b : ℕ) (a n x : L) :
    take.Exec (frame a n (maskRow (low b w)++x)) (bank a (num w b) n x) (2*w+2) := by
  apply readLink.invoke Read.stopped (Read.run w b x)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

end BitTape.Pick.Scalar
#print axioms BitTape.Pick.Scalar.read
