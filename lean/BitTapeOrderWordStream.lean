module

public import BitTapeOrderWordLoop

@[expose] public section

/-! The public operations have the same three named ports as their scalar
counterparts. The sum updates its second input, leaving any unmatched suffix
of that input entirely in place. Scaling restores both operands. -/
namespace BitTape.Order.Stream
open LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Add (term Port)


def plusLink : Link Stack Port where
  toSlot
    | .a => some .x
    | .b => some .y
    | .x => none
    | .y => none
    | .z => none
    | .s => none
    | .u => none
    | .go => none
  fromSlot
    | .x => some .a
    | .y => some .b
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def scaleLink : Link Stack Port where
  toSlot
    | .a => some .out
    | .b => some .y
    | .x => some .x
    | .y => none
    | .z => none
    | .s => none
    | .u => none
    | .go => none
  fromSlot
    | .out => some .a
    | .y => some .b
    | .x => some .x
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def add (P : Block Port) : Block Port :=
  plusLink.subcall ((guard false).seq (((addPair P).loop .go).seq addEnd))

def scale : Block Port :=
  scaleLink.subcall (((pair Mul.block true).loop .b).seq scaleEnd)

theorem add_exec {P : Block Port} (hp : AddSpec P) (A : ℕ) (p q : Word) :
    (add P).Exec (Add.bank (word p) (word q) [])
      (Add.bank [] (word (addRun A p q).1) [])
      (2*(addRun A p q).2+2*(word p).length+7) := by
  have h := (guard_exec false (word p) (word q) []).seq (add_tail hp A p q []).exec
  apply Block.Exec.mono (plusLink.subrun h (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl))
  simp only [List.length_nil]
  omega

theorem scale_exec (A : ℕ) (x : ℤ) (q : Word) :
    scale.Exec (Add.bank (term x) (word q) [])
      (Add.bank (term x) (word q) (word (scaleRun A x q).1))
      (2*(scaleRun A x q).2+5) := by
  have h := (scale_tail A x q [] []).exec
  apply Block.Exec.mono (scaleLink.subrun h (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e))
  simp

theorem scale_lengths (A : ℕ) (x : ℤ) (q : Word) :
    (word (scaleRun A x q).1).length + (word q).length + 1 ≤ (scaleRun A x q).2 := by
  induction q with
  | nil => simp [scaleRun]
  | cons y q ih =>
    have le := Mul.price_le A x y
    have w := coeff_length (Mul.exec x y)
    have d := mul_base A x y
    simp only [scaleRun,signed_value,word_cons,List.length_append,record_length]
    omega

theorem add_equal_lengths (A : ℕ) (p q : Word) (h : p.length=q.length) :
    (word p).length + (word q).length + 1 ≤ (addRun A p q).2 := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [addRun]
  | cons x p ih =>
    cases q with
    | nil => simp at h
    | cons y q =>
      have d := add_base A x y
      have g := ih q (by simpa using h)
      simp only [addRun,word_cons,List.length_append,record_length]
      omega

end BitTape.Order.Stream
#print axioms BitTape.Order.Stream.add_exec
#print axioms BitTape.Order.Stream.scale_exec
