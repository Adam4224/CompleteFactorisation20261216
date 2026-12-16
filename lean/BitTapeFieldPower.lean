module

public import BitTapeFieldMul

@[expose] public section

/-! A uniform inversion schedule for the actual selected field.
Start at x, take k-2 squaring-and-multiplication rounds, then a final
square. The same code handles zero and the field with two elements. -/
namespace BitTape.Field
open SparseSolverField (Seed)
open SparseBitField (seedWord multiply_correct)
open SparseSequentialBits (prod)
open SparseBitPolynomial (Word)
open SparseRecoveryCodec (Code inverseCode codec_inverse)
variable {k : ℕ}

def square (f : Word) (x : Code k) := prod f x x
def powerStep (f : Word) (x y : Code k) := prod f (square f y) x
def invert (f : Word) (x : Code k) := square f ((powerStep f x)^[k-2] x)

theorem powers (s : Seed k) (x : Code k) (n : ℕ) :
    s.codec ((powerStep (seedWord s) x)^[n] x) = s.codec x ^ (2^(n+1)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have exp : 2^(n+1+1)-1 = ((2^(n+1)-1)+(2^(n+1)-1))+1 := by
      rw [pow_succ 2 (n+1)]
      have : 0 < 2^(n+1) := Nat.two_pow_pos _
      omega
    rw [Function.iterate_succ_apply',powerStep,square,prod,prod,multiply_correct,
      multiply_correct,ih,exp,←pow_add,←pow_succ]

theorem invert_eq (s : Seed k) (pos : 0<k) (x : Code k) :
    invert (seedWord s) x = inverseCode (seedWord s) x := by
  apply s.codec.injective
  rw [invert,square,prod,multiply_correct,powers,codec_inverse s pos]
  by_cases z : s.codec x=0
  · have p : 2≤2^(k-2+1) := by
      rw [pow_succ]
      have := Nat.two_pow_pos (k-2)
      omega
    rw [z,zero_pow (by omega),zero_mul,inv_zero]
  have order := FiniteField.pow_card_sub_one_eq_one (s.codec x) z
  rw [Seed.cardinality] at order
  by_cases small : k=1
  · rw [show 2^k-1=1 by rw [small]; decide,pow_one] at order
    simp [order]
  have exp : (2^(k-2+1)-1)+(2^(k-2+1)-1)+1 = 2^k-1 := by
    have l : k=(k-2+1)+1 := by omega
    conv_rhs => rw [l,pow_succ]
    have := Nat.two_pow_pos (k-2+1)
    omega
  apply mul_right_cancel₀ z
  rw [inv_mul_cancel₀ z,←pow_add,←pow_succ,exp,order]

end BitTape.Field
#print axioms BitTape.Field.invert_eq
