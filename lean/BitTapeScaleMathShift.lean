module

public import BitTapeScaleMathColumn

@[expose] public section

/-! Multiplying by the polynomial variable requires only a shift and
one possible cancellation of the leading term. Iterating this operation
generates precisely the basis columns for each fixed scalar. -/
namespace BitTape.ScaleMath
open SparseBitPolynomial SparseScalarCodec SparseBitField SparseSolverField
open SparseRecoveryCodec (Code)
open SparseSequentialBits (prod)
open Polynomial
open scoped Polynomial
variable {k : ℕ}

def timesX (f : Word) (a : Code k) : Code k :=
  toBlock (cancel f k 0 (0::ofBlock a))

private theorem block_take (t : Word) :
    (toBlock (t.take k) : Code k) = toBlock t :=
  funext fun i=>get_take_lt t k i.val i.isLt

theorem timesX_value (s : Seed k) (a : Code k) :
    s.codec (timesX (seedWord s) a) = s.codec a * AdjoinRoot.mk s.f X := by
  let t : Word := 0::ofBlock a
  have room : (value t).degree < ((k+(0+1) : ℕ) : WithBot ℕ) := by
    simpa [t,ofBlock] using value_degree t
  have top : (value (seedWord s)).Monic := by rw [seedWord_value]; exact s.monic
  have degree : (value (seedWord s)).natDegree=k := by rw [seedWord_value]; exact s.exactDegree
  have small : (value (cancel (seedWord s) k 0 t)).degree < (k : WithBot ℕ) :=
    cancel_small top degree 0 room
  have reduce := cancel_quotient (seedWord s) k 0 t
  rw [seedWord_value] at reduce
  change s.codec (toBlock (cancel (seedWord s) k 0 t)) = _
  rw [←block_take, result_value s _ (by simp),value_take small,reduce]
  unfold t
  rw [value,map_zero,zero_add,map_mul,block_value,mul_comm]

theorem unit_value (s : Seed k) (j : Fin k) :
    s.codec (unit j) = (AdjoinRoot.mk s.f X)^j.val := by
  rw [←quotient_fromBits,fromBits,Finset.sum_eq_single j]
  · rw [unit, ite_eq_left rfl, ←C_mul_X_pow_eq_monomial, map_one, one_mul, map_pow]
  · intro i _ ne
    rw [unit,ite_eq_right ne,map_zero]
  · simp

theorem iterated_time_value (s : Seed k) (a : Code k) (n : ℕ) :
    s.codec ((timesX (seedWord s))^[n] a) = s.codec a * (AdjoinRoot.mk s.f X)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',timesX_value,ih,mul_assoc,pow_succ]

theorem iterated_unit (s : Seed k) (a : Code k) (j : Fin k) :
    (timesX (seedWord s))^[j.val] a = prod (seedWord s) a (unit j) := by
  apply s.codec.injective
  rw [iterated_time_value,prod,multiply_correct,unit_value]

end BitTape.ScaleMath
#print axioms BitTape.ScaleMath.iterated_unit
