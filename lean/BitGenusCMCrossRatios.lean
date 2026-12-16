module

public import BitGenusCMEvenQuartets

@[expose] public section

/-! Cross ratios of the paired kernel descend to the algebraic closure
of the finite field. The row and column multipliers cancel. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)

open BitGenusThetaSections BitGenusCurveDescent

def pairedRatio (i j x y : A J) :=
  paired D J ord i y / paired D J ord j y / (paired D J ord i x / paired D J ord j x)

include reg in
theorem ratio_step (i j x y : A J) :
    pairedRatio D J ord (F J i) (F J j) (F J x) (F J y) = (pairedRatio D J ord i j x y)^p := by
  obtain ⟨k,hk,h⟩ := paired_F D J ord reg
  obtain ⟨l,hl,u⟩ := h x
  obtain ⟨m,hm,v⟩ := h y
  rw [pairedRatio,u,u,v,v,pairedRatio,div_pow,div_pow,div_pow]
  simp only [mul_assoc,mul_div_mul_left _ _ hl,mul_div_mul_left _ _ hm]
  rw [mul_div_mul_comm (k i),mul_div_mul_comm (k i),
    mul_div_mul_left _ _ (div_ne_zero (hk i) (hk j))]

include reg in
theorem ratio_iter (i j x y : A J) (n : ℕ) :
    pairedRatio D J ord ((F J)^[n] i) ((F J)^[n] j) ((F J)^[n] x) ((F J)^[n] y) =
      (pairedRatio D J ord i j x y)^(p^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ratio_step D J ord reg,ih,pow_succ,pow_mul]

omit [Fact p.Prime] in
theorem common_period (i j : A J) : ∃ n : ℕ, 0 < n ∧ (F J)^[n] i = i ∧ (F J)^[n] j = j := by
  obtain ⟨m,hm,u⟩ := i.property
  obtain ⟨n,hn,v⟩ := j.property
  refine ⟨m*n,Nat.mul_pos hm hn,Subtype.ext ?_,Subtype.ext ?_⟩
  · rw [iterate_val]; exact multiple _ u _
  · rw [iterate_val,mul_comm]; exact multiple _ v _

include reg in
theorem cross_ratios (i j x y : A J) :
    ∃ z, residueEmbedding D z = pairedRatio D J ord i j x y := by
  obtain ⟨m,hm,hi,hj⟩ := common_period J i j
  obtain ⟨n,hn,hx,hy⟩ := common_period J x y
  have e := ratio_iter D J ord reg i j x y (m*n)
  rw [Function.iterate_mul,Function.iterate_fixed hi,Function.iterate_fixed hj,
    ← Function.iterate_mul,mul_comm m n,Function.iterate_mul,
    Function.iterate_fixed hx,Function.iterate_fixed hy] at e
  obtain ⟨(_|z),hz⟩ := field_preimage (residueEmbedding D) (Nat.mul_pos hn hm)
    (some (pairedRatio D J ord i j x y)) (congrArg some e.symm)
  · contradiction
  · exact ⟨z,Option.some.inj hz⟩

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.cross_ratios
