module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The conductor sum in Lenstra's weighted Kronecker
class-number formula is at least the conductor. -/
noncomputable section
namespace EllipticKroneckerConductor
open Finset Real
open scoped BigOperators

def orderTerm (χ : ℕ→ℚ) (d : ℕ) : ℚ :=
  d * ∏l ∈ d.primeFactors, (1-χ l*(l:ℚ)⁻¹)

def conductorSum (χ : ℕ→ℚ) (f : ℕ) : ℚ :=
  ∑d ∈ f.divisors,orderTerm χ d

theorem totientBelowOrder (χ : ℕ→ℚ) (bound : ∀l,χ l≤1) (d : ℕ) :
    (d.totient:ℚ)≤orderTerm χ d := by
  rw [Nat.totient_eq_mul_prod_factors,orderTerm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  apply Finset.prod_le_prod₀
  · intro l hl
    have l1 : (1:ℚ)≤l := by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_le
    exact sub_nonneg.mpr (by simpa only [one_div,inv_one] using
      (one_div_le_one_div_of_le (show (0:ℚ)<1 by decide) l1))
  · intro l _hl
    have h := mul_le_mul_of_nonneg_right (bound l) (by positivity : 0≤(l:ℚ)⁻¹)
    rw [one_mul] at h
    exact sub_le_sub_left h _

theorem conductorLower (χ : ℕ→ℚ) (bound : ∀l,χ l≤1) (f : ℕ) :
    (f:ℚ)≤conductorSum χ f := by
  have h : (∑d ∈ f.divisors,(d.totient:ℚ))=(f:ℚ) := by
    exact_mod_cast Nat.sum_totient f
  rw [←h]
  exact sum_le_sum (fun d _=>totientBelowOrder χ bound d)

theorem fullDiscriminantLower {D : ℤ} (D0 : D≤0) {f : ℕ}
    (χ : ℕ→ℚ) (bound : ∀l,χ l≤1) {L H : ℝ} (L0 : 0≤L)
    (formula : H=sqrt (-(D:ℝ))*L/(2*π)*(conductorSum χ f:ℝ)) :
    sqrt (-(D:ℝ)*(f:ℝ)^2)*L/(2*π)≤H := by
  have hd : 0≤ -(D:ℝ) := by exact_mod_cast neg_nonneg.mpr D0
  have h : (f:ℝ)≤(conductorSum χ f:ℝ) := by exact_mod_cast conductorLower χ bound f
  have scale : 0≤sqrt (-(D:ℝ))*L/(2*π) :=
    div_nonneg (mul_nonneg (sqrt_nonneg _) L0) (by positivity)
  rw [formula,Real.sqrt_mul hd,Real.sqrt_sq (Nat.cast_nonneg f : (0:ℝ)≤f)]
  convert mul_le_mul_of_nonneg_left h scale using 1
  ring

end EllipticKroneckerConductor
#print axioms EllipticKroneckerConductor.conductorLower
#print axioms EllipticKroneckerConductor.fullDiscriminantLower
