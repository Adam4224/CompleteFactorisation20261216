module

public import PhysicalUnitCorrection

@[expose] public section

/-! Astra 6.2. All determinant primes enter the unit denominator.
Only primes above the smoothness cutoff can increase the upper ratio. -/
noncomputable section
namespace UnitTailBound
open Finset Real SaddleFormula SmoothSieveTransfer ProgressionSieve
open scoped Classical BigOperators

theorem upper (h y : ℕ) (hp : 0<h) (yp : 0<y) {β : ℝ} (bp : 0<β) (bo : β≤1)
    (size : (h.size:ℝ)/(y:ℝ)≤1/2) :
    signed (smallUnit h y) β ≤ 2*((h.totient:ℝ)/h) := by
  let S := smallUnit h y
  let T := h.primeFactors \ S
  have sub : S⊆h.primeFactors := filter_subset _ _
  have pr (p) (hm : p∈h.primeFactors) := Nat.prime_of_mem_primeFactors hm
  have sp (p) (hm : p∈S) := pr p (sub hm)
  have tp (p) (hm : p∈T) := pr p (mem_sdiff.mp hm).1
  have big (p) (hm : p∈T) : y≤p := by
    obtain ⟨yes,no⟩ := mem_sdiff.mp hm
    by_contra hn
    exact no (mem_filter.mpr ⟨yes,(lt_of_not_ge hn).le⟩)
  have tail_subset : T ⊆ h.primeFactors := sdiff_subset
  have st := (card_le_card tail_subset).trans (TotientLoss.primeCount h hp).le
  have low := (PhysicalUnitCorrection.tailProduct T y yp (β:=1) zero_lt_one tp big).2
  have eq : signed T 1=density T := by simp only [signed,density,Real.rpow_neg_one,one_div]
  rw [eq,Real.rpow_neg_one,←div_eq_mul_inv] at low
  have tail := (low.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr st) (Nat.cast_nonneg _))).trans size
  have localBound : signed S β≤density S := by
    apply prod_le_prod₀ (fun p ph => (SmoothEuler.localPositive (sp p ph) (neg_lt_zero.mpr bp)).le)
    intro p ph
    have e := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤p by exact_mod_cast (sp p ph).one_le)
      (neg_le_neg bo)
    have min : (1:ℝ)/(p:ℝ)≤(p:ℝ)^(-β) := by simpa only [Real.rpow_neg_one,one_div] using e
    exact sub_le_sub_left min 1
  have pos := (PatternFrequency.densityPositive _ sp).le
  have split : density h.primeFactors=density S*density T := by
    have cover : S∪T=h.primeFactors := union_sdiff_of_subset sub
    change (∏p∈h.primeFactors,_)=(∏p∈S,_)*(∏p∈T,_)
    rw [←cover,prod_union disjoint_sdiff]
  rw [PhysicalUnitCorrection.totientDensity hp,split]
  exact localBound.trans (by nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ)≤2*density T by linarith only [tail]) pos])

end UnitTailBound
#print axioms UnitTailBound.upper
