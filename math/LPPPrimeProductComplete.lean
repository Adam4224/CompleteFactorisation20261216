module

public import LPPPrimeProductSmall

@[expose] public section

/-! Astra 6.2. The exact LPP II 5.9 prime-product constant, reducing all
finite conductor prime supports to the two quoted primary estimates. -/
noncomputable section
namespace LPPPrimeProductComplete
open LPPPrimeProduct59 LPPActualConductorSharp
open scoped BigOperators
set_option maxHeartbeats 8200000

theorem all (H : RosserSchoenfeld) (P : Finset ℕ) (hp : ∀p∈P,p.Prime) :
    (1/5:ℝ)≤(value P)^2 := by
  cases P.eq_empty_or_nonempty with
  | inl e =>
    subst P
    have h := LPPPrimeProductSmall.small 0 (by decide)
    have eq : primes 0=∅ := by decide
    rwa [eq] at h
  | inr nonempty =>
    let x := Nat.nth Nat.Prime (P.card-1)
    have bound : (1/5:ℝ)≤(value (primes x))^2 := by
      by_cases h : 79≤x
      · exact large H x h
      · exact LPPPrimeProductSmall.small x (Nat.lt_of_not_ge h)
    have nonneg : 0≤value (primes x) :=
      mul_nonneg (scale_pos _).le (fraction_pos (primes x) (fun _ h=>(Finset.mem_filter.mp h).2)).le
    exact bound.trans (pow_le_pow_left₀ nonneg (prefix_min P nonempty hp) 2)

theorem input (H : RosserSchoenfeld) : PrimeProductInput := by
  intro n _
  let P := n.primeFactors
  have h := all H P (fun _ h=>Nat.prime_of_mem_primeFactors h)
  change (1:ℝ)/(5*(scale P)^2)≤(fraction P)^2
  have z := scale_pos P
  apply (div_le_iff₀ (by positivity : (0:ℝ)<5*(scale P)^2)).mpr
  rw [value,mul_pow] at h
  have b := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤5)
  ring_nf at b ⊢
  exact b

theorem published (stark : LPPActualClassNumber.StarkInput) (finite : FiniteRingInput)
    (rosser : RosserSchoenfeld) (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) : GuardedCantorRecognition.PublishedFibres :=
  LPPActualConductorSharp.published stark finite (input rosser) picard geometry

end LPPPrimeProductComplete

set_option linter.hashCommand false in
#print axioms LPPPrimeProductComplete.input
set_option linter.hashCommand false in
#print axioms LPPPrimeProductComplete.published
