module

public import ProbeTowerWindow

@[expose] public section

/-! Astra 6.2. The downstairs and upstairs logarithmic weights in the
printed quadratic window satisfy the exact splitting identity. -/

set_option linter.hashCommand false
set_option maxHeartbeats 3000000

noncomputable section
namespace ProbeTowerWeight
open Ideal NumberField Finset Polynomial IsDedekindDomain PublicFieldSquares
open ProbeTowerWindow ProbeCanonicalPopulation ProbeExactLOTransfer ProbeActualPrimeSums
open scoped NumberField Classical BigOperators

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
local notation "R" => (𝓞 K)
local notation "B" => (𝓞 L)

theorem log_weight {x : ℕ}
    (degree : Module.finrank K L = 2)
    (u : Kˣ) (τ : L) (τsq : τ^2 = algebraMap K L (u : K))
    (gen : Algebra.adjoin K {τ} = ⊤)
    (S : Set (HeightOneSpectrum R))
    (support : (QuotientGroup.mk u : SquareClass K) ∈ @selmerGroup R _ _ K _ _ _ S 2)
    (nontriv : (QuotientGroup.mk u : SquareClass K) ≠ 1)
    (odd : ∀ P : PrimeWindow K x, (data P).p ≠ 2)
    (outside : ∀ P : PrimeWindow K x, P.val ∉ S) :
    (∑ Q ∈ primeIdeals L x, Real.log (idealNorm Q.val)) =
      2 * ((∑ P ∈ primeIdeals K x, Real.log (idealNorm P.val)) -
        ∑ P ∈ inertPrimes K L x, Real.log (idealNorm P.val)) := by
  let w (P : PrimeWindow K x) := Real.log (idealNorm P.val)
  let v (Q : PrimeWindow L x) := Real.log (idealNorm Q.val)
  let f (P : PrimeWindow K x) := ∑ Q ∈ windowFibre (L:=L) P, v Q
  let prime (P : PrimeWindow K x) := (P.val.asIdeal.map (algebraMap R B)).IsPrime
  let split := (primeIdeals K x).filter (fun P => ¬ prime P)
  have regroup : (∑ P ∈ primeIdeals K x, f P) = ∑ Q ∈ primeIdeals L x, v Q :=
    Finset.sum_fiberwise_of_maps_to (g := restrictWindow (K:=K))
      (fun Q _ => every_prime_ideal (restrictWindow (K:=K) Q)) v
  have localWeight (P : PrimeWindow K x) :
      f P = if P ∈ inertPrimes K L x then 0 else 2 * w P := by
    rcases window_fibre_of_supported P degree u τ τsq gen S support nontriv (odd P) (outside P)
      with ⟨inert, empty⟩ | ⟨splitP, Q, V, hne, pair, normQ, normV⟩
    · simp [f, empty, inert]
    · rw [if_neg splitP]
      change (∑ W ∈ windowFibre (L:=L) P, v W) = 2 * w P
      have notmem : Q ∉ ({V} : Finset (PrimeWindow L x)) := by
        simpa only [Finset.mem_singleton] using hne
      rw [pair, Finset.sum_insert notmem, Finset.sum_singleton]
      have hQ : v Q = w P := congrArg (fun n : ℕ => Real.log (n : ℝ)) normQ
      have hV : v V = w P := congrArg (fun n : ℕ => Real.log (n : ℝ)) normV
      rw [hQ, hV, two_mul]
  have inertZero : ∑ P ∈ inertPrimes K L x, f P = 0 := by
    apply Finset.sum_eq_zero
    intro P hP
    rw [localWeight, if_pos hP]
  have splitWeight : (∑ P ∈ split, f P) = ∑ P ∈ split, 2 * w P := by
    apply Finset.sum_congr rfl
    intro P hP
    have hn : ¬ prime P := (Finset.mem_filter.mp hP).2
    have hn' : P ∉ inertPrimes K L x := fun h => hn (Finset.mem_filter.mp h).2
    rw [localWeight, if_neg hn']
  have fibrePartition : (∑ P ∈ inertPrimes K L x, f P) + (∑ P ∈ split, f P) =
      ∑ P ∈ primeIdeals K x, f P :=
    Finset.sum_filter_add_sum_filter_not (primeIdeals K x) prime f
  rw [inertZero, zero_add, splitWeight, ← Finset.mul_sum] at fibrePartition
  have basePartition : (∑ P ∈ inertPrimes K L x, w P) + (∑ P ∈ split, w P) =
      ∑ P ∈ primeIdeals K x, w P :=
    Finset.sum_filter_add_sum_filter_not (primeIdeals K x) prime w
  have splitBase : (∑ P ∈ split, w P) =
      (∑ P ∈ primeIdeals K x, w P) - ∑ P ∈ inertPrimes K L x, w P := by
    linarith only [basePartition]
  change (∑ Q ∈ primeIdeals L x, v Q) =
    2 * ((∑ P ∈ primeIdeals K x, w P) - ∑ P ∈ inertPrimes K L x, w P)
  rw [← regroup, ← fibrePartition, splitBase]

theorem printed_log_weight {T D : ℕ} (hT : 10 ≤ T)
    (hD : 0 < D) (Db : ProbeClassAllowance.bits (2 * D) ≤ T)
    (degree : Module.finrank K L = 2)
    (u : Kˣ) (τ : L) (τsq : τ^2 = algebraMap K L (u : K))
    (gen : Algebra.adjoin K {τ} = ⊤)
    (support : (QuotientGroup.mk u : SquareClass K) ∈ @selmerGroup R _ _ K _ _ _
      (ProbeMinkowskiAllowance.support (K:=K) D) 2)
    (nontriv : (QuotientGroup.mk u : SquareClass K) ≠ 1) :
    let x := ProbePrintedWindow.xNat T
    (∑ Q ∈ primeIdeals L x, Real.log (idealNorm Q.val)) =
      2 * ((∑ P ∈ primeIdeals K x, Real.log (idealNorm P.val)) -
        ∑ P ∈ inertPrimes K L x, Real.log (idealNorm P.val)) := by
  apply log_weight degree u τ τsq gen _ support nontriv
  · intro P
    have h₂ : ProbeClassAllowance.bits (2 * 2) ≤ T :=
      (by decide : ProbeClassAllowance.bits (2 * 2) ≤ 10).trans hT
    exact ((ProbePrintedWindow.smaller_than_window hT h₂).trans
      (Finset.mem_Ioc.mp P.property.2).1).ne'
  · intro P
    exact ProbePrintedArithmetic.outside_support hD P
      ((ProbePrintedWindow.smaller_than_window hT Db).trans (Finset.mem_Ioc.mp P.property.2).1)

end ProbeTowerWeight

#print axioms ProbeTowerWeight.printed_log_weight
