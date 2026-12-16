module

public import LPPActualConductorSharp
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Astra 6.2. An elementary bound for the actual conductor unit
fraction that uses only the number of distinct conductor primes. -/

set_option linter.hashCommand false
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 250

noncomputable section
namespace ProbeTowerCoarseConductor
open Finset LPPActualConductorSharp LPPActualConductor LPPActualClassNumber
open LPPWeilBox LPPWeilFieldModel LPPActualIndexData LPPIntegralTrace LPPTraceField LPPConductorRankTwo
open LPPPrintedFibres LPPLogConstants
open LPPActualPicard LPPCMMajorOrder LPPConductorIndices
open scoped Polynomial BigOperators Classical

private theorem telescoping (k : ℕ) :
    (∏ i ∈ range k, ((i : ℝ)+1)/((i : ℝ)+2)) = 1/((k : ℝ)+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_add, Nat.cast_one]
    have kp : (k : ℝ)+1 ≠ 0 := by positivity
    have kq : (k : ℝ)+2 ≠ 0 := by positivity
    field_simp [kp, kq]
    ring

theorem factor_count_bound (P : Finset ℕ) (hp : ∀ q ∈ P, q.Prime) :
    1/((P.card : ℝ)+1) ≤ ∏ q ∈ P, (1-1/(q:ℝ)) := by
  let E := P.orderIsoOfFin rfl
  have rank (i : ℕ) (hi : i < P.card) : i+2 ≤ (E ⟨i,hi⟩ : ℕ) := by
    induction i with
    | zero =>
      exact (hp _ (E ⟨0,hi⟩).property).two_le
    | succ i ih =>
      have hi' : i < P.card := by omega
      have less : (E ⟨i,hi'⟩ : ℕ) < (E ⟨i+1,hi⟩ : ℕ) := by
        have hx : (⟨i,hi'⟩ : Fin P.card) < ⟨i+1,hi⟩ := Nat.lt_succ_self i
        exact E.strictMono hx
      have fit := ih hi'
      omega
  rw [← telescoping P.card, ← Fin.prod_univ_eq_prod_range]
  have hr : (∏ i : Fin P.card, (1-1/((E i : ℕ):ℝ))) =
      ∏ q ∈ P, (1-1/(q:ℝ)) :=
    (Equiv.prod_comp E.toEquiv (fun q : P => (1:ℝ)-1/((q:ℕ):ℝ))).trans
      (Finset.prod_coe_sort P (fun q : ℕ => (1:ℝ)-1/(q:ℝ)))
  rw [← hr]
  apply Finset.prod_le_prod₀
  · intro i _
    positivity
  · intro i _
    have h : ((i : ℕ) : ℝ)+2 ≤ ((E i : ℕ):ℝ) := by exact_mod_cast rank i.val i.isLt
    have positive : 0<((i : ℕ) : ℝ)+2 := by positivity
    have comp := sub_le_sub_left (one_div_le_one_div_of_le positive h) (1:ℝ)
    have eq : (((i : ℕ) : ℝ)+1)/(((i : ℕ) : ℝ)+2) =
      1-1/(((i : ℕ) : ℝ)+2) := by field_simp; ring
    exact eq.trans_le comp

theorem factor_count_log (P : Finset ℕ) (hp : ∀ q ∈ P, q.Prime) :
    (P.card : ℝ)*Real.log 2 ≤ Real.log ((∏ q ∈ P,q : ℕ):ℝ) := by
  have pow : 2^P.card ≤ ∏ q ∈ P,q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q h => (hp q h).two_le)
  have cast : (2:ℝ)^P.card ≤ ((∏ q ∈ P,q : ℕ):ℝ) := by exact_mod_cast pow
  have h := Real.log_le_log (by positivity : 0<(2:ℝ)^P.card) cast
  rwa [Real.log_pow] at h

theorem actual_fraction_by_count (finite : FiniteRingInput) {p : ℕ} {a b : ℤ} (R : Regular p a b) :
    (1/(((fullIndex R).primeFactors.card : ℝ)+1))^2 ≤ actualFraction R := by
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  have H := finite p a b R (two_generators R)
  rw [units_normalize R, fullIndex_eq R] at H
  have pos : 0< indexRatio R := by
    unfold indexRatio
    exact div_pos (Nat.cast_pos.mpr (fullIndex_pos R)) (Nat.cast_pos.mpr (realIndex_pos a b R.regular))
  have hb := (mul_le_mul_iff_right₀ pos).mp H
  have hh := factor_count_bound (fullIndex R).primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans hb

private theorem ceiling_le_sq {q : ℝ} (large : 8100≤q) : conductorCeiling q ≤ q^2 := by
  have nonneg : 0≤q := by linarith
  have sq : Real.sqrt (q/3) ≤ q/32 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right large nonneg, nonneg]
  calc
    _ ≤ 32*(q/3)*(q/32) := mul_le_mul_of_nonneg_left sq (by positivity)
    _ = q^2/3 := by ring
    _ ≤ q^2 := by nlinarith only [sq_nonneg q]

theorem actual_fraction_by_log (finite : FiniteRingInput) {p : ℕ} {a b : ℤ} (R : Regular p a b) :
    1/(25*(Real.log (p:ℝ))^2) ≤ actualFraction R := by
  let D := actual R
  let k := (fullIndex R).primeFactors.card
  have large : (8100:ℝ)≤p := by exact_mod_cast R.large
  have logp : 1≤Real.log (p:ℝ) := (by norm_num : (1:ℝ)≤89/10).trans (logCutoff large).le
  have bound : (k:ℝ)*Real.log 2 ≤ Real.log (D.radical:ℝ) :=
    factor_count_log (fullIndex R).primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
  have radpos : 0<(D.radical:ℝ) := by
    apply Nat.cast_pos.mpr
    exact Finset.prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
  have logUpper : Real.log (D.radical:ℝ) ≤ 2*Real.log (p:ℝ) := by
    have h := Real.log_le_log radpos (D.radical_le.trans (ceiling_le_sq large))
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have logtwo : (1/2:ℝ)≤Real.log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  have half := (mul_le_mul_of_nonneg_left logtwo (Nat.cast_nonneg k)).trans (bound.trans logUpper)
  have hk : (k:ℝ)+1≤5*Real.log (p:ℝ) := by linarith only [half,logp]
  have inv := one_div_le_one_div_of_le (by positivity : 0<(k:ℝ)+1) hk
  have square := pow_le_pow_left₀ (by positivity) inv 2
  rw [one_div_pow, mul_pow, show (5:ℝ)^2=25 by norm_num] at square
  exact square.trans (actual_fraction_by_count finite R)

end ProbeTowerCoarseConductor

#print axioms ProbeTowerCoarseConductor.actual_fraction_by_log
