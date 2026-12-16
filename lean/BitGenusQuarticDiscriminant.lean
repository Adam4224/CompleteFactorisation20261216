module

public import BitGenusRealCMPlaces
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Astra 6.2. Minkowski's discriminant bound for the actual quartic Weil field. -/
noncomputable section
namespace BitGenusQuarticDiscriminant

open NumberField NumberField.InfinitePlace LPPActualPicard LPPWeilFieldModel LPPCMMajorOrder
open LPPTraceField LPPQuarticRealSubfield
open scoped Polynomial

variable {p : ℕ} {a b : ℤ}

private theorem complex_places [Fact (Irreducible (Quartic p a b))]
    [Fact (Irreducible (TracePolynomial a b))] (R : Regular p a b) :
    nrComplexPlaces (QuarticField p a b) = 2 := by
  classical
  let K := QuarticField p a b
  have zeros : nrRealPlaces K = 0 := by
    letI : IsEmpty {w : InfinitePlace K // w.IsReal} :=
      ⟨fun w => (not_isReal_iff_isComplex.mpr (BitGenusRealCMPlaces.quartic_isComplex R w.val))
        w.property⟩
    exact Fintype.card_of_isEmpty
  have h := card_add_two_mul_card_eq_rank K
  change nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ (QuarticField p a b) at h
  rw [finrankQuartic, zeros] at h
  change nrComplexPlaces K = 2
  omega

theorem fullDisc_ge (R : Regular p a b) : (36 : ℝ) ≤ (fullDisc R : ℝ) := by
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  let K := QuarticField p a b
  obtain ⟨x, hx, hbd⟩ := exists_ne_zero_mem_ringOfIntegers_of_norm_le_mul_sqrt_discr K
  have hn : (1 : ℝ) ≤ |Algebra.norm ℚ (x : K)| := by
    rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)
  have hdegree : Module.finrank ℚ K = 4 := finrankQuartic p a b
  have hplaces : nrComplexPlaces K = 2 := complex_places R
  have hpi : (4 : ℝ) / Real.pi ≤ 4/3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have hcoeff : (4 / Real.pi)^2 * (4 : ℕ).factorial / (4 : ℝ)^4 ≤ (1/6 : ℝ) := by
    calc
      _ ≤ ((4/3 : ℝ)^2 * (4 : ℕ).factorial) / (4 : ℝ)^4 := by
        gcongr
      _ = _ := by norm_num [Nat.factorial]
  rw [hplaces, hdegree] at hbd
  have hnorm := (hn.trans hbd).trans
    (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _))
  have hs : (6 : ℝ) ≤ Real.sqrt |discr K| := by linarith only [hnorm]
  have hsq := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 6) (abs_nonneg _)).mp hs
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at hsq
  change (6 : ℝ)^2 ≤ (fullDisc R : ℝ) at hsq
  norm_num at hsq
  exact_mod_cast hsq

theorem log_fullDisc_gt_two (R : Regular p a b) : (2 : ℝ) < Real.log (fullDisc R : ℝ) := by
  have hD := fullDisc_ge R
  have hE : Real.exp 1 < (3 : ℝ) :=
    Real.exp_one_lt_d9.trans (by norm_num)
  have hE2 : Real.exp 2 < (9 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [hE, Real.exp_pos 1]
  apply (Real.lt_log_iff_exp_lt (by linarith only [hD])).mpr
  exact hE2.trans_le ((by norm_num : (9 : ℝ) ≤ 36).trans hD)

end BitGenusQuarticDiscriminant

set_option linter.hashCommand false in
#print axioms BitGenusQuarticDiscriminant.log_fullDisc_gt_two
