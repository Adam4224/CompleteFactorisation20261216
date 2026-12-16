module
public import GenusStarkZeroCopies
public import GenusStarkSlope
public import GenusStarkCompletionGerm
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section

/-! Astra 6.2. Simplicity of real Dedekind zeros in Stark's rectangle,
and transport from the quartic threshold to its absolute compositum. -/
namespace GenusStarkActualSimplicity

open RiemannJensen NumberField NumberField.InfinitePlace

theorem log_discriminant (K : Type) [Field K] [NumberField K]
    (degree : 4 ≤ Module.finrank ℚ K) : 2 < Real.log (dedekindDiscriminantAbs K) := by
  have h := NumberField.abs_discr_ge (K := K) (by omega : 1 < Module.finrank ℚ K)
  have piBound : (9/4 : ℝ) ≤ 3*Real.pi/4 := by linarith [Real.pi_gt_three]
  have base : (1 : ℝ) ≤ 3*Real.pi/4 := (by norm_num : (1 : ℝ) ≤ 9/4).trans piBound
  have hp := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/4) piBound 4).trans
    (pow_le_pow_right₀ base degree)
  have low : (9 : ℝ) < dedekindDiscriminantAbs K := by
    change (9 : ℝ) < |(NumberField.discr K : ℝ)|
    exact (by norm_num : (9 : ℝ) < (4/9)*(9/4)^4).trans_le
      ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans (by simpa only [Int.cast_abs] using h))
  have e1 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have e2 : Real.exp 2 < (9 : ℝ) := by
    rw [show (2 : ℝ)=1+1 by norm_num, Real.exp_add]
    nlinarith only [e1, Real.exp_pos 1]
  exact (Real.lt_log_iff_exp_lt (by linarith only [low])).2 (e2.trans low)

theorem simple (K : Type) [Field K] [NumberField K]
    (degree : 4 ≤ Module.finrank ℚ K) (imaginary : nrRealPlaces K = 0)
    {β : ℝ} (lo : 1 - 1/(4*Real.log (dedekindDiscriminantAbs K)) ≤ β) (hi : β < 1)
    (root : analyticDedekindZeta K (β : ℂ) = 0) : deriv (analyticDedekindZeta K) (β : ℂ) ≠ 0 := by
  let d : ℝ := 1/(4*Real.log (dedekindDiscriminantAbs K))
  have large := log_discriminant K degree
  have ln : 0 < Real.log (dedekindDiscriminantAbs K) := by linarith
  have denom : 0 < 4*Real.log (dedekindDiscriminantAbs K) := by positivity
  have dp : 0 < d := one_div_pos.mpr denom
  have ds : d ≤ 1/8 := (div_le_iff₀ denom).mpr (by linarith)
  have half : 1/2 < β := by change 1-d ≤ β at lo; linarith
  have signature := card_add_two_mul_card_eq_rank K
  change nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K at signature
  rw [imaginary, zero_add] at signature
  have complexPlaces : 2 ≤ nrComplexPlaces K := by omega
  have off : (β : ℂ) ≠ 1 := by
    intro h
    exact hi.ne (by simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h)
  apply GenusStarkCompletionGerm.zeta_simple K (by simpa using (show 0 < β by linarith)) off _ root
  exact GenusStarkZeroCopies.simple K dp half lo hi (GenusStarkSlope.budget K imaginary complexPlaces large)

private theorem cast_discriminant (K : Type) [Field K] [NumberField K] :
    ((discr K).natAbs : ℝ) = dedekindDiscriminantAbs K := by
  rw [dedekindDiscriminantAbs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem closure_cutoff (M L : Type) [Field M] [Field L] [NumberField M] [NumberField L]
    (degreeM : 4 ≤ Module.finrank ℚ M) (degreeL : 4 ≤ Module.finrank ℚ L)
    (dvd : (discr L).natAbs ∣ (discr M).natAbs^4) {β : ℝ}
    (lo : 1 - 1/(16*Real.log (dedekindDiscriminantAbs M)) ≤ β) :
    1 - 1/(4*Real.log (dedekindDiscriminantAbs L)) ≤ β := by
  have cap : (discr L).natAbs ≤ (discr M).natAbs^4 :=
    Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr (discr_ne_zero M)) _) dvd
  have rcap : (((discr L).natAbs : ℕ) : ℝ) ≤ (((discr M).natAbs : ℕ) : ℝ)^4 := by exact_mod_cast cap
  rw [cast_discriminant, cast_discriminant] at rcap
  have lp : 0 < dedekindDiscriminantAbs L := dedekindDiscriminantAbs_pos L
  have logCap := Real.log_le_log lp rcap
  rw [Real.log_pow] at logCap
  norm_num only [Nat.cast_ofNat] at logCap
  have llarge := log_discriminant L degreeL
  have mlarge := log_discriminant M degreeM
  have inv : 1/(16*Real.log (dedekindDiscriminantAbs M)) ≤ 1/(4*Real.log (dedekindDiscriminantAbs L)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith only [logCap])
  linarith only [lo, inv]

theorem simple_under_quartic_cutoff (M L : Type) [Field M] [Field L] [NumberField M] [NumberField L]
    (degreeM : 4 ≤ Module.finrank ℚ M) (degreeL : 4 ≤ Module.finrank ℚ L) (imaginary : nrRealPlaces L = 0)
    (dvd : (discr L).natAbs ∣ (discr M).natAbs^4) {β : ℝ}
    (lo : 1 - 1/(16*Real.log (dedekindDiscriminantAbs M)) ≤ β) (hi : β < 1)
    (root : analyticDedekindZeta L (β : ℂ) = 0) : deriv (analyticDedekindZeta L) (β : ℂ) ≠ 0 :=
  simple L degreeL imaginary (closure_cutoff M L degreeM degreeL dvd lo) hi root

end GenusStarkActualSimplicity

#print axioms GenusStarkActualSimplicity.simple_under_quartic_cutoff
