module

public import BitGenusQuarticEstimates
public import Batteries.Tactic.OpenPrivate
import all BitGenusAnalyticTestValue
import all BitGenusQuarticSlope

@[expose] public section

/-! Astra 6.2. An unconditional slope bound at the quartic zero-test point. -/
noncomputable section
namespace BitGenusQuarticZeroTest

open BitGenusAnalyticTestValue BitGenusAnalyticStarkScalars
open BitGenusQuarticEstimates LPPActualPicard LPPCMMajorOrder
open LPPWeilFieldModel LPPQuarticRealSubfield
open scoped Polynomial
open private logarithmic_derivative deriv_nonpos from BitGenusQuarticSlope
open private log_pi_ge_one from BitGenusAnalyticTestValue

private theorem gamma_le_one {s : ℝ} (hs : 1 < s) (small : s ≤ 3/2) :
    deriv Real.Gamma s / Real.Gamma s ≤ 1 := by
  have pos : 0 < s := zero_lt_one.trans hs
  have gp := Real.Gamma_pos_of_pos pos
  have gd : DifferentiableAt ℝ Real.Gamma s :=
    Real.differentiableAt_Gamma fun n =>
      ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans_lt pos).ne'
  have g := gd.hasDerivAt.log gp.ne'
  have lt2 : s < 2 := small.trans_lt (by norm_num)
  have secant := Real.convexOn_log_Gamma.deriv_le_slope (Set.mem_Ioi.mpr pos)
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) lt2 g.differentiableAt
  change deriv (fun y : ℝ => Real.log (Real.Gamma y)) s ≤
    slope (fun y : ℝ => Real.log (Real.Gamma y)) s 2 at secant
  rw [g.deriv, slope_def_field] at secant
  rw [Real.Gamma_two, Real.log_one, zero_sub] at secant
  have lower : -(Real.log 2)*(s-1) ≤ Real.log (Real.Gamma s) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log gp]
    exact gamma_lower hs.le
  have log2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have prod := mul_le_mul_of_nonneg_right log2 (sub_nonneg.mpr hs.le)
  apply secant.trans
  apply (div_le_iff₀ (sub_pos.mpr lt2)).mpr
  linarith only [lower,prod,small]

private theorem log_two_pi : (3/2:ℝ) ≤ Real.log (2*Real.pi) := by
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_pos.ne']
  have log2 : (2/3:ℝ) ≤ Real.log 2 :=
    (by norm_num : (2/3:ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  linarith only [log2, log_pi_ge_one]

def testPoint (D : ℝ) : ℝ := 1+3*cut D

theorem scalar {D : ℝ} {Z : ℝ → ℝ} (hD : 0 < D) (large : 2 < Real.log D)
    (positive : 0 < Z (testPoint D)) (anti : AntitoneOn Z (Set.Ioi 1))
    (diff : DifferentiableAt ℝ Z (testPoint D)) :
    deriv (fun s => complete D s (Z s)) (testPoint D) / complete D (testPoint D) (Z (testPoint D)) ≤
      11/(24*cut D) := by
  let d := cut D
  let u := testPoint D
  have dl : 0 < Real.log D := by linarith only [large]
  have dp : 0 < d := one_div_pos.mpr (mul_pos (by norm_num) dl)
  have ugt : 1 < u := by
    change 1 < 1 + 3*d
    linarith only [dp]
  have dsmall : d ≤ 1/8 := by
    change 1/(4*Real.log D) ≤ 1/8
    apply (div_le_iff₀ (mul_pos (by norm_num) dl)).mpr
    linarith only [large]
  have usmall : u ≤ 3/2 := by
    change 1+3*d ≤ 3/2
    linarith only [dsmall]
  have hg := gamma_le_one ugt usmall
  have hz := div_nonpos_of_nonpos_of_nonneg (deriv_nonpos ugt anti diff) positive.le
  have hu : (1:ℝ)/u ≤ 1 := (div_le_one (zero_lt_one.trans ugt)).mpr ugt.le
  have delta : u-1=3*d := by change (1+3*d)-1=3*d; ring
  have relation : d*Real.log D=1/4 := by
    change 1/(4*Real.log D)*Real.log D=1/4
    field_simp [dl.ne']
  have bound : (1:ℝ)/(3*d)+Real.log D/2=11/(24*d) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (24:ℝ)≠0) dp.ne')).mpr
    calc
      _ = 8+12*(d*Real.log D) := by field_simp [dp.ne'] <;> ring
      _ = _ := by rw [relation]; norm_num
  change deriv (fun s => complete D s (Z s)) u / complete D u (Z u) ≤ 11/(24*d)
  rw [logarithmic_derivative hD ugt positive diff, delta, ← bound]
  linarith only [hg,hz,hu,log_two_pi]

theorem actual {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
    (R : Regular p a b) :
    deriv (full R) (testPoint (fullDisc R)) / full R (testPoint (fullDisc R)) ≤
      11/(24*cut (fullDisc R)) := by
  let D : ℝ := fullDisc R
  let L := QuarticField p a b
  have hd : 0 < D := (by norm_num : (0:ℝ)<36).trans_le
    (BitGenusQuarticDiscriminant.fullDisc_ge R)
  have large : 2 < Real.log D := BitGenusQuarticDiscriminant.log_fullDisc_gt_two R
  have dl : 0 < Real.log D := by linarith only [large]
  have dpos : 0 < cut D := one_div_pos.mpr (mul_pos (by norm_num) dl)
  have hs : 1 < testPoint D := by unfold testPoint; linarith only [dpos]
  apply scalar hd large _ (BitGenusIdealZeta.antitone L)
    (BitGenusIdealZeta.hasDerivAt_value L hs).differentiableAt
  exact zero_lt_one.trans_le (one_le_ideal_series L _ (BitGenusIdealZeta.summable L hs))

end BitGenusQuarticZeroTest

set_option linter.hashCommand false in
#print axioms BitGenusQuarticZeroTest.actual
