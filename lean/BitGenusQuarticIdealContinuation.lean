module

public import BitGenusQuarticZeroStripIdeal
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-! Astra 6.2. Identify the entire completion on the complex half-plane
of absolute convergence directly from its agreement with the real ideal series. -/
noncomputable section
namespace BitGenusQuarticIdealContinuation
open Filter BitGenusQuarticZeroStripIdeal BitGenusQuarticZeroStripBoundary
open LPPActualPicard LPPCMMajorOrder LPPWeilFieldModel LPPQuarticRealSubfield LPPActualClassNumber
open BitGenusQuarticEstimates
open scoped NumberField Topology Polynomial

theorem ideal_diff (K : Type*) [Field K] [NumberField K] {z : ℂ} (hz : 1 < z.re) :
    DifferentiableAt ℂ (value K) z := by
  obtain ⟨a, ha, haz⟩ := exists_between hz
  let U := {w : ℂ | a < w.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableWithinAt.differentiableAt _ (op.mem_nhds haz)
  apply Complex.differentiableOn_tsum_of_summable_norm (BitGenusIdealZeta.summable K ha) _ op _ z haz
  · intro I w _
    have n : (Ideal.absNorm I.val : ℂ) ≠ 0 := by
      exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr I.property
    exact (differentiableAt_id.neg.const_cpow (Or.inl (by simpa using n))).differentiableWithinAt
  · intro I w hw
    have one : (1:ℝ) ≤ Ideal.absNorm I.val := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.property)
    change ‖term K w I‖ ≤ _
    rw [term, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le one),
      Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le one (neg_le_neg (show a < w.re from hw).le)

theorem factor_diff {D : ℝ} (hD : 0 < D) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (completionFactor D) z := by
  have dn : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have c : (2:ℂ)*Real.pi ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')
  have g := Complex.differentiableAt_Gamma z (fun m e => by
    rw [e, Complex.neg_re, Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) m])
  have gc : DifferentiableAt ℂ Complex.Gammaℂ z := by
    unfold Complex.Gammaℂ
    exact ((differentiableAt_const (2:ℂ)).mul (differentiableAt_id.neg.const_cpow (Or.inl c))).mul g
  exact (((differentiableAt_id.mul (differentiableAt_id.sub_const _)).div_const _).mul
    ((differentiableAt_id.div_const _).const_cpow (Or.inl dn))).mul (gc.pow 2)

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]

theorem half_plane (R : Regular p a b) {G : ℂ → ℂ} (entire : Differentiable ℂ G)
    (agree : ∀ s : ℝ, 1 < s → G s = BitGenusQuarticCompletionMatch.product R s)
    {z : ℂ} (hz : 1 < z.re) :
    G z = completionFactor (fullDisc R) z * value (QuarticField p a b) z := by
  let U := {w : ℂ | 1 < w.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : (0 : ℝ) < fullDisc R := by
    exact_mod_cast Nat.zero_lt_of_lt (LPPActualIndexData.actual R).deltaK_gt_one
  have d : DifferentiableOn ℂ (fun w => completionFactor (fullDisc R) w *
      value (QuarticField p a b) w) U := fun _ hw =>
    ((factor_diff hd (zero_lt_one.trans hw)).mul (ideal_diff _ hw)).differentiableWithinAt
  have path : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_ofNat] using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (2 : ℝ) ≤ 𝓝 2)
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (2 : ℝ))] with x hx
      intro e
      exact (ne_of_gt (show 2 < x from hx)) (by simpa using congrArg Complex.re e)
  have convexU : Convex ℝ U := (convex_Ioi (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  apply (entire.differentiableOn.analyticOnNhd op).eqOn_of_preconnected_of_frequently_eq
    (d.analyticOnNhd op) convexU.isPreconnected (z₀ := (2:ℂ))
    (by change (1:ℝ) < (2:ℂ).re; norm_num) _ hz
  apply path.frequently
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (2 : ℝ))] with x hx
  change G (x : ℂ) = completionFactor _ (x : ℂ) * value _ (x : ℂ)
  rw [agree x (lt_trans (by norm_num : (1:ℝ)<2) hx), BitGenusQuarticZeroStripIdeal.ofReal]
  simp [BitGenusQuarticCompletionMatch.product, completionFactor]

end BitGenusQuarticIdealContinuation
set_option linter.hashCommand false in
#print axioms BitGenusQuarticIdealContinuation.half_plane
