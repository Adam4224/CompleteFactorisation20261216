module

public import BitGenusQuarticCompletionMatch
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! Astra 6.2. Schwarz reflection for the quartic completion from its real ideal series. -/
noncomputable section
namespace BitGenusQuarticReflection
open Filter LPPWeilFieldModel LPPCMMajorOrder LPPActualPicard
open scoped Topology ComplexConjugate Polynomial

private theorem reflect_diff {G : ℂ → ℂ} (h : Differentiable ℂ G) (z : ℂ) :
    DifferentiableAt ℂ (fun w => conj (G (conj w))) z := by
  have path : Tendsto (conj : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (conj z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := ({z}ᶜ : Set ℂ))] with w hw
    exact fun e => hw (Complex.conjAe.injective e)
  have d := (hasDerivAt_iff_tendsto_slope.mp (h (conj z)).hasDerivAt).comp path
  have final := Complex.continuous_conj.continuousAt.tendsto.comp d
  apply HasDerivAt.differentiableAt (f' := conj (deriv G (conj z)))
  apply hasDerivAt_iff_tendsto_slope.mpr
  unfold slope
  simpa only [Function.comp_def, slope, vsub_eq_sub, smul_eq_mul, map_mul, map_inv₀,
    map_sub, Complex.conj_conj] using final

theorem conjugate {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
    (R : Regular p a b) {G : ℂ → ℂ} (entire : Differentiable ℂ G)
    (agree : ∀ x : ℝ, 1 < x → G x = BitGenusQuarticCompletionMatch.product R x)
    (z : ℂ) : G (conj z) = conj (G z) := by
  have path : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_ofNat] using
        Complex.continuous_ofReal.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (2 : ℝ) ≤ 𝓝 2)
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (2 : ℝ))] with x hx
      intro e
      have re : x = 2 := by simpa using congrArg Complex.re e
      exact (ne_of_gt (show 2 < x from hx)) re
  have real_agree : ∀ᶠ x : ℝ in 𝓝[>] 2, conj (G (conj (x : ℂ))) = G (x : ℂ) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (2 : ℝ))] with x hx
    simp only [Complex.conj_ofReal, agree x (lt_trans (by norm_num : (1:ℝ)<2) hx),
      BitGenusQuarticCompletionMatch.product_eq, Complex.conj_ofReal]
  have same : (fun w => conj (G (conj w))) = G :=
    AnalyticOnNhd.eq_of_frequently_eq (fun w _ => (show Differentiable ℂ _ from reflect_diff entire).analyticAt w)
      (fun w _ => entire.analyticAt w) (path.frequently real_agree.frequently)
  simpa only [Complex.conj_conj] using congrArg conj (congrFun same z)

end BitGenusQuarticReflection
set_option linter.hashCommand false in
#print axioms BitGenusQuarticReflection.conjugate
