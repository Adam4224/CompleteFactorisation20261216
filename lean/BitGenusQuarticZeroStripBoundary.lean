module

public import BitGenusQuarticCompletionMatch
public import BitGenusResidueEndpoint
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

/-! Astra 6.2. The de la Vallée Poussin boundary argument for a zeta
continuation and the quartic completion's archimedean factors. -/
noncomputable section
namespace BitGenusQuarticZeroStripBoundary

open Filter BitGenusQuarticEstimates BitGenusQuarticCompletionMatch
open LPPActualClassNumber LPPActualPicard LPPWeilFieldModel LPPQuarticRealSubfield LPPCMMajorOrder
open scoped Topology Polynomial

def vertical (s t : ℝ) : ℂ := (s:ℂ)+(t:ℂ)*Complex.I

set_option maxHeartbeats 800000 in
theorem boundary (Z : ℂ→ℂ)
    (simple : ∃ c : ℂ, Tendsto (fun s : ℝ => ((s-1:ℝ):ℂ)*Z (s:ℂ)) (𝓝[>] 1) (𝓝 c))
    (analytic : ∀ z : ℂ, 1≤z.re → z≠1 → DifferentiableAt ℂ Z z)
    (threeFourOne : ∀ s t : ℝ, 1<s →
      1≤‖Z (s:ℂ)‖^3 * ‖Z (vertical s t)‖^4 * ‖Z (vertical s (2*t))‖)
    {t : ℝ} (ht : t≠0) : Z (vertical 1 t)≠0 := by
  intro hz
  obtain ⟨c,hc⟩ := simple
  have ne (u : ℝ) (hu : u≠0) : vertical 1 u≠1 := by
    intro e
    apply hu
    simpa [vertical,Complex.add_im,Complex.mul_im] using congrArg Complex.im e
  let W : ℝ→ℂ := fun s => Z (vertical s t)
  have on_line (u : ℝ) : 1 ≤ (vertical 1 u).re := by
    simp [vertical, Complex.add_re, Complex.mul_re]
  have d := (analytic (vertical 1 t) (on_line t) (ne t ht)).hasDerivAt.comp (1:ℂ)
    ((hasDerivAt_id (1:ℂ)).add_const ((t:ℂ)*Complex.I))
  have d' : HasDerivAt W (deriv Z (vertical 1 t)) 1 := by
    simpa [W,vertical] using d.comp_ofReal
  have fromRight : 𝓝[>] (1 : ℝ) ≤ 𝓝[≠] (1 : ℝ) :=
    nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have hw := (hasDerivAt_iff_tendsto_slope.mp d').mono_left fromRight
  have second : Tendsto (fun s : ℝ => ‖Z (vertical s (2*t))‖) (𝓝[>] 1)
      (𝓝 ‖Z (vertical 1 (2*t))‖) := by
    have e := (analytic (vertical 1 (2*t)) (on_line _) (ne (2*t) (mul_ne_zero (by norm_num) ht))).continuousAt
    have path : ContinuousAt (fun s : ℝ => vertical s (2*t)) 1 :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    exact (e.comp (x:=1) path).norm.tendsto.mono_left nhdsWithin_le_nhds
  have small : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 (0:ℝ)) := by
    have cont : Continuous (fun s : ℝ => s - 1) := continuous_id.sub continuous_const
    have h : Tendsto (fun s : ℝ => s - 1) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
      cont.continuousAt.tendsto
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have prod := ((hc.norm.pow 3).mul (hw.norm.pow 4)).mul second |>.mul small
  have limit : Tendsto (fun s : ℝ => ‖Z (s:ℂ)‖^3*‖Z (vertical s t)‖^4*‖Z (vertical s (2*t))‖)
      (𝓝[>] 1) (𝓝 0) := by
    simp only [mul_zero] at prod
    apply prod.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (1:ℝ))] with s hs
    have h : 0<s-1 := sub_pos.mpr hs
    simp only [W, slope, hz, vsub_eq_sub, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos h, norm_mul, Complex.norm_real]
    field_simp [h.ne']
    all_goals ring
  have impossible : (1:ℝ)≤0 := ge_of_tendsto limit (by
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (1:ℝ))] with s hs
    exact threeFourOne s t hs)
  norm_num at impossible

def completionFactor (D : ℝ) (z : ℂ) : ℂ :=
  z*(z-1)/2*(D:ℂ)^(z/2)*Complex.Gammaℂ z^2

theorem completionFactor_ne_zero {D : ℝ} (hD : 0<D) {z : ℂ}
    (hz : 1≤z.re) (ne : z≠1) : completionFactor D z≠0 := by
  have zn : z≠0 := by
    intro e
    norm_num [e] at hz
  have d : (D:ℂ)≠0 := by exact_mod_cast hD.ne'
  have cp : ((2:ℂ)*Real.pi)≠0 := by
    apply mul_ne_zero (by norm_num)
    exact_mod_cast Real.pi_pos.ne'
  have powNZ {x : ℂ} (hx : x≠0) (y : ℂ) : x^y≠0 := by
    rw [Complex.cpow_def_of_ne_zero hx]
    exact Complex.exp_ne_zero _
  have g : Complex.Gammaℂ z≠0 := by
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (powNZ cp _))
      (Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans_le hz))
  exact mul_ne_zero
    (mul_ne_zero (div_ne_zero (mul_ne_zero zn (sub_ne_zero.mpr ne)) (by norm_num))
      (powNZ d _)) (pow_ne_zero _ g)

theorem exact_strip (Z G : ℂ→ℂ) {D : ℝ} (hD : 0<D)
    (at_one : G 1≠0) (symmetry : ∀ z, G (1-z)=G z)
    (agree : ∀ z : ℂ, 1≤z.re → z≠1 → G z=completionFactor D z*Z z)
    (right : ∀ z : ℂ, 1<z.re → Z z≠0)
    (simple : ∃ c : ℂ, Tendsto (fun s : ℝ => ((s-1:ℝ):ℂ)*Z (s:ℂ)) (𝓝[>] 1) (𝓝 c))
    (analytic : ∀ z : ℂ, 1≤z.re → z≠1 → DifferentiableAt ℂ Z z)
    (threeFourOne : ∀ s t : ℝ, 1<s →
      1≤‖Z (s:ℂ)‖^3 * ‖Z (vertical s t)‖^4 * ‖Z (vertical s (2*t))‖)
    {z : ℂ} (zero : G z=0) : 0<z.re ∧ z.re<1 := by
  have right_closed (w : ℂ) (hw : 1≤w.re) : G w≠0 := by
    by_cases e : w=1
    · simpa [e] using at_one
    rw [agree w hw e]
    apply mul_ne_zero (completionFactor_ne_zero hD hw e)
    rcases hw.eq_or_lt with he|hlt
    · have form : w=vertical 1 w.im := by
        apply Complex.ext
        all_goals simp [vertical,Complex.add_re,Complex.add_im,Complex.mul_re,
          Complex.mul_im,←he]
      have tn : w.im≠0 := by
        intro i
        apply e
        rw [form,i]
        simp [vertical]
      rw [form]
      exact boundary Z simple analytic threeFourOne tn
    · exact right w hlt
  have hi : z.re<1 := lt_of_not_ge fun h => right_closed z h zero
  have lo : 0<z.re := by
    by_contra hn
    have hn' : 1≤(1-z).re := by
      simp only [Complex.sub_re,Complex.one_re]
      linarith only [le_of_not_gt hn]
    exact right_closed (1-z) hn' ((symmetry z).trans zero)
  exact ⟨lo,hi⟩

end BitGenusQuarticZeroStripBoundary

set_option linter.hashCommand false in
#print axioms BitGenusQuarticZeroStripBoundary.exact_strip
