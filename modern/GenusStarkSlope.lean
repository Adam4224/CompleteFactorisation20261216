module
public import GenusQuarticCompletion
public import RiemannJensen.Dedekind.ZetaLogDerivative
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Astra 6.2. Absolute slope budget at Stark's test point for totally
imaginary number fields. -/
namespace GenusStarkSlope

noncomputable section
open RiemannJensen Filter Set NumberField NumberField.InfinitePlace
open scoped Topology

private theorem gamma_bound {s : ℝ} (hs : 0 < s) (hs₂ : s ≤ 2) :
    (logDeriv Complex.Gamma (s : ℂ)).re ≤ Real.log 2 := by
  let L (x : ℝ) := Real.log (Real.Gamma x)
  have ld (x : ℝ) (hx : 0 < x) : HasDerivAt L (deriv Real.Gamma x / Real.Gamma x) x :=
    ((Real.hasDerivAt_Gamma_of_pos hx).differentiableAt.hasDerivAt).log (Real.Gamma_pos_of_pos hx).ne'
  have cv : ConvexOn ℝ (Ioi 0) L := Real.convexOn_log_Gamma
  have mon := cv.monotoneOn_deriv (fun x hx => (ld x hx).differentiableAt)
  have upper := cv.deriv_le_slope (show (2 : ℝ) ∈ Ioi 0 by norm_num)
    (show (3 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) (ld 2 (by norm_num)).differentiableAt
  have gam3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial] <;> norm_num
  rw [slope_def_field] at upper
  have gamma2 : (deriv L 2) ≤ Real.log 2 := by
    simpa [L, gam3, Real.Gamma_two, show (3 : ℝ)-2=1 by norm_num] using upper
  have cd := (Complex.hasDerivAt_Gamma_of_re_pos (s := (s : ℂ)) (by simpa using hs)).differentiableAt
  have dg : deriv Real.Gamma s = (deriv Complex.Gamma (s : ℂ)).re := by
    have fun_eq : (fun x : ℝ => (Complex.Gamma (x : ℂ)).re) = Real.Gamma := by
      funext x
      simp [Complex.Gamma_ofReal]
    simpa only [fun_eq] using cd.hasDerivAt.real_of_complex.deriv
  rw [logDeriv_apply, Complex.Gamma_ofReal, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero, ← dg, ← div_eq_mul_inv, ← (ld s hs).deriv]
  exact (mon hs (by norm_num : (2 : ℝ) ∈ Ioi 0) hs₂).trans gamma2

private theorem zeta_slope_nonpos (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    (logDeriv (analyticDedekindZeta K) (s : ℂ)).re ≤ 0 := by
  have hsr : 1 < (s : ℂ).re := by simpa using hs
  rw [logDeriv_apply, analyticDedekindZeta_logDeriv_eq_derivEulerLog K hsr]
  have sm := hasSum_dedekindPrimeLogDerivative_eulerLog K hsr
  rw [← sm.tsum_eq, Complex.re_tsum sm.summable]
  apply tsum_nonpos
  intro p
  let N : ℕ := Ideal.absNorm p.asIdeal
  have hN : 1 < (N : ℝ) := by
    exact_mod_cast (show 1 < N from (by norm_num : (1 : ℕ) < 2).trans_le (two_le_absNorm_heightOne K p))
  have N0 : 0 ≤ (N : ℝ) := by positivity
  have lt1 := Real.rpow_lt_one_of_one_lt_of_neg hN (by linarith : -s < 0)
  change (-Complex.log (N : ℂ) * (N : ℂ) ^ (-(s : ℂ)) / (1 - (N : ℂ) ^ (-(s : ℂ)))).re ≤ 0
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log N0, ← Complex.ofReal_neg s,
    ← Complex.ofReal_cpow N0]
  have eq : -(↑(Real.log (N : ℝ)) : ℂ) * ↑((N : ℝ) ^ (-s)) /
        (1 - ↑((N : ℝ) ^ (-s))) =
      (↑(-Real.log (N : ℝ) * (N : ℝ) ^ (-s) / (1 - (N : ℝ) ^ (-s))) : ℂ) := by push_cast; rfl
  rw [eq, Complex.ofReal_re]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg hN.le)) (Real.rpow_nonneg N0 _))
    (sub_nonneg.mpr lt1.le)

private theorem logDeriv_formula (K : Type) [Field K] [NumberField K]
    (realPlaces : nrRealPlaces K = 0) {s : ℝ} (hs : 1 < s)
    (dpos : 0 < dedekindDiscriminantAbs K) :
    (logDeriv (entireDedekindXi K) (s : ℂ)).re =
      1/s + 1/(s-1) + Real.log (dedekindDiscriminantAbs K)/2
        - (nrComplexPlaces K : ℝ)*Real.log (2*Real.pi)
        + (nrComplexPlaces K : ℝ)*(logDeriv Complex.Gamma (s : ℂ)).re
        + (logDeriv (analyticDedekindZeta K) (s : ℂ)).re := by
  let z : ℂ := s
  let m := nrComplexPlaces K
  let D := dedekindDiscriminantAbs K
  let a : ℝ := Real.log D/2 - (m : ℝ)*Real.log (2*Real.pi)
  let E (w : ℂ) := Complex.exp ((a : ℂ)*w)
  let P (w : ℂ) := w*(w-1)
  let Q (w : ℂ) := P w * E w
  let U (w : ℂ) := Complex.Gamma w ^ m
  let V (w : ℂ) := Q w * U w
  let Z := analyticDedekindZeta K
  let W (w : ℂ) := V w * Z w
  let k : ℂ := (2 : ℂ)^m / 2
  have hsr : 1 < z.re := by simpa [z] using hs
  have z0 : z ≠ 0 := by intro h; rw [h,Complex.zero_re] at hsr; linarith
  have z1 : z ≠ 1 := by intro h; rw [h,Complex.one_re] at hsr; exact (lt_irrefl _) hsr
  have d0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr dpos.ne'
  have pi0 : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have equal : entireDedekindXi K =ᶠ[𝓝 z] fun w => k * W w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsr] with w hw
    rw [entireDedekindXi_eq_product_of_one_lt_re K w hw, dedekindRealPlaces, realPlaces, pow_zero,
      mul_one, ← analyticDedekindZeta_eq_raw K w hw, dedekindGammaC, Complex.Gammaℂ_def]
    change (w*(w-1)/2)*(D : ℂ)^(w/2)*(2*(2*(Real.pi : ℂ))^(-w)*Complex.Gamma w)^m*Z w = _
    rw [mul_pow, mul_pow, Complex.cpow_def_of_ne_zero d0, Complex.cpow_def_of_ne_zero pi0,
      ← Complex.exp_nat_mul, ← Complex.ofReal_log dpos.le]
    have two_pi : (2*(Real.pi : ℂ)) = ((2*Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [two_pi, ← Complex.ofReal_log (by positivity : 0 ≤ 2*Real.pi)]
    have join : Complex.exp ((Real.log D : ℂ)*(w/2)) *
        Complex.exp ((m : ℂ)*((Real.log (2*Real.pi) : ℂ)*(-w))) = E w := by
      rw [← Complex.exp_add]
      unfold E a
      push_cast
      congr 1
      ring
    unfold W V Q P U k
    rw [← join]
    ring
  have logEq : logDeriv (entireDedekindXi K) z = logDeriv (fun w => k * W w) z := by
    rw [logDeriv_apply, logDeriv_apply, equal.deriv_eq, equal.self_of_nhds]
  have idD := hasDerivAt_id z
  have eD : HasDerivAt E (E z * (a : ℂ)) z := by
    simpa [E, Function.comp_def] using (Complex.hasDerivAt_exp ((a : ℂ)*z)).comp z (idD.const_mul (a : ℂ))
  have pD : HasDerivAt P (1*(z-1)+z*1) z := idD.mul (idD.sub_const (1 : ℂ))
  have pn : P z ≠ 0 := mul_ne_zero z0 (sub_ne_zero.mpr z1)
  have en : E z ≠ 0 := Complex.exp_ne_zero _
  have gd := (Complex.hasDerivAt_Gamma_of_re_pos (zero_lt_one.trans hsr)).differentiableAt
  have gn : Complex.Gamma z ≠ 0 := by
    rw [show z = (s : ℂ) from rfl, Complex.Gamma_ofReal, Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (zero_lt_one.trans hs)).ne'
  have qD : DifferentiableAt ℂ Q z := pD.differentiableAt.mul eD.differentiableAt
  have uD : DifferentiableAt ℂ U z := gd.pow m
  have vD : DifferentiableAt ℂ V z := qD.mul uD
  have zn : Z z ≠ 0 := analyticDedekindZeta_ne_zero_of_one_lt_re K hsr
  have zD : DifferentiableAt ℂ Z z :=
    (analyticDedekindZeta_holomorphic K z (Set.mem_compl_singleton_iff.mpr z1)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr z1))
  have lp : logDeriv P z = 1/z + 1/(z-1) := by
    rw [logDeriv_apply, pD.deriv]
    change _ / (z*(z-1)) = _
    field_simp [z0, sub_ne_zero.mpr z1] <;> ring
  have le : logDeriv E z = (a : ℂ) := by
    rw [logDeriv_apply, eD.deriv]
    exact mul_div_cancel_left₀ _ en
  have kn : k ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
  rw [logEq, logDeriv_const_mul z k kn]
  have lw := logDeriv_fun_mul (f := V) (g := Z) z (mul_ne_zero (mul_ne_zero pn en) (pow_ne_zero _ gn)) zn vD zD
  have lv := logDeriv_fun_mul (f := Q) (g := U) z (mul_ne_zero pn en) (pow_ne_zero _ gn) qD uD
  have lq := logDeriv_fun_mul (f := P) (g := E) z pn en pD.differentiableAt eD.differentiableAt
  change logDeriv W z = _ at lw
  change logDeriv V z = _ at lv
  change logDeriv Q z = _ at lq
  have lu : logDeriv U z = (m : ℂ) * logDeriv Complex.Gamma z := logDeriv_fun_pow gd m
  rw [lw, lv, lq, lu, lp, le]
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, z, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  dsimp [a, D, m, Z]
  ring

/-- Stark's explicit budget, with a discriminant rather than a degree
hypothesis so it applies unchanged to the quartic and its compositum. -/
theorem budget (K : Type) [Field K] [NumberField K]
    (realPlaces : nrRealPlaces K = 0) (complexPlaces : 2 ≤ nrComplexPlaces K)
    (large : 2 < Real.log (dedekindDiscriminantAbs K)) :
    let d := 1/(4*Real.log (dedekindDiscriminantAbs K))
    (logDeriv (entireDedekindXi K) ((1+3*d : ℝ) : ℂ)).re ≤ 11/(24*d) := by
  intro d
  let D := dedekindDiscriminantAbs K
  let s : ℝ := 1+3*d
  have dl : 0 < Real.log D := by linarith
  have dp : 0 < d := one_div_pos.mpr (mul_pos (by norm_num) dl)
  have hs : 1 < s := by dsimp [s]; linarith
  have dsmall : d ≤ 1/8 := by
    change 1/(4*Real.log D) ≤ 1/8
    apply (div_le_iff₀ (mul_pos (by norm_num) dl)).mpr
    linarith
  have hs₂ : s ≤ 2 := by dsimp [s]; linarith
  have Dp : 0 < D := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have hg := gamma_bound (zero_lt_one.trans hs) hs₂
  have hz := zeta_slope_nonpos K hs
  have logpi : (1 : ℝ) ≤ Real.log Real.pi := by
    apply (Real.le_log_iff_exp_le Real.pi_pos).mpr
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans Real.pi_gt_three.le
  have arch : Real.log 2 + 1 ≤ Real.log (2*Real.pi) := by
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
    linarith
  have mpos : (0 : ℝ) ≤ nrComplexPlaces K := by positivity
  have mlarge : (2 : ℝ) ≤ nrComplexPlaces K := by exact_mod_cast complexPlaces
  have gp := mul_le_mul_of_nonneg_left hg mpos
  have ap := mul_le_mul_of_nonneg_left arch mpos
  have one : (1 : ℝ)/s ≤ 1 := (div_le_one (zero_lt_one.trans hs)).mpr hs.le
  have delta : s-1 = 3*d := by dsimp [s]; ring
  have rel : d*Real.log D=1/4 := by
    change 1/(4*Real.log D)*Real.log D=1/4
    field_simp
  have exactBudget : 1/(3*d)+Real.log D/2 = 11/(24*d) := by
    apply (eq_div_iff (by positivity : (24*d : ℝ) ≠ 0)).mpr
    calc
      _ = 8+12*(d*Real.log D) := by field_simp; ring
      _ = _ := by rw [rel]; norm_num
  change (logDeriv (entireDedekindXi K) (s : ℂ)).re ≤ _
  rw [logDeriv_formula K realPlaces hs Dp, delta, ← exactBudget]
  linarith only [one, gp, ap, hz, mlarge]

end
end GenusStarkSlope

#print axioms GenusStarkSlope.budget
