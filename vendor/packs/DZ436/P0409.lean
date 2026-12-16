-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0383
public import DZ436.P0379
public import DZ436.P0101
public import DZ436.P0343
public import DZ436.P0255
public import DZ436.P0284
public import DZ436.P0385
public import DZ436.P0351
public import DZ436.P0253

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.EulerIntegrationByParts
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical ContDiff Topology

namespace DedekindZetaZeroFree.LargeSieve.Vendor
namespace LogMellinPhysical

variable {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}

private theorem contDiffOn_eulerIter {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    ∀ j : ℕ, ContDiffOn ℝ ∞ (EulerIter j f) (Set.Ioi 0) := by
  intro j
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    have hderiv : ContDiffOn ℝ ∞ (deriv (EulerIter j f)) (Set.Ioi 0) :=
      ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp ih).2
    have hmul : ContDiffOn ℝ ∞ (fun x : ℝ => (x : ℂ) * deriv (EulerIter j f) x)
        (Set.Ioi 0) :=
      (Complex.ofRealCLM.contDiff (𝕜 := ℝ)).contDiffOn.mul hderiv
    exact hmul.congr (fun x hx => EulerIter_succ_of_pos j f x hx)

private theorem cpow_sub_one_mul (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have h1 : (x : ℂ) ^ s = (x : ℂ) ^ (s - 1) * (x : ℂ) ^ (1 : ℂ) := by
    rw [← Complex.cpow_add (s - 1) 1 hx0, show s - 1 + 1 = s by ring]
  rw [h1, Complex.cpow_one]

theorem euler_succ_mellin_eq (h : LogMellinPhysical f δ P) (j : ℕ)
    (s : ℂ) (hs : 0 < s.re) :
    mellin (EulerIter (j + 1) f) s = -s * mellin (EulerIter j f) s := by
  have hsne : s ≠ 0 := by rintro rfl; simp at hs
  have hg : ContDiffOn ℝ ∞ (EulerIter j f) (Set.Ioi 0) := contDiffOn_eulerIter h.contDiffOn j
  have hgd : DifferentiableOn ℝ (EulerIter j f) (Set.Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hg).1
  have hv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (EulerIter j f) (deriv (EulerIter j f) x) x :=
    fun x hx => (hgd.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x :=
    fun x hx => hasDerivAt_ofReal_cpow_const (ne_of_gt hx) hsne
  have hpt : ∀ x : ℝ, 0 < x →
      (x : ℂ) ^ (s - 1) * EulerIter (j + 1) f x = (x : ℂ) ^ s * deriv (EulerIter j f) x := by
    intro x hx
    rw [EulerIter_succ_of_pos j f x hx, ← mul_assoc, cpow_sub_one_mul s hx]
  have hconv : MellinConvergent (EulerIter (j + 1) f) s := euler_mellinConvergent h (j + 1) s hs
  have huv' : IntegrableOn (fun x : ℝ => (x : ℂ) ^ s * deriv (EulerIter j f) x)
      (Set.Ioi 0) := by
    rw [MellinConvergent] at hconv
    refine hconv.congr_fun (fun x hx => ?_) measurableSet_Ioi
    show (x : ℂ) ^ (s - 1) * EulerIter (j + 1) f x = _
    exact hpt x hx
  have hu'v : IntegrableOn (fun x : ℝ => (s * (x : ℂ) ^ (s - 1)) * EulerIter j f x)
      (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * EulerIter j f x)
        (Set.Ioi 0) := by
      have := euler_mellinConvergent h j s hs
      simpa only [MellinConvergent, smul_eq_mul] using this
    have h1 : Integrable (fun x : ℝ => s * ((x : ℂ) ^ (s - 1) * EulerIter j f x))
        (volume.restrict (Set.Ioi 0)) := h0.const_mul s
    simpa only [mul_assoc, IntegrableOn] using h1
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (u := fun x : ℝ => (x : ℂ) ^ s) (u' := fun x : ℝ => s * (x : ℂ) ^ (s - 1))
    (v := EulerIter j f) (v' := deriv (EulerIter j f)) (a' := 0) (b' := 0)
    hu hv huv' hu'v (euler_cpow_tendsto_origin h j s hs) (euler_cpow_tendsto_atTop h j s hs)
  have hcongr : (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * EulerIter (j + 1) f x)
      = ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ s * deriv (EulerIter j f) x := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    exact hpt x hx
  have hkey2 : (∫ x in Set.Ioi (0 : ℝ), (s * (x : ℂ) ^ (s - 1)) * EulerIter j f x)
      = s * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * EulerIter j f x := by
    simp only [mul_assoc]
    rw [integral_const_mul]
  simp only [mellin, smul_eq_mul]
  rw [hcongr, key, hkey2]
  ring

theorem euler_mellin_eq (h : LogMellinPhysical f δ P) (n : ℕ)
    (s : ℂ) (hs : 0 < s.re) :
    mellin (EulerIter n f) s = (-s) ^ n * mellin f s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [euler_succ_mellin_eq h n s hs, ih, pow_succ]
    ring

end LogMellinPhysical
end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.TruncatedLogarithmicPolynomials
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open scoped Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma laplace_integrable (k : ℕ) (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ)^k * Complex.exp (-s * t)) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-s.re * t) • t^k) (Ici 0) :=
    integrableOn_exp_neg_smul_of_isBigO_exp
      ((show Continuous (fun t : ℝ => t^k) by fun_prop).continuousOn.locallyIntegrableOn measurableSet_Ici)
      (isLittleO_pow_exp_pos_mul_atTop k (half_pos hs)).isBigO (by linarith)
  have heq : (fun t : ℝ => ‖(t : ℂ)^k * Complex.exp (-s * t)‖) =ᶠ[ae (volume.restrict (Ioi 0))]
      (fun t : ℝ => Real.exp (-s.re * t) • t^k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real, abs_of_pos (mem_Ioi.mp ht), mul_comm]
  exact (integrable_norm_iff (by fun_prop)).mp ((hi.mono_set Ioi_subset_Ici_self).congr heq.symm)

private lemma laplace_tendsto (k : ℕ) (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun t : ℝ => (t : ℂ)^k * Complex.exp (-s * t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) s.re hs
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real, abs_of_pos ht, Real.rpow_natCast]

private lemma laplace_integral (k : ℕ) (s : ℂ) (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ)^k * Complex.exp (-s * t)) = (k.factorial : ℂ) / s^(k+1) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  induction k with
  | zero =>
    simpa [div_eq_mul_inv] using integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
  | succ k ih =>
    have h := integral_Ioi_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => (t : ℂ)^(k+1))
      (u' := fun t : ℝ => ((k+1 : ℕ) : ℂ) * (t : ℂ)^k)
      (v := fun t : ℝ => Complex.exp (-s * t))
      (v' := fun t : ℝ => -s * Complex.exp (-s * t))
      (a := 0) (a' := 0) (b' := 0)
      (fun t ht => by simpa [Pi.pow_apply] using ((hasDerivAt_id t).ofReal_comp).fun_pow (k+1))
      (fun t ht => by simpa [mul_comm] using (((hasDerivAt_id t).ofReal_comp).const_mul (-s)).cexp)
      (by simpa only [Pi.mul_def, IntegrableOn, mul_left_comm _ (-s)] using (laplace_integrable (k+1) s hs).const_mul (-s))
      (by simpa only [Pi.mul_def, IntegrableOn, mul_assoc] using (laplace_integrable k s hs).const_mul ((k+1 : ℕ) : ℂ))
      (by simpa [Pi.mul_def] using ((show Continuous (fun t : ℝ => (t : ℂ)^(k+1) * Complex.exp (-s*t)) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds)
      (laplace_tendsto (k+1) s hs)
    have he : (∫ t in Ioi (0 : ℝ), (t : ℂ)^(k+1) * (-s * Complex.exp (-s*t))) =
        -s * (∫ t in Ioi (0 : ℝ), (t : ℂ)^(k+1) * Complex.exp (-s*t)) := by
      rw [← integral_const_mul]; congr 1; funext t; ring
    rw [he] at h
    simp only [mul_assoc, integral_const_mul, ih] at h
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    apply (mul_left_cancel₀ (neg_ne_zero.mpr hs0))
    rw [h]
    field_simp
    <;> push_cast <;> ring
private lemma exp_neg_image : (fun t : ℝ => Real.exp (-t)) '' Ioi 0 = Ioo 0 1 := by
  rw [show (fun t : ℝ => Real.exp (-t)) = Real.exp ∘ Neg.neg from rfl, image_comp]
  rw [image_neg_Ioi, neg_zero, Real.image_exp_Iio, Real.exp_zero]

private lemma exp_neg_subst (k : ℕ) (s : ℂ) (t : ℝ) :
    |-Real.exp (-t)| • ((Real.exp (-t) : ℂ)^(s-1) * (Real.log (Real.exp (-t)) : ℂ)^k) =
      (-1 : ℂ)^k * ((t : ℂ)^k * Complex.exp (-s*t)) := by
  rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, Complex.ofReal_neg, neg_pow,
    Complex.real_smul]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp]
  have he : Complex.exp ↑(-t) * Complex.exp (↑(-t) * (s-1)) = Complex.exp (-s*t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = (-1 : ℂ)^k * ((t : ℂ)^k * (Complex.exp ↑(-t) * Complex.exp (↑(-t) * (s-1)))) := by ring
    _ = _ := by rw [he]

theorem logMonomial_integrableOn (k : ℕ) (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ k)
      (Set.Ioo 0 1) := by
  rw [← exp_neg_image]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi
    (fun t ht => ((hasDerivAt_neg t).exp).hasDerivWithinAt)
    (fun x hx y hy h => neg_injective (Real.exp_injective h)) _).mpr
  simpa only [mul_neg_one, exp_neg_subst, IntegrableOn] using (laplace_integrable k s hs).const_mul ((-1 : ℂ)^k)

theorem integral_logMonomial (k : ℕ) (s : ℂ) (hs : 0 < s.re) :
    (∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ k) =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) / s ^ (k + 1) := by
  rw [← exp_neg_image, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi
    (fun t ht => ((hasDerivAt_neg t).exp).hasDerivWithinAt)
    (fun x hx y hy h => neg_injective (Real.exp_injective h))]
  simp_rw [mul_neg_one, exp_neg_subst]
  rw [integral_const_mul, laplace_integral k s hs, mul_div_assoc]

private lemma poly_integrable (P : Polynomial ℂ) (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ)^(s-1)*P.eval (Real.log x : ℂ)) (Ioo 0 1) := by
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply integrable_finsetSum
  intro k hk
  simpa only [mul_left_comm] using (logMonomial_integrableOn k s hs).const_mul (P.coeff k)

def truncatedLogPolynomial (P : Polynomial ℂ) (x : ℝ) : ℂ :=
  if 0 < x ∧ x < 1 then P.eval (Real.log x : ℂ) else 0

private lemma truncated_weight (P : Polynomial ℂ) (s : ℂ) :
    (fun x : ℝ => (x : ℂ)^(s-1)*truncatedLogPolynomial P x) =
    (Ioo 0 1).indicator (fun x : ℝ => (x : ℂ)^(s-1)*P.eval (Real.log x : ℂ)) := by
  funext x
  simp only [truncatedLogPolynomial, Set.indicator, mem_Ioo]
  split_ifs <;> simp

theorem truncatedLogPolynomial_mellinConvergent (P : Polynomial ℂ) (s : ℂ)
    (hs : 0 < s.re) : MellinConvergent (truncatedLogPolynomial P) s := by
  unfold MellinConvergent
  simp only [smul_eq_mul, truncated_weight]
  exact ((integrable_indicator_iff measurableSet_Ioo).mpr (poly_integrable P s hs)).integrableOn

theorem mellin_truncatedLogPolynomial (P : Polynomial ℂ) (s : ℂ) (hs : 0 < s.re) :
    mellin (truncatedLogPolynomial P) s = logPrincipalPart P s := by
  unfold mellin
  simp only [smul_eq_mul, truncated_weight]
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun x hx => hx.1)]
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  rw [integral_finsetSum]
  · unfold logPrincipalPart
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (fun x : ℝ => (x : ℂ)^(s-1)*(P.coeff k*(Real.log x : ℂ)^k)) =
      (fun x : ℝ => P.coeff k*((x : ℂ)^(s-1)*(Real.log x : ℂ)^k)) by funext x; ring,
      integral_const_mul, integral_logMonomial k s hs]
    ring
  · intro k hk
    simpa only [mul_left_comm] using (logMonomial_integrableOn k s hs).const_mul (P.coeff k)

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.LogarithmicIdealInterchange
section







set_option maxHeartbeats 4000000

noncomputable section
open MeasureTheory
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve

variable {F : Type*} [Field F] [NumberField F]

private lemma absNorm_cast_pos {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (0 : ℝ) < (Ideal.absNorm I : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI))

private lemma summable_ideal_scaled_inverse_power (p Y : ℝ) (hp : 1 < p) (hY : 0 < Y) :
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      (Y * (Ideal.absNorm I.val : ℝ)) ^ (-p)) := by
  have hbase : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      (Ideal.absNorm I.val : ℝ) ^ (-p)) := by
    have h := (summable_ideal_inverse_power F p hp).subtype (fun I : Ideal (𝓞 F) => I ≠ ⊥)
    exact h.congr fun I => by
      rw [Function.comp_apply, if_neg I.2]
  have hmul : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      Y ^ (-p) * (Ideal.absNorm I.val : ℝ) ^ (-p)) :=
    Summable.mul_left _ hbase
  have hfun : (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      (Y * (Ideal.absNorm I.val : ℝ)) ^ (-p)) =
      fun I => Y ^ (-p) * (Ideal.absNorm I.val : ℝ) ^ (-p) := by
    funext I
    rw [Real.mul_rpow (le_of_lt hY) (le_of_lt (absNorm_cast_pos I.2))]
  rw [hfun]
  exact hmul

private lemma norm_cpow_vertical {z c t : ℝ} (hz : 0 < z) :
    ‖((z : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ = z ^ (-c) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hz]
  congr 1
  simp [Complex.neg_re, Complex.add_re, Complex.mul_re]

private lemma norm_vertical_summand_le {K : ℂ → ℂ} {c : ℝ} {a : ℂ} {z : ℝ} (hz : 0 < z)
    (ha : ‖a‖ ≤ 1) (t : ℝ) :
    ‖K ((c : ℂ) + t * Complex.I) * ((z : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) * a‖ ≤
      z ^ (-c) * ‖K ((c : ℂ) + t * Complex.I)‖ := by
  rw [norm_mul, norm_mul, norm_cpow_vertical hz]
  calc ‖K ((c : ℂ) + t * Complex.I)‖ * z ^ (-c) * ‖a‖
      ≤ ‖K ((c : ℂ) + t * Complex.I)‖ * z ^ (-c) * 1 :=
        mul_le_mul_of_nonneg_left ha
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hz.le _))
    _ = z ^ (-c) * ‖K ((c : ℂ) + t * Complex.I)‖ := by ring

private lemma integrable_vertical_summand {K : ℂ → ℂ} {c : ℝ}
    (hK : Integrable (fun t : ℝ => K ((c : ℂ) + t * Complex.I)))
    (hKcont : Continuous fun t : ℝ => K ((c : ℂ) + t * Complex.I))
    {a : ℂ} {z : ℝ} (hz : 0 < z) (ha : ‖a‖ ≤ 1) :
    Integrable (fun t : ℝ => K ((c : ℂ) + t * Complex.I) *
      ((z : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) * a) := by
  refine Integrable.mono' (hK.norm.const_mul (z ^ (-c))) ?_ ?_
  · have hcp : Continuous fun t : ℝ =>
        ((z : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) :=
      Continuous.const_cpow (f := fun t : ℝ => -((c : ℂ) + t * Complex.I))
        (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hz.ne'))
    exact ((hKcont.mul hcp).mul continuous_const).aestronglyMeasurable
  · filter_upwards with t
    exact norm_vertical_summand_le hz ha t

private lemma norm_integral_vertical_summand_le {K : ℂ → ℂ} {c : ℝ}
    (hK : Integrable (fun t : ℝ => K ((c : ℂ) + t * Complex.I)))
    {a : ℂ} {z : ℝ} (hz : 0 < z) (ha : ‖a‖ ≤ 1) :
    (∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I) *
        ((z : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) * a‖) ≤
      z ^ (-c) * ∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I)‖ := by
  calc (∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I) *
        ((z : ℝ) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) * a‖)
      ≤ ∫ t : ℝ, z ^ (-c) * ‖K ((c : ℂ) + t * Complex.I)‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _)
          (hK.norm.const_mul _) (ae_of_all _ fun t => norm_vertical_summand_le hz ha t)
    _ = z ^ (-c) * ∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I)‖ := integral_const_mul _ _

private lemma norm_mellinInv_le {K : ℂ → ℂ} {c : ℝ}
    (hK : Integrable (fun t : ℝ => K ((c : ℂ) + t * Complex.I))) {z : ℝ} (hz : 0 < z) :
    ‖mellinInv c K z‖ ≤
      (1 / (2 * Real.pi)) * (z ^ (-c) * ∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I)‖) := by
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by
      push_cast; ring]
    rw [show ‖(((1 / (2 * Real.pi) : ℝ)) : ℂ)‖ = |(1 / (2 * Real.pi) : ℝ)| from
      by simpa using @RCLike.norm_ofReal ℂ _ (1 / (2 * Real.pi) : ℝ)]
    rw [abs_of_pos (by positivity)]
  have hXint : (∫ y : ℝ, ‖((z : ℝ) : ℂ) ^ (-((c : ℂ) + y * Complex.I)) *
        K ((c : ℂ) + y * Complex.I)‖) =
      z ^ (-c) * ∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I)‖ := by
    have hfun : (fun y : ℝ => ‖((z : ℝ) : ℂ) ^ (-((c : ℂ) + y * Complex.I)) *
          K ((c : ℂ) + y * Complex.I)‖) =
        fun y : ℝ => z ^ (-c) * ‖K ((c : ℂ) + y * Complex.I)‖ := by
      funext y
      rw [norm_mul, norm_cpow_vertical hz]
    rw [hfun, integral_const_mul]
  rw [Vendor.mellinInv_eq_verticalIntegral c K hz, Vendor.verticalIntegral, norm_mul, hpi]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ,
        ((z : ℝ) : ℂ) ^ (-((c : ℂ) + y * Complex.I)) * K ((c : ℂ) + y * Complex.I)‖
      ≤ (1 / (2 * Real.pi)) * ∫ y : ℝ,
          ‖((z : ℝ) : ℂ) ^ (-((c : ℂ) + y * Complex.I)) * K ((c : ℂ) + y * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = (1 / (2 * Real.pi)) *
          (z ^ (-c) * ∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I)‖) := by rw [hXint]

private lemma continuous_idealCoefficientLSeries_line (a : Ideal (𝓞 F) → ℂ)
    (ha : ∀ I, I ≠ ⊥ → ‖a I‖ ≤ 1) {c : ℝ} (hc : 1 < c) :
    Continuous fun t : ℝ => idealCoefficientLSeries a ((c : ℂ) + t * Complex.I) := by
  have hS : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      (Ideal.absNorm I.val : ℝ) ^ (-c)) := by
    simpa using summable_ideal_scaled_inverse_power (F := F) c 1 hc one_pos
  have h := continuous_tsum
    (u := fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} => (Ideal.absNorm I.val : ℝ) ^ (-c))
    (f := fun I (t : ℝ) => a I.val * (Ideal.absNorm I.val : ℂ) ^ (-((c : ℂ) + t * Complex.I)))
    (fun I => by
      refine Continuous.mul continuous_const ?_
      refine Continuous.const_cpow (f := fun t : ℝ => -((c : ℂ) + t * Complex.I))
        (by fun_prop) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr
        (absNorm_cast_pos I.2).ne')
    hS
    (fun I (t : ℝ) => by
      rw [norm_mul, ← Complex.ofReal_natCast, norm_cpow_vertical (absNorm_cast_pos I.2)]
      calc ‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-c)
          ≤ 1 * (Ideal.absNorm I.val : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_right (ha I.val I.2)
              (Real.rpow_nonneg (absNorm_cast_pos I.2).le _)
        _ = (Ideal.absNorm I.val : ℝ) ^ (-c) := one_mul _)
  simpa only [idealCoefficientLSeries] using h

private lemma norm_lseries_le (a : Ideal (𝓞 F) → ℂ) (ha : ∀ I, I ≠ ⊥ → ‖a I‖ ≤ 1)
    {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖idealCoefficientLSeries a ((c : ℂ) + t * Complex.I)‖ ≤
      ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, (Ideal.absNorm I.val : ℝ) ^ (-c) := by
  have hS : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      (Ideal.absNorm I.val : ℝ) ^ (-c)) := by
    simpa using summable_ideal_scaled_inverse_power (F := F) c 1 hc one_pos
  have hterm : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      ‖a I.val * (Ideal.absNorm I.val : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ ≤
        (Ideal.absNorm I.val : ℝ) ^ (-c) := by
    intro I
    rw [norm_mul, ← Complex.ofReal_natCast, norm_cpow_vertical (absNorm_cast_pos I.2)]
    calc ‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-c)
        ≤ 1 * (Ideal.absNorm I.val : ℝ) ^ (-c) :=
          mul_le_mul_of_nonneg_right (ha I.val I.2)
            (Real.rpow_nonneg (absNorm_cast_pos I.2).le _)
      _ = (Ideal.absNorm I.val : ℝ) ^ (-c) := one_mul _
  have hsum : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      a I.val * (Ideal.absNorm I.val : ℂ) ^ (-((c : ℂ) + t * Complex.I))) :=
    Summable.of_norm_bounded hS hterm
  calc ‖idealCoefficientLSeries a ((c : ℂ) + t * Complex.I)‖
      = ‖∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          a I.val * (Ideal.absNorm I.val : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ := rfl
    _ ≤ ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          ‖a I.val * (Ideal.absNorm I.val : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, (Ideal.absNorm I.val : ℝ) ^ (-c) :=
        Summable.tsum_le_tsum hterm hsum.norm hS

private lemma integrable_lseries_line (a : Ideal (𝓞 F) → ℂ)
    (ha : ∀ I, I ≠ ⊥ → ‖a I‖ ≤ 1) {K : ℂ → ℂ} {c Y : ℝ} (hc : 1 < c) (hY : 0 < Y)
    (hK : Integrable (fun t : ℝ => K ((c : ℂ) + t * Complex.I)))
    (hKcont : Continuous fun t : ℝ => K ((c : ℂ) + t * Complex.I)) :
    Integrable (fun t : ℝ => K ((c : ℂ) + t * Complex.I) * (Y : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
      idealCoefficientLSeries a ((c : ℂ) + t * Complex.I)) := by
  have hLcont := continuous_idealCoefficientLSeries_line a ha hc
  have hS : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      (Ideal.absNorm I.val : ℝ) ^ (-c)) := by
    simpa using summable_ideal_scaled_inverse_power (F := F) c 1 hc one_pos
  have hSnn : 0 ≤ ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, (Ideal.absNorm I.val : ℝ) ^ (-c) :=
    tsum_nonneg fun I => Real.rpow_nonneg (absNorm_cast_pos I.2).le _
  refine Integrable.mono' (hK.norm.const_mul (Y ^ (-c) *
      ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, (Ideal.absNorm I.val : ℝ) ^ (-c))) ?_ ?_
  · have hcp : Continuous fun t : ℝ => (Y : ℂ) ^ (-((c : ℂ) + t * Complex.I)) :=
      Continuous.const_cpow (f := fun t : ℝ => -((c : ℂ) + t * Complex.I))
        (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
    exact ((hKcont.mul hcp).mul hLcont).aestronglyMeasurable
  · filter_upwards with t
    rw [norm_mul, norm_mul, norm_cpow_vertical hY]
    calc ‖K ((c : ℂ) + t * Complex.I)‖ * Y ^ (-c) *
          ‖idealCoefficientLSeries a ((c : ℂ) + t * Complex.I)‖
        ≤ ‖K ((c : ℂ) + t * Complex.I)‖ * Y ^ (-c) *
            (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, (Ideal.absNorm I.val : ℝ) ^ (-c)) :=
          mul_le_mul_of_nonneg_left (norm_lseries_le a ha hc t)
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hY.le _))
      _ = (Y ^ (-c) * (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
            (Ideal.absNorm I.val : ℝ) ^ (-c))) * ‖K ((c : ℂ) + t * Complex.I)‖ := by ring

private theorem countable_ideal_fubini (F : Type*) [Field F] [NumberField F] :
    Countable (Ideal (𝓞 F)) := by
  have h : (Set.univ : Set (Ideal (𝓞 F))) =
      ⋃ n : ℕ, {I | (Ideal.absNorm I : ℝ) ≤ (n : ℝ)} := by
    ext I
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    exact ⟨Ideal.absNorm I, by push_cast; exact le_refl _⟩
  rw [← Set.countable_univ_iff, h]
  exact Set.countable_iUnion fun n => (finite_ideals_absNorm_le F (n : ℝ)).countable

theorem idealCoefficientLSeries_eq_tsum_zeroBranch
    (a : Ideal (𝓞 F) → ℂ) (s : ℂ) :
    idealCoefficientLSeries a s =
      ∑' I : Ideal (𝓞 F),
        if I = ⊥ then 0 else a I * (Ideal.absNorm I : ℂ) ^ (-s) := by
  calc idealCoefficientLSeries a s
      = ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, a I.val * (Ideal.absNorm I.val : ℂ) ^ (-s) := rfl
    _ = ∑' I : Ideal (𝓞 F), ({I : Ideal (𝓞 F) | I ≠ ⊥}.indicator
          (fun I => a I * (Ideal.absNorm I : ℂ) ^ (-s))) I :=
        tsum_subtype {I : Ideal (𝓞 F) | I ≠ ⊥}
          (fun I => a I * (Ideal.absNorm I : ℂ) ^ (-s))
    _ = ∑' I : Ideal (𝓞 F),
          if I = ⊥ then 0 else a I * (Ideal.absNorm I : ℂ) ^ (-s) :=
        tsum_congr fun I => by
          by_cases h : I = ⊥ <;> simp [Set.indicator_apply, h]

theorem idealLogMellin_inverseSpectrum_interchange
    (a : Ideal (𝓞 F) → ℂ) (ha : ∀ I, I ≠ ⊥ → ‖a I‖ ≤ 1)
    (K : ℂ → ℂ) (k : ℝ → ℂ) {c Y : ℝ}
    (hc : 1 < c) (hY : 0 < Y)
    (hKcont : Continuous (fun t : ℝ => K ((c : ℂ) + t * Complex.I)))
    (hK : Complex.VerticalIntegrable K c)
    (hk : ∀ x : ℝ, 0 < x → k x = mellinInv c K x) :
    (∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      Complex.VerticalIntegrable
        (fun s => K s * (Y * (Ideal.absNorm I.val : ℝ) : ℂ) ^ (-s) * a I.val) c) ∧
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ∫ t : ℝ,
        ‖K ((c : ℂ) + t * Complex.I) *
          (Y * (Ideal.absNorm I.val : ℝ) : ℂ) ^
            (-((c : ℂ) + t * Complex.I)) * a I.val‖) ∧
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖k (Y * (Ideal.absNorm I.val : ℝ))‖) ∧
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val * k (Y * (Ideal.absNorm I.val : ℝ))‖) ∧
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      a I.val * k (Y * (Ideal.absNorm I.val : ℝ))) ∧
    Complex.VerticalIntegrable
      (fun s => K s * (Y : ℂ) ^ (-s) * idealCoefficientLSeries a s) c ∧
    Vendor.verticalIntegral c
      (fun s => K s * (Y : ℂ) ^ (-s) * idealCoefficientLSeries a s) =
      ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
        a I.val * k (Y * (Ideal.absNorm I.val : ℝ)) := by
  have hKnorm : Integrable (fun t : ℝ => ‖K ((c : ℂ) + t * Complex.I)‖) := hK.norm
  have hzpos : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      0 < Y * (Ideal.absNorm I.val : ℝ) :=
    fun I => mul_pos hY (absNorm_cast_pos I.2)
  have hsingle : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      Integrable (fun t : ℝ => K ((c : ℂ) + t * Complex.I) *
        ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I)) *
          a I.val) :=
    fun I => (integrable_vertical_summand hK hKcont (hzpos I) (ha I.val I.2)).congr
      (ae_of_all _ fun t => by simp only [Complex.ofReal_mul])
  have hint_le : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      (∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I) *
          ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I)) *
            a I.val‖) ≤
        (Y * (Ideal.absNorm I.val : ℝ)) ^ (-c) *
          ∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I)‖ := by
    intro I
    have h := norm_integral_vertical_summand_le hK (hzpos I) (ha I.val I.2)
    rw [show (∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I) *
          ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I)) *
            a I.val‖) = (∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I) *
          (((Y * (Ideal.absNorm I.val : ℝ) : ℝ)) : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
            a I.val‖) from by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [Complex.ofReal_mul]]
    exact h
  have hsum_int : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I) *
        ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I)) *
          a I.val‖) :=
    Summable.of_nonneg_of_le (fun I => integral_nonneg fun t => norm_nonneg _) hint_le
      (Summable.mul_right _ (summable_ideal_scaled_inverse_power (F := F) c Y hc hY))
  have hk_bound : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      ‖k (Y * (Ideal.absNorm I.val : ℝ))‖ ≤
        (1 / (2 * Real.pi)) * ((Y * (Ideal.absNorm I.val : ℝ)) ^ (-c) *
          ∫ t : ℝ, ‖K ((c : ℂ) + t * Complex.I)‖) := by
    intro I
    rw [hk _ (hzpos I)]
    exact norm_mellinInv_le hK (hzpos I)
  have hsum_k : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖k (Y * (Ideal.absNorm I.val : ℝ))‖) :=
    Summable.of_nonneg_of_le (fun I => norm_nonneg _) hk_bound
      (Summable.mul_left _ (Summable.mul_right _
        (summable_ideal_scaled_inverse_power (F := F) c Y hc hY)))
  have hsum_ak : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val * k (Y * (Ideal.absNorm I.val : ℝ))‖) :=
    Summable.of_nonneg_of_le (fun I => norm_nonneg _)
      (fun I => by
        rw [norm_mul]
        have h1 : ‖a I.val‖ ≤ 1 := ha I.val I.2
        have h2 : 0 ≤ ‖k (Y * (Ideal.absNorm I.val : ℝ))‖ := norm_nonneg _
        nlinarith [h1, h2])
      hsum_k
  have hsum_a : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      a I.val * k (Y * (Ideal.absNorm I.val : ℝ))) := Summable.of_norm hsum_ak
  have hvert : Complex.VerticalIntegrable
      (fun s => K s * (Y : ℂ) ^ (-s) * idealCoefficientLSeries a s) c := by
    rw [Complex.VerticalIntegrable]
    exact integrable_lseries_line a ha hc hY hK hKcont

  have hpoint : ∀ t : ℝ,
      K ((c : ℂ) + t * Complex.I) * (Y : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
        idealCoefficientLSeries a ((c : ℂ) + t * Complex.I)
      = ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          K ((c : ℂ) + t * Complex.I) *
            ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I)) *
              a I.val := by
    intro t
    set s : ℂ := (c : ℂ) + t * Complex.I with hs
    have hcp : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
        (Y : ℂ) ^ (-s) * ((Ideal.absNorm I.val : ℝ) : ℂ) ^ (-s) =
          ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-s) := by
      intro I
      exact (Complex.mul_cpow_ofReal_nonneg (le_of_lt hY) (Nat.cast_nonneg _) (-s)).symm
    simp only [idealCoefficientLSeries, ← Complex.ofReal_natCast]
    rw [← tsum_mul_left (a := K s * (Y : ℂ) ^ (-s))]
    refine tsum_congr fun I => ?_
    rw [← hcp I]
    ring
  have hFubini : (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
        ∫ t : ℝ, K ((c : ℂ) + t * Complex.I) *
          ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I)) *
            a I.val) =
      ∫ t : ℝ, ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          K ((c : ℂ) + t * Complex.I) *
            ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I)) *
              a I.val := by
    haveI : Countable (Ideal (𝓞 F)) := countable_ideal_fubini F
    haveI : Countable {I : Ideal (𝓞 F) // I ≠ ⊥} := inferInstance
    exact integral_tsum_of_summable_integral_norm hsingle hsum_int

  have hterm : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ, K ((c : ℂ) + t * Complex.I) *
          ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I)) *
            a I.val) =
      a I.val * k (Y * (Ideal.absNorm I.val : ℝ)) := by
    intro I
    have hInt : (∫ t : ℝ, K ((c : ℂ) + t * Complex.I) *
          ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I)) *
            a I.val) =
        (∫ t : ℝ, ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^
            (-((c : ℂ) + t * Complex.I)) *
          K ((c : ℂ) + t * Complex.I)) * a I.val := by
      rw [← integral_mul_const (a I.val)]
      exact integral_congr_ae (ae_of_all _ fun t => by ring)
    rw [hInt, hk _ (hzpos I), Vendor.mellinInv_eq_verticalIntegral c K (hzpos I),
      Vendor.verticalIntegral]
    have : ((Y * (Ideal.absNorm I.val : ℝ) : ℝ) : ℂ) =
        (Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ) := Complex.ofReal_mul _ _
    rw [this]
    ring
  refine ⟨?_, hsum_int, hsum_k, hsum_ak, hsum_a, hvert, ?_⟩
  · intro I
    rw [Complex.VerticalIntegrable]
    exact hsingle I
  · rw [Vendor.verticalIntegral]
    have hcongr : (∫ t : ℝ, K ((c : ℂ) + t * Complex.I) * (Y : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
          idealCoefficientLSeries a ((c : ℂ) + t * Complex.I)) =
        ∫ t : ℝ, ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          K ((c : ℂ) + t * Complex.I) *
            ((Y : ℂ) * ((Ideal.absNorm I.val : ℝ) : ℂ)) ^ (-((c : ℂ) + t * Complex.I)) *
              a I.val :=
      integral_congr_ae (ae_of_all _ hpoint)
    rw [hcongr, ← hFubini, ← tsum_mul_left]
    exact tsum_congr fun I => hterm I

theorem logSpectrum_continuousOn_line {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    {H : ℂ → ℂ} (hf : Vendor.LogMellinAdmissible f δ P H) {c : ℝ} (hc : 1 < c) :
    Continuous fun t : ℝ => H ((c : ℂ) + (t : ℂ) * Complex.I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hre : -δ < ((c : ℂ) + (t : ℂ) * Complex.I).re := by
    have : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
    rw [this]; linarith [hf.delta_pos, hc]
  have hne : ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
    rw [h] at this
    simp at this
    linarith
  have hg : ContinuousAt (fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) t := by fun_prop
  exact (hf.differentiableAt _ hre hne).continuousAt.comp'
    (f := fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) hg

theorem logSpectrum_verticalIntegrable {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    {H : ℂ → ℂ} (hf : Vendor.LogMellinAdmissible f δ P H) {c : ℝ} (hc : 1 < c) :
    Complex.VerticalIntegrable H c := by
  obtain ⟨C, hC0, hCbound⟩ := hf.rapid_vertical_decay c c (by linarith [hf.delta_pos]) le_rfl 2
  have hline := logSpectrum_continuousOn_line hf hc
  have hcontψ : ContinuousOn (fun y : ℝ => (1 + |y|)^2 * ‖H ((c : ℂ) + (y : ℂ) * Complex.I)‖)
      (Set.Icc (-1) 1) :=
    (((continuous_const.add continuous_abs).pow 2).mul hline.norm).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hcontψ
  have hboundD : ∀ y : ℝ, ‖H ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      max C M * (1 + |y|) ^ (-(2:ℝ)) := by
    intro y
    have hpos : (0:ℝ) ≤ (1 + |y|) ^ (-(2:ℝ)) := by positivity
    rcases le_total 1 |y| with hle | hle
    · have hy := hCbound c y le_rfl le_rfl hle
      have hBpos : 0 < (1 + |y|)^2 := by positivity
      have h1 : ‖H ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + |y|)^2 :=
        (le_div_iff₀ hBpos).mpr (by rw [mul_comm]; exact hy)
      have h2 : C / (1 + |y|)^2 = C * (1 + |y|) ^ (-(2:ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg (by positivity)]
        norm_num
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C M) hpos)
    · have hmem : y ∈ Set.Icc (-1) 1 := by
        rw [Set.mem_Icc]
        have := abs_le.mp hle
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have hy := hM y hmem
      have hy' : (1 + |y|)^2 * ‖H ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := by
        have hnn : 0 ≤ (1 + |y|)^2 * ‖H ((c : ℂ) + (y : ℂ) * Complex.I)‖ := by positivity
        simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hy
      have hBpos : 0 < (1 + |y|)^2 := by positivity
      have h1 : ‖H ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M / (1 + |y|)^2 :=
        (le_div_iff₀ hBpos).mpr (by rw [mul_comm]; exact hy')
      have h2 : M / (1 + |y|)^2 = M * (1 + |y|) ^ (-(2:ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg (by positivity)]
        norm_num
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right C M) hpos)
  refine Integrable.mono'
    ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)).const_mul (max C M))
    hline.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  simpa only [Real.norm_eq_abs] using hboundD y

theorem logSource_mellinConvergent {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    {H : ℂ → ℂ} (hf : Vendor.LogMellinAdmissible f δ P H) {c : ℝ} (hc : 1 < c) :
    MellinConvergent f (c : ℂ) := by
  have hpow : ContinuousOn (fun t : ℝ => (t:ℂ)^((c:ℂ)-1)) (Set.Ioi 0) :=
    fun t ht => (Complex.continuousAt_ofReal_cpow_const t ((c:ℂ)-1) (Or.inr (ne_of_gt ht))).continuousWithinAt
  have hPint : IntegrableOn (fun t : ℝ => (t:ℂ)^((c:ℂ)-1) * P.eval (Real.log t : ℂ)) (Set.Ioo 0 1) := by
    have hTP := (Vendor.truncatedLogPolynomial_mellinConvergent P (c:ℂ)
      (by simp only [Complex.ofReal_re]; linarith)).mono_set (Set.Ioo_subset_Ioi_self (b := (0:ℝ)) (a := 1))
    refine hTP.congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp [Vendor.truncatedLogPolynomial, ht.1, ht.2, smul_eq_mul]
  have hGint : IntegrableOn (fun t : ℝ => (t:ℂ)^((c:ℂ)-1) * (f t - P.eval (Real.log t : ℂ)))
      (Set.Ioo 0 1) := by
    obtain ⟨C, hC0, hCbound⟩ := hf.origin_remainder 0
    have hdom : IntegrableOn (fun t : ℝ => C * t^(c-1+δ)) (Set.Ioo 0 1) := by
      have hbase : IntegrableOn (fun t : ℝ => t^(c-1+δ)) (Set.Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith [hf.delta_pos])
      exact hbase.integrable.const_mul C
    refine Integrable.mono' hdom ?_ ?_
    · have hlog : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Ioi 0) :=
        Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono (by intro x hx; simpa using ne_of_gt hx))
      have hPlog : ContinuousOn (fun t : ℝ => P.eval (Real.log t : ℂ)) (Set.Ioi 0) :=
        (Polynomial.continuous P).comp_continuousOn hlog
      have hgc : ContinuousOn (fun t : ℝ => f t - P.eval (Real.log t : ℂ)) (Set.Ioi 0) :=
        hf.contDiffOn.continuousOn.sub hPlog
      exact ((hpow.mul hgc).mono (Set.Ioo_subset_Ioi_self (b := (0:ℝ)) (a := 1))).aestronglyMeasurable
        measurableSet_Ioo
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have ht1 : 0 < t := ht.1
      have htle : t ≤ 1 := ht.2.le
      have hnorm : ‖(t:ℂ)^((c:ℂ)-1)‖ = t^(c-1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht1]; simp
      have hb := hCbound t ht1 htle
      simp only [Vendor.EulerIter_zero] at hb
      calc ‖(t:ℂ)^((c:ℂ)-1) * (f t - P.eval (Real.log t : ℂ))‖
          = ‖(t:ℂ)^((c:ℂ)-1)‖ * ‖f t - P.eval (Real.log t : ℂ)‖ := norm_mul _ _
        _ ≤ t^(c-1) * (C * t^δ) := by
            rw [hnorm]
            exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ = C * t^(c-1+δ) := by
            rw [Real.rpow_add ht1]; ring
  have hFint : IntegrableOn (fun t : ℝ => (t:ℂ)^((c:ℂ)-1) * f t) (Set.Ici 1) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (c + 1)
    have hnc : c < (n:ℝ) := by linarith
    obtain ⟨C, hC0, hCbound⟩ := hf.rapid_decay 0 n
    have hdom : IntegrableOn (fun t : ℝ => C * t^(c-1-(n:ℝ))) (Set.Ici 1) := by
      have hbase : IntegrableOn (fun t : ℝ => t^(c-1-(n:ℝ))) (Set.Ici 1) :=
        (integrableOn_Ici_iff_integrableOn_Ioi (f := fun t : ℝ => t^(c-1-(n:ℝ))) (b := 1)).mpr
          (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      exact hbase.integrable.const_mul C
    refine Integrable.mono' hdom ?_ ?_
    · have hfc : ContinuousOn (fun t : ℝ => f t) (Set.Ioi 0) := hf.contDiffOn.continuousOn
      exact ((hpow.mul hfc).mono (by intro x hx; exact lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx))).aestronglyMeasurable
        measurableSet_Ici
    · rw [ae_restrict_iff' measurableSet_Ici]
      refine Filter.Eventually.of_forall fun t ht => ?_
      have ht1 : 1 ≤ t := ht
      have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hnorm : ‖(t:ℂ)^((c:ℂ)-1)‖ = t^(c-1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp
      have hb := hCbound t ht1
      simp only [Vendor.EulerIter_zero] at hb
      calc ‖(t:ℂ)^((c:ℂ)-1) * f t‖
          = ‖(t:ℂ)^((c:ℂ)-1)‖ * ‖f t‖ := norm_mul _ _
        _ ≤ t^(c-1) * (C * t^(-(n:ℝ))) := by
            rw [hnorm]
            exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ = C * t^(c-1-(n:ℝ)) := by
            rw [show c - 1 - (n:ℝ) = (c-1) + (-(n:ℝ)) by ring, Real.rpow_add hpos]; ring
  have hnear : IntegrableOn (fun t : ℝ => (t:ℂ)^((c:ℂ)-1) * f t) (Set.Ioo 0 1) := by
    refine (hPint.add hGint).congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp only [Pi.add_apply]
    ring
  have hsub : Set.Ioi (0:ℝ) ⊆ Set.Ioo 0 1 ∪ Set.Ici 1 := by
    intro t ht
    rcases lt_or_ge t 1 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  exact (hnear.union hFint).mono_set hsub

theorem idealLogMellin_source_interchange
    (a : Ideal (𝓞 F) → ℂ) (ha : ∀ I, I ≠ ⊥ → ‖a I‖ ≤ 1)
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}
    (hf : Vendor.LogMellinAdmissible f δ P H)
    {X c : ℝ} (hX : 0 < X) (hc : 1 < c) :
    Complex.VerticalIntegrable
      (fun s => H s * (X : ℂ) ^ s * idealCoefficientLSeries a s) c ∧
    Vendor.verticalIntegral c
      (fun s => H s * (X : ℂ) ^ s * idealCoefficientLSeries a s) =
      ∑' I : Ideal (𝓞 F), idealMellinWeight a f X I := by
  have hline := logSpectrum_continuousOn_line hf hc
  have hVIH := logSpectrum_verticalIntegrable hf hc
  have hMC := logSource_mellinConvergent hf hc

  have hVI_mellin : Complex.VerticalIntegrable (mellin f) c := by
    refine hVIH.congr (Filter.Eventually.of_forall fun y => ?_)
    exact hf.eq_mellin _ (by simp; linarith)

  have hk : ∀ x : ℝ, 0 < x → f x = mellinInv c H x := by
    intro x hx
    have hfx : mellinInv c (mellin f) x = f x :=
      mellinInv_mellin_eq c f hx hMC hVI_mellin
        ((hf.contDiffOn.contDiffAt (Ioi_mem_nhds hx)).continuousAt)
    have hsame : mellinInv c H x = mellinInv c (mellin f) x := by
      simp only [mellinInv]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      rw [hf.eq_mellin _ (by simp; linarith)]
    rw [hsame, hfx]

  have hcpow : ∀ s : ℂ, (((X⁻¹ : ℝ) : ℂ)) ^ (-s) = (X : ℂ) ^ s := by
    intro s
    have harg : (X : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hX.le]; exact Real.pi_ne_zero.symm
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv]
  obtain ⟨-, -, -, -, -, hVI, hVeq⟩ :=
    idealLogMellin_inverseSpectrum_interchange a ha H f (Y := X⁻¹) hc (by positivity) hline hVIH hk
  refine ⟨?_, ?_⟩
  · refine hVI.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hcpow]
  · have hfun : (fun s => H s * (X : ℂ) ^ s * idealCoefficientLSeries a s)
        = (fun s => H s * (((X⁻¹ : ℝ) : ℂ)) ^ (-s) * idealCoefficientLSeries a s) := by
      funext s
      rw [hcpow s]
    rw [hfun, hVeq]
    change ∑' (I : ↑({I : Ideal (𝓞 F) | I ≠ ⊥})),
        (fun J : Ideal (𝓞 F) => a J * f (X⁻¹ * ↑(Ideal.absNorm J))) ↑I =
      ∑' I : Ideal (𝓞 F), idealMellinWeight a f X I
    rw [tsum_subtype ({I : Ideal (𝓞 F) | I ≠ ⊥})
      (fun J : Ideal (𝓞 F) => a J * f (X⁻¹ * ↑(Ideal.absNorm J)))]
    apply tsum_congr
    intro I
    rw [idealMellinWeight, Set.indicator_apply]
    by_cases hI : I = ⊥
    · simp [hI]
    · simp [hI, inv_mul_eq_div]

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.PrincipalMellinResidues
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical Topology ContDiff
open Filter

namespace DedekindZetaZeroFree.LargeSieve

def principalMellinIntegrand {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) (Q : ℂ → ℂ) (X : ℝ) (s : ℂ) : ℂ :=
  (X : ℂ) ^ s * (principalDiscriminant F : ℂ) ^ (-s / 2) *
    (Complex.Gammaℂ s)⁻¹ ^ (principalComplexPlaces F - 1) * Q s * data.E s /
      (s * (s - 1))

def principalMellinResidueOne {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) (Q : ℂ → ℂ) (X : ℝ) : ℂ :=
  (X : ℂ) * (Complex.Gammaℂ 1 * Q 1) * data.E 1 /
    ((Real.sqrt (principalDiscriminant F) : ℂ) *
      Complex.Gammaℂ 1 ^ principalComplexPlaces F)

def principalMellinResidueZero {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) (h : ℝ → ℂ) : ℂ :=
  if principalComplexPlaces F = 1 then -(data.E 1) * h 0 / 2 else 0

 def principalNumerator {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) (Q : ℂ → ℂ) (X : ℝ) (s : ℂ) : ℂ :=
  (X : ℂ) ^ s * (principalDiscriminant F : ℂ) ^ (-s / 2) *
    (Complex.Gammaℂ s)⁻¹ ^ (principalComplexPlaces F - 1) * Q s * data.E s

private lemma numerator_diff {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) (Q : ℂ → ℂ) (hQ : Differentiable ℂ Q)
    (X : ℝ) (hX : 0 < X) : Differentiable ℂ (principalNumerator data Q X) := by
  have hD : (principalDiscriminant F : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (principalDiscriminant_pos F))
  have h1 := differentiable_id.const_cpow (c := (X : ℂ))
    (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))
  have h2 := (differentiable_neg.div_const (2 : ℂ)).const_cpow (Or.inl hD)
  exact (((h1.mul h2).mul (Complex.differentiable_Gammaℂ_inv.pow _)).mul hQ).mul
    data.E_differentiable

private lemma numerator_zero {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (data : PrincipalHeckeData F)
    (h : ℝ → ℂ) (Q : ℂ → ℂ) (hQ0 : Q 0 = h 0 / 2) (X : ℝ) :
    principalNumerator data Q X 0 / ((0 : ℂ) - 1) =
      principalMellinResidueZero data h := by
  have hr := principalComplexPlaces_pos F hF
  by_cases hr1 : principalComplexPlaces F = 1
  · simp [principalNumerator, principalMellinResidueZero, hr1, hQ0,
      data.E_zero_eq_one]; ring
  · have hp : principalComplexPlaces F - 1 ≠ 0 := by omega
    simp [principalNumerator, principalMellinResidueZero, hr1,
      Complex.Gammaℂ_def, Complex.Gamma_zero, zero_pow hp]

private lemma numerator_one {F : Type} [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (data : PrincipalHeckeData F)
    (Q : ℂ → ℂ) (X : ℝ) :
    principalNumerator data Q X 1 / (1 : ℂ) = principalMellinResidueOne data Q X := by
  have hr := principalComplexPlaces_pos F hF
  have hD := principalDiscriminant_pos F
  have hG : Complex.Gammaℂ 1 ≠ 0 := by simp [Real.pi_ne_zero]
  have hS : (Real.sqrt (principalDiscriminant F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'
  have hpow : (principalDiscriminant F : ℂ) ^ (-(1 : ℂ) / 2) =
      (Real.sqrt (principalDiscriminant F) : ℂ)⁻¹ := by
    rw [show -(1 : ℂ) / 2 = -((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, ← Complex.ofReal_cpow hD.le, ← Real.sqrt_eq_rpow]
  have hgpow : (Complex.Gammaℂ 1)⁻¹ ^ (principalComplexPlaces F - 1) *
      Complex.Gammaℂ 1 ^ principalComplexPlaces F = Complex.Gammaℂ 1 := by
    have he : principalComplexPlaces F = (principalComplexPlaces F - 1) + 1 := by omega
    conv_rhs => rw [← one_mul (Complex.Gammaℂ 1)]
    nth_rw 2 [he]
    rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hG, one_pow]
  simp only [principalNumerator, principalMellinResidueOne, Complex.cpow_one,
    hpow, div_one]
  apply (eq_div_iff (mul_ne_zero hS (pow_ne_zero _ hG))).mpr
  calc
    _ = (X : ℂ) * Q 1 * data.E 1 *
        ((Real.sqrt (principalDiscriminant F) : ℂ)⁻¹ *
          (Real.sqrt (principalDiscriminant F) : ℂ)) *
        ((Complex.Gammaℂ 1)⁻¹ ^ (principalComplexPlaces F - 1) *
          Complex.Gammaℂ 1 ^ principalComplexPlaces F) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hS, hgpow]; ring

theorem principalMellinIntegrand_residue_zero
    {F : Type} [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (data : PrincipalHeckeData F) (h : ℝ → ℂ) (Q : ℂ → ℂ)
    (hQ : Differentiable ℂ Q) (hQ0 : Q 0 = h 0 / 2) (X : ℝ) (hX : 0 < X) :
    Tendsto (fun s : ℂ => s * principalMellinIntegrand data Q X s)
      (𝓝[≠] (0 : ℂ)) (𝓝 (principalMellinResidueZero data h)) := by
  have hlim := ((numerator_diff data Q hQ X hX).continuous.continuousAt.tendsto).div
    (tendsto_id.sub_const (1 : ℂ)) (show (0 : ℂ) - 1 ≠ 0 by norm_num)
  rw [numerator_zero hF data h Q hQ0 X] at hlim
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_ne_nhdsWithin (show (0 : ℂ) ≠ 1 by norm_num)] with s hs0 hs1
  have hs0' : s ≠ 0 := hs0
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  change principalNumerator data Q X s / (s - 1) =
    s * (principalNumerator data Q X s / (s * (s - 1)))
  field_simp

theorem principalMellinIntegrand_residue_one
    {F : Type} [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (data : PrincipalHeckeData F) (Q : ℂ → ℂ)
    (hQ : Differentiable ℂ Q) (X : ℝ) (hX : 0 < X) :
    Tendsto (fun s : ℂ => (s - 1) * principalMellinIntegrand data Q X s)
      (𝓝[≠] (1 : ℂ)) (𝓝 (principalMellinResidueOne data Q X)) := by
  have hlim := ((numerator_diff data Q hQ X hX).continuous.continuousAt.tendsto).div
    tendsto_id (show (1 : ℂ) ≠ 0 by norm_num)
  rw [numerator_one hF data Q X] at hlim
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [eventually_ne_nhdsWithin (show (1 : ℂ) ≠ 0 by norm_num),
    self_mem_nhdsWithin] with s hs0 hs1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  change principalNumerator data Q X s / s =
    (s - 1) * (principalNumerator data Q X s / (s * (s - 1)))
  field_simp

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.MellinSpectrumRecovery
section






open MeasureTheory Set Filter Asymptotics

noncomputable section
open scoped Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

theorem fieldTransform_mellinConvergent
    (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent (fieldTransform D r h) s := by
  have hf_loc : LocallyIntegrableOn (fieldTransform D r h) (Set.Ioi 0) :=
    (fieldTransform_contDiffOn D r h hD hr hh hhc).continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  have hδ : 0 < s.re / 2 := by linarith
  obtain ⟨C, _hCpos, hbot, htop⟩ :=
    fieldTransform_euler_two_ended_bound D r h hD hr hh hhc 0 (Nat.ceil s.re + 1)
      (s.re / 2) hδ
  simp only [Vendor.EulerIter_zero] at hbot htop
  refine mellinConvergent_of_isBigO_rpow (a := (Nat.ceil s.re + 1 : ℝ)) (b := s.re / 2)
    hf_loc ?_ ?_ ?_ ?_
  · refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _)]
    simpa using htop x hx1
  · have h1 := Nat.le_ceil s.re
    have h2 : s.re < (Nat.ceil s.re : ℝ) + 1 := by linarith
    simpa using h2
  · refine IsBigO.of_bound C ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with x hx hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact hbot x hx hx1.le
  · linarith

theorem mellin_fieldTransform_eq_B
    (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (s : ℂ) (hs : 0 < s.re) :
    mellin (fieldTransform D r h) s = B D r h s := by
  let f : ℝ → ℂ := fun y => B D r h ((s.re : ℂ) + 2 * Real.pi * y * Complex.I)
  let g : ℝ → ℂ := fun u => Real.exp (-s.re * u) •
    fieldTransform D r h (Real.exp (-u))
  have hf : Integrable f := by
    have hb := B_inverse_integrable D r h hD hr hh hhc s.re 1 hs (by norm_num)
    have hb' : Integrable (fun t : ℝ => B D r h ((s.re : ℂ) + t * Complex.I)) := by
      simpa using hb
    convert hb'.comp_mul_right' (show 2 * Real.pi ≠ 0 by positivity) using 1 <;>
      simp [f, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc]
  have hfc : Continuous f :=
    (B_differentiableOn D r h hD hr hh hhc).continuousOn.comp_continuous
      (by fun_prop) (fun y => by simpa using hs)
  have hg : Integrable g := by
    have hm := fieldTransform_mellinConvergent D r h hD hr hh hhc (s.re : ℂ) hs
    have he := (integrable_comp_exp
      (fun x : ℝ => (x : ℂ) ^ ((s.re : ℂ) - 1) • fieldTransform D r h x)).mpr hm
    have heq : (fun u : ℝ => Real.exp u •
        ((Real.exp u : ℂ) ^ ((s.re : ℂ) - 1) • fieldTransform D r h (Real.exp u))) =
        (fun u : ℝ => Real.exp (s.re * u) • fieldTransform D r h (Real.exp u)) := by
      funext u
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (Real.exp_pos u).le]
      simp only [Complex.real_smul, smul_eq_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← Real.exp_add]
      congr 1
      ring
    rw [heq] at he
    simpa [g] using he.comp_neg
  have hgeq : g = FourierTransform.fourierInv f := by
    funext u
    have hx := Real.exp_pos (-u)
    have hi := mellinInv_eq_fourierInv s.re (B D r h) hx
    rw [B_mellinInv_eq D r h hD hr hh hhc s.re (Real.exp (-u)) hs hx] at hi
    dsimp [g]
    rw [fieldTransform, if_pos hx, hi]
    rw [Real.log_exp, neg_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx.le]
    rw [Real.rpow_def_of_pos hx, Real.log_exp]
    simp only [Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -s.re * u + -u * -s.re = 0 by ring]
    simp [f]
  have hFf : Integrable (FourierTransform.fourier f) := by
    have hinv : Integrable (FourierTransform.fourierInv f) := by rwa [← hgeq]
    have hn := hinv.comp_neg
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hn
  rw [mellin_eq_fourier]
  change FourierTransform.fourier g (s.im / (2 * Real.pi)) = _
  rw [hgeq, hfc.fourier_fourierInv_eq hf hFf]
  dsimp [f]
  congr 1
  rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity)]
  exact Complex.re_add_im s

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.PositiveQuadraticMass
section






noncomputable section
open scoped Classical ContDiff Topology
open Asymptotics

namespace DedekindZetaZeroFree.LargeSieve

private theorem mellinConvergent_of_contDiff_hasCompactSupport {h : ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent h s := by
  have hfc : MeasureTheory.LocallyIntegrableOn h (Set.Ioi 0) MeasureTheory.volume :=
    hh.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : h =O[Filter.atTop] (fun t : ℝ => t ^ (-(s.re + 1))) := by
    have hz : h =ᶠ[Filter.atTop] (0 : ℝ → ℂ) := by
      rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hhc
      exact hhc.filter_mono atTop_le_cocompact
    exact hz.trans_isBigO (isBigO_zero _ _)
  have hbot : h =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    have h1 : h =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) :=
      isBigO_const_of_tendsto
        (hh.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) one_ne_zero
    simpa [Real.rpow_zero] using h1
  exact mellinConvergent_of_isBigO_rpow hfc htop (by linarith) hbot hs

private theorem mellinConvergent_comp_sq {f : ℝ → ℂ} (hf : MellinConvergent f (1 / 2)) :
    MellinConvergent (fun t : ℝ => f (t ^ 2)) 1 := by
  have h2 := (MellinConvergent.comp_rpow (f := f) (s := 1) (a := 2) (by norm_num)).mpr
    (by simpa using hf)
  simpa [MellinConvergent, Complex.cpow_zero, sub_self, one_smul, Real.rpow_ofNat] using h2

private lemma Gammaℂ_half_ne_zero : Complex.Gammaℂ (1 / 2 : ℂ) ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos ?_)
  · exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  · norm_num

private lemma Gammaℂ_half_pow_mul_inv_pow_mul_div (r : ℕ) (hr : 1 ≤ r) (m : ℂ) :
    Complex.Gammaℂ (1 / 2 : ℂ) ^ r * ((Complex.Gammaℂ (1 / 2 : ℂ))⁻¹) ^ (r - 1) *
        (m / Complex.Gammaℂ (1 / 2 : ℂ)) = m := by
  have hg := Gammaℂ_half_ne_zero
  have hstep : ((Complex.Gammaℂ (1 / 2 : ℂ))⁻¹) ^ (r - 1) *
        (Complex.Gammaℂ (1 / 2 : ℂ))⁻¹ = ((Complex.Gammaℂ (1 / 2 : ℂ))⁻¹) ^ r := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  calc Complex.Gammaℂ (1 / 2 : ℂ) ^ r * ((Complex.Gammaℂ (1 / 2 : ℂ))⁻¹) ^ (r - 1) *
        (m / Complex.Gammaℂ (1 / 2 : ℂ))
      = Complex.Gammaℂ (1 / 2 : ℂ) ^ r *
          (((Complex.Gammaℂ (1 / 2 : ℂ))⁻¹) ^ (r - 1) *
            (Complex.Gammaℂ (1 / 2 : ℂ))⁻¹) * m := by
        rw [div_eq_mul_inv]; ring
    _ = Complex.Gammaℂ (1 / 2 : ℂ) ^ r * ((Complex.Gammaℂ (1 / 2 : ℂ))⁻¹) ^ r * m := by
        rw [hstep]
    _ = (Complex.Gammaℂ (1 / 2 : ℂ) * (Complex.Gammaℂ (1 / 2 : ℂ))⁻¹) ^ r * m := by
        rw [← mul_pow]
    _ = m := by rw [mul_inv_cancel₀ hg, one_pow, one_mul]

theorem B_half_eq_mellin (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    B D r h (1 / 2 : ℂ) = mellin h (1 / 2 : ℂ) := by
  have hq := Vendor.originMellinQ_eq_mellin_div_Gammaℂ h hh hhc (1 / 2 : ℂ) (by norm_num)
  rw [B, show (1 / 2 : ℂ) - 1 / 2 = 0 by norm_num, Complex.cpow_zero, one_mul,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, hq]
  exact Gammaℂ_half_pow_mul_inv_pow_mul_div r hr _

theorem compact_comp_sq_integrableOn (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    MeasureTheory.IntegrableOn (fun x : ℝ => h (x ^ 2))
      (Set.Ioi 0) MeasureTheory.volume := by
  have hm := mellinConvergent_of_contDiff_hasCompactSupport hh hhc (by norm_num : (0:ℝ) < (1 / 2 : ℂ).re)
  have h2 := mellinConvergent_comp_sq hm
  simpa [MellinConvergent, Complex.cpow_zero, sub_self, one_smul] using h2

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.SquareScalingAndOriginExpansion
section







noncomputable section
open scoped Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

private lemma deriv_comp_sq (F : ℝ → ℂ) (x : ℝ) (hF : DifferentiableAt ℝ F (x ^ 2)) :
    deriv (fun y : ℝ => F (y ^ 2)) x = deriv F (x ^ 2) * (2 * x) := by
  have hsq : HasFDerivAt (fun y : ℝ => y ^ 2) (fderiv ℝ (fun y : ℝ => y ^ 2) x) x :=
    (differentiableAt_pow 2).hasFDerivAt
  have hF' : HasFDerivAt F (fderiv ℝ F (x ^ 2)) (x ^ 2) := hF.hasFDerivAt
  have hcomp : HasFDerivAt (fun y : ℝ => F (y ^ 2))
      ((fderiv ℝ F (x ^ 2)).comp (fderiv ℝ (fun y : ℝ => y ^ 2) x)) x :=
    HasFDerivAt.comp (f := fun y : ℝ => y ^ 2) x hF' hsq
  have h1 : deriv (fun y : ℝ => F (y ^ 2)) x =
      (fderiv ℝ F (x ^ 2)) (deriv (fun y : ℝ => y ^ 2) x) := by
    show (fderiv ℝ (fun y : ℝ => F (y ^ 2)) x : ℝ → ℂ) 1 = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rfl
  have hsq' : deriv (fun y : ℝ => y ^ 2) x = 2 * x := by
    rw [deriv_pow_field 2]
    norm_num
  rw [h1, hsq', fderiv_eq_smul_deriv]
  simp only [Complex.real_smul]
  push_cast
  ring

private theorem eulerIter_contDiffOn {F : ℝ → ℂ} (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (i : ℕ) :
    ContDiffOn ℝ ∞ (Vendor.EulerIter i F) (Set.Ioi 0) := by
  induction i with
  | zero => exact hF
  | succ i ih =>
    have hderiv : ContDiffOn ℝ ∞ (deriv (Vendor.EulerIter i F)) (Set.Ioi 0) :=
      ih.deriv_of_isOpen isOpen_Ioi le_rfl
    have hlin : ContDiffOn ℝ ∞ (fun y : ℝ => (y : ℂ)) (Set.Ioi 0) :=
      Complex.ofRealCLM.contDiff.contDiffOn
    have hmul : ContDiffOn ℝ ∞
        (fun y : ℝ => (y : ℂ) * deriv (Vendor.EulerIter i F) y) (Set.Ioi 0) :=
      hlin.mul hderiv
    refine hmul.congr (fun y hy => ?_)
    exact Vendor.EulerIter_succ_of_pos i F y hy

private lemma differentiableAt_eulerIter {F : ℝ → ℂ} (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0))
    (i : ℕ) {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ (Vendor.EulerIter i F) y :=
  ((eulerIter_contDiffOn hF i).differentiableOn (by simp)).differentiableAt
    (isOpen_Ioi.mem_nhds hy)

private lemma contDiffOn_eval_log (P : Polynomial ℂ) :
    ContDiffOn ℝ ∞ (fun y : ℝ => Polynomial.eval (Real.log y : ℂ) P) (Set.Ioi 0) := by
  have hq : ContDiffOn ℝ ∞ (fun y : ℝ => ((Real.log y : ℝ) : ℂ)) (Set.Ioi 0) :=
    (Complex.ofRealCLM.contDiff.contDiffOn).comp
      ((Real.contDiffOn_log (n := ∞)).mono (fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
        exact hx.ne')) (fun y _ => Set.mem_univ _)
  have hsum : ContDiffOn ℝ ∞
      (fun y : ℝ => ∑ n ∈ P.support, P.coeff n * ((Real.log y : ℝ) : ℂ) ^ n)
      (Set.Ioi 0) :=
    ContDiffOn.sum (fun n _ => contDiffOn_const.mul (hq.pow n))
  refine hsum.congr (fun y _ => ?_)
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]

private lemma S_mono (b : ℝ) (hb : 0 < b) (N : ℕ) (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) :
    Vendor.S b N h ≤ Vendor.S b (N + 1) h := by
  unfold Vendor.S
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega)) ?_
  intro i _ _
  have hbd : BddAbove ((fun y : ℝ => ‖iteratedDeriv i h y‖) '' Set.Icc 0 b) :=
    (isCompact_Icc.image ((hh.continuous_iteratedDeriv i (by exact_mod_cast le_top)).norm)).bddAbove
  have hmem : ‖iteratedDeriv i h 0‖ ∈
      ((fun y : ℝ => ‖iteratedDeriv i h y‖) '' Set.Icc 0 b) :=
    ⟨0, ⟨le_rfl, le_of_lt hb⟩, rfl⟩
  exact le_trans (norm_nonneg _) (le_csSup hbd hmem)

private lemma eulerIter_eqOn_of_eqOn {f g : ℝ → ℂ}
    (h : Set.EqOn f g (Set.Ioi 0)) (j : ℕ) :
    Set.EqOn (Vendor.EulerIter j f) (Vendor.EulerIter j g) (Set.Ioi 0) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    intro y hy
    rw [Vendor.EulerIter_succ_of_pos j f y hy, Vendor.EulerIter_succ_of_pos j g y hy,
      ih.deriv isOpen_Ioi hy]

private lemma eulerIter_comp_sq {F : ℝ → ℂ} (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) :
    ∀ (j : ℕ) (x : ℝ), 0 < x →
      Vendor.EulerIter j (fun y : ℝ => F (y ^ 2)) x =
        (2 : ℂ) ^ j * Vendor.EulerIter j F (x ^ 2) := by
  intro j
  induction j with
  | zero => intro x hx; simp
  | succ j ih =>
    intro x hx
    have hev : (Vendor.EulerIter j (fun z : ℝ => F (z ^ 2))) =ᶠ[nhds x]
        (fun y : ℝ => (2 : ℂ) ^ j * Vendor.EulerIter j F (y ^ 2)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih y hy
    rw [Vendor.EulerIter_succ_of_pos j (fun z : ℝ => F (z ^ 2)) x hx, hev.deriv_eq,
      deriv_const_mul_field, deriv_comp_sq (Vendor.EulerIter j F) x
        (differentiableAt_eulerIter hF j (pow_pos hx 2)),
      Vendor.EulerIter_succ_of_pos j F (x ^ 2) (pow_pos hx 2)]
    generalize hd : deriv (Vendor.EulerIter j F) (x ^ 2) = d
    rw [pow_succ]
    push_cast
    ring

theorem EulerIter_fieldTransform_comp_sq_sub_originPolynomial_eq
    (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    Vendor.EulerIter j (fun y : ℝ => fieldTransform D r h (y ^ 2) -
      Polynomial.eval ((2 * Real.log y : ℝ) : ℂ) (originPolynomial D r h)) x =
        (2 : ℂ) ^ j *
          Vendor.EulerIter j (fun y : ℝ => fieldTransform D r h y -
            Polynomial.eval (Real.log y : ℂ) (originPolynomial D r h)) (x ^ 2) := by
  have hR : ContDiffOn ℝ ∞
      (fun y : ℝ => fieldTransform D r h y -
        Polynomial.eval (Real.log y : ℂ) (originPolynomial D r h)) (Set.Ioi 0) :=
    (fieldTransform_contDiffOn D r h hD hr hh hhc).sub (contDiffOn_eval_log _)
  have hEqOn : Set.EqOn
      (fun y : ℝ => fieldTransform D r h (y ^ 2) -
        Polynomial.eval ((2 * Real.log y : ℝ) : ℂ) (originPolynomial D r h))
      (fun y : ℝ => fieldTransform D r h (y ^ 2) -
        Polynomial.eval (Real.log (y ^ 2) : ℂ) (originPolynomial D r h)) (Set.Ioi 0) := by
    intro y hy
    have hlog : ((2 * Real.log y : ℝ) : ℂ) = (Real.log (y ^ 2) : ℂ) := by
      rw [Real.log_pow]; push_cast; ring
    simp only [hlog]
  rw [eulerIter_eqOn_of_eqOn hEqOn j hx]
  exact eulerIter_comp_sq hR j x hx

theorem fieldTransform_comp_sq_origin_remainder_uniform_bound
    (D : ℝ) (r : ℕ) (b δ : ℝ) (j : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (hb : 0 < b)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (N : ℕ) (C : ℝ), 0 < N ∧ 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        (∀ x : ℝ, b < x → h x = 0) →
        ∀ x : ℝ, 0 < x → x ≤ 1 →
          ‖Vendor.EulerIter j (fun y : ℝ => fieldTransform D r h (y ^ 2) -
            Polynomial.eval ((2 * Real.log y : ℝ) : ℂ) (originPolynomial D r h)) x‖ ≤
              C * Vendor.S b N h * x ^ (2 * δ) := by
  obtain ⟨N, C, hC, hbd⟩ :=
    fieldTransform_origin_remainder_uniform_bound D r b δ j hD hr hb hδ hδ1
  refine ⟨N + 1, (2 : ℝ) ^ j * C, by omega, mul_pos (pow_pos (by norm_num) j) hC, ?_⟩
  intro h hh hhc hsupp x hx hx1
  rw [EulerIter_fieldTransform_comp_sq_sub_originPolynomial_eq D r h hD hr hh hhc j x hx,
    norm_mul, norm_pow, Complex.norm_ofNat]
  have hx2 : 0 < x ^ 2 := pow_pos hx 2
  have hx21 : x ^ 2 ≤ 1 := by nlinarith
  have hb' := hbd h hh hhc hsupp (x ^ 2) hx2 hx21
  have hrpow : (x ^ 2) ^ δ = x ^ (2 * δ) := by
    rw [show x ^ 2 = x ^ (2 : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    rw [← Real.rpow_mul hx.le]
  rw [hrpow] at hb'
  have hS := S_mono b hb N h hh
  calc (2 : ℝ) ^ j * ‖Vendor.EulerIter j (fun y : ℝ => fieldTransform D r h y -
        Polynomial.eval (Real.log y : ℂ) (originPolynomial D r h)) (x ^ 2)‖
      ≤ (2 : ℝ) ^ j * (C * Vendor.S b (N + 1) h * x ^ (2 * δ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ‖Vendor.EulerIter j (fun y : ℝ => fieldTransform D r h y -
              Polynomial.eval (Real.log y : ℂ) (originPolynomial D r h)) (x ^ 2)‖
            ≤ C * Vendor.S b N h * x ^ (2 * δ) := hb'
          _ ≤ C * Vendor.S b (N + 1) h * x ^ (2 * δ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hC.le)
                (Real.rpow_nonneg hx.le _)
    _ = ((2 : ℝ) ^ j * C) * Vendor.S b (N + 1) h * x ^ (2 * δ) := by ring

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.LogarithmicProductPrincipalParts
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open Filter
open scoped Classical Topology

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def HolomorphicNear (A : ℂ → ℂ) (p : ℂ) : Prop :=
  ∀ᶠ s in 𝓝 p, DifferentiableAt ℂ A s

def HasFinitePrincipalPart (M : ℂ → ℂ) (p : ℂ) (coeff : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ B : ℂ → ℂ, HolomorphicNear B p ∧
    ∀ᶠ s in nhdsWithin p ({p}ᶜ),
      M s = B s + ∑ j ∈ Finset.Icc 1 N, coeff j / (s - p) ^ j

private lemma HolomorphicNear.analyticAt' {A : ℂ → ℂ} {p : ℂ} (h : HolomorphicNear A p) :
    AnalyticAt ℂ A p := Complex.analyticAt_iff_eventually_differentiableAt.mpr h

private lemma AnalyticAt.holomorphicNear' {A : ℂ → ℂ} {p : ℂ} (h : AnalyticAt ℂ A p) :
    HolomorphicNear A p := Complex.analyticAt_iff_eventually_differentiableAt.mp h

private lemma HolomorphicNear.add' {A B : ℂ → ℂ} {p : ℂ}
    (hA : HolomorphicNear A p) (hB : HolomorphicNear B p) :
    HolomorphicNear (fun s => A s + B s) p := by
  filter_upwards [hA, hB] with s ha hb
  exact ha.add hb

private lemma HolomorphicNear.mul' {A B : ℂ → ℂ} {p : ℂ}
    (hA : HolomorphicNear A p) (hB : HolomorphicNear B p) :
    HolomorphicNear (fun s => A s * B s) p := by
  filter_upwards [hA, hB] with s ha hb
  exact ha.mul hb

private lemma HolomorphicNear.const' (c : ℂ) (p : ℂ) :
    HolomorphicNear (fun _ => c) p :=
  Filter.Eventually.of_forall fun _ => differentiableAt_const c

private lemma HolomorphicNear.const_mul' {B : ℂ → ℂ} {p : ℂ} (c : ℂ)
    (hB : HolomorphicNear B p) : HolomorphicNear (fun s => c * B s) p := by
  filter_upwards [hB] with s hs
  exact hs.const_mul c

private lemma HolomorphicNear.congr' {A B : ℂ → ℂ} {p : ℂ} (hAB : A =ᶠ[𝓝 p] B)
    (hA : HolomorphicNear A p) : HolomorphicNear B p :=
  AnalyticAt.holomorphicNear' ((analyticAt_congr hAB).mp (hA.analyticAt'))

private lemma HolomorphicNear.sub_const_comp {A : ℂ → ℂ} {p : ℂ}
    (hA : HolomorphicNear A 0) : HolomorphicNear (fun s => A (s - p)) p := by
  have hmap : Tendsto (fun s : ℂ => s - p) (𝓝 p) (𝓝 0) := by
    have h : Tendsto (fun s : ℂ => s - p) (𝓝 p) (𝓝 (p - p)) :=
      tendsto_id.sub tendsto_const_nhds
    simpa using h
  filter_upwards [hmap.eventually hA] with s hs
  exact hs.comp s (by fun_prop)

private lemma HolomorphicNear.finset_sum {ι : Type*} (K : Finset ι) {B : ι → ℂ → ℂ} {p : ℂ}
    (hB : ∀ k ∈ K, HolomorphicNear (B k) p) :
    HolomorphicNear (fun s => ∑ k ∈ K, B k s) p := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using HolomorphicNear.const' 0 p
  | insert a s ha ih =>
    have h1 : HolomorphicNear (B a) p := hB a (Finset.mem_insert_self a s)
    have h2 : HolomorphicNear (fun t => ∑ k ∈ s, B k t) p :=
      ih (fun k hk => hB k (Finset.mem_insert_of_mem hk))
    simpa [Finset.sum_insert ha] using h1.add' h2

private lemma taylor_split {g : ℂ → ℂ} {p : ℂ} (hg : HolomorphicNear g p) (n : ℕ) :
    ∃ F : ℂ → ℂ, HolomorphicNear F p ∧ ∀ᶠ s in 𝓝 p,
      g s = (∑ i ∈ Finset.range n, (iteratedDeriv i g p / (i.factorial : ℂ)) * (s - p) ^ i)
        + (s - p) ^ n * F s := by
  have hg' : AnalyticAt ℂ (fun t : ℂ => g (p + t)) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => p + t) 0 := by fun_prop
    have hgan : AnalyticAt ℂ g (p + 0) := by simpa using hg.analyticAt'
    simpa [Function.comp_def] using hgan.comp h1
  obtain ⟨F', hF'an, hF'⟩ := AnalyticAt.exists_eventuallyEq_sum_add_pow_mul hg' n
  refine ⟨fun s => F' (s - p), (AnalyticAt.holomorphicNear' hF'an).sub_const_comp, ?_⟩
  have hshift : Tendsto (fun s : ℂ => s - p) (𝓝 p) (𝓝 0) := by
    have h : Tendsto (fun s : ℂ => s - p) (𝓝 p) (𝓝 (p - p)) :=
      tendsto_id.sub tendsto_const_nhds
    simpa using h
  have hiter : ∀ i, iteratedDeriv i (fun t : ℂ => g (p + t)) 0 = iteratedDeriv i g p := by
    intro i
    simpa using congrFun (iteratedDeriv_comp_const_add i g p) 0
  filter_upwards [hshift.eventually hF'] with s hs
  rw [show p + (s - p) = s by ring] at hs
  simp only [smul_eq_mul, hiter] at hs
  have hsum : (∑ i ∈ Finset.range n, ((s - p) ^ i / (i.factorial : ℂ)) * iteratedDeriv i g p)
      = ∑ i ∈ Finset.range n, (iteratedDeriv i g p / (i.factorial : ℂ)) * (s - p) ^ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum] at hs
  exact hs

private lemma taylor_reindex (a : ℕ → ℂ) (z : ℂ) (N : ℕ) :
    (∑ i ∈ Finset.range N, a i * z ^ i) = ∑ j ∈ Finset.Icc 1 N, a (N - j) * z ^ (N - j) := by
  symm
  have hset : Finset.Icc 1 N = (Finset.range N).image (fun i => N - i) := by
    ext j
    constructor
    · intro hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_image.mpr ⟨N - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
  rw [hset]
  rw [Finset.sum_image (by
    intro x hx y hy h
    have hx' : x < N := Finset.mem_range.mp hx
    have hy' : y < N := Finset.mem_range.mp hy
    have h' : N - x = N - y := h
    omega)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < N := Finset.mem_range.mp hi
  rw [show N - (N - i) = i by omega]

private lemma div_pow_split {A : ℂ → ℂ} {p : ℂ} {N : ℕ} (hN : 1 ≤ N)
    {c : ℕ → ℂ} {F : ℂ → ℂ} (hF : HolomorphicNear F p)
    (hA : ∀ᶠ s in 𝓝 p,
      A s = (∑ j ∈ Finset.Icc 1 N, c j * (s - p) ^ (N - j)) + (s - p) ^ N * F s) :
    HasFinitePrincipalPart (fun s => A s / (s - p) ^ N) p c N := by
  refine ⟨F, hF, ?_⟩
  filter_upwards [hA.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hAs hs
  have hsp : s - p ≠ 0 := sub_ne_zero.mpr hs
  rw [hAs]
  have hterm : ∀ j ∈ Finset.Icc 1 N,
      c j * (s - p) ^ (N - j) / (s - p) ^ N = c j / (s - p) ^ j := by
    intro j hj
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    have h1 : (s - p) ^ (N - j) / (s - p) ^ N = ((s - p) ^ j)⁻¹ := by
      rw [pow_sub₀ _ hsp hjN, mul_div_cancel_left₀ ((s - p) ^ j)⁻¹ (pow_ne_zero N hsp)]
    rw [mul_div_assoc, h1, div_eq_mul_inv]
  rw [add_div, Finset.sum_div, mul_div_cancel_left₀ (F s) (pow_ne_zero N hsp),
    Finset.sum_congr rfl hterm]
  exact add_comm _ _

private lemma hasFinitePrincipalPart_of_holomorphicNear {B : ℂ → ℂ} {p : ℂ}
    (hB : HolomorphicNear B p) (N : ℕ) :
    HasFinitePrincipalPart B p (fun _ => 0) N := by
  refine ⟨B, hB, ?_⟩
  filter_upwards with s
  simp

namespace HasFinitePrincipalPart

private lemma congr_fun {M M' : ℂ → ℂ} {p : ℂ} {coeff : ℕ → ℂ} {N : ℕ}
    (h : HasFinitePrincipalPart M p coeff N) (hMM' : M =ᶠ[𝓝[≠] p] M') :
    HasFinitePrincipalPart M' p coeff N := by
  obtain ⟨B, hB, hEq⟩ := h
  exact ⟨B, hB, hMM'.symm.trans hEq⟩

private lemma congr_coeff {M : ℂ → ℂ} {p : ℂ} {coeff coeff' : ℕ → ℂ} {N : ℕ}
    (h : HasFinitePrincipalPart M p coeff N)
    (hcc : ∀ j ∈ Finset.Icc 1 N, coeff j = coeff' j) :
    HasFinitePrincipalPart M p coeff' N := by
  obtain ⟨B, hB, hEq⟩ := h
  refine ⟨B, hB, ?_⟩
  filter_upwards [hEq] with s hs
  rw [hs]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [hcc j hj]

private lemma const_mul {M : ℂ → ℂ} {p : ℂ} {coeff : ℕ → ℂ} {N : ℕ} (c : ℂ)
    (h : HasFinitePrincipalPart M p coeff N) :
    HasFinitePrincipalPart (fun s => c * M s) p (fun j => c * coeff j) N := by
  obtain ⟨B, hB, hEq⟩ := h
  refine ⟨fun s => c * B s, hB.const_mul' c, ?_⟩
  filter_upwards [hEq] with s hs
  rw [hs, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc]

private lemma add {M M' : ℂ → ℂ} {p : ℂ} {coeff coeff' : ℕ → ℂ} {N : ℕ}
    (h : HasFinitePrincipalPart M p coeff N) (h' : HasFinitePrincipalPart M' p coeff' N) :
    HasFinitePrincipalPart (fun s => M s + M' s) p (fun j => coeff j + coeff' j) N := by
  obtain ⟨B, hB, hEq⟩ := h
  obtain ⟨B', hB', hEq'⟩ := h'
  refine ⟨fun s => B s + B' s, hB.add' hB', ?_⟩
  filter_upwards [hEq, hEq'] with s hs hs'
  have hsum : (∑ j ∈ Finset.Icc 1 N, (coeff j + coeff' j) / (s - p) ^ j)
      = (∑ j ∈ Finset.Icc 1 N, coeff j / (s - p) ^ j)
        + ∑ j ∈ Finset.Icc 1 N, coeff' j / (s - p) ^ j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_div]
  rw [hs, hs', hsum]
  ring

private lemma mono {M : ℂ → ℂ} {p : ℂ} {coeff : ℕ → ℂ} {N N' : ℕ}
    (h : HasFinitePrincipalPart M p coeff N) (hNN : N ≤ N') :
    HasFinitePrincipalPart M p (fun j => if j ≤ N then coeff j else 0) N' := by
  obtain ⟨B, hB, hEq⟩ := h
  refine ⟨B, hB, ?_⟩
  filter_upwards [hEq] with s hs
  rw [hs]
  congr 1
  have hite : ∀ j, (if j ≤ N then coeff j else 0) / (s - p) ^ j
      = if j ≤ N then coeff j / (s - p) ^ j else 0 := by
    intro j; by_cases hj : j ≤ N <;> simp [hj]
  rw [show (∑ j ∈ Finset.Icc 1 N', (if j ≤ N then coeff j else 0) / (s - p) ^ j)
      = ∑ j ∈ Finset.Icc 1 N', (if j ≤ N then coeff j / (s - p) ^ j else 0) from
    Finset.sum_congr rfl fun j _ => hite j]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun j _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private lemma finset_sum {ι : Type*} (K : Finset ι) {M : ι → ℂ → ℂ}
    {p : ℂ} {coeff : ι → ℕ → ℂ} {N : ℕ}
    (h : ∀ k ∈ K, HasFinitePrincipalPart (M k) p (coeff k) N) :
    HasFinitePrincipalPart (fun s => ∑ k ∈ K, M k s) p (fun j => ∑ k ∈ K, coeff k j) N := by
  classical
  have hB : ∀ k, ∃ B : ℂ → ℂ, HolomorphicNear B p ∧
      (k ∈ K → ∀ᶠ s in 𝓝[≠] p, M k s = B s + ∑ j ∈ Finset.Icc 1 N, coeff k j / (s - p) ^ j) := by
    intro k
    by_cases hk : k ∈ K
    · obtain ⟨B, hB1, hB2⟩ := h k hk
      exact ⟨B, hB1, fun _ => hB2⟩
    · exact ⟨0, HolomorphicNear.const' 0 p, fun hk' => absurd hk' hk⟩
  choose B hBhol hBeq using hB
  refine ⟨fun s => ∑ k ∈ K, B k s, HolomorphicNear.finset_sum K (fun k _ => hBhol k), ?_⟩
  have hall : ∀ᶠ s in 𝓝[≠] p, ∀ k ∈ K,
      M k s = B k s + ∑ j ∈ Finset.Icc 1 N, coeff k j / (s - p) ^ j :=
    (Finset.eventually_all K).mpr (fun k hk => hBeq k hk)
  filter_upwards [hall] with s hs
  rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]

end HasFinitePrincipalPart

private lemma logPrincipalPart_holomorphicNear (P : Polynomial ℂ) {p : ℂ} (hp : p ≠ 0) :
    HolomorphicNear (logPrincipalPart P) p := by
  unfold logPrincipalPart
  refine HolomorphicNear.finset_sum P.support fun k _ => ?_
  filter_upwards [isOpen_ne.mem_nhds hp] with s hs
  exact (differentiableAt_const _).div (by fun_prop) (pow_ne_zero _ hs)

private lemma cpow_const_holomorphicNear (X : ℝ) (hX : 0 < X) (p : ℂ) :
    HolomorphicNear (fun s : ℂ => (X : ℂ) ^ s) p :=
  AnalyticAt.holomorphicNear' (AnalyticAt.cpow analyticAt_const analyticAt_id (Complex.ofReal_mem_slitPlane.2 hX))

namespace LogMellinAdmissible

variable {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}

private lemma decomp (h : LogMellinAdmissible f δ P H) :
    ∃ A : ℂ → ℂ, HolomorphicNear A 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), H s = A s + logPrincipalPart P s := by
  obtain ⟨A, hAdiff, hAeq⟩ := h.holomorphic_remainder
  have hopen : {s : ℂ | -δ < s.re} ∈ 𝓝 (0 : ℂ) :=
    IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
      (by simpa using neg_lt_zero.mpr h.delta_pos)
  refine ⟨A, ?_, ?_⟩
  · filter_upwards [hopen] with s hs
    exact hAdiff s hs
  · filter_upwards [(show ∀ᶠ s in 𝓝[≠] (0 : ℂ), -δ < s.re from
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ s in 𝓝 (0:ℂ), -δ < s.re from hopen)),
      self_mem_nhdsWithin] with s hs hs0
    exact hAeq s hs hs0

private lemma holomorphicNear (h : LogMellinAdmissible f δ P H) {p : ℂ}
    (hp : -δ < p.re) (hp0 : p ≠ 0) : HolomorphicNear H p := by
  obtain ⟨A, hAdiff, hAeq⟩ := h.holomorphic_remainder
  have hopen : {s : ℂ | -δ < s.re} ∈ 𝓝 p :=
    IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hp
  have hAhol : HolomorphicNear A p :=
    (show ∀ᶠ s in 𝓝 p, -δ < s.re from hopen).mono fun s hs => hAdiff s hs
  have hsum : HolomorphicNear (fun s => A s + logPrincipalPart P s) p :=
    hAhol.add' (logPrincipalPart_holomorphicNear P hp0)
  have heq : (fun s => A s + logPrincipalPart P s) =ᶠ[𝓝 p] H := by
    filter_upwards [hopen, isOpen_ne.mem_nhds hp0] with s hs hs0
    exact (hAeq s hs hs0).symm
  exact hsum.congr' heq

end LogMellinAdmissible

theorem holomorphic_div_pow_principalPart (A : ℂ → ℂ) (p : ℂ)
    (hA : HolomorphicNear A p) (N : ℕ) (hN : 1 ≤ N) :
    HasFinitePrincipalPart (fun s => A s / (s - p) ^ N) p
      (fun j => iteratedDeriv (N - j) A p / ((N - j).factorial : ℂ)) N := by
  obtain ⟨F, hF, hFtay⟩ := taylor_split hA N
  refine div_pow_split hN hF ?_
  filter_upwards [hFtay] with s hs
  rw [hs]
  rw [taylor_reindex (fun i => iteratedDeriv i A p / (i.factorial : ℂ)) (s - p) N]

def logMellinProduct (H L : ℂ → ℂ) (X : ℝ) (s : ℂ) : ℂ :=
  H s * (X : ℂ) ^ s * L s

def logProductPrincipalCoeff (P : Polynomial ℂ) (X : ℝ) (L : ℂ → ℂ) (j : ℕ) : ℂ :=
  ∑ k ∈ P.support.filter (fun k => j ≤ k + 1),
    ((-1 : ℂ) ^ k * (k.factorial : ℂ) * P.coeff k) *
      iteratedDeriv (k + 1 - j) (fun s : ℂ => (X : ℂ) ^ s * L s) 0 /
        ((k + 1 - j).factorial : ℂ)

def logProductResidue0 (P : Polynomial ℂ) (X : ℝ) (L : ℂ → ℂ) : ℂ :=
  ∑ k ∈ P.support, (-1 : ℂ) ^ k * P.coeff k *
    iteratedDeriv k (fun s : ℂ => (X : ℂ) ^ s * L s) 0

theorem logProductPrincipalCoeff_one (P : Polynomial ℂ) (X : ℝ) (L : ℂ → ℂ) :
    logProductPrincipalCoeff P X L 1 = logProductResidue0 P X L := by
  unfold logProductPrincipalCoeff logProductResidue0
  rw [Finset.filter_true_of_mem (fun k _ => by omega : ∀ k ∈ P.support, 1 ≤ k + 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show k + 1 - 1 = k by omega]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

theorem logMellinProduct_principalPart_zero {f : ℝ → ℂ} {δ : ℝ}
    {P : Polynomial ℂ} {H : ℂ → ℂ} (h : LogMellinAdmissible f δ P H)
    (X : ℝ) (hX : 0 < X) (L : ℂ → ℂ) (hL : HolomorphicNear L 0) :
    HasFinitePrincipalPart (logMellinProduct H L X) 0
      (logProductPrincipalCoeff P X L) (P.natDegree + 1) := by
  obtain ⟨A, hA, hAeq⟩ := h.decomp
  have hc : HolomorphicNear (fun s : ℂ => (X : ℂ) ^ s) 0 := cpow_const_holomorphicNear X hX 0
  have hG : HolomorphicNear (fun s : ℂ => (X : ℂ) ^ s * L s) 0 := hc.mul' hL
  set c : ℕ → ℂ := fun k => (-1 : ℂ) ^ k * (k.factorial : ℂ) * P.coeff k with hcdef
  have hpart2 : HasFinitePrincipalPart (fun s => logPrincipalPart P s * ((X : ℂ) ^ s * L s)) 0
      (logProductPrincipalCoeff P X L) (P.natDegree + 1) := by
    have hterms : HasFinitePrincipalPart
        (fun s => ∑ k ∈ P.support, c k * (((X : ℂ) ^ s * L s) / s ^ (k + 1))) 0
        (fun j => ∑ k ∈ P.support,
          if j ≤ k + 1 then c k *
            (iteratedDeriv (k + 1 - j) (fun s : ℂ => (X : ℂ) ^ s * L s) 0 /
              ((k + 1 - j).factorial : ℂ)) else 0)
        (P.natDegree + 1) := by
      refine HasFinitePrincipalPart.finset_sum P.support fun k hk => ?_
      have hkN : k ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
      have hbase := (holomorphic_div_pow_principalPart
        (fun s : ℂ => (X : ℂ) ^ s * L s) 0 hG (k + 1) (by omega)).const_mul (c k)
      simpa using hbase.mono (show k + 1 ≤ P.natDegree + 1 by omega)
    refine hterms.congr_fun ?_ |>.congr_coeff ?_
    · filter_upwards with s
      unfold logPrincipalPart
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hcdef]
      ring
    · intro j hj
      unfold logProductPrincipalCoeff
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hcdef]
      rw [mul_div_assoc]
  have hpart1 : HasFinitePrincipalPart (fun s => A s * ((X : ℂ) ^ s * L s)) 0
      (fun _ => 0) (P.natDegree + 1) :=
    hasFinitePrincipalPart_of_holomorphicNear (hA.mul' hG) _
  have hmain := hpart1.add hpart2
  refine hmain.congr_fun ?_ |>.congr_coeff ?_
  · filter_upwards [hAeq] with s hs
    rw [logMellinProduct, hs]
    ring
  · intro j hj
    simp

theorem logMellinProduct_principalPart_one {f : ℝ → ℂ} {δ : ℝ}
    {P : Polynomial ℂ} {H : ℂ → ℂ} (h : LogMellinAdmissible f δ P H)
    (X : ℝ) (hX : 0 < X) (L : ℂ → ℂ) (κ : ℂ)
    (hL : HasFinitePrincipalPart L 1 (fun _ => κ) 1) :
    HasFinitePrincipalPart (logMellinProduct H L X) 1
      (fun _ => κ * (X : ℂ) * H 1) 1 := by
  obtain ⟨BL, hBL, hLeq⟩ := hL
  have hH : HolomorphicNear H 1 :=
    h.holomorphicNear (by simp only [Complex.one_re]; linarith [h.delta_pos]) one_ne_zero
  have hc : HolomorphicNear (fun s : ℂ => (X : ℂ) ^ s) 1 := cpow_const_holomorphicNear X hX 1
  have hG : HolomorphicNear (fun s : ℂ => H s * (X : ℂ) ^ s) 1 := hH.mul' hc
  obtain ⟨F, hF, hFtay⟩ := taylor_split hG 1
  refine ⟨fun s => (H s * (X : ℂ) ^ s) * BL s + κ * F s, ?_, ?_⟩
  · exact (hG.mul' hBL).add' (hF.const_mul' κ)
  · filter_upwards [hLeq, hFtay.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with s hs hs' hs1
    have hs1' : L s = BL s + κ / (s - 1) := by simpa using hs
    have hGs : H s * (X : ℂ) ^ s = H 1 * (X : ℂ) + (s - 1) * F s := by simpa using hs'
    have hsne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [logMellinProduct, hs1', hGs]
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one]
    field_simp
    ring

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.LogarithmicIdealSummability
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def logIdealTerm {F : Type*} [Field F] [NumberField F]
    (a : Ideal (𝓞 F) → ℂ) (f : ℝ → ℂ) (X : ℝ) (I : Ideal (𝓞 F)) : ℂ :=
  if I = ⊥ then 0 else a I * f ((Ideal.absNorm I : ℝ) / X)

theorem logIdealTerm_summable_of_envelope {F : Type*} [Field F] [NumberField F]
    (a : Ideal (𝓞 F) → ℂ) (ha : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ‖a I‖ ≤ 1)
    (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Ioi 0))
    (hdecay : ∃ A C : ℝ, 1 < A ∧ 0 ≤ C ∧
      ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ C * Real.rpow x (-A))
    (X : ℝ) (hX : 0 < X) :
    Summable (fun I : Ideal (𝓞 F) => ‖logIdealTerm a f X I‖) ∧
      Summable (logIdealTerm a f X) := by
  classical
  obtain ⟨A, C, hA, hC0, hdec⟩ := hdecay

  set S : Set (Ideal (𝓞 F)) := {I | (Ideal.absNorm I : ℝ) ≤ max 1 X} with hSdef
  have hSfin : S.Finite := DedekindZetaZeroFree.LargeSieve.finite_ideals_absNorm_le F (max 1 X)
  have hSmem : ∀ I : Ideal (𝓞 F), I ∈ S ↔ (Ideal.absNorm I : ℝ) ≤ max 1 X :=
    fun I => Iff.rfl

  have hhead : Summable (fun I : Ideal (𝓞 F) =>
      if I ∈ S then ‖logIdealTerm a f X I‖ else 0) := by
    refine ((summable_subtype_iff_indicator (s := S)
      (f := fun I : Ideal (𝓞 F) => ‖logIdealTerm a f X I‖)).mp (hSfin.summable _)).congr ?_
    intro I
    rw [Set.indicator_apply]

  have henv : Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-A)) :=
    DedekindZetaZeroFree.LargeSieve.summable_ideal_inverse_power F A hA
  have hg : Summable (fun I : Ideal (𝓞 F) =>
      (if I ∈ S then ‖logIdealTerm a f X I‖ else 0)
        + (C * X ^ A) * (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-A))) :=
    hhead.add (Summable.mul_left (C * X ^ A) henv)

  have hbound : ∀ I : Ideal (𝓞 F), ‖logIdealTerm a f X I‖ ≤
      (if I ∈ S then ‖logIdealTerm a f X I‖ else 0)
        + (C * X ^ A) * (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-A)) := by
    intro I
    by_cases hI : I ∈ S
    · have hnn : (0 : ℝ) ≤
          (C * X ^ A) * (if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-A)) := by
        refine mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (le_of_lt hX) A)) ?_
        split_ifs with h
        · exact le_rfl
        · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [if_pos hI]
      linarith [norm_nonneg (logIdealTerm a f X I)]
    ·
      have hlt : max 1 X < (Ideal.absNorm I : ℝ) := by
        by_contra h
        push Not at h
        exact hI ((hSmem I).mpr h)
      have hNI1 : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) :=
        le_trans (le_max_left 1 X) (le_of_lt hlt)
      have hIne : I ≠ ⊥ := by
        intro hb
        rw [hb, Ideal.absNorm_bot, Nat.cast_zero] at hNI1
        linarith
      have hXlt : X < (Ideal.absNorm I : ℝ) := lt_of_le_of_lt (le_max_right 1 X) hlt
      have hratio : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) / X :=
        (one_le_div hX).mpr (le_of_lt hXlt)
      have henvI := hdec ((Ideal.absNorm I : ℝ) / X) hratio
      have hdiv : ((Ideal.absNorm I : ℝ) / X) ^ (-A)
          = (Ideal.absNorm I : ℝ) ^ (-A) * X ^ A := by
        rw [Real.div_rpow (Nat.cast_nonneg _) (le_of_lt hX) (-A),
          Real.rpow_neg (le_of_lt hX) A, div_eq_mul_inv, inv_inv]
      simp only [if_neg hI, zero_add, logIdealTerm, if_neg hIne, norm_mul]
      calc ‖a I‖ * ‖f ((Ideal.absNorm I : ℝ) / X)‖
          ≤ 1 * (C * ((Ideal.absNorm I : ℝ) / X) ^ (-A)) :=
            mul_le_mul (ha I hIne) henvI (norm_nonneg _) (by norm_num)
        _ = (C * X ^ A) * (Ideal.absNorm I : ℝ) ^ (-A) := by
            rw [one_mul, hdiv]; ring
  have hmain : Summable (logIdealTerm a f X) := Summable.of_norm_bounded hg hbound
  exact ⟨hmain.norm, hmain⟩

theorem logIdealTerm_summable {F : Type*} [Field F] [NumberField F]
    (a : Ideal (𝓞 F) → ℂ) (ha : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ‖a I‖ ≤ 1)
    {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} (hf : LogMellinPhysical f δ P)
    (X : ℝ) (hX : 0 < X) :
    Summable (fun I : Ideal (𝓞 F) => ‖logIdealTerm a f X I‖) ∧
      Summable (logIdealTerm a f X) := by
  obtain ⟨C, hC0, hC⟩ := hf.rapid_decay 0 2
  refine logIdealTerm_summable_of_envelope a ha f hf.contDiffOn.continuousOn
    ⟨2, C, by norm_num, hC0, fun x hx => ?_⟩ X hX
  have h := hC x hx
  simpa using h

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.ReflectedDualCutoffTail
section







noncomputable section
open scoped NumberField Classical

namespace DedekindZetaZeroFree.LargeSieve.ReflectedTails

def dualCutoffSummand (F : Type*) [Field F] [NumberField F]
    (k : ℝ → ℂ) (T L : ℝ) (d b : Ideal (𝓞 F)) : ℂ :=
  if b ≠ ⊥ ∧ L < (Ideal.absNorm b : ℝ)
  then k (T * (Ideal.absNorm b : ℝ) / (Ideal.absNorm d : ℝ)) else 0

def dualCutoffTail (F : Type*) [Field F] [NumberField F]
    (k : ℝ → ℂ) (T L : ℝ) (D : Finset (Ideal (𝓞 F)))
    (a : Ideal (𝓞 F) → ℂ) : ℂ :=
  ∑ d ∈ D, a d * (T / (Ideal.absNorm d : ℝ) : ℂ) *
    ∑' b : Ideal (𝓞 F), dualCutoffSummand F k T L d b

end DedekindZetaZeroFree.LargeSieve.ReflectedTails

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.UniformEulerDecay
section






noncomputable section
open scoped NumberField Classical ContDiff
open MeasureTheory

namespace DedekindZetaZeroFree.LargeSieve

private lemma uniform_complex_norm_ofReal (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  rw [Complex.norm_def, Complex.normSq_ofReal, ← sq, Real.sqrt_sq_eq_abs]

private lemma uniform_norm_add_mul_I_le (c t v : ℝ) (hc0 : 0 ≤ c) (hcv : c ≤ v) (hv0 : 0 ≤ v) :
    ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤ (v + 1) * (1 + |t|) := by
  calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖
      ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |c| + |t| := by
        rw [uniform_complex_norm_ofReal, norm_mul, uniform_complex_norm_ofReal,
          Complex.norm_I, mul_one]
    _ = c + |t| := by rw [abs_of_nonneg hc0]
    _ ≤ v + |t| := by linarith
    _ ≤ (v + 1) * (1 + |t|) := by nlinarith [abs_nonneg t, hv0]

private lemma uniform_abs_rpow_neg_two_le (t : ℝ) :
    (1 + |t|) ^ (-2 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← one_div, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_nonneg t, sq_abs t, sq_nonneg t]

private lemma uniform_integrable_one_add_abs_rpow_neg_two :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) := by
  simpa using (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp))

private lemma uniform_integral_one_add_abs_rpow_neg_two_le :
    ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ) ≤ 2 * Real.pi := by
  have h := integral_mono_of_nonneg (μ := volume)
    (Filter.Eventually.of_forall (fun t => Real.rpow_nonneg (by positivity) _))
    (integrable_inv_one_add_sq.const_mul 2)
    (Filter.Eventually.of_forall (fun t => uniform_abs_rpow_neg_two_le t))
  rwa [integral_const_mul, integral_univ_inv_one_add_sq] at h

private lemma uniform_rpow_pow_mul_inv (u : ℝ) (hu : 0 < u) (j : ℕ) :
    u ^ j * (u ^ (j + 2))⁻¹ = u ^ (-2 : ℝ) := by
  rw [← Real.rpow_natCast u j, ← Real.rpow_natCast u (j + 2), ← Real.rpow_neg hu.le,
    ← Real.rpow_add hu]
  push_cast
  ring_nf

private lemma uniform_jet_mul_bound (u : ℝ) (hu : 0 < u) (j : ℕ) (X Y : ℝ)
    (hXY : u ^ (j + 2) * Y ≤ X) :
    u ^ j * Y ≤ X * u ^ (-2 : ℝ) := by
  have hu2 : (0 : ℝ) < u ^ (j + 2) := by positivity
  have hY : Y ≤ X * (u ^ (j + 2))⁻¹ := by
    rw [le_mul_inv_iff₀ hu2, mul_comm]; exact hXY
  calc u ^ j * Y ≤ u ^ j * (X * (u ^ (j + 2))⁻¹) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
    _ = X * (u ^ j * (u ^ (j + 2))⁻¹) := by ring
    _ = X * u ^ (-2 : ℝ) := by rw [uniform_rpow_pow_mul_inv u hu j]

private lemma uniform_norm_mellinInv_le (c x A : ℝ) (g : ℂ → ℂ) (hx : 0 < x) (hA : 0 ≤ A)
    (hint : Integrable (fun t : ℝ =>
      (x : ℂ) ^ (-(c + (t : ℂ) * Complex.I)) * g (c + (t : ℂ) * Complex.I)))
    (hbound : ∀ t : ℝ, ‖g (c + (t : ℂ) * Complex.I)‖ ≤ A * (1 + |t|) ^ (-2 : ℝ)) :
    ‖mellinInv c g x‖ ≤ A * x ^ (-c) := by
  set F : ℝ → ℂ := fun t => (x : ℂ) ^ (-(c + (t : ℂ) * Complex.I)) * g (c + (t : ℂ) * Complex.I)
    with hF
  have hFn : ∀ t, ‖F t‖ = x ^ (-c) * ‖g (c + (t : ℂ) * Complex.I)‖ := by
    intro t
    rw [hF, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    congr 1
    simp [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re]
  have hmaj_int : Integrable (fun t : ℝ => x ^ (-c) * A * (1 + |t|) ^ (-2 : ℝ)) := by
    have h := (uniform_integrable_one_add_abs_rpow_neg_two.const_mul (x ^ (-c) * A))
    simpa [mul_assoc] using h
  have hle : ∫ t, ‖F t‖ ≤ ∫ t, x ^ (-c) * A * (1 + |t|) ^ (-2 : ℝ) := by
    apply integral_mono hint.norm hmaj_int
    intro t
    change ‖F t‖ ≤ x ^ (-c) * A * (1 + |t|) ^ (-2 : ℝ)
    rw [hFn t]
    have hxc : 0 ≤ x ^ (-c) := Real.rpow_nonneg hx.le _
    calc x ^ (-c) * ‖g (c + (t : ℂ) * Complex.I)‖
        ≤ x ^ (-c) * (A * (1 + |t|) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left (hbound t) hxc
      _ = x ^ (-c) * A * (1 + |t|) ^ (-2 : ℝ) := by ring
  have hIeq : ∫ t, x ^ (-c) * A * (1 + |t|) ^ (-2 : ℝ)
      = x ^ (-c) * A * ∫ t, (1 + |t|) ^ (-2 : ℝ) := by
    rw [← integral_const_mul]
  have hscal : ‖(1 / (2 * Real.pi) : ℝ)‖ = 1 / (2 * Real.pi) := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hInv : mellinInv c g x = (1 / (2 * Real.pi)) • ∫ t, F t := by
    rw [mellinInv]
    congr 1
  rw [hInv, norm_smul, hscal]
  calc (1 / (2 * Real.pi)) * ‖∫ t, F t‖
      ≤ (1 / (2 * Real.pi)) * ∫ t, ‖F t‖ := by
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm F) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * (x ^ (-c) * A * ∫ t, (1 + |t|) ^ (-2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← hIeq]; exact hle
    _ ≤ (1 / (2 * Real.pi)) * (x ^ (-c) * A * (2 * Real.pi)) := by
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left uniform_integral_one_add_abs_rpow_neg_two_le
            (mul_nonneg (Real.rpow_nonneg hx.le _) hA)
        · positivity
    _ = A * x ^ (-c) := by field_simp

theorem fieldTransform_uniform_euler_two_ended_bound
    (D : ℝ) (r : ℕ) (b : ℝ) (j n : ℕ) (δ : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hb : 0 < b) (hδ : 0 < δ) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        Vendor.PositiveSideSupport b h →
        (∀ x : ℝ, 0 < x → x ≤ 1 →
          ‖Vendor.EulerIter j (fieldTransform D r h) x‖ ≤
            C * Vendor.S b N h * Real.rpow x (-δ)) ∧
        (∀ x : ℝ, 1 ≤ x →
          ‖Vendor.EulerIter j (fieldTransform D r h) x‖ ≤
            C * Vendor.S b N h * Real.rpow x (-(n : ℝ))) := by
  set a : ℝ := min δ ((n : ℝ) + 1) with ha_def
  set v : ℝ := max δ ((n : ℝ) + 1) with hv_def
  have ha : 0 < a := by rw [ha_def]; exact lt_min hδ (by positivity)
  have hav : a ≤ v := by rw [ha_def, hv_def]; exact min_le_max
  have hv0 : 0 ≤ v := le_of_lt (lt_of_lt_of_le ha hav)
  obtain ⟨N, C0, hC0, hrap⟩ :=
    B_uniform_rapid_bound D r b a v (j + 2) hD hr hb ha hav
  refine ⟨N, C0 * (v + 1) ^ j, by positivity, ?_⟩
  intro h hh hhc hsupp
  have hS : 0 ≤ Vendor.S b N h := Vendor.S_nonneg b hb N h hh
  have hδmem : δ ∈ Set.Icc a v :=
    ⟨by rw [ha_def]; exact min_le_left _ _, by rw [hv_def]; exact le_max_left _ _⟩
  have hmem : ((n : ℝ) + 1) ∈ Set.Icc a v :=
    ⟨by rw [ha_def]; exact min_le_right _ _, by rw [hv_def]; exact le_max_right _ _⟩
  have hA : 0 ≤ C0 * Vendor.S b N h * (v + 1) ^ j :=
    mul_nonneg (mul_nonneg (le_of_lt hC0) hS) (by positivity)
  have step : ∀ c ∈ Set.Icc a v, ∀ x : ℝ, 0 < x →
      ‖Vendor.EulerIter j (fieldTransform D r h) x‖
        ≤ C0 * (v + 1) ^ j * Vendor.S b N h * x ^ (-c) := by
    intro c hc x hx
    have hcpos : 0 < c := lt_of_lt_of_le ha hc.1
    have hcv : c ≤ v := hc.2
    rw [EulerIter_fieldTransform_eq_mellinInv D r h hD hr hh hhc j c x hcpos hx]
    have hbnd : ∀ t : ℝ,
        ‖(-(((c : ℂ) + (t : ℂ) * Complex.I))) ^ j
            * B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C0 * Vendor.S b N h * (v + 1) ^ j) * (1 + |t|) ^ (-2 : ℝ) := by
      intro t
      have hrp := hrap h hh hhc hsupp c hc t
      have hs : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤ (v + 1) * (1 + |t|) :=
        uniform_norm_add_mul_I_le c t v (le_of_lt hcpos) hcv hv0
      have hu : 0 < 1 + |t| := by positivity
      have hnorm :
          ‖(-(((c : ℂ) + (t : ℂ) * Complex.I))) ^ j
              * B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖
            = ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ j
              * ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
        rw [norm_mul, norm_pow, norm_neg]
      rw [hnorm]
      have h1 : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ j
              * ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (v + 1) ^ j
              * ((1 + |t|) ^ j * ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖) := by
        have hsp : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ j ≤ (v + 1) ^ j * (1 + |t|) ^ j := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hs j
        calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ j
              * ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ ((v + 1) ^ j * (1 + |t|) ^ j)
                * ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖ :=
              mul_le_mul_of_nonneg_right hsp (norm_nonneg _)
          _ = (v + 1) ^ j
                * ((1 + |t|) ^ j * ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
      have h2 : (1 + |t|) ^ j * ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C0 * Vendor.S b N h) * (1 + |t|) ^ (-2 : ℝ) :=
        uniform_jet_mul_bound (1 + |t|) hu j (C0 * Vendor.S b N h)
          ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖ hrp
      calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ^ j
              * ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (v + 1) ^ j
              * ((1 + |t|) ^ j * ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖) := h1
        _ ≤ (v + 1) ^ j * ((C0 * Vendor.S b N h) * (1 + |t|) ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (C0 * Vendor.S b N h * (v + 1) ^ j) * (1 + |t|) ^ (-2 : ℝ) := by ring
    have hint : Integrable (fun t : ℝ =>
        (x : ℂ) ^ (-(c + (t : ℂ) * Complex.I))
          * ((-(((c : ℂ) + (t : ℂ) * Complex.I))) ^ j
              * B D r h ((c : ℂ) + (t : ℂ) * Complex.I))) := by
      simpa only [mul_assoc] using
        (B_euler_inverse_integrable D r h hD hr hh hhc j c x hcpos hx)
    have hmain := uniform_norm_mellinInv_le c x (C0 * Vendor.S b N h * (v + 1) ^ j)
      (fun s => (-s) ^ j * B D r h s) hx hA hint hbnd
    calc ‖mellinInv c (fun s => (-s) ^ j * B D r h s) x‖
        ≤ (C0 * Vendor.S b N h * (v + 1) ^ j) * x ^ (-c) := hmain
      _ = C0 * (v + 1) ^ j * Vendor.S b N h * x ^ (-c) := by ring
  refine ⟨?_, ?_⟩
  · intro x hx0 hx1
    simpa using step δ hδmem x hx0
  · intro x hx1
    have hlt : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx1
    calc ‖Vendor.EulerIter j (fieldTransform D r h) x‖
        ≤ C0 * (v + 1) ^ j * Vendor.S b N h * x ^ (-(((n : ℝ) + 1))) :=
          step ((n : ℝ) + 1) hmem x hlt
      _ ≤ C0 * (v + 1) ^ j * Vendor.S b N h * x ^ (-(n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.SIntegers.BallVolumesAndCovolumes
section







section

noncomputable section
open scoped Classical nonZeroDivisors WithZero Pointwise ENNReal NNReal
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS.BallMeasureBalance

attribute [local instance] PoissonS.completionMeasurable PoissonS.completionBorel

private theorem norm_lt_one_iff_le_inv_absNorm (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (x : v.adicCompletion F) :
    ‖x‖ < 1 ↔ ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ) := by
  have hq : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  by_cases hx : x = 0
  · simp [hx, (zpow_pos hq (-1)).le]
  · have hv : Valued.v x ≠ 0 :=
      (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).mpr hx
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hv, NNReal.coe_zpow]
    rw [← zpow_zero (v.asIdeal.absNorm : ℝ)]
    have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    change (v.asIdeal.absNorm : ℝ) ^ (Valued.v x).log < _ ↔
      (v.asIdeal.absNorm : ℝ) ^ (Valued.v x).log ≤ _
    rw [zpow_lt_zpow_iff_right₀ hq1, zpow_le_zpow_iff_right₀ hq1]
    omega

private theorem mem_maximalIdeal_iff_norm_lt_one (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (x : v.adicCompletionIntegers F) :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ↔
      ‖(x : v.adicCompletion F)‖ < 1 := by
  have h := Valuation.mem_maximalIdeal_iff (v.adicCompletion F)
    (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) (a := x)
  exact h.trans Valued.toNormedField.norm_lt_one_iff.symm

 noncomputable def residueEquiv (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    (RingOfIntegers F ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers F) :=
  (finitePlaceIdealResidueEquivCompletion v).trans
    (IsLocalRing.ResidueField.mapEquiv (finitePlaceCompletionIntegerRingEquiv v))

private theorem residue_card (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) =
      v.asIdeal.absNorm := by
  rw [← Nat.card_congr (residueEquiv F v).toEquiv, Ideal.absNorm_apply]
  rfl

set_option maxHeartbeats 800000 in

theorem local_ball_volume_one_step (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hfinite : μ {x | ‖x‖ ≤ 1} ≠ ⊤) :
    (v.asIdeal.absNorm : ℝ) * μ.real {x | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ)} =
      μ.real {x | ‖x‖ ≤ 1} := by
  let O := v.adicCompletionIntegers F
  let κ := IsLocalRing.ResidueField O
  letI : Finite κ := Finite.of_equiv (RingOfIntegers F ⧸ v.asIdeal)
    (residueEquiv F v).toEquiv
  letI : Fintype κ := Fintype.ofFinite κ
  let r : κ → O := fun z => (IsLocalRing.residue_surjective (R := O) z).choose
  have hr (z : κ) : IsLocalRing.residue O (r z) = z :=
    (IsLocalRing.residue_surjective (R := O) z).choose_spec
  let U : Set (v.adicCompletion F) := {x | ‖x‖ < 1}
  let a : κ → v.adicCompletion F := fun z => r z
  have hU : MeasurableSet U := by
    exact (isOpen_lt continuous_norm continuous_const).measurableSet
  have hUfin : μ U ≠ ⊤ := ne_top_of_le_ne_top hfinite
    (measure_mono (by intro x hx; exact le_of_lt (show ‖x‖ < 1 from hx)))
  have hcoset (x : v.adicCompletion F) (hx : ‖x‖ ≤ 1) (z : κ) :
      x ∈ a z +ᵥ U ↔ IsLocalRing.residue O ⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ = z := by
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hn : ‖x - a z‖ < 1 := by
        change ‖y‖ < 1 at hy
        have heq : x - a z = y := by change a z + y = x at hxy; rw [← hxy]; abel
        simpa only [heq] using hy
      have hm : (⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ : O) - r z ∈
          IsLocalRing.maximalIdeal O :=
        (mem_maximalIdeal_iff_norm_lt_one F v _).mpr hn
      have heq := (IsLocalRing.residue_eq_zero_iff _).mpr hm
      rw [map_sub, hr, sub_eq_zero] at heq
      exact heq
    · intro heq
      have hm : (⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ : O) - r z ∈
          IsLocalRing.maximalIdeal O := by
        apply (IsLocalRing.residue_eq_zero_iff _).mp
        rw [map_sub, heq, hr, sub_self]
      have hn := (mem_maximalIdeal_iff_norm_lt_one F v
        ((⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ : O) - r z)).mp hm
      refine ⟨x - a z, ?_, ?_⟩
      · exact hn
      · change a z + (x - a z) = x
        abel
  have hsub (z : κ) : a z +ᵥ U ⊆ {x : v.adicCompletion F | ‖x‖ ≤ 1} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hx
    change ‖a z + y‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_le_one_of_mem_adicCompletionIntegers v (r z).property) (le_of_lt hy))
  have hcover : {x : v.adicCompletion F | ‖x‖ ≤ 1} = ⋃ z : κ, a z +ᵥ U := by
    ext x
    constructor
    · intro hx
      apply Set.mem_iUnion.mpr
      exact ⟨IsLocalRing.residue O ⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩,
        (hcoset x hx _).mpr rfl⟩
    · intro hx
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
      exact hsub z hz
  have hdisj : Pairwise (fun z w : κ => Disjoint (a z +ᵥ U) (a w +ᵥ U)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro x hxz hxw
    have hx := hsub z hxz
    exact hzw (((hcoset x hx z).mp hxz).symm.trans ((hcoset x hx w).mp hxw))
  have hmass : μ.real {x | ‖x‖ ≤ 1} = (Nat.card κ : ℝ) * μ.real U := by
    rw [hcover, measureReal_iUnion_fintype hdisj (fun z => hU.const_vadd (a z))
      (fun z => by simpa only [measure_vadd] using hUfin)]
    simp only [Measure.real, measure_vadd, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [residue_card F v] at hmass
  rw [hmass]
  congr 2
  ext x
  exact (norm_lt_one_iff_le_inv_absNorm F v x).symm

private theorem smul_ball {K : Type*} [NormedField K] (d : Kˣ) :
    d • {x : K | ‖x‖ ≤ 1} = {x : K | ‖x‖ ≤ ‖(d : K)‖} := by
  ext x
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change ‖(d : K) * y‖ ≤ ‖(d : K)‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  · intro hx
    refine ⟨(d : K)⁻¹ * x, ?_, ?_⟩
    · change ‖(d : K)⁻¹ * x‖ ≤ 1
      rw [norm_mul, norm_inv]
      exact (inv_mul_le_iff₀ (norm_pos_iff.mpr d.ne_zero)).mpr (by simpa using hx)
    · change (d : K) * ((d : K)⁻¹ * x) = x
      rw [← mul_assoc, mul_inv_cancel₀ d.ne_zero, one_mul]

private theorem mass_scale {K : Type*} [NormedField K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] [LocallyCompactSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (d : Kˣ) :
    μ.real {x | ‖x‖ ≤ ‖(d : K)‖} = (distribHaarChar K d : ℝ) * μ.real {x | ‖x‖ ≤ 1} := by
  have hs : IsOpen {x : K | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (IsUltrametricDist.isOpen_closedBall (0 : K) (one_ne_zero : (1 : ℝ) ≠ 0))
  have h := Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen (DomMulAct.mk d • μ) μ hs
  rw [addHaarScalarFactor_smul_eq_distribHaarChar μ d] at h
  have hm : μ {x | ‖x‖ ≤ ‖(d : K)‖} = (distribHaarChar K d : ℝ≥0∞) * μ {x | ‖x‖ ≤ 1} := by
    simpa only [Measure.domSMul_apply, Equiv.symm_apply_apply, ENNReal.smul_def, smul_eq_mul, smul_ball] using h
  exact congrArg ENNReal.toReal hm |>.trans (by simp [Measure.real, ENNReal.toReal_mul])

theorem local_ball_volume (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (μv : Measure (v.adicCompletion F)) [μv.IsAddHaarMeasure]
    (h1 : μv {x | ‖x‖ ≤ 1} = ENNReal.ofReal (PoissonS.integerVolume F v)) (k : ℤ) :
    μv.real {x | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k)}
      = (v.asIdeal.absNorm : ℝ) ^ (-k) * PoissonS.integerVolume F v := by
  letI : LocallyCompactSpace (NumberField.HeightOneSpectrum.adicAbv F v).Completion :=
    AbsoluteValue.Completion.locallyCompactSpace (finitePlaceCompletionBaseMap_isometry v)
  letI : LocallyCompactSpace (v.adicCompletion F) :=
    (finitePlaceCompletionContinuousMulEquiv v).toHomeomorph.symm.isOpenEmbedding.locallyCompactSpace
  let q : ℝ := v.asIdeal.absNorm
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  have hV : 0 ≤ PoissonS.integerVolume F v := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hreal : μv.real {x | ‖x‖ ≤ 1} = PoissonS.integerVolume F v := by
    rw [Measure.real, h1, ENNReal.toReal_ofReal hV]
  have hfinite : μv {x | ‖x‖ ≤ 1} ≠ ⊤ := by rw [h1]; exact ENNReal.ofReal_ne_top
  have hs : IsOpen {x : v.adicCompletion F | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (IsUltrametricDist.isOpen_closedBall (0 : v.adicCompletion F) (one_ne_zero : (1 : ℝ) ≠ 0))
  have hmasspos : 0 < μv.real {x | ‖x‖ ≤ 1} :=
    ENNReal.toReal_pos (hs.measure_ne_zero μv ⟨0, by simp⟩) hfinite
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer F
  let π := FinitePlace.embedding v p
  have hnorm : ‖π‖ = q ^ (-1 : ℤ) := by
    have hqn : (v.asIdeal.absNorm : ℝ≥0) ≠ 0 := HeightOneSpectrum.absNorm_ne_zero v
    have hπ : (WithZero.exp (-1 : ℤ)) ≠ (0 : ℤᵐ⁰) := by simp
    rw [FinitePlace.norm_embedding', hp, WithZeroMulInt.toNNReal_neg_apply hqn hπ, NNReal.coe_zpow]
    rfl
  have hπ : π ≠ 0 := norm_pos_iff.mp (hnorm ▸ zpow_pos hq (-1))
  let d : (v.adicCompletion F)ˣ := Units.mk0 π hπ
  have hd : ‖(d : v.adicCompletion F)‖ = q ^ (-1 : ℤ) := hnorm
  have hscale := mass_scale μv d
  rw [hd] at hscale
  have hone := local_ball_volume_one_step F v μv hfinite
  change q * μv.real {x | ‖x‖ ≤ q ^ (-1 : ℤ)} = _ at hone
  rw [hscale] at hone
  have hc : (distribHaarChar (v.adicCompletion F) d : ℝ) = q ^ (-1 : ℤ) := by
    have he : q * (distribHaarChar (v.adicCompletion F) d : ℝ) = 1 := by nlinarith
    rw [zpow_neg_one]
    rw [← one_div]
    apply (eq_div_iff hq.ne').mpr
    simpa [mul_comm] using he
  have hdk : ‖((d ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ = q ^ (-k) := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hd, ← zpow_mul]
    congr 1
    omega
  have h := mass_scale μv (d ^ k)
  rw [hdk, map_zpow, NNReal.coe_zpow, hc, ← zpow_mul, hreal] at h
  convert h using 2 <;> congr 1 <;> omega

end DedekindZetaZeroFree.PoissonS.BallMeasureBalance

end

end

section

noncomputable section
open scoped Classical nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree
namespace PoissonS

attribute [local instance] completionMeasurable completionBorel

def finiteBall (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : (v : S) → ℤ) :
    Set (PoissonFinite.Space F S) :=
  {x | ∀ v : S, ‖x v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v)}

def ballFractionalIdeal (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : (v : S) → ℤ) :
    FractionalIdeal (RingOfIntegers F)⁰ F :=
  ∏ v : S, (FractionalIdeal.coeIdeal v.val.asIdeal) ^ k v

def ballArchLattice (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : (v : S) → ℤ) :
    Submodule ℤ (PoissonArch.Space F) :=
  Submodule.map
    (((NumberField.mixedEmbedding.euclidean.toMixed F).symm.toLinearMap.restrictScalars ℤ).comp
      (NumberField.mixedEmbedding F).toIntAlgHom.toLinearMap)
    ((ballFractionalIdeal F S k : Submodule (RingOfIntegers F) F).restrictScalars ℤ)

def finiteBallVolume (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : (v : S) → ℤ)
    (μ : (v : S) → Measure (v.val.adicCompletion F)) : ℝ :=
  (Measure.pi μ).real (finiteBall F S k)

def ballArchCovolume (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : (v : S) → ℤ) : ℝ :=
  ZLattice.covolume (ballArchLattice F S k) (PoissonArch.traceMeasure F)

theorem ballFractionalIdeal_ne_zero (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : (v : S) → ℤ) :
    ballFractionalIdeal F S k ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro v hv
  apply zpow_ne_zero
  exact FractionalIdeal.coeIdeal_ne_zero.mpr v.val.ne_bot

theorem ballArchLattice_eq (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : (v : S) → ℤ) :
    ballArchLattice F S k = PoissonArch.idealLattice F
      (Units.mk0 (ballFractionalIdeal F S k) (ballFractionalIdeal_ne_zero F S k)) := by
  ext y
  rw [PoissonArch.mem_idealLattice]
  change (∃ x : F, x ∈ ballFractionalIdeal F S k ∧ _ = y) ↔ _
  rfl

theorem ballArchCovolume_eq (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : (v : S) → ℤ) :
    ballArchCovolume F S k = Real.sqrt |(NumberField.discr F : ℝ)| *
      ∏ v : S, (v.val.asIdeal.absNorm : ℝ) ^ k v := by
  rw [ballArchCovolume, ballArchLattice_eq]
  rw [← PoissonArch.covolume, PoissonArch.covolume_eq_sqrt_discr_mul_absNorm]
  congr 1
  simp [ballFractionalIdeal, map_prod, map_zpow₀, FractionalIdeal.coeIdeal_absNorm]

theorem completion_secondCountable (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) : SecondCountableTopology (v.adicCompletion F) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : TopologicalSpace.SeparableSpace (v.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.denseRange_algebraMap F)
  infer_instance
attribute [local instance] completion_secondCountable

theorem completion_sigmaFinite (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure] (hnorm : LocalNormalization F S μ)
    (v : S) : SigmaFinite (μ v) := by
  letI : IsLocallyFiniteMeasure (μ v) :=
    isLocallyFiniteMeasure_of_vaddInvariant (v.val.adicCompletion F)
      (show IsOpen {x : v.val.adicCompletion F | ‖x‖ ≤ 1} from by
        simpa [Metric.closedBall, dist_zero_right] using
          IsUltrametricDist.isOpen_closedBall (0 : v.val.adicCompletion F) one_ne_zero)
      ⟨0, by simp⟩ (by rw [hnorm v]; exact ENNReal.ofReal_ne_top)
  infer_instance

theorem integerVolume_pos (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) : 0 < integerVolume F v := by
  have hqv : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast (lt_trans Nat.zero_lt_one this)
  unfold integerVolume
  exact inv_pos.mpr (Real.sqrt_pos.mpr (zpow_pos hqv _))

theorem local_ball_volume (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (μv : Measure (v.adicCompletion F)) [μv.IsAddHaarMeasure]
    (h1 : μv {x | ‖x‖ ≤ 1} = ENNReal.ofReal (integerVolume F v)) (k : ℤ) :
    μv.real {x | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k)}
      = (v.asIdeal.absNorm : ℝ) ^ (-k) * integerVolume F v := by
  exact BallMeasureBalance.local_ball_volume F v μv h1 k

theorem finiteBallVolume_eq_prod (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : (v : S) → ℤ)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure] (hnorm : LocalNormalization F S μ) :
    finiteBallVolume F S k μ = ∏ v : S,
      (μ v).real {x | ‖x‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v)} := by
  letI : ∀ v, SigmaFinite (μ v) := fun v => completion_sigmaFinite F S μ hnorm v
  unfold finiteBallVolume finiteBall
  have hset : {x : PoissonFinite.Space F S | ∀ v : S,
      ‖x v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v)} =
      Set.pi Set.univ (fun v => {x | ‖x‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v)}) := by
    ext x
    simp
  rw [hset]
  simp [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]

theorem ball_measure_balance (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (hS : ContainsDifferent F S)
    (k : (v : S) → ℤ) (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure] (hnorm : LocalNormalization F S μ) :
    0 < finiteBallVolume F S k μ ∧
    0 < ballArchCovolume F S k ∧
    ballArchCovolume F S k * finiteBallVolume F S k μ = 1 ∧
    finiteBallVolume F S k μ = (ballArchCovolume F S k)⁻¹ := by
  have hqv : ∀ v : S, (0 : ℝ) < (v.val.asIdeal.absNorm : ℝ) := by
    intro v
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v.val
    exact_mod_cast (lt_trans Nat.zero_lt_one this)

  have hvol : finiteBallVolume F S k μ =
      ∏ v : S, ((v.val.asIdeal.absNorm : ℝ) ^ (- k v) * integerVolume F v.val) := by
    rw [finiteBallVolume_eq_prod F S k μ hnorm]
    exact Finset.prod_congr rfl (fun v _ =>
      BallMeasureBalance.local_ball_volume F v.val (μ v) (hnorm v) (k v))

  have hcov := ballArchCovolume_eq F S k

  have hprod : ∏ v : S, ((v.val.asIdeal.absNorm : ℝ) ^ differentExponent F v.val).sqrt
      = Real.sqrt |(NumberField.discr F : ℝ)| :=
    BallMeasureBalance.prod_sqrt_absNorm_pow_differentExponent F S hS
  have hsqrt_pos : 0 < Real.sqrt |(NumberField.discr F : ℝ)| := by
    apply Real.sqrt_pos.mpr
    exact abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  have hP_pos : 0 < ∏ v : S, (v.val.asIdeal.absNorm : ℝ) ^ (k v) :=
    Finset.prod_pos (fun v _ => zpow_pos (hqv v) _)
  have hP_ne : (∏ v : S, (v.val.asIdeal.absNorm : ℝ) ^ (k v)) ≠ 0 := ne_of_gt hP_pos
  have h1 : (∏ v : S, (v.val.asIdeal.absNorm : ℝ) ^ (- k v))
      = (∏ v : S, (v.val.asIdeal.absNorm : ℝ) ^ (k v))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl (fun v _ => zpow_neg _ _)
  have h2 : (∏ v : S, integerVolume F v.val)
      = (Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹ := by
    have : (∏ v : S, integerVolume F v.val)
        = (∏ v : S, ((v.val.asIdeal.absNorm : ℝ) ^ differentExponent F v.val).sqrt)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      simp only [integerVolume]
    rw [this, hprod]
  have hvol' : finiteBallVolume F S k μ =
      (∏ v : S, (v.val.asIdeal.absNorm : ℝ) ^ (k v))⁻¹ *
        (Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹ := by
    rw [hvol, Finset.prod_mul_distrib, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvol]
    exact Finset.prod_pos (fun v _ => mul_pos (zpow_pos (hqv v) _) (integerVolume_pos F v.val))
  · rw [hcov]
    exact mul_pos hsqrt_pos hP_pos
  · rw [hcov, hvol']
    field_simp
  · rw [hcov, hvol', mul_inv_rev]

end PoissonS
end DedekindZetaZeroFree

end

end

end

-- Begin source: DedekindZetaZeroFree.LargeSieve.CharacterBounds.CompactWindowBalancedDilation
section








namespace DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

def normalizedFrequency (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (r : F → sIntegerRing F S) (a : F) : PoissonArch.Space F :=
  PoissonArch.traceAdapter F
    (PoissonArch.infiniteAdeleToSpace F
      (sLocalDiagonal F S (a + (r a : F))).1)

theorem compact_window_balanced_dilation
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ell : ℝ → SLocalProduct F S)
    (hell : ∀ N, ell N =
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
        (N ^ (1 / (Module.finrank ℚ F : ℝ)) •
          (1 : mixedEmbedding.mixedSpace F)), 1))
    (K : Set (SLocalProduct F S)) (hK : IsCompact K) :
    ∃ (k : (v : S) → ℤ) (R : ℝ),
      (∀ v, k v ≤ 0) ∧ 0 < R ∧
      Continuous ((PoissonS.finiteBall F S k).indicator (fun _ => (1 : ℝ))) ∧
      (∀ x ∈ K, x.2 ∈ PoissonS.finiteBall F S k ∧
        ‖PoissonArch.infiniteAdeleToSpace F x.1‖ ≤ R) ∧
      (∀ (N : ℝ) (x : SLocalProduct F S), 1 ≤ N →
        (ell N * x).2 = x.2 ∧
        PoissonArch.infiniteAdeleToSpace F (ell N * x).1 =
          N ^ (1 / (Module.finrank ℚ F : ℝ)) •
            PoissonArch.infiniteAdeleToSpace F x.1) := by
  have hb (v : S) : ∃ n : ℕ, ∀ x ∈ K,
      ‖x.2 v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ n := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (f := fun x : SLocalProduct F S => x.2 v) (by fun_prop)
    have hq : (1 : ℝ) < (v.val.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.val
    obtain ⟨n, hn⟩ := exists_nat_pow_near (le_max_right C 1) hq
    exact ⟨n + 1, fun x hx => (hC x hx).trans
      ((le_max_left C 1).trans hn.2.le)⟩
  choose n hn using hb
  let k : (v : S) → ℤ := fun v => -(n v : ℤ)
  have hcl : IsClopen (PoissonS.finiteBall F S k) := by
    have heq : PoissonS.finiteBall F S k =
        ⋂ v : S, (fun x : PoissonFinite.Space F S => x v) ⁻¹'
          Metric.closedBall 0 ((v.val.asIdeal.absNorm : ℝ) ^ (-k v)) := by
      ext x
      simp [PoissonS.finiteBall, Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    constructor
    · exact isClosed_iInter fun v => Metric.isClosed_closedBall.preimage (continuous_apply v)
    · apply isOpen_iInter_of_finite
      intro v
      apply IsOpen.preimage (continuous_apply v)
      apply IsUltrametricDist.isOpen_closedBall
      have hq : (0 : ℝ) < (v.val.asIdeal.absNorm : ℝ) := by
        exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.val))
      exact (zpow_pos hq _).ne'
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : SLocalProduct F S => PoissonArch.infiniteAdeleToSpace F x.1)
    (by fun_prop)
  refine ⟨k, max C 0 + 1, ?_, by positivity,
    hcl.continuous_indicator continuous_const, ?_, ?_⟩
  · intro v
    exact neg_nonpos.mpr (Int.natCast_nonneg _)
  · intro x hx
    constructor
    · intro v
      simpa [k] using hn v x hx
    · exact (hC x hx).trans (by linarith [le_max_left C 0])
  · intro N x hN
    rw [hell N]
    constructor
    · exact one_mul x.2
    · apply (mixedEmbedding.euclidean.toMixed F).injective
      rw [PoissonArch.infiniteAdeleToSpace_coordinates,
        (mixedEmbedding.euclidean.toMixed F).map_smul,
        PoissonArch.infiniteAdeleToSpace_coordinates]
      change InfiniteAdeleRing.ringEquiv_mixedSpace F
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
          (N ^ (1 / (Module.finrank ℚ F : ℝ)) • 1) * x.1) = _
      rw [map_mul, RingEquiv.apply_symm_apply, smul_mul_assoc, one_mul]

end
end DedekindZetaZeroFree.ProbeAdditiveGramBounds.ArithmeticGramSteps

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.TracePhaseScalarAction
section







noncomputable section
open scoped Classical SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS.ScaleShift

local instance completionMeasurable (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance completionBorel (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

def scalarAction (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (a : F) (x : Space F S) : Space F S :=
  (PoissonArch.infiniteAdeleToSpace F
    ((algebraMap F (InfiniteAdeleRing F) a) *
      (PoissonArch.infiniteAdeleToSpace F).symm x.1),
    fun v => algebraMap F (v.val.adicCompletion F) a * x.2 v)

def rawPhase (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x y : Space F S) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
      ∏ v : S, (e v (x.2 v * y.2 v) : ℂ)

end DedekindZetaZeroFree.PoissonS.ScaleShift

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.SIntegerTensorCosets
section








noncomputable section
open scoped Classical nonZeroDivisors SchwartzMap FourierTransform
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS.ScaleShift

 theorem adapter_mem_dual (F : Type) [Field F] [NumberField F]
    (I : PoissonArch.NonzeroFractionalIdeal F) (y : PoissonArch.Space F) :
    PoissonArch.traceAdapter F y ∈ PoissonArch.dualLattice (PoissonArch.idealLattice F I) ↔
      y ∈ PoissonArch.idealTraceDual F I := by
  rw [PoissonArch.dualLattice, LinearMap.BilinForm.mem_dualSubmodule]
  simp only [innerₗ_apply_apply, Submodule.mem_one]
  constructor
  · intro h x hx
    have hh := h (PoissonArch.minkowskiEmbedding F x)
      ((PoissonArch.mem_idealLattice F I _).mpr ⟨x, hx, rfl⟩)
    change ∃ n : ℤ, (n : ℝ) = _ at hh
    change ∃ n : ℤ, (n : ℝ) = _
    simpa only [real_inner_comm, ← PoissonArch.tracePairing_eq_inner] using hh
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := (PoissonArch.mem_idealLattice F I z).mp hz
    change ∃ n : ℤ, (n : ℝ) = _
    simpa only [real_inner_comm, ← PoissonArch.tracePairing_eq_inner] using (show ∃ n : ℤ, (n : ℝ) = PoissonArch.tracePairing F (PoissonArch.minkowskiEmbedding F x) y from h x hx)

 def adapterDualEquiv (F : Type) [Field F] [NumberField F]
    (I : PoissonArch.NonzeroFractionalIdeal F) :
    PoissonArch.idealLattice F (PoissonArch.codifferentIdeal F * I⁻¹) ≃
      PoissonArch.dualLattice (PoissonArch.idealLattice F I) where
  toFun y := ⟨PoissonArch.traceAdapter F y, (adapter_mem_dual F I y).mpr
    (by rw [PoissonArch.idealTraceDual_eq]; exact y.property)⟩
  invFun w := ⟨(PoissonArch.traceAdapter F).symm w, by
    change (PoissonArch.traceAdapter F).symm (w : PoissonArch.Space F) ∈
      (PoissonArch.idealLattice F (PoissonArch.codifferentIdeal F * I⁻¹) :
        Set (PoissonArch.Space F))
    rw [← PoissonArch.idealTraceDual_eq, ← adapter_mem_dual]
    simpa using w.property⟩
  left_inv y := by ext; simp
  right_inv w := by ext; simp

theorem trace_ideal_coset_poisson (F : Type) [Field F] [NumberField F]
    (I : PoissonArch.NonzeroFractionalIdeal F)
    (f : 𝓢(PoissonArch.Space F, ℂ)) (a : PoissonArch.Space F) :
    (∑' x : PoissonArch.idealLattice F I, f (a + x)) =
      (PoissonArch.covolume F I : ℂ)⁻¹ *
        ∑' y : PoissonArch.idealLattice F (PoissonArch.codifferentIdeal F * I⁻¹),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (PoissonArch.tracePairing F a y : ℂ)) *
              PoissonArch.traceFourier F f y := by
  have h := PoissonArch.poisson_summation_lattice_shift (PoissonArch.idealLattice F I) f a
  rw [← (adapterDualEquiv F I).tsum_eq] at h
  have hphase (y : PoissonArch.Space F) :
      ((𝐞 (inner ℝ a (PoissonArch.traceAdapter F y)) : Circle) : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (PoissonArch.tracePairing F a y : ℂ)) := by
    rw [← PoissonArch.tracePairing_eq_inner, Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  simp only [adapterDualEquiv, Equiv.coe_fn_mk, Subtype.coe_mk, Circle.smul_def, hphase] at h
  rw [h, PoissonArch.covolume_eq_haarScalar_mul_euclidean]
  simp only [Complex.ofReal_mul, mul_inv_rev]
  simp_rw [PoissonArch.traceFourier_eq_euclidean]
  simp only [SchwartzMap.fourier_coe, smul_eq_mul]
  simp_rw [mul_left_comm _ (PoissonArch.haarScalar F : ℂ), tsum_mul_left]
  have hn : (PoissonArch.haarScalar F : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (PoissonArch.haarScalar_pos F)
  field_simp

theorem local_valuation_ball_fourier (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (e : AddChar (v.adicCompletion F) Circle)
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hconductor : ∀ y, (∀ z : v.adicCompletion F, ‖z‖ ≤ 1 → e (z * y) = 1) ↔
      ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ differentExponent F v)
    (hnorm : μ {z | ‖z‖ ≤ 1} = ENNReal.ofReal (integerVolume F v))
    (k : ℤ) (b y : v.adicCompletion F) :
    (∫ z, (if ‖z - b‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k) then (1 : ℂ) else 0) *
      (e (-z * y) : ℂ) ∂μ) =
    (e (-b * y) : ℂ) *
      (if ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (k + differentExponent F v) then
        (((v.asIdeal.absNorm : ℝ) ^ (-k) * integerVolume F v : ℝ) : ℂ) else 0) := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (-k))
  have han : a ≠ 0 := by
    intro hz
    rw [hz, map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  have hna : ‖a‖ = (v.asIdeal.absNorm : ℝ) ^ (-k) := by
    rw [FinitePlace.norm_def, ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,
      WithZero.log_exp, NNReal.coe_zpow]
    rfl
  have hq : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one
      (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  have heq : (v.asIdeal.absNorm : ℝ) ^ (-k) * ‖y‖ ≤
      (v.asIdeal.absNorm : ℝ) ^ differentExponent F v ↔
      ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (k + differentExponent F v) := by
    rw [mul_comm ((v.asIdeal.absNorm : ℝ) ^ (-k)), ← le_div_iff₀ (zpow_pos hq _), ← zpow_sub₀ (ne_of_gt hq)]
    congr 1 <;> ring_nf
  have h := Covolume.finite_translated_ball_fourier F v e μ hconductor a han b y
  change (∫ z, (if ‖z - b‖ ≤ ‖a‖ then (1 : ℂ) else 0) * (e (-z * y) : ℂ) ∂μ) =
    (e (-b * y) : ℂ) * (if ‖a‖ * ‖y‖ ≤ (v.asIdeal.absNorm : ℝ) ^ differentExponent F v
      then ((μ {z | ‖z‖ ≤ ‖a‖}).toReal : ℂ) else 0) at h
  rw [hna] at h
  simp only [heq] at h
  rw [h]
  congr 1
  split_ifs
  · congr 1
    exact local_ball_volume F v μ hnorm k
  · rfl

theorem tensor_ball_fourier (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (hconductor : TraceConductor F S e) (hnorm : LocalNormalization F S μ)
    (f : 𝓢(PoissonArch.Space F, ℂ)) (k : S → ℤ) (b : PoissonFinite.Space F S)
    (y : Space F S) :
    fourierIntegral F S e μ
      (tensorFunction F S f (fun v z =>
        if ‖z - b v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0)) y =
      PoissonArch.traceFourier F f y.1 * (∏ v : S, (e v (-b v * y.2 v) : ℂ)) *
        (if y.2 ∈ finiteBall F S (fun v => -k v - differentExponent F v.val) then
          (finiteBallVolume F S k μ : ℂ) else 0) := by
  change fourierIntegral F S e μ (fun z => f z.1 * ∏ v : S,
    if ‖z.2 v - b v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0) y = _
  rw [fourierIntegral_tensor_factorization F S e μ hnorm (f : PoissonArch.Space F → ℂ)
    (fun v z => if ‖z - b v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0) y]
  simp_rw [local_valuation_ball_fourier F _ _ _ (hconductor _) (hnorm _)]
  rw [Finset.prod_mul_distrib]
  have hm : (finiteBallVolume F S k μ : ℂ) =
      ∏ v : S, (((v.val.asIdeal.absNorm : ℝ) ^ (-k v) * integerVolume F v.val : ℝ) : ℂ) := by
    rw [finiteBallVolume_eq_prod F S k μ hnorm]
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro v _
    exact congrArg (fun r : ℝ => (r : ℂ)) (local_ball_volume F v.val (μ v) (hnorm v) (k v))
  have hi : (∏ v : S, if ‖y.2 v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^
      (k v + differentExponent F v.val) then
        (((v.val.asIdeal.absNorm : ℝ) ^ (-k v) * integerVolume F v.val : ℝ) : ℂ) else 0) =
      if y.2 ∈ finiteBall F S (fun v => -k v - differentExponent F v.val) then
        (finiteBallVolume F S k μ : ℂ) else 0 := by
    have he (v : S) : -(-k v - differentExponent F v.val) = k v + differentExponent F v.val := by omega
    simp only [finiteBall, Set.mem_setOf_eq, he]
    by_cases hh : ∀ v : S, ‖y.2 v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (k v + differentExponent F v.val)
    · simp only [hh, if_true]
      simp only [implies_true, ↓reduceIte]
      exact hm.symm
    · rw [if_neg hh]
      push Not at hh
      obtain ⟨v, hv⟩ := hh
      exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg (not_le.mpr hv))
  rw [hi]
  ring

 def kernel (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x y : Space F S) : ℂ :=
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
        ∏ v : S, (e v (-x.2 v * y.2 v) : ℂ)
private theorem kernel_norm (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x y : Space F S) : ‖kernel F S e x y‖ = 1 := by
  simp only [kernel, norm_mul, norm_prod, Circle.norm_coe, Finset.prod_const_one, mul_one]
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]
private theorem kernel_continuous (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (y : Space F S) :
    Continuous (fun x => kernel F S e x y) := by
  unfold kernel
  apply Continuous.mul
  · rw [show (fun x : Space F S => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (PoissonArch.tracePairing F x.1 y.1 : ℂ))) = fun x =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (inner ℝ x.1 (PoissonArch.traceAdapter F y.1) : ℂ)) by
        funext x; rw [PoissonArch.tracePairing_eq_inner]]
    fun_prop
  · apply continuous_finsetProd
    intro v _
    exact continuous_subtype_val.comp ((he v).comp
      ((continuous_apply v |>.comp continuous_snd).neg.mul continuous_const))

theorem fourierIntegral_finset_sum (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    (he : ∀ v, Continuous (e v))
    {ι : Type*} (T : Finset ι) (c : ι → ℂ) (f : ι → Space F S → ℂ)
    (hf : ∀ i ∈ T, Integrable (f i) (productMeasure F S μ)) (y : Space F S) :
    fourierIntegral F S e μ (fun x => ∑ i ∈ T, c i * f i x) y =
      ∑ i ∈ T, c i * fourierIntegral F S e μ (f i) y := by
  letI : MeasurableSpace (Space F S) := Prod.instMeasurableSpace
  have hker : AEStronglyMeasurable (fun x => kernel F S e x y)
      (productMeasure F S μ) := (kernel_continuous F S e he y).aestronglyMeasurable
  have hi (i : ι) (h : i ∈ T) :
      Integrable (fun x => c i * (f i x * kernel F S e x y)) (productMeasure F S μ) :=
    ((hf i h).mul_bdd hker (Filter.Eventually.of_forall fun x => le_of_eq
      (kernel_norm F S e x y))).const_mul _
  have hk (g : Space F S → ℂ) : fourierIntegral F S e μ g y =
      ∫ x, g x * kernel F S e x y ∂productMeasure F S μ := by
    unfold fourierIntegral kernel
    simp only [mul_assoc]
  simp only [hk]
  simp_rw [Finset.sum_mul]
  simp_rw [mul_assoc]
  rw [integral_finsetSum T hi]
  simp_rw [integral_const_mul]

theorem poisson_finset_sum (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    (he : ∀ v, Continuous (e v))
    {ι : Type*} (T : Finset ι) (c : ι → ℂ) (f : ι → Space F S → ℂ)
    (hf : ∀ i ∈ T, Integrable (f i) (productMeasure F S μ))
    (hs : ∀ i ∈ T, Summable (fun m : lattice F S 1 => f i m))
    (hfs : ∀ i ∈ T, Summable (fun h : lattice F S 1 => fourierIntegral F S e μ (f i) h))
    (hp : ∀ i ∈ T, (∑' m : lattice F S 1, f i m) =
      ∑' h : lattice F S 1, fourierIntegral F S e μ (f i) h) :
    (∑' m : lattice F S 1, ∑ i ∈ T, c i * f i m) =
      ∑' h : lattice F S 1,
        fourierIntegral F S e μ (fun x => ∑ i ∈ T, c i * f i x) h := by
  simp_rw [fourierIntegral_finset_sum F S e μ he T c f hf]
  rw [Summable.tsum_finsetSum (fun i hi => (hs i hi).mul_left (c i)),
    Summable.tsum_finsetSum (fun i hi => (hfs i hi).mul_left (c i))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [tsum_mul_left, tsum_mul_left, hp i hi]

theorem tensor_uniform_ball_expansion (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (f : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) :
    ∃ (k : S → ℤ) (n : ℕ) (b : Fin n → PoissonFinite.Space F S) (c : Fin n → ℂ),
      ∀ x : Space F S, tensorFunction F S f φ x =
        ∑ j, c j * (f x.1 *
          (if ∀ v : S, (Valued.v (x.2 v - b j v) : WithZero (Multiplicative ℤ)) ≤
            WithZero.exp (-k v) then (1 : ℂ) else 0)) := by
  let ψ : PoissonFinite.Space F S → ℂ := fun x => ∏ v : S, φ v (x v)
  have hl : IsLocallyConstant ψ := by
    apply (IsLocallyConstant.iff_eventually_eq ψ).mpr
    intro x
    have h : ∀ v : S, ∀ᶠ y in nhds x, φ v (y v) = φ v (x v) := by
      intro v
      exact ((hlocal v).comp_continuous (continuous_apply v)).eventually_eq x
    filter_upwards [Filter.eventually_all.mpr h] with y hy
    exact Finset.prod_congr rfl (fun v _ => hy v)
  have hc : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_pi_infinite (fun v : S => (hsupport v).isCompact))
    intro x hx v
    apply subset_tsupport
    exact (Finset.prod_ne_zero_iff.mp hx) v (Finset.mem_univ v)
  obtain ⟨k, n, b, c, hψ⟩ := PoissonFinite.BallExpansion.exists_uniform_ball_expansion F S ψ hl hc
  refine ⟨k, n, b, c, fun x => ?_⟩
  change f x.1 * ψ x.2 = _
  rw [hψ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem ideal_le_of_counts (F : Type) [Field F] [NumberField F]
    (I J : FractionalIdeal (RingOfIntegers F)⁰ F) (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v, FractionalIdeal.count F v J ≤ FractionalIdeal.count F v I) : I ≤ J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hJ]
  have hs (A : FractionalIdeal (RingOfIntegers F)⁰ F) :
      Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (RingOfIntegers F) =>
        (FractionalIdeal.coeIdeal v.asIdeal : FractionalIdeal (RingOfIntegers F)⁰ F) ^
          FractionalIdeal.count F v A) := by
    apply Set.Finite.subset (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors A))
    intro v hv hz
    exact hv (by simp [hz])
  apply finprod_le_finprod (hs I) (hs J)
  intro v
  apply zpow_le_zpow_right_of_le_one₀ _ _ (h v)
  · exact bot_lt_iff_ne_bot.mpr (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  · exact FractionalIdeal.coeIdeal_le_one

theorem fractionalIdeal_mem_iff_valuations (F : Type) [Field F] [NumberField F]
    (I : FractionalIdeal (RingOfIntegers F)⁰ F) (hI : I ≠ 0) (x : F) :
    x ∈ I ↔ ∀ v, v.valuation F x ≤ WithZero.exp (-FractionalIdeal.count F v I) := by
  by_cases hx : x = 0
  · subst x
    simp only [FractionalIdeal.zero_mem, true_iff]
    intro v
    simp
  let P := FractionalIdeal.spanSingleton (RingOfIntegers F)⁰ x
  have hP : P ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
  have hv (v : HeightOneSpectrum (RingOfIntegers F)) :
      v.valuation F x = WithZero.exp (-FractionalIdeal.count F v P) :=
    SUnitGroup.valuation_eq_exp_neg_count (Units.mk0 x hx) v
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  constructor
  · intro h v
    rw [hv, WithZero.exp_le_exp, neg_le_neg_iff]
    exact FractionalIdeal.count_mono F v hP h
  · intro h
    apply ideal_le_of_counts F P I hP hI
    intro v
    simpa only [hv, WithZero.exp_le_exp, neg_le_neg_iff] using h v

theorem count_ballFractionalIdeal (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : S → ℤ)
    (w : HeightOneSpectrum (RingOfIntegers F)) :
    FractionalIdeal.count F w (ballFractionalIdeal F S k) =
      if h : w ∈ S then k ⟨w, h⟩ else 0 := by
  rw [ballFractionalIdeal, FractionalIdeal.count_prod]
  · simp only [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal,
      mul_ite, mul_one, mul_zero]
    by_cases h : w ∈ S
    · rw [dif_pos h]
      have he (v : S) : (v.val = w) ↔ v = ⟨w, h⟩ := by simp [Subtype.ext_iff]
      simp_rw [he]
      simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro v _
      rw [if_neg]
      intro he
      exact h (he ▸ v.property)
  · intro v _
    exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.val.ne_bot)

theorem ballFractionalIdeal_le_sIntegers (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : S → ℤ)
    {x : F} (hx : x ∈ ballFractionalIdeal F S k) :
    x ∈ (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F := by
  intro w hw
  have h := (fractionalIdeal_mem_iff_valuations F _ (ballFractionalIdeal_ne_zero F S k) x).mp hx w
  have hw' : w ∉ S := hw
  simpa [count_ballFractionalIdeal, hw'] using h

theorem dual_ballFractionalIdeal (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (hS : ContainsDifferent F S)
    (k : S → ℤ) :
    (PoissonArch.codifferentIdeal F : FractionalIdeal (RingOfIntegers F)⁰ F) *
        (ballFractionalIdeal F S k)⁻¹ =
      ballFractionalIdeal F S (fun v => -k v - differentExponent F v.val) := by
  have hD : differentIdeal ℤ (RingOfIntegers F) ≠ 0 := differentIdeal_ne_bot
  have hd : ∀ v, v ∉ S → differentExponent F v = 0 := by
    intro v hv
    rw [differentExponent, FractionalIdeal.count_coe F v hD]
    norm_cast
    by_contra hc
    exact hv (hS v ((Associates.count_ne_zero_iff_dvd hD v.irreducible).mp hc))
  have hfactor : (∏ v : S, (FractionalIdeal.coeIdeal v.val.asIdeal) ^
      differentExponent F v.val) =
      (FractionalIdeal.coeIdeal (differentIdeal ℤ (RingOfIntegers F)) :
        FractionalIdeal (RingOfIntegers F)⁰ F) := by
    rw [show (∏ v : S, (FractionalIdeal.coeIdeal v.val.asIdeal :
      FractionalIdeal (RingOfIntegers F)⁰ F) ^ differentExponent F v.val) =
      ∏ v ∈ S, (FractionalIdeal.coeIdeal v.asIdeal :
      FractionalIdeal (RingOfIntegers F)⁰ F) ^ differentExponent F v from
      Finset.prod_coe_sort S (fun v => (FractionalIdeal.coeIdeal v.asIdeal :
        FractionalIdeal (RingOfIntegers F)⁰ F) ^ differentExponent F v)]
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := F)
      (FractionalIdeal.coeIdeal_ne_zero.mpr hD)]
    symm
    apply finprod_eq_finsetProd_of_mulSupport_subset
    intro v hv
    by_contra h
    exact hv (by change (_ : FractionalIdeal (RingOfIntegers F)⁰ F) ^ differentExponent F v = 1; rw [hd v h, zpow_zero])
  rw [PoissonArch.codifferentIdeal_eq_inv_different, ← hfactor]
  simp only [ballFractionalIdeal, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [← zpow_neg, ← zpow_neg, ← zpow_add₀ (FractionalIdeal.coeIdeal_ne_zero.mpr v.val.ne_bot)]
  congr 1
  ring

 theorem embedding_injective (F : Type) [Field F] [NumberField F] :
    Function.Injective (PoissonArch.minkowskiEmbedding F) :=
  (NumberField.mixedEmbedding.euclidean.toMixed F).symm.injective.comp
    (NumberField.mixedEmbedding_injective F)

theorem norm_ball_iff_valuation (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (k : ℤ) (x : v.adicCompletion F) :
    ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k) ↔ Valued.v x ≤ WithZero.exp (-k) := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (-k))
  have hna : ‖a‖ = (v.asIdeal.absNorm : ℝ) ^ (-k) := by
    rw [FinitePlace.norm_def, ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,
      WithZero.log_exp, NNReal.coe_zpow]
    rfl
  rw [← hna, ← ha]
  exact Valued.toNormedField.norm_le_iff

theorem finiteBall_diagonal_mem (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : S → ℤ)
    (m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F) :
    PoissonFinite.diagonal F S (m : F) ∈ finiteBall F S k ↔
      (m : F) ∈ ballFractionalIdeal F S k := by
  rw [fractionalIdeal_mem_iff_valuations F _ (ballFractionalIdeal_ne_zero F S k)]
  simp only [finiteBall, PoissonFinite.diagonal, Set.mem_setOf_eq,
    norm_ball_iff_valuation, HeightOneSpectrum.adicCompletion.valued_coe]
  have hv (v : S) : (Valued.v (FinitePlace.embedding v.val (m : F)) :
      WithZero (Multiplicative ℤ)) = v.val.valuation F (m : F) :=
    HeightOneSpectrum.adicCompletion.valued_coe _ _ _
  simp_rw [hv]
  constructor
  · intro h w
    by_cases hw : w ∈ S
    · simpa [count_ballFractionalIdeal, hw] using h ⟨w, hw⟩
    · have hh := m.property w hw
      simpa [count_ballFractionalIdeal, hw] using hh
  · intro h v
    simpa [count_ballFractionalIdeal, v.property] using h v.val

def diagonalLatticeEquiv (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F ≃ lattice F S 1 :=
  Equiv.ofBijective (fun m => ⟨diagonalHom F S (m : F), by
    change ∃ x : F, x ∈ (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F ∧
      diagonalHom F S (1 * x) = diagonalHom F S (m : F)
    exact ⟨m, m.property, by rw [one_mul]⟩⟩) (by
    constructor
    · intro m n h
      apply Subtype.ext
      apply embedding_injective F
      exact congrArg (fun z : lattice F S 1 => (z : Space F S).1) h
    · intro m
      obtain ⟨x, hx, he⟩ := m.property
      refine ⟨⟨x, hx⟩, ?_⟩
      apply Subtype.ext
      change diagonalHom F S (1 * x) = (m : Space F S) at he
      simpa only [one_mul] using he)

def idealEmbeddingEquiv (F : Type) [Field F] [NumberField F]
    (I : PoissonArch.NonzeroFractionalIdeal F) :
    {x : F // x ∈ (I : FractionalIdeal (RingOfIntegers F)⁰ F)} ≃ PoissonArch.idealLattice F I :=
  Equiv.ofBijective (fun x => ⟨PoissonArch.minkowskiEmbedding F x,
    (PoissonArch.mem_idealLattice F I _).mpr ⟨x, x.property, rfl⟩⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext (embedding_injective F (congrArg Subtype.val h))
    · intro x
      obtain ⟨a, ha, he⟩ := (PoissonArch.mem_idealLattice F I x).mp x.property
      exact ⟨⟨a, ha⟩, Subtype.ext he⟩)

def idealCosetEquiv (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : S → ℤ)
    (t : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F) :
    {x : F // x ∈ ballFractionalIdeal F S k} ≃
      {m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F //
        (m : F) - (t : F) ∈ ballFractionalIdeal F S k} where
  toFun x := ⟨⟨(t : F) + (x : F), (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F |>.add_mem
    t.property (ballFractionalIdeal_le_sIntegers F S k x.property)⟩, by simpa using x.property⟩
  invFun m := ⟨(m : F) - (t : F), m.property⟩
  left_inv x := by ext; simp
  right_inv m := by ext; simp

 abbrev R (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F

theorem tsum_ideal_coset (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : S → ℤ)
    (t : R F S) (f : F → ℂ) :
    (∑' m : R F S, f m * (if (m : F) - (t : F) ∈ ballFractionalIdeal F S k then 1 else 0)) =
      ∑' x : {x : F // x ∈ ballFractionalIdeal F S k}, f ((t : F) + (x : F)) := by
  let A := {m : R F S | (m : F) - (t : F) ∈ ballFractionalIdeal F S k}
  have ht := tsum_subtype A (fun m : R F S => f m)
  simp only [Set.indicator_apply, A, Set.mem_setOf_eq] at ht
  have he := (idealCosetEquiv F S k t).tsum_eq (fun m : A => f m.val)
  change (∑' x : {x : F // x ∈ ballFractionalIdeal F S k}, f ((t : F) + (x : F))) = _ at he
  rw [he]
  change _ = ∑' x : A, f x.val
  rw [tsum_subtype A (fun m : R F S => f m)]
  apply tsum_congr
  intro m
  split_ifs with hm <;> simp [A, hm]

theorem trace_field_coset_poisson (F : Type) [Field F] [NumberField F]
    (I : PoissonArch.NonzeroFractionalIdeal F)
    (f : 𝓢(PoissonArch.Space F, ℂ)) (a : PoissonArch.Space F) :
    (∑' x : {x : F // x ∈ (I : FractionalIdeal (RingOfIntegers F)⁰ F)},
      f (a + PoissonArch.minkowskiEmbedding F x)) =
    (PoissonArch.covolume F I : ℂ)⁻¹ *
      ∑' y : {y : F // y ∈ ((PoissonArch.codifferentIdeal F * I⁻¹) :
          FractionalIdeal (RingOfIntegers F)⁰ F)},
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (PoissonArch.tracePairing F a (PoissonArch.minkowskiEmbedding F y) : ℂ)) *
            PoissonArch.traceFourier F f (PoissonArch.minkowskiEmbedding F y) := by
  have h := trace_ideal_coset_poisson F I f a
  rw [← (idealEmbeddingEquiv F I).tsum_eq,
    ← (idealEmbeddingEquiv F (PoissonArch.codifferentIdeal F * I⁻¹)).tsum_eq] at h
  exact h

theorem rawPhase_diagonal_mul (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle) (a b : F) :
    rawPhase F S e (diagonalHom F S a) (diagonalHom F S b) =
      rawPhase F S e (diagonalHom F S (a*b)) (diagonalHom F S 1) := by
  unfold rawPhase
  congr 1
  · congr 1
    congr 1
    change (PoissonArch.tracePairing F (PoissonArch.minkowskiEmbedding F a)
      (PoissonArch.minkowskiEmbedding F b) : ℂ) =
      (PoissonArch.tracePairing F (PoissonArch.minkowskiEmbedding F (a*b))
        (PoissonArch.minkowskiEmbedding F 1) : ℂ)
    simp [PoissonArch.tracePairing, PoissonArch.minkowskiEmbedding, mixedEmbedding,
      map_mul, map_one]
  · apply Finset.prod_congr rfl
    intro v _
    congr 2
    change algebraMap F (v.val.adicCompletion F) a * algebraMap F (v.val.adicCompletion F) b =
      algebraMap F (v.val.adicCompletion F) (a*b) * algebraMap F (v.val.adicCompletion F) 1
    simp

 abbrev RR (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :=
  (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F

theorem diagonal_phase_cancel (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (hd : ∀ r : sIntegerRing F S,
      rawPhase F S e (diagonalHom F S (r : F)) (diagonalHom F S 1) = 1)
    (t m : RR F S) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (PoissonArch.tracePairing F (PoissonArch.minkowskiEmbedding F t)
        (PoissonArch.minkowskiEmbedding F m) : ℂ)) =
      ∏ v : S, (e v (-FinitePlace.embedding v.val (t : F) * FinitePlace.embedding v.val (m : F)) : ℂ) := by
  have h := hd (t*m)
  change rawPhase F S e (diagonalHom F S ((t : F)*(m : F))) (diagonalHom F S 1) = 1 at h
  rw [← rawPhase_diagonal_mul F S e (t : F) (m : F)] at h
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    (PoissonArch.tracePairing F (PoissonArch.minkowskiEmbedding F t)
      (PoissonArch.minkowskiEmbedding F m) : ℂ)) *
      (∏ v : S, (e v (FinitePlace.embedding v.val (t : F) * FinitePlace.embedding v.val (m : F)) : ℂ)) = 1 at h
  simp_rw [neg_mul, AddChar.map_neg_eq_inv, Circle.coe_inv]
  rw [Finset.prod_inv_distrib]
  exact eq_inv_of_mul_eq_one_left h

theorem ball_trace_covolume_inv (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (hS : ContainsDifferent F S)
    (k : S → ℤ) (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure] (hnorm : LocalNormalization F S μ) :
    (PoissonArch.covolume F (Units.mk0 (ballFractionalIdeal F S k)
      (ballFractionalIdeal_ne_zero F S k)) : ℂ)⁻¹ = (finiteBallVolume F S k μ : ℂ) := by
  have h := (ball_measure_balance F S hS k μ hnorm).2.2.2
  rw [ballArchCovolume, ballArchLattice_eq] at h
  simpa only [PoissonArch.covolume, Complex.ofReal_inv] using
    (congrArg (fun r : ℝ => (r : ℂ)) h).symm

theorem centered_ball_poisson (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (hS : ContainsDifferent F S)
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F)) [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (hconductor : TraceConductor F S e) (hnorm : LocalNormalization F S μ)
    (hd : ∀ r : sIntegerRing F S,
      rawPhase F S e (diagonalHom F S (r : F)) (diagonalHom F S 1) = 1)
    (f : 𝓢(PoissonArch.Space F, ℂ)) (k : S → ℤ) (t : RR F S) :
    (∑' m : lattice F S 1, tensorFunction F S f (fun v z =>
      if ‖z - FinitePlace.embedding v.val (t : F)‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0) m) =
    ∑' m : lattice F S 1, fourierIntegral F S e μ
      (tensorFunction F S f (fun v z =>
      if ‖z - FinitePlace.embedding v.val (t : F)‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0)) m := by
  let I : PoissonArch.NonzeroFractionalIdeal F := Units.mk0 (ballFractionalIdeal F S k)
    (ballFractionalIdeal_ne_zero F S k)
  let l : S → ℤ := fun v => -k v - differentExponent F v.val
  have hJ : ((PoissonArch.codifferentIdeal F * I⁻¹) : FractionalIdeal (RingOfIntegers F)⁰ F) =
      ballFractionalIdeal F S l := by
    simpa [I, l] using dual_ballFractionalIdeal F S hS k
  have hb (m : RR F S) : (∀ v : S, ‖FinitePlace.embedding v.val (m : F) -
      FinitePlace.embedding v.val (t : F)‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v)) ↔
      (m : F) - (t : F) ∈ ballFractionalIdeal F S k := by
    simpa only [PoissonFinite.diagonal, finiteBall, Set.mem_setOf_eq, map_sub,
      Subalgebra.coe_sub] using finiteBall_diagonal_mem F S k (m-t)
  rw [← (diagonalLatticeEquiv F S).tsum_eq,
    ← (diagonalLatticeEquiv F S).tsum_eq]
  have horig (m : RR F S) : tensorFunction F S f (fun v z =>
      if ‖z - FinitePlace.embedding v.val (t : F)‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0)
      (diagonalLatticeEquiv F S m) =
      f (PoissonArch.minkowskiEmbedding F m) * (if (m : F) - (t : F) ∈ ballFractionalIdeal F S k then 1 else 0) := by
    change f (PoissonArch.minkowskiEmbedding F m) * (∏ v : S,
      if ‖FinitePlace.embedding v.val (m : F) - FinitePlace.embedding v.val (t : F)‖ ≤
        (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then (1 : ℂ) else 0) = _
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_univ, forall_const, hb]
  simp_rw [horig]
  rw [tsum_ideal_coset F S k t (fun x => f (PoissonArch.minkowskiEmbedding F x))]
  have hP := trace_field_coset_poisson F I f (PoissonArch.minkowskiEmbedding F t)
  simp only [← map_add] at hP
  change (∑' x : {x : F // x ∈ ballFractionalIdeal F S k},
    f (PoissonArch.minkowskiEmbedding F ((t : F) + (x : F)))) = _ at hP
  rw [hP, ball_trace_covolume_inv F S hS k μ hnorm]
  simp_rw [tensor_ball_fourier F S e μ hconductor hnorm]

  change (finiteBallVolume F S k μ : ℂ) *
    (∑' y : {y : F // y ∈ ((PoissonArch.codifferentIdeal F * I⁻¹) :
        FractionalIdeal (RingOfIntegers F)⁰ F)},
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F (PoissonArch.minkowskiEmbedding F t)
          (PoissonArch.minkowskiEmbedding F y) : ℂ)) *
        PoissonArch.traceFourier F f (PoissonArch.minkowskiEmbedding F y)) =
    ∑' m : RR F S,
      (PoissonArch.traceFourier F f (PoissonArch.minkowskiEmbedding F m) *
        ∏ v : S, (e v (-FinitePlace.embedding v.val (t : F) * FinitePlace.embedding v.val (m : F)) : ℂ)) *
        (if PoissonFinite.diagonal F S m ∈ finiteBall F S l then
          (finiteBallVolume F S k μ : ℂ) else 0)
  rw [hJ]
  simp_rw [finiteBall_diagonal_mem F S l, ← diagonal_phase_cancel F S e hd t]
  let g : F → ℂ := fun m =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (PoissonArch.tracePairing F (PoissonArch.minkowskiEmbedding F t)
        (PoissonArch.minkowskiEmbedding F m) : ℂ)) *
      PoissonArch.traceFourier F f (PoissonArch.minkowskiEmbedding F m)
  have hg (m : RR F S) :
      (PoissonArch.traceFourier F f (PoissonArch.minkowskiEmbedding F m) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (PoissonArch.tracePairing F (PoissonArch.minkowskiEmbedding F t)
            (PoissonArch.minkowskiEmbedding F m) : ℂ))) *
        (if (m : F) ∈ ballFractionalIdeal F S l then (finiteBallVolume F S k μ : ℂ) else 0) =
      (finiteBallVolume F S k μ : ℂ) *
        (g m * (if (m : F) - (0 : F) ∈ ballFractionalIdeal F S l then 1 else 0)) := by
    simp only [sub_zero]
    split_ifs <;> simp [g] <;> ring
  simp_rw [hg]
  rw [tsum_mul_left]
  congr 1
  simpa only [Subalgebra.coe_zero, zero_add] using (tsum_ideal_coset F S l 0 g).symm

theorem local_ball_test (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (k : ℤ) (b : v.adicCompletion F) :
    IsLocallyConstant (fun z => if ‖z-b‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k) then (1 : ℂ) else 0) ∧
    HasCompactSupport (fun z => if ‖z-b‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k) then (1 : ℂ) else 0) := by
  have hq : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast
    (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  have hp := zpow_pos hq (-k)
  have he : {z : v.adicCompletion F | ‖z-b‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k)} =
      Metric.closedBall b ((v.asIdeal.absNorm : ℝ) ^ (-k)) := by ext z; simp [dist_eq_norm]
  constructor
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    by_cases hz : ‖z-b‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k)
    · have hn : {w : v.adicCompletion F | ‖w-b‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k)} ∈ nhds z := by
        rw [he]
        exact (IsUltrametricDist.isOpen_closedBall b (ne_of_gt hp)).mem_nhds (by simpa [dist_eq_norm] using hz)
      filter_upwards [hn] with w hw
      simp only [hw, hz, if_true, if_false]
    · have hn : {w : v.adicCompletion F | ¬ ‖w-b‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k)} ∈ nhds z := by
        exact (isClosed_le (continuous_id.sub continuous_const |>.norm) continuous_const).isOpen_compl.mem_nhds hz
      filter_upwards [hn] with w hw
      simp only [hw, hz, if_true, if_false]
  · apply HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall b ((v.asIdeal.absNorm : ℝ) ^ (-k)))
      (isCompact_closedBall _ _)
    intro z hz
    have hh : ‖z-b‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k) := by
      by_contra h
      exact hz (if_neg h)
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hh

theorem traceConductor_nontrivial (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (hc : TraceConductor F S e) : ∀ v, ∃ x, e v x ≠ 1 := by
  intro v
  by_contra h
  push Not at h
  have hh : ∀ y : v.val.adicCompletion F, ‖y‖ ≤
      (v.val.asIdeal.absNorm : ℝ) ^ differentExponent F v.val := fun y =>
    (hc v y).mp (fun z _ => h _)

  obtain ⟨a, ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v.val
    (WithZero.exp (differentExponent F v.val + 1))
  have hna : ‖a‖ = (v.val.asIdeal.absNorm : ℝ) ^ (differentExponent F v.val + 1) := by
    rw [FinitePlace.norm_def, ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,
      WithZero.log_exp, NNReal.coe_zpow]
    rfl
  have hq : (1 : ℝ) < (v.val.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.val)
  have hp := zpow_pos (lt_trans zero_lt_one hq) (differentExponent F v.val)
  have hl := hh a
  rw [hna, zpow_add₀ (ne_of_gt (lt_trans zero_lt_one hq)), zpow_one] at hl
  nlinarith

theorem exists_rational_ball_center (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (k : S → ℤ)
    (b : PoissonFinite.Space F S) :
    ∃ t : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F,
      ∀ v : S, ∀ z : v.val.adicCompletion F,
        (‖z - b v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v)) ↔
          (‖z - FinitePlace.embedding v.val (t : F)‖ ≤
            (v.val.asIdeal.absNorm : ℝ) ^ (-k v)) := by
  obtain ⟨t, ht⟩ := PoissonFinite.BallExpansion.valuation_ball_fiber_eq_ideal_coset F S k b
  have hc := (ht t).mpr (by simp only [sub_self]; exact FractionalIdeal.zero_mem _)
  refine ⟨t, fun v z => ?_⟩
  rw [norm_ball_iff_valuation, norm_ball_iff_valuation]
  constructor
  · intro hz
    have he : z - FinitePlace.embedding v.val (t : F) =
        (z - b v) - (FinitePlace.embedding v.val (t : F) - b v) := by ring
    rw [he]
    exact Valuation.map_sub_le _ hz (hc v)
  · intro hz
    have he : z - b v = (z - FinitePlace.embedding v.val (t : F)) +
        (FinitePlace.embedding v.val (t : F) - b v) := by ring
    rw [he]
    exact Valuation.map_add_le _ hz (hc v)

theorem translated_ball_poisson (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (hS : ContainsDifferent F S)
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F)) [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (hconductor : TraceConductor F S e) (hnorm : LocalNormalization F S μ)
    (hd : ∀ r : sIntegerRing F S,
      rawPhase F S e (diagonalHom F S (r : F)) (diagonalHom F S 1) = 1)
    (f : 𝓢(PoissonArch.Space F, ℂ)) (k : S → ℤ) (b : PoissonFinite.Space F S) :
    (∑' m : lattice F S 1, tensorFunction F S f (fun v z =>
      if ‖z - b v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0) m) =
    ∑' m : lattice F S 1, fourierIntegral F S e μ
      (tensorFunction F S f (fun v z =>
      if ‖z - b v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0)) m := by
  obtain ⟨t, ht⟩ := exists_rational_ball_center F S k b
  have he : (fun v : S => fun z : v.val.adicCompletion F =>
      if ‖z - b v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then (1 : ℂ) else 0) =
      fun v : S => fun z : v.val.adicCompletion F =>
        if ‖z - FinitePlace.embedding v.val (t : F)‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0 := by
    funext v z
    simp only [ht]
  rw [he]
  exact centered_ball_poisson F S hS e μ hconductor hnorm hd f k t

theorem tensor_ball_expansion (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (f : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) :
    ∃ (k : S → ℤ) (n : ℕ) (b : Fin n → PoissonFinite.Space F S) (c : Fin n → ℂ),
      ∀ x : Space F S, tensorFunction F S f φ x =
        ∑ j, c j * tensorFunction F S f (fun v z =>
          if ‖z-b j v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0) x := by
  obtain ⟨k, n, b, c, hexp⟩ := tensor_uniform_ball_expansion F S f φ hlocal hsupport
  refine ⟨k, n, b, c, fun x => ?_⟩
  rw [hexp x]
  apply Finset.sum_congr rfl
  intro j _
  simp only [tensorFunction, norm_ball_iff_valuation, Finset.prod_ite_zero,
    Finset.prod_const_one, Finset.mem_univ, forall_const]

theorem normalized_tensor_poisson
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (hS : ContainsDifferent F S)
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (he : ∀ v, Continuous (e v))
    (hconductor : TraceConductor F S e)
    (hnorm : LocalNormalization F S μ)
    (hdiagonal : ∀ r : sIntegerRing F S,
      rawPhase F S e (diagonalHom F S (r : F)) (diagonalHom F S 1) = 1)
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) :
    (∑' m : lattice F S 1, tensorFunction F S fArch φ m) =
      ∑' h : lattice F S 1,
        fourierIntegral F S e μ (tensorFunction F S fArch φ) h := by
  obtain ⟨k, n, b, c, hexp⟩ := tensor_ball_expansion F S fArch φ hlocal hsupport
  let ψ (j : Fin n) (v : S) (z : v.val.adicCompletion F) : ℂ :=
    if ‖z-b j v‖ ≤ (v.val.asIdeal.absNorm : ℝ) ^ (-k v) then 1 else 0
  let g (j : Fin n) : Space F S → ℂ := tensorFunction F S fArch (ψ j)
  have htest (j : Fin n) (v : S) : IsLocallyConstant (ψ j v) ∧ HasCompactSupport (ψ j v) :=
    local_ball_test F v.val (k v) (b j v)
  have hg (j : Fin n) : Integrable (g j) (productMeasure F S μ) :=
    tensorFunction_integrable F S μ fArch (ψ j) (fun v => (htest j v).1) (fun v => (htest j v).2)
  have hs (j : Fin n) : Summable (fun m : lattice F S 1 => g j m) :=
    (summable_norm_tensorFunction_lattice F S fArch (ψ j) (fun v => (htest j v).1)
      (fun v => (htest j v).2) 1 one_ne_zero).of_norm
  have hfs (j : Fin n) : Summable (fun h : lattice F S 1 => fourierIntegral F S e μ (g j) h) :=
    by
      have h := (summable_norm_fourierIntegral_tensorFunction_lattice F S e μ he
        (traceConductor_nontrivial F S e hconductor) fArch (ψ j)
        (fun v => (htest j v).1) (fun v => (htest j v).2) 1 one_ne_zero).of_norm
      change Summable (fun h : lattice F S ((1 : F)⁻¹) =>
        fourierIntegral F S e μ (g j) h) at h
      have hone : ((1 : F)⁻¹) = 1 := inv_one
      rw [hone] at h
      exact h
  have hp (j : Fin n) : (∑' m : lattice F S 1, g j m) =
      ∑' h : lattice F S 1, fourierIntegral F S e μ (g j) h :=
    translated_ball_poisson F S hS e μ hconductor hnorm hdiagonal fArch k (b j)
  have heq : tensorFunction F S fArch φ = fun x => ∑ j : Fin n, c j * g j x := by
    funext x
    exact hexp x
  rw [heq]
  exact poisson_finset_sum F S e μ he Finset.univ c g
    (fun j _ => hg j) (fun j _ => hs j) (fun j _ => hfs j) (fun j _ => hp j)

end DedekindZetaZeroFree.PoissonS.ScaleShift

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.SIntegers.DilationAndTranslation
section







section

noncomputable section
open scoped Classical SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS.ScaleShift

private theorem scalarAction_eq (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (a : Fˣ) (x : Space F S) :
    scalarAction F S (a : F) x = Covolume.fieldDilation F S a x := by
  apply Prod.ext
  · apply (mixedEmbedding.euclidean.toMixed F).injective
    simp only [scalarAction, Covolume.fieldDilation, PoissonArch.fieldMul,
      PoissonArch.infiniteAdeleToSpace_coordinates, map_mul,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    rw [← PoissonArch.infiniteAdeleToSpace_coordinates]
    simp
  · rfl
private theorem dilation_lattice (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (a : Fˣ) (c : F) :
    (lattice F S c).map (Covolume.fieldDilation F S a).toAddEquiv.toAddMonoidHom =
      lattice F S ((a : F) * c) := by
  change (Covolume.lattice F S c).map
      (Covolume.fieldDilation F S a).toAddEquiv.toAddMonoidHom =
    Covolume.lattice F S ((a : F) * c)
  unfold Covolume.lattice
  rw [AddSubgroup.map_map]
  congr 1
  apply AddMonoidHom.ext
  intro x
  change Covolume.fieldDilation F S a
      (Covolume.diagonalHom F S (c * x)) =
    Covolume.diagonalHom F S (((a : F) * c) * x)
  rw [Covolume.fieldDilation_diagonal]
  rw [mul_assoc]

theorem tsum_scalar_lattice
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (a : Fˣ) (c : F) (f : Space F S → ℂ) :
    (∑' m : lattice F S c, f (scalarAction F S (a : F) m)) =
      ∑' m : lattice F S ((a : F) * c), f m := by
  let e := ((Covolume.fieldDilation F S a).toAddEquiv.addSubgroupMap
    (lattice F S c)).trans (AddEquiv.addSubgroupCongr (dilation_lattice F S a c))
  calc
    _ = ∑' m : lattice F S c, f (e m) := by
      congr 1
      funext m
      congr 1
      change scalarAction F S (a : F) (m : Space F S) = (e m : Space F S)
      rw [scalarAction_eq]
      rfl
    _ = _ := e.toEquiv.tsum_eq (fun m : lattice F S ((a : F) * c) => f m)

end DedekindZetaZeroFree.PoissonS.ScaleShift

end

end

section

noncomputable section
open scoped Classical SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS.ScaleShift

attribute [local instance] completionMeasurable completionBorel

 def archEquiv (F : Type) [Field F] [NumberField F] (a : Fˣ) :
    PoissonArch.Space F ≃L[ℝ] PoissonArch.Space F :=
  ((NumberField.mixedEmbedding.euclidean.toMixed F).trans
    ((ContinuousLinearEquiv.piCongrRight fun v : {v : NumberField.InfinitePlace F // v.IsReal} =>
      ContinuousLinearEquiv.unitsEquivAut ℝ (a.map (v.val.embedding_of_isReal v.prop))).prodCongr
      (ContinuousLinearEquiv.piCongrRight fun v : {v : NumberField.InfinitePlace F // v.IsComplex} =>
        (ContinuousLinearEquiv.unitsEquivAut ℂ (a.map v.val.embedding)).restrictScalars ℝ))).trans
    (NumberField.mixedEmbedding.euclidean.toMixed F).symm

private theorem archEquiv_apply (F : Type) [Field F] [NumberField F] (a : Fˣ)
    (x : PoissonArch.Space F) : archEquiv F a x = PoissonArch.fieldMul F (a : F) x := by
  apply (NumberField.mixedEmbedding.euclidean.toMixed F).injective
  simp only [archEquiv, PoissonArch.fieldMul, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.prodCongr_apply]
  ext v <;> simp [ContinuousLinearEquiv.piCongrRight_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]

 def localEquiv (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (a : Fˣ) :
    v.adicCompletion F ≃ₜ v.adicCompletion F where
  toFun x := algebraMap F (v.adicCompletion F) (a : F) * x
  invFun x := algebraMap F (v.adicCompletion F) ((a⁻¹ : Fˣ) : F) * x
  left_inv x := by simp [← mul_assoc, ← map_mul]
  right_inv x := by simp [← mul_assoc, ← map_mul]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private theorem local_fourier_scale (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (e : AddChar (v.adicCompletion F) Circle)
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (φ : v.adicCompletion F → ℂ) (a : Fˣ) (y : v.adicCompletion F) :
    (∫ x, φ (algebraMap F (v.adicCompletion F) (a : F) * x) *
      (e (-x * y) : ℂ) ∂μ) =
    ((FinitePlace.mk v (a : F))⁻¹ : ℂ) *
      (∫ x, φ x * (e (-x * (algebraMap F (v.adicCompletion F)
        ((a⁻¹ : Fˣ) : F) * y)) : ℂ) ∂μ) := by
  let c : (v.adicCompletion F)ˣ := a.map (algebraMap F (v.adicCompletion F))
  have hm := CompletionHaarModule.map_mul F v μ c
  have hn : ‖(c : v.adicCompletion F)‖ = FinitePlace.mk v (a : F) := by
    change ‖FinitePlace.embedding v (a : F)‖ = _
    rw [FinitePlace.mk_apply]
  have hc : 0 < FinitePlace.mk v (a : F) :=
    FinitePlace.pos_iff.mpr a.ne_zero
  have hi := integral_map_equiv (μ := μ) (localEquiv F v a).toMeasurableEquiv
    (fun x => φ x * (e (-x * (algebraMap F (v.adicCompletion F)
      ((a⁻¹ : Fˣ) : F) * y)) : ℂ))
  have hmap : Measure.map (localEquiv F v a) μ =
      ENNReal.ofReal ((FinitePlace.mk v (a : F))⁻¹) • μ := by
    change Measure.map (fun x => (c : v.adicCompletion F) * x) μ = _
    rw [hm, hn, ENNReal.ofReal_inv_of_pos hc]
  rw [(localEquiv F v a).toMeasurableEquiv_coe, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)] at hi
  have hp (x : v.adicCompletion F) :
      -(algebraMap F (v.adicCompletion F) (a : F) * x) *
        (algebraMap F (v.adicCompletion F) ((a⁻¹ : Fˣ) : F) * y) = -x * y := by
    calc
      _ = -(algebraMap F (v.adicCompletion F) (a : F) *
        algebraMap F (v.adicCompletion F) ((a⁻¹ : Fˣ) : F)) * (x * y) := by ring
      _ = -x * y := by simp [← map_mul]
  change _ = ∫ x, φ (algebraMap F (v.adicCompletion F) (a : F) * x) *
    (e (-(algebraMap F (v.adicCompletion F) (a : F) * x) *
      (algebraMap F (v.adicCompletion F) ((a⁻¹ : Fˣ) : F) * y)) : ℂ) ∂μ at hi
  simpa only [hp, Complex.real_smul, Complex.ofReal_inv] using hi.symm

theorem scalarAction_fst
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (a : Fˣ) (x : Space F S) :
    (scalarAction F S (a : F) x).1 = PoissonArch.fieldMul F (a : F) x.1 := by
  apply (NumberField.mixedEmbedding.euclidean.toMixed F).injective
  rw [PoissonArch.fieldMul, ContinuousLinearEquiv.apply_symm_apply]
  show NumberField.mixedEmbedding.euclidean.toMixed F
      (PoissonArch.infiniteAdeleToSpace F (algebraMap F (InfiniteAdeleRing F) (a : F) *
        (PoissonArch.infiniteAdeleToSpace F).symm x.1)) = _
  rw [PoissonArch.infiniteAdeleToSpace_coordinates, map_mul,
    ← NumberField.InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  have hx := PoissonArch.infiniteAdeleToSpace_coordinates F
    ((PoissonArch.infiniteAdeleToSpace F).symm x.1)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hx
  rw [← hx]

theorem scalar_pullback_tensor
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (he : ∀ v, Continuous (e v))
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) (a : Fˣ) :
    ∃ (gArch : 𝓢(PoissonArch.Space F, ℂ))
      (ψ : (v : S) → v.val.adicCompletion F → ℂ),
      (∀ v, IsLocallyConstant (ψ v)) ∧ (∀ v, HasCompactSupport (ψ v)) ∧
      (∀ x, tensorFunction F S gArch ψ x =
        tensorFunction F S fArch φ (scalarAction F S (a : F) x)) ∧
      (∀ y, fourierIntegral F S e μ (tensorFunction F S gArch ψ) y =
        ((productModule F S (a : F))⁻¹ : ℂ) *
          fourierIntegral F S e μ (tensorFunction F S fArch φ)
            (scalarAction F S ((a⁻¹ : Fˣ) : F) y)) := by
  let gArch := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (archEquiv F a) fArch
  let ψ : (v : S) → v.val.adicCompletion F → ℂ := fun v => φ v ∘ localEquiv F v.val a
  have hl (v : S) : IsLocallyConstant (ψ v) :=
    (hlocal v).comp_continuous (localEquiv F v.val a).continuous
  have hs (v : S) : HasCompactSupport (ψ v) :=
    (hsupport v).comp_homeomorph (localEquiv F v.val a)
  have hg (x : PoissonArch.Space F) : gArch x = fArch (PoissonArch.fieldMul F (a : F) x) := by
    simp [gArch, archEquiv_apply]
  refine ⟨gArch, ψ, hl, hs, ?_, ?_⟩
  · intro x
    simp only [tensorFunction, hg, scalarAction_fst]
    rfl
  · intro y
    rw [fourierIntegral_tensorFunction F S e μ he gArch ψ hl hs,
      fourierIntegral_tensorFunction F S e μ he fArch φ hlocal hsupport]
    have ht : PoissonArch.traceFourier F gArch y.1 =
        ((PoissonArch.fieldModule F (a : F))⁻¹ : ℂ) *
        PoissonArch.traceFourier F fArch
          (PoissonArch.fieldMul F ((a⁻¹ : Fˣ) : F) y.1) := by
      simpa only [show (gArch : PoissonArch.Space F → ℂ) =
        (fun x => fArch (PoissonArch.fieldMul F (a : F) x)) from funext hg] using
        PoissonArch.traceFourier_field_scale F fArch a y.1
    rw [ht, scalarAction_fst]
    have hf (v : S) : (∫ x, ψ v x * (e v (-x * y.2 v) : ℂ) ∂μ v) =
        ((FinitePlace.mk v.val (a : F))⁻¹ : ℂ) *
        (∫ x, φ v x * (e v (-x * (scalarAction F S ((a⁻¹ : Fˣ) : F) y).2 v) : ℂ) ∂μ v) :=
      local_fourier_scale F v.val (e v) (μ v) (φ v) a (y.2 v)
    simp_rw [hf]
    rw [Finset.prod_mul_distrib]
    have hmodule : ((productModule F S (a : F))⁻¹ : ℂ) =
        ((PoissonArch.fieldModule F (a : F))⁻¹ : ℂ) *
          ∏ v : S, ((FinitePlace.mk v.val (a : F))⁻¹ : ℂ) := by
      simp only [productModule, ← Covolume.DilationArch.fieldModule_eq F,
        mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
        ← Finset.prod_inv_distrib, ← Complex.ofReal_prod,
        Finset.prod_coe_sort]
      rw [← Finset.prod_coe_sort S (fun v => FinitePlace.mk v (a : F)),
        Complex.ofReal_prod, Finset.prod_inv_distrib]
    rw [hmodule]
    ring

end DedekindZetaZeroFree.PoissonS.ScaleShift

end

end

section

noncomputable section
open scoped Classical SchwartzMap
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.PoissonS

local instance scaleCompletionMeasurable (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance scaleCompletionBorel (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

def localProductToSpace (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    SLocalProduct F S ≃+ Space F S :=
  (PoissonArch.infiniteAdeleToSpace F).toAddEquiv.prodCongr (AddEquiv.refl _)

def localDilation (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (d : (SLocalProduct F S)ˣ) (x : Space F S) : Space F S :=
  localProductToSpace F S ((d : SLocalProduct F S) * (localProductToSpace F S).symm x)

def localDilationModule (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (d : (SLocalProduct F S)ˣ) : ℝ :=
  ‖(d : SLocalProduct F S).1‖ * ∏ v : S, ‖(d : SLocalProduct F S).2 v‖

def tracePhase (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x y : Space F S) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
    ∏ v : S, (e v (x.2 v * y.2 v) : ℂ)

theorem finite_components_locallyCompact
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) :
    (∀ v : S, LocallyCompactSpace (v.val.adicCompletion F)) ∧
      LocallyCompactSpace (PoissonFinite.Space F S) := by
  have hv (v : S) : LocallyCompactSpace (v.val.adicCompletion F) := by
    letI : LocallyCompactSpace (NumberField.HeightOneSpectrum.adicAbv F v.val).Completion :=
      AbsoluteValue.Completion.locallyCompactSpace
        (finitePlaceCompletionBaseMap_isometry v.val)
    exact (finitePlaceCompletionContinuousMulEquiv v.val).toHomeomorph.symm.isOpenEmbedding.locallyCompactSpace
  letI : ∀ v : S, LocallyCompactSpace (v.val.adicCompletion F) := hv
  exact ⟨hv, inferInstance⟩

private lemma char_local {K : Type*} [NormedField K] [IsUltrametricDist K]
    (e : AddChar K Circle) (he : Continuous e) : IsLocallyConstant e := by
  obtain ⟨r, hr, h⟩ := KPFiniteLocal.character_trivial_near_zero e he
  apply (IsLocallyConstant.iff_eventually_eq e).mpr
  intro x
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hyx : e (y-x) = 1 := h _ (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hz := e.map_add_eq_mul (y-x) x
  simpa [hyx] using hz

theorem tensorFunction_shift_modulation_bruhatSchwartz
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) (t b : Space F S) :
    ∃ (gArch : 𝓢(PoissonArch.Space F, ℂ))
      (ψ : (v : S) → v.val.adicCompletion F → ℂ),
      (∀ v, IsLocallyConstant (ψ v)) ∧ (∀ v, HasCompactSupport (ψ v)) ∧
      ∀ x, tensorFunction F S gArch ψ x =
        tensorFunction F S fArch φ (x + t) * tracePhase F S e b x := by
  let p : PoissonArch.Space F → ℂ := fun x => Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * (PoissonArch.tracePairing F b.1 x : ℂ))
  have hp : p.HasTemperateGrowth := by
    have hp' : (fun x : PoissonArch.Space F => Complex.exp
        (((2 * Real.pi * inner ℝ b.1 (PoissonArch.traceAdapter F x) : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth := by
      apply Complex.hasTemperateGrowth_exp_mul_I.comp
      exact (Function.HasTemperateGrowth.const (2 * Real.pi)).mul
        ((Function.hasTemperateGrowth_inner_right b.1).comp
          (PoissonArch.traceAdapter F).hasTemperateGrowth)
    convert hp' using 1
    funext x
    simp only [p, PoissonArch.tracePairing_eq_inner, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    ring
  let gArch := SchwartzMap.smulLeftCLM ℂ p (fArch.compSubConstCLM ℂ (-t.1))
  let ψ := fun (v : S) x => φ v (x+t.2 v) * (e v (b.2 v*x) : ℂ)
  refine ⟨gArch, ψ, ?_, ?_, ?_⟩
  · intro v
    apply IsLocallyConstant.mul
    · exact (hlocal v).comp_continuous (continuous_id.add continuous_const)
    · exact ((char_local (e v) (he v)).comp_continuous
        (continuous_const.mul continuous_id)).comp (fun z : Circle => (z : ℂ))
  · intro v
    exact ((hsupport v).comp_homeomorph (Homeomorph.addRight (t.2 v))).mul_right
  · intro x
    simp only [tensorFunction, gArch, SchwartzMap.smulLeftCLM_apply_apply hp,
      SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, smul_eq_mul,
      ψ, tracePhase, p, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.prod_mul_distrib]
    ring

private lemma phase_symm (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x y : Space F S) : tracePhase F S e x y = tracePhase F S e y x := by
  have hp : PoissonArch.tracePairing F x.1 y.1 =
      PoissonArch.tracePairing F y.1 x.1 := by
    simp only [PoissonArch.tracePairing]
    congr 1
    · apply Finset.sum_congr rfl
      intro v hv
      rw [mul_comm]
    · congr 1
      apply Finset.sum_congr rfl
      intro v hv
      rw [mul_comm]
  unfold tracePhase
  rw [hp]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  rw [mul_comm]
private lemma phase_add_left (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x y z : Space F S) :
    tracePhase F S e (x + y) z = tracePhase F S e x z * tracePhase F S e y z := by
  unfold tracePhase
  have hp : PoissonArch.tracePairing F (x.1 + y.1) z.1 =
      PoissonArch.tracePairing F x.1 z.1 + PoissonArch.tracePairing F y.1 z.1 := by
    simp [PoissonArch.tracePairing_eq_inner, inner_add_left]
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [hp, Complex.ofReal_add]
  have heq : (2 : ℂ) * (Real.pi : ℂ) * Complex.I *
      (↑(PoissonArch.tracePairing F x.1 z.1) + ↑(PoissonArch.tracePairing F y.1 z.1)) =
      (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ↑(PoissonArch.tracePairing F x.1 z.1) +
      (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ↑(PoissonArch.tracePairing F y.1 z.1) := by ring
  rw [heq, Complex.exp_add]
  have hf : (∏ v : S, (e v ((x.2 v + y.2 v) * z.2 v) : ℂ)) =
      (∏ v : S, (e v (x.2 v * z.2 v) : ℂ)) *
      (∏ v : S, (e v (y.2 v * z.2 v) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v hv
    rw [add_mul, (e v).map_add_eq_mul, Circle.coe_mul]
  rw [hf]
  ring
private lemma phase_neg_left (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x y : Space F S) : tracePhase F S e (-x) y = (tracePhase F S e x y)⁻¹ := by
  unfold tracePhase
  simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
    PoissonArch.tracePairing_eq_inner, inner_neg_left, Complex.ofReal_neg, mul_neg,
    Complex.exp_neg, neg_mul, (e _).map_neg_eq_inv, Circle.coe_inv]
  rw [Finset.prod_inv_distrib, mul_inv]
private lemma phase_zero_left (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (y : Space F S) : tracePhase F S e 0 y = 1 := by
  simp [tracePhase, PoissonArch.tracePairing_eq_inner, AddChar.map_zero_eq_one]
private lemma phase_unit (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x y : Space F S) : tracePhase F S e x y * tracePhase F S e (-x) y = 1 := by
  rw [← phase_add_left, add_neg_cancel, phase_zero_left]
private lemma phase_add_right (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x y z : Space F S) :
    tracePhase F S e x (y + z) = tracePhase F S e x y * tracePhase F S e x z := by
  rw [phase_symm, phase_add_left, phase_symm F S e y x, phase_symm F S e z x]
private lemma integrand_phase_shift (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (x t b y : Space F S) :
    tracePhase F S e b x * tracePhase F S e (-x) y =
      tracePhase F S e (y-b) t * tracePhase F S e (-(x+t)) (y-b) := by
  have hn (z w : Space F S) : tracePhase F S e z (-w) = tracePhase F S e (-z) w := by
    rw [phase_symm, phase_neg_left, phase_symm F S e w z, phase_neg_left]
  have hz : tracePhase F S e (-t) (y-b) * tracePhase F S e (y-b) t = 1 := by
    rw [phase_symm F S e (y-b) t, mul_comm]
    exact phase_unit F S e t (y-b)
  rw [neg_add, phase_add_left]
  rw [show tracePhase F S e (y-b) t *
      (tracePhase F S e (-x) (y-b) * tracePhase F S e (-t) (y-b)) =
      tracePhase F S e (-x) (y-b) *
      (tracePhase F S e (-t) (y-b) * tracePhase F S e (y-b) t) by ring, hz, mul_one]
  rw [sub_eq_add_neg, phase_add_right, hn, neg_neg, phase_symm F S e b x]
  ring

theorem fourierIntegral_shift_modulation
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (he : ∀ v, Continuous (e v))
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) (t b y : Space F S) :
    fourierIntegral F S e μ
      (fun x => tensorFunction F S fArch φ (x + t) * tracePhase F S e b x) y =
      tracePhase F S e (y - b) t *
        fourierIntegral F S e μ (tensorFunction F S fArch φ) (y - b) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : S) : LocallyCompactSpace (v.val.adicCompletion F) := (finite_components_locallyCompact F S).1 v
  letI (v : S) : SeparableSpace (v.val.adicCompletion F) := SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI (v : S) : SecondCountableTopology (v.val.adicCompletion F) := inferInstance
  letI (v : S) : SigmaFinite (μ v) := inferInstance
  haveI : (PoissonArch.traceMeasure F).IsAddLeftInvariant := by
    unfold PoissonArch.traceMeasure
    infer_instance
  haveI : SFinite (PoissonArch.traceMeasure F) := by
    unfold PoissonArch.traceMeasure
    infer_instance
  haveI : (Measure.pi μ).IsAddLeftInvariant := inferInstance
  haveI : (productMeasure F S μ).IsAddLeftInvariant := by
    unfold productMeasure
    infer_instance
  have hFourier (f : Space F S → ℂ) (z : Space F S) :
      fourierIntegral F S e μ f z = ∫ x, f x * tracePhase F S e (-x) z ∂productMeasure F S μ := by
    unfold fourierIntegral tracePhase
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, PoissonArch.tracePairing_eq_inner,
      inner_neg_left, Complex.ofReal_neg]
    rw [← mul_assoc]
    congr 2
    congr 1
    ring
  rw [hFourier, hFourier, ← integral_const_mul]
  calc
    _ = ∫ x, tracePhase F S e (y-b) t *
        (tensorFunction F S fArch φ (x+t) * tracePhase F S e (-(x+t)) (y-b))
        ∂productMeasure F S μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [mul_assoc, integrand_phase_shift F S e x t b y]
      ring
    _ = ∫ x, tracePhase F S e (y-b) t *
        (tensorFunction F S fArch φ x * tracePhase F S e (-x) (y-b))
        ∂productMeasure F S μ := integral_add_right_eq_self
          (μ := productMeasure F S μ)
          (fun x => tracePhase F S e (y-b) t *
            (tensorFunction F S fArch φ x * tracePhase F S e (-x) (y-b))) t

theorem poisson_scale_shift
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (hS : ContainsDifferent F S)
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (he : ∀ v, Continuous (e v))
    (hconductor : TraceConductor F S e)
    (hnorm : LocalNormalization F S μ)
    (hdiagonal : ∀ r : sIntegerRing F S,
      tracePhase F S e (diagonalHom F S (r : F)) (diagonalHom F S 1) = 1)
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v))
    (a : Fˣ) (t b : Space F S) :
    (∑' m : lattice F S (a : F),
      tensorFunction F S fArch φ ((m : Space F S) + t) * tracePhase F S e b m) =
    ((productModule F S (a : F))⁻¹ : ℂ) *
      ∑' h : lattice F S ((a⁻¹ : Fˣ) : F),
        tracePhase F S e ((h : Space F S) - b) t *
          fourierIntegral F S e μ (tensorFunction F S fArch φ)
            ((h : Space F S) - b) := by
  obtain ⟨gArch, ψ, hψlocal, hψsupport, hg⟩ :=
    tensorFunction_shift_modulation_bruhatSchwartz F S e he fArch φ hlocal hsupport t b
  obtain ⟨kArch, χ, hχlocal, hχsupport, hk, hkFourier⟩ :=
    ScaleShift.scalar_pullback_tensor F S e μ he gArch ψ hψlocal hψsupport a
  have hbase := ScaleShift.normalized_tensor_poisson F S hS e μ he
    hconductor hnorm hdiagonal kArch χ hχlocal hχsupport
  have hleft :
      (∑' m : lattice F S 1, tensorFunction F S kArch χ m) =
        ∑' m : lattice F S (a : F),
          tensorFunction F S fArch φ ((m : Space F S) + t) * tracePhase F S e b m := by
    calc
      _ = ∑' m : lattice F S 1,
          tensorFunction F S gArch ψ (ScaleShift.scalarAction F S (a : F) m) :=
        tsum_congr (fun m => hk m)
      _ = ∑' m : lattice F S (a : F), tensorFunction F S gArch ψ m := by
        have hr := ScaleShift.tsum_scalar_lattice F S a 1 (tensorFunction F S gArch ψ)
        rw [mul_one] at hr
        exact hr
      _ = _ := tsum_congr (fun m => hg m)
  have hright :
      (∑' h : lattice F S 1, fourierIntegral F S e μ (tensorFunction F S kArch χ) h) =
        ((productModule F S (a : F))⁻¹ : ℂ) *
          ∑' h : lattice F S ((a⁻¹ : Fˣ) : F),
            tracePhase F S e ((h : Space F S) - b) t *
              fourierIntegral F S e μ (tensorFunction F S fArch φ)
                ((h : Space F S) - b) := by
    calc
      _ = ∑' h : lattice F S 1, ((productModule F S (a : F))⁻¹ : ℂ) *
          fourierIntegral F S e μ (tensorFunction F S gArch ψ)
            (ScaleShift.scalarAction F S ((a⁻¹ : Fˣ) : F) h) :=
        tsum_congr (fun h => hkFourier h)
      _ = ((productModule F S (a : F))⁻¹ : ℂ) *
          ∑' h : lattice F S 1,
            fourierIntegral F S e μ (tensorFunction F S gArch ψ)
              (ScaleShift.scalarAction F S ((a⁻¹ : Fˣ) : F) h) := tsum_mul_left
      _ = ((productModule F S (a : F))⁻¹ : ℂ) *
          ∑' h : lattice F S ((a⁻¹ : Fˣ) : F),
            fourierIntegral F S e μ (tensorFunction F S gArch ψ) h := by
        congr 1
        have hr := ScaleShift.tsum_scalar_lattice F S a⁻¹ 1
          (fourierIntegral F S e μ (tensorFunction F S gArch ψ))
        rw [mul_one] at hr
        exact hr
      _ = _ := by
        congr 1
        apply tsum_congr
        intro h
        rw [show tensorFunction F S gArch ψ =
            (fun x => tensorFunction F S fArch φ (x + t) * tracePhase F S e b x) from
          funext hg]
        exact fourierIntegral_shift_modulation F S e μ he fArch φ hlocal hsupport t b h
  exact hleft.symm.trans (hbase.trans hright)

theorem tensorFunction_local_dilation_bruhatSchwartz
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v))
    (d : (SLocalProduct F S)ˣ) :
    ∃ (gArch : 𝓢(PoissonArch.Space F, ℂ))
      (ψ : (v : S) → v.val.adicCompletion F → ℂ),
      (∀ x, gArch x = fArch ((PoissonArch.infiniteAdeleToSpace F)
        ((d⁻¹ : (SLocalProduct F S)ˣ).val.1 *
          (PoissonArch.infiniteAdeleToSpace F).symm x))) ∧
      (∀ v x, ψ v x = φ v ((d⁻¹ : (SLocalProduct F S)ˣ).val.2 v * x)) ∧
      (∀ v, IsLocallyConstant (ψ v)) ∧ (∀ v, HasCompactSupport (ψ v)) ∧
      ∀ x, tensorFunction F S fArch φ (localDilation F S d⁻¹ x) =
        tensorFunction F S gArch ψ x := by
  let R := NumberField.mixedEmbedding.mixedSpace F
  let e : NumberField.InfiniteAdeleRing F ≃+* R := NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F
  let u : Rˣ := Units.map e.toMonoidHom (Units.map (RingHom.fst _ _).toMonoidHom d⁻¹)
  let A : PoissonArch.Space F ≃L[ℝ] PoissonArch.Space F :=
    (NumberField.mixedEmbedding.euclidean.toMixed F).trans
      ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := R)) u) |>.trans
        (NumberField.mixedEmbedding.euclidean.toMixed F).symm
  let gArch := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A fArch
  let ψ := fun (v : S) x => φ v ((d⁻¹ : (SLocalProduct F S)ˣ).val.2 v * x)
  have hA (x : PoissonArch.Space F) : A x = (PoissonArch.infiniteAdeleToSpace F)
        ((d⁻¹ : (SLocalProduct F S)ˣ).val.1 * (PoissonArch.infiniteAdeleToSpace F).symm x) := by
    apply (NumberField.mixedEmbedding.euclidean.toMixed F).injective
    change (↑u : R) * (NumberField.mixedEmbedding.euclidean.toMixed F x) = _
    rw [PoissonArch.infiniteAdeleToSpace_coordinates, map_mul]
    have hx := PoissonArch.infiniteAdeleToSpace_coordinates F
      ((PoissonArch.infiniteAdeleToSpace F).symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hx
    rw [← hx]
    rfl
  refine ⟨gArch, ψ, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro x
    exact congrArg fArch (hA x)
  · intro v
    exact (hlocal v).comp_continuous (continuous_const.mul continuous_id)
  · intro v
    let dv : (v.val.adicCompletion F)ˣ := Units.map
      ((Pi.evalRingHom _ v).comp (RingHom.snd _ _)).toMonoidHom d⁻¹
    exact (hsupport v).comp_homeomorph (Homeomorph.smul dv)
  · intro x
    change fArch ((PoissonArch.infiniteAdeleToSpace F)
      ((d⁻¹ : (SLocalProduct F S)ˣ).val.1 * (PoissonArch.infiniteAdeleToSpace F).symm x.1)) *
      (∏ v : S, φ v ((d⁻¹ : (SLocalProduct F S)ˣ).val.2 v * x.2 v)) =
      fArch (A x.1) * (∏ v : S, φ v ((d⁻¹ : (SLocalProduct F S)ˣ).val.2 v * x.2 v))
    rw [hA]

private theorem norm_arch_mixed (F : Type) [Field F] [NumberField F]
    (z : InfiniteAdeleRing F) :
    ‖z‖ = (∏ v : {v : InfinitePlace F // v.IsReal},
      |(InfiniteAdeleRing.ringEquiv_mixedSpace F z).1 v|) *
      ∏ v : {v : InfinitePlace F // v.IsComplex},
        Complex.normSq ((InfiniteAdeleRing.ringEquiv_mixedSpace F z).2 v) := by
  classical
  rw [InfiniteAdeleRing.norm_def]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace F => v.IsReal)
    (fun v => ‖z v‖ ^ v.mult)]
  congr 1
  · apply Finset.prod_congr rfl; intro v hv
    rw [v.2.mult_eq_one, pow_one]
    change ‖z v.1‖ = |NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2 (z v.1)|
    simpa only [dist_zero_right, map_zero, Real.norm_eq_abs] using
      ((NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).dist_eq
        (z v.1) 0).symm
  · let equiv : {v : InfinitePlace F // ¬ v.IsReal} ≃
        {v : InfinitePlace F // v.IsComplex} :=
      Equiv.subtypeEquivRight fun _ => InfinitePlace.not_isReal_iff_isComplex
    apply Fintype.prod_equiv equiv
    intro v
    have hv := InfinitePlace.not_isReal_iff_isComplex.mp v.2
    rw [hv.mult_eq_two, Complex.normSq_eq_norm_sq]
    change ‖z v.1‖ ^ 2 = ‖NumberField.InfinitePlace.Completion.extensionEmbedding v.1 (z v.1)‖ ^ 2
    congr 1
    simpa only [dist_zero_right, map_zero] using
      ((NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v.1).dist_eq
        (z v.1) 0).symm
 def localArchEquiv (F : Type) [Field F] [NumberField F]
    (d : (InfiniteAdeleRing F)ˣ) : PoissonArch.Space F ≃L[ℝ] PoissonArch.Space F :=
  let w : (mixedEmbedding.mixedSpace F)ˣ :=
    Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace F).toMonoidHom d
  ((mixedEmbedding.euclidean.toMixed F).trans
    ((ContinuousLinearEquiv.piCongrRight fun v : {v : InfinitePlace F // v.IsReal} =>
      ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.map (Pi.evalRingHom _ v).toMonoidHom
          (Units.map (RingHom.fst _ _).toMonoidHom w))).prodCongr
      (ContinuousLinearEquiv.piCongrRight fun v : {v : InfinitePlace F // v.IsComplex} =>
        (ContinuousLinearEquiv.unitsEquivAut ℂ
          (Units.map (Pi.evalRingHom _ v).toMonoidHom
            (Units.map (RingHom.snd _ _).toMonoidHom w))).restrictScalars ℝ))).trans
    (mixedEmbedding.euclidean.toMixed F).symm

private theorem localArchEquiv_apply (F : Type) [Field F] [NumberField F]
    (d : (InfiniteAdeleRing F)ˣ) (x : PoissonArch.Space F) :
    localArchEquiv F d x = PoissonArch.infiniteAdeleToSpace F
      (d.val * (PoissonArch.infiniteAdeleToSpace F).symm x) := by
  apply (mixedEmbedding.euclidean.toMixed F).injective
  simp only [localArchEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.prodCongr_apply,
    PoissonArch.infiniteAdeleToSpace_coordinates, map_mul]
  have hx := PoissonArch.infiniteAdeleToSpace_coordinates F
    ((PoissonArch.infiniteAdeleToSpace F).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hx
  rw [← hx]
  ext v <;> simp [ContinuousLinearEquiv.piCongrRight_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm] <;> exact Or.inl rfl

private theorem localArchEquiv_abs_det (F : Type) [Field F] [NumberField F]
    (d : (InfiniteAdeleRing F)ˣ) :
    |LinearMap.det (localArchEquiv F d).toLinearMap| = ‖d.val‖ := by
  let z := InfiniteAdeleRing.ringEquiv_mixedSpace F d.val
  let R : {v : InfinitePlace F // v.IsReal} → ℝ →ₗ[ℝ] ℝ :=
    fun v => LinearMap.mulLeft ℝ (z.1 v)
  let C : {v : InfinitePlace F // v.IsComplex} → ℂ →ₗ[ℝ] ℂ :=
    fun v => (LinearMap.mulLeft ℂ (z.2 v)).restrictScalars ℝ
  have he : (localArchEquiv F d).toLinearMap =
    (mixedEmbedding.euclidean.toMixed F).symm.toLinearMap.comp
      (((LinearMap.pi fun v => (R v).comp (LinearMap.proj v)).prodMap
        (LinearMap.pi fun v => (C v).comp (LinearMap.proj v))).comp
          (mixedEmbedding.euclidean.toMixed F).toLinearMap) := by
    ext x
    apply (mixedEmbedding.euclidean.toMixed F).injective
    change (mixedEmbedding.euclidean.toMixed F) (localArchEquiv F d x) = _
    rw [localArchEquiv_apply]
    simp only [PoissonArch.infiniteAdeleToSpace_coordinates, map_mul,
      LinearMap.prodMap_apply, ContinuousLinearEquiv.coe_coe,
      LinearMap.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hx := PoissonArch.infiniteAdeleToSpace_coordinates F
      ((PoissonArch.infiniteAdeleToSpace F).symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hx
    rw [← hx]
    ext v <;> simp [R, C, z, mul_comm]
  rw [he, ContinuousLinearEquiv.toLinearEquiv_symm]
  have hd := LinearMap.det_conj
    ((LinearMap.pi fun v => (R v).comp (LinearMap.proj v)).prodMap
      (LinearMap.pi fun v => (C v).comp (LinearMap.proj v)))
    (mixedEmbedding.euclidean.toMixed F).toLinearEquiv.symm
  simp only [LinearEquiv.symm_symm] at hd
  rw [hd, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi, abs_mul]
  have hc (c : ℂ) : LinearMap.det ((LinearMap.mulLeft ℂ c).restrictScalars ℝ) =
      Complex.normSq c := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_mulLeft, Algebra.norm_complex_apply]
  simp only [R, C, LinearMap.det_mulLeft, hc, Finset.abs_prod,
    abs_of_nonneg (Finset.prod_nonneg fun v _ => Complex.normSq_nonneg _)]
  exact (norm_arch_mixed F d.val).symm
private theorem localArchPairing_scale (F : Type) [Field F] [NumberField F]
    (d : (InfiniteAdeleRing F)ˣ) (x y : PoissonArch.Space F) :
    PoissonArch.tracePairing F (localArchEquiv F d⁻¹ x) (localArchEquiv F d y) =
      PoissonArch.tracePairing F x y := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  have hh : e (d⁻¹).val * e d.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  simp only [localArchEquiv_apply, PoissonArch.tracePairing,
    PoissonArch.infiniteAdeleToSpace_coordinates, map_mul]
  have hx := PoissonArch.infiniteAdeleToSpace_coordinates F
    ((PoissonArch.infiniteAdeleToSpace F).symm x)
  have hy := PoissonArch.infiniteAdeleToSpace_coordinates F
    ((PoissonArch.infiniteAdeleToSpace F).symm y)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hx hy
  rw [← hx, ← hy]
  congr 1
  · apply Finset.sum_congr rfl
    intro v hv
    have h := congrArg (fun z => z.1 v) hh
    simp only [Prod.fst_mul, Pi.mul_apply, Prod.fst_one, Pi.one_apply] at h ⊢
    rw [mul_mul_mul_comm, h, one_mul]
  · congr 1
    apply Finset.sum_congr rfl
    intro v hv
    have h := congrArg (fun z => z.2 v) hh
    simp only [Prod.snd_mul, Pi.mul_apply, Prod.snd_one, Pi.one_apply] at h ⊢
    rw [mul_mul_mul_comm, h, one_mul]

private theorem localArchEquiv_inv (F : Type) [Field F] [NumberField F]
    (d : (InfiniteAdeleRing F)ˣ) : localArchEquiv F d⁻¹ = (localArchEquiv F d).symm := by
  apply ContinuousLinearEquiv.symm_bijective.injective
  ext x
  apply (localArchEquiv F d⁻¹).injective
  simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_symm]
  simp only [localArchEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [← mul_assoc, Units.inv_mul, one_mul, ContinuousLinearEquiv.apply_symm_apply]

theorem traceFourier_local_unit_scale (F : Type) [Field F] [NumberField F]
    (f : PoissonArch.Space F → ℂ) (d : (InfiniteAdeleRing F)ˣ) (y : PoissonArch.Space F) :
    PoissonArch.traceFourier F (fun x => f (PoissonArch.infiniteAdeleToSpace F
      ((d⁻¹).val * (PoissonArch.infiniteAdeleToSpace F).symm x))) y =
    (‖d.val‖ : ℂ) * PoissonArch.traceFourier F f (PoissonArch.infiniteAdeleToSpace F
      (d.val * (PoissonArch.infiniteAdeleToSpace F).symm y)) := by
  let A := localArchEquiv F d
  have hdet : LinearMap.det A.symm.toLinearMap ≠ 0 := A.symm.toLinearEquiv.isUnit_det'.ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (PoissonArch.Space F)) hdet
  let g := fun x => f x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
    (PoissonArch.tracePairing F x (A y) : ℂ))
  have hi := integral_map_equiv (μ := (volume : Measure (PoissonArch.Space F)))
    A.symm.toHomeomorph.toMeasurableEquiv g
  rw [show Measure.map A.symm.toHomeomorph.toMeasurableEquiv volume =
      Measure.map A.symm.toLinearMap volume from rfl, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hi
  have hfactor : |(LinearMap.det A.symm.toLinearMap)⁻¹| = ‖d.val‖ := by
    rw [show A.symm.toLinearMap = A.toLinearEquiv.symm.toLinearMap from rfl,
      LinearEquiv.det_coe_symm, inv_inv]
    exact localArchEquiv_abs_det F d
  have hp (x : PoissonArch.Space F) : g (A.symm x) =
      f (PoissonArch.infiniteAdeleToSpace F ((d⁻¹).val *
        (PoissonArch.infiniteAdeleToSpace F).symm x)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x y : ℂ)) := by
    change f (A.symm x) * Complex.exp _ = _
    rw [← localArchEquiv_inv, localArchPairing_scale, localArchEquiv_apply]
  rw [hfactor] at hi
  change ‖d.val‖ • (∫ x, g x ∂(volume : Measure (PoissonArch.Space F))) =
    ∫ x, g (A.symm x) ∂(volume : Measure (PoissonArch.Space F)) at hi
  simp_rw [hp] at hi
  unfold PoissonArch.traceFourier PoissonArch.traceMeasure
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (PoissonArch.haarScalar_pos F).le,
    smul_eq_mul]
  rw [← hi]
  simp only [g, A, localArchEquiv_apply, Complex.real_smul]
  ring

private lemma norm_pow (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (RingOfIntegers F))
    (d : (v.adicCompletion F)ˣ) : ∃ k : ℤ, ‖d.val‖ = (v.asIdeal.absNorm : ℝ)^(-k) := by
  have hd : Valued.v d.val ≠ (0 : WithZero (Multiplicative ℤ)) := by
    exact (Valued.v.map_eq_zero_iff).not.mpr d.ne_zero
  refine ⟨-WithZero.log (Valued.v d.val), ?_⟩
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hd, neg_neg]
  simp
private lemma ballfacts (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (μv : Measure (v.adicCompletion F)) [μv.IsAddHaarMeasure] :
    0 < μv {x | ‖x‖ ≤ 1} ∧ μv {x | ‖x‖ ≤ 1} ≠ ⊤ := by
  letI : LocallyCompactSpace (v.adicCompletion F) :=
    (finite_components_locallyCompact F {v}).1 ⟨v, Finset.mem_singleton_self v⟩
  have ho : IsOpen {x : v.adicCompletion F | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : v.adicCompletion F) one_ne_zero
  have hc : IsCompact {x : v.adicCompletion F | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using
      (isCompact_closedBall (0 : v.adicCompletion F) (1 : ℝ))
  exact ⟨ho.measure_pos μv ⟨0, by simp⟩, hc.measure_lt_top.ne⟩
private lemma generic_ball_mass (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (μv : Measure (v.adicCompletion F)) [μv.IsAddHaarMeasure] (k : ℤ) :
    μv.real {x | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ)^(-k)} =
      (v.asIdeal.absNorm : ℝ)^(-k) * μv.real {x | ‖x‖ ≤ 1} := by
  let U : Set (v.adicCompletion F) := {x | ‖x‖ ≤ 1}
  let m := integerVolume F v
  have hm : 0 < m := integerVolume_pos F v
  have hU := ballfacts F v μv
  let c : ENNReal := ENNReal.ofReal m / μv U
  have hc0 : c ≠ 0 := by
    exact ENNReal.div_ne_zero.mpr ⟨by simpa using hm, hU.2⟩
  have hctop : c ≠ ⊤ := by
    apply ENNReal.div_ne_top ENNReal.ofReal_ne_top hU.1.ne'
  let ν : Measure (v.adicCompletion F) := c • μv
  haveI : ν.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul μv hc0 hctop
  have hν : ν U = ENNReal.ofReal m := by
    simp only [ν, Measure.smul_apply, smul_eq_mul, c]
    rw [ENNReal.div_mul_cancel hU.1.ne' hU.2]
  have hh := local_ball_volume F v ν hν k
  have hc : c.toReal * μv.real U = m := by
    have h := congrArg ENNReal.toReal hν
    simpa only [ν, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hm.le, Measure.real] using h
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  have hr : c.toReal * μv.real {x | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ)^(-k)} =
      (v.asIdeal.absNorm : ℝ)^(-k) * m := by
    simpa only [ν, Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul] using hh
  apply (mul_left_cancel₀ hcpos.ne')
  rw [hr, ← hc]
  ring
theorem finite_unit_integral_scale (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (μv : Measure (v.adicCompletion F)) [μv.IsAddHaarMeasure]
    (d : (v.adicCompletion F)ˣ) (f : v.adicCompletion F → ℂ) :
    (∫ x, f ((d⁻¹).val * x) ∂μv) = (‖d.val‖ : ℂ) * ∫ x, f x ∂μv := by
  let K := v.adicCompletion F
  letI : LocallyCompactSpace K :=
    (finite_components_locallyCompact F {v}).1 ⟨v, Finset.mem_singleton_self v⟩
  letI : SecondCountableTopology K := completion_secondCountable F v
  let A : K ≃ₜ+ K :=
    { DistribMulAction.toAddEquiv K d⁻¹ with
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  let ν : Measure K := μv.map A
  haveI : ν.IsAddHaarMeasure := A.isAddHaarMeasure_map μv
  let c := ν.addHaarScalarFactor μv
  have hν : ν = c • μv := Measure.isAddLeftInvariant_eq_smul ν μv
  let U : Set K := {x | ‖x‖ ≤ 1}
  have hpre : A ⁻¹' U = {x : K | ‖x‖ ≤ ‖d.val‖} := by
    ext x
    change ‖(d⁻¹).val*x‖ ≤ 1 ↔ ‖x‖ ≤ ‖d.val‖
    rw [norm_mul]
    have hi : ‖(d⁻¹).val‖ * ‖d.val‖ = 1 := by rw [← norm_mul, Units.inv_mul, norm_one]
    constructor
    · intro h
      have hh := mul_le_mul_of_nonneg_right h (norm_nonneg d.val)
      rw [mul_right_comm, hi, one_mul, one_mul] at hh
      exact hh
    · intro h
      have hh := mul_le_mul_of_nonneg_left h (norm_nonneg (d⁻¹).val)
      nlinarith [hi]
  have hUm : MeasurableSet U := by
    exact (isClosed_le continuous_norm continuous_const).measurableSet
  have hmass : ν.real U = ‖d.val‖ * μv.real U := by
    change ((μv.map A) U).toReal = _
    rw [Measure.map_apply (show Measurable A from A.continuous.measurable) hUm, hpre]
    obtain ⟨k, hk⟩ := norm_pow F v d
    rw [hk]
    exact generic_ball_mass F v μv k
  have hc : (c : ℝ) = ‖d.val‖ := by
    have hU := ballfacts F v μv
    have hm : 0 < μv.real U := ENNReal.toReal_pos hU.1.ne' hU.2
    rw [hν] at hmass
    change (((c : ENNReal) * μv U).toReal) = _ at hmass
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hmass
    exact (mul_right_cancel₀ hm.ne') hmass
  have hi := integral_map_equiv (μ := μv) A.toHomeomorph.toMeasurableEquiv f
  change (∫ x, f x ∂ν) = _ at hi
  rw [hν, integral_smul_nnreal_measure] at hi
  change (c : ℝ) • (∫ x, f x ∂μv) = ∫ x, f ((d⁻¹).val * x) ∂μv at hi
  rw [hc, Complex.real_smul] at hi
  exact hi.symm

theorem fourierIntegral_local_dilation
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (he : ∀ v, Continuous (e v))
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v))
    (d : (SLocalProduct F S)ˣ) (y : Space F S) :
    fourierIntegral F S e μ
      (fun x => tensorFunction F S fArch φ (localDilation F S d⁻¹ x)) y =
      (localDilationModule F S d : ℂ) *
        fourierIntegral F S e μ (tensorFunction F S fArch φ) (localDilation F S d y) := by
  obtain ⟨g, ψ, hg, hψ, hl, hs, hfun⟩ := tensorFunction_local_dilation_bruhatSchwartz
    F S fArch φ hlocal hsupport d
  have hfun' : (fun x => tensorFunction F S fArch φ (localDilation F S d⁻¹ x)) =
      tensorFunction F S g ψ := funext hfun
  rw [hfun', fourierIntegral_tensorFunction F S e μ he g ψ hl hs,
    fourierIntegral_tensorFunction F S e μ he fArch φ hlocal hsupport]
  let da : (InfiniteAdeleRing F)ˣ := Units.map (RingHom.fst _ _).toMonoidHom d
  have hga : PoissonArch.traceFourier F g y.1 =
      (‖d.val.1‖ : ℂ) * PoissonArch.traceFourier F fArch (localDilation F S d y).1 := by
    have hg' : (g : PoissonArch.Space F → ℂ) = fun x => fArch
      (PoissonArch.infiniteAdeleToSpace F ((da⁻¹).val * (PoissonArch.infiniteAdeleToSpace F).symm x)) := funext hg
    rw [hg']
    exact traceFourier_local_unit_scale F fArch da y.1
  rw [hga]
  have hv (v : S) : (∫ x, ψ v x * (e v (-x*y.2 v) : ℂ) ∂μ v) =
      (‖d.val.2 v‖ : ℂ) * ∫ x, φ v x * (e v (-x*(localDilation F S d y).2 v) : ℂ) ∂μ v := by
    let dv : (v.val.adicCompletion F)ˣ := Units.map
      ((Pi.evalRingHom _ v).comp (RingHom.snd _ _)).toMonoidHom d
    have hh : dv.val * (dv⁻¹).val = 1 := Units.mul_inv dv
    have hh' : ∀ x : v.val.adicCompletion F,
        -((dv⁻¹).val*x)*(dv.val*y.2 v) = -x*y.2 v := by
      intro x
      calc
        _ = -(dv.val*(dv⁻¹).val)*x*y.2 v := by ring
        _ = _ := by rw [hh]; ring
    have hi := finite_unit_integral_scale F v.val (μ v) dv
      (fun x => φ v x * (e v (-x*(dv.val*y.2 v)) : ℂ))
    simp only [hh'] at hi
    have hdv : (dv⁻¹).val = (d⁻¹).val.2 v := rfl
    have hdy : (localDilation F S d y).2 v = dv.val * y.2 v := rfl
    have hdv' : dv.val = d.val.2 v := rfl
    simpa only [hψ, hdy, hdv, hdv'] using hi
  simp_rw [hv]
  rw [Finset.prod_mul_distrib]
  simp only [localDilationModule, Complex.ofReal_mul, Complex.ofReal_prod]
  ring

end DedekindZetaZeroFree.PoissonS

end

end

end
