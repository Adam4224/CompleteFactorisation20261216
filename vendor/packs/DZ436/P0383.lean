-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0348
public import DZ436.P0359
public import DZ436.P0385
public import DZ436.P0261
public import DZ436.P0379
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.ContourIntegration.ExponentialStripGrowth
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/Mellin/VerticalContourShift.lean.
-/

noncomputable section
open MeasureTheory Filter intervalIntegral
open scoped NumberField Classical Topology Interval

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def stripReg (f : ℂ → ℂ) (ε : ℝ) (s : ℂ) : ℂ :=
  f s * Complex.exp ((ε : ℂ) * s ^ 2)

private lemma norm_exp_eps_sq (ε x T : ℝ) :
    ‖Complex.exp ((ε : ℂ) * ((x : ℂ) + (T : ℂ) * Complex.I) ^ 2)‖
      = Real.exp (ε * (x ^ 2 - T ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, pow_two,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
    sub_zero, zero_mul, mul_one, sub_neg_eq_add, zero_add]

private lemma tendsto_stripReg_zero (f : ℂ → ℂ) (s : ℂ) :
    Tendsto (fun ε : ℝ => stripReg f ε s) (𝓝[>] (0 : ℝ)) (𝓝 (f s)) := by
  have h1 : Tendsto (fun ε : ℝ => (ε : ℂ) * s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h.mul_const (s ^ 2)
  have h2 : Tendsto (fun ε : ℝ => Complex.exp ((ε : ℂ) * s ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (Complex.continuous_exp.tendsto 0).comp h1
    have h' : Tendsto (fun ε : ℝ => Complex.exp ((ε : ℂ) * s ^ 2)) (𝓝[>] (0 : ℝ))
        (𝓝 (Complex.exp 0)) := h
    rwa [Complex.exp_zero] at h'
  simpa [stripReg] using tendsto_const_nhds.mul h2

theorem integral_eq_of_exponential_strip_growth {a b : ℝ} (hab : a ≤ b)
    (f : ℂ → ℂ)
    (hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    (ha : Complex.VerticalIntegrable f a)
    (hb : Complex.VerticalIntegrable f b)
    (hgrowth : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ σ : ℝ, σ ∈ Set.Icc a b → ∀ t : ℝ,
        ‖f ((σ : ℂ) + t * Complex.I)‖ ≤ B * Real.exp (A * |t|)) :
    verticalIntegral a f = verticalIntegral b f := by
  obtain ⟨A, B, hA, hB, hgrow⟩ := hgrowth

  have hIntReg : ∀ (ε : ℝ) (c : ℝ), 0 ≤ ε → Complex.VerticalIntegrable f c →
      Integrable (fun y : ℝ => stripReg f ε ((c : ℂ) + y * Complex.I)) := by
    intro ε c hε hc
    refine (hc.norm.const_mul (Real.exp (ε * c ^ 2))).mono' ?_ ?_
    · exact hc.aestronglyMeasurable.mul (by fun_prop)
    · refine Eventually.of_forall fun y => ?_
      rw [stripReg, norm_mul, norm_exp_eps_sq]
      have h1 : Real.exp (ε * (c ^ 2 - y ^ 2)) ≤ Real.exp (ε * c ^ 2) :=
        Real.exp_le_exp.mpr (by
          rw [mul_sub]
          linarith [mul_nonneg hε (sq_nonneg y)])
      calc ‖f ((c : ℂ) + y * Complex.I)‖ * Real.exp (ε * (c ^ 2 - y ^ 2))
          = Real.exp (ε * (c ^ 2 - y ^ 2)) * ‖f ((c : ℂ) + y * Complex.I)‖ := mul_comm _ _
        _ ≤ Real.exp (ε * c ^ 2) * ‖f ((c : ℂ) + y * Complex.I)‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

  have key : ∀ ε : ℝ, 0 < ε →
      (∫ y : ℝ, stripReg f ε ((a : ℂ) + y * Complex.I)) =
      (∫ y : ℝ, stripReg f ε ((b : ℂ) + y * Complex.I)) := by
    intro ε hε
    have hIntA := hIntReg ε a hε.le ha
    have hIntB := hIntReg ε b hε.le hb
    set VA : ℝ → ℂ := fun T => ∫ y in (-T)..T, stripReg f ε ((a : ℂ) + y * Complex.I)
      with hVA
    set VB : ℝ → ℂ := fun T => ∫ y in (-T)..T, stripReg f ε ((b : ℂ) + y * Complex.I)
      with hVB

    have hC : ∀ T : ℝ,
        Complex.I * ((∫ y in (-T)..T, stripReg f ε ((b : ℂ) + y * Complex.I)) -
            (∫ y in (-T)..T, stripReg f ε ((a : ℂ) + y * Complex.I))) =
          (∫ x in a..b, stripReg f ε ((x : ℂ) + (T : ℂ) * Complex.I)) -
            (∫ x in a..b, stripReg f ε ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
      intro T
      have hd : DifferentiableOn ℂ (stripReg f ε) ([[a, b]] ×ℂ [[(-T : ℝ), T]]) := by
        intro s hs
        rw [Complex.mem_reProdIm] at hs
        have hsr : a ≤ s.re ∧ s.re ≤ b := by
          have h := hs.1
          rwa [Set.uIcc_of_le hab] at h
        have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp ((ε : ℂ) * s ^ 2)) s :=
          ((differentiableAt_const (c := (ε : ℂ))).mul (differentiableAt_id.pow 2)).cexp
        exact ((hf s hsr.1 hsr.2).mul h2).differentiableWithinAt
      have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (stripReg f ε)
        (Complex.mk a (-T)) (Complex.mk b T) hd
      simp only [smul_eq_mul] at h
      linear_combination h

    set M : ℝ := max |a| |b| with hM
    have hMnonneg : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
    have hxM : ∀ x : ℝ, x ∈ Set.Icc a b → |x| ≤ M := by
      intro x hx
      rw [abs_le]
      exact ⟨le_trans (le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le a)) hx.1,
        le_trans hx.2 (le_trans (le_abs_self b) (le_max_right _ _))⟩
    have hxMsq : ∀ x : ℝ, x ∈ Set.Icc a b → x ^ 2 ≤ M ^ 2 := by
      intro x hx
      rw [← sq_abs x, sq, sq]
      exact mul_le_mul (hxM x hx) (hxM x hx) (abs_nonneg x) hMnonneg
    have hbound : ∀ x : ℝ, x ∈ Set.Icc a b → ∀ t : ℝ,
        ‖stripReg f ε ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          B * Real.exp (ε * M ^ 2 + A * |t| - ε * t ^ 2) := by
      intro x hx t
      calc ‖stripReg f ε ((x : ℂ) + (t : ℂ) * Complex.I)‖
          = ‖f ((x : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (ε * (x ^ 2 - t ^ 2)) := by
            rw [stripReg, norm_mul, norm_exp_eps_sq]
        _ ≤ (B * Real.exp (A * |t|)) * Real.exp (ε * (x ^ 2 - t ^ 2)) :=
            mul_le_mul_of_nonneg_right (hgrow x hx t) (Real.exp_nonneg _)
        _ = B * Real.exp (A * |t| + ε * (x ^ 2 - t ^ 2)) := by
            rw [Real.exp_add]; ring
        _ ≤ B * Real.exp (ε * M ^ 2 + A * |t| - ε * t ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
            nlinarith [hxMsq x hx, hε.le]
    have hu : Tendsto (fun T : ℝ => ε * T ^ 2 - A * T - ε * M ^ 2) atTop atTop := by
      have hlin : Tendsto (fun T : ℝ => ε * T + (-A)) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-A)
          ((tendsto_const_mul_atTop_of_pos hε).mpr tendsto_id)
      have hmul : Tendsto (fun T : ℝ => T * (ε * T + (-A))) atTop atTop :=
        tendsto_id.atTop_mul_atTop₀ hlin
      have hfin : Tendsto (fun T : ℝ => T * (ε * T + (-A)) + (-(ε * M ^ 2))) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-(ε * M ^ 2)) hmul
      refine hfin.congr' (Eventually.of_forall fun T => ?_)
      ring_nf
    have hexp : Tendsto (fun T : ℝ => Real.exp (ε * M ^ 2 + A * T - ε * T ^ 2))
        atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
      refine h.congr' (Eventually.of_forall fun T => ?_)
      simp only [Function.comp_apply, Real.exp_injective.eq_iff]
      ring_nf
    have hexp' : Tendsto (fun T : ℝ => Real.exp (ε * M ^ 2 + A * |T| - ε * T ^ 2))
        atTop (𝓝 0) := by
      refine hexp.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [abs_of_nonneg hT]
    have hHB : Tendsto (fun T : ℝ => B * Real.exp (ε * M ^ 2 + A * |T| - ε * T ^ 2))
        atTop (𝓝 0) := by
      simpa using hexp'.const_mul B
    have hHA : Tendsto (fun T : ℝ => ∫ x in a..b, stripReg f ε ((x : ℂ) + (T : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _)
        (Eventually.of_forall fun T => ?_) (by simpa using hHB.mul_const |b - a|)
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      have hx' : x ∈ Set.Icc a b := by
        have h := hx
        rw [Set.uIoc_of_le hab] at h
        exact Set.Ioc_subset_Icc_self h
      exact hbound x hx' T
    have hHAm : Tendsto
        (fun T : ℝ => ∫ x in a..b, stripReg f ε ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _)
        (Eventually.of_forall fun T => ?_) (by simpa using hHB.mul_const |b - a|)
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      have hx' : x ∈ Set.Icc a b := by
        have h := hx
        rw [Set.uIoc_of_le hab] at h
        exact Set.Ioc_subset_Icc_self h
      simpa only [abs_neg, neg_sq] using hbound x hx' (-T)

    have tVA : Tendsto VA atTop (𝓝 (∫ y : ℝ, stripReg f ε ((a : ℂ) + y * Complex.I))) := by
      rw [hVA]
      exact intervalIntegral_tendsto_integral hIntA tendsto_neg_atTop_atBot tendsto_id
    have tVB : Tendsto VB atTop (𝓝 (∫ y : ℝ, stripReg f ε ((b : ℂ) + y * Complex.I))) := by
      rw [hVB]
      exact intervalIntegral_tendsto_integral hIntB tendsto_neg_atTop_atBot tendsto_id
    have t1 : Tendsto (fun T : ℝ => Complex.I *
          ((∫ y in (-T)..T, stripReg f ε ((b : ℂ) + y * Complex.I)) -
            (∫ y in (-T)..T, stripReg f ε ((a : ℂ) + y * Complex.I))))
        atTop (𝓝 (Complex.I * ((∫ y : ℝ, stripReg f ε ((b : ℂ) + y * Complex.I)) -
            (∫ y : ℝ, stripReg f ε ((a : ℂ) + y * Complex.I))))) :=
      (tVB.sub tVA).const_mul Complex.I
    have t2 : Tendsto (fun T : ℝ => Complex.I *
          ((∫ y in (-T)..T, stripReg f ε ((b : ℂ) + y * Complex.I)) -
            (∫ y in (-T)..T, stripReg f ε ((a : ℂ) + y * Complex.I))))
        atTop (𝓝 0) := by
      have h3 : Tendsto (fun T : ℝ =>
          (∫ x in a..b, stripReg f ε ((x : ℂ) + (T : ℂ) * Complex.I)) -
            (∫ x in a..b, stripReg f ε ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))
          atTop (𝓝 0) := by simpa using hHA.sub hHAm
      exact Tendsto.congr' (Eventually.of_forall fun T => (hC T).symm) h3
    have hlim : Complex.I * ((∫ y : ℝ, stripReg f ε ((b : ℂ) + y * Complex.I)) -
        (∫ y : ℝ, stripReg f ε ((a : ℂ) + y * Complex.I))) = 0 :=
      tendsto_nhds_unique t1 t2
    rcases mul_eq_zero.mp hlim with h0 | h0
    · exact absurd h0 Complex.I_ne_zero
    · exact (sub_eq_zero.mp h0).symm

  have hlimit : ∀ c : ℝ, Complex.VerticalIntegrable f c →
      Tendsto (fun ε : ℝ => ∫ y : ℝ, stripReg f ε ((c : ℂ) + y * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ y : ℝ, f ((c : ℂ) + y * Complex.I))) := by
    intro c hc
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ => Real.exp (c ^ 2) * ‖f ((c : ℂ) + y * Complex.I)‖) ?_ ?_ ?_ ?_
    · filter_upwards with ε
      exact hc.aestronglyMeasurable.mul (by fun_prop)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
      refine Eventually.of_forall fun y => ?_
      rw [stripReg, norm_mul, norm_exp_eps_sq]
      calc ‖f ((c : ℂ) + y * Complex.I)‖ * Real.exp (ε * (c ^ 2 - y ^ 2))
          = Real.exp (ε * (c ^ 2 - y ^ 2)) * ‖f ((c : ℂ) + y * Complex.I)‖ := mul_comm _ _
        _ ≤ Real.exp (c ^ 2) * ‖f ((c : ℂ) + y * Complex.I)‖ := by
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
            nlinarith [mul_nonneg hε.1.le (sq_nonneg y),
              mul_le_of_le_one_left (sq_nonneg c) hε.2.le]
    · exact hc.norm.const_mul _
    · refine Eventually.of_forall fun y => tendsto_stripReg_zero f ((c : ℂ) + y * Complex.I)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ y : ℝ, stripReg f ε ((a : ℂ) + y * Complex.I)) =
      (∫ y : ℝ, stripReg f ε ((b : ℂ) + y * Complex.I)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact key ε hε
  have hBeq : Tendsto (fun ε : ℝ => ∫ y : ℝ, stripReg f ε ((b : ℂ) + y * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y : ℝ, f ((a : ℂ) + y * Complex.I))) :=
    Tendsto.congr' hev (hlimit a ha)
  have heq : (∫ y : ℝ, f ((a : ℂ) + y * Complex.I)) =
      (∫ y : ℝ, f ((b : ℂ) + y * Complex.I)) :=
    tendsto_nhds_unique hBeq (hlimit b hb)
  simp only [verticalIntegral, heq]

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.ContourIntegration.SimplePoleResidueSums
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Source: lean/OAI/NumberTheory/DirichletL/PrincipalMellinResidues.lean.
-/

open scoped NumberField Classical Real
open MeasureTheory Filter

namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem integral_div_sq_add_sq (α : ℝ) (hα : α ≠ 0) :
    ∫ t : ℝ, α / (α^2 + t^2) = π * α / |α| := by
  have hpt : (fun t : ℝ => α / (α^2 + t^2))
      = fun t => (1/α) * (1 + ((1/α) * t)^2)⁻¹ := by
    funext t
    field_simp
  rw [hpt, MeasureTheory.integral_const_mul, integral_univ_inv_one_add_mul_sq]
  simp only [one_div, abs_inv]
  field_simp
  rw [sq_abs]

theorem re_simplePoleKernel (α β t : ℝ) :
    (((1:ℂ)/((α:ℂ) + t*Complex.I) - (1:ℂ)/((β:ℂ) + t*Complex.I))).re
      = α/(α^2+t^2) - β/(β^2+t^2) := by
  simp [one_div, Complex.inv_re, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re] <;> ring_nf

theorem im_simplePoleKernel (α β t : ℝ) :
    (((1:ℂ)/((α:ℂ) + t*Complex.I) - (1:ℂ)/((β:ℂ) + t*Complex.I))).im
      = t/(β^2+t^2) - t/(α^2+t^2) := by
  simp [one_div, Complex.inv_im, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_im] <;> ring_nf

private lemma min_sq_one_mul_le (δ t : ℝ) : min (δ^2) 1 * (1 + t^2) ≤ δ^2 + t^2 := by
  rcases le_or_gt (δ^2) 1 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h.le]; nlinarith

private lemma integrable_div_sq_add_sq (α : ℝ) (hα : α ≠ 0) :
    Integrable (fun t : ℝ => α / (α^2 + t^2)) := by
  have hb : (1/α) ≠ 0 := by simp [hα]
  refine ((integrable_inv_one_add_mul_sq hb).const_mul (1/α)).congr
    (Eventually.of_forall fun t => ?_)
  simp only [Pi.mul_apply, smul_eq_mul]
  field_simp

private lemma poleKernel_eq (c α t : ℝ) :
    (((c:ℂ) + t*Complex.I) - (α:ℂ))⁻¹ = (1:ℂ)/(((c - α : ℝ) : ℂ) + t*Complex.I) := by
  simp only [one_div]
  congr 1
  push_cast
  ring

private lemma integrable_im_poleKernel (δ1 δ2 : ℝ) (h1 : δ1 ≠ 0) (h2 : δ2 ≠ 0) :
    Integrable (fun t : ℝ => t/(δ2^2+t^2) - t/(δ1^2+t^2)) := by
  have hcont : Continuous fun t : ℝ => t/(δ2^2+t^2) - t/(δ1^2+t^2) := by
    refine Continuous.sub ?_ ?_
    · exact continuous_id.div (by fun_prop) fun t => ne_of_gt (by positivity)
    · exact continuous_id.div (by fun_prop) fun t => ne_of_gt (by positivity)
  refine Integrable.mono'
    (g := fun t : ℝ => (|δ1^2 - δ2^2| / (min (δ1^2) 1 * min (δ2^2) 1)) * (1 + t^2)⁻¹)
    (integrable_inv_one_add_sq.const_mul _) hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  have ht1 : (0:ℝ) < δ1^2 + t^2 := by positivity
  have ht2 : (0:ℝ) < δ2^2 + t^2 := by positivity
  have hD : (0:ℝ) < (δ1^2+t^2)*(δ2^2+t^2) := mul_pos ht1 ht2
  have hid : t/(δ2^2+t^2) - t/(δ1^2+t^2)
      = t*(δ1^2-δ2^2)/((δ1^2+t^2)*(δ2^2+t^2)) := by
    field_simp
    ring
  have hden : min (δ1^2) 1 * min (δ2^2) 1 * (1+t^2)^2 ≤ (δ1^2+t^2)*(δ2^2+t^2) := by
    have := mul_le_mul (min_sq_one_mul_le δ1 t) (min_sq_one_mul_le δ2 t)
      (by positivity) (by positivity)
    nlinarith [this]
  have hstep1 : |t*(δ1^2-δ2^2)| / ((δ1^2+t^2)*(δ2^2+t^2))
      ≤ |t*(δ1^2-δ2^2)| / (min (δ1^2) 1 * min (δ2^2) 1 * (1+t^2)^2) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
  have hstep2 : |t*(δ1^2-δ2^2)| / (min (δ1^2) 1 * min (δ2^2) 1 * (1+t^2)^2)
      = (|δ1^2 - δ2^2| / (min (δ1^2) 1 * min (δ2^2) 1)) * (|t|/(1+t^2)) * (1 + t^2)⁻¹ := by
    rw [abs_mul]
    field_simp
  have hratio : |t|/(1+t^2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg t, abs_nonneg t, sq_abs t]
  rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos hD]
  calc |t*(δ1^2-δ2^2)| / ((δ1^2+t^2)*(δ2^2+t^2))
      ≤ |t*(δ1^2-δ2^2)| / (min (δ1^2) 1 * min (δ2^2) 1 * (1+t^2)^2) := hstep1
    _ = (|δ1^2 - δ2^2| / (min (δ1^2) 1 * min (δ2^2) 1)) * (|t|/(1+t^2)) * (1 + t^2)⁻¹ :=
        hstep2
    _ ≤ (|δ1^2 - δ2^2| / (min (δ1^2) 1 * min (δ2^2) 1)) * 1 * (1 + t^2)⁻¹ := by gcongr
    _ = (|δ1^2 - δ2^2| / (min (δ1^2) 1 * min (δ2^2) 1)) * (1 + t^2)⁻¹ := by ring

private lemma integrable_poleKernel (δ1 δ2 : ℝ) (h1 : δ1 ≠ 0) (h2 : δ2 ≠ 0) :
    Integrable (fun t : ℝ =>
        (1:ℂ)/((δ1:ℂ) + t*Complex.I) - (1:ℂ)/((δ2:ℂ) + t*Complex.I)) := by
  have hre : (fun t : ℝ => RCLike.re ((1:ℂ)/((δ1:ℂ) + t*Complex.I) - (1:ℂ)/((δ2:ℂ) + t*Complex.I)))
      = fun t : ℝ => δ1/(δ1^2+t^2) - δ2/(δ2^2+t^2) :=
    funext fun t => re_simplePoleKernel δ1 δ2 t
  have him : (fun t : ℝ => RCLike.im ((1:ℂ)/((δ1:ℂ) + t*Complex.I) - (1:ℂ)/((δ2:ℂ) + t*Complex.I)))
      = fun t : ℝ => t/(δ2^2+t^2) - t/(δ1^2+t^2) :=
    funext fun t => im_simplePoleKernel δ1 δ2 t
  have hreint : Integrable (fun t : ℝ =>
      RCLike.re ((1:ℂ)/((δ1:ℂ) + t*Complex.I) - (1:ℂ)/((δ2:ℂ) + t*Complex.I))) := by
    rw [hre]
    exact (integrable_div_sq_add_sq δ1 h1).sub (integrable_div_sq_add_sq δ2 h2)
  have himint : Integrable (fun t : ℝ =>
      RCLike.im ((1:ℂ)/((δ1:ℂ) + t*Complex.I) - (1:ℂ)/((δ2:ℂ) + t*Complex.I))) := by
    rw [him]; exact integrable_im_poleKernel δ1 δ2 h1 h2
  rw [← Integrable.re_im_iff]
  exact ⟨hreint, himint⟩

private lemma integral_poleKernel (δ1 δ2 : ℝ) (h1 : δ1 ≠ 0) (h2 : δ2 ≠ 0) :
    ∫ t : ℝ, ((1:ℂ)/((δ1:ℂ) + t*Complex.I) - (1:ℂ)/((δ2:ℂ) + t*Complex.I))
      = ((π * (δ1/|δ1| - δ2/|δ2|) : ℝ) : ℂ) := by
  set K : ℝ → ℂ := fun t =>
    (1:ℂ)/((δ1:ℂ) + t*Complex.I) - (1:ℂ)/((δ2:ℂ) + t*Complex.I) with hKdef
  have hK : Integrable K := integrable_poleKernel δ1 δ2 h1 h2
  have hre : (fun t : ℝ => RCLike.re (K t)) = fun t : ℝ => δ1/(δ1^2+t^2) - δ2/(δ2^2+t^2) :=
    funext fun t => re_simplePoleKernel δ1 δ2 t
  have him : (fun t : ℝ => RCLike.im (K t)) = fun t : ℝ => t/(δ2^2+t^2) - t/(δ1^2+t^2) :=
    funext fun t => im_simplePoleKernel δ1 δ2 t
  have hIre : ∫ t : ℝ, RCLike.re (K t) = π * δ1/|δ1| - π * δ2/|δ2| := by
    rw [hre, integral_sub (integrable_div_sq_add_sq δ1 h1) (integrable_div_sq_add_sq δ2 h2),
      integral_div_sq_add_sq δ1 h1, integral_div_sq_add_sq δ2 h2]
  have hIim : ∫ t : ℝ, RCLike.im (K t) = 0 := by
    rw [him]
    set g : ℝ → ℝ := fun t => t/(δ2^2+t^2) - t/(δ1^2+t^2) with hgdef
    have hodd : ∀ t : ℝ, g (-t) = -g t := by intro t; simp only [hgdef]; ring
    have h1 : ∫ t : ℝ, g (-t) = ∫ t : ℝ, g t := integral_neg_eq_self g volume
    rw [funext hodd] at h1
    have h2 : ∫ t : ℝ, -g t = -∫ t : ℝ, g t := integral_neg g
    rw [h2] at h1
    linarith
  rw [← integral_re_add_im hK, hIre, hIim]
  simp
  ring

private lemma verticalIntegral_poleKernel (c α β : ℝ) (hα : c ≠ α) (hβ : c ≠ β) :
    verticalIntegral c (fun s : ℂ => (s - (α:ℂ))⁻¹ - (s - (β:ℂ))⁻¹)
      = ((((c-α)/|c-α| - (c-β)/|c-β|)/2 : ℝ) : ℂ) := by
  rw [verticalIntegral]
  have h1 : (fun t : ℝ => (((c:ℂ) + t*Complex.I) - (α:ℂ))⁻¹ - (((c:ℂ) + t*Complex.I) - (β:ℂ))⁻¹)
      = fun t : ℝ =>
        (1:ℂ)/(((c - α : ℝ) : ℂ) + t*Complex.I) - (1:ℂ)/(((c - β : ℝ) : ℂ) + t*Complex.I) := by
    funext t
    rw [poleKernel_eq c α t, poleKernel_eq c β t]
  rw [h1, integral_poleKernel (c-α) (c-β) (sub_ne_zero.mpr hα) (sub_ne_zero.mpr hβ)]
  push_cast
  field_simp

private theorem verticalIntegral_sum {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℂ → ℂ)
    (hf : ∀ i, Complex.VerticalIntegrable (f i) c) :
    verticalIntegral c (fun s => ∑ i, f i s) = ∑ i, verticalIntegral c (f i) := by
  simp only [verticalIntegral]
  rw [integral_finsetSum Finset.univ (fun i _ => hf i), Finset.mul_sum]

theorem verticalIntegral_sub_eq_sum_residues
    {a b : ℝ} (hab : a < b) (n : ℕ) (p : Fin n → ℝ) (R : Fin n → ℂ)
    (hp_distinct : Function.Injective p) (hp_strip : ∀ j, p j ∈ Set.Ioo a b)
    (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hstrip : {s : ℂ | s.re ∈ Set.Icc a b} ⊆ U)
    (hf_holo : DifferentiableOn ℂ f (U \ Set.range (fun j => (p j : ℂ))))
    (hregular : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ s ∈ U, (∀ j, s ≠ (p j : ℂ)) →
        g s = f s - ∑ j : Fin n, R j / (s - (p j : ℂ)))
    (ha : Complex.VerticalIntegrable f a) (hb : Complex.VerticalIntegrable f b)
    (hgrowth : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ k) :
    verticalIntegral b f - verticalIntegral a f = ∑ j : Fin n, R j := by
  obtain ⟨g, hg, hreg⟩ := hregular
  obtain ⟨C, k, hC, hbound⟩ := hgrowth
  let Q : ℝ := b + 1
  let φ : ℂ → ℂ := fun s => ∑ j, R j * ((s - (p j : ℂ))⁻¹ - (s - (Q : ℂ))⁻¹)
  let H : ℂ → ℂ := fun s => g s + ∑ j, R j / (s - (Q : ℂ))
  have hQ : b < Q := by dsimp [Q]; linarith
  have hQne (s : ℂ) (hs : s.re ∈ Set.Icc a b) : s - (Q : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.re (sub_eq_zero.mp he)
    simp only [Complex.ofReal_re] at hh
    linarith [hs.2]
  have hHdiff (s : ℂ) (hs : s.re ∈ Set.Icc a b) : DifferentiableAt ℂ H s := by
    apply DifferentiableAt.add (hg.differentiableAt (hU.mem_nhds (hstrip hs)))
    apply DifferentiableAt.fun_sum
    intro j hj
    exact (differentiableAt_const (R j)).div (differentiableAt_id.sub_const _) (hQne s hs)
  have hHeq (s : ℂ) (hs : s.re ∈ Set.Icc a b) (hp : ∀ j, s ≠ (p j : ℂ)) :
      H s = f s - φ s := by
    dsimp [H, φ]
    rw [hreg s (hstrip hs) hp]
    simp_rw [mul_sub, ← div_eq_mul_inv]
    rw [Finset.sum_sub_distrib]
    ring
  have hφint (c : ℝ) (hc : c = a ∨ c = b) : Complex.VerticalIntegrable φ c := by
    have hcp (j : Fin n) : c ≠ p j := by
      rcases hc with rfl | rfl
      · exact ne_of_lt (hp_strip j).1
      · exact ne_of_gt (hp_strip j).2
    have hcQ : c ≠ Q := by rcases hc with rfl | rfl <;> linarith
    apply integrable_finsetSum
    intro j hj
    have hi := (integrable_poleKernel (c-p j) (c-Q)
      (sub_ne_zero.mpr (hcp j)) (sub_ne_zero.mpr hcQ)).const_mul (R j)
    convert hi using 1
    funext t
    simp only [φ, poleKernel_eq]
  have hHline (c : ℝ) (hc : c = a ∨ c = b) :
      (fun t : ℝ => H ((c : ℂ) + t * Complex.I)) =
        fun t : ℝ => f ((c : ℂ) + t * Complex.I) - φ ((c : ℂ) + t * Complex.I) := by
    funext t
    apply hHeq
    · rcases hc with rfl | rfl <;> simp [hab.le]
    · intro j he
      have hh := congrArg Complex.re he
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_self, add_zero] at hh
      rcases hc with rfl | rfl <;> linarith [(hp_strip j).1, (hp_strip j).2]
  have hHa : Complex.VerticalIntegrable H a := by
    change Integrable (fun t : ℝ => H ((a : ℂ) + t * Complex.I))
    rw [hHline a (Or.inl rfl)]
    exact ha.sub (hφint a (Or.inl rfl))
  have hHb : Complex.VerticalIntegrable H b := by
    change Integrable (fun t : ℝ => H ((b : ℂ) + t * Complex.I))
    rw [hHline b (Or.inr rfl)]
    exact hb.sub (hφint b (Or.inr rfl))
  have hHtail : ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
      ‖H ((σ : ℂ) + t * Complex.I)‖ ≤ (C + 2 * ∑ j, ‖R j‖) * (1 + |t|)^k := by
    intro σ t hσ ht
    let s : ℂ := (σ : ℂ) + t * Complex.I
    have hs : s.re ∈ Set.Icc a b := by simpa [s] using hσ
    have htn : t ≠ 0 := by intro he; simp [he] at ht; linarith
    have hpn (j : Fin n) : s ≠ (p j : ℂ) := by
      intro he
      have := congrArg Complex.im he
      simp [s] at this
      exact htn this
    have hinv (r : ℝ) : ‖(s - (r : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      apply inv_le_one_of_one_le₀
      have hh := Complex.abs_im_le_norm (s - (r : ℂ))
      simp only [s, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
        mul_one, mul_zero, add_zero, zero_add, sub_zero] at hh
      exact ht.trans hh
    have hφ : ‖φ s‖ ≤ 2 * ∑ j, ‖R j‖ := by
      dsimp [φ]
      calc ‖∑ j, R j * ((s - (p j : ℂ))⁻¹ - (s - (Q : ℂ))⁻¹)‖
          ≤ ∑ j, ‖R j * ((s - (p j : ℂ))⁻¹ - (s - (Q : ℂ))⁻¹)‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖R j‖ * 2 := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact (norm_sub_le _ _).trans (by linarith [hinv (p j), hinv Q])
        _ = 2 * ∑ j, ‖R j‖ := by rw [← Finset.sum_mul]; ring
    have hpw : 1 ≤ (1 + |t|)^k := one_le_pow₀ (by linarith [abs_nonneg t])
    rw [hHeq s hs hpn]
    calc ‖f s - φ s‖ ≤ ‖f s‖ + ‖φ s‖ := norm_sub_le _ _
      _ ≤ C * (1 + |t|)^k + 2 * ∑ j, ‖R j‖ := add_le_add (hbound σ t hσ ht) hφ
      _ ≤ (C + 2 * ∑ j, ‖R j‖) * (1 + |t|)^k := by
        have hsum : 0 ≤ 2 * ∑ j, ‖R j‖ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hpw hsum]
  have hHgrow : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
        ‖H ((σ : ℂ) + t * Complex.I)‖ ≤ B * Real.exp (A * |t|) := by
    let J : ℂ → ℂ := fun s => (Real.exp (-|s.im|) : ℂ) * H s
    have hJcont : ContinuousOn J {s : ℂ | s.re ∈ Set.Icc a b} := by
      apply ContinuousOn.mul
      · fun_prop
      · exact fun s hs => (hHdiff s hs).continuousAt.continuousWithinAt
    have hD : 0 ≤ C + 2 * ∑ j, ‖R j‖ := by positivity
    have htail : ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
        ‖J ((σ : ℂ) + t * Complex.I)‖ ≤ B := by
      refine ⟨(C + 2 * ∑ j, ‖R j‖) * (k.factorial : ℝ) * Real.exp 1, by positivity, ?_⟩
      intro σ t hσ ht
      have hk : (1 + |t|)^k ≤ (k.factorial : ℝ) * Real.exp (1 + |t|) := by
        have hh := Real.pow_div_factorial_le_exp (1 + |t|) (show 0 ≤ 1 + |t| by positivity) k
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))).mp hh |>.trans_eq (mul_comm _ _)
      have hn : ‖J ((σ : ℂ) + t * Complex.I)‖ =
          Real.exp (-|t|) * ‖H ((σ : ℂ) + t * Complex.I)‖ := by
        simp [J, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      rw [hn]
      calc Real.exp (-|t|) * ‖H ((σ : ℂ) + t * Complex.I)‖
          ≤ Real.exp (-|t|) * ((C + 2 * ∑ j, ‖R j‖) * (1 + |t|)^k) :=
            mul_le_mul_of_nonneg_left (hHtail σ t hσ ht) (Real.exp_pos _).le
        _ ≤ Real.exp (-|t|) * ((C + 2 * ∑ j, ‖R j‖) * ((k.factorial : ℝ) * Real.exp (1 + |t|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hD) (Real.exp_pos _).le
        _ = _ := by
          rw [Real.exp_add, Real.exp_neg]
          field_simp
    obtain ⟨B, hB, hJB⟩ := Subquadratic.strip_bound_of_tail_bound J hJcont htail
    refine ⟨1, B, by norm_num, hB, fun σ hσ t => ?_⟩
    have hh := hJB σ t hσ
    have hn : ‖J ((σ : ℂ) + t * Complex.I)‖ =
        Real.exp (-|t|) * ‖H ((σ : ℂ) + t * Complex.I)‖ := by
      simp [J, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    rw [hn, Real.exp_neg] at hh
    have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos |t|).le
    have he : (Real.exp |t|)⁻¹ * ‖H ((σ : ℂ) + t * Complex.I)‖ * Real.exp |t| =
        ‖H ((σ : ℂ) + t * Complex.I)‖ := by field_simp
    simpa only [one_mul, he] using hh'
  have hshift := integral_eq_of_exponential_strip_growth hab.le H
    (fun s hsa hsb => hHdiff s ⟨hsa, hsb⟩) hHa hHb hHgrow
  have hφval (c : ℝ) (hc : c = a ∨ c = b) :
      verticalIntegral c φ = if c = a then 0 else ∑ j, R j := by
    have hcp (j : Fin n) : c ≠ p j := by
      rcases hc with rfl | rfl
      · exact ne_of_lt (hp_strip j).1
      · exact ne_of_gt (hp_strip j).2
    have hcQ : c ≠ Q := by rcases hc with rfl | rfl <;> linarith
    have hint (j : Fin n) : Complex.VerticalIntegrable
        (fun s => R j * ((s - (p j : ℂ))⁻¹ - (s - (Q : ℂ))⁻¹)) c := by
      have hi := (integrable_poleKernel (c-p j) (c-Q)
        (sub_ne_zero.mpr (hcp j)) (sub_ne_zero.mpr hcQ)).const_mul (R j)
      change Integrable (fun t : ℝ => R j * ((((c : ℂ) + t * Complex.I) - (p j : ℂ))⁻¹ - (((c : ℂ) + t * Complex.I) - (Q : ℂ))⁻¹))
      convert hi using 1
      funext t
      simp only [poleKernel_eq]
    change verticalIntegral c (fun s => ∑ j, R j * ((s - (p j : ℂ))⁻¹ - (s - (Q : ℂ))⁻¹)) = _
    rw [verticalIntegral_sum c _ hint]
    have hmul (j : Fin n) : verticalIntegral c
        (fun s => R j * ((s - (p j : ℂ))⁻¹ - (s - (Q : ℂ))⁻¹)) =
        R j * verticalIntegral c (fun s => (s - (p j : ℂ))⁻¹ - (s - (Q : ℂ))⁻¹) := by
      simp only [verticalIntegral, integral_const_mul]
      ring
    simp_rw [hmul, verticalIntegral_poleKernel c _ Q (hcp _) hcQ]
    rcases hc with hca | hcb
    · subst c
      have haQ : a - Q < 0 := by linarith
      have hs (j : Fin n) : a - p j < 0 := by linarith [(hp_strip j).1]
      simp only [if_pos rfl]
      apply Finset.sum_eq_zero
      intro j hj
      rw [abs_of_neg (hs j), abs_of_neg haQ]
      have hpne : a - p j ≠ 0 := ne_of_lt (hs j)
      have hQne : a - Q ≠ 0 := ne_of_lt haQ
      field_simp
      norm_num
    · subst c
      have hbQ : b - Q < 0 := by linarith
      have hs (j : Fin n) : 0 < b - p j := by linarith [(hp_strip j).2]
      simp only [if_neg (ne_of_gt hab)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [abs_of_pos (hs j), abs_of_neg hbQ]
      have hpne : b - p j ≠ 0 := ne_of_gt (hs j)
      have hQne : b - Q ≠ 0 := ne_of_lt hbQ
      field_simp
      norm_num
  have hVI (c : ℝ) (hc : c = a ∨ c = b) (hi : Complex.VerticalIntegrable f c) :
      verticalIntegral c H = verticalIntegral c f - verticalIntegral c φ := by
    unfold verticalIntegral
    rw [hHline c hc, integral_sub hi (hφint c hc), mul_sub]
  rw [hVI a (Or.inl rfl) ha, hVI b (Or.inr rfl) hb,
    hφval a (Or.inl rfl), hφval b (Or.inr rfl)] at hshift
  simp only [if_pos, if_neg (ne_of_gt hab), sub_zero] at hshift
  linear_combination -hshift

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.MellinStripInversion
section








/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Vendor.LogReflection

theorem strip_inverse_api (K : ℂ → ℂ) (a b : ℝ)
    (hhol : ∀ s : ℂ, a < s.re → s.re < b → DifferentiableAt ℂ K s)
    (hrapid : ∀ u v : ℝ, a < u → u ≤ v → v < b → ∀ N : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, u ≤ σ → σ ≤ v → 1 ≤ |t| →
        (1 + |t|) ^ N * ‖K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C) :
    (∀ c d x : ℝ, a < c → c < b → a < d → d < b → 0 < x →
      mellinInv c K x = mellinInv d K x) ∧
    (∀ c : ℝ, a < c → c < b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
        ‖mellinInv c K x‖ ≤ C * Real.rpow x (-c)) := by
  open MeasureTheory in
  have hshift : ∀ c d x : ℝ, a < c → c ≤ d → d < b → 0 < x →
      mellinInv c K x = mellinInv d K x := by
    intro c d x hac hcd hdb hx
    have hcb : c < b := lt_of_le_of_lt hcd hdb
    have had : a < d := lt_of_lt_of_le hac hcd
    haveI : NeZero (x : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hx.ne'⟩
    have hpow : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ (-s)) :=
      (differentiable_const_cpow_of_neZero (x : ℂ)).comp differentiable_neg
    have hKcont : ContinuousOn K {s : ℂ | s.re ∈ Set.Icc c d} := by
      intro s hs
      exact (hhol s (lt_of_lt_of_le hac hs.1)
        (lt_of_le_of_lt hs.2 hdb)).continuousAt.continuousWithinAt
    obtain ⟨B, hB, hbound⟩ := Subquadratic.strip_bound_of_tail_bound K hKcont (by
      obtain ⟨C, hC, htail⟩ := hrapid c d hac hcd hdb 0
      exact ⟨C, hC, fun σ t hσ ht => by simpa using htail σ t hσ.1 hσ.2 ht⟩)
    have hrpow : ∀ σ : ℝ, c ≤ σ → σ ≤ d →
        Real.rpow x (-σ) ≤ max (Real.rpow x (-c)) (Real.rpow x (-d)) := by
      intro σ hcσ hσd
      rcases le_total 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans
          (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)).trans
          (le_max_right _ _)
    rw [mellinInv_eq_verticalIntegral c K hx, mellinInv_eq_verticalIntegral d K hx]
    refine integral_eq_of_exponential_strip_growth hcd
      (fun s => (x : ℂ) ^ (-s) * K s) ?_ ?_ ?_ ?_
    · intro s hs1 hs2
      exact hpow.differentiableAt.mul
        (hhol s (lt_of_lt_of_le hac hs1) (lt_of_le_of_lt hs2 hdb))
    · exact (strip_integrability K a b hhol hrapid c hac hcb).2 x hx
    · exact (strip_integrability K a b hhol hrapid d had hdb).2 x hx
    · refine ⟨0, max (Real.rpow x (-c)) (Real.rpow x (-d)) * B, le_rfl,
        mul_nonneg ((Real.rpow_nonneg hx.le _).trans (le_max_left _ _)) hB, ?_⟩
      intro σ hσ t
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        sub_self, add_zero, Real.exp_zero, one_mul, zero_mul, mul_one]
      exact mul_le_mul (hrpow σ hσ.1 hσ.2) (hbound σ t hσ) (norm_nonneg _)
        ((Real.rpow_nonneg hx.le _).trans (le_max_left _ _))
  constructor
  · intro c d x hac hcb had hdb hx
    rcases le_total c d with hcd | hdc
    · exact hshift c d x hac hcd hdb hx
    · exact (hshift d c x had hdc hcb hx).symm
  · intro c hac hcb
    let P : ℝ := ‖(1 / (2 * Real.pi) : ℂ)‖
    let L : ℝ := ∫ t : ℝ, ‖K ((c : ℂ) + (t : ℂ) * Complex.I)‖
    have hP : 0 ≤ P := norm_nonneg _
    have hL : 0 ≤ L := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
    refine ⟨P * L, mul_nonneg hP hL, ?_⟩
    intro x hx1
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hnorm : (∫ t : ℝ, ‖(x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        K ((c : ℂ) + (t : ℂ) * Complex.I)‖) = Real.rpow x (-c) * L := by
      simp_rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        sub_self, add_zero]
      exact MeasureTheory.integral_const_mul _ _
    rw [mellinInv_eq_verticalIntegral c K hx, verticalIntegral, norm_mul]
    calc
      P * ‖∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
          K ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ P * (∫ t : ℝ, ‖(x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
            K ((c : ℂ) + (t : ℂ) * Complex.I)‖) :=
        mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) hP
      _ = (P * L) * Real.rpow x (-c) := by rw [hnorm]; ring

end DedekindZetaZeroFree.LargeSieve.Vendor.LogReflection

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.InverseMellinRepresentation
section







noncomputable section
open MeasureTheory Filter
open scoped Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

def fieldTransform (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then mellinInv 2 (B D r h) x else 0

private lemma rpow_neg_le_max (c x σ : ℝ) (hx : 0 < x)
    (h : (c ≤ σ ∧ σ ≤ 2) ∨ (2 ≤ σ ∧ σ ≤ c)) :
    x ^ (-σ) ≤ max (x ^ (-c)) (x ^ (-2 : ℝ)) := by
  rcases le_total 1 x with hx1 | hx1
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans (le_max_right _ _)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)).trans (le_max_left _ _)

theorem B_inverse_integrable (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        B D r h ((c : ℂ) + (t : ℂ) * Complex.I)) MeasureTheory.volume := by
  obtain ⟨C, hCpos, hC⟩ := B_rapid_bound D r h c c 2 hD hr hh hhc hc le_rfl
  have hcont : Continuous (fun t : ℝ => B D r h ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    (B_differentiableOn D r h hD hr hh hhc).continuousOn.comp_continuous (by fun_prop)
      (fun t => by
        simp only [Set.mem_setOf_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        simpa using hc)
  haveI : NeZero ((x : ℂ)) := ⟨Complex.ofReal_ne_zero.mpr hx.ne'⟩
  have hcpow : Continuous (fun t : ℝ => (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) :=
    (differentiable_const_cpow_of_neZero (x : ℂ)).continuous.comp (by fun_prop)
  refine Integrable.mono' (g := fun t : ℝ => (x ^ (-c) * C) * (1 + |t|) ^ (-2 : ℝ))
    ?_ (hcpow.mul hcont).aestronglyMeasurable ?_
  · have h1 : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-2 : ℝ)) volume :=
      integrable_one_add_norm (E := ℝ) (r := 2) (by rw [Module.finrank_self]; norm_num)
    have h2 : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) volume := by
      simpa [Real.norm_eq_abs] using h1
    exact h2.const_mul _
  · refine Eventually.of_forall fun t => ?_
    have h1 : ‖(x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))‖ = x ^ (-c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have h2 : ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ 2 := by
      have hp : (0 : ℝ) < (1 + |t|) ^ 2 := by positivity
      rw [le_div_iff₀ hp, mul_comm]
      exact hC c (by simp) t
    calc ‖(x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
            B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖
        = ‖(x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))‖ *
            ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖ := norm_mul _ _
      _ = x ^ (-c) * ‖B D r h ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by rw [h1]
      _ ≤ x ^ (-c) * (C / (1 + |t|) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx.le _)
      _ = (x ^ (-c) * C) * (1 + |t|) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (show (0 : ℝ) ≤ 1 + |t| by positivity), Real.rpow_two,
            div_eq_mul_inv]
          ring

theorem B_mellinInv_eq (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    mellinInv c (B D r h) x = mellinInv 2 (B D r h) x := by
  rw [Vendor.mellinInv_eq_verticalIntegral c (B D r h) hx,
    Vendor.mellinInv_eq_verticalIntegral 2 (B D r h) hx]
  haveI : NeZero ((x : ℂ)) := ⟨Complex.ofReal_ne_zero.mpr hx.ne'⟩
  have hcpowd : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ (-s)) :=
    (differentiable_const_cpow_of_neZero (x : ℂ)).comp differentiable_neg
  have hBdiff : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (B D r h) s := fun s hs =>
    (B_differentiableOn D r h hD hr hh hhc).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  rcases le_total c 2 with hle | hle
  · obtain ⟨C, hCpos, hC⟩ := B_rapid_bound D r h c 2 0 hD hr hh hhc hc hle
    refine Vendor.integral_eq_of_exponential_strip_growth hle
      (fun s => (x : ℂ) ^ (-s) * B D r h s) ?_ ?_ ?_ ?_
    · intro s hs1 hs2
      exact (hcpowd.differentiableAt).mul (hBdiff s (lt_of_lt_of_le hc hs1))
    · exact B_inverse_integrable D r h hD hr hh hhc c x hc hx
    · exact B_inverse_integrable D r h hD hr hh hhc 2 x (by norm_num) hx
    · refine ⟨0, max (x ^ (-c)) (x ^ (-2 : ℝ)) * C, le_refl 0,
        mul_nonneg (le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _)) hCpos.le,
        fun σ hσ t => ?_⟩
      have hσ' : (c ≤ σ ∧ σ ≤ 2) ∨ (2 ≤ σ ∧ σ ≤ c) := Or.inl ⟨hσ.1, hσ.2⟩
      have h1 : ‖(x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ = x ^ (-σ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
        simp [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have h2 : ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
        simpa using hC σ hσ t
      calc ‖(x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
              B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          = ‖(x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
              ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_mul _ _
        _ = x ^ (-σ) * ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by rw [h1]
        _ ≤ max (x ^ (-c)) (x ^ (-2 : ℝ)) * C :=
            mul_le_mul (rpow_neg_le_max c x σ hx hσ') h2 (norm_nonneg _)
              (le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _))
        _ = max (x ^ (-c)) (x ^ (-2 : ℝ)) * C * Real.exp (0 * |t|) := by simp
  · obtain ⟨C, hCpos, hC⟩ := B_rapid_bound D r h 2 c 0 hD hr hh hhc (by norm_num) hle
    refine (Vendor.integral_eq_of_exponential_strip_growth hle
      (fun s => (x : ℂ) ^ (-s) * B D r h s) ?_ ?_ ?_ ?_).symm
    · intro s hs1 hs2
      exact (hcpowd.differentiableAt).mul
        (hBdiff s (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hs1))
    · exact B_inverse_integrable D r h hD hr hh hhc 2 x (by norm_num) hx
    · exact B_inverse_integrable D r h hD hr hh hhc c x hc hx
    · refine ⟨0, max (x ^ (-c)) (x ^ (-2 : ℝ)) * C, le_refl 0,
        mul_nonneg (le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _)) hCpos.le,
        fun σ hσ t => ?_⟩
      have hσ' : (c ≤ σ ∧ σ ≤ 2) ∨ (2 ≤ σ ∧ σ ≤ c) := Or.inr ⟨hσ.1, hσ.2⟩
      have h1 : ‖(x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ = x ^ (-σ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
        simp [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
      have h2 : ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
        simpa using hC σ hσ t
      calc ‖(x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
              B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          = ‖(x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ *
              ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_mul _ _
        _ = x ^ (-σ) * ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by rw [h1]
        _ ≤ max (x ^ (-c)) (x ^ (-2 : ℝ)) * C :=
            mul_le_mul (rpow_neg_le_max c x σ hx hσ') h2 (norm_nonneg _)
              (le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _))
        _ = max (x ^ (-c)) (x ^ (-2 : ℝ)) * C * Real.exp (0 * |t|) := by simp

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.ContourIntegration.SubquadraticGrowthAndGaussianRegulation
section






section

open Filter
open scoped Topology
open MeasureTheory

namespace DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

private lemma norm_exp_ofReal_mul_sq_le (ε : ℝ) (hε : 0 ≤ ε) (c t : ℝ) :
    ‖Complex.exp ((ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖ ≤
      Real.exp (ε * c ^ 2) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2).re = c ^ 2 - t ^ 2 := by
    rw [pow_two, Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      zero_add, zero_sub, neg_zero]
    ring
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
  nlinarith [sq_nonneg t]

theorem gaussianRegulator_boundary (f : ℂ → ℂ) (c : ℝ)
    (hc : Complex.VerticalIntegrable f c) :
    (∀ ε : ℝ, 0 ≤ ε → Complex.VerticalIntegrable (gaussianRegulator f ε) c) ∧
    Tendsto (fun ε : ℝ => verticalIntegral c (gaussianRegulator f ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (verticalIntegral c f)) := by
  have hc' : Integrable (fun t : ℝ => f ((c : ℂ) + (t : ℂ) * Complex.I)) := hc
  have hbase : Integrable
      (fun t : ℝ => Real.exp (c ^ 2) * ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖) :=
    hc'.norm.const_mul _
  refine ⟨?_, ?_⟩
  · intro ε hε
    show Integrable (fun t : ℝ => gaussianRegulator f ε ((c : ℂ) + (t : ℂ) * Complex.I))
    have hfun : (fun t : ℝ => gaussianRegulator f ε ((c : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ => f ((c : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp ((ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) := by
      ext t; simp only [gaussianRegulator]
    rw [hfun]
    exact hc'.mul_bdd (c := Real.exp (ε * c ^ 2))
      ((Complex.continuous_exp.comp
        (by fun_prop : Continuous fun t : ℝ =>
          (ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)).aestronglyMeasurable)
      (Eventually.of_forall (fun t => norm_exp_ofReal_mul_sq_le ε hε c t))
  · have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
    have hle1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hconv : Tendsto
        (fun ε : ℝ => ∫ t : ℝ, gaussianRegulator f ε ((c : ℂ) + (t : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t : ℝ, f ((c : ℂ) + (t : ℂ) * Complex.I))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ => Real.exp (c ^ 2) * ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖) ?_ ?_ hbase ?_
      · filter_upwards with ε
        have hfun : (fun t : ℝ => gaussianRegulator f ε ((c : ℂ) + (t : ℂ) * Complex.I)) =
            fun t : ℝ => f ((c : ℂ) + (t : ℂ) * Complex.I) *
              Complex.exp ((ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) := by
          ext t; simp only [gaussianRegulator]
        rw [hfun]
        exact hc'.aestronglyMeasurable.mul (Complex.continuous_exp.comp
          (by fun_prop : Continuous fun t : ℝ =>
            (ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)).aestronglyMeasurable
      · filter_upwards [hpos, hle1] with ε hε hε1
        filter_upwards with t
        simp only [gaussianRegulator, norm_mul]
        calc ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖ *
              ‖Complex.exp ((ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖
            ≤ ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (ε * c ^ 2) :=
              mul_le_mul_of_nonneg_left (norm_exp_ofReal_mul_sq_le ε (le_of_lt hε) c t)
                (norm_nonneg _)
          _ ≤ Real.exp (c ^ 2) * ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
              have h1 : Real.exp (ε * c ^ 2) ≤ Real.exp (c ^ 2) :=
                Real.exp_le_exp.mpr (by nlinarith [sq_nonneg c])
              calc ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (ε * c ^ 2)
                  ≤ ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (c ^ 2) :=
                    mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
                _ = Real.exp (c ^ 2) * ‖f ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by ring
      · refine Eventually.of_forall (fun t => ?_)
        have hz : Tendsto (fun ε : ℝ => (ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hε0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
            (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using hε0.mul_const (((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)
        have hexp : Tendsto
            (fun ε : ℝ => Complex.exp ((ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2))
            (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have h := (Complex.continuous_exp.tendsto (0 : ℂ)).comp hz
          simpa [Function.comp_def, Complex.exp_zero] using h
        have hfun : (fun ε : ℝ => gaussianRegulator f ε ((c : ℂ) + (t : ℂ) * Complex.I)) =
            fun ε : ℝ => f ((c : ℂ) + (t : ℂ) * Complex.I) *
              Complex.exp ((ε : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2) := by
          ext ε; simp only [gaussianRegulator]
        rw [hfun]
        simpa using tendsto_const_nhds.mul hexp
    exact hconv.const_mul (1 / (2 * Real.pi) : ℂ)

end DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

end

section

namespace DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

private theorem rpow_three_quarters_le (a : ℝ) (ha : 0 ≤ a) :
    a ^ (3 / 4 : ℝ) ≤ 3 / 4 * a + 1 / 4 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (3 / 4 : ℝ)) (w₂ := (1 / 4 : ℝ))
    (p₁ := a) (p₂ := 1) (by norm_num) (by norm_num) ha (by norm_num) (by norm_num)
  simpa using h

private theorem rpow_three_halves_le_weighted (d u : ℝ) (hd : 0 < d) (hu : 0 ≤ u) :
    u ^ (3 / 2 : ℝ) ≤ 3 / 4 * d * u ^ 2 + 1 / (4 * d ^ 3) := by
  have hd4 : 0 ≤ d ^ 4 := by positivity
  have hu2 : 0 ≤ u ^ 2 := by positivity
  have hgm : (d ^ 4 * u ^ 2) ^ (3 / 4 : ℝ) ≤ 3 / 4 * (d ^ 4 * u ^ 2) + 1 / 4 :=
    rpow_three_quarters_le _ (by positivity)
  have hd3 : 0 < d ^ 3 := pow_pos hd 3
  have hval : (d ^ 4 * u ^ 2) ^ (3 / 4 : ℝ) = d ^ 3 * u ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow hd4 hu2]
    have h1 : (d ^ 4) ^ (3 / 4 : ℝ) = d ^ 3 := by
      rw [← Real.rpow_natCast_mul (le_of_lt hd) 4 (3 / 4 : ℝ),
        show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = 3 by norm_num]
      exact Real.rpow_natCast d 3
    have h2 : (u ^ 2) ^ (3 / 4 : ℝ) = u ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast_mul hu 2 (3 / 4 : ℝ),
        show ((2 : ℕ) : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num]
    rw [h1, h2]
  rw [hval] at hgm
  have h1 : u ^ (3 / 2 : ℝ) ≤ (3 / 4 * (d ^ 4 * u ^ 2) + 1 / 4) / d ^ 3 := by
    rw [le_div_iff₀ hd3]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hgm
  refine h1.trans (le_of_eq ?_)
  field_simp

private theorem one_add_rpow_le_quadratic (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ (3 / 2 : ℝ) ≤ c * u ^ 2 + K := by
  have h2pos : (0 : ℝ) < 2 ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  set d : ℝ := 4 / 3 * (c / 2 ^ (3 / 2 : ℝ)) with hddef
  have hdpos : 0 < d := by
    rw [hddef]; positivity
  have hcd : 2 ^ (3 / 2 : ℝ) * (3 / 4) * d = c := by
    rw [hddef]
    field_simp
  refine ⟨2 ^ (3 / 2 : ℝ) + 2 ^ (3 / 2 : ℝ) / (4 * d ^ 3), by positivity, ?_⟩
  intro u hu
  rcases le_or_gt u 1 with h | h
  · have h1u : (1 + u) ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      linarith
    have hcu : (0 : ℝ) ≤ c * u ^ 2 := by positivity
    have hk : (0 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) / (4 * d ^ 3) := by positivity
    linarith
  · have h1u : (1 + u) ^ (3 / 2 : ℝ) ≤ (2 * u) ^ (3 / 2 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      linarith
    have hmul : (2 * u) ^ (3 / 2 : ℝ) = 2 ^ (3 / 2 : ℝ) * u ^ (3 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hu
    rw [hmul] at h1u
    have hkey := rpow_three_halves_le_weighted d u hdpos hu
    have hmul2 := mul_le_mul_of_nonneg_left hkey (le_of_lt h2pos)
    have hexp : 2 ^ (3 / 2 : ℝ) * (3 / 4 * d * u ^ 2 + 1 / (4 * d ^ 3))
        = c * u ^ 2 + 2 ^ (3 / 2 : ℝ) / (4 * d ^ 3) := by
      rw [← hcd]
      ring
    rw [hexp] at hmul2
    have hk : 2 ^ (3 / 2 : ℝ) / (4 * d ^ 3)
        ≤ 2 ^ (3 / 2 : ℝ) + 2 ^ (3 / 2 : ℝ) / (4 * d ^ 3) := by
      have : (0 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := le_of_lt h2pos
      linarith
    linarith

theorem subquadratic_quadratic_absorption (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, 0 ≤ u →
      A * (1 + u) ^ (3 / 2 : ℝ) ≤ ε / 2 * u ^ 2 + K := by
  rcases hA.eq_or_lt with h0 | hpos
  · refine ⟨0, le_refl 0, ?_⟩
    intro u _
    rw [← h0, zero_mul, add_zero]
    positivity
  · obtain ⟨K, hK0, hK⟩ := one_add_rpow_le_quadratic (ε / (2 * A)) (by positivity)
    refine ⟨A * K, by positivity, ?_⟩
    intro u hu
    have h := mul_le_mul_of_nonneg_left (hK u hu) hA
    have heq : A * (ε / (2 * A) * u ^ 2 + K) = ε / 2 * u ^ 2 + A * K := by
      field_simp
    rw [heq] at h
    exact h

end DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

end

section

open scoped Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

theorem gaussianRegulator_regular_part (n : ℕ) (p : Fin n → ℝ) (R : Fin n → ℂ)
    (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hregular : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ s ∈ U, (∀ j, s ≠ (p j : ℂ)) →
        g s = f s - ∑ j : Fin n, R j / (s - (p j : ℂ)))
    (ε : ℝ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ s ∈ U, (∀ j, s ≠ (p j : ℂ)) →
        g s = gaussianRegulator f ε s -
          ∑ j : Fin n, (R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2)) /
            (s - (p j : ℂ)) := by
  obtain ⟨g₀, hg₀_diff, hg₀_eq⟩ := hregular
  set Fz : ℂ → ℂ := fun z => Complex.exp ((ε : ℂ) * z ^ 2) with hFz
  have hF : Differentiable ℂ Fz := by
    rw [hFz]
    exact Complex.differentiable_exp.comp ((differentiable_id.pow 2).const_mul (ε : ℂ))
  refine ⟨fun s => Complex.exp ((ε : ℂ) * s ^ 2) * g₀ s +
      ∑ j : Fin n, R j * dslope Fz (p j : ℂ) s, ?_, ?_⟩
  · apply DifferentiableOn.add
    · exact (hF.differentiableOn).mul hg₀_diff
    · have h := DifferentiableOn.sum (u := Finset.univ)
        (A := fun j : Fin n => fun s : ℂ => R j * dslope Fz (p j : ℂ) s)
        (fun j _ => by
          have hd : DifferentiableOn ℂ (dslope Fz (p j : ℂ)) U :=
            ((Complex.differentiableOn_dslope (s := Set.univ) (c := (p j : ℂ))
              (by simp)).mpr hF.differentiableOn).mono (Set.subset_univ _)
          exact hd.const_mul (R j))
      simpa only [Finset.sum_fn] using h
  · intro s hs hne
    have hφ : ∀ j : Fin n, dslope Fz (p j : ℂ) s =
        (Complex.exp ((ε : ℂ) * s ^ 2) - Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2)) /
          (s - (p j : ℂ)) := by
      intro j
      rw [dslope_of_ne Fz (hne j), slope_def_field]
    have hterm : ∀ j : Fin n,
        Complex.exp ((ε : ℂ) * s ^ 2) * (R j / (s - (p j : ℂ))) -
            R j * dslope Fz (p j : ℂ) s =
          R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2) / (s - (p j : ℂ)) := by
      intro j
      rw [hφ j]
      field_simp
      ring
    have hsum2 : -(∑ j : Fin n, Complex.exp ((ε : ℂ) * s ^ 2) * (R j / (s - (p j : ℂ)))) +
          (∑ j : Fin n, R j * dslope Fz (p j : ℂ) s) =
        -(∑ j : Fin n, R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2) / (s - (p j : ℂ))) := by
      have e1 : -(∑ j : Fin n, Complex.exp ((ε : ℂ) * s ^ 2) * (R j / (s - (p j : ℂ)))) +
            (∑ j : Fin n, R j * dslope Fz (p j : ℂ) s) =
          ∑ j : Fin n, (-(Complex.exp ((ε : ℂ) * s ^ 2) * (R j / (s - (p j : ℂ)))) +
            R j * dslope Fz (p j : ℂ) s) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      have e2 : (∑ j : Fin n, (-(Complex.exp ((ε : ℂ) * s ^ 2) * (R j / (s - (p j : ℂ)))) +
            R j * dslope Fz (p j : ℂ) s)) =
          ∑ j : Fin n, -(R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2) / (s - (p j : ℂ))) :=
        Finset.sum_congr rfl (fun j _ => by rw [← hterm j]; ring)
      rw [e1, e2, Finset.sum_neg_distrib]
    have h1 : Complex.exp ((ε : ℂ) * s ^ 2) * g₀ s =
        f s * Complex.exp ((ε : ℂ) * s ^ 2) -
          ∑ j : Fin n, Complex.exp ((ε : ℂ) * s ^ 2) * (R j / (s - (p j : ℂ))) := by
      rw [hg₀_eq s hs hne, mul_sub, Finset.mul_sum]
      ring
    calc Complex.exp ((ε : ℂ) * s ^ 2) * g₀ s +
            ∑ j : Fin n, R j * dslope Fz (p j : ℂ) s
        = (f s * Complex.exp ((ε : ℂ) * s ^ 2) -
              ∑ j : Fin n, Complex.exp ((ε : ℂ) * s ^ 2) * (R j / (s - (p j : ℂ)))) +
            ∑ j : Fin n, R j * dslope Fz (p j : ℂ) s := by rw [h1]
      _ = f s * Complex.exp ((ε : ℂ) * s ^ 2) +
            (-(∑ j : Fin n, Complex.exp ((ε : ℂ) * s ^ 2) * (R j / (s - (p j : ℂ)))) +
              ∑ j : Fin n, R j * dslope Fz (p j : ℂ) s) := by ring
      _ = f s * Complex.exp ((ε : ℂ) * s ^ 2) +
            -(∑ j : Fin n, R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2) /
              (s - (p j : ℂ))) := by rw [hsum2]
      _ = gaussianRegulator f ε s -
            ∑ j : Fin n, R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2) /
              (s - (p j : ℂ)) := by
          rw [gaussianRegulator]; ring

end DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

end

section

namespace DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

theorem gaussianRegulator_bounded_tails {a b : ℝ} (f : ℂ → ℂ)
    (hgrowth : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
      ‖gaussianRegulator f ε ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B := by
  obtain ⟨C, A, hC, hA, hf⟩ := hgrowth
  obtain ⟨K, hK, hAbs⟩ := subquadratic_quadratic_absorption A ε hA hε
  set M := max (a ^ 2) (b ^ 2) with hM
  have hre : ∀ σ t : ℝ,
      (((ε : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 2)).re = ε * (σ ^ 2 - t ^ 2) := by
    intro σ t
    simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, sq]
  have hσM : ∀ σ : ℝ, σ ∈ Set.Icc a b → σ ^ 2 ≤ M := by
    intro σ hσ
    rw [hM]
    have h1 := hσ.1
    have h2 := hσ.2
    rcases le_total 0 σ with h | h
    · have hb : 0 ≤ b := le_trans h h2
      nlinarith [sq_nonneg a, sq_nonneg b, le_max_right (a ^ 2) (b ^ 2), hb, h, h2]
    · have ha : a ≤ 0 := le_trans h1 h
      nlinarith [sq_nonneg a, sq_nonneg b, le_max_left (a ^ 2) (b ^ 2), ha, h1, h]
  refine ⟨C * Real.exp (ε * M + K), by positivity, ?_⟩
  intro σ t hσ ht
  have hfbound := hf σ t hσ ht
  have habs := hAbs |t| (abs_nonneg t)
  have ht2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  have hσ2 := hσM σ hσ
  have hexpσ : Real.exp (ε * (σ ^ 2 - t ^ 2)) ≤ Real.exp (ε * M - ε * t ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hε, hσ2]
  calc ‖gaussianRegulator f ε ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      = ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖Complex.exp ((ε : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖ := by
        rw [gaussianRegulator, norm_mul]
    _ = ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * Real.exp (ε * (σ ^ 2 - t ^ 2)) := by
        rw [Complex.norm_exp, hre]
    _ ≤ (C * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ))) * Real.exp (ε * M - ε * t ^ 2) :=
        mul_le_mul hfbound hexpσ (Real.exp_nonneg _) (by positivity)
    _ = C * Real.exp (ε * M + (A * (1 + |t|) ^ (3 / 2 : ℝ) - ε * t ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ C * Real.exp (ε * M + K) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.mpr
        have h := habs
        rw [sq_abs t] at h
        have hpos : 0 ≤ ε / 2 * t ^ 2 := by positivity
        nlinarith [h, hpos]

end DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

end

section

open scoped NumberField Classical Topology
open Filter

namespace DedekindZetaZeroFree.LargeSieve.Vendor

open Subquadratic

private lemma gaussianRegulator_differentiableAt (f : ℂ → ℂ) (ε : ℝ) (s : ℂ)
    (hf : DifferentiableAt ℂ f s) : DifferentiableAt ℂ (gaussianRegulator f ε) s := by
  unfold gaussianRegulator
  exact hf.mul (by fun_prop)

theorem integral_eq_of_subquadratic_strip_growth {a b : ℝ} (hab : a ≤ b)
    (f : ℂ → ℂ)
    (hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    (ha : Complex.VerticalIntegrable f a)
    (hb : Complex.VerticalIntegrable f b)
    (hgrowth : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ))) :
    verticalIntegral a f = verticalIntegral b f := by
  obtain ⟨hIntA, hlimA⟩ := gaussianRegulator_boundary f a ha
  obtain ⟨hIntB, hlimB⟩ := gaussianRegulator_boundary f b hb
  have hshift : ∀ ε : ℝ, 0 < ε →
      verticalIntegral a (gaussianRegulator f ε) =
        verticalIntegral b (gaussianRegulator f ε) := by
    intro ε hε
    have hdiff : ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        DifferentiableAt ℂ (gaussianRegulator f ε) s := by
      intro s hsa hsb
      exact gaussianRegulator_differentiableAt f ε s (hf s hsa hsb)
    have hcont : ContinuousOn (gaussianRegulator f ε)
        {s : ℂ | s.re ∈ Set.Icc a b} := by
      intro s hs
      exact (hdiff s hs.1 hs.2).continuousAt.continuousWithinAt
    obtain ⟨B, hB, hbound⟩ := strip_bound_of_tail_bound (gaussianRegulator f ε) hcont
      (gaussianRegulator_bounded_tails f hgrowth ε hε)
    apply integral_eq_of_exponential_strip_growth hab (gaussianRegulator f ε)
      hdiff (hIntA ε hε.le) (hIntB ε hε.le)
    refine ⟨0, B, le_rfl, hB, ?_⟩
    intro σ hσ t
    simpa using hbound σ t hσ
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      verticalIntegral a (gaussianRegulator f ε) =
        verticalIntegral b (gaussianRegulator f ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hshift ε hε
  exact tendsto_nhds_unique hlimA (hlimB.congr' (hev.mono fun ε h => h.symm))

theorem verticalIntegral_sub_eq_sum_residues_of_subquadratic_strip_growth
    {a b : ℝ} (hab : a < b) (n : ℕ) (p : Fin n → ℝ) (R : Fin n → ℂ)
    (hp_distinct : Function.Injective p) (hp_strip : ∀ j, p j ∈ Set.Ioo a b)
    (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hstrip : {s : ℂ | s.re ∈ Set.Icc a b} ⊆ U)
    (hf_holo : DifferentiableOn ℂ f (U \ Set.range (fun j => (p j : ℂ))))
    (hregular : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ s ∈ U, (∀ j, s ≠ (p j : ℂ)) →
        g s = f s - ∑ j : Fin n, R j / (s - (p j : ℂ)))
    (ha : Complex.VerticalIntegrable f a) (hb : Complex.VerticalIntegrable f b)
    (hgrowth : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * Real.exp (A * (1 + |t|) ^ (3 / 2 : ℝ))) :
    verticalIntegral b f - verticalIntegral a f = ∑ j : Fin n, R j := by
  obtain ⟨hIntA, hlimA⟩ := gaussianRegulator_boundary f a ha
  obtain ⟨hIntB, hlimB⟩ := gaussianRegulator_boundary f b hb
  have hshift : ∀ ε : ℝ, 0 < ε →
      verticalIntegral b (gaussianRegulator f ε) -
        verticalIntegral a (gaussianRegulator f ε) =
          ∑ j : Fin n, R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2) := by
    intro ε hε
    have hdiff : DifferentiableOn ℂ (gaussianRegulator f ε)
        (U \ Set.range (fun j => (p j : ℂ))) := by
      unfold gaussianRegulator
      exact hf_holo.mul (by fun_prop)
    obtain ⟨B, hB, hbound⟩ := gaussianRegulator_bounded_tails f hgrowth ε hε
    apply verticalIntegral_sub_eq_sum_residues hab n p
      (fun j => R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2))
      hp_distinct hp_strip (gaussianRegulator f ε) U hU hstrip hdiff
      (gaussianRegulator_regular_part n p R f U hU hregular ε)
      (hIntA ε hε.le) (hIntB ε hε.le)
    refine ⟨B, 0, hB, ?_⟩
    intro σ t hσ ht
    simpa using hbound σ t hσ ht
  have hres : Tendsto
      (fun ε : ℝ => ∑ j : Fin n, R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ j : Fin n, R j)) := by
    have hc : ContinuousAt
        (fun ε : ℝ => ∑ j : Fin n, R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2)) 0 := by
      fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      verticalIntegral b (gaussianRegulator f ε) -
        verticalIntegral a (gaussianRegulator f ε) =
          ∑ j : Fin n, R j * Complex.exp ((ε : ℂ) * (p j : ℂ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hshift ε hε
  exact tendsto_nhds_unique (hlimB.sub hlimA)
    (hres.congr' (hev.mono fun ε h => h.symm))

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.EulerDerivativesAndDecay
section






noncomputable section
open scoped Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

theorem B_euler_inverse_integrable (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (j : ℕ) (c x : ℝ)
    (hc : 0 < c) (hx : 0 < x) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        (-((c : ℂ) + (t : ℂ) * Complex.I)) ^ j *
          B D r h ((c : ℂ) + (t : ℂ) * Complex.I))
      MeasureTheory.volume := by
  obtain ⟨C, hCpos, hC⟩ := B_rapid_bound D r h c c (j + 3) hD hr hh hhc hc le_rfl
  have h1 : MeasureTheory.Integrable (fun t : ℝ => (1 + |t|) ^ (-((3 : ℕ) : ℝ)))
      MeasureTheory.volume := by
    simpa using (integrable_one_add_norm (E := ℝ) (r := 3) (by simp) :
      MeasureTheory.Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 : ℝ))) MeasureTheory.volume)
  have h2 : MeasureTheory.Integrable (fun t : ℝ =>
      (x ^ (-c) * (1 + |c|) ^ j * C) * (1 + |t|) ^ (-((3 : ℕ) : ℝ))) MeasureTheory.volume :=
    h1.const_mul _
  refine h2.mono' ?_ ?_
  · have hexp : Continuous (fun t : ℝ => -((c : ℂ) + (t : ℂ) * Complex.I)) := by fun_prop
    have hBc : Continuous (fun t : ℝ => B D r h ((c : ℂ) + (t : ℂ) * Complex.I)) :=
      (B_differentiableOn D r h hD hr hh hhc).continuousOn.comp_continuous (by fun_prop) (by
        intro t
        show 0 < ((c : ℂ) + (t : ℂ) * Complex.I).re
        simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, hc])
    exact (((hexp.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).mul
      (hexp.pow j)).mul hBc).aestronglyMeasurable
  · filter_upwards with t
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I with hs
    have hs_bound : ‖s‖ ≤ (1 + |c|) * (1 + |t|) := by
      rw [hs]
      calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ :=
            norm_add_le _ _
        _ = |c| + |t| := by simp
        _ ≤ (1 + |c|) * (1 + |t|) := by
            nlinarith [abs_nonneg c, abs_nonneg t, mul_nonneg (abs_nonneg c) (abs_nonneg t)]
    have hx_bound : ‖(x : ℂ) ^ (-s)‖ = x ^ (-c) := by
      rw [hs, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
    have hb_bound : ‖(-s) ^ j‖ ≤ ((1 + |c|) * (1 + |t|)) ^ j := by
      rw [norm_pow, norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) hs_bound j
    have hB_bound : ‖B D r h s‖ ≤ C * (1 + |t|) ^ (-((j + 3 : ℕ) : ℝ)) := by
      have ha : 0 < (1 + |t|) ^ (j + 3) := by positivity
      have hh' := hC c (by simp [hc.le]) t
      have hpow : (1 + |t|) ^ (-((j + 3 : ℕ) : ℝ)) = ((1 + |t|) ^ (j + 3))⁻¹ := by
        rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |t|), Real.rpow_natCast]
      rw [hpow, ← div_eq_mul_inv, le_div_iff₀ ha]
      simpa [hs, mul_comm] using hh'
    have key : (1 + |t|) ^ j * (1 + |t|) ^ (-((j + 3 : ℕ) : ℝ)) =
        (1 + |t|) ^ (-((3 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (1 + |t|) j, ← Real.rpow_add (by positivity : 0 < 1 + |t|)]
      congr 1
      push_cast
      ring
    calc ‖(x : ℂ) ^ (-s) * (-s) ^ j * B D r h s‖
        = ‖(x : ℂ) ^ (-s)‖ * ‖(-s) ^ j‖ * ‖B D r h s‖ := by rw [norm_mul, norm_mul]
      _ = x ^ (-c) * ‖(-s) ^ j‖ * ‖B D r h s‖ := by rw [hx_bound]
      _ ≤ x ^ (-c) * ((1 + |c|) * (1 + |t|)) ^ j *
            (C * (1 + |t|) ^ (-((j + 3 : ℕ) : ℝ))) := by
          have hxnn : 0 ≤ x ^ (-c) := Real.rpow_nonneg hx.le _
          calc x ^ (-c) * ‖(-s) ^ j‖ * ‖B D r h s‖
              ≤ x ^ (-c) * ((1 + |c|) * (1 + |t|)) ^ j * ‖B D r h s‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_bound hxnn) (norm_nonneg _)
            _ ≤ x ^ (-c) * ((1 + |c|) * (1 + |t|)) ^ j *
                  (C * (1 + |t|) ^ (-((j + 3 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hB_bound (by positivity)
      _ = x ^ (-c) * (1 + |c|) ^ j * C *
            ((1 + |t|) ^ j * (1 + |t|) ^ (-((j + 3 : ℕ) : ℝ))) := by
          rw [mul_pow]; ring
      _ = (x ^ (-c) * (1 + |c|) ^ j * C) * (1 + |t|) ^ (-((3 : ℕ) : ℝ)) := by rw [key]

open MeasureTheory Filter

def line (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
def integrand (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (j : ℕ) (c x t : ℝ) : ℂ :=
  (x : ℂ) ^ (-line c t) * (-line c t) ^ j * B D r h (line c t)

private lemma integrand_integrable (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (j : ℕ) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    Integrable (integrand D r h j c x) :=
  B_euler_inverse_integrable D r h hD hr hh hhc j c x hc hx

private lemma integrand_norm (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (j : ℕ) (c x t : ℝ) (hx : 0 < x) :
    ‖integrand D r h j c x t‖ =
      x ^ (-c) * ‖(-line c t) ^ j * B D r h (line c t)‖ := by
  unfold integrand
  rw [mul_assoc, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [line, Complex.mul_re]

private lemma weighted_integrable (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (j : ℕ) (c : ℝ) (hc : 0 < c) :
    Integrable (fun t => (-line c t) ^ j * B D r h (line c t)) := by
  convert integrand_integrable D r h hD hr hh hhc j c 1 hc (by norm_num) using 1
  funext t
  simp [integrand]

private lemma integrand_deriv (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (j : ℕ) (c x t : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => integrand D r h j c y t)
      ((x : ℂ)⁻¹ * integrand D r h (j + 1) c x t) x := by
  have hd := (Complex.hasStrictDerivAt_cpow_const (c := -line c t)
    (Complex.ofReal_mem_slitPlane.mpr hx)).hasDerivAt.comp_ofReal
  convert (hd.mul_const ((-line c t) ^ j)).mul_const (B D r h (line c t)) using 1
  · rfl
  · rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
    simp only [integrand, pow_succ, div_eq_mul_inv]
    ring

private lemma inverse_deriv (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (j : ℕ) (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (mellinInv c (fun s => (-s) ^ j * B D r h s))
      ((x : ℂ)⁻¹ * mellinInv c (fun s => (-s) ^ (j + 1) * B D r h s) x) x := by
  have hweight := weighted_integrable D r h hD hr hh hhc (j + 1) c hc
  have hbound : Integrable (fun t => (x / 2) ^ (-c - 1) *
      ‖(-line c t) ^ (j + 1) * B D r h (line c t)‖) := hweight.norm.const_mul _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y => integrand D r h j c y)
    (F' := fun y t => (y : ℂ)⁻¹ * integrand D r h (j + 1) c y t)
    (s := Set.Ioi (x / 2)) (bound := fun t => (x / 2) ^ (-c - 1) *
      ‖(-line c t) ^ (j + 1) * B D r h (line c t)‖)
    (Ioi_mem_nhds (by linarith : x / 2 < x))
    (eventually_of_mem (Ioi_mem_nhds hx) (fun y hy =>
      (integrand_integrable D r h hD hr hh hhc j c y hc hy).aestronglyMeasurable))
    (integrand_integrable D r h hD hr hh hhc j c x hc hx)
    ((integrand_integrable D r h hD hr hh hhc (j + 1) c x hc hx).const_mul _).aestronglyMeasurable
    (Eventually.of_forall (fun t y hy => by
      have hypos : 0 < y := lt_trans (by positivity : 0 < x / 2) hy
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hypos,
        integrand_norm D r h (j + 1) c y t hypos]
      have heq : y⁻¹ * y ^ (-c) = y ^ (-c - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hypos]
        congr 1
        ring
      rw [← mul_assoc, heq]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < x / 2) hy.le (by linarith))
        (norm_nonneg _))) hbound
    (Eventually.of_forall (fun t y hy => integrand_deriv D r h j c y t
      (lt_trans (by positivity : 0 < x / 2) hy)))
  have hkey := key.2.const_mul (((1 / (2 * Real.pi)) : ℝ) : ℂ)
  simp only [integral_const_mul] at hkey
  change HasDerivAt (fun y => mellinInv c (fun s => (-s) ^ j * B D r h s) y) _ x
  convert hkey using 1
  · funext y
    simp [mellinInv, integrand, line, RCLike.real_smul_eq_coe_mul, mul_assoc]
  · simp [mellinInv, integrand, line, RCLike.real_smul_eq_coe_mul, mul_assoc, mul_left_comm]

private lemma inverse_smooth (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (c : ℝ) (hc : 0 < c) :
    ∀ (k j : ℕ), ContDiffOn ℝ (k : ℕ∞ω)
      (mellinInv c (fun s => (-s) ^ j * B D r h s)) (Set.Ioi 0) := by
  have hd : ∀ j : ℕ, DifferentiableOn ℝ
      (mellinInv c (fun s => (-s) ^ j * B D r h s)) (Set.Ioi 0) :=
    fun j x hx => (inverse_deriv D r h hD hr hh hhc j c x hc hx).differentiableAt.differentiableWithinAt
  intro k
  induction k with
  | zero => intro j; exact contDiffOn_zero.mpr (hd j).continuousOn
  | succ k ih =>
    intro j
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hd j, by simp, ?_⟩
    have hinv : ContDiffOn ℝ (k : ℕ∞ω) (fun x : ℝ => (x : ℂ)⁻¹) (Set.Ioi 0) := by
      apply ContDiffOn.inv Complex.ofRealCLM.contDiff.contDiffOn
      intro x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    exact (hinv.mul (ih (j + 1))).congr fun x hx =>
      (inverse_deriv D r h hD hr hh hhc j c x hc hx).deriv

theorem fieldTransform_contDiffOn (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    ContDiffOn ℝ ∞ (fieldTransform D r h) (Set.Ioi 0) := by
  have hs : ContDiffOn ℝ ∞ (mellinInv 2 (B D r h)) (Set.Ioi 0) := by
    apply contDiffOn_infty.mpr
    intro k
    simpa using inverse_smooth D r h hD hr hh hhc 2 (by norm_num) k 0
  exact hs.congr fun x hx => by simp [fieldTransform, Set.mem_Ioi.mp hx]

theorem EulerIter_fieldTransform_eq_mellinInv
    (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (j : ℕ) (c x : ℝ)
    (hc : 0 < c) (hx : 0 < x) :
    Vendor.EulerIter j (fieldTransform D r h) x =
      mellinInv c (fun s : ℂ => (-s) ^ j * B D r h s) x := by
  induction j generalizing x with
  | zero =>
    simpa [fieldTransform, hx] using (B_mellinInv_eq D r h hD hr hh hhc c x hc hx).symm
  | succ j ih =>
    rw [Vendor.EulerIter_succ_of_pos j _ x hx]
    have heq : Vendor.EulerIter j (fieldTransform D r h) =ᶠ[nhds x]
        mellinInv c (fun s => (-s) ^ j * B D r h s) :=
      eventually_of_mem (Ioi_mem_nhds hx) (fun y hy => ih y hy)
    rw [heq.deriv_eq, (inverse_deriv D r h hD hr hh hhc j c x hc hx).deriv]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne'), one_mul]

private lemma inverse_bound (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (j : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      ‖mellinInv c (fun s => (-s) ^ j * B D r h s) x‖ ≤ C * x ^ (-c) := by
  let A : ℝ := ∫ t : ℝ, ‖(-line c t) ^ j * B D r h (line c t)‖
  refine ⟨|1 / (2 * Real.pi)| * A, mul_nonneg (abs_nonneg _) (integral_nonneg (fun t => norm_nonneg _)), ?_⟩
  intro x hx
  have hi : (∫ t : ℝ, ‖integrand D r h j c x t‖) = x ^ (-c) * A := by
    simp_rw [integrand_norm D r h j c x _ hx]
    exact integral_const_mul _ _
  have heq : mellinInv c (fun s => (-s) ^ j * B D r h s) x =
      (1 / (2 * Real.pi)) • ∫ t : ℝ, integrand D r h j c x t := by
    simp [mellinInv, integrand, line, mul_assoc, smul_eq_mul]
  rw [heq, norm_smul, Real.norm_eq_abs]
  calc |1 / (2 * Real.pi)| * ‖∫ t : ℝ, integrand D r h j c x t‖
      ≤ |1 / (2 * Real.pi)| * ∫ t : ℝ, ‖integrand D r h j c x t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)
    _ = (|1 / (2 * Real.pi)| * A) * x ^ (-c) := by rw [hi]; ring

theorem fieldTransform_euler_two_ended_bound
    (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (j n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : ℝ, 0 < x → x ≤ 1 →
        ‖Vendor.EulerIter j (fieldTransform D r h) x‖ ≤ C * Real.rpow x (-δ)) ∧
      (∀ x : ℝ, 1 ≤ x →
        ‖Vendor.EulerIter j (fieldTransform D r h) x‖ ≤
          C * Real.rpow x (-(n : ℝ))) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := inverse_bound D r h hD hr hh hhc j δ hδ
  obtain ⟨C₂, hC₂, hb₂⟩ := inverse_bound D r h hD hr hh hhc j (n + 1) (by positivity)
  refine ⟨C₁ + C₂ + 1, by linarith, ?_, ?_⟩
  · intro x hx _
    rw [EulerIter_fieldTransform_eq_mellinInv D r h hD hr hh hhc j δ x hδ hx]
    exact (hb₁ x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx.le _))
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [EulerIter_fieldTransform_eq_mellinInv D r h hD hr hh hhc j (n + 1) x (by positivity) hxpos]
    calc ‖mellinInv (n + 1) (fun s => (-s) ^ j * B D r h s) x‖
        ≤ C₂ * x ^ (-(n + 1 : ℝ)) := hb₂ x hxpos
      _ ≤ C₂ * x ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hC₂
      _ ≤ (C₁ + C₂ + 1) * x ^ (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hxpos.le _)

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.ReflectedSquareResidueData
section







noncomputable section
open scoped NumberField Classical ContDiff Topology
open Filter
namespace DedekindZetaZeroFree.LargeSieve.SquarePoisson

def weight (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  fieldTransform D r h (x ^ 2)

def spectrum (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (s : ℂ) : ℂ :=
  B D r h (s / 2) / 2

def reflectedSpectrum (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (s : ℂ) : ℂ :=
  (D : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s ^ r *
    (Complex.Gammaℂ (1 - s))⁻¹ ^ r * spectrum D r h (1 - s)

def reflectedTransform (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then mellinInv (3 / 2) (reflectedSpectrum D r h) x else 0
variable {F : Type} [Field F] [NumberField F]

def kappa (data : PrincipalHeckeData F) : ℂ :=
  data.E 1 / ((Real.sqrt (principalDiscriminant F) : ℂ) *
    Complex.Gammaℂ 1 ^ principalComplexPlaces F)

end DedekindZetaZeroFree.LargeSieve.SquarePoisson

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.LogarithmicWeights
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve.Vendor

structure LogMellinPhysical (f : ℝ → ℂ) (δ : ℝ) (P : Polynomial ℂ) : Prop where
  delta_pos : 0 < δ
  contDiffOn : ContDiffOn ℝ ∞ f (Set.Ioi 0)
  rapid_decay : ∀ j n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    ‖EulerIter j f x‖ ≤ C * Real.rpow x (-(n : ℝ))
  origin_remainder : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
    ‖EulerIter j (fun y => f y - P.eval (Real.log y : ℂ)) x‖ ≤ C * Real.rpow x δ

def logPrincipalPart (P : Polynomial ℂ) (s : ℂ) : ℂ :=
  ∑ k ∈ P.support,
    ((-1 : ℂ) ^ k * (k.factorial : ℂ) * P.coeff k) / s ^ (k + 1)

structure LogMellinAdmissible (f : ℝ → ℂ) (δ : ℝ) (P : Polynomial ℂ)
    (H : ℂ → ℂ) : Prop where
  physical : LogMellinPhysical f δ P
  eq_mellin : ∀ s : ℂ, 0 < s.re → H s = mellin f s
  holomorphic_remainder : ∃ A : ℂ → ℂ,
    (∀ s : ℂ, -δ < s.re → DifferentiableAt ℂ A s) ∧
    ∀ s : ℂ, -δ < s.re → s ≠ 0 → H s = A s + logPrincipalPart P s
  rapid_vertical_decay : ∀ u v : ℝ, -δ < u → u ≤ v → ∀ N : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, u ≤ σ → σ ≤ v → 1 ≤ |t| →
      (1 + |t|) ^ N * ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C

theorem logPrincipalPart_differentiableAt (P : Polynomial ℂ) (s : ℂ) (hs : s ≠ 0) :
    DifferentiableAt ℂ (logPrincipalPart P) s := by
  change DifferentiableAt ℂ (fun s => ∑ k ∈ P.support,
    ((-1 : ℂ) ^ k * (k.factorial : ℂ) * P.coeff k) / s ^ (k + 1)) s
  refine DifferentiableAt.fun_sum (fun k _ => ?_)
  have hne : s ^ (k + 1) ≠ 0 := pow_ne_zero _ hs
  exact (differentiableAt_const _).div (by fun_prop) hne

namespace LogMellinAdmissible

variable {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}

theorem delta_pos (h : LogMellinAdmissible f δ P H) : 0 < δ := h.physical.delta_pos

theorem contDiffOn (h : LogMellinAdmissible f δ P H) :
    ContDiffOn ℝ ∞ f (Set.Ioi 0) := h.physical.contDiffOn

theorem rapid_decay (h : LogMellinAdmissible f δ P H) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      ‖EulerIter j f x‖ ≤ C * Real.rpow x (-(n : ℝ)) := h.physical.rapid_decay j n

theorem origin_remainder (h : LogMellinAdmissible f δ P H) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      ‖EulerIter j (fun y => f y - P.eval (Real.log y : ℂ)) x‖ ≤ C * Real.rpow x δ :=
  h.physical.origin_remainder j

theorem differentiableAt (h : LogMellinAdmissible f δ P H) (s : ℂ)
    (hs : -δ < s.re) (hs0 : s ≠ 0) : DifferentiableAt ℂ H s := by
  obtain ⟨A, hA, hHA⟩ := h.holomorphic_remainder
  have hopen : IsOpen {z : ℂ | -δ < z.re ∧ z ≠ 0} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have heq : H =ᶠ[nhds s] (fun z => A z + logPrincipalPart P z) := by
    filter_upwards [hopen.mem_nhds (show s ∈ {z : ℂ | -δ < z.re ∧ z ≠ 0} from ⟨hs, hs0⟩)]
      with z hz
    exact hHA z hz.1 hz.2
  exact ((hA s hs).add (logPrincipalPart_differentiableAt P s hs0)).congr_of_eventuallyEq heq

end LogMellinAdmissible
end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.ReflectedLogarithmicSpectrum
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Vendor.LogReflection

def multiplier (D : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  (D : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s ^ r *
    (Complex.Gammaℂ (1 - s))⁻¹ ^ r

def spectrum (D : ℝ) (r : ℕ) (H : ℂ → ℂ) (s : ℂ) : ℂ :=
  multiplier D r s * H (1 - s)

theorem reflection_regularity {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}
    {H : ℂ → ℂ} (D : ℝ) (r : ℕ) (hD : 0 < D) (hr : 1 ≤ r)
    (h : LogMellinAdmissible f δ P H) :
    (∀ s : ℂ, 1 < s.re → s.re < 1 + δ →
      DifferentiableAt ℂ (spectrum D r H) s) ∧
    (∀ u v : ℝ, 1 < u → u ≤ v → v < 1 + δ → ∀ N : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, u ≤ σ → σ ≤ v → 1 ≤ |t| →
        (1 + |t|) ^ N * ‖spectrum D r H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C) := by
  have hform : spectrum D r H = fun s : ℂ =>
      (D : ℂ) ^ (s - 1 / 2) * gammaQuotient r s * H (1 - s) := by
    funext s
    simp only [spectrum, multiplier, gammaQuotient, mul_assoc]
  rw [hform]
  constructor
  · intro s hs hsδ
    have hq : DifferentiableAt ℂ (gammaQuotient r) s :=
      (gammaQuotient_differentiableOn r).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 0 < s.re by linarith))
    have harg : -δ < (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hne : 1 - s ≠ 0 := by
      intro he
      have := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
      linarith
    have hH := (h.differentiableAt (1 - s) harg hne).comp s
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
    have hp : DifferentiableAt ℂ (fun z : ℂ => (D : ℂ) ^ (z - 1 / 2)) s :=
      (differentiableAt_id.sub (differentiableAt_const (1 / 2 : ℂ))).const_cpow
        (Or.inl (by exact_mod_cast hD.ne'))
    exact (hp.mul hq).mul hH
  · intro u v hu huv hv N
    obtain ⟨Cq, k, hCq, hq⟩ := gammaQuotient_polynomial_bound
      (show 0 < u by linarith) huv r
    obtain ⟨Ch, hCh, hH⟩ := h.rapid_vertical_decay (1 - v) (1 - u)
      (by linarith) (by linarith) (N + k)
    let B : ℝ := Real.rpow D (u - 1 / 2) + Real.rpow D (v - 1 / 2)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨B * Cq * Ch, by positivity, ?_⟩
    intro σ t hσ hσv ht
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hsre : s.re = σ := by simp [s]
    have hsim : s.im = t := by simp [s]
    have hp : ‖(D : ℂ) ^ (s - 1 / 2)‖ ≤ B := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hD]
      have hre : (s - 1 / 2).re = σ - 1 / 2 := by simp [hsre]
      rw [hre]
      by_cases hD1 : 1 ≤ D
      · have hb := Real.rpow_le_rpow_of_exponent_le hD1
          (show σ - 1 / 2 ≤ v - 1 / 2 by linarith)
        dsimp [B]
        exact hb.trans (le_add_of_nonneg_left (by positivity))
      · have hb := Real.rpow_le_rpow_of_exponent_ge hD (le_of_not_ge hD1)
          (show u - 1 / 2 ≤ σ - 1 / 2 by linarith)
        dsimp [B]
        exact hb.trans (le_add_of_nonneg_right (by positivity))
    have hg : ‖gammaQuotient r s‖ ≤ Cq * (1 + |t|) ^ k := by
      rw [gammaQuotient_eq_div]
      simpa only [hsim] using hq s (by simpa [hsre] using hσ)
        (by simpa [hsre] using hσv)
    have heq : 1 - s = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s] <;> ring
    have hh : (1 + |t|) ^ (N + k) * ‖H (1 - s)‖ ≤ Ch := by
      rw [heq]
      simpa only [abs_neg] using hH (1 - σ) (-t) (by linarith) (by linarith)
        (by simpa only [abs_neg] using ht)
    change (1 + |t|) ^ N * ‖(D : ℂ) ^ (s - 1 / 2) * gammaQuotient r s * H (1 - s)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc
      (1 + |t|) ^ N *
          (‖(D : ℂ) ^ (s - 1 / 2)‖ * ‖gammaQuotient r s‖ * ‖H (1 - s)‖)
          ≤ (1 + |t|) ^ N * (B * (Cq * (1 + |t|) ^ k) * ‖H (1 - s)‖) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hp hg (norm_nonneg _) hB) (norm_nonneg _)) (by positivity)
      _ = B * Cq * ((1 + |t|) ^ (N + k) * ‖H (1 - s)‖) := by
        rw [pow_add]
        ring
      _ ≤ B * Cq * Ch := mul_le_mul_of_nonneg_left hh (by positivity)

end DedekindZetaZeroFree.LargeSieve.Vendor.LogReflection

end

end

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open MeasureTheory
open scoped Classical

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def logReflectionMultiplier (D : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  (D : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s ^ r *
    (Complex.Gammaℂ (1 - s))⁻¹ ^ r

def reflectedLogSpectrum (D : ℝ) (r : ℕ) (H : ℂ → ℂ) (s : ℂ) : ℂ :=
  logReflectionMultiplier D r s * H (1 - s)

def reflectedLogDual (D : ℝ) (r : ℕ) (H : ℂ → ℂ) (δ x : ℝ) : ℂ :=
  if 0 < x then mellinInv (1 + δ / 2) (reflectedLogSpectrum D r H) x else 0

variable {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ} {H : ℂ → ℂ}

private theorem reflected_regularity (D : ℝ) (r : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (h : LogMellinAdmissible f δ P H) :
    (∀ s : ℂ, 1 < s.re → s.re < 1 + δ →
      DifferentiableAt ℂ (reflectedLogSpectrum D r H) s) ∧
    (∀ u v : ℝ, 1 < u → u ≤ v → v < 1 + δ → ∀ N : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, u ≤ σ → σ ≤ v → 1 ≤ |t| →
        (1 + |t|) ^ N *
          ‖reflectedLogSpectrum D r H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C) := by
  exact LogReflection.reflection_regularity D r hD hr h

theorem reflectedLogSpectrum_differentiableOn (D : ℝ) (r : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (h : LogMellinAdmissible f δ P H) :
    DifferentiableOn ℂ (reflectedLogSpectrum D r H)
      {s : ℂ | 1 < s.re ∧ s.re < 1 + δ} := by
  intro s hs
  exact ((reflected_regularity D r hD hr h).1 s hs.1 hs.2).differentiableWithinAt

theorem reflectedLogSpectrum_verticalIntegrable (D : ℝ) (r : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (h : LogMellinAdmissible f δ P H)
    (c : ℝ) (hc : 1 < c) (hcδ : c < 1 + δ) :
    Complex.VerticalIntegrable (reflectedLogSpectrum D r H) c volume := by
  obtain ⟨hhol, hrapid⟩ := reflected_regularity D r hD hr h
  exact (LogReflection.strip_integrability (reflectedLogSpectrum D r H)
    1 (1 + δ) hhol hrapid c hc hcδ).1

theorem reflectedLogDual_eq_mellinInv (D : ℝ) (r : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (h : LogMellinAdmissible f δ P H)
    (c x : ℝ) (hc : 1 < c) (hcδ : c < 1 + δ) (hx : 0 < x) :
    reflectedLogDual D r H δ x = mellinInv c (reflectedLogSpectrum D r H) x := by
  obtain ⟨hhol, hrapid⟩ := reflected_regularity D r hD hr h
  have hδ := h.delta_pos
  rw [reflectedLogDual, if_pos hx]
  exact (LogReflection.strip_inverse_api (reflectedLogSpectrum D r H)
    1 (1 + δ) hhol hrapid).1 (1 + δ / 2) c x
    (by linarith) (by linarith) hc hcδ hx

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.LogarithmicEndpointIntegrability
section







/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open MeasureTheory Filter Asymptotics
open scoped Classical Topology ContDiff

namespace DedekindZetaZeroFree.LargeSieve.Vendor
namespace LogMellinPhysical

variable {f : ℝ → ℂ} {δ : ℝ} {P : Polynomial ℂ}

private lemma contDiffOn_eulerIter {a : ℝ → ℂ} (ha : ContDiffOn ℝ ∞ a (Set.Ioi 0))
    (j : ℕ) : ContDiffOn ℝ ∞ (EulerIter j a) (Set.Ioi 0) := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    have hderiv : ContDiffOn ℝ ∞ (deriv (EulerIter j a)) (Set.Ioi 0) :=
      ih.deriv_of_isOpen isOpen_Ioi (by simp)
    have hmul : ContDiffOn ℝ ∞
        (fun x : ℝ => (x : ℂ) * deriv (EulerIter j a) x) (Set.Ioi 0) :=
      (Complex.ofRealCLM.contDiff.contDiffOn).mul hderiv
    refine hmul.congr ?_
    intro x hx
    exact EulerIter_succ_of_pos j a x hx

private lemma eulerIter_add_of_pos {a b : ℝ → ℂ}
    (ha : ContDiffOn ℝ ∞ a (Set.Ioi 0)) (hb : ContDiffOn ℝ ∞ b (Set.Ioi 0)) (j : ℕ) :
    ∀ x : ℝ, 0 < x →
      EulerIter j (fun y => a y + b y) x = EulerIter j a x + EulerIter j b x := by
  induction j with
  | zero => intro x hx; simp
  | succ j ih =>
    intro x hx
    have hda : DifferentiableAt ℝ (EulerIter j a) x :=
      ((contDiffOn_eulerIter ha j).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    have hdb : DifferentiableAt ℝ (EulerIter j b) x :=
      ((contDiffOn_eulerIter hb j).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    have hcongr : EulerIter j (fun y => a y + b y) =ᶠ[𝓝 x]
        (fun y => EulerIter j a y + EulerIter j b y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih y hy
    rw [EulerIter_succ_of_pos _ _ _ hx, EulerIter_succ_of_pos _ _ _ hx,
      EulerIter_succ_of_pos _ _ _ hx, hcongr.deriv_eq,
      show deriv (fun y => EulerIter j a y + EulerIter j b y) x =
          deriv (EulerIter j a) x + deriv (EulerIter j b) x from deriv_add hda hdb]
    ring

private lemma log_pow_le_rpow (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |Real.log x| ^ k ≤ ((k.factorial : ℝ) / ε ^ k) * x ^ (-ε) := by
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have ht : 0 ≤ -Real.log x := by linarith
  have habs : |Real.log x| = -Real.log x := abs_of_nonpos hlog
  have hεk : (0 : ℝ) < ε ^ k := pow_pos hε k
  have hbound := Real.pow_div_factorial_le_exp (ε * (-Real.log x)) (mul_nonneg hε.le ht) k
  rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))] at hbound
  have hexp : Real.exp (ε * (-Real.log x)) = x ^ (-ε) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  rw [hexp] at hbound
  rw [habs]
  calc (-Real.log x) ^ k
      ≤ ((k.factorial : ℝ) * x ^ (-ε)) / ε ^ k := by
        rw [le_div_iff₀ hεk]; linarith [hbound]
    _ = ((k.factorial : ℝ) / ε ^ k) * x ^ (-ε) := by ring

private lemma polynomial_eval_log_bound (Q : Polynomial ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      ‖Q.eval (Real.log x : ℂ)‖ ≤ C * x ^ (-ε) := by
  refine ⟨∑ k ∈ Q.support, ‖Q.coeff k‖ * ((k.factorial : ℝ) / ε ^ k), by positivity, ?_⟩
  intro x hx0 hx1
  have hz : ‖(Real.log x : ℂ)‖ = |Real.log x| := by
    have h2 : ‖(Real.log x : ℂ)‖ ^ 2 = |Real.log x| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal, sq_abs]
      ring
    nlinarith [norm_nonneg (Real.log x : ℂ), abs_nonneg (Real.log x)]
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc ‖∑ e ∈ Q.support, Q.coeff e * (Real.log x : ℂ) ^ e‖
      ≤ ∑ e ∈ Q.support, ‖Q.coeff e * (Real.log x : ℂ) ^ e‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ Q.support, ‖Q.coeff e‖ * (((e.factorial : ℝ) / ε ^ e) * x ^ (-ε)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [norm_mul, norm_pow, hz]
        gcongr
        exact log_pow_le_rpow e ε hε x hx0 hx1
    _ = (∑ e ∈ Q.support, ‖Q.coeff e‖ * ((e.factorial : ℝ) / ε ^ e)) * x ^ (-ε) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by ring

private lemma contDiffOn_eval_log (P : Polynomial ℂ) :
    ContDiffOn ℝ ∞ (fun y : ℝ => P.eval (Real.log y : ℂ)) (Set.Ioi 0) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => P.eval z) := by
    have h : ContDiff ℂ ∞ (fun z : ℂ => P.aeval z) := Polynomial.contDiff_aeval P ∞
    have h' : ContDiff ℝ ∞ (fun z : ℂ => P.aeval z) := h.restrict_scalars ℝ
    simpa only [Polynomial.coe_aeval_eq_eval] using h'
  have h2 : ContDiffOn ℝ ∞ (fun y : ℝ => (Real.log y : ℂ)) (Set.Ioi 0) := by
    have hlog : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
      Real.contDiffOn_log.mono (fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ne_of_gt hx)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hlog
  exact h1.comp_contDiffOn h2

private lemma eulerIter_sub_originPolynomial_eq (h : LogMellinPhysical f δ P) (j : ℕ) :
    ∀ x : ℝ, 0 < x →
      EulerIter j f x =
        EulerIter j (fun y => f y - P.eval (Real.log y : ℂ)) x +
          Polynomial.eval (Real.log x : ℂ) ((Polynomial.derivative^[j]) P) := by
  intro x hx
  have hf' : ContDiffOn ℝ ∞ (fun y : ℝ => f y - P.eval (Real.log y : ℂ)) (Set.Ioi 0) :=
    h.contDiffOn.sub (contDiffOn_eval_log P)
  have hp' : ContDiffOn ℝ ∞ (fun y : ℝ => P.eval (Real.log y : ℂ)) (Set.Ioi 0) :=
    contDiffOn_eval_log P
  have hsplit := eulerIter_add_of_pos hf' hp' j x hx
  have hfun : (fun y : ℝ => (f y - P.eval (Real.log y : ℂ)) + P.eval (Real.log y : ℂ)) = f := by
    funext y; ring
  rw [hfun] at hsplit
  rw [hsplit, EulerIter_eval_log_polynomial P j x hx]

private lemma eulerIter_eq_remainder_of_degree_lt (h : LogMellinPhysical f δ P) (j : ℕ)
    (hj : P.natDegree < j) :
    ∀ x : ℝ, 0 < x →
      EulerIter j f x = EulerIter j (fun y => f y - P.eval (Real.log y : ℂ)) x := by
  intro x hx
  rw [eulerIter_sub_originPolynomial_eq h j x hx, Polynomial.iterate_derivative_eq_zero hj]
  simp

theorem euler_origin_bound (h : LogMellinPhysical f δ P) (j : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      ‖EulerIter j f x‖ ≤ C * Real.rpow x (-ε) := by
  obtain ⟨C₁, hC₁, hbound₁⟩ := h.origin_remainder j
  obtain ⟨C₂, hC₂, hbound₂⟩ := polynomial_eval_log_bound ((Polynomial.derivative^[j]) P) ε hε
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro x hx0 hx1
  rw [eulerIter_sub_originPolynomial_eq h j x hx0]
  calc ‖EulerIter j (fun y => f y - P.eval (Real.log y : ℂ)) x +
          Polynomial.eval (Real.log x : ℂ) ((Polynomial.derivative^[j]) P)‖
      ≤ ‖EulerIter j (fun y => f y - P.eval (Real.log y : ℂ)) x‖ +
          ‖Polynomial.eval (Real.log x : ℂ) ((Polynomial.derivative^[j]) P)‖ := norm_add_le _ _
    _ ≤ C₁ * Real.rpow x δ + C₂ * Real.rpow x (-ε) :=
        add_le_add (hbound₁ x hx0 hx1) (hbound₂ x hx0 hx1)
    _ ≤ (C₁ + C₂) * Real.rpow x (-ε) := by
        have hδ : Real.rpow x δ ≤ Real.rpow x (-ε) :=
          Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith [h.delta_pos, hε])
        calc C₁ * Real.rpow x δ + C₂ * Real.rpow x (-ε)
            ≤ C₁ * Real.rpow x (-ε) + C₂ * Real.rpow x (-ε) := by
              gcongr
          _ = (C₁ + C₂) * Real.rpow x (-ε) := by ring

theorem euler_mellinConvergent (h : LogMellinPhysical f δ P) (j : ℕ)
    (s : ℂ) (hs : 0 < s.re) : MellinConvergent (EulerIter j f) s := by
  obtain ⟨N, hN⟩ := exists_nat_gt s.re
  obtain ⟨C₂, hC₂, hbound₂⟩ := h.rapid_decay j N
  obtain ⟨C₁, hC₁, hbound₁⟩ := euler_origin_bound h j (s.re / 4) (by linarith)
  refine mellinConvergent_of_isBigO_rpow (a := (N : ℝ)) (b := s.re / 2) ?_ ?_ ?_ ?_ ?_
  · exact (contDiffOn_eulerIter h.contDiffOn j).continuousOn.locallyIntegrableOn measurableSet_Ioi
  · refine IsBigO.of_bound C₂ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _)]
    exact hbound₂ x hx
  · exact hN
  · refine IsBigO.of_bound C₁ ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    calc ‖EulerIter j f x‖ ≤ C₁ * Real.rpow x (-(s.re / 4)) := hbound₁ x hx.1 hx.2
      _ ≤ C₁ * Real.rpow x (-(s.re / 2)) := by
          have hle : -(s.re / 2) ≤ -(s.re / 4) := by linarith
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hle) hC₁
  · linarith

theorem euler_cpow_tendsto_atTop (h : LogMellinPhysical f δ P) (j : ℕ)
    (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ s * EulerIter j f x) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt s.re
  obtain ⟨C, hC, hbound⟩ := h.rapid_decay j N
  have hNpos : 0 < (N : ℝ) - s.re := by linarith
  have hlim : Tendsto (fun x : ℝ => C * Real.rpow x (-((N : ℝ) - s.re))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hNpos).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hfx := hbound x hx
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hexp : s.re + -(N : ℝ) = -((N : ℝ) - s.re) := by ring
  calc x ^ s.re * ‖EulerIter j f x‖
      ≤ x ^ s.re * (C * Real.rpow x (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left hfx (Real.rpow_nonneg hx0.le _)
    _ = C * Real.rpow x (-((N : ℝ) - s.re)) := by
        have hprod : x ^ s.re * Real.rpow x (-(N : ℝ)) = Real.rpow x (-((N : ℝ) - s.re)) := by
          have := Real.rpow_add hx0 s.re (-(N : ℝ))
          rw [hexp] at this
          exact this.symm
        rw [mul_left_comm (x ^ s.re) C, hprod]

theorem euler_cpow_tendsto_origin (h : LogMellinPhysical f δ P) (j : ℕ)
    (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ s * EulerIter j f x)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := euler_origin_bound h j (s.re / 2) (by linarith)
  have ht : Tendsto (fun x : ℝ => C * Real.rpow x (s.re / 2)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hcont : Tendsto (fun x : ℝ => Real.rpow x (s.re / 2)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const (0 : ℝ) (s.re / 2) (Or.inr (by linarith))).tendsto
      simpa [Real.zero_rpow (by linarith : s.re / 2 ≠ 0)] using h
    simpa using tendsto_const_nhds.mul (hcont.mono_left nhdsWithin_le_nhds)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with x hx
  have hfx := hbound x hx.1 hx.2
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  have hexp : s.re + -(s.re / 2) = s.re / 2 := by ring
  calc x ^ s.re * ‖EulerIter j f x‖
      ≤ x ^ s.re * (C * Real.rpow x (-(s.re / 2))) :=
        mul_le_mul_of_nonneg_left hfx (Real.rpow_nonneg hx.1.le _)
    _ = C * Real.rpow x (s.re / 2) := by
        have hprod : x ^ s.re * Real.rpow x (-(s.re / 2)) = Real.rpow x (s.re / 2) := by
          have := Real.rpow_add hx.1 s.re (-(s.re / 2))
          rw [hexp] at this
          exact this.symm
        rw [mul_left_comm (x ^ s.re) C, hprod]

theorem high_euler_mellinConvergent (h : LogMellinPhysical f δ P) (j : ℕ)
    (hj : P.natDegree < j) (s : ℂ) (hs : -δ < s.re) :
    MellinConvergent (EulerIter j f) s := by
  obtain ⟨b, hb₁, hb₂⟩ : ∃ b : ℝ, -δ ≤ b ∧ b < s.re :=
    ⟨(-δ + s.re) / 2, by linarith, by linarith⟩
  obtain ⟨N, hN⟩ := exists_nat_gt s.re
  obtain ⟨C₂, hC₂, hbound₂⟩ := h.rapid_decay j N
  obtain ⟨C₁, hC₁, hbound₁⟩ := h.origin_remainder j
  refine mellinConvergent_of_isBigO_rpow (a := (N : ℝ)) (b := b) ?_ ?_ ?_ ?_ hb₂
  · exact (contDiffOn_eulerIter h.contDiffOn j).continuousOn.locallyIntegrableOn measurableSet_Ioi
  · refine IsBigO.of_bound C₂ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _)]
    exact hbound₂ x hx
  · exact hN
  · refine IsBigO.of_bound (max C₁ 1) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _),
      eulerIter_eq_remainder_of_degree_lt h j hj x hx.1]
    calc ‖EulerIter j (fun y => f y - P.eval (Real.log y : ℂ)) x‖
        ≤ C₁ * Real.rpow x δ := hbound₁ x hx.1 hx.2
      _ ≤ max C₁ 1 * Real.rpow x (-b) := by
          have hδ : Real.rpow x δ ≤ Real.rpow x (-b) :=
            Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
          calc C₁ * Real.rpow x δ ≤ C₁ * Real.rpow x (-b) :=
                mul_le_mul_of_nonneg_left hδ hC₁
            _ ≤ max C₁ 1 * Real.rpow x (-b) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.1.le _)

theorem high_euler_uniform_mellin_norm (h : LogMellinPhysical f δ P) (j : ℕ)
    (hj : P.natDegree < j) (u v : ℝ) (hu : -δ < u) (huv : u ≤ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, u ≤ s.re → s.re ≤ v →
      MellinConvergent (EulerIter j f) s ∧
      (∫ x in Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * EulerIter j f x‖) ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_gt v
  obtain ⟨C₂, hC₂, hbound₂⟩ := h.rapid_decay j n
  obtain ⟨C₁, hC₁, hbound₁⟩ := h.origin_remainder j
  have huδ : 0 < u + δ := by linarith
  have hnv : 0 < (n : ℝ) - v := by linarith
  set h₁ : ℝ → ℝ := fun x => C₁ * x ^ (u - 1 + δ) with hh₁
  set h₂ : ℝ → ℝ := fun x => C₂ * x ^ (v - 1 - (n : ℝ)) with hh₂
  have hint₁ : IntegrableOn h₁ (Set.Ioc (0 : ℝ) 1) volume := by
    rw [hh₁]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < u - 1 + δ))).const_mul C₁
  have hint₂ : IntegrableOn h₂ (Set.Ioi (1 : ℝ)) volume := by
    rw [hh₂]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : v - 1 - (n : ℝ) < -1) one_pos).const_mul C₂
  have hintG₁ : IntegrableOn ((Set.Ioc (0 : ℝ) 1).indicator h₁) (Set.Ioi 0) volume := by
    rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet]
    exact hint₁.mono_set (fun x hx => hx.1)
  have hintG₂ : IntegrableOn ((Set.Ioi (1 : ℝ)).indicator h₂) (Set.Ioi 0) volume := by
    rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet]
    exact hint₂.mono_set (fun x hx => hx.1)
  set G : ℝ → ℝ := fun x =>
    (Set.Ioc (0 : ℝ) 1).indicator h₁ x + (Set.Ioi (1 : ℝ)).indicator h₂ x with hG
  have hGint : IntegrableOn G (Set.Ioi (0 : ℝ)) volume := by
    rw [hG]
    exact hintG₁.add hintG₂
  refine ⟨C₁ / (u + δ) + C₂ / ((n : ℝ) - v), by positivity, ?_⟩
  intro s hs1 hs2
  refine ⟨high_euler_mellinConvergent h j hj s (by linarith), ?_⟩
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s - 1) * EulerIter j f x‖ ≤ G x := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [hG]; simp only [Pi.add_apply]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re]
    rcases le_or_gt x 1 with hle | hgt
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioc (0 : ℝ) 1 from ⟨hx0, hle⟩),
        Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith), add_zero]
      have hfx : ‖EulerIter j f x‖ ≤ C₁ * x ^ δ := by
        rw [eulerIter_eq_remainder_of_degree_lt h j hj x hx0]
        exact hbound₁ x hx0 hle
      calc x ^ (s.re - 1) * ‖EulerIter j f x‖
          ≤ x ^ (s.re - 1) * (C₁ * x ^ δ) :=
            mul_le_mul_of_nonneg_left hfx (Real.rpow_nonneg hx0.le _)
        _ = C₁ * x ^ (s.re - 1 + δ) := by
            rw [mul_left_comm (x ^ (s.re - 1)) C₁, ← Real.rpow_add hx0]
        _ ≤ C₁ * x ^ (u - 1 + δ) := by
            have hle' : x ^ (s.re - 1 + δ) ≤ x ^ (u - 1 + δ) :=
              Real.rpow_le_rpow_of_exponent_ge hx0 hle (by linarith)
            exact mul_le_mul_of_nonneg_left hle' hC₁
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioc]; intro hcon; linarith [hcon.2]),
        Set.indicator_of_mem (show x ∈ Set.Ioi (1 : ℝ) from hgt), zero_add]
      have hfx : ‖EulerIter j f x‖ ≤ C₂ * x ^ (-(n : ℝ)) := hbound₂ x hgt.le
      calc x ^ (s.re - 1) * ‖EulerIter j f x‖
          ≤ x ^ (s.re - 1) * (C₂ * x ^ (-(n : ℝ))) :=
            mul_le_mul_of_nonneg_left hfx (Real.rpow_nonneg hx0.le _)
        _ = C₂ * x ^ (s.re - 1 - (n : ℝ)) := by
            rw [mul_left_comm (x ^ (s.re - 1)) C₂, ← Real.rpow_add hx0]; ring_nf
        _ ≤ C₂ * x ^ (v - 1 - (n : ℝ)) := by
            have hle' : x ^ (s.re - 1 - (n : ℝ)) ≤ x ^ (v - 1 - (n : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
            exact mul_le_mul_of_nonneg_left hle' hC₂
  have hfin : IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ (s - 1) * EulerIter j f x‖)
      (Set.Ioi (0 : ℝ)) volume :=
    (high_euler_mellinConvergent h j hj s (by linarith)).norm
  calc ∫ x in Set.Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * EulerIter j f x‖
      ≤ ∫ x in Set.Ioi (0 : ℝ), G x :=
        setIntegral_mono_on hfin hGint measurableSet_Ioi hpt
    _ = C₁ / (u + δ) + C₂ / ((n : ℝ) - v) := by
        rw [hG]; simp only [Pi.add_apply]
        rw [integral_add hintG₁ hintG₂]
        congr 1
        · rw [integral_indicator measurableSet_Ioc, hh₁,
              Measure.restrict_restrict_of_subset (show Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 from fun _ hx => hx.1),
              integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
              integral_rpow (Or.inl (by linarith : -1 < u - 1 + δ))]
          rw [Real.one_rpow, Real.zero_rpow (by linarith : u - 1 + δ + 1 ≠ 0), sub_zero]
          ring
        · rw [integral_indicator measurableSet_Ioi, hh₂,
              Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1)),
              integral_const_mul,
              integral_Ioi_rpow_of_lt (by linarith : v - 1 - (n : ℝ) < -1) one_pos,
              Real.one_rpow]
          rw [show v - 1 - ↑n + 1 = -(↑n - v) by ring, neg_div_neg_eq]
          ring

end LogMellinPhysical
end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.VerticalIntegralReciprocalPowers
section






noncomputable section
open MeasureTheory Filter
open scoped Classical Topology

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma re_shift (a : ℝ) (t : ℝ) : (((a : ℂ) + (t : ℂ) * Complex.I).re) = a := by
  simp [Complex.add_re, Complex.mul_re]

private lemma im_shift (a : ℝ) (t : ℝ) : (((a : ℂ) + (t : ℂ) * Complex.I).im) = t := by
  simp [Complex.add_im, Complex.mul_im]

private lemma norm_lower (a : ℝ) (t : ℝ) :
    (1 + |t|) * |a| ≤ (1 + |a|) * ‖(a : ℂ) + (t : ℂ) * Complex.I‖ := by
  have ha : |a| ≤ ‖(a : ℂ) + (t : ℂ) * Complex.I‖ := by
    have h := Complex.abs_re_le_norm ((a : ℂ) + (t : ℂ) * Complex.I)
    rwa [re_shift] at h
  have ht : |t| ≤ ‖(a : ℂ) + (t : ℂ) * Complex.I‖ := by
    have h := Complex.abs_im_le_norm ((a : ℂ) + (t : ℂ) * Complex.I)
    rwa [im_shift] at h
  rcases le_total |t| |a| with h | h
  · have h1 : (1 + |t|) ≤ (1 + |a|) := by linarith
    have h2 : (1 + |t|) * |a| ≤ (1 + |a|) * |a| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg a)
    have h3 : (1 + |a|) * |a| ≤ (1 + |a|) * ‖(a : ℂ) + (t : ℂ) * Complex.I‖ :=
      mul_le_mul_of_nonneg_left ha (by linarith [abs_nonneg a])
    linarith
  · have h2 : (1 + |t|) * |a| ≤ (1 + |a|) * |t| := by
      nlinarith [abs_nonneg a, abs_nonneg t]
    have h3 : (1 + |a|) * |t| ≤ (1 + |a|) * ‖(a : ℂ) + (t : ℂ) * Complex.I‖ :=
      mul_le_mul_of_nonneg_left ht (by linarith [abs_nonneg a])
    linarith

private lemma norm_zpow_bound (a : ℝ) (ha : a ≠ 0) {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    ‖((a : ℂ) + (t : ℂ) * Complex.I) ^ (-(m : ℤ))‖ ≤
      ((1 + |a|) / |a|) ^ m * (1 + t ^ 2)⁻¹ := by
  set r : ℝ := ‖(a : ℂ) + (t : ℂ) * Complex.I‖ with hr
  have hapos : 0 < |a| := abs_pos.mpr ha
  have hrpos : 0 < r := by
    rw [hr]
    have h := Complex.abs_re_le_norm ((a : ℂ) + (t : ℂ) * Complex.I)
    rw [re_shift] at h
    exact lt_of_lt_of_le hapos h
  have hle : (1 + |t|) ≤ ((1 + |a|) / |a|) * r := by
    rw [hr]
    rw [div_mul_eq_mul_div, le_div_iff₀ hapos]
    linarith [norm_lower a t]
  have h1 : r⁻¹ ≤ ((1 + |a|) / |a|) * (1 + |t|)⁻¹ := by
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hrpos (by positivity)]
    linarith
  have h2 : (r⁻¹) ^ m ≤ (((1 + |a|) / |a|) * (1 + |t|)⁻¹) ^ m :=
    pow_le_pow_left₀ (inv_nonneg.mpr hrpos.le) h1 m
  have h3 : (1 + |t|) ^ (-(m : ℤ)) ≤ (1 + t ^ 2)⁻¹ := by
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ m := by
      have h2' : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t, sq_nonneg t]
      have h3' : (1 + |t|) ^ 2 ≤ (1 + |t|) ^ m :=
        pow_le_pow_right₀ (by linarith [abs_nonneg t]) hm
      linarith
    rw [zpow_neg, zpow_natCast]
    simpa [one_div] using
      (one_div_le_one_div_of_le (show (0:ℝ) < 1 + t ^ 2 by positivity) hsq)
  have h4 : (((1 + |a|) / |a|) * (1 + |t|)⁻¹) ^ m =
      ((1 + |a|) / |a|) ^ m * (1 + |t|) ^ (-(m : ℤ)) := by
    rw [mul_pow, inv_pow, zpow_neg, zpow_natCast]
  calc ‖((a : ℂ) + (t : ℂ) * Complex.I) ^ (-(m : ℤ))‖
      = (r⁻¹) ^ m := by
        rw [hr, norm_zpow, zpow_neg, zpow_natCast, inv_pow]
    _ ≤ (((1 + |a|) / |a|) * (1 + |t|)⁻¹) ^ m := h2
    _ = ((1 + |a|) / |a|) ^ m * (1 + |t|) ^ (-(m : ℤ)) := h4
    _ ≤ ((1 + |a|) / |a|) ^ m * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma integrable_shift_zpow (a : ℝ) (ha : a ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    Integrable (fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I) ^ (-(m : ℤ))) volume := by
  have hne : ∀ t : ℝ, (a : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t h
    have h2 := re_shift a t
    rw [h] at h2
    simp at h2
    exact ha h2.symm
  have hcont : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I) ^ (-(m : ℤ))) :=
    ((by fun_prop : Continuous fun t : ℝ => (a : ℂ) + (t : ℂ) * Complex.I)).zpow₀ _
      (fun t => Or.inl (hne t))
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (((1 + |a|) / |a|) ^ m))
    hcont.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => norm_zpow_bound a ha hm t

private lemma hasDerivAt_prim (a : ℝ) (ha : a ≠ 0) {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    HasDerivAt (fun t : ℝ =>
        ((a : ℂ) + (t : ℂ) * Complex.I) ^ (1 - (m : ℤ)) *
          (Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ))⁻¹)
      (((a : ℂ) + (t : ℂ) * Complex.I) ^ (-(m : ℤ))) t := by
  have hne : (a : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    have h2 := re_shift a t
    rw [h] at h2
    simp at h2
    exact ha h2.symm
  have hu : HasDerivAt (fun t : ℝ => (a : ℂ) + (t : ℂ) * Complex.I) Complex.I t := by
    have h : HasDerivAt (fun w : ℂ => (a : ℂ) + w * Complex.I) (1 * Complex.I) (t : ℂ) :=
      ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).const_add (a : ℂ)
    simpa using h.comp_ofReal
  have hz := HasDerivAt.comp t (hasDerivAt_zpow (1 - (m : ℤ)) ((a : ℂ) + (t : ℂ) * Complex.I)
    (Or.inl hne)) hu
  have hz2 := hz.mul_const ((Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ))⁻¹)
  refine hz2.congr_deriv ?_
  have hIn : Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero (fun h => ?_)
    have : (1 - (m : ℤ) : ℤ) = 0 := by exact_mod_cast h
    omega
  have h1 : ((1 - (m : ℤ) : ℤ) : ℂ) * ((a : ℂ) + (t : ℂ) * Complex.I) ^ ((1 - (m : ℤ)) - 1) *
        Complex.I * (Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ))⁻¹ =
      ((a : ℂ) + (t : ℂ) * Complex.I) ^ ((1 - (m : ℤ)) - 1) *
        ((Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ)) * (Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ))⁻¹) := by
    ring
  rw [h1, mul_inv_cancel₀ hIn, mul_one]
  rw [show (1 - (m : ℤ)) - 1 = -(m : ℤ) by omega]

private lemma tendsto_prim_of (a : ℝ) {m : ℕ} {l : Filter ℝ}
    (hR : Tendsto (fun t : ℝ => ‖(a : ℂ) + (t : ℂ) * Complex.I‖) l atTop)
    (hn : (1 - (m : ℤ)) < 0) :
    Tendsto (fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I) ^ (1 - (m : ℤ)) *
        (Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ))⁻¹) l (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ => ‖(a : ℂ) + (t : ℂ) * Complex.I‖ ^ (1 - (m : ℤ)))
      l (𝓝 0) := (tendsto_zpow_atTop_zero hn).comp hR
  have h2 : Tendsto (fun t : ℝ => ‖(a : ℂ) + (t : ℂ) * Complex.I‖ ^ (1 - (m : ℤ)) *
      ‖(Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ))⁻¹‖) l (𝓝 0) := by
    simpa using hpow.mul_const ‖(Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ))⁻¹‖
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (h2.congr' ?_)
  filter_upwards with t
  rw [norm_mul, norm_zpow]

private lemma tendsto_prim_atTop (a : ℝ) (ha : a ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I) ^ (1 - (m : ℤ)) *
        (Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ))⁻¹) atTop (𝓝 0) := by
  refine tendsto_prim_of a ?_ (by omega)
  refine tendsto_atTop_mono (fun t => ?_) tendsto_abs_atTop_atTop
  have h := Complex.abs_im_le_norm ((a : ℂ) + (t : ℂ) * Complex.I)
  rwa [im_shift] at h

private lemma tendsto_prim_atBot (a : ℝ) (ha : a ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I) ^ (1 - (m : ℤ)) *
        (Complex.I * ((1 - (m : ℤ) : ℤ) : ℂ))⁻¹) atBot (𝓝 0) := by
  refine tendsto_prim_of a ?_ (by omega)
  refine tendsto_atTop_mono (fun t => ?_) tendsto_abs_atBot_atTop
  have h := Complex.abs_im_le_norm ((a : ℂ) + (t : ℂ) * Complex.I)
  rwa [im_shift] at h

private lemma integral_shift_zpow_eq_zero (a : ℝ) (ha : a ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    ∫ t : ℝ, ((a : ℂ) + (t : ℂ) * Complex.I) ^ (-(m : ℤ)) = 0 := by
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_prim a ha hm)
    (integrable_shift_zpow a ha hm) (tendsto_prim_atBot a ha hm) (tendsto_prim_atTop a ha hm)
  simpa using h

private lemma shift_sub_eq (c p t : ℝ) :
    (c : ℂ) + (t : ℂ) * Complex.I - (p : ℂ) = ((c - p : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
  push_cast
  ring

private lemma one_div_pow_eq_zpow (z : ℂ) (m : ℕ) : 1 / z ^ m = z ^ (-(m : ℤ)) := by
  rw [one_div, zpow_neg, zpow_natCast]

private lemma integral_one_div_shift_eq_zero (a : ℝ) (ha : a ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    ∫ t : ℝ, 1 / (((a : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ m = 0 := by
  rw [show (fun t : ℝ => 1 / (((a : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ m) =
      (fun t : ℝ => (((a : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ (-(m : ℤ))) from by
    funext t
    exact one_div_pow_eq_zpow _ m]
  exact integral_shift_zpow_eq_zero a ha hm

theorem verticalIntegrable_one_div_pow {c p : ℝ} (hcp : c ≠ p)
    {m : ℕ} (hm : 2 ≤ m) :
    Complex.VerticalIntegrable
      (fun s : ℂ => 1 / (s - (p : ℂ)) ^ m) c volume := by
  have ha : c - p ≠ 0 := sub_ne_zero.mpr hcp
  have h := integrable_shift_zpow (c - p) ha hm
  refine h.congr ?_
  filter_upwards with t
  rw [one_div_pow_eq_zpow, shift_sub_eq]

theorem verticalIntegrable_const_mul_one_div_pow (z : ℂ)
    {c p : ℝ} (hcp : c ≠ p) {m : ℕ} (hm : 2 ≤ m) :
    Complex.VerticalIntegrable
      (fun s : ℂ => z * (1 / (s - (p : ℂ)) ^ m)) c volume :=
  (verticalIntegrable_one_div_pow hcp hm).const_mul z

theorem verticalIntegral_const_mul_one_div_pow_eq_zero (z : ℂ)
    {c p : ℝ} (hcp : c ≠ p) {m : ℕ} (hm : 2 ≤ m) :
    verticalIntegral c (fun s : ℂ => z * (1 / (s - (p : ℂ)) ^ m)) = 0 := by
  have ha : c - p ≠ 0 := sub_ne_zero.mpr hcp
  have h0 := integral_one_div_shift_eq_zero (c - p) ha hm
  simp only [verticalIntegral]
  rw [integral_const_mul]
  have hcongr : (fun t : ℝ => 1 / ((c : ℂ) + (t : ℂ) * Complex.I - (p : ℂ)) ^ m)
      =ᵐ[volume] (fun t : ℝ => 1 / (((c - p : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ m) := by
    filter_upwards with t
    rw [shift_sub_eq]
  rw [integral_congr_ae hcongr, h0, mul_zero, mul_zero]

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.ContourIntegration.FiniteOrderPole
section







open scoped Classical Topology
open MeasureTheory Filter

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma verticalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {c₀ : ℝ} {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Complex.VerticalIntegrable (f i) c₀) :
    Complex.VerticalIntegrable (fun z => ∑ i ∈ s, f i z) c₀ := by
  have hf' : ∀ i ∈ s, Integrable (fun t : ℝ => f i (c₀ + t * Complex.I)) volume := hf
  have h : Integrable (∑ i ∈ s, fun t : ℝ => f i (c₀ + t * Complex.I)) volume :=
    Finset.sum_induction (fun i => fun t : ℝ => f i (c₀ + t * Complex.I))
      (fun g => Integrable g volume) (fun a b ha hb => ha.add hb)
      (integrable_zero ℝ ℂ volume) hf'
  show Integrable (fun t : ℝ => (fun z => ∑ i ∈ s, f i z) (c₀ + t * Complex.I)) volume
  convert h using 1
  ext t
  simp only [Finset.sum_apply]

private lemma verticalIntegral_finset_sum {ι : Type*} (s : Finset ι) (c₀ : ℝ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Complex.VerticalIntegrable (f i) c₀) :
    verticalIntegral c₀ (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, verticalIntegral c₀ (f i) := by
  have hf' : ∀ i ∈ s, Integrable (fun t : ℝ => f i (c₀ + t * Complex.I)) volume := hf
  simp only [verticalIntegral]
  rw [← Finset.mul_sum]
  congr 1
  exact integral_finsetSum s hf'

theorem verticalIntegral_sub_eq_of_finite_order_pole
    {a b p : ℝ} (hap : a < p) (hpb : p < b)
    {r : ℕ} (hr : 1 ≤ r) (c : ℕ → ℂ) (F : ℂ → ℂ)
    (hF : ∃ U : Set ℂ, IsOpen U ∧
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b} ⊆ U ∧
      DifferentiableOn ℂ F (U \ {(p : ℂ)}))
    (hregular : ∃ (G : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b} ⊆ U ∧
      DifferentiableOn ℂ G U ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ≠ (p : ℂ) →
        F s = G s + ∑ m ∈ Finset.Icc 1 r, c m / (s - (p : ℂ)) ^ m)
    (ha : Complex.VerticalIntegrable F a)
    (hb : Complex.VerticalIntegrable F b)
    (hgrowth : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ σ : ℝ, σ ∈ Set.Icc a b → ∀ t : ℝ, 1 ≤ |t| →
        ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ k) :
    verticalIntegral b F - verticalIntegral a F = c 1 := by
  obtain ⟨UF, hUFopen, hUFstrip, hFdiff⟩ := hF
  obtain ⟨G, UG, hUGopen, hUGstrip, hGdiff, hGF⟩ := hregular
  have hpstrip : (p : ℂ) ∈ UF := hUFstrip ⟨le_of_lt hap, le_of_lt hpb⟩

  set H : ℂ → ℂ := fun z => ∑ m ∈ Finset.Icc 2 r, c m / (z - (p : ℂ)) ^ m with hHdef
  set F₁ : ℂ → ℂ := F - H with hF₁def
  set g₀ : ℂ → ℂ := F₁ - fun z => c 1 / (z - (p : ℂ)) with hg₀def

  have hIcc : Finset.Icc 1 r = insert 1 (Finset.Icc 2 r) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsplit : ∀ s : ℂ, ∑ m ∈ Finset.Icc 1 r, c m / (s - (p : ℂ)) ^ m
      = c 1 / (s - (p : ℂ)) + ∑ m ∈ Finset.Icc 2 r, c m / (s - (p : ℂ)) ^ m := by
    intro s
    rw [hIcc, Finset.sum_insert (by simp)]
    norm_num

  have hG₀ : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ≠ (p : ℂ) → g₀ s = G s := by
    intro s hs1 hs2 hsp
    have hFs := hGF s hs1 hs2 hsp
    simp only [hg₀def, hF₁def, hHdef, Pi.sub_apply]
    rw [hFs, hsplit]
    ring

  have hHdiff : DifferentiableOn ℂ H (UF \ {(p : ℂ)}) := by
    rw [hHdef]
    have hterm : ∀ m ∈ Finset.Icc 2 r,
        DifferentiableOn ℂ (fun z : ℂ => c m / (z - (p : ℂ)) ^ m) (UF \ {(p : ℂ)}) := by
      intro m _
      refine DifferentiableOn.div (differentiableOn_const (c m)) ((differentiableOn_id.sub_const _).pow m) ?_
      intro z hz
      exact pow_ne_zero m (sub_ne_zero.mpr fun h => hz.2 (by simpa using h))
    have h := DifferentiableOn.sum (u := Finset.Icc 2 r)
      (A := fun m => fun z : ℂ => c m / (z - (p : ℂ)) ^ m) hterm
    convert h using 1
    ext z
    simp only [Finset.sum_apply]
  have hF₁diff : DifferentiableOn ℂ F₁ (UF \ {(p : ℂ)}) := by
    rw [hF₁def]
    exact hFdiff.sub hHdiff

  have hHint : ∀ c₀ : ℝ, c₀ ≠ p → Complex.VerticalIntegrable H c₀ := by
    intro c₀ hc₀
    rw [hHdef]
    have hfun : (fun z : ℂ => ∑ m ∈ Finset.Icc 2 r, c m / (z - (p : ℂ)) ^ m)
        = fun z : ℂ => ∑ m ∈ Finset.Icc 2 r,
            (fun w : ℂ => c m * (1 / (w - (p : ℂ)) ^ m)) z := by
      funext z
      simp only [div_eq_mul_inv, one_div, one_mul]
    rw [hfun]
    exact verticalIntegrable_finset_sum _ fun m hm =>
      verticalIntegrable_const_mul_one_div_pow (c m) hc₀ (Finset.mem_Icc.mp hm).1
  have hH_a : Complex.VerticalIntegrable H a := hHint a (ne_of_lt hap)
  have hH_b : Complex.VerticalIntegrable H b := hHint b (ne_of_gt hpb)
  have hF₁_a : Complex.VerticalIntegrable F₁ a := by
    rw [hF₁def]
    exact ha.sub hH_a
  have hF₁_b : Complex.VerticalIntegrable F₁ b := by
    rw [hF₁def]
    exact hb.sub hH_b

  have hHzero : ∀ c₀ : ℝ, c₀ ≠ p → verticalIntegral c₀ H = 0 := by
    intro c₀ hc₀
    rw [hHdef]
    have hfun : (fun z : ℂ => ∑ m ∈ Finset.Icc 2 r, c m / (z - (p : ℂ)) ^ m)
        = fun z : ℂ => ∑ m ∈ Finset.Icc 2 r,
            (fun w : ℂ => c m * (1 / (w - (p : ℂ)) ^ m)) z := by
      funext z
      simp only [div_eq_mul_inv, one_div, one_mul]
    rw [hfun, verticalIntegral_finset_sum (Finset.Icc 2 r) c₀
      (fun m w => c m * (1 / (w - (p : ℂ)) ^ m)) (fun m hm =>
        verticalIntegrable_const_mul_one_div_pow (c m) hc₀ (Finset.mem_Icc.mp hm).1)]
    refine Finset.sum_eq_zero fun m hm => ?_
    exact verticalIntegral_const_mul_one_div_pow_eq_zero (c m) hc₀ (Finset.mem_Icc.mp hm).1
  have hF_eq_a : verticalIntegral a F = verticalIntegral a F₁ := by
    have h1 : F = fun z => F₁ z + H z := by
      funext z
      rw [hF₁def]
      simp only [Pi.sub_apply]
      ring
    rw [h1, verticalIntegral_add a F₁ H hF₁_a hH_a, hHzero a (ne_of_lt hap), add_zero]
  have hF_eq_b : verticalIntegral b F = verticalIntegral b F₁ := by
    have h1 : F = fun z => F₁ z + H z := by
      funext z
      rw [hF₁def]
      simp only [Pi.sub_apply]
      ring
    rw [h1, verticalIntegral_add b F₁ H hF₁_b hH_b, hHzero b (ne_of_gt hpb), add_zero]

  have hgrowth₁ : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ (σ : ℝ) (t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
        ‖F₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ k := by
    obtain ⟨C, k, hC, hbound⟩ := hgrowth
    refine ⟨C + ∑ m ∈ Finset.Icc 2 r, ‖c m‖, k, ?_, ?_⟩
    · positivity
    · intro σ t hσ ht
      have hA1 : 1 ≤ (1 + |t|) ^ k := one_le_pow₀ (by linarith [abs_nonneg t])
      have hS : 0 ≤ ∑ m ∈ Finset.Icc 2 r, ‖c m‖ := Finset.sum_nonneg fun m _ => norm_nonneg _
      have hHle : ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ∑ m ∈ Finset.Icc 2 r, ‖c m‖ := by
        rw [hHdef]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        have hw : 1 ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - (p : ℂ)‖ := by
          have him : (((σ : ℂ) + (t : ℂ) * Complex.I) - (p : ℂ)).im = t := by simp
          calc (1 : ℝ) ≤ |t| := ht
            _ = |(((σ : ℂ) + (t : ℂ) * Complex.I) - (p : ℂ)).im| := by rw [him]
            _ ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - (p : ℂ)‖ := Complex.abs_im_le_norm _
        rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith) m)]
        nlinarith [norm_nonneg (c m), one_le_pow₀ hw (n := m)]
      calc ‖F₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          = ‖F ((σ : ℂ) + (t : ℂ) * Complex.I) - H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
            simp only [hF₁def, Pi.sub_apply]
        _ ≤ ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ + ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
            norm_sub_le _ _
        _ ≤ C * (1 + |t|) ^ k + ∑ m ∈ Finset.Icc 2 r, ‖c m‖ :=
            add_le_add (hbound σ hσ t ht) hHle
        _ ≤ (C + ∑ m ∈ Finset.Icc 2 r, ‖c m‖) * (1 + |t|) ^ k := by
            nlinarith [hS, hA1]

  have hg₀diff : DifferentiableOn ℂ g₀ (UF \ {(p : ℂ)}) := by
    rw [hg₀def]
    have h2 : DifferentiableOn ℂ (fun z : ℂ => c 1 / (z - (p : ℂ))) (UF \ {(p : ℂ)}) :=
      DifferentiableOn.div (differentiableOn_const (c 1)) (differentiableOn_id.sub_const _) fun z hz =>
        sub_ne_zero.mpr fun h => hz.2 (by simpa using h)
    exact hF₁diff.sub h2
  have hGcont : ContinuousAt G (p : ℂ) :=
    (hGdiff.differentiableAt (hUGopen.mem_nhds (hUGstrip ⟨le_of_lt hap, le_of_lt hpb⟩))).continuousAt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hGcont 1 one_pos
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] (p : ℂ))
      (norm ∘ fun z => g₀ z - g₀ (p : ℂ)) := by
    have hopen : IsOpen {s : ℂ | a < s.re ∧ s.re < b} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hstr : ∀ᶠ z in 𝓝 (p : ℂ), a < z.re ∧ z.re < b :=
      hopen.mem_nhds (by simpa using ⟨hap, hpb⟩)
    refine ⟨‖G (p : ℂ)‖ + 1 + ‖g₀ (p : ℂ)‖, ?_⟩
    have hstr' : ∀ᶠ z in 𝓝[≠] (p : ℂ), a < z.re ∧ z.re < b :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hstr
    have hball' : ∀ᶠ z in 𝓝[≠] (p : ℂ), z ∈ Metric.ball (p : ℂ) δ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds (p : ℂ) hδpos)
    have hne : ∀ᶠ z in 𝓝[≠] (p : ℂ), z ≠ (p : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
    have hmain : ∀ᶠ z in 𝓝[≠] (p : ℂ),
        ‖g₀ z - g₀ (p : ℂ)‖ ≤ ‖G (p : ℂ)‖ + 1 + ‖g₀ (p : ℂ)‖ := by
      filter_upwards [hstr', hball', hne] with z hz hzball hzne
      have hGz : g₀ z = G z := hG₀ z (le_of_lt hz.1) (le_of_lt hz.2) hzne
      rw [hGz]
      have hnorm : ‖G z‖ ≤ ‖G (p : ℂ)‖ + 1 := by
        have h1 : dist (G z) (G (p : ℂ)) < 1 := hδ (Metric.mem_ball.mp hzball)
        rw [dist_eq_norm] at h1
        have h2 : ‖G z‖ ≤ ‖G z - G (p : ℂ)‖ + ‖G (p : ℂ)‖ := by
          calc ‖G z‖ = ‖(G z - G (p : ℂ)) + G (p : ℂ)‖ := by rw [sub_add_cancel]
            _ ≤ ‖G z - G (p : ℂ)‖ + ‖G (p : ℂ)‖ := norm_add_le _ _
        linarith
      calc ‖G z - g₀ (p : ℂ)‖ ≤ ‖G z‖ + ‖g₀ (p : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖G (p : ℂ)‖ + 1 + ‖g₀ (p : ℂ)‖ := by linarith
    rw [Filter.eventually_map]
    simpa only [Function.comp_apply] using hmain
  set g : ℂ → ℂ := Function.update g₀ (p : ℂ) ((𝓝[≠] (p : ℂ)).limUnder g₀) with hgdef
  have hgdiff : DifferentiableOn ℂ g UF := by
    rw [hgdef]
    exact Complex.differentiableOn_update_limUnder_of_isLittleO (hUFopen.mem_nhds hpstrip) hg₀diff
      (Filter.IsBoundedUnder.isLittleO_sub_self_inv hbdd)
  have hgreg : ∀ s ∈ UF, (∀ j : Fin 1, s ≠ (p : ℂ)) →
      g s = F₁ s - ∑ j : Fin 1, c 1 / (s - (p : ℂ)) := by
    intro s _ hsne
    have hsne' : s ≠ (p : ℂ) := fun h => hsne 0 h
    rw [hgdef, Function.update_of_ne hsne', hg₀def]
    simp only [Pi.sub_apply, Fin.sum_univ_one]

  have hres : verticalIntegral b F₁ - verticalIntegral a F₁ = c 1 := by
    have h := verticalIntegral_sub_eq_sum_residues (a := a) (b := b) (by linarith) 1
      (fun _ : Fin 1 => p) (fun _ => c 1)
      (fun i j _ => Subsingleton.elim i j)
      (fun _ => ⟨hap, hpb⟩)
      F₁ UF hUFopen (by simpa only [Set.mem_Icc] using hUFstrip)
      (by simpa only [Set.range_const] using hF₁diff)
      ⟨g, hgdiff, hgreg⟩ hF₁_a hF₁_b hgrowth₁
    simpa only [Fin.sum_univ_one] using h
  rw [hF_eq_b, hF_eq_a]
  exact hres

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.OriginContourShift
section









noncomputable section
open scoped Classical ContDiff Topology
open MeasureTheory Filter

namespace DedekindZetaZeroFree.LargeSieve

def originPolynomial (D : ℝ) (r : ℕ) (h : ℝ → ℂ) : Polynomial ℂ :=
  Vendor.originLogResiduePolynomial (A D r h) r

private lemma exists_support_bound {h : ℝ → ℂ} (hhc : HasCompactSupport h) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : ℝ, b < x → h x = 0 := by
  obtain ⟨b, hb⟩ := hhc.bddAbove
  refine ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx => ?_⟩
  refine Function.notMem_support.mp fun hmem =>
    absurd (hb (subset_tsupport h hmem)) (not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hx))

private lemma neg_vertical_re (σ t : ℝ) :
    (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ := by
  simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma contDiffOn_polynomial_eval_log (P : Polynomial ℂ) :
    ContDiffOn ℝ ∞ (fun y : ℝ => Polynomial.eval (Real.log y : ℂ) P) (Set.Ioi 0) := by
  have hlog : ContDiffOn ℝ ∞ Real.log {0}ᶜ := Real.contDiffOn_log
  have h1 : ContDiffOn ℝ ∞ (fun y : ℝ => (Real.log y : ℂ)) (Set.Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hlog).mono
      (by intro x hx; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact ne_of_gt hx)
  have h2 : ContDiffOn ℝ ∞ (fun z : ℂ => Polynomial.eval z P) Set.univ :=
    ((Polynomial.contDiff_aeval (𝕜 := ℂ) P ∞).restrict_scalars ℝ).contDiffOn
  exact h2.comp h1 (Set.mapsTo_univ _ _)

private lemma differentiableOn_twisted (A : ℂ → ℂ) (U : Set ℂ) (hA : AnalyticOnNhd ℂ A U)
    (L : ℝ) (j r : ℕ) :
    DifferentiableOn ℂ
      (fun s : ℂ => Complex.exp (-s * (L : ℂ)) * ((-s) ^ j * (A s / s ^ r))) (U \ {0}) := by
  have hexp : DifferentiableOn ℂ (fun s : ℂ => Complex.exp (-s * (L : ℂ))) (U \ {0}) :=
    (Complex.differentiable_exp (𝕜 := ℂ)).differentiableOn.comp
      ((differentiable_id.neg.mul_const (L : ℂ)).differentiableOn) (Set.mapsTo_univ _ _)
  have hpow : DifferentiableOn ℂ (fun s : ℂ => (-s) ^ j) (U \ {0}) :=
    (differentiable_id.neg.differentiableOn).pow j
  have hdiv : DifferentiableOn ℂ (fun s : ℂ => A s / s ^ r) (U \ {0}) :=
    (hA.differentiableOn.mono Set.diff_subset).div
      ((differentiable_id.differentiableOn).pow r) (fun s hs => pow_ne_zero _ hs.2)
  exact hexp.mul (hpow.mul hdiv)

private lemma eulerIter_contDiffOn (j : ℕ) {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ioi 0)) :
    ContDiffOn ℝ ∞ (Vendor.EulerIter j g) (Set.Ioi 0) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [show Vendor.EulerIter (j + 1) g =
      fun y : ℝ => if 0 < y then (y : ℂ) * deriv (Vendor.EulerIter j g) y else 0 from rfl]
    have hderiv : ContDiffOn ℝ ∞ (deriv (Vendor.EulerIter j g)) (Set.Ioi 0) :=
      (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp ih |>.2
    have hprod : ContDiffOn ℝ ∞ (fun y : ℝ => (y : ℂ) * deriv (Vendor.EulerIter j g) y)
        (Set.Ioi 0) :=
      ContDiffOn.mul (Complex.ofRealCLM.contDiff.contDiffOn) hderiv
    exact (contDiffOn_congr (s := Set.Ioi 0)
      (f₁ := fun y : ℝ => (y : ℂ) * deriv (Vendor.EulerIter j g) y)
      (f := fun y : ℝ => if 0 < y then (y : ℂ) * deriv (Vendor.EulerIter j g) y else 0)
      (fun y hy => (if_pos hy).symm)).mp hprod

private lemma eulerIter_sub (j : ℕ) {g₁ g₂ : ℝ → ℂ}
    (h₁ : ContDiffOn ℝ ∞ g₁ (Set.Ioi 0)) (h₂ : ContDiffOn ℝ ∞ g₂ (Set.Ioi 0)) :
    ∀ x : ℝ, 0 < x → Vendor.EulerIter j (fun y : ℝ => g₁ y - g₂ y) x =
      Vendor.EulerIter j g₁ x - Vendor.EulerIter j g₂ x := by
  induction j with
  | zero => intro x hx; rfl
  | succ j ih =>
    intro x hx
    rw [Vendor.EulerIter_succ_of_pos j (fun y : ℝ => g₁ y - g₂ y) x hx,
      Vendor.EulerIter_succ_of_pos j g₁ x hx, Vendor.EulerIter_succ_of_pos j g₂ x hx]
    have hd₁ : DifferentiableAt ℝ (Vendor.EulerIter j g₁) x :=
      ((eulerIter_contDiffOn j h₁).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    have hd₂ : DifferentiableAt ℝ (Vendor.EulerIter j g₂) x :=
      ((eulerIter_contDiffOn j h₂).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    have heq : Vendor.EulerIter j (fun y : ℝ => g₁ y - g₂ y) =ᶠ[𝓝 x]
        (Vendor.EulerIter j g₁ - Vendor.EulerIter j g₂) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy => ih y hy
    rw [heq.deriv_eq, deriv_sub hd₁ hd₂]
    ring

theorem originPolynomial_natDegree_le (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    (originPolynomial D r h).natDegree ≤ r - 1 := by
  exact Vendor.originLogResiduePolynomial_natDegree_le (A D r h) r hr

theorem originPolynomial_coeff_top (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    (originPolynomial D r h).coeff (r - 1) =
      (-1 : ℂ) ^ (r - 1) * (D : ℂ) ^ (-(1 / 2 : ℂ)) *
        (((2 * Real.pi : ℝ) : ℂ) ^ r) * mellin h 1 /
          ((r - 1).factorial : ℂ) := by
  simp only [originPolynomial]
  rw [Vendor.originLogResiduePolynomial_coeff_top (A D r h) r hr,
    A_zero D r h hD hr hh hhc]
  ring

theorem B_euler_negative_inverse_integrable
    (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (j : ℕ) (δ x : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hx : 0 < x) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (x : ℂ) ^ (-((-δ : ℂ) + (t : ℂ) * Complex.I)) *
        (-((-δ : ℂ) + (t : ℂ) * Complex.I)) ^ j *
          B D r h ((-δ : ℂ) + (t : ℂ) * Complex.I))
      MeasureTheory.volume := by
  obtain ⟨b, hb, hsupp⟩ := exists_support_bound hhc
  obtain ⟨N, C, hC, hbd⟩ :=
    B_negative_line_uniform_integral_bound D r b δ j hD hr hb hδ hδ1
  have hint : MeasureTheory.Integrable (fun t : ℝ =>
      (-((-δ : ℂ) + (t : ℂ) * Complex.I)) ^ j *
        B D r h ((-δ : ℂ) + (t : ℂ) * Complex.I)) MeasureTheory.volume :=
    (hbd h hh hhc hsupp).1
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (x : ℂ) ^ (-((-δ : ℂ) + (t : ℂ) * Complex.I))) MeasureTheory.volume :=
    ((continuous_iff_continuousAt.mpr fun z =>
      (by fun_prop : Continuous fun t : ℝ => -((-δ : ℂ) + (t : ℂ) * Complex.I)) |>.continuousAt |>.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))))).aestronglyMeasurable
  refine MeasureTheory.Integrable.mono' (hint.norm.const_mul (x ^ δ))
    (by
      refine (hmeas.mul hint.aestronglyMeasurable).congr ?_
      filter_upwards with t
      exact (mul_assoc _ _ _).symm) ?_
  filter_upwards with t
  have hre : (-((-δ : ℂ) + (t : ℂ) * Complex.I)).re = δ := by
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp only [norm_mul, norm_pow, norm_neg, mul_assoc,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  exact le_refl _

theorem EulerIter_fieldTransform_sub_originPolynomial_eq_mellinInv
    (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (j : ℕ) (δ x : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hx : 0 < x) :
    Vendor.EulerIter j (fun y : ℝ => fieldTransform D r h y -
      Polynomial.eval (Real.log y : ℂ) (originPolynomial D r h)) x =
        mellinInv (-δ) (fun s : ℂ => (-s) ^ j * B D r h s) x := by
  set F : ℂ → ℂ := fun s => (x : ℂ) ^ (-s) * ((-s) ^ j * B D r h s) with hFdef

  have hUopen : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU0 : (0 : ℂ) ∈ {s : ℂ | -1 < s.re} := by simp
  have hAan : AnalyticOnNhd ℂ (A D r h) {s : ℂ | -1 < s.re} :=
    A_analyticOnNhd D r h hD hr hh hhc
  obtain ⟨cc, G, hGan, hGid, hc1⟩ :=
    Vendor.origin_exists_analytic_twisted_laurent {s : ℂ | -1 < s.re} hUopen hU0
      (A D r h) hAan r hr (Real.log x) j

  have hstrip : {s : ℂ | -δ ≤ s.re ∧ s.re ≤ 1} ⊆ {s : ℂ | -1 < s.re} := by
    intro s hs
    simp only [Set.mem_setOf_eq] at hs ⊢
    linarith [hs.1]

  have hFdiff : DifferentiableOn ℂ F ({s : ℂ | -1 < s.re} \ {(0 : ℂ)}) := by
    refine (differentiableOn_twisted (A D r h) {s : ℂ | -1 < s.re} hAan (Real.log x) j r).congr
      fun s hs => ?_
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hs
    obtain ⟨hsre, hs0⟩ := hs
    show (x : ℂ) ^ (-s) * ((-s) ^ j * B D r h s) =
      Complex.exp (-s * (Real.log x : ℂ)) * ((-s) ^ j * (A D r h s / s ^ r))
    have hcpow : (x : ℂ) ^ (-s) = Complex.exp (-s * (Real.log x : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx)),
        ← Complex.ofReal_log (le_of_lt hx), mul_comm]
    rw [hcpow, B_eq_A_div D r h hD hr hh hhc s hsre hs0]

  have hregular : ∃ (G' : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧
      {s : ℂ | -δ ≤ s.re ∧ s.re ≤ 1} ⊆ U ∧
      DifferentiableOn ℂ G' U ∧
      ∀ s : ℂ, -δ ≤ s.re → s.re ≤ 1 → s ≠ 0 →
        F s = G' s + ∑ m ∈ Finset.Icc 1 r, cc m / (s - (0 : ℂ)) ^ m := by
    refine ⟨G, {s : ℂ | -1 < s.re}, hUopen, hstrip, hGan.differentiableOn, ?_⟩
    intro s hs1 hs2 hs0
    have hsre : -1 < s.re := by linarith
    have hid := hGid s (by simp only [Set.mem_setOf_eq]; exact hsre) hs0
    show (x : ℂ) ^ (-s) * ((-s) ^ j * B D r h s) =
      G s + ∑ m ∈ Finset.Icc 1 r, cc m / (s - (0 : ℂ)) ^ m
    have hcpow : (x : ℂ) ^ (-s) = Complex.exp (-s * (Real.log x : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx)),
        ← Complex.ofReal_log (le_of_lt hx), mul_comm]
    rw [hcpow, B_eq_A_div D r h hD hr hh hhc s hsre hs0]
    have hgoal : Complex.exp (-s * (Real.log x : ℂ)) * ((-s) ^ j * (A D r h s / s ^ r)) =
        (-s) ^ j * Complex.exp (-s * (Real.log x : ℂ)) * A D r h s / s ^ r := by
      ring
    rw [hgoal, hid]
    simp only [sub_zero]

  have ha : Complex.VerticalIntegrable F (-δ) := by
    simpa only [Complex.VerticalIntegrable, hFdef, mul_assoc, Complex.ofReal_neg] using
      B_euler_negative_inverse_integrable D r h hD hr hh hhc j δ x hδ hδ1 hx
  have hb : Complex.VerticalIntegrable F 1 := by
    simpa only [Complex.VerticalIntegrable, hFdef, mul_assoc, Complex.ofReal_neg] using
      B_euler_inverse_integrable D r h hD hr hh hhc j 1 x (by norm_num) hx

  have hgrowth : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ σ : ℝ, σ ∈ Set.Icc (-δ) 1 → ∀ t : ℝ, 1 ≤ |t| →
        ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ k := by
    obtain ⟨b, hb0, hsupp⟩ := exists_support_bound hhc
    obtain ⟨N, C₀, hC₀, hbd⟩ :=
      B_uniform_rapid_bound_negative_strip D r b (-δ) 1 j hD hr hb0 (by linarith) (by linarith)
    have hS : 0 ≤ Vendor.S b N h := Vendor.S_nonneg b hb0 N h hh
    have hXnn : 0 ≤ max (x ^ (-1 : ℝ)) (x ^ δ) :=
      le_max_iff.mpr (Or.inl (Real.rpow_nonneg (le_of_lt hx) _))
    refine ⟨max (x ^ (-1 : ℝ)) (x ^ δ) * (C₀ * Vendor.S b N h), j,
      mul_nonneg hXnn (mul_nonneg (le_of_lt hC₀) hS), ?_⟩
    intro σ hσ t ht
    have hX : x ^ (-σ) ≤ max (x ^ (-1 : ℝ)) (x ^ δ) := by
      rcases lt_or_ge x 1 with hx1 | hx1
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hx (le_of_lt hx1)
          (by linarith [hσ.2])) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hσ.1]))
          (le_max_right _ _)
    have hB : ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₀ * Vendor.S b N h := by
      have h1 := hbd h hh hhc hsupp σ hσ t ht
      calc ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          = 1 * ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := (one_mul _).symm
        _ ≤ (1 + |t|) ^ j * ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
            mul_le_mul_of_nonneg_right
              (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t))) (norm_nonneg _)
        _ ≤ C₀ * Vendor.S b N h := h1
    have hnorm2 : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 + |t| := by
      calc ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ :=
            norm_add_le _ _
        _ = |σ| + |t| := by simp
        _ ≤ 1 + |t| := by
            have h1 : |σ| ≤ 1 := by
              rw [abs_le]
              exact ⟨by linarith [hσ.1, hδ], by linarith [hσ.2, hδ1]⟩
            linarith
    have hnorm : ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
        x ^ (-σ) * (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ j *
          ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
      rw [hFdef]
      rw [norm_mul, norm_mul, norm_pow, norm_neg,
        Complex.norm_cpow_eq_rpow_re_of_pos hx, neg_vertical_re]
    rw [hnorm]
    calc x ^ (-σ) * (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ j *
          ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ max (x ^ (-1 : ℝ)) (x ^ δ) * ((1 + |t|) ^ j * (C₀ * Vendor.S b N h)) :=
          mul_le_mul hX
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm2 j) hB (norm_nonneg _)
              (pow_nonneg (by positivity) _))
            (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) hXnn
      _ = max (x ^ (-1 : ℝ)) (x ^ δ) * (C₀ * Vendor.S b N h) * (1 + |t|) ^ j := by ring
  have hcontour : Vendor.verticalIntegral 1 F = Vendor.verticalIntegral (-δ) F + cc 1 := by
    have h := Vendor.verticalIntegral_sub_eq_of_finite_order_pole (a := -δ) (b := 1) (p := 0)
      (r := r) (c := cc) (F := F) (by linarith) (by norm_num) hr
      ⟨{s : ℂ | -1 < s.re}, hUopen, hstrip, hFdiff⟩ hregular ha hb hgrowth
    rwa [sub_eq_iff_eq_add, add_comm] at h
  have hV1 : Vendor.verticalIntegral 1 F = mellinInv 1 (fun s : ℂ => (-s) ^ j * B D r h s) x := by
    rw [hFdef]
    exact (Vendor.mellinInv_eq_verticalIntegral 1 (fun s : ℂ => (-s) ^ j * B D r h s) hx).symm
  have hVδ : Vendor.verticalIntegral (-δ) F = mellinInv (-δ) (fun s : ℂ => (-s) ^ j * B D r h s) x := by
    rw [hFdef]
    exact (Vendor.mellinInv_eq_verticalIntegral (-δ) (fun s : ℂ => (-s) ^ j * B D r h s) hx).symm
  have hcc1 : cc 1 = Polynomial.eval (Real.log x : ℂ)
      ((Polynomial.derivative^[j]) (originPolynomial D r h)) := by
    rw [hc1]
    simp only [originPolynomial]
  have hEulerF := EulerIter_fieldTransform_eq_mellinInv D r h hD hr hh hhc j 1 x (by norm_num) hx
  have hEulerP := Vendor.EulerIter_eval_log_polynomial (originPolynomial D r h) j x hx
  have hsub := eulerIter_sub j (fieldTransform_contDiffOn D r h hD hr hh hhc)
    (contDiffOn_polynomial_eval_log (originPolynomial D r h)) x hx
  calc Vendor.EulerIter j (fun y : ℝ => fieldTransform D r h y -
        Polynomial.eval (Real.log y : ℂ) (originPolynomial D r h)) x
      = Vendor.EulerIter j (fieldTransform D r h) x -
        Vendor.EulerIter j (fun y : ℝ => Polynomial.eval (Real.log y : ℂ)
          (originPolynomial D r h)) x := hsub
    _ = mellinInv 1 (fun s : ℂ => (-s) ^ j * B D r h s) x -
        Polynomial.eval (Real.log x : ℂ) ((Polynomial.derivative^[j])
          (originPolynomial D r h)) := by rw [hEulerF, hEulerP]
    _ = Vendor.verticalIntegral 1 F - cc 1 := by rw [hV1, hcc1]
    _ = Vendor.verticalIntegral (-δ) F := by rw [sub_eq_iff_eq_add]; exact hcontour
    _ = mellinInv (-δ) (fun s : ℂ => (-s) ^ j * B D r h s) x := hVδ

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.UniformOriginRemainder
section






noncomputable section
open MeasureTheory
open scoped Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

theorem fieldTransform_origin_remainder_uniform_bound
    (D : ℝ) (r : ℕ) (b δ : ℝ) (j : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (hb : 0 < b)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        (∀ x : ℝ, b < x → h x = 0) →
        ∀ x : ℝ, 0 < x → x ≤ 1 →
          ‖Vendor.EulerIter j (fun y : ℝ => fieldTransform D r h y -
            Polynomial.eval (Real.log y : ℂ) (originPolynomial D r h)) x‖ ≤
              C * Vendor.S b N h * x ^ δ := by
  obtain ⟨N, C, hC, hbound⟩ :=
    B_negative_line_uniform_integral_bound D r b δ j hD hr hb hδ hδ1
  refine ⟨N, (1 / (2 * Real.pi)) * C, by positivity, ?_⟩
  intro h hh hhc hsupp x hx _
  rw [EulerIter_fieldTransform_sub_originPolynomial_eq_mellinInv
    D r h hD hr hh hhc j δ x hδ hδ1 hx]
  obtain ⟨_, hInt⟩ := hbound h hh hhc hsupp
  have hInt' : (∫ t : ℝ, ‖(-((↑(-δ)) + (t : ℂ) * Complex.I)) ^ j *
      B D r h ((↑(-δ)) + (t : ℂ) * Complex.I)‖) ≤ C * Vendor.S b N h := by
    simpa only [Complex.ofReal_neg] using hInt
  have hpi : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hnorm : ∀ t : ℝ, ‖(x : ℂ) ^ (-((↑(-δ)) + (t : ℂ) * Complex.I)) •
      ((-((↑(-δ)) + (t : ℂ) * Complex.I)) ^ j *
        B D r h ((↑(-δ)) + (t : ℂ) * Complex.I))‖
      = x ^ δ * ‖(-((↑(-δ)) + (t : ℂ) * Complex.I)) ^ j *
        B D r h ((↑(-δ)) + (t : ℂ) * Complex.I)‖ := by
    intro t
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    congr 1
    simp [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im]
  have hIntEq : (∫ t : ℝ, ‖(x : ℂ) ^ (-((↑(-δ)) + (t : ℂ) * Complex.I)) •
      ((-((↑(-δ)) + (t : ℂ) * Complex.I)) ^ j *
        B D r h ((↑(-δ)) + (t : ℂ) * Complex.I))‖)
      = x ^ δ * ∫ t : ℝ, ‖(-((↑(-δ)) + (t : ℂ) * Complex.I)) ^ j *
          B D r h ((↑(-δ)) + (t : ℂ) * Complex.I)‖ := by
    simp_rw [hnorm]
    rw [integral_const_mul]
  have hstep : ‖mellinInv (-δ) (fun s : ℂ => (-s) ^ j * B D r h s) x‖ ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖(x : ℂ) ^ (-((↑(-δ)) + (t : ℂ) * Complex.I)) •
        ((-((↑(-δ)) + (t : ℂ) * Complex.I)) ^ j *
          B D r h ((↑(-δ)) + (t : ℂ) * Complex.I))‖ := by
    rw [mellinInv]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpi]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hpi.le
  calc ‖mellinInv (-δ) (fun s : ℂ => (-s) ^ j * B D r h s) x‖
      ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖(x : ℂ) ^ (-((↑(-δ)) + (t : ℂ) * Complex.I)) •
        ((-((↑(-δ)) + (t : ℂ) * Complex.I)) ^ j *
          B D r h ((↑(-δ)) + (t : ℂ) * Complex.I))‖ := hstep
    _ = (1 / (2 * Real.pi)) * (x ^ δ * ∫ t : ℝ, ‖(-((↑(-δ)) + (t : ℂ) * Complex.I)) ^ j *
          B D r h ((↑(-δ)) + (t : ℂ) * Complex.I)‖) := by rw [hIntEq]
    _ ≤ (1 / (2 * Real.pi)) * (x ^ δ * (C * Vendor.S b N h)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hInt' (Real.rpow_nonneg hx.le δ)) hpi.le
    _ = ((1 / (2 * Real.pi)) * C) * Vendor.S b N h * x ^ δ := by ring

theorem originPolynomial_coeff_uniform_bound
    (D : ℝ) (r : ℕ) (b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hb : 0 < b) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        (∀ x : ℝ, b < x → h x = 0) →
        ∀ n : ℕ, n < r →
          ‖(originPolynomial D r h).coeff n‖ ≤ C * Vendor.S b N h := by
  obtain ⟨N, C, hC, hA⟩ := A_uniform_disk_bound D r b hD hr hb
  refine ⟨N, 2 ^ (r - 1) * C, by positivity, ?_⟩
  intro h hh hhc hsupp n hn
  have hS : 0 ≤ Vendor.S b N h := Vendor.S_nonneg b hb N h hh
  have hM : 0 ≤ C * Vendor.S b N h := mul_nonneg hC.le hS
  have hdisk : Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) ⊆ {s : ℂ | -1 < s.re} := by
    intro s hs
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_setOf_eq] at hs ⊢
    have := Complex.abs_re_le_norm s
    rw [abs_le] at this
    linarith [this.1]
  have hbound : ∀ s ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ),
      ‖A D r h s‖ ≤ C * Vendor.S b N h :=
    fun s hs => hA h hh hhc hsupp s (by
      simpa [Metric.mem_closedBall, dist_zero_right] using hs)
  have hres := Vendor.originLogResiduePolynomial_coeff_norm_le {s : ℂ | -1 < s.re}
    (isOpen_lt continuous_const Complex.continuous_re) (by simp) (A D r h)
    (A_analyticOnNhd D r h hD hr hh hhc) r n hr hn (C * Vendor.S b N h) hM hdisk hbound
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  have h2 : (2 : ℝ) ^ (r - n - 1) ≤ (2 : ℝ) ^ (r - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc ‖(originPolynomial D r h).coeff n‖
      = ‖(Vendor.originLogResiduePolynomial (A D r h) r).coeff n‖ := rfl
    _ ≤ 2 ^ (r - n - 1) * (C * Vendor.S b N h) / (n.factorial : ℝ) := hres
    _ ≤ 2 ^ (r - n - 1) * (C * Vendor.S b N h) :=
        div_le_self (by positivity) hfac
    _ ≤ (2 : ℝ) ^ (r - 1) * (C * Vendor.S b N h) :=
        mul_le_mul_of_nonneg_right h2 hM
    _ = (2 ^ (r - 1) * C) * Vendor.S b N h := by ring

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.ReflectedSquareLocalResidues
section








/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical Topology ContDiff
open Filter

namespace DedekindZetaZeroFree.LargeSieve

def PrincipalHeckeData.zetaOriginFactor {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) (s : ℂ) : ℂ :=
  (principalDiscriminant F : ℂ) ^ (-s / 2) *
    ((Complex.Gammaℂ (s + 1))⁻¹ / (2 * (Real.pi : ℂ))) ^ principalComplexPlaces F *
    data.E s / (s - 1)

def principalZetaContinuation
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (s : ℂ) : ℂ :=
  s ^ (principalComplexPlaces F - 1) *
    (principalHeckeData F hF).zetaOriginFactor s

def principalZetaResidueCoefficient
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) : ℂ :=
  principalPoleCoefficient F hF /
    ((Real.sqrt (principalDiscriminant F) : ℂ) *
      Complex.Gammaℂ 1 ^ principalComplexPlaces F)

variable
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)

private lemma gammaℂ_ne_zero_of_re_pos (s : ℂ) (hs : 0 < s.re) :
    Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by simp [Real.pi_ne_zero]))
  · exact Complex.Gamma_ne_zero_of_re_pos hs

private lemma zetaOrigin_key (s : ℂ) (hs : s ≠ 0) (r : ℕ) (hr : 1 ≤ r) :
    s ^ (r - 1) * ((Complex.Gammaℂ (s + 1))⁻¹ / (2 * (Real.pi : ℂ))) ^ r =
      (Complex.Gammaℂ s)⁻¹ ^ r / s := by
  have hrec := DedekindZetaZeroFree.LargeSieve.Vendor.inverse_Gammaℂ_recurrence s
  have hbase : (Complex.Gammaℂ (s + 1))⁻¹ / (2 * (Real.pi : ℂ)) =
      (Complex.Gammaℂ s)⁻¹ / s := by
    rw [hrec]
    field_simp
  rw [hbase, div_pow, mul_div]
  rw [div_eq_div_iff (pow_ne_zero _ hs) hs]
  have hspow : s ^ (r - 1) * s = s ^ r := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [mul_right_comm, hspow, mul_comm]

variable
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)

theorem principalZetaContinuation_eq_decompleted (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    principalZetaContinuation F hF s =
      (principalDiscriminant F : ℂ) ^ (-s / 2) *
        (Complex.Gammaℂ s)⁻¹ ^ principalComplexPlaces F *
          (principalHeckeData F hF).Lambda s := by
  have hr := principalComplexPlaces_pos F hF
  have key := zetaOrigin_key s hs0 (principalComplexPlaces F) hr
  rw [principalZetaContinuation, PrincipalHeckeData.zetaOriginFactor,
    (principalHeckeData F hF).Lambda_eq_div s hs0 hs1]
  have hshape :
      s ^ (principalComplexPlaces F - 1) *
          ((principalDiscriminant F : ℂ) ^ (-s / 2) *
            ((Complex.Gammaℂ (s + 1))⁻¹ / (2 * (Real.pi : ℂ))) ^ principalComplexPlaces F *
            (principalHeckeData F hF).E s / (s - 1)) =
        (principalDiscriminant F : ℂ) ^ (-s / 2) *
          (s ^ (principalComplexPlaces F - 1) *
            ((Complex.Gammaℂ (s + 1))⁻¹ / (2 * (Real.pi : ℂ))) ^ principalComplexPlaces F) *
          ((principalHeckeData F hF).E s / (s - 1)) := by ring
  rw [hshape, key]
  field_simp

theorem principalZetaContinuation_eq_dirichlet (s : ℂ) (hs : 1 < s.re) :
    principalZetaContinuation F hF s =
      ∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s) := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp only [Complex.zero_re] at hs; linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at hs; norm_num at hs
  rw [principalZetaContinuation_eq_decompleted F hF s hs0 hs1,
    (principalHeckeData F hF).Lambda_dirichlet s hs]
  have hD : (principalDiscriminant F : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (principalDiscriminant_pos F)
  have hG : Complex.Gammaℂ s ≠ 0 := gammaℂ_ne_zero_of_re_pos s (by linarith)
  have hDc : (principalDiscriminant F : ℂ) ^ (-s / 2) *
      (principalDiscriminant F : ℂ) ^ (s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hD, show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero]
  have hGc : (Complex.Gammaℂ s)⁻¹ ^ principalComplexPlaces F *
      Complex.Gammaℂ s ^ principalComplexPlaces F = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hG, one_pow]
  rw [show (principalDiscriminant F : ℂ) ^ (-s / 2) *
        (Complex.Gammaℂ s)⁻¹ ^ principalComplexPlaces F *
        ((principalDiscriminant F : ℂ) ^ (s / 2) * Complex.Gammaℂ s ^ principalComplexPlaces F *
          (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s))) =
      ((principalDiscriminant F : ℂ) ^ (-s / 2) * (principalDiscriminant F : ℂ) ^ (s / 2)) *
        ((Complex.Gammaℂ s)⁻¹ ^ principalComplexPlaces F * Complex.Gammaℂ s ^ principalComplexPlaces F) *
        (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) by ring,
    hDc, hGc]
  ring

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.LocalContinuationAndFunctionalEquations
section








noncomputable section
open scoped NumberField Classical ContDiff Topology
open Filter

namespace DedekindZetaZeroFree.LargeSieve

structure NonprincipalHeckeData (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (η : DedekindZetaZeroFree.RayClassCharacter F m) where
  Lambda : ℂ → ℂ
  LambdaBar : ℂ → ℂ
  W : ℂ
  Lambda_entire : Differentiable ℂ Lambda
  LambdaBar_entire : Differentiable ℂ LambdaBar
  W_norm : ‖W‖ = 1
  Lambda_hasSum : ∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
    (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
      Complex.Gammaℂ s ^ principalComplexPlaces F *
      (η I * (Ideal.absNorm I : ℂ) ^ (-s))) (Lambda s)
  LambdaBar_hasSum : ∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
    (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
      Complex.Gammaℂ s ^ principalComplexPlaces F *
      ((starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s))) (LambdaBar s)
  functional_equation : ∀ s : ℂ, Lambda s = W * LambdaBar (1 - s)
  Lambda_growth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
    ‖Lambda s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))

def nonprincipalL {F : Type} [Field F] [NumberField F]
    {m : Ideal (𝓞 F)} {η : DedekindZetaZeroFree.RayClassCharacter F m}
    (data : NonprincipalHeckeData F m η) (s : ℂ) : ℂ :=
  data.Lambda s *
    ((principalDiscriminant F * (Ideal.absNorm m : ℝ) : ℂ) ^ (-(s / 2))) *
      (Complex.Gammaℂ s)⁻¹ ^ principalComplexPlaces F

private lemma inverse_completion_entire (A : ℂ) (hA : A ≠ 0) :
    Differentiable ℂ (fun s : ℂ => A ^ (-(s / 2))) := by
  haveI : NeZero A := ⟨hA⟩
  exact (differentiable_const_cpow_of_neZero A).comp (by fun_prop)

private lemma decompleted_reflection (A : ℂ) (hA : A ≠ 0) (r : ℕ)
    (s z : ℂ) (hg : Complex.Gammaℂ (1 - s) ≠ 0) :
    A ^ (1 / 2 - s) * Complex.Gammaℂ (1 - s) ^ r *
      (Complex.Gammaℂ s)⁻¹ ^ r *
      (z * A ^ (-((1 - s) / 2)) * (Complex.Gammaℂ (1 - s))⁻¹ ^ r) =
    z * A ^ (-(s / 2)) * (Complex.Gammaℂ s)⁻¹ ^ r := by
  have hpow : A ^ (1 / 2 - s) * A ^ (-((1 - s) / 2)) = A ^ (-(s / 2)) := by
    rw [← Complex.cpow_add _ _ hA]
    congr 1
    ring
  have hgam : Complex.Gammaℂ (1 - s) ^ r * (Complex.Gammaℂ (1 - s))⁻¹ ^ r = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hg, one_pow]
  calc
    _ = z * (A ^ (1 / 2 - s) * A ^ (-((1 - s) / 2))) *
        (Complex.Gammaℂ (1 - s) ^ r * (Complex.Gammaℂ (1 - s))⁻¹ ^ r) *
        (Complex.Gammaℂ s)⁻¹ ^ r := by ring
    _ = _ := by rw [hpow, hgam]; ring

private lemma gamma_reflected_ne_zero (s : ℂ) (hs : s.re < 0) :
    Complex.Gammaℂ (1 - s) ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have hpos : 0 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) (Complex.Gamma_ne_zero_of_re_pos hpos)
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by simp [Real.pi_ne_zero]))

private lemma principal_originFactor_analytic {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) :
    AnalyticOnNhd ℂ data.zetaOriginFactor ({1}ᶜ : Set ℂ) := by
  intro s hs
  have hD : (principalDiscriminant F : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (principalDiscriminant_pos F)
  have hp : Differentiable ℂ (fun z : ℂ => (principalDiscriminant F : ℂ) ^ (-z / 2)) := by
    simpa only [neg_div] using inverse_completion_entire _ hD
  have hg : Differentiable ℂ (fun z : ℂ =>
      ((Complex.Gammaℂ (z + 1))⁻¹ / (2 * (Real.pi : ℂ))) ^ principalComplexPlaces F) :=
    ((Complex.differentiable_Gammaℂ_inv.comp (by fun_prop)).div_const _).pow _
  exact (((hp.mul hg).mul data.E_differentiable).analyticAt s).div
    (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)

theorem principalZetaContinuation_analyticOnNhd
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) :
    AnalyticOnNhd ℂ (principalZetaContinuation F hF) ({1}ᶜ : Set ℂ) := by
  intro s hs
  exact (analyticAt_id.pow _).mul
    (principal_originFactor_analytic (principalHeckeData F hF) s hs)

theorem principalZetaContinuation_eq
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    principalZetaContinuation F hF s =
      (principalHeckeData F hF).E s *
        (principalDiscriminant F : ℂ) ^ (-(s / 2)) *
        (Complex.Gammaℂ s)⁻¹ ^ principalComplexPlaces F / (s * (s - 1)) := by
  rw [principalZetaContinuation_eq_decompleted F hF s hs0 hs1,
    (principalHeckeData F hF).Lambda_eq_div s hs0 hs1]
  rw [show -(s / 2) = -s / 2 by ring]
  ring

theorem principalZetaZeroFactor_analyticAt
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) :
    AnalyticAt ℂ (principalHeckeData F hF).zetaOriginFactor 0 := by
  exact principal_originFactor_analytic (principalHeckeData F hF) 0 (by simp)

 def principal_residueNumerator {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) (s : ℂ) : ℂ :=
  s ^ (principalComplexPlaces F - 1) *
    (principalDiscriminant F : ℂ) ^ (-s / 2) *
    ((Complex.Gammaℂ (s + 1))⁻¹ / (2 * (Real.pi : ℂ))) ^ principalComplexPlaces F * data.E s

private lemma principal_residueNumerator_entire {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) : Differentiable ℂ (principal_residueNumerator data) := by
  have hD : (principalDiscriminant F : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (principalDiscriminant_pos F)
  have hp : Differentiable ℂ (fun z : ℂ => (principalDiscriminant F : ℂ) ^ (-z / 2)) := by
    simpa only [neg_div] using inverse_completion_entire _ hD
  have hg : Differentiable ℂ (fun z : ℂ =>
      ((Complex.Gammaℂ (z + 1))⁻¹ / (2 * (Real.pi : ℂ))) ^ principalComplexPlaces F) :=
    ((Complex.differentiable_Gammaℂ_inv.comp (by fun_prop)).div_const _).pow _
  exact ((((differentiable_id.pow _).mul hp).mul hg).mul data.E_differentiable)

private lemma principal_continuation_residueNumerator
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) (s : ℂ) :
    principalZetaContinuation F hF s =
      principal_residueNumerator (principalHeckeData F hF) s / (s - 1) := by
  dsimp [principalZetaContinuation, PrincipalHeckeData.zetaOriginFactor, principal_residueNumerator]
  ring

private lemma principal_residueNumerator_one
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) :
    principal_residueNumerator (principalHeckeData F hF) 1 =
      principalZetaResidueCoefficient F hF := by
  have hD := principalDiscriminant_pos F
  have hp : (principalDiscriminant F : ℂ) ^ (-(1 / 2 : ℂ)) =
      ((Real.sqrt (principalDiscriminant F) : ℂ))⁻¹ := by
    have h1 : (principalDiscriminant F : ℂ) ^ (1 / 2 : ℂ) =
        (Real.sqrt (principalDiscriminant F) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (le_of_lt hD) (1 / 2), Real.sqrt_eq_rpow]
    rw [Complex.cpow_neg, h1]
  have hg : (Complex.Gammaℂ (1 + 1))⁻¹ / (2 * (Real.pi : ℂ)) =
      (Complex.Gammaℂ 1)⁻¹ := by
    rw [Vendor.inverse_Gammaℂ_recurrence (1 : ℂ)]
    ring
  dsimp [principal_residueNumerator, principalZetaResidueCoefficient, principalPoleCoefficient]
  rw [one_pow, one_mul, neg_div, hp, hg, div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

theorem principalZetaContinuation_local_pole
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
      (fun s => principalZetaContinuation F hF s -
        principalZetaResidueCoefficient F hF / (s - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] R := by
  let H := principal_residueNumerator (principalHeckeData F hF)
  have hH : Differentiable ℂ H := principal_residueNumerator_entire _
  have hd : Differentiable ℂ (dslope H 1) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (by simp)).mpr hH.differentiableOn)
  refine ⟨dslope H 1, hd.analyticAt 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ 1 := hs
  rw [dslope_of_ne H hs1, slope_def_field,
    principal_continuation_residueNumerator F hF s]
  change H s / (s - 1) - principalZetaResidueCoefficient F hF / (s - 1) =
    (H s - H 1) / (s - 1)
  rw [show H 1 = principalZetaResidueCoefficient F hF from
    principal_residueNumerator_one F hF, sub_div]

theorem principalZetaContinuation_functional_equation
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (s : ℂ) (hs : s.re < 0) :
    principalZetaContinuation F hF s =
      (principalDiscriminant F : ℂ) ^ (1 / 2 - s) *
      Complex.Gammaℂ (1 - s) ^ principalComplexPlaces F *
      (Complex.Gammaℂ s)⁻¹ ^ principalComplexPlaces F *
      principalZetaContinuation F hF (1 - s) := by
  have hs0 : s ≠ 0 := by
    intro h; subst s; simp at hs
  have hs1 : s ≠ 1 := by
    intro h; subst s; norm_num at hs
  have ht0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have ht1 : 1 - s ≠ 1 := by
    intro h; apply hs0; linear_combination -h
  rw [principalZetaContinuation_eq_decompleted F hF s hs0 hs1,
    principalZetaContinuation_eq_decompleted F hF (1 - s) ht0 ht1,
    (principalHeckeData F hF).Lambda_functional_equation s hs0 hs1]
  have hD : (principalDiscriminant F : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (principalDiscriminant_pos F)
  have h := decompleted_reflection _ hD (principalComplexPlaces F) s
    ((principalHeckeData F hF).Lambda (1 - s)) (gamma_reflected_ne_zero s hs)
  simp only [← neg_div] at h
  calc
    _ = (principalHeckeData F hF).Lambda (1 - s) *
        (principalDiscriminant F : ℂ) ^ (-s / 2) *
        (Complex.Gammaℂ s)⁻¹ ^ principalComplexPlaces F := by ring
    _ = _ := by rw [← h]; ring

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.DyadicInitialPowerSums
section






namespace DedekindZetaZeroFree.LargeSieve.Vendor

open scoped NumberField Classical

private lemma div_rpow_neg (X q p : ℝ) (hX : 0 < X) (hq : 0 < q) :
    (X / q) ^ (-p) = X ^ (-p) * q ^ p := by
  rw [Real.div_rpow hX.le hq.le, Real.rpow_neg hq.le, div_inv_eq_mul]

private lemma dyadic_pointwise (x X p : ℝ) (hx1 : 1 ≤ x) (hxX : x ≤ X) (hX1 : 1 ≤ X)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (N : ℕ) (hN : X < 2 ^ N) :
    x ^ (-p) ≤ 2 ^ p * X ^ (-p) *
      ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ ((k : ℝ) * p) *
        (if x ≤ X / 2 ^ k then (1 : ℝ) else 0) := by
  have hXpos : 0 < X := by linarith
  have hxpos : 0 < x := by linarith
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hex : ∃ k : ℕ, X / 2 ^ k < x := by
    refine ⟨N, ?_⟩
    have : X / 2 ^ N < 1 := by rw [div_lt_one h2N]; exact hN
    linarith
  obtain ⟨K, hKspec, hKmin, hKle⟩ :
      ∃ K, X / 2 ^ K < x ∧ (∀ k < K, x ≤ X / 2 ^ k) ∧ K ≤ N :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => le_of_not_gt (Nat.find_min hex hk), by
      apply Nat.find_min' hex
      have : X / 2 ^ N < 1 := by rw [div_lt_one h2N]; exact hN
      linarith⟩
  have hKpos : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hKspec; simp at hKspec; linarith
    · exact h
  have hxY : x ≤ X / 2 ^ (K - 1) := hKmin (K - 1) (by omega)
  have hstep1 : x ^ (-p) ≤ (X / 2 ^ K) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hKspec.le (by linarith)
  have hterm : (X / 2 ^ K) ^ (-p) = 2 ^ p * X ^ (-p) * (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) * p) := by
    rw [div_rpow_neg X ((2:ℝ)^K) p hXpos (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) K p]
    have hexp : (K : ℝ) * p = p + ((K - 1 : ℕ) : ℝ) * p := by
      have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hKpos]; norm_num
      rw [hcast]; ring
    rw [hexp, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    ring
  have hmem : K - 1 ∈ Finset.range (N + 1) := by
    rw [Finset.mem_range]; omega
  have hnonneg : ∀ k ∈ Finset.range (N + 1),
      0 ≤ (2 : ℝ) ^ ((k : ℝ) * p) * (if x ≤ X / 2 ^ k then (1 : ℝ) else 0) := by
    intro k hk
    have : 0 ≤ (2:ℝ) ^ ((k:ℝ) * p) := Real.rpow_nonneg (by norm_num) _
    split <;> positivity
  have hsum : (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) * p) ≤
      ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ ((k : ℝ) * p) *
        (if x ≤ X / 2 ^ k then (1 : ℝ) else 0) := by
    have h := Finset.single_le_sum hnonneg hmem
    rw [if_pos hxY, mul_one] at h
    exact h
  calc x ^ (-p) ≤ (X / 2 ^ K) ^ (-p) := hstep1
    _ = 2 ^ p * X ^ (-p) * (2 : ℝ) ^ (((K - 1 : ℕ) : ℝ) * p) := hterm
    _ ≤ 2 ^ p * X ^ (-p) *
        ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ ((k : ℝ) * p) *
          (if x ≤ X / 2 ^ k then (1 : ℝ) else 0) := by
        apply mul_le_mul_of_nonneg_left hsum
        positivity

private lemma dyadic_term (X p : ℝ) (k : ℕ) :
    (2:ℝ)^((k:ℝ)*p) * (X / 2^k) = X * ((2:ℝ)^(p-1))^k := by
  have h1 : (2:ℝ)^k = (2:ℝ)^(k:ℝ) := by rw [Real.rpow_natCast]
  rw [h1]
  rw [show (2:ℝ)^((k:ℝ)*p) * (X / (2:ℝ)^(k:ℝ))
        = X * ((2:ℝ)^((k:ℝ)*p) / (2:ℝ)^(k:ℝ)) by ring]
  rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  rw [show (k:ℝ)*p - (k:ℝ) = (p-1)*(k:ℝ) by ring]
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

theorem inversePower_initial_sum_le
    {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i)
    (C : ℝ) (hC : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → ∀ s : Finset ι,
      (∀ i ∈ s, w i ≤ Y) → (s.card : ℝ) ≤ C * Y)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (X : ℝ) (hX : 1 ≤ X) (s : Finset ι) (hs : ∀ i ∈ s, w i ≤ X) :
    ∑ i ∈ s, (w i) ^ (-p) ≤
      ((2 : ℝ) ^ p * C / (1 - (2 : ℝ) ^ (p - 1))) * X ^ (1 - p) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, X < 2 ^ N := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, X < n := exists_nat_gt X
    have h2n : (n:ℝ) < (2:ℝ)^n := by
      exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
    exact ⟨n, lt_trans hn h2n⟩
  have hXpos : 0 < X := by linarith
  have hr1 : (2:ℝ)^(p-1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (by linarith : p - 1 < 0)
  have hrpos : 0 < 1 - (2:ℝ)^(p-1) := by linarith
  have hpt : ∀ i ∈ s, (w i) ^ (-p) ≤ 2 ^ p * X ^ (-p) *
      ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ ((k : ℝ) * p) *
        (if w i ≤ X / 2 ^ k then (1 : ℝ) else 0) :=
    fun i hi => dyadic_pointwise (w i) X p (hw i) (hs i hi) hX hp0 hp1 N hN
  have hcard : ∀ k ∈ Finset.range (N+1),
      ((s.filter (fun i => w i ≤ X / 2 ^ k)).card : ℝ) ≤ C * (X / 2 ^ k) := by
    intro k hk
    by_cases hY : 1 ≤ X / 2 ^ k
    · exact hcount (X / 2 ^ k) hY (s.filter _) (fun i hi => (Finset.mem_filter.mp hi).2)
    · have hempty : s.filter (fun i => w i ≤ X / 2 ^ k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi
        have h2 : 1 ≤ w i := hw i
        have hYlt : X / 2 ^ k < 1 := not_le.mp hY
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have h0 : 0 ≤ X / 2 ^ k := by positivity
      nlinarith [hC]
  have hgeom : ∑ k ∈ Finset.range (N+1), ((2:ℝ)^(p-1))^k ≤ (1 - (2:ℝ)^(p-1))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hrpos, mul_comm, mul_neg_geom_sum]
    have : 0 ≤ ((2:ℝ)^(p-1))^(N+1) := by positivity
    linarith
  have hX1p : X^(1-p) = X^(-p) * X := by
    rw [show (1:ℝ) - p = -p + 1 by ring, Real.rpow_add hXpos, Real.rpow_one]
  have hsum_eq : ∑ k ∈ Finset.range (N+1), (2:ℝ)^((k:ℝ)*p) * (C * (X/2^k))
      = C * X * ∑ k ∈ Finset.range (N+1), ((2:ℝ)^(p-1))^k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (2:ℝ)^((k:ℝ)*p) * (C * (X/2^k))
          = C * ((2:ℝ)^((k:ℝ)*p) * (X/2^k)) by ring, dyadic_term X p k]
    ring
  have hfinal : 2^p * X^(-p) * (C*X) * (1 - (2:ℝ)^(p-1))⁻¹
      = ((2:ℝ)^p * C / (1 - (2:ℝ)^(p-1))) * X^(1-p) := by
    rw [show 2^p * X^(-p) * (C*X) * (1 - (2:ℝ)^(p-1))⁻¹
          = 2^p * C * (X^(-p) * X) * (1 - (2:ℝ)^(p-1))⁻¹ by ring,
        ← hX1p, inv_eq_one_div]
    ring
  calc
    ∑ i ∈ s, (w i) ^ (-p)
      ≤ ∑ i ∈ s, 2 ^ p * X ^ (-p) * (∑ k ∈ Finset.range (N+1), (2:ℝ)^((k:ℝ)*p) * (if w i ≤ X/2^k then (1:ℝ) else 0)) := Finset.sum_le_sum hpt
    _ = 2 ^ p * X ^ (-p) * ∑ i ∈ s, ∑ k ∈ Finset.range (N+1), (2:ℝ)^((k:ℝ)*p) * (if w i ≤ X/2^k then (1:ℝ) else 0) := by
        rw [Finset.mul_sum]
    _ = 2 ^ p * X ^ (-p) * ∑ k ∈ Finset.range (N+1), ∑ i ∈ s, (2:ℝ)^((k:ℝ)*p) * (if w i ≤ X/2^k then (1:ℝ) else 0) := by
        rw [Finset.sum_comm]
    _ = 2 ^ p * X ^ (-p) * ∑ k ∈ Finset.range (N+1), (2:ℝ)^((k:ℝ)*p) * ∑ i ∈ s, (if w i ≤ X/2^k then (1:ℝ) else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mul_sum]
    _ = 2 ^ p * X ^ (-p) * ∑ k ∈ Finset.range (N+1), (2:ℝ)^((k:ℝ)*p) * ((s.filter (fun i => w i ≤ X/2^k)).card : ℝ) := by
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.sum_boole]
    _ ≤ 2 ^ p * X ^ (-p) * ∑ k ∈ Finset.range (N+1), (2:ℝ)^((k:ℝ)*p) * (C * (X/2^k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left (hcard k hk)
        exact Real.rpow_nonneg (by norm_num) _
    _ = 2 ^ p * X ^ (-p) * (C * X) * ∑ k ∈ Finset.range (N+1), ((2:ℝ)^(p-1))^k := by
        rw [hsum_eq]; ring
    _ ≤ 2 ^ p * X ^ (-p) * (C*X) * (1 - (2:ℝ)^(p-1))⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = ((2:ℝ)^p * C / (1 - (2:ℝ)^(p-1))) * X^(1-p) := hfinal

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.Analysis.DyadicTailPowerSums
section






namespace DedekindZetaZeroFree.LargeSieve.Vendor

open scoped NumberField Classical

private theorem tail_shell_sum_le
    {ι : Type*} (w : ι → ℝ) (C : ℝ)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → ∀ s : Finset ι,
      (∀ i ∈ s, w i ≤ Y) → (s.card : ℝ) ≤ C * Y)
    (p : ℝ) (hp : 1 < p) (A : ℝ) (hA : 1 ≤ A)
    (s : Finset ι) (hlo : ∀ i ∈ s, A < w i)
    (hup : ∀ i ∈ s, w i ≤ 2 * A) :
    ∑ i ∈ s, (w i) ^ (-p) ≤ 2 * C * A ^ (1 - p) := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hc := hcount (2 * A) (by linarith) s hup
  calc
    ∑ i ∈ s, (w i) ^ (-p) ≤ ∑ _i ∈ s, A ^ (-p) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Real.rpow_le_rpow_of_nonpos hA0 (hlo i hi).le (by linarith)
    _ = (s.card : ℝ) * A ^ (-p) := by simp
    _ ≤ (C * (2 * A)) * A ^ (-p) :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hA0.le _)
    _ = 2 * C * A ^ (1 - p) := by
      rw [show 1 - p = 1 + (-p) by ring, Real.rpow_add hA0, Real.rpow_one]
      ring

private theorem tail_scale_rpow (X p : ℝ) (hX : 0 < X) (n : ℕ) :
    ((2 : ℝ) ^ n * X) ^ (1 - p) = X ^ (1 - p) * ((2 : ℝ) ^ (1 - p)) ^ n := by
  rw [Real.mul_rpow (by positivity) hX.le]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_comm (n : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  ring

private theorem tail_partial_sum_le
    {ι : Type*} (w : ι → ℝ) (C : ℝ)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → ∀ s : Finset ι,
      (∀ i ∈ s, w i ≤ Y) → (s.card : ℝ) ≤ C * Y)
    (p : ℝ) (hp : 1 < p) (X : ℝ) (hX : 1 ≤ X) (n : ℕ) :
    ∀ s : Finset ι, (∀ i ∈ s, X < w i) → (∀ i ∈ s, w i ≤ (2 : ℝ) ^ n * X) →
      ∑ i ∈ s, (w i) ^ (-p) ≤
        (2 * C * X ^ (1 - p)) * ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (1 - p)) ^ k := by
  classical
  induction n with
  | zero =>
      intro s hs hu
      have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro i hi
        have := hu i hi
        simp only [pow_zero, one_mul] at this
        exact (not_le_of_gt (hs i hi)) this)
      simp [he]
  | succ n ih =>
      intro s hs hu
      let t := s.filter (fun i => w i ≤ (2 : ℝ) ^ n * X)
      let u := s.filter (fun i => ¬w i ≤ (2 : ℝ) ^ n * X)
      have ht : ∑ i ∈ t, (w i) ^ (-p) ≤
          (2 * C * X ^ (1 - p)) * ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (1 - p)) ^ k := by
        apply ih t
        · intro i hi
          exact hs i (Finset.mem_filter.mp hi).1
        · intro i hi
          exact (Finset.mem_filter.mp hi).2
      have hA : 1 ≤ (2 : ℝ) ^ n * X := by
        have hn : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      have hu' : ∑ i ∈ u, (w i) ^ (-p) ≤
          2 * C * ((2 : ℝ) ^ n * X) ^ (1 - p) := by
        apply tail_shell_sum_le w C hcount p hp _ hA u
        · intro i hi
          exact lt_of_not_ge (Finset.mem_filter.mp hi).2
        · intro i hi
          have := hu i (Finset.mem_filter.mp hi).1
          simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using this
      have hsplit : ∑ i ∈ s, (w i) ^ (-p) =
          (∑ i ∈ t, (w i) ^ (-p)) + ∑ i ∈ u, (w i) ^ (-p) :=
        (Finset.sum_filter_add_sum_filter_not s (fun i => w i ≤ (2 : ℝ) ^ n * X) _).symm
      rw [tail_scale_rpow X p (by linarith) n] at hu'
      rw [hsplit, Finset.sum_range_succ, mul_add]
      exact add_le_add ht (by simpa [mul_assoc] using hu')

theorem inversePower_tail_sum_le
    {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i)
    (C : ℝ) (hC : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → ∀ s : Finset ι,
      (∀ i ∈ s, w i ≤ Y) → (s.card : ℝ) ≤ C * Y)
    (p : ℝ) (hp : 1 < p) (X : ℝ) (hX : 1 ≤ X)
    (s : Finset ι) (hs : ∀ i ∈ s, X < w i) :
    ∑ i ∈ s, (w i) ^ (-p) ≤
      (2 * C / (1 - (2 : ℝ) ^ (1 - p))) * X ^ (1 - p) := by
  classical
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∑ i ∈ s, w i) / X)
    (by norm_num : (1 : ℝ) < 2)
  have hu : ∀ i ∈ s, w i ≤ (2 : ℝ) ^ n * X := by
    intro i hi
    calc
      w i ≤ ∑ j ∈ s, w j :=
        Finset.single_le_sum (fun j _ => by linarith [hw j]) hi
      _ ≤ (2 : ℝ) ^ n * X := ((div_lt_iff₀ hX0).mp hn).le
  have hr0 : 0 ≤ (2 : ℝ) ^ (1 - p) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ (1 - p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg : ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (1 - p)) ^ k ≤
      1 / (1 - (2 : ℝ) ^ (1 - p)) := by
    apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
    rw [geom_sum_mul_neg]
    have := pow_nonneg hr0 n
    linarith
  calc
    ∑ i ∈ s, (w i) ^ (-p) ≤
        (2 * C * X ^ (1 - p)) * ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (1 - p)) ^ k :=
      tail_partial_sum_le w C hcount p hp X hX n s hs hu
    _ ≤ (2 * C * X ^ (1 - p)) * (1 / (1 - (2 : ℝ) ^ (1 - p))) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (2 * C / (1 - (2 : ℝ) ^ (1 - p))) * X ^ (1 - p) := by
      ring

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.InverseNormPowerSums
section








namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

private lemma one_le_absNorm_coe {F : Type*} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
  have h0 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)

noncomputable def idealW (F : Type*) [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  max 1 (Ideal.absNorm I : ℝ)

private lemma one_le_idealW {F : Type*} [Field F] [NumberField F] (I : Ideal (𝓞 F)) :
    1 ≤ idealW F I := le_max_left _ _

private lemma absNorm_le_idealW {F : Type*} [Field F] [NumberField F] (I : Ideal (𝓞 F)) :
    (Ideal.absNorm I : ℝ) ≤ idealW F I := le_max_right _ _

private lemma idealW_eq {F : Type*} [Field F] [NumberField F] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    idealW F I = (Ideal.absNorm I : ℝ) := max_eq_right (one_le_absNorm_coe hI)

private lemma idealW_lt_imp {F : Type*} [Field F] [NumberField F] {X : ℝ} (hX : 1 ≤ X)
    {I : Ideal (𝓞 F)} (h : X < idealW F I) :
    I ≠ ⊥ ∧ X < (Ideal.absNorm I : ℝ) ∧ idealW F I = (Ideal.absNorm I : ℝ) := by
  have hgt : 1 < idealW F I := lt_of_le_of_lt hX h
  have ha : (1 : ℝ) < (Ideal.absNorm I : ℝ) := by
    by_contra hle
    push Not at hle
    rw [show idealW F I = 1 from max_eq_left hle] at hgt
    exact absurd hgt (lt_irrefl 1)
  have hw : idealW F I = (Ideal.absNorm I : ℝ) := max_eq_right (le_of_lt ha)
  have hne : I ≠ ⊥ := by
    intro hb
    rw [hb, Ideal.absNorm_bot] at ha
    norm_num at ha
  exact ⟨hne, by rw [hw] at h; exact h, hw⟩

private lemma ite_absNorm_eq_ite_idealW {F : Type*} [Field F] [NumberField F] (p X : ℝ)
    (hX : 1 ≤ X) (I : Ideal (𝓞 F)) :
    (if I ≠ ⊥ ∧ X < (Ideal.absNorm I : ℝ) then (Ideal.absNorm I : ℝ) ^ (-p) else 0)
      = (if X < idealW F I then idealW F I ^ (-p) else 0) := by
  by_cases h : X < idealW F I
  · obtain ⟨hne, hlt, hw⟩ := idealW_lt_imp hX h
    rw [if_pos h, if_pos ⟨hne, hlt⟩, hw]
  · rw [if_neg h]
    exact if_neg (fun hc => h (by rw [idealW_eq hc.1]; exact hc.2))

private lemma ite_absNorm_le_ite_idealW {F : Type*} [Field F] [NumberField F] (p X : ℝ)
    (hX : 1 ≤ X) (P : Ideal (𝓞 F) → Prop) (I : Ideal (𝓞 F)) :
    (if I ≠ ⊥ ∧ P I ∧ X < (Ideal.absNorm I : ℝ) then (Ideal.absNorm I : ℝ) ^ (-p) else 0)
      ≤ (if X < idealW F I then idealW F I ^ (-p) else 0) := by
  by_cases h : X < idealW F I
  · obtain ⟨hne, hlt, hw⟩ := idealW_lt_imp hX h
    rw [if_pos h, hw]
    split_ifs with hc
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · rw [if_neg h]
    rw [if_neg (fun hc => h (by rw [idealW_eq hc.1]; exact hc.2.2))]

private lemma exists_count_bound_idealW {F : Type*} [Field F] [NumberField F] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ s : Finset (Ideal (𝓞 F)),
      (∀ I ∈ s, idealW F I ≤ Y) → (s.card : ℝ) ≤ C * Y := by
  obtain ⟨C, hC, -, hfin⟩ := exists_ideal_count_bound_finset F
  exact ⟨C, hC, fun Y hY s hs => hfin Y hY s fun I hI => le_trans (absNorm_le_idealW I) (hs I hI)⟩

private lemma tail_finset_sum_le {F : Type*} [Field F] [NumberField F] (p : ℝ) (hp : 1 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X → ∀ u : Finset (Ideal (𝓞 F)),
      ∑ I ∈ u, (if X < idealW F I then idealW F I ^ (-p) else 0) ≤ B * X ^ (1 - p) := by
  obtain ⟨C, hC1, hcount⟩ := exists_count_bound_idealW (F := F)
  have hC : 0 ≤ C := le_trans zero_le_one hC1
  have hden : 0 < 1 - (2 : ℝ) ^ (1 - p) := by
    have h2 : (2 : ℝ) ^ (1 - p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  refine ⟨2 * C / (1 - (2 : ℝ) ^ (1 - p)), div_nonneg (by linarith) (le_of_lt hden), ?_⟩
  intro X hX u
  have h := Vendor.inversePower_tail_sum_le (w := idealW F) (fun I => one_le_idealW I) C hC hcount
    p hp X hX (u.filter (fun I => X < idealW F I)) (fun I hI => (Finset.mem_filter.mp hI).2)
  rwa [Finset.sum_filter] at h

theorem summable_ideal_inverse_power (F : Type*) [Field F] [NumberField F]
    (p : ℝ) (hp : 1 < p) :
    Summable (fun I : Ideal (𝓞 F) =>
      if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-p)) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  obtain ⟨C, hC1, hcount⟩ := exists_count_bound_idealW (F := F)
  obtain ⟨B, hB0, hB⟩ := tail_finset_sum_le (F := F) p hp

  have hzero : (fun I : Ideal (𝓞 F) => if I = ⊥ then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-p))
      = fun I => (Ideal.absNorm I : ℝ) ^ (-p) := by
    funext I
    by_cases h : I = ⊥
    · rw [if_pos h, h, Ideal.absNorm_bot, Nat.cast_zero,
        Real.zero_rpow (neg_ne_zero.mpr (ne_of_gt hp0))]
    · rw [if_neg h]
  rw [hzero]

  have hsplit : (fun I : Ideal (𝓞 F) => (Ideal.absNorm I : ℝ) ^ (-p))
      = (fun I => if idealW F I ≤ 1 then (Ideal.absNorm I : ℝ) ^ (-p) else 0)
        + (fun I => if 1 < idealW F I then (Ideal.absNorm I : ℝ) ^ (-p) else 0) := by
    funext I
    by_cases hI : idealW F I ≤ 1
    · have h2 : ¬ 1 < idealW F I := not_lt.mpr hI
      simp only [Pi.add_apply, if_pos hI, if_neg h2, add_zero]
    · have h2 : 1 < idealW F I := lt_of_not_ge hI
      simp only [Pi.add_apply, if_neg hI, if_pos h2, zero_add]
  rw [hsplit]
  have hterm : ∀ I : Ideal (𝓞 F), (Ideal.absNorm I : ℝ) ^ (-p) ≤ 1 := by
    intro I
    rcases Nat.eq_zero_or_pos (Ideal.absNorm I) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr (ne_of_gt hp0))]
      norm_num
    · have h1 : (1 : ℕ) ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.mpr (ne_of_gt hpos)
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h1) (by linarith)
  refine Summable.add ?hg1 ?hg2
  ·
    have hnonneg : 0 ≤ (fun I => if idealW F I ≤ 1 then (Ideal.absNorm I : ℝ) ^ (-p) else 0) := by
      intro I
      change (0 : ℝ) ≤ (if idealW F I ≤ 1 then (Ideal.absNorm I : ℝ) ^ (-p) else 0)
      split_ifs with h
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · exact le_rfl
    have hbound : ∀ u : Finset (Ideal (𝓞 F)),
        ∑ I ∈ u, (if idealW F I ≤ 1 then (Ideal.absNorm I : ℝ) ^ (-p) else 0) ≤ C := by
      intro u
      rw [← Finset.sum_filter (s := u) (p := fun I => idealW F I ≤ 1)
        (f := fun I => (Ideal.absNorm I : ℝ) ^ (-p))]
      have hcard : ((u.filter (fun I => idealW F I ≤ 1)).card : ℝ) ≤ C := by
        simpa using hcount 1 le_rfl (u.filter (fun I => idealW F I ≤ 1))
          (fun I hI => (Finset.mem_filter.mp hI).2)
      calc ∑ I ∈ u.filter (fun I => idealW F I ≤ 1), (Ideal.absNorm I : ℝ) ^ (-p)
          ≤ ∑ I ∈ u.filter (fun I => idealW F I ≤ 1), (1 : ℝ) :=
            Finset.sum_le_sum (fun I _ => hterm I)
        _ = ((u.filter (fun I => idealW F I ≤ 1)).card : ℝ) := by simp
        _ ≤ C := hcard
    exact summable_of_sum_le hnonneg hbound
  ·
    have hnonneg : 0 ≤ (fun I => if 1 < idealW F I then (Ideal.absNorm I : ℝ) ^ (-p) else 0) := by
      intro I
      change (0 : ℝ) ≤ (if 1 < idealW F I then (Ideal.absNorm I : ℝ) ^ (-p) else 0)
      split_ifs with h
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · exact le_rfl
    have hbound : ∀ u : Finset (Ideal (𝓞 F)),
        ∑ I ∈ u, (if 1 < idealW F I then (Ideal.absNorm I : ℝ) ^ (-p) else 0) ≤ B := by
      intro u
      have hcongr : ∑ I ∈ u, (if 1 < idealW F I then (Ideal.absNorm I : ℝ) ^ (-p) else 0)
          = ∑ I ∈ u, (if 1 < idealW F I then idealW F I ^ (-p) else 0) := by
        refine Finset.sum_congr rfl (fun I _ => ?_)
        by_cases hI : 1 < idealW F I
        · rw [if_pos hI, if_pos hI, idealW_eq (idealW_lt_imp le_rfl hI).1]
        · rw [if_neg hI, if_neg hI]
      rw [hcongr]
      simpa using hB 1 le_rfl u
    exact summable_of_sum_le hnonneg hbound

theorem exists_ideal_inverse_power_tail_bound (F : Type*) [Field F] [NumberField F]
    (p : ℝ) (hp : 1 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X →
      (∑' I : Ideal (𝓞 F),
        if I ≠ ⊥ ∧ X < (Ideal.absNorm I : ℝ)
        then (Ideal.absNorm I : ℝ) ^ (-p) else 0) ≤ B * X ^ (1 - p) := by
  obtain ⟨B, hB0, hB⟩ := tail_finset_sum_le (F := F) p hp
  refine ⟨B, hB0, fun X hX => ?_⟩
  refine Real.tsum_le_of_sum_le ?_ (fun u => ?_)
  · intro I
    change (0 : ℝ) ≤ (if I ≠ ⊥ ∧ X < (Ideal.absNorm I : ℝ)
      then (Ideal.absNorm I : ℝ) ^ (-p) else 0)
    split_ifs with h
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · exact le_rfl
  · refine le_trans (Finset.sum_le_sum (fun I _ => ?_)) (hB X hX u)
    exact le_of_eq (ite_absNorm_eq_ite_idealW p X hX I)

theorem exists_ideal_inverse_power_initial_bound (F : Type*) [Field F] [NumberField F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℝ, 1 ≤ X →
      (∑ I ∈ (boundedNormIdeals F X).filter (fun I => I ≠ ⊥),
        (Ideal.absNorm I : ℝ) ^ (-p)) ≤ B * X ^ (1 - p) := by
  obtain ⟨C, hC1, hcount⟩ := exists_count_bound_idealW (F := F)
  have hC : 0 ≤ C := le_trans zero_le_one hC1
  have hden : 0 < 1 - (2 : ℝ) ^ (p - 1) := by
    have h2 : (2 : ℝ) ^ (p - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  refine ⟨(2 : ℝ) ^ p * C / (1 - (2 : ℝ) ^ (p - 1)),
    div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) p) hC) (le_of_lt hden), fun X hX => ?_⟩
  have hs : ∀ I ∈ (boundedNormIdeals F X).filter (fun I => I ≠ ⊥), idealW F I ≤ X := by
    intro I hI
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hI
    rw [idealW_eq h2]
    exact mem_boundedNormIdeals.mp h1
  have h := Vendor.inversePower_initial_sum_le (w := idealW F) (fun I => one_le_idealW I) C hC hcount
    p hp0 hp1 X hX ((boundedNormIdeals F X).filter (fun I => I ≠ ⊥)) hs
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl (fun I hI => ?_)
  rw [idealW_eq (Finset.mem_filter.mp hI).2]

theorem exists_filtered_ideal_inverse_power_tail_bound
    (F : Type*) [Field F] [NumberField F] (p : ℝ) (hp : 1 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (X : ℝ) (P : Ideal (𝓞 F) → Prop), 1 ≤ X →
      (∑' I : Ideal (𝓞 F),
        if I ≠ ⊥ ∧ P I ∧ X < (Ideal.absNorm I : ℝ)
        then (Ideal.absNorm I : ℝ) ^ (-p) else 0) ≤ B * X ^ (1 - p) := by
  obtain ⟨B, hB0, hB⟩ := tail_finset_sum_le (F := F) p hp
  refine ⟨B, hB0, fun X P hX => ?_⟩
  refine Real.tsum_le_of_sum_le ?_ (fun u => ?_)
  · intro I
    change (0 : ℝ) ≤ (if I ≠ ⊥ ∧ P I ∧ X < (Ideal.absNorm I : ℝ)
      then (Ideal.absNorm I : ℝ) ^ (-p) else 0)
    split_ifs with h
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · exact le_rfl
  · refine le_trans (Finset.sum_le_sum (fun I _ => ite_absNorm_le_ite_idealW p X hX P I))
      (hB X hX u)

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.IdealCoefficientMellinSummation
section








noncomputable section
open MeasureTheory
open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

variable {F : Type*} [Field F] [NumberField F]

def idealCoefficientLSeries (a : Ideal (𝓞 F) → ℂ) (s : ℂ) : ℂ :=
  ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
    a I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)

def idealMellinWeight (a : Ideal (𝓞 F) → ℂ) (h : ℝ → ℂ) (X : ℝ)
    (I : Ideal (𝓞 F)) : ℂ :=
  if I = ⊥ then 0 else a I * h ((Ideal.absNorm I : ℝ) / X)

theorem idealMellinWeight_hasFiniteSupport (a : Ideal (𝓞 F) → ℂ)
    {h : ℝ → ℂ} (hcompact : HasCompactSupport h) {X : ℝ} (hX : 0 < X) :
    Function.HasFiniteSupport (idealMellinWeight a h X) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, Function.support h ⊆ Set.Icc (-R) R := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1
      (hcompact.isBounded.subset (subset_tsupport h))
    refine ⟨R, fun x hx => ?_⟩
    have hx' : |x| ≤ R := by
      simpa [Real.dist_eq] using hR hx
    exact ⟨neg_le_of_abs_le hx', le_of_abs_le hx'⟩
  refine Set.Finite.subset (finite_ideals_absNorm_le F (R * X)) fun I hI => ?_
  simp only [Function.mem_support, Set.mem_setOf_eq] at hI ⊢
  rw [idealMellinWeight] at hI
  split_ifs at hI with hbot
  · exact absurd rfl hI
  have hne : h ((Ideal.absNorm I : ℝ) / X) ≠ 0 := fun hc => hI (by rw [hc, mul_zero])
  have hmem := hR (by simpa [Function.mem_support] using hne)
  have hle : (Ideal.absNorm I : ℝ) / X ≤ R := hmem.2
  rw [div_le_iff₀ hX] at hle
  exact hle

theorem idealCoefficientLSeries_summable (a : Ideal (𝓞 F) → ℂ)
    (ha0 : a ⊥ = 0) (ha : ∀ I, ‖a I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)‖) ∧
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      a I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) := by
  have hbase : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      (Ideal.absNorm I.val : ℝ) ^ (-s.re)) :=
    ((summable_ideal_inverse_power F s.re hs).subtype (fun I : Ideal (𝓞 F) => I ≠ ⊥)).congr
      fun I => by simp [I.property]
  have hbound : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      ‖a I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)‖ ≤
        (Ideal.absNorm I.val : ℝ) ^ (-s.re) := by
    intro I
    have hpos : 0 < (Ideal.absNorm I.val : ℝ) := by
      have hne : Ideal.absNorm I.val ≠ 0 := by
        simpa [Ideal.absNorm_eq_zero_iff] using I.property
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hnorm : ‖(Ideal.absNorm I.val : ℂ) ^ (-s)‖ =
        (Ideal.absNorm I.val : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast]
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos (-s)
    rw [norm_mul, hnorm]
    calc ‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-s.re)
        ≤ 1 * (Ideal.absNorm I.val : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (ha I.val) (Real.rpow_nonneg hpos.le _)
      _ = (Ideal.absNorm I.val : ℝ) ^ (-s.re) := one_mul _
  have hnorm : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hbase
  exact ⟨hnorm, hnorm.of_norm⟩

private theorem countable_ideal (F : Type*) [Field F] [NumberField F] :
    Countable (Ideal (𝓞 F)) := by
  have h : (Set.univ : Set (Ideal (𝓞 F))) =
      ⋃ n : ℕ, {I | (Ideal.absNorm I : ℝ) ≤ (n : ℝ)} := by
    ext I
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    exact ⟨Ideal.absNorm I, by push_cast; exact le_refl _⟩
  rw [← Set.countable_univ_iff, h]
  exact Set.countable_iUnion fun n => (finite_ideals_absNorm_le F (n : ℝ)).countable

private theorem norm_absNorm_cpow {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (w : ℂ) :
    ‖(Ideal.absNorm I : ℂ) ^ w‖ = (Ideal.absNorm I : ℝ) ^ w.re := by
  have hpos : 0 < (Ideal.absNorm I : ℝ) := by
    have hne : Ideal.absNorm I ≠ 0 := by
      simpa [Ideal.absNorm_eq_zero_iff] using hI
    exact_mod_cast Nat.pos_of_ne_zero hne
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]

theorem idealMellin_verticalIntegrable (a : Ideal (𝓞 F) → ℂ)
    (ha0 : a ⊥ = 0) (ha : ∀ I, ‖a I‖ ≤ 1)
    {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    {X σ : ℝ} (hX : 0 < X) (hσ : 1 < σ) :
    Complex.VerticalIntegrable
      (fun s => mellin h s * (X : ℂ) ^ s * idealCoefficientLSeries a s) σ := by
  haveI : Countable (Ideal (𝓞 F)) := countable_ideal F
  set CL : ℝ := (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
    ‖a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ : ℂ))‖) with hCL
  have hCLsum : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ : ℂ))‖) :=
    (idealCoefficientLSeries_summable a ha0 ha hσ).1
  have hCLnn : 0 ≤ CL := by
    rw [hCL]; exact tsum_nonneg fun _ => norm_nonneg _

  have hLcont : Continuous (fun t : ℝ => idealCoefficientLSeries a (σ + t * Complex.I)) := by
    refine continuous_tsum (f := fun (I : {I : Ideal (𝓞 F) // I ≠ ⊥}) (t : ℝ) =>
        a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I))) ?_ hCLsum ?_
    · intro I
      have hne : (Ideal.absNorm I.val : ℂ) ≠ 0 := by
        have : Ideal.absNorm I.val ≠ 0 := by
          simpa [Ideal.absNorm_eq_zero_iff] using I.property
        exact_mod_cast this
      have harg : Continuous fun t : ℝ => -(σ + t * Complex.I) := by fun_prop
      exact (harg.const_cpow (Or.inl hne)).const_mul (a I.val)
    · intro I t
      have h1 : ‖(Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I))‖ =
          (Ideal.absNorm I.val : ℝ) ^ (-σ) := by
        rw [norm_absNorm_cpow I.property]
        simp
      have h2 : ‖(Ideal.absNorm I.val : ℂ) ^ (-(σ : ℂ))‖ =
          (Ideal.absNorm I.val : ℝ) ^ (-σ) := by
        rw [norm_absNorm_cpow I.property]
        simp
      rw [norm_mul, h1]
      rw [norm_mul, h2]
  have hint : Integrable (fun t : ℝ => mellin h (σ + t * Complex.I)) :=
    (Vendor.mellin_inversion_positive_line h hh hcompact σ (lt_trans zero_lt_one hσ)).1
  have hcontX : Continuous (fun t : ℝ => (X : ℂ) ^ (σ + t * Complex.I)) := by
    have hne : (X : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hX
    have harg : Continuous fun t : ℝ => σ + t * Complex.I := by fun_prop
    exact harg.const_cpow (Or.inl hne)
  refine Integrable.mono'
    (g := fun t : ℝ => CL * X ^ σ * ‖mellin h (σ + t * Complex.I)‖)
    ((hint.norm).const_mul (CL * X ^ σ)) ?_ (ae_of_all _ fun t => ?_)
  · exact ((hint.aestronglyMeasurable.mul hcontX.aestronglyMeasurable).mul
      hLcont.aestronglyMeasurable)
  · have hnormX : ‖(X : ℂ) ^ (σ + t * Complex.I)‖ = X ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
      norm_num
    have hsum_t : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
        a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I))) :=
      (idealCoefficientLSeries_summable a ha0 ha (s := (σ : ℂ) + t * Complex.I) (by
        simpa using hσ)).2
    have hle : ‖idealCoefficientLSeries a (σ + t * Complex.I)‖ ≤ CL := by
      rw [hCL, idealCoefficientLSeries]
      refine (norm_tsum_le_tsum_norm hsum_t.norm).trans (le_of_eq (tsum_congr fun I => ?_))
      have h2 : ‖(Ideal.absNorm I.val : ℂ) ^ (-(σ : ℂ))‖ =
          (Ideal.absNorm I.val : ℝ) ^ (-σ) := by
        rw [norm_absNorm_cpow I.property]
        simp
      have h1 : ‖(Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I))‖ =
          (Ideal.absNorm I.val : ℝ) ^ (-σ) := by
        rw [norm_absNorm_cpow I.property]
        simp
      rw [norm_mul, norm_mul, h1, h2]
    rw [norm_mul, norm_mul, hnormX]
    have hnonneg : 0 ≤ ‖mellin h (σ + t * Complex.I)‖ * X ^ σ :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hX.le _)
    calc ‖mellin h (σ + t * Complex.I)‖ * X ^ σ * ‖idealCoefficientLSeries a (σ + t * Complex.I)‖
        ≤ ‖mellin h (σ + t * Complex.I)‖ * X ^ σ * CL :=
          mul_le_mul_of_nonneg_left hle hnonneg
      _ = CL * X ^ σ * ‖mellin h (σ + t * Complex.I)‖ := by ring

private theorem cpow_absNorm_div {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) {X : ℝ} (hX : 0 < X)
    (s : ℂ) :
    (Ideal.absNorm I : ℂ) ^ (-s) * (X : ℂ) ^ s =
      (((Ideal.absNorm I : ℝ) / X : ℝ) : ℂ) ^ (-s) := by
  have hpos : 0 < (Ideal.absNorm I : ℝ) := by
    have hne : Ideal.absNorm I ≠ 0 := by
      simpa [Ideal.absNorm_eq_zero_iff] using hI
    exact_mod_cast Nat.pos_of_ne_zero hne
  have harg : (X : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hX.le]
    exact Real.pi_ne_zero.symm
  rw [show (Ideal.absNorm I : ℂ) = ((Ideal.absNorm I : ℝ) : ℂ) from
    (Complex.ofReal_natCast (Ideal.absNorm I)).symm]
  have h1 : (((Ideal.absNorm I : ℝ) / X : ℝ) : ℂ) =
      ((Ideal.absNorm I : ℝ) : ℂ) * ((X : ℝ) : ℂ)⁻¹ := by
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [h1, ← Complex.ofReal_inv (X : ℝ),
    Complex.mul_cpow_ofReal_nonneg hpos.le (inv_nonneg.mpr hX.le) (-s),
    Complex.ofReal_inv (X : ℝ), Complex.inv_cpow ((X : ℝ) : ℂ) (-s) harg,
    ← Complex.cpow_neg ((X : ℝ) : ℂ) (-s), neg_neg]

theorem idealMellin_finsum_eq_verticalIntegral (a : Ideal (𝓞 F) → ℂ)
    (ha0 : a ⊥ = 0) (ha : ∀ I, ‖a I‖ ≤ 1)
    {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hcompact : HasCompactSupport h)
    {X σ : ℝ} (hX : 0 < X) (hσ : 1 < σ) :
    (∑ᶠ I : Ideal (𝓞 F), idealMellinWeight a h X I) =
      Vendor.verticalIntegral σ
        (fun s => mellin h s * (X : ℂ) ^ s * idealCoefficientLSeries a s) := by
  haveI : Countable (Ideal (𝓞 F)) := countable_ideal F
  have hσ0 : 0 < σ := lt_trans zero_lt_one hσ
  have hLsum : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ : ℂ))‖) :=
    (idealCoefficientLSeries_summable a ha0 ha hσ).1
  have hLsum' : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-σ)) :=
    hLsum.congr fun I => by rw [norm_mul, norm_absNorm_cpow I.property]; simp
  have hint : Integrable (fun t : ℝ => mellin h (σ + t * Complex.I)) :=
    (Vendor.mellin_inversion_positive_line h hh hcompact σ hσ0).1
  have hcontX : Continuous (fun t : ℝ => (X : ℂ) ^ (σ + t * Complex.I)) := by
    have hne : (X : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hX
    have harg : Continuous fun t : ℝ => σ + t * Complex.I := by fun_prop
    exact harg.const_cpow (Or.inl hne)
  have hcoef_cont : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      Continuous (fun t : ℝ =>
        a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I))) := by
    intro I
    have hne : (Ideal.absNorm I.val : ℂ) ≠ 0 := by
      have : Ideal.absNorm I.val ≠ 0 := by
        simpa [Ideal.absNorm_eq_zero_iff] using I.property
      exact_mod_cast this
    have harg : Continuous fun t : ℝ => -(σ + t * Complex.I) := by fun_prop
    exact (harg.const_cpow (Or.inl hne)).const_mul (a I.val)
  set G : {I : Ideal (𝓞 F) // I ≠ ⊥} → ℝ → ℂ := fun I t =>
    mellin h (σ + t * Complex.I) * (X : ℂ) ^ (σ + t * Complex.I) *
      (a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I))) with hG
  have hnormX : ∀ t : ℝ, ‖(X : ℂ) ^ (σ + t * Complex.I)‖ = X ^ σ := by
    intro t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
    simp
  have hG_le : ∀ (I : {I : Ideal (𝓞 F) // I ≠ ⊥}) (t : ℝ),
      ‖G I t‖ ≤ (X ^ σ * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-σ))) *
        ‖mellin h (σ + t * Complex.I)‖ := by
    intro I t
    have hnormN : ‖(Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I))‖ =
        (Ideal.absNorm I.val : ℝ) ^ (-σ) := by
      rw [norm_absNorm_cpow I.property]; simp
    change ‖mellin h (σ + t * Complex.I) * (X : ℂ) ^ (σ + t * Complex.I) *
      (a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I)))‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, hnormX t, hnormN]
    exact le_of_eq (by ring)
  have hG_int : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥}, Integrable (G I) := by
    intro I
    have hmeas : AEStronglyMeasurable (G I) := by
      change AEStronglyMeasurable (fun t : ℝ =>
        mellin h (σ + t * Complex.I) * (X : ℂ) ^ (σ + t * Complex.I) *
          (a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I))))
      exact (hint.aestronglyMeasurable.mul hcontX.aestronglyMeasurable).mul
        (hcoef_cont I).aestronglyMeasurable
    refine Integrable.mono' (g := fun t : ℝ =>
      (X ^ σ * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-σ))) *
        ‖mellin h (σ + t * Complex.I)‖)
      ((hint.norm).const_mul _) hmeas (ae_of_all _ fun t => hG_le I t)
  set A : ℝ := ∫ t : ℝ, ‖mellin h (σ + t * Complex.I)‖ with hA
  have hG_sum : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} => ∫ t : ℝ, ‖G I t‖) := by
    refine Summable.of_nonneg_of_le (fun I => integral_nonneg fun t => norm_nonneg _) ?_
      (hLsum'.mul_left (X ^ σ * A))
    intro I
    have hmaj : Integrable (fun t : ℝ =>
        (X ^ σ * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-σ))) *
          ‖mellin h (σ + t * Complex.I)‖) := (hint.norm).const_mul _
    calc ∫ t : ℝ, ‖G I t‖
        ≤ ∫ t : ℝ, (X ^ σ * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-σ))) *
            ‖mellin h (σ + t * Complex.I)‖ :=
          integral_mono (hG_int I).norm hmaj (fun t => hG_le I t)
      _ = (X ^ σ * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-σ))) * A := by
          rw [integral_const_mul, hA]
      _ = (X ^ σ * A) * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-σ)) := by ring
  have hswap : (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, ∫ t : ℝ, G I t) =
      ∫ t : ℝ, ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, G I t :=
    integral_tsum_of_summable_integral_norm hG_int hG_sum
  have hpoint : ∀ t : ℝ, (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, G I t) =
      mellin h (σ + t * Complex.I) * (X : ℂ) ^ (σ + t * Complex.I) *
        idealCoefficientLSeries a (σ + t * Complex.I) := by
    intro t
    have hs : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
        a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I))) :=
      (idealCoefficientLSeries_summable a ha0 ha (s := (σ : ℂ) + t * Complex.I)
        (by simpa using hσ)).2
    rw [idealCoefficientLSeries, ← tsum_mul_left]
  have hper : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, G I t =
        a I.val * h ((Ideal.absNorm I.val : ℝ) / X) := by
    intro I
    have hpos : 0 < (Ideal.absNorm I.val : ℝ) := by
      have hne : Ideal.absNorm I.val ≠ 0 := by
        simpa [Ideal.absNorm_eq_zero_iff] using I.property
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hxpos : 0 < (Ideal.absNorm I.val : ℝ) / X := div_pos hpos hX
    have hcongr : (∫ t : ℝ, G I t) = a I.val * ∫ t : ℝ,
        (((Ideal.absNorm I.val : ℝ) / X : ℝ) : ℂ) ^ (-(σ + t * Complex.I)) *
          mellin h (σ + t * Complex.I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change mellin h (σ + t * Complex.I) * (X : ℂ) ^ (σ + t * Complex.I) *
        (a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(σ + t * Complex.I))) =
        a I.val * ((((Ideal.absNorm I.val : ℝ) / X : ℝ) : ℂ) ^ (-(σ + t * Complex.I)) *
          mellin h (σ + t * Complex.I))
      rw [← cpow_absNorm_div I.property hX (σ + t * Complex.I)]
      ring
    rw [← (Vendor.mellin_inversion_positive_line h hh hcompact σ hσ0).2
        ((Ideal.absNorm I.val : ℝ) / X) hxpos,
      Vendor.mellinInv_eq_verticalIntegral σ (mellin h) hxpos, Vendor.verticalIntegral,
      hcongr]
    ring
  have hRHS : Vendor.verticalIntegral σ
      (fun s => mellin h s * (X : ℂ) ^ s * idealCoefficientLSeries a s) =
      ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
        a I.val * h ((Ideal.absNorm I.val : ℝ) / X) := by
    rw [Vendor.verticalIntegral]
    have h1 : (∫ t : ℝ, (fun s => mellin h s * (X : ℂ) ^ s * idealCoefficientLSeries a s)
          (σ + t * Complex.I)) =
        ∫ t : ℝ, ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, G I t :=
      integral_congr_ae (ae_of_all _ fun t => (hpoint t).symm)
    rw [h1, ← hswap, ← tsum_mul_left]
    exact tsum_congr fun I => hper I
  have hLHS : (∑ᶠ I : Ideal (𝓞 F), idealMellinWeight a h X I) =
      ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
        a I.val * h ((Ideal.absNorm I.val : ℝ) / X) := by
    have hfs := idealMellinWeight_hasFiniteSupport a hcompact hX
    have htsum : (∑' I : Ideal (𝓞 F), idealMellinWeight a h X I) =
        ∑ I ∈ hfs.toFinset, idealMellinWeight a h X I :=
      tsum_eq_sum fun b hb => by
        by_contra hne
        exact hb ((hfs.mem_toFinset).2 (by simpa [Function.mem_support] using hne))
    have hsub : (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
          a I.val * h ((Ideal.absNorm I.val : ℝ) / X)) =
        ∑' I : Ideal (𝓞 F), idealMellinWeight a h X I := by
      refine (tsum_subtype {I : Ideal (𝓞 F) | I ≠ ⊥}
        (fun I => a I * h ((Ideal.absNorm I : ℝ) / X))).trans ?_
      refine tsum_congr fun I => ?_
      by_cases hI : I = ⊥
      · simp [Set.indicator_of_notMem, hI, idealMellinWeight]
      · rw [Set.indicator_of_mem (by simpa using hI), idealMellinWeight]
        simp [hI]
    rw [finsum_eq_finsetSum_of_support_subset _
      (by rw [hfs.coe_toFinset]), hsub, htsum]
  exact hLHS.trans hRHS.symm

theorem idealMellin_dual_interchange (a : Ideal (𝓞 F) → ℂ)
    (ha0 : a ⊥ = 0) (ha : ∀ I, ‖a I‖ ≤ 1)
    (B : ℂ → ℂ) (T : ℝ → ℂ) {c X q : ℝ}
    (hc : 1 < c) (hX : 0 < X) (hq : 0 < q)
    (hB : Complex.VerticalIntegrable B c)
    (hT : ∀ x : ℝ, 0 < x → T x = mellinInv c B x) :
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val * T (X * (Ideal.absNorm I.val : ℝ) / q)‖) ∧
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      a I.val * T (X * (Ideal.absNorm I.val : ℝ) / q)) ∧
    Complex.VerticalIntegrable
      (fun s => B s * ((X / q : ℝ) : ℂ) ^ (-s) * idealCoefficientLSeries a s) c ∧
    Vendor.verticalIntegral c
      (fun s => B s * ((X / q : ℝ) : ℂ) ^ (-s) * idealCoefficientLSeries a s) =
      ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
        a I.val * T (X * (Ideal.absNorm I.val : ℝ) / q) := by
  haveI : Countable (Ideal (𝓞 F)) := countable_ideal F
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hq0 : 0 < X / q := div_pos hX hq
  have hposI : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥}, 0 < (Ideal.absNorm I.val : ℝ) := by
    intro I
    have hne : Ideal.absNorm I.val ≠ 0 := by
      simpa [Ideal.absNorm_eq_zero_iff] using I.property
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hxI : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥}, 0 < X * (Ideal.absNorm I.val : ℝ) / q :=
    fun I => div_pos (mul_pos hX (hposI I)) hq
  have hrpow : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      (X * (Ideal.absNorm I.val : ℝ) / q) ^ (-c) =
        (X / q) ^ (-c) * (Ideal.absNorm I.val : ℝ) ^ (-c) := by
    intro I
    rw [show X * (Ideal.absNorm I.val : ℝ) / q =
        (X / q) * (Ideal.absNorm I.val : ℝ) by ring]
    rw [Real.mul_rpow (div_nonneg hX.le hq.le) (hposI I).le]

  have hLsum : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(c : ℂ))‖) :=
    (idealCoefficientLSeries_summable a ha0 ha hc).1
  have hLsumN : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      (Ideal.absNorm I.val : ℝ) ^ (-c)) :=
    ((summable_ideal_inverse_power F c hc).subtype (fun I : Ideal (𝓞 F) => I ≠ ⊥)).congr
      fun I => by simp [I.property]
  have hLsumA : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-c)) :=
    hLsum.congr fun I => by rw [norm_mul, norm_absNorm_cpow I.property]; simp
  set CL : ℝ := (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
    ‖a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(c : ℂ))‖) with hCL
  have hBint : Integrable (fun t : ℝ => B (c + t * Complex.I)) := hB
  set K : ℝ := ‖(1 / (2 * Real.pi) : ℂ)‖ * ∫ t : ℝ, ‖B (c + t * Complex.I)‖ with hK

  have hTbound : ∀ x : ℝ, 0 < x → ‖T x‖ ≤ K * x ^ (-c) := by
    intro x hx
    have hxpow : ∀ t : ℝ, ‖(x : ℂ) ^ (-(c + t * Complex.I))‖ = x ^ (-c) := by
      intro t
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
    calc ‖T x‖ = ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          (x : ℂ) ^ (-(c + t * Complex.I)) * B (c + t * Complex.I)‖ := by
          rw [hT x hx, Vendor.mellinInv_eq_verticalIntegral c B hx, Vendor.verticalIntegral]
      _ = ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖∫ t : ℝ,
          (x : ℂ) ^ (-(c + t * Complex.I)) * B (c + t * Complex.I)‖ := by rw [norm_mul]
      _ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * ∫ t : ℝ,
          ‖(x : ℂ) ^ (-(c + t * Complex.I)) * B (c + t * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
      _ = ‖(1 / (2 * Real.pi) : ℂ)‖ * (x ^ (-c) * ∫ t : ℝ, ‖B (c + t * Complex.I)‖) := by
          congr 1
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun t => by
            dsimp only
            rw [norm_mul, hxpow t])
      _ = K * x ^ (-c) := by rw [hK]; ring
  have hsumTnorm : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      ‖a I.val * T (X * (Ideal.absNorm I.val : ℝ) / q)‖) := by
    refine Summable.of_nonneg_of_le (fun I => norm_nonneg _) ?_
      (hLsumN.mul_left (K * (X / q) ^ (-c)))
    intro I
    rw [norm_mul]
    calc ‖a I.val‖ * ‖T (X * (Ideal.absNorm I.val : ℝ) / q)‖
        ≤ 1 * (K * (X * (Ideal.absNorm I.val : ℝ) / q) ^ (-c)) :=
          mul_le_mul (ha I.val) (hTbound _ (hxI I)) (norm_nonneg _) zero_le_one
      _ = (K * (X / q) ^ (-c)) * (Ideal.absNorm I.val : ℝ) ^ (-c) := by
          rw [hrpow I]; ring

  have hcoef_cont : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      Continuous (fun t : ℝ =>
        a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(c + t * Complex.I))) := by
    intro I
    have hne : (Ideal.absNorm I.val : ℂ) ≠ 0 := by
      have : Ideal.absNorm I.val ≠ 0 := by
        simpa [Ideal.absNorm_eq_zero_iff] using I.property
      exact_mod_cast this
    have harg : Continuous fun t : ℝ => -(c + t * Complex.I) := by fun_prop
    exact (harg.const_cpow (Or.inl hne)).const_mul (a I.val)
  have hLcont : Continuous (fun t : ℝ => idealCoefficientLSeries a (c + t * Complex.I)) := by
    refine continuous_tsum (f := fun (I : {I : Ideal (𝓞 F) // I ≠ ⊥}) (t : ℝ) =>
        a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(c + t * Complex.I))) ?_ hLsum ?_
    · exact hcoef_cont
    · intro I t
      have h1 : ‖(Ideal.absNorm I.val : ℂ) ^ (-(c + t * Complex.I))‖ =
          (Ideal.absNorm I.val : ℝ) ^ (-c) := by
        rw [norm_absNorm_cpow I.property]; simp
      have h2 : ‖(Ideal.absNorm I.val : ℂ) ^ (-(c : ℂ))‖ =
          (Ideal.absNorm I.val : ℝ) ^ (-c) := by
        rw [norm_absNorm_cpow I.property]; simp
      rw [norm_mul, h1]
      rw [norm_mul, h2]
  have hLbound : ∀ t : ℝ, ‖idealCoefficientLSeries a (c + t * Complex.I)‖ ≤ CL := by
    intro t
    have hsum_t : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
        a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(c + t * Complex.I))) :=
      (idealCoefficientLSeries_summable a ha0 ha (s := (c : ℂ) + t * Complex.I)
        (by simpa using hc)).2
    rw [hCL, idealCoefficientLSeries]
    refine (norm_tsum_le_tsum_norm hsum_t.norm).trans (le_of_eq (tsum_congr fun I => ?_))
    have h1 : ‖(Ideal.absNorm I.val : ℂ) ^ (-(c + t * Complex.I))‖ =
        (Ideal.absNorm I.val : ℝ) ^ (-c) := by
      rw [norm_absNorm_cpow I.property]; simp
    have h2 : ‖(Ideal.absNorm I.val : ℂ) ^ (-(c : ℂ))‖ =
        (Ideal.absNorm I.val : ℝ) ^ (-c) := by
      rw [norm_absNorm_cpow I.property]; simp
    rw [norm_mul, norm_mul, h1, h2]
  have hcontY : Continuous (fun t : ℝ => ((X / q : ℝ) : ℂ) ^ (-(c + t * Complex.I))) := by
    have hne : ((X / q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hq0
    have harg : Continuous fun t : ℝ => -(c + t * Complex.I) := by fun_prop
    exact harg.const_cpow (Or.inl hne)
  have hYnorm : ∀ t : ℝ, ‖((X / q : ℝ) : ℂ) ^ (-(c + t * Complex.I))‖ = (X / q) ^ (-c) := by
    intro t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp

  have hVert : Complex.VerticalIntegrable
      (fun s => B s * ((X / q : ℝ) : ℂ) ^ (-s) * idealCoefficientLSeries a s) c := by
    refine Integrable.mono'
      (g := fun t : ℝ => CL * (X / q) ^ (-c) * ‖B (c + t * Complex.I)‖)
      ((hBint.norm).const_mul (CL * (X / q) ^ (-c))) ?_ (ae_of_all _ fun t => ?_)
    · change AEStronglyMeasurable (fun t : ℝ => B (c + t * Complex.I) *
        ((X / q : ℝ) : ℂ) ^ (-(c + t * Complex.I)) *
          idealCoefficientLSeries a (c + t * Complex.I))
      exact (hB.aestronglyMeasurable.mul hcontY.aestronglyMeasurable).mul
        hLcont.aestronglyMeasurable
    · change ‖B (c + t * Complex.I) * ((X / q : ℝ) : ℂ) ^ (-(c + t * Complex.I)) *
        idealCoefficientLSeries a (c + t * Complex.I)‖ ≤ _
      rw [norm_mul, norm_mul, hYnorm t]
      have hnn : 0 ≤ ‖B (c + t * Complex.I)‖ * (X / q) ^ (-c) :=
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq0.le _)
      calc ‖B (c + t * Complex.I)‖ * (X / q) ^ (-c) *
            ‖idealCoefficientLSeries a (c + t * Complex.I)‖
          ≤ ‖B (c + t * Complex.I)‖ * (X / q) ^ (-c) * CL :=
            mul_le_mul_of_nonneg_left (hLbound t) hnn
        _ = CL * (X / q) ^ (-c) * ‖B (c + t * Complex.I)‖ := by ring

  set H : {I : Ideal (𝓞 F) // I ≠ ⊥} → ℝ → ℂ := fun I t =>
    B (c + t * Complex.I) * ((X / q : ℝ) : ℂ) ^ (-(c + t * Complex.I)) *
      (a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(c + t * Complex.I))) with hHdef
  have hH_le : ∀ (I : {I : Ideal (𝓞 F) // I ≠ ⊥}) (t : ℝ),
      ‖H I t‖ ≤ ((X / q) ^ (-c) * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-c))) *
        ‖B (c + t * Complex.I)‖ := by
    intro I t
    have hnormN : ‖(Ideal.absNorm I.val : ℂ) ^ (-(c + t * Complex.I))‖ =
        (Ideal.absNorm I.val : ℝ) ^ (-c) := by
      rw [norm_absNorm_cpow I.property]; simp
    change ‖B (c + t * Complex.I) * ((X / q : ℝ) : ℂ) ^ (-(c + t * Complex.I)) *
      (a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(c + t * Complex.I)))‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, hYnorm t, hnormN]
    exact le_of_eq (by ring)
  have hH_int : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥}, Integrable (H I) := by
    intro I
    have hmeas : AEStronglyMeasurable (H I) := by
      change AEStronglyMeasurable (fun t : ℝ =>
        B (c + t * Complex.I) * ((X / q : ℝ) : ℂ) ^ (-(c + t * Complex.I)) *
          (a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(c + t * Complex.I))))
      exact (hB.aestronglyMeasurable.mul hcontY.aestronglyMeasurable).mul
        (hcoef_cont I).aestronglyMeasurable
    refine Integrable.mono' (g := fun t : ℝ =>
      ((X / q) ^ (-c) * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-c))) *
        ‖B (c + t * Complex.I)‖) ((hBint.norm).const_mul _) hmeas
      (ae_of_all _ fun t => hH_le I t)
  set A : ℝ := ∫ t : ℝ, ‖B (c + t * Complex.I)‖ with hA
  have hH_sum : Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} => ∫ t : ℝ, ‖H I t‖) := by
    refine Summable.of_nonneg_of_le (fun I => integral_nonneg fun t => norm_nonneg _) ?_
      (hLsumA.mul_left ((X / q) ^ (-c) * A))
    intro I
    have hmaj : Integrable (fun t : ℝ =>
        ((X / q) ^ (-c) * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-c))) *
          ‖B (c + t * Complex.I)‖) := (hBint.norm).const_mul _
    calc ∫ t : ℝ, ‖H I t‖
        ≤ ∫ t : ℝ, ((X / q) ^ (-c) *
            (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-c))) *
              ‖B (c + t * Complex.I)‖ :=
          integral_mono (hH_int I).norm hmaj (fun t => hH_le I t)
      _ = ((X / q) ^ (-c) * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-c))) * A := by
          rw [integral_const_mul, hA]
      _ = ((X / q) ^ (-c) * A) * (‖a I.val‖ * (Ideal.absNorm I.val : ℝ) ^ (-c)) := by ring
  have hswap : (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, ∫ t : ℝ, H I t) =
      ∫ t : ℝ, ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, H I t :=
    integral_tsum_of_summable_integral_norm hH_int hH_sum
  have hpoint : ∀ t : ℝ, (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, H I t) =
      B (c + t * Complex.I) * ((X / q : ℝ) : ℂ) ^ (-(c + t * Complex.I)) *
        idealCoefficientLSeries a (c + t * Complex.I) := by
    intro t
    rw [idealCoefficientLSeries, ← tsum_mul_left]
  have hper : ∀ I : {I : Ideal (𝓞 F) // I ≠ ⊥},
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, H I t =
        a I.val * T (X * (Ideal.absNorm I.val : ℝ) / q) := by
    intro I
    have hxq : 0 < X * (Ideal.absNorm I.val : ℝ) / q := hxI I
    have hcongr : (∫ t : ℝ, H I t) = a I.val * ∫ t : ℝ,
        (((X * (Ideal.absNorm I.val : ℝ) / q : ℝ)) : ℂ) ^ (-(c + t * Complex.I)) *
          B (c + t * Complex.I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change B (c + t * Complex.I) * ((X / q : ℝ) : ℂ) ^ (-(c + t * Complex.I)) *
        (a I.val * (Ideal.absNorm I.val : ℂ) ^ (-(c + t * Complex.I))) =
        a I.val * ((((X * (Ideal.absNorm I.val : ℝ) / q : ℝ)) : ℂ) ^
          (-(c + t * Complex.I)) * B (c + t * Complex.I))
      rw [show (((X * (Ideal.absNorm I.val : ℝ) / q : ℝ)) : ℂ) ^ (-(c + t * Complex.I)) =
          ((X / q : ℝ) : ℂ) ^ (-(c + t * Complex.I)) *
            ((Ideal.absNorm I.val : ℝ) : ℂ) ^ (-(c + t * Complex.I)) from by
        rw [← Complex.mul_cpow_ofReal_nonneg (div_nonneg hX.le hq.le) (hposI I).le
          (-(c + t * Complex.I))]
        congr 1
        push_cast
        ring]
      rw [show (Ideal.absNorm I.val : ℂ) = ((Ideal.absNorm I.val : ℝ) : ℂ) from
        (Complex.ofReal_natCast (Ideal.absNorm I.val)).symm]
      ring
    rw [hcongr]
    have hstep : (1 / (2 * Real.pi) : ℂ) * (a I.val * ∫ t : ℝ,
        (((X * (Ideal.absNorm I.val : ℝ) / q : ℝ)) : ℂ) ^ (-(c + t * Complex.I)) *
          B (c + t * Complex.I)) = a I.val * ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (((X * (Ideal.absNorm I.val : ℝ) / q : ℝ)) : ℂ) ^ (-(c + t * Complex.I)) *
          B (c + t * Complex.I)) := by ring
    have hfold : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (((X * (Ideal.absNorm I.val : ℝ) / q : ℝ)) : ℂ) ^ (-(c + t * Complex.I)) *
          B (c + t * Complex.I) =
        Vendor.verticalIntegral c (fun s =>
          (((X * (Ideal.absNorm I.val : ℝ) / q : ℝ)) : ℂ) ^ (-s) * B s) := by
      rw [Vendor.verticalIntegral]
    rw [hstep, hfold, ← Vendor.mellinInv_eq_verticalIntegral c B hxq, ← hT _ hxq]
  have hEq : Vendor.verticalIntegral c
      (fun s => B s * ((X / q : ℝ) : ℂ) ^ (-s) * idealCoefficientLSeries a s) =
      ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥},
        a I.val * T (X * (Ideal.absNorm I.val : ℝ) / q) := by
    rw [Vendor.verticalIntegral]
    have h1 : (∫ t : ℝ,
          (fun s => B s * ((X / q : ℝ) : ℂ) ^ (-s) * idealCoefficientLSeries a s)
            (c + t * Complex.I)) =
        ∫ t : ℝ, ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, H I t :=
      integral_congr_ae (ae_of_all _ fun t => (hpoint t).symm)
    rw [h1, ← hswap, ← tsum_mul_left]
    exact tsum_congr fun I => hper I
  exact ⟨hsumTnorm, hsumTnorm.of_norm, hVert, hEq⟩

end DedekindZetaZeroFree.LargeSieve

end

end
