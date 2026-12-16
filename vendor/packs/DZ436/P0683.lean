-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0670
public import DZ436.P0678
public import DZ436.P0680
public import DZ436.P0645
public import DZ436.P0673
public import DZ436.P0672
public import DZ436.P0666
public import DZ436.P0434
public import DZ436.P0679

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.KernelMajorants
section








namespace DedekindZetaZeroFree.Quantitative.PrincipalKernelMajorants

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions
  DedekindZetaZeroFree.Quantitative.EulerDomain MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private def hh (t : ℝ) : ℝ := (1 + |t|) ^ (-2 : ℝ)

private lemma hh_pos (t : ℝ) : 0 < hh t := Real.rpow_pos_of_pos (by positivity) _

private lemma hh_integrable : Integrable hh := by
  have := integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ)) (r := 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [hh, Real.norm_eq_abs]

private lemma le_hh {f C t : ℝ} (h : (1 + |t|) ^ 2 * f ≤ C) : f ≤ |C| * hh t := by
  have hp : 0 < (1 + |t|) ^ 2 := by positivity
  have h1 : hh t = ((1 + |t|) ^ 2)⁻¹ := by
    unfold hh
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  rw [h1, ← div_eq_mul_inv, le_div_iff₀ hp]
  linarith [le_abs_self C, mul_comm f ((1 + |t|) ^ 2)]

private def gaussShear (p : ℝ × ℝ) : ℝ := Real.exp (-(p.1 + p.2) ^ 2) * hh p.2

private lemma gaussShear_nonneg (p : ℝ × ℝ) : 0 ≤ gaussShear p :=
  mul_nonneg (Real.exp_pos _).le (hh_pos _).le

private lemma gaussShear_integrable : Integrable gaussShear := by
  have hg : Integrable (fun x : ℝ => Real.exp (-(x) ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have h1 : Integrable (fun p : ℝ × ℝ => hh p.1 * Real.exp (-(p.2) ^ 2)) :=
    hh_integrable.mul_prod hg
  have h2 := (measurePreserving_prod_add_swap (volume : Measure ℝ)
    (volume : Measure ℝ)).integrable_comp_of_integrable h1
  refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Function.comp, gaussShear]
  rw [add_comm p.2 p.1, mul_comm]

private def tripleG (p : ℝ × ℝ × ℝ) : ℝ := gaussShear (p.1, p.2.2) * hh p.2.1

private lemma tripleG_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ tripleG p :=
  mul_nonneg (gaussShear_nonneg _) (hh_pos _).le

private lemma tripleG_integrable : Integrable tripleG := by
  have h : Integrable (fun q : (ℝ × ℝ) × ℝ => gaussShear q.1 * hh q.2) :=
    gaussShear_integrable.mul_prod hh_integrable
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Prod.swap : ℝ × ℝ → ℝ × ℝ))
      (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure (ℝ × ℝ × ℝ)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod MeasureTheory.Measure.measurePreserving_swap
  have h2 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ))
  have h3 := (h2.comp h1).integrable_comp_of_integrable h
  exact h3.congr (Filter.Eventually.of_forall fun p => rfl)

private lemma norm_kernel_principal (u : D.Row) (hq : D.q u = 1) (x y v Z : ℝ) (hZ : 0 < Z)
    (t : ℝ × ℝ × ℝ) :
    ‖kernelWith D (rowContLocal D) u ((x : ℂ) + (t.1 : ℂ) * Complex.I)
        ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ =
      Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) *
        ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
        ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
        (‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
          ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
          ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
            ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
          ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹) := by
  have hqc : ((D.q u : ℝ) : ℂ) = 1 := by rw [hq]; simp
  have hZn : ‖(Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) + ((x : ℂ) + (t.1 : ℂ) * Complex.I) - 1 +
      (Scales.smoothingExponent : ℂ) * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) +
      (Scales.yExponent : ℂ) * (((y : ℂ) + (t.2.1 : ℂ) * Complex.I) - 1))‖ = Z ^ (Scales.kernelExponent x y v) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.one_re, Complex.one_im]
    unfold Scales.kernelExponent
    ring
  have hEn : ‖Complex.exp ((((x : ℂ) + (t.1 : ℂ) * Complex.I) +
      ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) - 1) ^ 2)‖ =
      Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.one_re, Complex.one_im]
    ring
  unfold kernelWith rowContLocal
  rw [hqc, Complex.one_cpow]
  simp only [norm_mul, norm_div, norm_one, hZn, hEn]
  rw [div_eq_mul_inv]
  ring

def xiPrincipal : Set Coordinates := {p | Scales.rightLine - Scales.contourOffset / 2 < p.1.re}

def zPrincipal : Set Coordinates := {p | 1 / 6 + Scales.contourOffset / 2 < p.2.2.re}

def singW : Set Coordinates := {p | p.2.1 = 1}

def singZ : Set Coordinates := {p | p.2.1 = 1 ∨ 6 * p.2.2 = 1}

private lemma six_re (z : ℂ) : (6 * z).re = 6 * z.re := by simp [Complex.mul_re]

theorem Hu_differentiableOn (u : D.Row) :
    DifferentiableOn ℂ (fun p : Coordinates => Hu D u p.1 p.2.1 p.2.2) OmegaStar :=
  (EulerDomain.Hu_normal_convergence D u).2.2.1

private lemma kernel_differentiableAt (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 0 < Z)
    (p : Coordinates) (hξ : 1 < p.1.re) (hw : 0 < p.2.1.re) (hw1 : p.2.1 ≠ 1)
    (hz : 0 < p.2.2.re) (hz6 : 6 * p.2.2 ≠ 1) (hΩ : p ∈ OmegaStar) :
    DifferentiableAt ℂ
      (fun p : Coordinates => kernelWith D (rowContLocal D) u p.1 p.2.1 p.2.2 Z) p := by
  have hqc : ((D.q u : ℝ) : ℂ) = 1 := by rw [PrincipalResidueFormulas.q_principal D u hu]; simp
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  simp only [kernelWith, rowContLocal, hqc, Complex.one_cpow, mul_one]
  have a1 : DifferentiableAt ℂ (fun p : Coordinates => p.1) p := differentiableAt_fst
  have a2 : DifferentiableAt ℂ (fun p : Coordinates => p.2.1) p :=
    differentiableAt_fst.comp p differentiableAt_snd
  have a3 : DifferentiableAt ℂ (fun p : Coordinates => p.2.2) p :=
    differentiableAt_snd.comp p differentiableAt_snd
  have hpow : DifferentiableAt ℂ (fun p : Coordinates => (Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) +
      p.1 - 1 + (Scales.smoothingExponent : ℂ) * p.2.2 + (Scales.yExponent : ℂ) * (p.2.1 - 1))) p := by
    have : (fun p : Coordinates => (Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) +
      p.1 - 1 + (Scales.smoothingExponent : ℂ) * p.2.2 + (Scales.yExponent : ℂ) * (p.2.1 - 1))) = fun p : Coordinates =>
        Complex.exp (Complex.log Z * (((Scales.xExponent / 2 : ℝ) : ℂ) +
      p.1 - 1 + (Scales.smoothingExponent : ℂ) * p.2.2 + (Scales.yExponent : ℂ) * (p.2.1 - 1))) :=
      funext fun p => Complex.cpow_def_of_ne_zero hZc _
    rw [this]
    fun_prop
  have hexp : DifferentiableAt ℂ (fun p : Coordinates =>
      Complex.exp ((p.1 + p.2.2 - 1) ^ 2)) p := by fun_prop
  have hMopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hM : DifferentiableAt ℂ (fun p : Coordinates => D.M p.2.2) p :=
    (D.M_differentiableOn.differentiableAt (hMopen.mem_nhds hz)).comp p a3
  have hW : Differentiable ℂ D.W1Hat :=
    ProbeSheet.MellinProof.realWeight_mellin_differentiable D.recipe.probe.W1
  have hWw : DifferentiableAt ℂ (fun p : Coordinates => D.W1Hat p.2.1) p :=
    (hW _).comp p a2
  have hζ : DifferentiableAt ℂ (fun p : Coordinates => D.zetaSCont (6 * p.2.2)) p :=
    (((PrincipalResidueFormulas.zetaSCont_analytic D) (6 * p.2.2)
      ⟨by simp only [Set.mem_setOf_eq]; rw [six_re]; linarith, hz6⟩).differentiableAt).comp p
      (by fun_prop : DifferentiableAt ℂ (fun p : Coordinates => 6 * p.2.2) p)
  have hξ1 : p.1 ≠ 1 := fun h => by
    rw [h] at hξ
    simp at hξ
  have hLp : DifferentiableAt ℂ (fun p : Coordinates => D.Lpsi u p.2.1) p :=
    (((D.Lpsi_analyticOnNhd u) p.2.1 ⟨hw, hw1⟩).differentiableAt).comp p a2
  have hLl : DifferentiableAt ℂ (fun p : Coordinates => D.Llam u p.1) p :=
    (((D.Llam_analyticOnNhd u) p.1 ⟨by simp only [Set.mem_setOf_eq]; linarith, hξ1⟩).differentiableAt).comp p a1
  have hHu : DifferentiableAt ℂ (fun p : Coordinates => Hu D u p.1 p.2.1 p.2.2) p :=
    (Hu_differentiableOn D u).differentiableAt (EulerDomain.OmegaStar_isOpen.mem_nhds hΩ)
  simp only [div_eq_mul_inv]
  exact (((hpow.fun_mul hexp).fun_mul hM).fun_mul hWw).fun_mul
    (((hζ.fun_mul hLp).fun_mul hHu).fun_mul
      (hLl.inv (RightHeckeBounds.Llam_ne_zero_of_one_lt D u _ hξ)))

private lemma kernel_differentiableOn_of (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 0 < Z)
    (U : Set Coordinates)
    (h : ∀ p ∈ U, 1 < p.1.re ∧ 0 < p.2.1.re ∧ p.2.1 ≠ 1 ∧ 0 < p.2.2.re ∧ 6 * p.2.2 ≠ 1 ∧
      p ∈ OmegaStar) :
    DifferentiableOn ℂ
      (fun p : Coordinates => kernelWith D (rowContLocal D) u p.1 p.2.1 p.2.2 Z) U := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h p hp
  exact (kernel_differentiableAt D u hu Z hZ p h1 h2 h3 h4 h5 h6).differentiableWithinAt

theorem kernel_analytic_paddedBox₂ (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 0 < Z) :
    DifferentiableOn ℂ
      (fun p : Coordinates => kernelWith D (rowContLocal D) u p.1 p.2.1 p.2.2 Z)
      ((paddedBox₂ ∩ xiPrincipal ∩ zPrincipal) \ singW) := by
  have hx1 : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  have hpad : EulerDomain.pad = 1 / 1000000 := rfl
  refine (kernel_differentiableOn_of D u hu Z hZ {p : Coordinates | Scales.rightLine - Scales.contourOffset / 2 < p.1.re ∧
    4 / 5 < p.2.1.re ∧ 1 / 6 + Scales.contourOffset / 2 < p.2.2.re ∧ p.2.1 ≠ 1} ?_).mono ?_
  · rintro p ⟨hxi, hy, hzz, hw1⟩
    have h6 := six_re p.2.2
    refine ⟨by linarith, by linarith, hw1, by linarith, ?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      rw [h6] at this
      simp at this
      linarith
    · simp only [OmegaStar, Set.mem_setOf_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro p ⟨⟨⟨hb, hxi⟩, hzp⟩, hs⟩
    simp only [paddedBox₂, box, Set.mem_setOf_eq] at hb
    exact ⟨hxi, by linarith [hb.2.1], hzp, hs⟩

theorem kernel_analytic_paddedBox₃ (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 0 < Z) :
    DifferentiableOn ℂ
      (fun p : Coordinates => kernelWith D (rowContLocal D) u p.1 p.2.1 p.2.2 Z)
      ((paddedBox₃ ∩ xiPrincipal) \ singZ) := by
  have hx1 : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  have hpad : EulerDomain.pad = 1 / 1000000 := rfl
  refine (kernel_differentiableOn_of D u hu Z hZ {p : Coordinates | Scales.rightLine - Scales.contourOffset / 2 < p.1.re ∧
    9 / 10 < p.2.1.re ∧ 1 / 40 < p.2.2.re ∧ p.2.1 ≠ 1 ∧ 6 * p.2.2 ≠ 1} ?_).mono ?_
  · rintro p ⟨hxi, hy, hzz, hw1, hz6⟩
    refine ⟨by linarith, by linarith, hw1, by linarith, hz6, ?_⟩
    simp only [OmegaStar, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro p ⟨⟨hb, hxi⟩, hs⟩
    simp only [paddedBox₃, box, Set.mem_setOf_eq] at hb
    have hs0 : ¬ (p.2.1 = 1 ∨ 6 * p.2.2 = 1) := hs
    have hs' := not_or.mp hs0
    exact ⟨hxi, by linarith [hb.2.1], by linarith [hb.2.2], hs'.1, hs'.2⟩

theorem kernel_majorant_paddedBox₂ (u : D.Row) (hu : u.u = 1)
    (x₀ x₁ y₀ y₁ v₀ v₁ : ℝ)
    (hx : ∀ x ∈ Set.Icc x₀ x₁, Scales.rightLine - Scales.contourOffset / 2 ≤ x)
    (hy : ∀ y ∈ Set.Icc y₀ y₁, 9 / 10 - EulerDomain.pad ≤ y ∧ y ≠ 1)
    (hv : ∀ v ∈ Set.Icc v₀ v₁, 1 / 6 + Scales.contourOffset / 2 ≤ v) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      ∀ x ∈ Set.Icc x₀ x₁, ∀ y ∈ Set.Icc y₀ y₁, ∀ v ∈ Set.Icc v₀ v₁, ∀ Z : ℝ, 2 ≤ Z →
        ∀ t : ℝ × ℝ × ℝ,
          ‖kernelWith D (rowContLocal D) u ((x : ℂ) + (t.1 : ℂ) * Complex.I)
              ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ ≤
            Z ^ (Scales.kernelExponent x y v) * g t :=
  PrincipalBox2Majorant.kernel_majorant_paddedBox2 D u hu x₀ x₁ y₀ y₁ v₀ v₁ hx hy hv

theorem kernel_majorant_paddedBox₃ (u : D.Row) (hu : u.u = 1)
    (x₀ x₁ y₀ y₁ v₀ v₁ : ℝ)
    (hx : ∀ x ∈ Set.Icc x₀ x₁, Scales.rightLine - Scales.contourOffset / 2 ≤ x)
    (hy : ∀ y ∈ Set.Icc y₀ y₁, 1 - EulerDomain.pad ≤ y ∧ y ≠ 1)
    (hv : ∀ v ∈ Set.Icc v₀ v₁, 1 / 20 - EulerDomain.pad ≤ v ∧ v ≠ 1 / 6) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      ∀ x ∈ Set.Icc x₀ x₁, ∀ y ∈ Set.Icc y₀ y₁, ∀ v ∈ Set.Icc v₀ v₁, ∀ Z : ℝ, 2 ≤ Z →
        ∀ t : ℝ × ℝ × ℝ,
          ‖kernelWith D (rowContLocal D) u ((x : ℂ) + (t.1 : ℂ) * Complex.I)
              ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ ≤
            Z ^ (Scales.kernelExponent x y v) * g t :=
  PrincipalBox3Majorant.kernel_majorant_paddedBox3 D u hu x₀ x₁ y₀ y₁ v₀ v₁ hx hy hv

theorem kernel_majorant_initial_shift (u : D.Row) (hu : u.u = 1) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      ∀ x ∈ Set.Icc Scales.rightLine 4, ∀ y ∈ Set.Icc Scales.rightLine 4,
      ∀ v ∈ Set.Icc (1 / 6 + Scales.contourOffset) 2, ∀ Z : ℝ, 2 ≤ Z →
        ∀ t : ℝ × ℝ × ℝ,
          ‖kernelWith D (rowContLocal D) u ((x : ℂ) + (t.1 : ℂ) * Complex.I)
              ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ ≤
            Z ^ (Scales.kernelExponent x y v) * g t := by
  have hq : D.q u = 1 := PrincipalResidueFormulas.q_principal D u hu
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  obtain ⟨Cz, hCz0, hCz⟩ := RightHeckeBounds.zetaSCont_norm_le_right D (1 + 6 * Scales.contourOffset)
    (by rw [hd]; norm_num)
  obtain ⟨Cp, hCp0, hCp⟩ := RightHeckeBounds.Lpsi_norm_le_right D (1 + Scales.contourOffset)
    (by rw [hd]; norm_num)
  obtain ⟨Cl, hCl0, hCl⟩ := RightHeckeBounds.Llam_inv_norm_le_right D (1 + Scales.contourOffset)
    (by rw [hd]; norm_num)
  obtain ⟨CH, hCH0, hCH⟩ := EulerSubpower.Hu_subpower D (1 / 100) (by norm_num) 1 one_pos
  obtain ⟨CM, hCM⟩ := D.M_vertical_decay (1 / 6) 2 (by norm_num) (by norm_num) 2
  obtain ⟨CW, hCW⟩ := D.W1Hat_vertical_decay 1 4 (by norm_num) 2
  refine ⟨fun t => (Real.exp 25 * |CM| * |CW| * (Cz * Cp * CH * Cl)) * tripleG t,
    tripleG_integrable.const_mul _, fun t => ?_, ?_⟩
  · have := tripleG_nonneg t
    positivity
  intro x hx y hy v hv Z hZ t
  have hZ0 : 0 < Z := by linarith
  have hx1 : 1 + Scales.contourOffset ≤ x := hx.1
  have hy1 : 1 + Scales.contourOffset ≤ y := hy.1
  have hv1 : 1 / 6 + Scales.contourOffset ≤ v := hv.1
  have hx4 : x ≤ 4 := hx.2
  have hy4 : y ≤ 4 := hy.2
  have hv2 : v ≤ 2 := hv.2
  rw [norm_kernel_principal D u hq x y v Z hZ0 t]
  have hxre : ((x : ℂ) + (t.1 : ℂ) * Complex.I).re = x := by simp
  have hyre : ((y : ℂ) + (t.2.1 : ℂ) * Complex.I).re = y := by simp
  have hvre : ((v : ℂ) + (t.2.2 : ℂ) * Complex.I).re = v := by simp
  have hyim : ((y : ℂ) + (t.2.1 : ℂ) * Complex.I).im = t.2.1 := by simp
  have hvim : ((v : ℂ) + (t.2.2 : ℂ) * Complex.I).im = t.2.2 := by simp
  have h6re : (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)).re = 6 * v := by simp

  have bZ : ‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ ≤ Cz :=
    hCz _ (by rw [h6re]; linarith)
  have bP : ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ ≤ Cp :=
    hCp u _ (by rw [hyre]; linarith)
  have bL : ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ ≤ Cl := by
    have := hCl u ((x : ℂ) + (t.1 : ℂ) * Complex.I) (by rw [hxre]; linarith)
    rwa [norm_inv] at this
  have hmem : (((x : ℂ) + (t.1 : ℂ) * Complex.I, (y : ℂ) + (t.2.1 : ℂ) * Complex.I,
      (v : ℂ) + (t.2.2 : ℂ) * Complex.I) : Coordinates) ∈ OmegaStarMargin (1 / 100) := by
    simp only [OmegaStarMargin, Set.mem_setOf_eq]
    rw [hxre, hyre, hvre]
    rw [hd] at hx1 hy1 hv1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have bH : ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
      ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ ≤ CH := by
    have := (hCH u _ hmem).2
    rwa [hq, Real.one_rpow, mul_one] at this
  have bM : ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ ≤ |CM| * hh t.2.2 := by
    have := hCM ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) (by rw [hvre]; rw [hd] at hv1; linarith)
      (by rw [hvre]; exact hv2)
    rw [hvim] at this
    exact le_hh this
  have bW : ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ ≤ |CW| * hh t.2.1 := by
    have := hCW ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) (by rw [hyre]; rw [hd] at hy1; linarith)
      (by rw [hyre]; exact hy4)
    rw [hyim] at this
    exact le_hh this
  have bE : Real.exp ((x + v - 1) ^ 2) ≤ Real.exp 25 :=
    Real.exp_le_exp.mpr (by nlinarith [Real.exp_pos 1])
  have nZ := norm_nonneg (D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)))
  have nP := norm_nonneg (D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I))
  have nH := norm_nonneg (Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I)
    ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))
  have nL : 0 ≤ ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ := by positivity
  have nM := norm_nonneg (D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))
  have nW := norm_nonneg (D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I))
  have hZE : 0 ≤ Z ^ (Scales.kernelExponent x y v) := Real.rpow_nonneg hZ0.le _
  have hG : 0 ≤ Real.exp (-(t.1 + t.2.2) ^ 2) := (Real.exp_pos _).le
  have hE0 : 0 ≤ Real.exp ((x + v - 1) ^ 2) := (Real.exp_pos _).le
  have h3 := hh_pos t.2.2
  have h2 := hh_pos t.2.1
  have hP4 : ‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
      ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
      ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
        ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
      ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ ≤ Cz * Cp * CH * Cl :=
    mul_le_mul (mul_le_mul (mul_le_mul bZ bP nP hCz0.le) bH nH (by positivity)) bL nL
      (by positivity)
  have hP0 : 0 ≤ ‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
      ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
      ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
        ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
      ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ := by positivity
  have hm0 : 0 ≤ |CM| * hh t.2.2 := by positivity
  have hw0 : 0 ≤ |CW| * hh t.2.1 := by positivity
  have hc0 : 0 ≤ Cz * Cp * CH * Cl := by positivity
  have hZG : 0 ≤ Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) *
      Real.exp (-(t.1 + t.2.2) ^ 2) := by positivity
  calc _ ≤ Z ^ (Scales.kernelExponent x y v) * Real.exp 25 * Real.exp (-(t.1 + t.2.2) ^ 2) *
        (|CM| * hh t.2.2) * (|CW| * hh t.2.1) * (Cz * Cp * CH * Cl) := by
        refine mul_le_mul ?_ hP4 hP0 (by positivity)
        refine mul_le_mul ?_ bW nW (by positivity)
        refine mul_le_mul ?_ bM nM (by positivity)
        refine mul_le_mul ?_ le_rfl hG (by positivity)
        exact mul_le_mul le_rfl bE hE0 hZE
    _ = _ := by
        simp only [tripleG, gaussShear]
        ring

private lemma wResidue_majorant_aux (u : D.Row) (hu : u.u = 1) (v₀ : ℝ)
    (hv0 : 1 / 20 ≤ v₀) (hv1 : v₀ ≤ 1) (hv6 : 6 * v₀ ≠ 1) :
    ∃ g : ℝ × ℝ → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧ ∀ Z : ℝ, 2 ≤ Z → ∀ t : ℝ × ℝ,
      ‖wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
          ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) Z‖ ≤
        Z ^ (Scales.kernelExponent Scales.rightLine 1 v₀) * g t := by
  have hq : D.q u = 1 := PrincipalResidueFormulas.q_principal D u hu
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  have hx : Scales.rightLine = 1 + 1 / 10000000 := rfl
  obtain ⟨Cl, hCl0, hCl⟩ := RightHeckeBounds.Llam_inv_norm_le_right D (1 + Scales.contourOffset)
    (by rw [hd]; norm_num)
  obtain ⟨CH, hCH0, hCH⟩ := EulerSubpower.Hu_subpower D (1 / 100) (by norm_num) 1 one_pos
  obtain ⟨Cs, ks, hCs0, hks, hCs⟩ :=
    PrincipalZetaStripGrowth.zetaSCont_strip_polynomial_bound D (6 * v₀) (6 * v₀) (|6 * v₀ - 1|)
      (by linarith) le_rfl (abs_pos.mpr (sub_ne_zero.mpr hv6))
  obtain ⟨CM, hCM⟩ := D.M_vertical_decay v₀ v₀ (by linarith) le_rfl (⌈ks⌉₊ + 2)
  have hA0 : 0 ≤ Cs * 6 ^ ⌈ks⌉₊ := by positivity
  refine ⟨fun t => (‖Spectral.RS D‖ * ‖D.W1Hat 1‖ * Real.exp 25 * |Cs * 6 ^ ⌈ks⌉₊ * CM| *
      CH * Cl) * gaussShear t, gaussShear_integrable.const_mul _, fun t => ?_, ?_⟩
  · have := gaussShear_nonneg t
    positivity
  intro Z hZ t
  have hZ0 : 0 < Z := by linarith
  have hxre : ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I).re = Scales.rightLine := by simp
  have hzre : ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I).re = v₀ := by simp
  have hzim : ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I).im = t.2 := by simp
  have hxgt : 1 < ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I).re := by
    rw [hxre, hx]; norm_num
  have hz6 : 6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hv6 this
  have hpad : (0 : ℝ) ≤ EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  rw [PrincipalResidueFormulas.wResidue_eq D u hu _ _ Z hZ0 hxgt
    (by rw [hzre]; linarith) hz6, PrincipalResidueFormulas.remainingKernel_principal D u hu]
  have hZn : ‖(Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) + ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) - 1 +
      (Scales.smoothingExponent : ℂ) * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I))‖ = Z ^ (Scales.kernelExponent Scales.rightLine 1 v₀) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ0]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.one_re, Complex.one_im]
    unfold Scales.kernelExponent
    ring
  have hEn : ‖Complex.exp ((((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) +
      ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) - 1) ^ 2)‖ =
      Real.exp ((Scales.rightLine + v₀ - 1) ^ 2) * Real.exp (-(t.1 + t.2) ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.one_re, Complex.one_im]
    ring
  have hmem : (((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I, (1 : ℂ),
      (v₀ : ℂ) + (t.2 : ℂ) * Complex.I) : Coordinates) ∈ OmegaStarMargin (1 / 100) := by
    simp only [OmegaStarMargin, Set.mem_setOf_eq, Complex.one_re]
    rw [hxre, hzre, hx]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have bH : ‖Hu D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) 1
      ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)‖ ≤ CH := by
    have := (hCH u _ hmem).2
    rwa [hq, Real.one_rpow, mul_one] at this
  have bL : ‖D.Llam u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ ≤ Cl := by
    have := hCl u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) (by rw [hxre]; exact le_rfl)
    rwa [norm_inv] at this
  have bZ : ‖D.zetaSCont (6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I))‖ ≤
      Cs * 6 ^ ⌈ks⌉₊ * (1 + |t.2|) ^ ⌈ks⌉₊ := by
    have h6re : (6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)).re = 6 * v₀ := by simp
    have h6im : (6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)).im = 6 * t.2 := by simp
    have hsep : |6 * v₀ - 1| ≤ ‖6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) - 1‖ := by
      have := Complex.abs_re_le_norm (6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) - 1)
      simpa using this
    have h1 := hCs _ (by rw [h6re]) (by rw [h6re]) hsep
    rw [h6im] at h1
    have h2 : (1 + |6 * t.2|) ^ ks ≤ (1 + |6 * t.2|) ^ (⌈ks⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (6 * t.2)]) (Nat.le_ceil ks)
    rw [Real.rpow_natCast] at h2
    have h3 : (1 + |6 * t.2|) ^ ⌈ks⌉₊ ≤ (6 * (1 + |t.2|)) ^ ⌈ks⌉₊ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [abs_mul]
      norm_num
      linarith [abs_nonneg t.2]
    rw [mul_pow] at h3
    calc _ ≤ Cs * (1 + |6 * t.2|) ^ ks := h1
      _ ≤ Cs * (6 ^ ⌈ks⌉₊ * (1 + |t.2|) ^ ⌈ks⌉₊) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hCs0.le
      _ = _ := by ring
  have bM : (1 + |t.2|) ^ (⌈ks⌉₊ + 2) * ‖D.M ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)‖ ≤ CM := by
    have := hCM ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) (by rw [hzre]) (by rw [hzre])
    rwa [hzim] at this
  have bMZ : ‖D.M ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)‖ *
      ‖D.zetaSCont (6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I))‖ ≤
      |Cs * 6 ^ ⌈ks⌉₊ * CM| * hh t.2 := by
    apply le_hh
    have hp : (0 : ℝ) < 1 + |t.2| := by positivity
    have nM := norm_nonneg (D.M ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I))
    calc (1 + |t.2|) ^ 2 * (‖D.M ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)‖ *
        ‖D.zetaSCont (6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I))‖)
        ≤ (1 + |t.2|) ^ 2 * (‖D.M ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)‖ *
          (Cs * 6 ^ ⌈ks⌉₊ * (1 + |t.2|) ^ ⌈ks⌉₊)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left bZ nM
      _ = (Cs * 6 ^ ⌈ks⌉₊) * ((1 + |t.2|) ^ (⌈ks⌉₊ + 2) *
          ‖D.M ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)‖) := by ring
      _ ≤ (Cs * 6 ^ ⌈ks⌉₊) * CM := mul_le_mul_of_nonneg_left bM hA0
  have bE : Real.exp ((Scales.rightLine + v₀ - 1) ^ 2) ≤ Real.exp 25 :=
    Real.exp_le_exp.mpr (by rw [hx]; nlinarith)
  have nH := norm_nonneg (Hu D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) 1
      ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I))
  have nL : 0 ≤ ‖D.Llam u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ := by positivity
  have nMZ : 0 ≤ ‖D.M ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)‖ *
      ‖D.zetaSCont (6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I))‖ := by positivity
  have hG : 0 ≤ Real.exp (-(t.1 + t.2) ^ 2) := (Real.exp_pos _).le
  have hE0 : 0 ≤ Real.exp ((Scales.rightLine + v₀ - 1) ^ 2) := (Real.exp_pos _).le
  have hh0 := hh_pos t.2
  have hZE : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine 1 v₀) := Real.rpow_nonneg hZ0.le _
  have hr0 := norm_nonneg (Spectral.RS D)
  have hw0 := norm_nonneg (D.W1Hat 1)
  calc _ = Z ^ (Scales.kernelExponent Scales.rightLine 1 v₀) * (‖Spectral.RS D‖ * ‖D.W1Hat 1‖ *
        (Real.exp ((Scales.rightLine + v₀ - 1) ^ 2) * Real.exp (-(t.1 + t.2) ^ 2)) *
        (‖D.M ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)‖ *
          ‖D.zetaSCont (6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I))‖) *
        ‖Hu D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) 1
          ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)‖ *
        ‖D.Llam u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹) := by
        simp only [norm_mul, norm_div, hZn, hEn]
        rw [div_eq_mul_inv]
        ring
    _ ≤ Z ^ (Scales.kernelExponent Scales.rightLine 1 v₀) * (‖Spectral.RS D‖ * ‖D.W1Hat 1‖ *
        (Real.exp 25 * Real.exp (-(t.1 + t.2) ^ 2)) * (|Cs * 6 ^ ⌈ks⌉₊ * CM| * hh t.2) *
        CH * Cl) := by
        refine mul_le_mul_of_nonneg_left ?_ hZE
        refine mul_le_mul ?_ bL nL (by positivity)
        refine mul_le_mul ?_ bH nH (by positivity)
        refine mul_le_mul ?_ bMZ nMZ (by positivity)
        exact mul_le_mul le_rfl (mul_le_mul bE le_rfl hG (by positivity)) (by positivity)
          (by positivity)
    _ = _ := by
        simp only [gaussShear]
        ring

theorem wResidue_majorant_z (u : D.Row) (hu : u.u = 1) :
    ∃ g : ℝ × ℝ → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧ ∀ Z : ℝ, 2 ≤ Z → ∀ t : ℝ × ℝ,
      ‖wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
          (((1 / 20 : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z‖ ≤
        Z ^ (Scales.kernelExponent Scales.rightLine 1 (1 / 20)) * g t :=
  wResidue_majorant_aux D u hu (1 / 20) le_rfl (by norm_num) (by norm_num)

theorem wResidue_majorant_w (u : D.Row) (hu : u.u = 1) :
    ∃ g : ℝ × ℝ → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧ ∀ Z : ℝ, 2 ≤ Z → ∀ t : ℝ × ℝ,
      ‖wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
          (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z‖ ≤
        Z ^ (Scales.kernelExponent Scales.rightLine 1 (1 / 6 + Scales.contourOffset)) * g t :=
  wResidue_majorant_aux D u hu (1 / 6 + Scales.contourOffset) (by unfold Scales.contourOffset; norm_num)
    (by unfold Scales.contourOffset; norm_num) (by unfold Scales.contourOffset; norm_num)

private lemma wResidue_integrable_aux (u : D.Row) (hu : u.u = 1) (v₀ : ℝ)
    (hv0 : 1 / 20 ≤ v₀) (hv1 : v₀ ≤ 1) (hv6 : 6 * v₀ ≠ 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    Integrable (fun t : ℝ × ℝ =>
      wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
        ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) Z) := by
  obtain ⟨g, hg, hg0, hb⟩ := wResidue_majorant_aux D u hu v₀ hv0 hv1 hv6
  refine Integrable.mono' (hg.const_mul (Z ^ (Scales.kernelExponent Scales.rightLine 1 v₀))) ?_
    (Filter.Eventually.of_forall fun t => hb Z hZ t)
  apply Continuous.aestronglyMeasurable
  have hZ0 : 0 < Z := by linarith
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ0.ne'
  have hx : Scales.rightLine = 1 + 1 / 10000000 := rfl
  have hξ : Continuous (fun t : ℝ × ℝ => (Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) := by
    fun_prop
  have hz : Continuous (fun t : ℝ × ℝ => (v₀ : ℂ) + (t.2 : ℂ) * Complex.I) := by fun_prop
  have hξre : ∀ t : ℝ × ℝ, ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I).re = Scales.rightLine :=
    fun t => by simp
  have hzre : ∀ t : ℝ × ℝ, ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I).re = v₀ := fun t => by simp
  have hz6re : ∀ t : ℝ × ℝ, (6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)).re = 6 * v₀ :=
    fun t => by simp
  have hx1 : ∀ t : ℝ × ℝ, 1 < ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I).re :=
    fun t => by rw [hξre, hx]; norm_num
  have hxne : ∀ t : ℝ × ℝ, ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) ≠ 1 := fun t h => by
    have := hx1 t
    rw [h] at this
    simp at this
  have hz6 : ∀ t : ℝ × ℝ, 6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) ≠ 1 := fun t h => by
    have := congrArg Complex.re h
    rw [hz6re] at this
    simp at this
    exact hv6 this
  have hpad : (0 : ℝ) ≤ EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  have hfun : (fun t : ℝ × ℝ => wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
        ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) Z) = fun t : ℝ × ℝ =>
      Spectral.RS D * D.W1Hat 1 * PrincipalResidueFormulas.remainingKernel D u
        ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) Z := by
    funext t
    exact PrincipalResidueFormulas.wResidue_eq D u hu _ _ Z hZ0 (hx1 t)
      (by rw [hzre]; linarith) (hz6 t)
  rw [hfun]
  refine continuous_const.mul ?_
  simp_rw [PrincipalResidueFormulas.remainingKernel_principal D u hu]
  have hpow : Continuous (fun t : ℝ × ℝ => (Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) +
      ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) - 1 +
      (Scales.smoothingExponent : ℂ) * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hZc)
  have hexp : Continuous (fun t : ℝ × ℝ => Complex.exp ((((Scales.rightLine : ℂ) + (t.1 : ℂ) *
      Complex.I) + ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I) - 1) ^ 2)) := by fun_prop
  have hM : Continuous (fun t : ℝ × ℝ => D.M ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)) :=
    D.M_differentiableOn.continuousOn.comp_continuous hz
      (fun t => by simp only [Set.mem_setOf_eq]; rw [hzre]; linarith)
  have hζ : Continuous (fun t : ℝ × ℝ =>
      D.zetaSCont (6 * ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I))) :=
    (PrincipalResidueFormulas.zetaSCont_analytic D).continuousOn.comp_continuous
      (by fun_prop) (fun t => ⟨by simp only [Set.mem_setOf_eq]; rw [hz6re]; linarith,
        hz6 t⟩)
  have hmem : ∀ t : ℝ × ℝ, (((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I, (1 : ℂ),
      (v₀ : ℂ) + (t.2 : ℂ) * Complex.I) : Coordinates) ∈ OmegaStarMargin (1 / 100) := by
    intro t
    simp only [OmegaStarMargin, Set.mem_setOf_eq, Complex.one_re]
    rw [hξre, hzre, hx]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hHu : Continuous (fun t : ℝ × ℝ => Hu D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I) 1
      ((v₀ : ℂ) + (t.2 : ℂ) * Complex.I)) :=
    (EulerDomain.Hu_normal_convergence D u).2.2.1.continuousOn.comp_continuous
      (f := fun t : ℝ × ℝ => (((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I, (1 : ℂ),
        (v₀ : ℂ) + (t.2 : ℂ) * Complex.I) : Coordinates)) (by fun_prop)
      (fun t => OmegaStarMargin_subset (1 / 100) (by norm_num) (hmem t))
  have hL : Continuous (fun t : ℝ × ℝ => D.Llam u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)) :=
    (D.Llam_analyticOnNhd u).continuousOn.comp_continuous hξ
      (fun t => ⟨by simp only [Set.mem_setOf_eq]; linarith [hx1 t], hxne t⟩)
  exact ((hpow.mul hexp).mul hM).mul
    ((hζ.mul hHu).div hL (fun t => RightHeckeBounds.Llam_ne_zero_of_one_lt D u _ (hx1 t)))

theorem wResidue_integrable_z (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    Integrable (fun t : ℝ × ℝ =>
      wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
        (((1 / 20 : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) :=
  wResidue_integrable_aux D u hu (1 / 20) le_rfl (by norm_num) (by norm_num) Z hZ

end

end DedekindZetaZeroFree.Quantitative.PrincipalKernelMajorants

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.ResidueIntegrability
section







namespace DedekindZetaZeroFree.Quantitative.PrincipalResidueIntegrability

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem consequences (Fn : ℝ → ℝ × ℝ → ℂ) (E : ℝ)
    (g : ℝ × ℝ → ℝ) (hg : Integrable g) (hg0 : ∀ p, 0 ≤ g p)
    (hc : ∀ Z : ℝ, 2 ≤ Z → Continuous (Fn Z))
    (hb : ∀ Z : ℝ, 2 ≤ Z → ∀ p, ‖Fn Z p‖ ≤ Z ^ E * g p) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      Integrable (Fn Z) ∧
      Integrable (fun t : ℝ => NormalizedFubiniMajorant.c * ∫ s : ℝ, Fn Z (t, s)) ∧
      ‖NormalizedFubiniMajorant.c * ∫ t : ℝ, NormalizedFubiniMajorant.c * ∫ s : ℝ, Fn Z (t, s)‖
        ≤ C * Z ^ E := by
  refine ⟨((2 * Real.pi)⁻¹) ^ 2 * (∫ p, g p) + 1, ?_, ?_⟩
  · have : 0 ≤ ∫ p, g p := integral_nonneg hg0
    positivity
  intro Z hZ
  have hZ0 : 0 ≤ Z ^ E := Real.rpow_nonneg (by linarith) _
  have hb' : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ‖Fn Z p‖ ≤ Z ^ E * g p :=
    Filter.Eventually.of_forall (hb Z hZ)
  refine ⟨NormalizedFubiniMajorant.integrable_of_majorant2_continuous _ (hc Z hZ) g hg _
    (hb Z hZ), NormalizedFubiniMajorant.outer_integrable2 _ (hc Z hZ).aestronglyMeasurable g hg _
    hb', ?_⟩
  refine (NormalizedFubiniMajorant.norm_double_le _ (hc Z hZ).aestronglyMeasurable g hg _ hZ0
    hb').trans ?_
  have : 0 ≤ ∫ p, g p := integral_nonneg hg0
  have h2 : 0 ≤ ((2 * Real.pi)⁻¹) ^ 2 := by positivity
  nlinarith [mul_nonneg (mul_nonneg h2 this) hZ0]

private def bodyR (u : D.Row) (ξ z : ℂ) (Z : ℝ) : ℂ :=
  (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z) *
    Complex.exp ((ξ + z - 1) ^ 2) * D.M z *
      (D.zetaSCont (6 * z) * EulerDomain.Hu D u ξ 1 z / D.Llam u ξ)

private theorem wResidue_eq_bodyR (u : D.Row) (hu : u.u = 1) (ξ z : ℂ) (Z : ℝ) (hZ : 2 ≤ Z)
    (hξ : 1 < ξ.re) (hz : 1 / 20 - EulerDomain.pad ≤ z.re) (hz6 : 6 * z ≠ 1) :
    wResidueLocal D u ξ z Z = Spectral.RS D * D.W1Hat 1 * bodyR D u ξ z Z := by
  rw [PrincipalResidueFormulas.wResidue_eq D u hu ξ z Z (by linarith) hξ hz hz6,
    PrincipalResidueFormulas.remainingKernel_principal D u hu]
  rfl

private theorem abstract_slice (H : ℂ → ℂ → ℂ → ℂ) (ξ z : ℂ)
    (hd : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => H p.1 p.2.1 p.2.2) (ξ, 1, z)) :
    ContinuousAt (fun p : ℂ × ℂ => H p.1 1 p.2) (ξ, z) := by
  have hc : ContinuousAt (fun p : ℂ × ℂ => ((p.1, (1 : ℂ), p.2) : ℂ × ℂ × ℂ)) (ξ, z) := by
    fun_prop
  exact ContinuousAt.comp (g := fun p : ℂ × ℂ × ℂ => H p.1 p.2.1 p.2.2)
    (f := fun p : ℂ × ℂ => ((p.1, (1 : ℂ), p.2) : ℂ × ℂ × ℂ)) hd.continuousAt hc

private theorem abstract_comp {α : Type*} [TopologicalSpace α] (G : ℂ × ℂ → ℂ) (g : α → ℂ × ℂ)
    (a : α) (hG : ContinuousAt G (g a)) (hg : ContinuousAt g a) : ContinuousAt (fun t => G (g t)) a :=
  ContinuousAt.comp hG hg

set_option maxHeartbeats 1000000 in
private theorem bodyR_continuousAt (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z)
    (ξ z : ℂ) (hξ : 1 < ξ.re) (hz : 1 / 20 - EulerDomain.pad ≤ z.re) (hz0 : 0 < z.re)
    (hz6 : 6 * z ≠ 1) :
    ContinuousAt (fun p : ℂ × ℂ => bodyR D u p.1 p.2 Z) (ξ, z) := by
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hMopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar := by
    simp only [EulerDomain.OmegaStar, Set.mem_setOf_eq, Complex.one_re]
    simp only [EulerDomain.pad] at hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have h1 : ContinuousAt (fun p : ℂ × ℂ =>
      (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + p.1 - 1 + (Scales.smoothingExponent : ℂ) * p.2)) (ξ, z) :=
    ContinuousAt.const_cpow (by fun_prop) (Or.inl hZc)
  have h2 : ContinuousAt (fun p : ℂ × ℂ => Complex.exp ((p.1 + p.2 - 1) ^ 2)) (ξ, z) :=
    (by fun_prop : Continuous fun p : ℂ × ℂ => Complex.exp ((p.1 + p.2 - 1) ^ 2)).continuousAt
  have hM : ContinuousAt D.M z :=
    (D.M_differentiableOn.differentiableAt (hMopen.mem_nhds hz0)).continuousAt
  have h3 : ContinuousAt (fun p : ℂ × ℂ => D.M p.2) (ξ, z) := hM.comp_of_eq continuousAt_snd rfl
  have h6z : (6 * z) ∈ ({s : ℂ | (0 : ℝ) < s.re} \ {(1 : ℂ)}) :=
    ⟨by
      have hre : (6 * z).re = 6 * z.re := by simp
      show (0 : ℝ) < (6 * z).re
      rw [hre]; linarith, fun h => hz6 h⟩
  have hζA : ContinuousAt D.zetaSCont (6 * z) :=
    (PrincipalResidueFormulas.zetaSCont_analytic D (6 * z) h6z).continuousAt
  have h6 : ContinuousAt (fun p : ℂ × ℂ => 6 * p.2) (ξ, z) := continuousAt_const.mul continuousAt_snd
  have h4 : ContinuousAt (fun p : ℂ × ℂ => D.zetaSCont (6 * p.2)) (ξ, z) :=
    hζA.comp_of_eq h6 rfl
  have hHc : ContinuousAt (fun p : ℂ × ℂ => EulerDomain.Hu D u p.1 1 p.2) (ξ, z) := by
    have hd : DifferentiableAt ℂ
        (fun p : ℂ × ℂ × ℂ => EulerDomain.Hu D u p.1 p.2.1 p.2.2) (ξ, 1, z) :=
      (EulerDomain.Hu_normal_convergence D u).2.2.1.differentiableAt
        (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
    exact abstract_slice (EulerDomain.Hu D u) ξ z hd
  have hLne : D.Llam u ξ ≠ 0 := RightHeckeBounds.Llam_ne_zero_of_one_lt D u ξ hξ
  have hL : ContinuousAt (fun p : ℂ × ℂ => D.Llam u p.1) (ξ, z) := by
    have hξA : ξ ∈ ({s : ℂ | (0 : ℝ) < s.re} \ {(1 : ℂ)}) :=
      ⟨by show (0 : ℝ) < ξ.re; linarith, fun h => by
        have h' : ξ = 1 := h
        rw [h'] at hξ; norm_num at hξ⟩
    have hcz : ContinuousAt (fun p : ℂ × ℂ => D.zetaSCont p.1) (ξ, z) :=
      (PrincipalResidueFormulas.zetaSCont_analytic D ξ hξA).continuousAt.comp_of_eq continuousAt_fst rfl
    refine hcz.congr ?_
    have hopen : IsOpen {p : ℂ × ℂ | 1 < p.1.re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
    filter_upwards [hopen.mem_nhds hξ] with q hq
    have hq' : 1 < q.1.re := hq
    show D.zetaSCont q.1 = D.Llam u q.1
    exact (PrincipalResidueFormulas.Llam_principal_eq D u hu q.1 (by linarith)
      (by intro h; rw [h] at hq'; norm_num at hq')).symm
  have hdiv : ContinuousAt (fun p : ℂ × ℂ =>
      D.zetaSCont (6 * p.2) * EulerDomain.Hu D u p.1 1 p.2 / D.Llam u p.1) (ξ, z) :=
    (h4.mul hHc).div hL hLne
  exact ((h1.mul h2).mul h3).mul hdiv

set_option maxHeartbeats 1000000 in

private theorem wResidue_line_continuous (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z)
    (c : ℝ) (hc : 1 / 20 - EulerDomain.pad ≤ c) (hc0 : 0 < c) (hc6 : 6 * c ≠ 1) :
    Continuous (fun t : ℝ × ℝ =>
      wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
        (((c : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) := by
  have hξ : ∀ t : ℝ × ℝ, 1 < ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I).re := by
    intro t
    norm_num [Scales.rightLine, Scales.contourOffset]
  have hz : ∀ t : ℝ × ℝ, 1 / 20 - EulerDomain.pad ≤ (((c : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I).re := by
    intro t
    simpa using hc
  have hz0 : ∀ t : ℝ × ℝ, 0 < (((c : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I).re := by
    intro t
    simpa using hc0
  have hz6 : ∀ t : ℝ × ℝ, 6 * (((c : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) ≠ 1 := by
    intro t h
    have := congrArg Complex.re h
    norm_num at this
    apply hc6
    linarith
  have hc' : Continuous (fun t : ℝ × ℝ =>
      (((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I), (((c : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I))) := by
    fun_prop
  have hf : Continuous (fun t : ℝ × ℝ => Spectral.RS D * D.W1Hat 1 *
      bodyR D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
        (((c : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) := by
    refine continuous_iff_continuousAt.2 fun t => ContinuousAt.mul continuousAt_const ?_
    exact abstract_comp (fun p : ℂ × ℂ => bodyR D u p.1 p.2 Z)
      (fun t : ℝ × ℝ => (((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I),
        (((c : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I))) t
      (bodyR_continuousAt D u hu Z hZ ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
        (((c : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) (hξ t) (hz t) (hz0 t) (hz6 t))
      hc'.continuousAt
  exact hf.congr (fun t => (wResidue_eq_bodyR D u hu _ _ Z hZ (hξ t) (hz t) (hz6 t)).symm)

theorem wResidue_continuous_z (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    Continuous (fun t : ℝ × ℝ =>
      wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
        (((1 / 20 : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) :=
  wResidue_line_continuous D u hu Z hZ (1 / 20) (by norm_num [EulerDomain.pad])
    (by norm_num) (by norm_num)

theorem wResidue_continuous_w (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    Continuous (fun t : ℝ × ℝ =>
      wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) :=
  wResidue_line_continuous D u hu Z hZ (1 / 6 + Scales.contourOffset)
    (by norm_num [EulerDomain.pad, Scales.contourOffset]) (by norm_num [Scales.contourOffset])
    (by norm_num [Scales.contourOffset])

theorem residue_integrability_z (u : D.Row) (hu : u.u = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      Continuous (fun t : ℝ × ℝ =>
        wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
          (((1 / 20 : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) ∧
      Integrable (fun t : ℝ × ℝ =>
        wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
          (((1 / 20 : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) ∧
      Integrable (fun t : ℝ =>
        comparisonVerticalIntegral (1 / 20)
          (fun z => wResidueLocal D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) z Z)) ∧
      ‖comparisonVerticalIntegral Scales.rightLine (fun ξ =>
          comparisonVerticalIntegral (1 / 20) (fun z => wResidueLocal D u ξ z Z))‖ ≤
        C * Z ^ (Scales.kernelExponent Scales.rightLine 1 (1 / 20)) := by
  obtain ⟨g, hg, hg0, hb⟩ := PrincipalKernelMajorants.wResidue_majorant_z D u hu
  obtain ⟨C, hC, h⟩ := consequences
    (fun Z t => wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
      (((1 / 20 : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) _ g hg hg0
    (fun Z hZ => wResidue_continuous_z D u hu Z hZ) (fun Z hZ p => hb Z hZ p)
  refine ⟨C, hC, fun Z hZ => ⟨wResidue_continuous_z D u hu Z hZ, ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := h Z hZ
  exact ⟨h1, h2, h3⟩

theorem residue_integrability_w (u : D.Row) (hu : u.u = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      Continuous (fun t : ℝ × ℝ =>
        wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
          (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) ∧
      Integrable (fun t : ℝ × ℝ =>
        wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
          (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) ∧
      Integrable (fun t : ℝ =>
        comparisonVerticalIntegral (1 / 6 + Scales.contourOffset)
          (fun z => wResidueLocal D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) z Z)) ∧
      ‖comparisonVerticalIntegral Scales.rightLine (fun ξ =>
          comparisonVerticalIntegral (1 / 6 + Scales.contourOffset)
            (fun z => wResidueLocal D u ξ z Z))‖ ≤
        C * Z ^ (Scales.kernelExponent Scales.rightLine 1 (1 / 6 + Scales.contourOffset)) := by
  obtain ⟨g, hg, hg0, hb⟩ := PrincipalKernelMajorants.wResidue_majorant_w D u hu
  obtain ⟨C, hC, h⟩ := consequences
    (fun Z t => wResidueLocal D u ((Scales.rightLine : ℂ) + (t.1 : ℂ) * Complex.I)
      (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t.2 : ℂ) * Complex.I) Z) _ g hg hg0
    (fun Z hZ => wResidue_continuous_w D u hu Z hZ) (fun Z hZ p => hb Z hZ p)
  refine ⟨C, hC, fun Z hZ => ⟨wResidue_continuous_w D u hu Z hZ, ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := h Z hZ
  exact ⟨h1, h2, h3⟩

end

end DedekindZetaZeroFree.Quantitative.PrincipalResidueIntegrability

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.StripDefinitions
section






namespace DedekindZetaZeroFree.Quantitative.PrincipalStripBasicDefinitions

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions Set Filter Complex
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def DecayOn (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C T0 : ℝ, ∀ x ∈ Icc a b, ∀ y : ℝ, T0 ≤ |y| →
    ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ (-B)

def kern (u : D.Row) (Z : ℝ) (ξ w z : ℂ) : ℂ := kernelWith D (rowContLocal D) u ξ w z Z

def Iz (u : D.Row) (Z v : ℝ) (ξ w : ℂ) : ℂ :=
  comparisonVerticalIntegral v (fun z => kern D u Z ξ w z)

def Iwz (u : D.Row) (Z y v : ℝ) (ξ : ℂ) : ℂ :=
  comparisonVerticalIntegral y (fun w => Iz D u Z v ξ w)

end

end DedekindZetaZeroFree.Quantitative.PrincipalStripBasicDefinitions

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.RightKernelBound
section







namespace DedekindZetaZeroFree.Quantitative.PrincipalRightKernelBound31

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions DedekindZetaZeroFree.Quantitative.PrincipalStripBasicDefinitions
  DedekindZetaZeroFree.Quantitative.EulerDomain
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private lemma re_line (v s : ℝ) : ((v : ℂ) + (s : ℂ) * Complex.I).re = v := by simp

private lemma kern_norm (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 0 < Z) (ξ w z : ℂ) :
    ‖kern D u Z ξ w z‖ =
      Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * z.re + Scales.yExponent * (w.re - 1)) *
        ‖Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w‖ *
        (‖D.zetaSCont (6 * z)‖ * ‖D.Lpsi u w‖ * ‖EulerDomain.Hu D u ξ w z‖ *
          ‖D.Llam u ξ‖⁻¹) := by
  have hqc : ((D.q u : ℝ) : ℂ) = 1 := by
    rw [PrincipalResidueFormulas.q_principal D u hu]; simp
  have hZn : ∀ c : ℂ, ‖(Z : ℂ) ^ c‖ = Z ^ c.re :=
    fun c => Complex.norm_cpow_eq_rpow_re_of_pos hZ c
  have hre : ((((Scales.xExponent / 2 : ℝ) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
      (Scales.yExponent : ℂ) * (w - 1)).re) =
      Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * z.re + Scales.yExponent * (w.re - 1) := by
    simp [Complex.mul_re]
  have e : kern D u Z ξ w z =
      (Z : ℂ) ^ ((((Scales.xExponent / 2 : ℝ) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
        (Scales.yExponent : ℂ) * (w - 1))) *
        (Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w) *
        (D.zetaSCont (6 * z) * D.Lpsi u w * EulerDomain.Hu D u ξ w z * (D.Llam u ξ)⁻¹) := by
    unfold kern kernelWith rowContLocal
    rw [hqc, Complex.one_cpow]
    ring
  rw [e]
  simp only [norm_mul, norm_inv, hZn, hre] <;> ring

private lemma kern_bound (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ ξ w z : ℂ, Scales.rightLine - Scales.contourOffset / 2 ≤ ξ.re → ξ.re ≤ 5 →
      Scales.rightLine - Scales.contourOffset / 2 ≤ w.re → w.re ≤ 5 → z.re = 1 / 6 + Scales.contourOffset →
        ‖kern D u Z ξ w z‖ ≤ Cc * ‖Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w‖ := by
  have hq : D.q u = 1 := PrincipalResidueFormulas.q_principal D u hu
  have hx : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  have hZ0 : 0 < Z := by linarith
  obtain ⟨Cz, hCz0, hCz⟩ := RightHeckeBounds.zetaSCont_norm_le_right D (1 + 6 * Scales.contourOffset)
    (by rw [hd]; norm_num)
  obtain ⟨Cp, hCp0, hCp⟩ := RightHeckeBounds.Lpsi_norm_le_right D (1 + Scales.contourOffset / 2)
    (by rw [hd]; norm_num)
  obtain ⟨Cl, hCl0, hCl⟩ := RightHeckeBounds.Llam_inv_norm_le_right D (1 + Scales.contourOffset / 2)
    (by rw [hd]; norm_num)
  obtain ⟨CH, hCH0, hCH⟩ := EulerSubpower.Hu_subpower D (1 / 100) (by norm_num) 1 one_pos
  set Mx : ℝ := |Scales.xExponent / 2| + 5 + |Scales.smoothingExponent * (1 / 6 + Scales.contourOffset)| + |Scales.yExponent| * 4 with hMx
  refine ⟨Z ^ Mx * (Cz * Cp * CH * Cl), by positivity, ?_⟩
  intro ξ w z hξ1 hξ5 hw1 hw5 hz
  rw [kern_norm D u hu Z hZ0 ξ w z]
  have h6re : (6 * z).re = 6 * z.re := by simp [Complex.mul_re]
  have bZ : ‖D.zetaSCont (6 * z)‖ ≤ Cz := hCz _ (by rw [h6re, hz]; linarith)
  have bP : ‖D.Lpsi u w‖ ≤ Cp := hCp u _ (by rw [hx] at hw1; linarith)
  have bL : ‖D.Llam u ξ‖⁻¹ ≤ Cl := by
    have := hCl u ξ (by rw [hx] at hξ1; linarith)
    rwa [norm_inv] at this
  have hmem : ((ξ, w, z) : Coordinates) ∈ OmegaStarMargin (1 / 100) := by
    simp only [OmegaStarMargin, Set.mem_setOf_eq]
    rw [hz]
    rw [hx, hd] at hξ1 hw1
    rw [hd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have bH : ‖EulerDomain.Hu D u ξ w z‖ ≤ CH := by
    have := (hCH u _ hmem).2
    rwa [hq, Real.one_rpow, mul_one] at this
  have nZ := norm_nonneg (D.zetaSCont (6 * z))
  have nP := norm_nonneg (D.Lpsi u w)
  have nH := norm_nonneg (EulerDomain.Hu D u ξ w z)
  have nL : 0 ≤ ‖D.Llam u ξ‖⁻¹ := by positivity
  have hP4 : ‖D.zetaSCont (6 * z)‖ * ‖D.Lpsi u w‖ * ‖EulerDomain.Hu D u ξ w z‖ *
      ‖D.Llam u ξ‖⁻¹ ≤ Cz * Cp * CH * Cl :=
    mul_le_mul (mul_le_mul (mul_le_mul bZ bP nP hCz0.le) bH nH (by positivity)) bL nL
      (by positivity)
  have hP0 : 0 ≤ ‖D.zetaSCont (6 * z)‖ * ‖D.Lpsi u w‖ * ‖EulerDomain.Hu D u ξ w z‖ *
      ‖D.Llam u ξ‖⁻¹ := by positivity
  have hy1 : 1 ≤ w.re := by rw [hx, hd] at hw1; linarith
  have hb4 : |Scales.yExponent * (w.re - 1)| ≤ |Scales.yExponent| * 4 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hξ0 : 0 ≤ ξ.re := by rw [hx, hd] at hξ1; linarith
  have hZe : Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * z.re + Scales.yExponent * (w.re - 1)) ≤ Z ^ Mx := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have b1 := le_abs_self (Scales.xExponent / 2)
    have b3 := le_abs_self (Scales.smoothingExponent * (1 / 6 + Scales.contourOffset))
    have b5 := le_abs_self (Scales.yExponent * (w.re - 1))
    rw [hz, hMx]
    linarith
  have hZE : 0 ≤ Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * z.re + Scales.yExponent * (w.re - 1)) :=
    Real.rpow_nonneg hZ0.le _
  have hW0 := norm_nonneg (Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w)
  have hc0 : 0 ≤ Cz * Cp * CH * Cl := by positivity
  calc _ ≤ Z ^ Mx * ‖Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w‖ *
        (Cz * Cp * CH * Cl) := by
        refine mul_le_mul ?_ hP4 hP0 (by positivity)
        exact mul_le_mul_of_nonneg_right hZe hW0
    _ = _ := by ring

theorem kern_differentiableOn (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 0 < Z) :
    DifferentiableOn ℂ (fun p : Coordinates => kern D u Z p.1 p.2.1 p.2.2)
      ((paddedBox₂ ∩ {p : Coordinates | Scales.rightLine - Scales.contourOffset / 2 < p.1.re} ∩
        {p : Coordinates | 1 / 6 + Scales.contourOffset / 2 < p.2.2.re}) \ {p : Coordinates | p.2.1 = 1}) :=
  PrincipalKernelMajorants.kernel_analytic_paddedBox₂ D u hu Z hZ

theorem kernel_weight_bound_strip (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ ξ : ℂ, Scales.rightLine - Scales.contourOffset / 2 ≤ ξ.re → ξ.re ≤ 5 →
      ∀ y : ℝ, Scales.rightLine - Scales.contourOffset / 2 ≤ y → y ≤ 5 → ∀ s t : ℝ,
        ‖kern D u Z ξ ((y : ℂ) + (t : ℂ) * Complex.I)
            (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ ≤
          Cc * WeightConvolution.weightModulus D ξ (1 / 6 + Scales.contourOffset) y (s, t) := by
  obtain ⟨Cc, hCc, h⟩ := kern_bound D u hu Z hZ
  refine ⟨Cc, hCc, fun ξ h1 h2 y hy1 hy2 s t => ?_⟩
  exact h ξ _ _ h1 h2 (by rw [re_line]; exact hy1) (by rw [re_line]; exact hy2) (by exact re_line _ _)

theorem kernel_weight_bound (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∃ k : ℝ, 0 ≤ k ∧
      ∀ ξ : ℂ, Scales.rightLine - Scales.contourOffset / 2 ≤ ξ.re → ξ.re ≤ 5 → ∀ s t : ℝ,
        ‖kern D u Z ξ ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I)
            (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ ≤
          Cc * WeightConvolution.weightModulus D ξ (1 / 6 + Scales.contourOffset) Scales.rightLine (s, t) *
            (2 + |s| + |t| + |ξ.im|) ^ k := by
  obtain ⟨Cc, hCc, h⟩ := kernel_weight_bound_strip D u hu Z hZ
  refine ⟨Cc, hCc, 0, le_rfl, fun ξ h1 h2 s t => ?_⟩
  have hx : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  have := h ξ h1 h2 Scales.rightLine (by rw [hx, hd]; norm_num) (by rw [hx, hd]; norm_num) s t
  simpa using this

theorem kernel_factor_bound (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ w z : ℂ, Scales.rightLine ≤ ξ.re → ξ.re ≤ 4 →
      Scales.rightLine - Scales.contourOffset / 2 ≤ w.re → w.re ≤ 5 → z.re = 1 / 6 + Scales.contourOffset →
        ‖kern D u Z ξ w z‖ ≤
          C * ‖D.W1Hat w‖ * ‖D.M z‖ * Real.exp (-(ξ.im + z.im) ^ 2) := by
  obtain ⟨Cc, hCc, h⟩ := kern_bound D u hu Z hZ
  refine ⟨Cc * Real.exp 25, by positivity, fun ξ w z h1 h2 h3 h4 h5 => ?_⟩
  have hx : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  have hb := h ξ w z (by linarith) (by linarith) h3 h4 h5
  have hre : ((ξ + z - 1) ^ 2).re = (ξ.re + z.re - 1) ^ 2 - (ξ.im + z.im) ^ 2 := by
    simp [pow_two, Complex.mul_re] <;> ring
  have hE : ‖Complex.exp ((ξ + z - 1) ^ 2)‖ ≤
      Real.exp 25 * Real.exp (-(ξ.im + z.im) ^ 2) := by
    have e1 : ‖Complex.exp ((ξ + z - 1) ^ 2)‖ =
        Real.exp ((ξ.re + z.re - 1) ^ 2) * Real.exp (-(ξ.im + z.im) ^ 2) := by
      rw [Complex.norm_exp, hre, ← Real.exp_add]
      congr 1
      try ring
    rw [e1]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    rw [h5, hd]
    rw [hx, hd] at h1
    have hlo : 0 ≤ ξ.re + (1 / 6 + 1 / 10000000) - 1 := by linarith
    have hhi : ξ.re + (1 / 6 + 1 / 10000000) - 1 ≤ 5 := by linarith
    nlinarith [mul_nonneg hlo (sub_nonneg.2 hhi)]
  rw [norm_mul, norm_mul] at hb
  have nM := norm_nonneg (D.M z)
  have nW := norm_nonneg (D.W1Hat w)
  calc _ ≤ _ := hb
    _ ≤ Cc * ((Real.exp 25 * Real.exp (-(ξ.im + z.im) ^ 2)) * ‖D.M z‖ * ‖D.W1Hat w‖) := by
        gcongr
    _ = _ := by ring

end

end DedekindZetaZeroFree.Quantitative.PrincipalRightKernelBound31

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.PointwiseDecay
section








namespace DedekindZetaZeroFree.Quantitative.PrincipalPointwiseDecay

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions Set Filter Complex
  DedekindZetaZeroFree.Quantitative.PrincipalStripBasicDefinitions
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem decay_main (f h ζ : ℂ → ℂ) (a b T K C' k : ℝ) (hk : 0 ≤ k) (hC' : 0 ≤ C') (hK : 0 ≤ K)
    (hh : ∀ m : ℕ, ∃ C, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → T ≤ |z.im| →
      (1 + |z.im|) ^ m * ‖h z‖ ≤ C)
    (hz : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → T ≤ |z.im| → ‖ζ z‖ ≤ C' * (1 + |z.im|) ^ k)
    (hf : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → T ≤ |z.im| → ‖f z‖ ≤ K * (‖h z‖ * ‖ζ z‖)) :
    DecayOn f a b := by
  intro B hB
  set N : ℕ := ⌈k⌉₊ with hN
  set M : ℕ := ⌈B⌉₊ with hM
  obtain ⟨C0, hC0⟩ := hh (M + N)
  refine ⟨max (K * C' * C0) 0, T, fun x hx y hy => ?_⟩
  have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  have h1 := hf _ (by rw [hre]; exact hx.1) (by rw [hre]; exact hx.2) (by rw [him]; exact hy)
  have h2 := hz _ (by rw [hre]; exact hx.1) (by rw [hre]; exact hx.2) (by rw [him]; exact hy)
  have h3 := hC0 _ (by rw [hre]; exact hx.1) (by rw [hre]; exact hx.2) (by rw [him]; exact hy)
  rw [him] at h2 h3
  set z := (x : ℂ) + (y : ℂ) * I
  have hy1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hpos : 0 < 1 + |y| := by linarith
  have hkN : (1 + |y|) ^ k ≤ (1 + |y|) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (Nat.le_ceil k)
  rw [Real.rpow_natCast] at hkN
  have hBM : (1 + |y|) ^ (-B) ≥ ((1 + |y|) ^ M)⁻¹ := by
    rw [Real.rpow_neg hpos.le, ge_iff_le]
    apply inv_anti₀ (by positivity)
    calc (1 + |y|) ^ B ≤ (1 + |y|) ^ (M : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hy1 (Nat.le_ceil B)
      _ = (1 + |y|) ^ M := Real.rpow_natCast _ _

  have h4 : (1 + |y|) ^ M * ‖f z‖ ≤ K * C' * C0 := by
    have e1 : (1 + |y|) ^ M * ‖f z‖ ≤ (1 + |y|) ^ M * (K * (‖h z‖ * (C' * (1 + |y|) ^ N))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (hkN) hC')) (norm_nonneg _)
    refine e1.trans ?_
    have : (1 + |y|) ^ M * (K * (‖h z‖ * (C' * (1 + |y|) ^ N))) =
        K * C' * ((1 + |y|) ^ (M + N) * ‖h z‖) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : ‖f z‖ ≤ max (K * C' * C0) 0 * ((1 + |y|) ^ M)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖f z‖ * (1 + |y|) ^ M = (1 + |y|) ^ M * ‖f z‖ := by ring
      _ ≤ K * C' * C0 := h4
      _ ≤ _ := le_max_left _ _
  exact h5.trans (mul_le_mul_of_nonneg_left hBM (le_max_right _ _))

theorem Hu_bound (u : D.Row) : ∃ CH : ℝ, 0 ≤ CH ∧ ∀ ξ w z : ℂ,
    ((Scales.rightLine ≤ ξ.re ∧ 9 / 10 ≤ w.re ∧ 1 / 6 + Scales.contourOffset ≤ z.re) ∨
      (Scales.rightLine ≤ ξ.re ∧ 1 ≤ w.re ∧ 1 / 20 ≤ z.re)) →
    ‖EulerDomain.Hu D u ξ w z‖ ≤ CH := by
  obtain ⟨C, _, h⟩ := EulerSubpower.Hu_subpower_boxes D 1 one_pos
  refine ⟨max (C * D.q u ^ (1 : ℝ)) 0, le_max_right _ _, fun ξ w z hp => ?_⟩
  have hmem : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.boxes := by
    rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl (Or.inr (by
        simp only [EulerDomain.box₂, EulerDomain.box, Set.mem_setOf_eq]
        exact ⟨h1, h2, h3⟩))
    · exact Or.inr (by
        simp only [EulerDomain.box₃, EulerDomain.box, Set.mem_setOf_eq]
        exact ⟨h1, h2, h3⟩)
  exact ((h u _ hmem).2).trans (le_max_left _ _)

theorem kern_norm_eq (u : D.Row) (hu : u.u = 1) (Z : ℝ) (ξ w z : ℂ) :
    ‖kern D u Z ξ w z‖ =
      ‖(Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1))‖ *
        Real.exp (((ξ + z - 1) ^ 2).re) * ‖D.M z‖ * ‖D.W1Hat w‖ *
        (‖D.zetaSCont (6 * z)‖ * ‖D.Lpsi u w‖ * ‖EulerDomain.Hu D u ξ w z‖ / ‖D.Llam u ξ‖) := by
  have hq := PrincipalResidueFormulas.q_principal D u hu
  simp only [kern, kernelWith, rowContLocal, norm_mul, norm_div, hq, Complex.ofReal_one,
    Complex.one_cpow, norm_one, mul_one, Complex.norm_exp] <;> ring

theorem rem_norm_eq (u : D.Row) (hu : u.u = 1) (Z : ℝ) (ξ z : ℂ) :
    ‖PrincipalResidueFormulas.remainingKernel D u ξ z Z‖ =
      ‖(Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z)‖ *
        Real.exp (((ξ + z - 1) ^ 2).re) * ‖D.M z‖ *
        (‖D.zetaSCont (6 * z)‖ * ‖EulerDomain.Hu D u ξ 1 z‖ / ‖D.Llam u ξ‖) := by
  rw [PrincipalResidueFormulas.remainingKernel_principal D u hu]
  simp only [norm_mul, norm_div, Complex.norm_exp]

theorem zpow_norm_le (Z : ℝ) (hZ : 2 ≤ Z) (c : ℂ) (hc : c.re ≤ 12) :
    ‖(Z : ℂ) ^ c‖ ≤ Z ^ (12 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) hc

theorem sq_re_eq (c : ℂ) : (c ^ 2).re = c.re ^ 2 - c.im ^ 2 := by
  simp only [pow_two, Complex.mul_re]

theorem exp_sq_le (c : ℂ) (h1 : c.re ≤ 5) (h2 : -5 ≤ c.re) :
    Real.exp ((c ^ 2).re) ≤ Real.exp 25 := by
  rw [sq_re_eq]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg c.im]

theorem real_bound1 (P E m W zz Lp Hn Ll P' E' H' : ℝ) (hP : 0 ≤ P) (hP' : P ≤ P')
    (hE : 0 ≤ E) (hE' : E ≤ E') (hHn : 0 ≤ Hn) (hH : Hn ≤ H') (hm : 0 ≤ m) (hW : 0 ≤ W)
    (hzz : 0 ≤ zz) (hLp : 0 ≤ Lp) (hLl : 0 ≤ Ll) :
    P * E * m * W * (zz * Lp * Hn / Ll) ≤ (P' * E' * H') * (W * Lp / Ll) * (m * zz) := by
  have e : P * E * m * W * (zz * Lp * Hn / Ll) = (P * E * Hn) * (W * Lp / Ll) * (m * zz) := by
    ring
  rw [e]
  have h1 : P * E * Hn ≤ P' * E' * H' :=
    mul_le_mul (mul_le_mul hP' hE' hE (hP.trans hP')) hH hHn
      (mul_nonneg (hP.trans hP') (hE.trans hE'))
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hm hzz)
  apply mul_le_mul_of_nonneg_right h1 (by positivity)

theorem real_bound2 (P E m W zz Lp Hn Ll P' H' : ℝ) (hP : 0 ≤ P) (hP' : P ≤ P')
    (hE : 0 ≤ E) (hHn : 0 ≤ Hn) (hH : Hn ≤ H') (hm : 0 ≤ m) (hW : 0 ≤ W)
    (hzz : 0 ≤ zz) (hLp : 0 ≤ Lp) (hLl : 0 ≤ Ll) :
    P * E * m * W * (zz * Lp * Hn / Ll) ≤ (P' * H') * (E * m * zz / Ll) * (W * Lp) := by
  have e : P * E * m * W * (zz * Lp * Hn / Ll) = (P * Hn) * (E * m * zz / Ll) * (W * Lp) := by
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hW hLp)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul hP' hH hHn (hP.trans hP')

theorem real_bound3 (P E m zz Hn Ll P' E' H' : ℝ) (hP : 0 ≤ P) (hP' : P ≤ P')
    (hE : 0 ≤ E) (hE' : E ≤ E') (hHn : 0 ≤ Hn) (hH : Hn ≤ H') (hm : 0 ≤ m)
    (hzz : 0 ≤ zz) (hLl : 0 ≤ Ll) :
    P * E * m * (zz * Hn / Ll) ≤ ((P' * E' * H') / Ll) * (m * zz) := by
  have e : P * E * m * (zz * Hn / Ll) = ((P * E * Hn) / Ll) * (m * zz) := by ring
  rw [e]
  have h1 : P * E * Hn ≤ P' * E' * H' :=
    mul_le_mul (mul_le_mul hP' hE' hE (hP.trans hP')) hH hHn
      (mul_nonneg (hP.trans hP') (hE.trans hE'))
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hm hzz)
  exact div_le_div_of_nonneg_right h1 hLl

theorem zeta6_bound : ∃ C k : ℝ, 0 ≤ C ∧ 0 ≤ k ∧ ∀ z : ℂ, 1 / 20 ≤ z.re → z.re ≤ 2 →
    1 / 6 ≤ |z.im| → ‖D.zetaSCont (6 * z)‖ ≤ C * (1 + |z.im|) ^ k := by
  obtain ⟨C, k, hC, hk, h⟩ :=
    PrincipalZetaStripGrowth.zetaSCont_high_height_bound D (3 / 10) 12 (by norm_num)
      (by norm_num)
  refine ⟨C * 6 ^ k, k, by positivity, hk, fun z h1 h2 h3 => ?_⟩
  have hre : (6 * z).re = 6 * z.re := by simp
  have him : (6 * z).im = 6 * z.im := by simp
  have hb := h (6 * z) (by rw [hre]; linarith) (by rw [hre]; linarith)
    (by rw [him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith)
  rw [him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    Real.mul_rpow (by norm_num) (abs_nonneg _)] at hb
  have h4 : |z.im| ^ k ≤ (1 + |z.im|) ^ k :=
    Real.rpow_le_rpow (abs_nonneg _) (by linarith) hk
  calc ‖D.zetaSCont (6 * z)‖ ≤ C * (6 ^ k * |z.im| ^ k) := hb
    _ ≤ C * (6 ^ k * (1 + |z.im|) ^ k) := by gcongr
    _ = C * 6 ^ k * (1 + |z.im|) ^ k := by ring

theorem zeta1_bound : ∃ C k : ℝ, 0 ≤ C ∧ 0 ≤ k ∧ ∀ w : ℂ, 9 / 10 ≤ w.re → w.re ≤ 2 →
    1 ≤ |w.im| → ‖D.zetaSCont w‖ ≤ C * (1 + |w.im|) ^ k := by
  obtain ⟨C, k, hC, hk, h⟩ :=
    PrincipalZetaStripGrowth.zetaSCont_high_height_bound D (9 / 10) 2 (by norm_num)
      (by norm_num)
  refine ⟨C, k, hC.le, hk, fun w h1 h2 h3 => ?_⟩
  have hb := h w h1 h2 h3
  have h4 : |w.im| ^ k ≤ (1 + |w.im|) ^ k :=
    Real.rpow_le_rpow (abs_nonneg _) (by linarith) hk
  exact hb.trans (mul_le_mul_of_nonneg_left h4 hC.le)

theorem Scales_facts : (0 : ℝ) < Scales.contourOffset ∧ Scales.contourOffset ≤ 1 / 100 ∧ Scales.rightLine = 1 + Scales.contourOffset := by
  refine ⟨?_, ?_, rfl⟩ <;> norm_num [Scales.contourOffset]

theorem kern_z_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ)
    (hξ : ξ.re ∈ Icc Scales.rightLine 4) (hw : w.re ∈ Icc Scales.rightLine 4) :
    DecayOn (fun z => kern D u Z ξ w z) (1 / 6 + Scales.contourOffset) 2 := by
  obtain ⟨hδ0, hδ1, hx1⟩ := Scales_facts
  have hZ0 : (0 : ℝ) < Z := by linarith
  obtain ⟨CH, hCH0, hCH⟩ := Hu_bound D u
  obtain ⟨Cz, kz, hCz, hkz, hz⟩ := zeta6_bound D
  have hξ1 := hξ.1
  have hξ2 := hξ.2
  have hw1 := hw.1
  have hw2 := hw.2
  refine decay_main (fun z => kern D u Z ξ w z) (fun z => D.M z) (fun z => D.zetaSCont (6 * z))
    (1 / 6 + Scales.contourOffset) 2 (1 / 6)
    (Z ^ (12 : ℝ) * Real.exp 25 * CH * (‖D.W1Hat w‖ * ‖D.Lpsi u w‖ / ‖D.Llam u ξ‖))
    Cz kz hkz hCz
    (by positivity) ?_ ?_ ?_
  · intro m
    obtain ⟨C, hC⟩ := D.M_vertical_decay (1 / 6 + Scales.contourOffset) 2 (by linarith) (by linarith) m
    exact ⟨C, fun z h1 h2 _ => hC z h1 h2⟩
  · intro z h1 h2 h3
    exact hz z (by linarith) h2 h3
  · intro z h1 h2 h3
    show ‖kern D u Z ξ w z‖ ≤ _
    rw [kern_norm_eq D u hu Z ξ w z]
    have hHu := hCH ξ w z (Or.inl ⟨by linarith, by linarith, h1⟩)
    have hc : (((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1))).re ≤ 12 := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_im]
      simp only [Scales.xExponent, Scales.smoothingExponent, Scales.yExponent]
      linarith
    have hP := zpow_norm_le Z hZ _ hc
    have hE := exp_sq_le (ξ + z - 1) (by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith) (by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith)
    exact real_bound1 _ _ _ _ _ _ _ _ _ _ _ (norm_nonneg _) hP (Real.exp_nonneg _) hE
      (norm_nonneg _) hHu (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _)

theorem kern_w_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (s t : ℝ) :
    DecayOn
      (fun w => kern D u Z ((Scales.rightLine : ℂ) + (s : ℂ) * I) w
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)) (9 / 10) Scales.rightLine := by
  obtain ⟨hδ0, hδ1, hx1⟩ := Scales_facts
  have hZ0 : (0 : ℝ) < Z := by linarith
  obtain ⟨CH, hCH0, hCH⟩ := Hu_bound D u
  obtain ⟨Cw, kw, hCw, hkw, hw⟩ := zeta1_bound D
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ, ξ = (Scales.rightLine : ℂ) + (s : ℂ) * I := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = (((1 / 6 + Scales.contourOffset : ℝ) : ℂ)) + (t : ℂ) * I := ⟨_, rfl⟩
  rw [← hξdef, ← hzdef]
  have hξre : ξ.re = Scales.rightLine := by simp [hξdef]
  have hzre : z.re = 1 / 6 + Scales.contourOffset := by simp [hzdef]
  have hcre : (ξ + z - 1).re ≤ 5 ∧ -5 ≤ (ξ + z - 1).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
    constructor <;> linarith
  refine decay_main (fun w => kern D u Z ξ w z) (fun w => D.W1Hat w) (fun w => D.zetaSCont w)
    (9 / 10) Scales.rightLine 1
    ((Z ^ (12 : ℝ) * CH) * (Real.exp (((ξ + z - 1) ^ 2).re) * ‖D.M z‖ *
      ‖D.zetaSCont (6 * z)‖ / ‖D.Llam u ξ‖))
    Cw kw hkw hCw (by positivity) ?_ ?_ ?_
  · intro m
    obtain ⟨C, hC⟩ := D.W1Hat_vertical_decay (9 / 10) Scales.rightLine (by linarith) m
    exact ⟨C, fun w h1 h2 _ => hC w h1 h2⟩
  · intro w h1 h2 h3
    exact hw w h1 (by linarith) h3
  · intro w h1 h2 h3
    show ‖kern D u Z ξ w z‖ ≤ _
    have hw1 : w ≠ 1 := by
      intro h
      have : w.im = 0 := by rw [h]; simp
      rw [this] at h3
      norm_num at h3
    have hL : D.Lpsi u w = D.zetaSCont w :=
      PrincipalResidueFormulas.Lpsi_principal_eq D u hu w (by linarith) hw1
    rw [kern_norm_eq D u hu Z ξ w z, hL]
    have hHu := hCH ξ w z (Or.inl ⟨hξre.ge, h1, hzre.ge⟩)
    have hc : (((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1))).re ≤ 12 := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_im]
      simp only [Scales.xExponent, Scales.smoothingExponent, Scales.yExponent]
      linarith
    have hP := zpow_norm_le Z hZ _ hc
    exact real_bound2 _ _ _ _ _ _ _ _ _ _ (norm_nonneg _) hP (Real.exp_nonneg _)
      (norm_nonneg _) hHu (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _)

theorem wResidue_z_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (s : ℝ) :
    DecayOn (fun z => wResidueLocal D u ((Scales.rightLine : ℂ) + (s : ℂ) * I) z Z)
      (1 / 20) (1 / 6 + Scales.contourOffset) := by
  obtain ⟨hδ0, hδ1, hx1⟩ := Scales_facts
  have hZ0 : (0 : ℝ) < Z := by linarith
  obtain ⟨CH, hCH0, hCH⟩ := Hu_bound D u
  obtain ⟨Cz, kz, hCz, hkz, hz⟩ := zeta6_bound D
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ, ξ = (Scales.rightLine : ℂ) + (s : ℂ) * I := ⟨_, rfl⟩
  rw [← hξdef]
  have hξre : ξ.re = Scales.rightLine := by simp [hξdef]
  refine decay_main (fun z => wResidueLocal D u ξ z Z) (fun z => D.M z)
    (fun z => D.zetaSCont (6 * z)) (1 / 20) (1 / 6 + Scales.contourOffset) (1 / 6)
    (‖Spectral.RS D‖ * ‖D.W1Hat 1‖ * ((Z ^ (12 : ℝ) * Real.exp 25 * CH) / ‖D.Llam u ξ‖))
    Cz kz hkz hCz (by positivity) ?_ ?_ ?_
  · intro m
    obtain ⟨C, hC⟩ := D.M_vertical_decay (1 / 20) (1 / 6 + Scales.contourOffset) (by norm_num)
      (by linarith) m
    exact ⟨C, fun z h1 h2 _ => hC z h1 h2⟩
  · intro z h1 h2 h3
    exact hz z h1 (by linarith) h3
  · intro z h1 h2 h3
    show ‖wResidueLocal D u ξ z Z‖ ≤ _
    have h6 : 6 * z ≠ 1 := by
      intro h
      have h0 : z.im = 0 := by
        have := congrArg Complex.im h
        simp at this
        linarith
      rw [h0] at h3
      norm_num at h3
    rw [PrincipalResidueFormulas.wResidue_eq D u hu ξ z Z hZ0 (by linarith)
      (by simp only [EulerDomain.pad]; linarith) h6, norm_mul, norm_mul,
      rem_norm_eq D u hu Z ξ z]
    have hHu := hCH ξ 1 z (Or.inr ⟨hξre.ge, by simp, h1⟩)
    have hc : (((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z)).re ≤ 12 := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.sub_im]
      simp only [Scales.xExponent, Scales.smoothingExponent]
      linarith
    have hP := zpow_norm_le Z hZ _ hc
    have hE := exp_sq_le (ξ + z - 1) (by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith) (by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith)
    have key := real_bound3 _ _ _ _ _ _ _ _ _ (norm_nonneg _) hP (Real.exp_nonneg _) hE
      (norm_nonneg _) hHu (norm_nonneg (D.M z)) (norm_nonneg (D.zetaSCont (6 * z)))
      (norm_nonneg (D.Llam u ξ))
    calc _ ≤ ‖Spectral.RS D‖ * ‖D.W1Hat 1‖ * (((Z ^ (12 : ℝ) * Real.exp 25 * CH) / ‖D.Llam u ξ‖) *
          (‖D.M z‖ * ‖D.zetaSCont (6 * z)‖)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring

end

end DedekindZetaZeroFree.Quantitative.PrincipalPointwiseDecay

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.IntegratedWControls
section







set_option maxHeartbeats 1000000

namespace DedekindZetaZeroFree.Quantitative.PrincipalIntegratedWControls

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions DedekindZetaZeroFree.Quantitative.PrincipalStripBasicDefinitions
  DedekindZetaZeroFree.Quantitative.PrincipalRightKernelBound31 DedekindZetaZeroFree.Quantitative.EulerDomain
  Set Filter Complex MeasureTheory Metric
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private lemma dom_mem (ξ w z : ℂ) (hξ : Scales.rightLine ≤ ξ.re) (hw : 1 < w.re)
    (hz : z.re = 1 / 6 + Scales.contourOffset) :
    ((ξ, w, z) : Coordinates) ∈ (paddedBox₂ ∩ {p : Coordinates | Scales.rightLine - Scales.contourOffset / 2 < p.1.re} ∩
        {p : Coordinates | 1 / 6 + Scales.contourOffset / 2 < p.2.2.re}) \ {p : Coordinates | p.2.1 = 1} := by
  have hw1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
  have hδ : Scales.contourOffset = 1 / 10000000 := rfl
  have hδp : (0 : ℝ) < Scales.contourOffset := by rw [hδ]; norm_num
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · show Scales.rightLine - pad ≤ ξ.re
    unfold pad; linarith
  · show 9 / 10 - pad ≤ w.re
    unfold pad; linarith
  · show 1 / 6 + Scales.contourOffset - pad ≤ z.re
    unfold pad; rw [hz]; linarith
  · show Scales.rightLine - Scales.contourOffset / 2 < ξ.re
    linarith
  · show 1 / 6 + Scales.contourOffset / 2 < z.re
    rw [hz]; linarith
  · exact hw1

set_option maxHeartbeats 4000000 in

private lemma kern_w_diff (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 0 < Z) (ξ z : ℂ)
    (hξ : Scales.rightLine ≤ ξ.re) (hz : z.re = 1 / 6 + Scales.contourOffset) :
    DifferentiableOn ℂ (fun w => kern D u Z ξ w z) {w : ℂ | 1 < w.re} := by
  have hk := kern_differentiableOn D u hu Z hZ
  have hmaps : MapsTo (fun w : ℂ => ((ξ, w, z) : Coordinates)) {w : ℂ | 1 < w.re}
      ((paddedBox₂ ∩ {p : Coordinates | Scales.rightLine - Scales.contourOffset / 2 < p.1.re} ∩
        {p : Coordinates | 1 / 6 + Scales.contourOffset / 2 < p.2.2.re}) \ {p : Coordinates | p.2.1 = 1}) :=
    fun w hw => dom_mem ξ w z hξ hw hz
  have hf : DifferentiableOn ℂ (fun w : ℂ => ((ξ, w, z) : Coordinates)) {w : ℂ | 1 < w.re} :=
    (differentiableOn_const ξ).prodMk (differentiableOn_id.prodMk (differentiableOn_const z))
  have key := DifferentiableOn.comp
    (g := fun p : Coordinates => kern D u Z p.1 p.2.1 p.2.2)
    (f := fun w : ℂ => ((ξ, w, z) : Coordinates)) (s := {w : ℂ | 1 < w.re}) hk hf hmaps
  exact key

set_option maxHeartbeats 4000000 in

private lemma kern_t_cont (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 0 < Z) (ξ w a : ℂ)
    (hξ : Scales.rightLine ≤ ξ.re) (hw : 1 < w.re) (ha : a.re = 1 / 6 + Scales.contourOffset) :
    Continuous (fun t : ℝ => kern D u Z ξ w (a + (t : ℂ) * I)) := by
  have hk := kern_differentiableOn D u hu Z hZ
  have hc : Continuous (fun t : ℝ => ((ξ, w, a + (t : ℂ) * I) : Coordinates)) :=
    continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  have hmem : ∀ t : ℝ, ((ξ, w, a + (t : ℂ) * I) : Coordinates) ∈
      ((paddedBox₂ ∩ {p : Coordinates | Scales.rightLine - Scales.contourOffset / 2 < p.1.re} ∩
        {p : Coordinates | 1 / 6 + Scales.contourOffset / 2 < p.2.2.re}) \ {p : Coordinates | p.2.1 = 1}) :=
    fun t => dom_mem ξ w (a + (t : ℂ) * I) hξ hw (by rw [Complex.add_re, ha]; simp)
  have key := ContinuousOn.comp_continuous
    (g := fun p : Coordinates => kern D u Z p.1 p.2.1 p.2.2)
    (f := fun t : ℝ => ((ξ, w, a + (t : ℂ) * I) : Coordinates)) hk.continuousOn hc hmem
  exact key

private lemma hgauss (c : ℝ) : Integrable (fun t : ℝ => Real.exp (-(c + t) ^ 2)) := by
  have := (integrable_exp_neg_mul_sq one_pos).comp_add_right c
  refine this.congr (Eventually.of_forall fun t => ?_)
  show Real.exp _ = Real.exp _
  congr 1
  ring

theorem Iz_w_holo (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (ξ : ℂ)
    (hξ : ξ.re ∈ Icc Scales.rightLine 4) :
    DifferentiableOn ℂ (fun w => Iz D u Z (1 / 6 + Scales.contourOffset) ξ w)
      (comparisonClosedStrip Scales.rightLine 4) := by
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hx1 : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hδ : Scales.contourOffset = 1 / 10000000 := rfl
  have hξ1 : Scales.rightLine ≤ ξ.re := hξ.1
  obtain ⟨Ck, hCk, hk⟩ := kernel_factor_bound D u hu Z hZ
  obtain ⟨KW, hKW⟩ := D.W1Hat_vertical_decay (Scales.rightLine - Scales.contourOffset / 2) 5
    (by rw [hx1, hδ]; norm_num) 0
  have hv : (0 : ℝ) < 1 / 6 + Scales.contourOffset := by rw [hδ]; norm_num
  obtain ⟨KM, hKM⟩ := D.M_vertical_decay (1 / 6 + Scales.contourOffset) (1 / 6 + Scales.contourOffset) hv le_rfl 0
  have hMb : ∀ z : ℂ, z.re = 1 / 6 + Scales.contourOffset → ‖D.M z‖ ≤ KM := fun z hz => by
    have := hKM z (by rw [hz]) (by rw [hz])
    simpa using this
  have hKM0 : 0 ≤ KM := le_trans (norm_nonneg _) (hMb ((1 / 6 + Scales.contourOffset : ℝ) : ℂ) (by simp))
  have hKW' : ∀ w : ℂ, Scales.rightLine - Scales.contourOffset / 2 ≤ w.re → w.re ≤ 5 → ‖D.W1Hat w‖ ≤ KW :=
    fun w h1 h2 => by
      have := hKW w h1 h2
      simpa using this
  set U : Set ℂ := {w : ℂ | Scales.rightLine - Scales.contourOffset / 4 < w.re} ∩ {w : ℂ | w.re < 5} with hUdef
  have hUmem : ∀ w : ℂ, w ∈ U ↔ Scales.rightLine - Scales.contourOffset / 4 < w.re ∧ w.re < 5 := fun w => Iff.rfl
  have hδp : (0 : ℝ) < Scales.contourOffset := by rw [hδ]; norm_num
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have h1U : (1 : ℝ) < Scales.rightLine - Scales.contourOffset / 4 := by rw [hx1, hδ]; norm_num
  have hUsub : U ⊆ {w : ℂ | 1 < w.re} := fun w hw => lt_trans h1U hw.1
  have hdiff : ∀ t : ℝ, DifferentiableOn ℂ
      (fun w => kern D u Z ξ w (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)) U :=
    fun t => (kern_w_diff D u hu Z hZ0 ξ (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I) hξ1
      (by rw [Complex.add_re, Complex.ofReal_re]; simp)).mono hUsub
  have hmeas : ∀ w ∈ U, AEStronglyMeasurable
      (fun t : ℝ => kern D u Z ξ w (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)) volume :=
    fun w hw => (kern_t_cont D u hu Z hZ0 ξ w (((1 / 6 + Scales.contourOffset : ℝ) : ℂ)) hξ1 (hUsub hw)
      (Complex.ofReal_re _)).aestronglyMeasurable
  have hdom : ∀ z0 ∈ U, ∃ r > 0, Metric.ball z0 r ⊆ U ∧
      ∃ g : ℝ → ℝ, Integrable g volume ∧ ∀ z ∈ Metric.ball z0 r, ∀ p : ℝ,
        ‖kern D u Z ξ z (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p : ℂ) * I)‖ ≤ g p := by
    intro z0 hz0
    have hz1 : Scales.rightLine - Scales.contourOffset / 4 < z0.re := hz0.1
    have hz2 : z0.re < 5 := hz0.2
    have hr : 0 < min ((z0.re - (Scales.rightLine - Scales.contourOffset / 4)) / 2) ((5 - z0.re) / 2) :=
      lt_min (by linarith) (by linarith)
    refine ⟨min ((z0.re - (Scales.rightLine - Scales.contourOffset / 4)) / 2) ((5 - z0.re) / 2), hr, ?_, ?_⟩
    · intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hre := Complex.abs_re_le_norm (w - z0)
      rw [Complex.sub_re] at hre
      have hab := abs_sub_lt_iff.1 (lt_of_le_of_lt hre hw)
      have m1 := min_le_left ((z0.re - (Scales.rightLine - Scales.contourOffset / 4)) / 2) ((5 - z0.re) / 2)
      have m2 := min_le_right ((z0.re - (Scales.rightLine - Scales.contourOffset / 4)) / 2) ((5 - z0.re) / 2)
      exact (hUmem w).2 ⟨by linarith [lt_of_lt_of_le hab.2 m1, hz1], by linarith [lt_of_lt_of_le hab.1 m2, hz2]⟩
    · refine ⟨fun t => (Ck * KW * KM) * Real.exp (-(ξ.im + t) ^ 2),
        (hgauss ξ.im).const_mul _, ?_⟩
      intro z hz p
      have hzU : z ∈ U := by
        have m1 := min_le_left ((z0.re - (Scales.rightLine - Scales.contourOffset / 4)) / 2) ((5 - z0.re) / 2)
        have m2 := min_le_right ((z0.re - (Scales.rightLine - Scales.contourOffset / 4)) / 2) ((5 - z0.re) / 2)
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hre := Complex.abs_re_le_norm (z - z0)
        rw [Complex.sub_re] at hre
        have hab := abs_sub_lt_iff.1 (lt_of_le_of_lt hre hz)
        exact (hUmem z).2 ⟨by linarith [lt_of_lt_of_le hab.2 m1, hz1], by linarith [lt_of_lt_of_le hab.1 m2, hz2]⟩
      have hzre1 : Scales.rightLine - Scales.contourOffset / 2 ≤ z.re := by linarith [((hUmem z).1 hzU).1]
      have hzre2 : z.re ≤ 5 := le_of_lt ((hUmem z).1 hzU).2
      have hz' : ‖kern D u Z ξ z (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p : ℂ) * I)‖ ≤
          Ck * ‖D.W1Hat z‖ * ‖D.M (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p : ℂ) * I)‖ *
            Real.exp (-(ξ.im + p) ^ 2) := by
        have hz : (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p : ℂ) * I).re = 1 / 6 + Scales.contourOffset := by simp
        have hzi : (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p : ℂ) * I).im = p := by simp
        have h := hk ξ z _ hξ1 hξ.2 hzre1 hzre2 hz
        rw [hzi] at h
        exact h
      have hW := hKW' z hzre1 hzre2
      have hM := hMb (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p : ℂ) * I) (by simp)
      have hE := Real.exp_pos (-(ξ.im + p) ^ 2)
      have hW0 := norm_nonneg (D.W1Hat z)
      have hM0 := norm_nonneg (D.M (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p : ℂ) * I))
      refine le_trans hz' ?_
      have hCW : 0 ≤ Ck * ‖D.W1Hat z‖ := mul_nonneg hCk hW0
      have h2 : Ck * ‖D.W1Hat z‖ * ‖D.M (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p : ℂ) * I)‖ ≤
          Ck * KW * KM := by
        calc Ck * ‖D.W1Hat z‖ * ‖D.M (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p : ℂ) * I)‖
            ≤ Ck * ‖D.W1Hat z‖ * KM := mul_le_mul_of_nonneg_left hM hCW
          _ ≤ Ck * KW * KM := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hKM0) hCk
      exact mul_le_mul_of_nonneg_right h2 hE.le
  have hint := HolomorphicDominatedIntegral.differentiableOn_integral_of_locally_dominated
    (μ := volume) hUo hmeas hdiff hdom
  have hfull : DifferentiableOn ℂ (fun w => (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ,
      kern D u Z ξ w (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)) U :=
    hint.const_mul _
  have hsub : comparisonClosedStrip Scales.rightLine 4 ⊆ U := by
    intro w hw
    have hw' : Scales.rightLine ≤ w.re ∧ w.re ≤ 4 := hw
    exact (hUmem w).2 ⟨by linarith [hw'.1, hδp], by linarith [hw'.2]⟩
  exact hfull.mono hsub

theorem Iz_w_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (ξ : ℂ)
    (hξ : ξ.re ∈ Icc Scales.rightLine 4) :
    DecayOn (fun w => Iz D u Z (1 / 6 + Scales.contourOffset) ξ w) Scales.rightLine 4 := by
  intro B hB
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hx1 : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hδ : Scales.contourOffset = 1 / 10000000 := rfl
  have hξ1 : Scales.rightLine ≤ ξ.re := hξ.1
  obtain ⟨Ck, hCk, hk⟩ := kernel_factor_bound D u hu Z hZ
  have hv : (0 : ℝ) < 1 / 6 + Scales.contourOffset := by rw [hδ]; norm_num
  obtain ⟨KM, hKM⟩ := D.M_vertical_decay (1 / 6 + Scales.contourOffset) (1 / 6 + Scales.contourOffset) hv le_rfl 0
  have hMb : ∀ z : ℂ, z.re = 1 / 6 + Scales.contourOffset → ‖D.M z‖ ≤ KM := fun z hz => by
    have := hKM z (by rw [hz]) (by rw [hz])
    simpa using this
  have hKM0 : 0 ≤ KM := le_trans (norm_nonneg _) (hMb ((1 / 6 + Scales.contourOffset : ℝ) : ℂ) (by simp))
  set I0 : ℝ := ∫ t : ℝ, Real.exp (-(ξ.im + t) ^ 2) with hI0def
  have hI0 : 0 ≤ I0 := integral_nonneg fun t => (Real.exp_pos _).le
  set A : ℝ := ‖(2 * (Real.pi : ℂ))⁻¹‖ * Ck * KM * I0 with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    have := norm_nonneg ((2 * (Real.pi : ℂ))⁻¹)
    exact mul_nonneg (mul_nonneg (mul_nonneg this hCk) hKM0) hI0
  obtain ⟨Cw, hCw⟩ := D.W1Hat_vertical_decay Scales.rightLine 4 (by rw [hx1, hδ]; norm_num) ⌈B⌉₊
  refine ⟨A * Cw, 0, fun x hx y _ => ?_⟩
  show ‖Iz D u Z (1 / 6 + Scales.contourOffset) ξ ((x : ℂ) + (y : ℂ) * I)‖ ≤ (A * Cw) * (1 + |y|) ^ (-B)
  have hwre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have hwim : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  have hxa : Scales.rightLine - Scales.contourOffset / 2 ≤ ((x : ℂ) + (y : ℂ) * I).re := by
    rw [hwre]; linarith [hx.1]
  have hxb : ((x : ℂ) + (y : ℂ) * I).re ≤ 5 := by rw [hwre]; linarith [hx.2]
  have hxb4 : ((x : ℂ) + (y : ℂ) * I).re ≤ 4 := by rw [hwre]; exact hx.2
  have hxa' : Scales.rightLine ≤ ((x : ℂ) + (y : ℂ) * I).re := by rw [hwre]; exact hx.1
  have hIz : ‖Iz D u Z (1 / 6 + Scales.contourOffset) ξ ((x : ℂ) + (y : ℂ) * I)‖ ≤
      A * ‖D.W1Hat ((x : ℂ) + (y : ℂ) * I)‖ := by
    show ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ,
      kern D u Z ξ ((x : ℂ) + (y : ℂ) * I) (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ _
    rw [norm_mul]
    have hpt : ∀ t : ℝ, ‖kern D u Z ξ ((x : ℂ) + (y : ℂ) * I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        (Ck * ‖D.W1Hat ((x : ℂ) + (y : ℂ) * I)‖ * KM) * Real.exp (-(ξ.im + t) ^ 2) := by
      intro t
      have hz : (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I).re = 1 / 6 + Scales.contourOffset := by simp
      have hzi : (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I).im = t := by simp
      have h := hk ξ ((x : ℂ) + (y : ℂ) * I) _ hξ1 hξ.2 hxa hxb hz
      rw [hzi] at h
      have hM := hMb (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I) hz
      have hE := Real.exp_pos (-(ξ.im + t) ^ 2)
      have hCW : 0 ≤ Ck * ‖D.W1Hat ((x : ℂ) + (y : ℂ) * I)‖ :=
        mul_nonneg hCk (norm_nonneg _)
      refine le_trans h ?_
      apply mul_le_mul_of_nonneg_right _ hE.le
      exact mul_le_mul_of_nonneg_left hM hCW
    have hint : ‖∫ t : ℝ, kern D u Z ξ ((x : ℂ) + (y : ℂ) * I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        ∫ t : ℝ, (Ck * ‖D.W1Hat ((x : ℂ) + (y : ℂ) * I)‖ * KM) * Real.exp (-(ξ.im + t) ^ 2) :=
      norm_integral_le_of_norm_le ((hgauss ξ.im).const_mul _) (Eventually.of_forall hpt)
    rw [integral_const_mul] at hint
    calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖∫ t : ℝ, kern D u Z ξ ((x : ℂ) + (y : ℂ) * I)
          (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ ‖(2 * (Real.pi : ℂ))⁻¹‖ * ((Ck * ‖D.W1Hat ((x : ℂ) + (y : ℂ) * I)‖ * KM) * I0) :=
          mul_le_mul_of_nonneg_left hint (norm_nonneg _)
      _ = A * ‖D.W1Hat ((x : ℂ) + (y : ℂ) * I)‖ := by rw [hA]; ring
  have hs : 0 < (1 + |y|) ^ ⌈B⌉₊ := by positivity
  have hW : ‖D.W1Hat ((x : ℂ) + (y : ℂ) * I)‖ ≤ Cw * ((1 + |y|) ^ ⌈B⌉₊)⁻¹ := by
    have h := hCw _ hxa' hxb4
    rw [hwim] at h
    rw [← div_eq_mul_inv, le_div_iff₀ hs, mul_comm]
    exact h
  have hCw0 : 0 ≤ Cw := le_trans (mul_nonneg (by positivity) (norm_nonneg _))
    (hCw _ hxa' hxb4)
  have hb : (1 : ℝ) ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hpow : ((1 + |y|) ^ ⌈B⌉₊)⁻¹ ≤ (1 + |y|) ^ (-B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith [abs_nonneg y])]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith [Nat.le_ceil B])
  calc ‖Iz D u Z (1 / 6 + Scales.contourOffset) ξ ((x : ℂ) + (y : ℂ) * I)‖
      ≤ A * ‖D.W1Hat ((x : ℂ) + (y : ℂ) * I)‖ := hIz
    _ ≤ A * (Cw * ((1 + |y|) ^ ⌈B⌉₊)⁻¹) := mul_le_mul_of_nonneg_left hW hA0
    _ ≤ A * (Cw * (1 + |y|) ^ (-B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hCw0) hA0
    _ = (A * Cw) * (1 + |y|) ^ (-B) := by ring

end

end DedekindZetaZeroFree.Quantitative.PrincipalIntegratedWControls

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.IntegratedXiControls
section







namespace DedekindZetaZeroFree.Quantitative.PrincipalIntegratedXiControls

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel DedekindZetaZeroFree.Quantitative.EulerDomain
  DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions DedekindZetaZeroFree.Quantitative.PrincipalStripBasicDefinitions Set Filter Complex
open MeasureTheory
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private lemma nested_norm_le (K : ℝ → ℝ → ℂ) (f : ℝ × ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : Integrable f) (hK : ∀ s t, ‖K s t‖ ≤ c * f (s, t)) :
    ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, K s t‖ ≤
      ‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ * c) * ∫ p, f p := by
  have hg : Integrable (fun t : ℝ => ∫ s : ℝ, f (s, t)) := hf.integral_prod_right
  have hslice : ∀ᵐ t ∂(volume : Measure ℝ), Integrable (fun s : ℝ => f (s, t)) :=
    hf.prod_left_ae
  have hIz : ∀ᵐ t ∂(volume : Measure ℝ), ‖∫ s : ℝ, K s t‖ ≤ c * ∫ s : ℝ, f (s, t) := by
    filter_upwards [hslice] with t ht
    calc ‖∫ s : ℝ, K s t‖ ≤ ∫ s : ℝ, ‖K s t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, c * f (s, t) :=
          integral_mono_of_nonneg (Eventually.of_forall fun s => norm_nonneg _)
            (ht.const_mul c) (Eventually.of_forall fun s => hK s t)
      _ = c * ∫ s : ℝ, f (s, t) := integral_const_mul _ _
  set a : ℝ := ‖(2 * (Real.pi : ℂ))⁻¹‖ with ha
  have h1 : ‖∫ t : ℝ, (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, K s t‖ ≤
      ∫ t : ℝ, a * (c * ∫ s : ℝ, f (s, t)) := by
    calc ‖∫ t : ℝ, (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, K s t‖
        ≤ ∫ t : ℝ, ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, K s t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, a * (c * ∫ s : ℝ, f (s, t)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
            ((hg.const_mul c).const_mul a) ?_
          filter_upwards [hIz] with t ht
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  have hsym : ∫ p, f p = ∫ t : ℝ, ∫ s : ℝ, f (s, t) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_symm f hf
  calc ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, K s t‖
      = a * ‖∫ t : ℝ, (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, K s t‖ := norm_mul _ _
    _ ≤ a * ∫ t : ℝ, a * (c * ∫ s : ℝ, f (s, t)) :=
        mul_le_mul_of_nonneg_left (h1) (norm_nonneg _)
    _ = a * (a * c) * ∫ p, f p := by
        rw [integral_const_mul, integral_const_mul, hsym]
        ring

private def holoSet : Set Coordinates :=
  {p | Scales.rightLine - Scales.contourOffset / 2 < p.1.re ∧ 1 + Scales.contourOffset / 2 < p.2.1.re ∧
    1 / 6 + Scales.contourOffset / 2 < p.2.2.re}

private def holoV : Set ℂ :=
  {ξ : ℂ | Scales.rightLine - Scales.contourOffset / 2 < ξ.re ∧ ξ.re < 5}

set_option maxHeartbeats 1000000 in

theorem Iwz_xi_holo (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    DifferentiableOn ℂ (fun ξ => Iwz D u Z Scales.rightLine (1 / 6 + Scales.contourOffset) ξ)
      (comparisonClosedStrip Scales.rightLine 4) := by
  have hx1 : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  have hpad : pad = 1 / 1000000 := rfl
  have hδpos : 0 < Scales.contourOffset := by rw [hd]; norm_num
  have hvpos : (0 : ℝ) < 1 / 6 + Scales.contourOffset := by linarith
  have hV : IsOpen holoV :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hO : IsOpen holoSet :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      ((isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_fst.comp continuous_snd))).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp
          (continuous_snd.comp continuous_snd))))
  have hOsub : holoSet ⊆ (paddedBox₂ ∩ {p : Coordinates | Scales.rightLine - Scales.contourOffset / 2 < p.1.re} ∩
      {p : Coordinates | 1 / 6 + Scales.contourOffset / 2 < p.2.2.re}) \ {p : Coordinates | p.2.1 = 1} := by
    rintro p ⟨h1, h2, h3⟩
    refine Set.mem_diff_of_mem (Set.mem_inter (Set.mem_inter ?_ h1) h3) ?_
    · simp only [paddedBox₂, box, Set.mem_setOf_eq]
      refine ⟨?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
    · intro h
      have h' : p.2.1.re = 1 := by
        simp only [Set.mem_setOf_eq] at h
        rw [h]; simp
      linarith
  have hdiffO : DifferentiableOn ℂ (fun p : Coordinates => kern D u Z p.1 p.2.1 p.2.2) holoSet :=
    (DedekindZetaZeroFree.Quantitative.PrincipalRightKernelBound31.kern_differentiableOn D u hu Z (by linarith)).mono hOsub
  have hwre : ∀ s : ℝ, (((Scales.rightLine : ℝ) : ℂ) + (s : ℂ) * Complex.I).re = Scales.rightLine :=
    fun s => by simp
  have hzre : ∀ t : ℝ, (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * Complex.I).re
      = 1 / 6 + Scales.contourOffset := fun t => by simp
  have memO : ∀ ξ ∈ holoV, ∀ s t : ℝ,
      (ξ, ((Scales.rightLine : ℝ) : ℂ) + (s : ℂ) * Complex.I,
        ((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∈ holoSet := by
    intro ξ hξ s t
    have hξ' : Scales.rightLine - Scales.contourOffset / 2 < ξ.re := hξ.1
    show Scales.rightLine - Scales.contourOffset / 2 < ξ.re ∧
      1 + Scales.contourOffset / 2 < (((Scales.rightLine : ℝ) : ℂ) + (s : ℂ) * Complex.I).re ∧
      1 / 6 + Scales.contourOffset / 2 < (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * Complex.I).re
    rw [hwre, hzre]
    exact ⟨hξ', by linarith, by linarith⟩
  have hdiffPt : ∀ ξ ∈ holoV, ∀ s t : ℝ, DifferentiableAt ℂ
      (fun x : ℂ => kern D u Z x (((Scales.rightLine : ℝ) : ℂ) + (s : ℂ) * Complex.I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ξ := by
    intro ξ hξ s t
    have hnhds := hO.mem_nhds (memO ξ hξ s t)
    have hf := hdiffO.differentiableAt hnhds
    have hg : DifferentiableAt ℂ (fun x : ℂ => ((x, (((Scales.rightLine : ℝ) : ℂ) + (s : ℂ) * Complex.I,
        ((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * Complex.I)) : Coordinates)) ξ := by
      fun_prop
    exact hf.comp ξ hg
  have hcont : ∀ ξ ∈ holoV, Continuous (fun p : ℝ × ℝ =>
      kern D u Z ξ (((Scales.rightLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)) := by
    intro ξ hξ
    have hc : ContinuousOn (fun p : Coordinates => kern D u Z p.1 p.2.1 p.2.2) holoSet :=
      hdiffO.continuousOn
    have hmap : Continuous (fun p : ℝ × ℝ => ((ξ, ((Scales.rightLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I,
        ((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) : Coordinates)) := by
      fun_prop
    have hcomp := hc.comp_continuous hmap (fun p => memO ξ hξ p.2 p.1)
    exact hcomp
  have hmaj : ∀ ξ₀ ∈ holoV, ∃ r : ℝ, 0 < r ∧ Metric.ball ξ₀ r ⊆ holoV ∧ ∃ C k : ℝ,
      0 ≤ C ∧ 0 ≤ k ∧ ∀ ξ ∈ Metric.ball ξ₀ r, ∀ p : ℝ × ℝ,
        ‖kern D u Z ξ (((Scales.rightLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)
            (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)‖ ≤
          C * WeightConvolution.weightModulus D ξ (1 / 6 + Scales.contourOffset) Scales.rightLine p *
            (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by
    intro ξ₀ hξ₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV ξ₀ hξ₀
    obtain ⟨Cc, hCc, k, hk, hbd⟩ := DedekindZetaZeroFree.Quantitative.PrincipalRightKernelBound31.kernel_weight_bound D u hu Z hZ
    refine ⟨r, hr, hball, Cc, k, hCc, hk, fun ξ hξ p => ?_⟩
    have hξV : ξ ∈ holoV := hball hξ
    exact hbd ξ hξV.1.le hξV.2.le p.1 p.2
  have key := RowKernelHolomorphy.differentiableOn_nested_integral D holoV hV
    (fun ξ w z => kern D u Z ξ w z) Scales.rightLine (1 / 6 + Scales.contourOffset) hvpos hdiffPt hcont hmaj
  have hsub : comparisonClosedStrip Scales.rightLine 4 ⊆ holoV := by
    intro ξ hξ
    simp only [comparisonClosedStrip, Set.mem_setOf_eq] at hξ
    show Scales.rightLine - Scales.contourOffset / 2 < ξ.re ∧ ξ.re < 5
    constructor <;> linarith [hξ.1, hξ.2]
  exact key.mono hsub

set_option maxHeartbeats 1000000 in

theorem Iwz_xi_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    DecayOn (fun ξ => Iwz D u Z Scales.rightLine (1 / 6 + Scales.contourOffset) ξ) Scales.rightLine 4 := by
  have hx1 : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  have hδpos : 0 < Scales.contourOffset := by rw [hd]; norm_num
  have hvpos : (0 : ℝ) < 1 / 6 + Scales.contourOffset := by linarith
  intro B hB
  obtain ⟨C0, hC0, k, hk, hbd⟩ := DedekindZetaZeroFree.Quantitative.PrincipalRightKernelBound31.kernel_weight_bound D u hu Z hZ
  obtain ⟨Cw, hCw0, hw⟩ := WeightConvolution.weight_kernel_decay D (1 / 6 + Scales.contourOffset)
    (1 / 6 + Scales.contourOffset) Scales.rightLine Scales.rightLine (Scales.rightLine - Scales.contourOffset / 2) 5 hvpos le_rfl le_rfl
    (by linarith) B k hB hk
  refine ⟨‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ * C0) * Cw, 0, ?_⟩
  intro x hx y _
  have hxre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  have hξ0 : Scales.rightLine - Scales.contourOffset / 2 ≤ ((x : ℂ) + (y : ℂ) * Complex.I).re := by
    rw [hxre]; linarith [hx.1]
  have hξ1 : ((x : ℂ) + (y : ℂ) * Complex.I).re ≤ 5 := by
    rw [hxre]; linarith [hx.2]
  obtain ⟨hint, hwb⟩ := hw ((x : ℂ) + (y : ℂ) * Complex.I) hξ0 hξ1 (1 / 6 + Scales.contourOffset)
    Scales.rightLine le_rfl le_rfl le_rfl le_rfl
  have hnorm := nested_norm_le
    (fun s t => kern D u Z ((x : ℂ) + (y : ℂ) * Complex.I) (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (s : ℂ) * Complex.I))
    (fun p => WeightConvolution.weightModulus D ((x : ℂ) + (y : ℂ) * Complex.I)
      (1 / 6 + Scales.contourOffset) Scales.rightLine p * (2 + |p.1| + |p.2| + |((x : ℂ) + (y : ℂ) * Complex.I).im|) ^ k)
    C0 hC0 hint (fun s t => by
      have := hbd ((x : ℂ) + (y : ℂ) * Complex.I) hξ0 hξ1 s t
      simpa only [mul_assoc] using this)
  have hnorm' : ‖Iwz D u Z Scales.rightLine (1 / 6 + Scales.contourOffset) ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ * C0) *
        ∫ p : ℝ × ℝ, WeightConvolution.weightModulus D ((x : ℂ) + (y : ℂ) * Complex.I)
          (1 / 6 + Scales.contourOffset) Scales.rightLine p * (2 + |p.1| + |p.2| + |((x : ℂ) + (y : ℂ) * Complex.I).im|) ^ k :=
    hnorm
  have hpos : 0 ≤ ‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ * C0) := by positivity
  show ‖Iwz D u Z Scales.rightLine (1 / 6 + Scales.contourOffset) ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ _
  calc ‖Iwz D u Z Scales.rightLine (1 / 6 + Scales.contourOffset) ((x : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ * C0) *
          (Cw * (1 + |((x : ℂ) + (y : ℂ) * Complex.I).im|) ^ (-B)) :=
        hnorm'.trans (mul_le_mul_of_nonneg_left hwb hpos)
    _ = ‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ * C0) * Cw * (1 + |y|) ^ (-B) := by
        rw [him]; ring

end

end DedekindZetaZeroFree.Quantitative.PrincipalIntegratedXiControls

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.SpectralRegularity
section






namespace DedekindZetaZeroFree.Quantitative.SpectralData

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.Spectral

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem G_eq_recipe (s : ℂ) : G D s = D.recipe.G s := rfl

theorem G_differentiableOn : DifferentiableOn ℂ (G D) {s : ℂ | 1 < s.re} :=
  (PrincipalMellin.actual_principal_spectral_properties S η D.recipe).2.2.1

theorem G_bound (A B : ℝ) (hA : 1 < A) (hAB : A ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, A ≤ σ → σ ≤ B →
      ‖G D ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) := by
  obtain ⟨C, hC, hb⟩ :=
    (PrincipalMellin.actual_principal_spectral_properties S η D.recipe).2.2.2.1 A B hA hAB
  refine ⟨C + 1, by linarith, fun σ t h1 h2 => ?_⟩
  have h := hb σ ⟨h1, h2⟩ t
  have hpos : 0 < 1 + t ^ 2 := by positivity
  exact h.trans (div_le_div_of_nonneg_right (by linarith) hpos.le)

theorem G_line_continuous : Continuous (fun t : ℝ => G D (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  have hc : ContinuousOn (G D) {s : ℂ | 1 < s.re} := (G_differentiableOn D).continuousOn
  refine hc.comp_continuous (by fun_prop) (fun t => ?_)
  show 1 < ((((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
  first | (simp; norm_num) | simp | norm_num

theorem G_line_bound : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    ‖G D (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) := by
  obtain ⟨C, hC, hb⟩ := G_bound D 2 2 (by norm_num) le_rfl
  exact ⟨C, hC, fun t => hb 2 t le_rfl le_rfl⟩

theorem norm_rpow_line (Z : ℝ) (hZ : 0 < Z) (t : ℝ) :
    ‖(Z : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 61 / 100)‖ = Z ^ (139 / 100 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ]
  congr 1
  first | (simp; norm_num) | simp | norm_num

theorem integrable_bound : MeasureTheory.Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := by
  simpa using integrable_inv_one_add_sq

theorem f_integrable (Z : ℝ) (hZ : 0 < Z) :
    MeasureTheory.Integrable (fun t : ℝ =>
      (Z : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 61 / 100) *
        G D (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨C, hC, hb⟩ := G_line_bound D
  have hcont : Continuous (fun t : ℝ =>
      (Z : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 61 / 100) *
        G D (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    refine Continuous.mul ?_ (G_line_continuous D)
    exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hZ.ne'))
  refine ((integrable_bound.const_mul (Z ^ (139 / 100 : ℝ) * C)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_))
  rw [norm_mul, norm_rpow_line Z hZ t]
  calc _ ≤ Z ^ (139 / 100 : ℝ) * (C / (1 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left (hb t) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem f_continuousOn : ContinuousOn (f D) (Set.Ioi 0) := by
  intro Z0 hZ0
  have hZ0 : 0 < Z0 := hZ0
  apply ContinuousAt.continuousWithinAt
  obtain ⟨C, hC, hb⟩ := G_line_bound D
  have hnhds : Set.Ioo (Z0 / 2) (2 * Z0) ∈ nhds Z0 :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hcongr : f D =ᶠ[nhds Z0] fun Z : ℝ => (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, (Z : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 61 / 100) *
        G D (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    filter_upwards [Ioi_mem_nhds hZ0] with Z hZ
    have hZ : 0 < Z := hZ
    simp [f, hZ, comparisonVerticalIntegral]
  refine ContinuousAt.congr ?_ hcongr.symm
  refine ContinuousAt.const_mul ?_ _
  refine MeasureTheory.continuousAt_of_dominated (bound := fun t : ℝ =>
    (2 * Z0) ^ (139 / 100 : ℝ) * C * (1 + t ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · filter_upwards [Ioi_mem_nhds hZ0] with Z hZ
    have hZ : 0 < Z := hZ
    exact (f_integrable D Z hZ).aestronglyMeasurable
  · filter_upwards [hnhds] with Z hZ
    have hZ' : 0 < Z := by linarith [hZ.1]
    refine Filter.Eventually.of_forall fun t => ?_
    rw [norm_mul, norm_rpow_line Z hZ' t]
    calc _ ≤ (2 * Z0) ^ (139 / 100 : ℝ) * (C / (1 + t ^ 2)) :=
          mul_le_mul (Real.rpow_le_rpow hZ'.le hZ.2.le (by norm_num)) (hb t)
            (norm_nonneg _) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  · exact integrable_bound.const_mul _
  · refine Filter.Eventually.of_forall fun t => ?_
    refine ContinuousAt.mul ?_ continuousAt_const
    exact ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
      (Complex.ofReal_mem_slitPlane.mpr hZ0)

theorem rpow_mul_f (Z : ℝ) (hZ : 0 < Z) :
    (Z : ℂ) ^ (61 / 100 : ℂ) * f D Z =
      comparisonVerticalIntegral 2 (fun s => (Z : ℂ) ^ s * G D s) := by
  have hZ' : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  simp only [f, hZ, if_true, comparisonVerticalIntegral]
  rw [mul_left_comm, ← MeasureTheory.integral_const_mul]
  congr 2
  funext t
  rw [← mul_assoc, ← Complex.cpow_add _ _ hZ']
  congr 2
  ring

theorem numerator_differentiableOn :
    DifferentiableOn ℂ (fun s : ℂ => Complex.exp ((s - 5 / 6) ^ 2) * H D s)
      {s : ℂ | 31 / 32 < s.re} := by
  have hH : DifferentiableOn ℂ (fun s : ℂ => D.recipe.H s) {s : ℂ | (2 / 3 : ℝ) < s.re} :=
    PrincipalMellin.actual_principal_H_differentiable D.recipe
  have hsub : {s : ℂ | 31 / 32 < s.re} ⊆ {s : ℂ | (2 / 3 : ℝ) < s.re} := fun s hs => by
    simp only [Set.mem_setOf_eq] at hs ⊢
    linarith
  have hexp : DifferentiableOn ℂ (fun s : ℂ => Complex.exp ((s - 5 / 6) ^ 2))
      {s : ℂ | 31 / 32 < s.re} :=
    (by fun_prop : Differentiable ℂ (fun s : ℂ => Complex.exp ((s - 5 / 6) ^ 2))).differentiableOn
  exact hexp.mul (hH.mono hsub)

theorem numerator_ne_zero (s : ℂ) (hs : 31 / 32 < s.re) :
    Complex.exp ((s - 5 / 6) ^ 2) * H D s ≠ 0 := by
  have h : D.recipe.H s ≠ 0 :=
    PrincipalMellin.actual_principal_H_ne_zero D.recipe s (by linarith)
  exact mul_ne_zero (Complex.exp_ne_zero _) h

end

end DedekindZetaZeroFree.Quantitative.SpectralData

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.Flatness
section







namespace DedekindZetaZeroFree.Quantitative.TransformFlat

noncomputable section

open DedekindZetaZeroFree NumberField Filter Asymptotics Topology MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def g (Z : ℝ) : ℂ := ((Z ^ (61 / 100 : ℝ) : ℝ) : ℂ) * Spectral.f D Z

private def integrandH (x : ℝ) (t : ℝ) : ℂ :=
  (x : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
    Spectral.G D (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)

private lemma g_hinv (x : ℝ) (hx : 0 < x) :
    g D x = mellinInv (-2) (fun z : ℂ => Spectral.G D (-z)) x := by
  have h1 : g D x = comparisonVerticalIntegral 2
      (fun s => (x : ℂ) ^ s * Spectral.G D s) := by
    rw [← SpectralData.rpow_mul_f D x hx]
    unfold g
    rw [Complex.ofReal_cpow hx.le]
    congr 1
    norm_num
  rw [h1]
  have hint : ∀ y : ℝ,
      (x : ℂ) ^ (-(((-2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        Spectral.G D (-(((-2 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        = integrandH D x (-y) := by
    intro y
    unfold integrandH
    have e1 : -(((-2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        = ((2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
      push_cast <;> ring
    rw [e1]
  unfold comparisonVerticalIntegral mellinInv
  simp only [Complex.real_smul, smul_eq_mul]
  congr 1
  · push_cast <;> ring
  · simp_rw [hint]
    exact (integral_neg_eq_self (integrandH D x) volume).symm

private lemma G_decay (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc a b, ∀ t : ℝ,
      ‖Spectral.G D ((r : ℂ) + t * Complex.I)‖ ≤ C / (1 + t ^ 2) := by
  obtain ⟨C, hC, h⟩ := SpectralData.G_bound D a b ha hab
  exact ⟨C, hC.le, fun r hr t => h r t hr.1 hr.2⟩

private lemma g_package :
    ContinuousOn (g D) (Set.Ioi (0 : ℝ)) ∧
    LocallyIntegrableOn (g D) (Set.Ioi (0 : ℝ)) ∧
    (∀ b : ℝ, g D =O[nhdsWithin 0 (Set.Ioi (0 : ℝ))]
      (fun x : ℝ => Real.rpow x b)) ∧
    (∀ c : ℝ, 2 < c → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 → ‖g D x‖ ≤ C * Real.rpow x c) :=
  DedekindZetaZeroFree.mellin_right_shift_flat (Spectral.G D) (g D) (SpectralData.G_differentiableOn D)
    (G_decay D) (g_hinv D)

theorem f_flat (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 0 < Z → Z ≤ 1 → ‖Spectral.f D Z‖ ≤ C * Z ^ A := by
  obtain ⟨C, hC, hb⟩ := (g_package D).2.2.2 (A + 61 / 100 + 3) (by linarith)
  refine ⟨C + 1, by linarith, fun Z hZ hZ1 => ?_⟩
  have hp : 0 < Z ^ (61 / 100 : ℝ) := Real.rpow_pos_of_pos hZ _
  have hgn : ‖g D Z‖ = Z ^ (61 / 100 : ℝ) * ‖Spectral.f D Z‖ := by
    unfold g
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hbZ : ‖g D Z‖ ≤ C * Z ^ (A + 61 / 100 + 3) := hb Z hZ hZ1
  rw [hgn] at hbZ
  have hsplit : Z ^ (A + 61 / 100 + 3) = Z ^ (A + 3) * Z ^ (61 / 100 : ℝ) := by
    rw [← Real.rpow_add hZ]
    congr 1
    ring
  rw [hsplit] at hbZ
  have hmain : ‖Spectral.f D Z‖ ≤ C * Z ^ (A + 3) := by
    have key : Z ^ (61 / 100 : ℝ) * ‖Spectral.f D Z‖ ≤
        Z ^ (61 / 100 : ℝ) * (C * Z ^ (A + 3)) := by
      calc _ ≤ C * (Z ^ (A + 3) * Z ^ (61 / 100 : ℝ)) := hbZ
        _ = _ := by ring
    exact le_of_mul_le_mul_left key hp
  have hA3 : Z ^ (A + 3) ≤ Z ^ A :=
    Real.rpow_le_rpow_of_exponent_ge hZ hZ1 (by linarith)
  have hZA : 0 ≤ Z ^ A := (Real.rpow_pos_of_pos hZ A).le
  have h2 : C * Z ^ (A + 3) ≤ C * Z ^ A := mul_le_mul_of_nonneg_left hA3 hC
  calc ‖Spectral.f D Z‖ ≤ C * Z ^ (A + 3) := hmain
    _ ≤ C * Z ^ A := h2
    _ ≤ (C + 1) * Z ^ A := by rw [add_mul, one_mul]; linarith

theorem g_continuousOn : ContinuousOn (g D) (Set.Ioi (0 : ℝ)) :=
  (g_package D).1

theorem g_locallyIntegrableOn : LocallyIntegrableOn (g D) (Set.Ioi (0 : ℝ)) :=
  (g_package D).2.1

theorem g_isBigO_zero (b : ℝ) :
    g D =O[𝓝[>] (0 : ℝ)] (fun Z : ℝ => Z ^ b) :=
  (g_package D).2.2.1 b

end

end DedekindZetaZeroFree.Quantitative.TransformFlat

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.StripControls
section









namespace DedekindZetaZeroFree.Quantitative.PrincipalStripControls

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions Set Filter Complex
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def DecayOn (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C T0 : ℝ, ∀ x ∈ Icc a b, ∀ y : ℝ, T0 ≤ |y| →
    ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ (-B)

def kern (u : D.Row) (Z : ℝ) (ξ w z : ℂ) : ℂ := kernelWith D (rowContLocal D) u ξ w z Z

def Iz (u : D.Row) (Z v : ℝ) (ξ w : ℂ) : ℂ :=
  comparisonVerticalIntegral v (fun z => kern D u Z ξ w z)

def Iwz (u : D.Row) (Z y v : ℝ) (ξ : ℂ) : ℂ :=
  comparisonVerticalIntegral y (fun w => Iz D u Z v ξ w)

def wResidueExplicit (u : D.Row) (ξ z : ℂ) (Z : ℝ) : ℂ :=
  Spectral.RS D * D.W1Hat 1 * PrincipalResidueFormulas.remainingKernel D u ξ z Z

def zResidueExplicit (ξ : ℂ) (Z : ℝ) : ℂ :=
  Spectral.c₀ D * (Z : ℂ) ^ (ξ - 61 / 100) * Spectral.G D ξ

theorem one_lt_x₁ : (1 : ℝ) < Scales.rightLine := by
  unfold Scales.rightLine Scales.contourOffset; norm_num

theorem strip_re_one_lt {a b : ℝ} (ha : Scales.rightLine ≤ a) {s : ℂ}
    (hs : s ∈ comparisonClosedStrip a b) : 1 < s.re :=
  lt_of_lt_of_le one_lt_x₁ (ha.trans hs.1)

theorem re_x₁_line (s : ℝ) : (((Scales.rightLine : ℂ) + (s : ℂ) * I)).re = Scales.rightLine := by
  simp

theorem re_z_line (t : ℝ) :
    ((((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)).re = 1 / 6 + Scales.contourOffset := by
  simp

theorem six_mul_ne_one_of_re {z : ℂ} (h : z.re ≠ 1 / 6) : 6 * z ≠ 1 := by
  intro h1
  apply h
  have h2 := congrArg Complex.re h1
  have h3 : (6 * z).re = 6 * z.re := by simp
  rw [h3] at h2
  simp at h2
  linarith

variable {D} in

theorem kern_w_tendsto (u : D.Row) (hu : u.u = 1) (ξ z : ℂ) (Z : ℝ) (hZ : 0 < Z)
    (hξ : 1 < ξ.re) (hz : 1 / 20 - EulerDomain.pad ≤ z.re) (hz6 : 6 * z ≠ 1) :
    Tendsto (fun w : ℂ => (w - 1) * kernelWith D (rowContLocal D) u ξ w z Z)
      (𝓝[≠] (1 : ℂ))
      (𝓝 (Spectral.RS D * D.W1Hat 1 * PrincipalResidueFormulas.remainingKernel D u ξ z Z)) := by
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hmem : ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar := by
    simp only [EulerDomain.OmegaStar, Set.mem_setOf_eq, Complex.one_re]
    simp only [EulerDomain.pad] at hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hHu : ContinuousAt (fun w : ℂ => EulerDomain.Hu D u ξ w z) 1 := by
    have hd := (EulerDomain.Hu_normal_convergence D u).2.2.1
    have hat : DifferentiableAt ℂ
        (fun p : EulerDomain.Coordinates => EulerDomain.Hu D u p.1 p.2.1 p.2.2) (ξ, 1, z) :=
      hd.differentiableAt (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
    have hc : Continuous fun w : ℂ => ((ξ, w, z) : EulerDomain.Coordinates) := by fun_prop
    exact ContinuousAt.comp (f := fun w : ℂ => ((ξ, w, z) : EulerDomain.Coordinates)) (x := 1)
      hat.continuousAt hc.continuousAt
  have hW : Continuous D.W1Hat :=
    (ProbeSheet.MellinProof.realWeight_mellin_differentiable D.recipe.probe.W1).continuous
  have hpow : ContinuousAt (fun w : ℂ => (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
      (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1))) 1 :=
    ContinuousAt.const_cpow (by fun_prop) (Or.inl hZc)
  have hQ := (hpow.mul hW.continuousAt).mul hHu
  have hlim := ((Spectral.RS_spec D).mul (hQ.tendsto.mono_left nhdsWithin_le_nhds)).mul_const
    (Complex.exp ((ξ + z - 1) ^ 2) * D.M z * (D.q u : ℂ) ^ (-z) *
      (D.zetaSCont (6 * z) / D.Llam u ξ))
  have hev : ∀ᶠ w in nhdsWithin (1 : ℂ) {1}ᶜ,
      ((w - 1) * D.zetaSCont w * ((Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
          (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1)) * D.W1Hat w *
          EulerDomain.Hu D u ξ w z)) *
        (Complex.exp ((ξ + z - 1) ^ 2) * D.M z * (D.q u : ℂ) ^ (-z) *
          (D.zetaSCont (6 * z) / D.Llam u ξ)) =
      (w - 1) * kernelWith D (rowContLocal D) u ξ w z Z := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hpos : ∀ᶠ w in nhdsWithin (1 : ℂ) {1}ᶜ, 0 < w.re :=
      eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds (by simp))
    filter_upwards [hpos, self_mem_nhdsWithin] with w hw hw1
    have hw1' : w ≠ 1 := hw1
    unfold kernelWith rowContLocal
    rw [PrincipalResidueFormulas.Lpsi_principal_eq D u hu w hw hw1']
    ring
  have hfin := Filter.Tendsto.congr' hev hlim
  convert hfin using 2
  unfold PrincipalResidueFormulas.remainingKernel
  first
    | (simp only [Pi.mul_apply, sub_self, mul_zero, add_zero]; ring)
    | (beta_reduce; ring_nf)
    | (simp; ring)

variable {D} in

theorem wResidue_tendsto (u : D.Row) (hu : u.u = 1) (ξ : ℂ) (hξ : 1 < ξ.re) (Z : ℝ)
    (hZ : 0 < Z) :
    Tendsto (fun z : ℂ => (z - 1 / 6) * wResidueLocal D u ξ z Z)
      (𝓝[≠] (1 / 6 : ℂ))
      (𝓝 (Spectral.c₀ D * (Z : ℂ) ^ (ξ - 61 / 100) * Spectral.G D ξ)) := by
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hne1 : ξ ≠ 1 := fun h => by rw [h] at hξ; simp at hξ
  have h16 : (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) := by
    first | norm_num | simp | (push_cast; ring)
  have h16re : ((1 / 6 : ℂ)).re = 1 / 6 := by rw [h16, Complex.ofReal_re]
  have hmem : ((ξ, (1 : ℂ), (1 / 6 : ℂ)) : EulerDomain.Coordinates) ∈
      EulerDomain.OmegaStar := by
    simp only [EulerDomain.OmegaStar, Set.mem_setOf_eq, Complex.one_re, h16re]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hHuz : ContinuousAt (fun z : ℂ => EulerDomain.Hu D u ξ 1 z) (1 / 6) := by
    have hd := (EulerDomain.Hu_normal_convergence D u).2.2.1
    have hat : DifferentiableAt ℂ
        (fun p : EulerDomain.Coordinates => EulerDomain.Hu D u p.1 p.2.1 p.2.2)
        (ξ, 1, 1 / 6) :=
      hd.differentiableAt (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
    have hc : Continuous fun z : ℂ => ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates) := by
      fun_prop
    exact ContinuousAt.comp
      (f := fun z : ℂ => ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates)) (x := 1 / 6)
      hat.continuousAt hc.continuousAt
  have hMopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hM : ContinuousAt D.M (1 / 6) :=
    (D.M_differentiableOn.differentiableAt
      (hMopen.mem_nhds (by show (0 : ℝ) < ((1 / 6 : ℂ)).re; rw [h16re]; norm_num))).continuousAt
  have hpow : ContinuousAt (fun z : ℂ => (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
      (Scales.smoothingExponent : ℂ) * z)) (1 / 6) :=
    ContinuousAt.const_cpow (by fun_prop) (Or.inl hZc)
  have hexp : ContinuousAt (fun z : ℂ => Complex.exp ((ξ + z - 1) ^ 2)) (1 / 6) :=
    (Complex.continuous_exp.comp
      (by fun_prop : Continuous fun z : ℂ => (ξ + z - 1) ^ 2)).continuousAt
  have hT : ContinuousAt (fun z : ℂ => (Spectral.RS D * D.W1Hat 1) *
      (((Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z) *
        Complex.exp ((ξ + z - 1) ^ 2) * D.M z * EulerDomain.Hu D u ξ 1 z) / D.Llam u ξ))
      (1 / 6) :=
    ((((hpow.mul hexp).mul hM).mul hHuz).div_const _).const_mul _
  have hlim := (PrincipalResidueFormulas.zetaSCont_six_residue D).mul
    (hT.tendsto.mono_left nhdsWithin_le_nhds)
  have hre : ∀ᶠ z in nhdsWithin (1 / 6 : ℂ) {1 / 6}ᶜ, 1 / 20 - EulerDomain.pad < z.re := by
    have hopen : IsOpen {z : ℂ | 1 / 20 - EulerDomain.pad < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hm : ∀ᶠ z in nhds (1 / 6 : ℂ), 1 / 20 - EulerDomain.pad < z.re :=
      hopen.mem_nhds (by
        show 1 / 20 - EulerDomain.pad < ((1 / 6 : ℂ)).re
        rw [h16re]; simp only [EulerDomain.pad]; norm_num)
    exact eventually_nhdsWithin_of_eventually_nhds hm
  have hev : ∀ᶠ z in nhdsWithin (1 / 6 : ℂ) {1 / 6}ᶜ,
      (z - 1 / 6) * D.zetaSCont (6 * z) * ((Spectral.RS D * D.W1Hat 1) *
      (((Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z) *
        Complex.exp ((ξ + z - 1) ^ 2) * D.M z * EulerDomain.Hu D u ξ 1 z) / D.Llam u ξ)) =
      (z - 1 / 6) * wResidueLocal D u ξ z Z := by
    filter_upwards [hre, self_mem_nhdsWithin] with z hz hz1
    have hz1' : z ≠ 1 / 6 := hz1
    have h6 : 6 * z ≠ 1 := by
      intro h
      apply hz1'
      linear_combination h / 6
    rw [PrincipalResidueFormulas.wResidue_eq D u hu ξ z Z hZ hξ hz.le h6,
      PrincipalResidueFormulas.remainingKernel_principal D u hu]
    ring
  have hfin := Filter.Tendsto.congr' hev hlim
  have hE : (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * (1 / 6)) =
      (Z : ℂ) ^ (ξ - 61 / 100) := by
    congr 1
    simp only [Scales.xExponent, Scales.smoothingExponent]
    push_cast
    ring
  have hex : Complex.exp ((ξ + 1 / 6 - 1) ^ 2) = Complex.exp ((ξ - 5 / 6) ^ 2) := by
    congr 1
    ring
  convert hfin using 2
  beta_reduce
  rw [hE, hex, PrincipalResidueFormulas.Hu_slice_eq_H D u hu ξ hξ,
    PrincipalResidueFormulas.Llam_principal_eq D u hu ξ (by linarith) hne1]
  unfold Spectral.c₀ Spectral.G
  ring

set_option maxHeartbeats 1000000 in
theorem zetaSCont_six_diffAt (z : ℂ) (h0 : 0 < z.re) (hz6 : 6 * z ≠ 1) :
    DifferentiableAt ℂ (fun z : ℂ => D.zetaSCont (6 * z)) z := by
  have hm : (6 * z) ∈ ({s : ℂ | (0 : ℝ) < s.re} \ {(1 : ℂ)}) := by
    refine ⟨?_, hz6⟩
    show (0 : ℝ) < (6 * z).re
    have : (6 * z).re = 6 * z.re := by simp
    rw [this]; linarith
  have h1 := (PrincipalResidueFormulas.zetaSCont_analytic D (6 * z) hm).differentiableAt
  have h2 : DifferentiableAt ℂ (fun z : ℂ => 6 * z) z :=
    (differentiableAt_id.const_mul (6 : ℂ))
  have h3 : DifferentiableAt ℂ (D.zetaSCont ∘ (fun z : ℂ => 6 * z)) z :=
    DifferentiableAt.comp z h1 h2
  exact h3

set_option maxHeartbeats 1000000 in
theorem Hu_diffAt_w (u : D.Row) (ξ w z : ℂ)
    (hmem : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar) :
    DifferentiableAt ℂ (fun w : ℂ => EulerDomain.Hu D u ξ w z) w := by
  have hd := (EulerDomain.Hu_normal_convergence D u).2.2.1
  have h1 : DifferentiableAt ℂ
      (fun p : EulerDomain.Coordinates => EulerDomain.Hu D u p.1 p.2.1 p.2.2) (ξ, w, z) :=
    hd.differentiableAt (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => ((ξ, w, z) : EulerDomain.Coordinates)) w :=
    (differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _))
  have h3 : DifferentiableAt ℂ ((fun p : EulerDomain.Coordinates =>
      EulerDomain.Hu D u p.1 p.2.1 p.2.2) ∘
      (fun w : ℂ => ((ξ, w, z) : EulerDomain.Coordinates))) w :=
    DifferentiableAt.comp w h1 h2
  exact h3

set_option maxHeartbeats 1000000 in
theorem kern_diffAt_w (u : D.Row) (Z : ℝ) (hZ : 0 < Z) (ξ w z : ℂ)
    (hmem : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar)
    (hw0 : 0 < w.re) (hw1 : w ≠ 1) :
    DifferentiableAt ℂ (fun w => kern D u Z ξ w z) w := by
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hW : Differentiable ℂ D.W1Hat :=
    ProbeSheet.MellinProof.realWeight_mellin_differentiable D.recipe.probe.W1
  have hL : DifferentiableAt ℂ (D.Lpsi u) w := (D.Lpsi_analyticOnNhd u w ⟨hw0, hw1⟩).differentiableAt
  have hHu := Hu_diffAt_w D u ξ w z hmem
  have hpow : DifferentiableAt ℂ (fun w : ℂ => (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
      (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1))) w :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hZc)
  unfold kern kernelWith rowContLocal
  exact ((((hpow.mul (differentiableAt_const _)).mul (differentiableAt_const _)).mul
    (hW w)).mul (differentiableAt_const _)).mul
    ((((differentiableAt_const _).mul hL).mul hHu).div_const _)

set_option maxHeartbeats 1000000 in
theorem kern_diffAt_z (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 0 < Z) (ξ w z : ℂ)
    (hmem : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar)
    (hz0 : 0 < z.re) (hz6 : 6 * z ≠ 1) :
    DifferentiableAt ℂ (fun z => kern D u Z ξ w z) z := by
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hq0 : (D.q u : ℂ) ≠ 0 := by
    rw [PrincipalResidueFormulas.q_principal D u hu]; simp
  have hMopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hM : DifferentiableAt ℂ D.M z :=
    D.M_differentiableOn.differentiableAt (hMopen.mem_nhds hz0)
  have hζ := zetaSCont_six_diffAt D z hz0 hz6
  have hHu : DifferentiableAt ℂ (fun z : ℂ => EulerDomain.Hu D u ξ w z) z := by
    have hd := (EulerDomain.Hu_normal_convergence D u).2.2.1
    have h1 : DifferentiableAt ℂ
        (fun p : EulerDomain.Coordinates => EulerDomain.Hu D u p.1 p.2.1 p.2.2) (ξ, w, z) :=
      hd.differentiableAt (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => ((ξ, w, z) : EulerDomain.Coordinates)) z :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
    have h3 : DifferentiableAt ℂ ((fun p : EulerDomain.Coordinates =>
        EulerDomain.Hu D u p.1 p.2.1 p.2.2) ∘
        (fun z : ℂ => ((ξ, w, z) : EulerDomain.Coordinates))) z :=
      DifferentiableAt.comp z h1 h2
    exact h3
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
      (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1))) z :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hZc)
  have hexp : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((ξ + z - 1) ^ 2)) z :=
    DifferentiableAt.cexp (by fun_prop)
  have hqz : DifferentiableAt ℂ (fun z : ℂ => (D.q u : ℂ) ^ (-z)) z :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hq0)
  unfold kern kernelWith rowContLocal
  exact ((((hpow.mul hexp).mul hM).mul (differentiableAt_const _)).mul hqz).mul
    (((hζ.mul (differentiableAt_const _)).mul hHu).div_const _)

theorem kern_z_holo (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ)
    (hξ : ξ.re ∈ Icc Scales.rightLine 4) (hw : w.re ∈ Icc Scales.rightLine 4) :
    DifferentiableOn ℂ (fun z => kern D u Z ξ w z)
      (comparisonClosedStrip (1 / 6 + Scales.contourOffset) 2) := by
  have hZpos : 0 < Z := by linarith
  have hx1 := one_lt_x₁
  have hξ1 : Scales.rightLine ≤ ξ.re := hξ.1
  have hw1 : Scales.rightLine ≤ w.re := hw.1
  intro z hz
  have hz1 : 1 / 6 + Scales.contourOffset ≤ z.re := hz.1
  have hδ : (0 : ℝ) < Scales.contourOffset := by unfold Scales.contourOffset; norm_num
  have hz6 : 6 * z ≠ 1 := by
    apply six_mul_ne_one_of_re
    intro h; linarith
  have hmem : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar := by
    simp only [EulerDomain.OmegaStar, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  exact (kern_diffAt_z D u hu Z hZpos ξ w z hmem (by linarith) hz6).differentiableWithinAt

theorem kern_z_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ)
    (hξ : ξ.re ∈ Icc Scales.rightLine 4) (hw : w.re ∈ Icc Scales.rightLine 4) :
    DecayOn (fun z => kern D u Z ξ w z) (1 / 6 + Scales.contourOffset) 2 :=
  DedekindZetaZeroFree.Quantitative.PrincipalPointwiseDecay.kern_z_decay D u hu Z hZ ξ w hξ hw

theorem Iz_w_holo (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (ξ : ℂ)
    (hξ : ξ.re ∈ Icc Scales.rightLine 4) :
    DifferentiableOn ℂ (fun w => Iz D u Z (1 / 6 + Scales.contourOffset) ξ w)
      (comparisonClosedStrip Scales.rightLine 4) :=
  DedekindZetaZeroFree.Quantitative.PrincipalIntegratedWControls.Iz_w_holo D u hu Z hZ ξ hξ

theorem Iz_w_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (ξ : ℂ)
    (hξ : ξ.re ∈ Icc Scales.rightLine 4) :
    DecayOn (fun w => Iz D u Z (1 / 6 + Scales.contourOffset) ξ w) Scales.rightLine 4 :=
  DedekindZetaZeroFree.Quantitative.PrincipalIntegratedWControls.Iz_w_decay D u hu Z hZ ξ hξ

theorem Iwz_xi_holo (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    DifferentiableOn ℂ (fun ξ => Iwz D u Z Scales.rightLine (1 / 6 + Scales.contourOffset) ξ)
      (comparisonClosedStrip Scales.rightLine 4) :=
  DedekindZetaZeroFree.Quantitative.PrincipalIntegratedXiControls.Iwz_xi_holo D u hu Z hZ

theorem Iwz_xi_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    DecayOn (fun ξ => Iwz D u Z Scales.rightLine (1 / 6 + Scales.contourOffset) ξ) Scales.rightLine 4 :=
  DedekindZetaZeroFree.Quantitative.PrincipalIntegratedXiControls.Iwz_xi_decay D u hu Z hZ

theorem kern_w_holo (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (s t : ℝ) :
    DifferentiableOn ℂ
      (fun w => kern D u Z ((Scales.rightLine : ℂ) + (s : ℂ) * I) w
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I))
      (comparisonClosedStrip (9 / 10) Scales.rightLine \ {1}) := by
  have hZpos : 0 < Z := by linarith
  have hx1 := one_lt_x₁
  have hδ : (0 : ℝ) < Scales.contourOffset := by unfold Scales.contourOffset; norm_num
  have hξre := re_x₁_line s
  have hzre := re_z_line t
  intro w hw
  have hw1 : 9 / 10 ≤ w.re := hw.1.1
  have hw0 : w ≠ 1 := hw.2
  have hmem : ((((Scales.rightLine : ℂ) + (s : ℂ) * I), w,
      (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)) : EulerDomain.Coordinates) ∈
      EulerDomain.OmegaStar := by
    simp only [EulerDomain.OmegaStar, Set.mem_setOf_eq, hξre, hzre]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  exact (kern_diffAt_w D u Z hZpos _ w _ hmem (by linarith) hw0).differentiableWithinAt

theorem kern_w_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (s t : ℝ) :
    DecayOn
      (fun w => kern D u Z ((Scales.rightLine : ℂ) + (s : ℂ) * I) w
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)) (9 / 10) Scales.rightLine :=
  DedekindZetaZeroFree.Quantitative.PrincipalPointwiseDecay.kern_w_decay D u hu Z hZ s t

theorem kern_w_residue (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (s t : ℝ) :
    Tendsto (fun w : ℂ => (w - 1) *
        kern D u Z ((Scales.rightLine : ℂ) + (s : ℂ) * I) w
          (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I))
      (𝓝[≠] (1 : ℂ))
      (𝓝 (wResidueExplicit D u ((Scales.rightLine : ℂ) + (s : ℂ) * I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I) Z)) := by
  have hz6 : 6 * (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
    apply six_mul_ne_one_of_re
    rw [re_z_line]
    unfold Scales.contourOffset
    norm_num
  exact kern_w_tendsto u hu _ _ Z (by linarith) (by rw [re_x₁_line]; exact one_lt_x₁)
    (by rw [re_z_line]; unfold EulerDomain.pad Scales.contourOffset; norm_num) hz6

set_option maxHeartbeats 1000000 in
theorem Hu_diffAt_z (u : D.Row) (ξ z : ℂ)
    (hmem : ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar) :
    DifferentiableAt ℂ (fun z : ℂ => EulerDomain.Hu D u ξ 1 z) z := by
  have hd := (EulerDomain.Hu_normal_convergence D u).2.2.1
  have h1 : DifferentiableAt ℂ
      (fun p : EulerDomain.Coordinates => EulerDomain.Hu D u p.1 p.2.1 p.2.2) (ξ, 1, z) :=
    hd.differentiableAt (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates)) z :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
  have h3 : DifferentiableAt ℂ ((fun p : EulerDomain.Coordinates =>
      EulerDomain.Hu D u p.1 p.2.1 p.2.2) ∘
      (fun z : ℂ => ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates))) z :=
    DifferentiableAt.comp z h1 h2
  exact h3

set_option maxHeartbeats 1000000 in
theorem wResidueExplicit_diffAt (u : D.Row) (Z : ℝ) (hZ : 0 < Z) (ξ z : ℂ)
    (hmem : ((ξ, (1 : ℂ), z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar)
    (hz0 : 0 < z.re) (hz6 : 6 * z ≠ 1) :
    DifferentiableAt ℂ (fun z => Spectral.RS D * D.W1Hat 1 *
        ((Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z) *
          Complex.exp ((ξ + z - 1) ^ 2) * D.M z *
            (D.zetaSCont (6 * z) * EulerDomain.Hu D u ξ 1 z / D.Llam u ξ))) z := by
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hMopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hHu := Hu_diffAt_z D u ξ z hmem
  have hM : DifferentiableAt ℂ D.M z :=
    D.M_differentiableOn.differentiableAt (hMopen.mem_nhds hz0)
  have hζ := zetaSCont_six_diffAt D z hz0 hz6
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 +
      (Scales.smoothingExponent : ℂ) * z)) z :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hZc)
  have hexp : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((ξ + z - 1) ^ 2)) z :=
    DifferentiableAt.cexp (by fun_prop)
  exact (((hpow.mul hexp).mul hM).mul ((hζ.mul hHu).div_const _)).const_mul _

set_option maxHeartbeats 1000000 in
theorem wResidue_z_holo (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (s : ℝ) :
    DifferentiableOn ℂ
      (fun z => wResidueLocal D u ((Scales.rightLine : ℂ) + (s : ℂ) * I) z Z)
      (comparisonClosedStrip (1 / 20) (1 / 6 + Scales.contourOffset) \ {1 / 6}) := by
  have hZpos : 0 < Z := by linarith
  have hξre := re_x₁_line s
  have hx1 := one_lt_x₁
  have hat : ∀ z ∈ comparisonClosedStrip (1 / 20) (1 / 6 + Scales.contourOffset) \ {1 / 6},
      DifferentiableAt ℂ (fun z => Spectral.RS D * D.W1Hat 1 *
        ((Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ((Scales.rightLine : ℂ) + (s : ℂ) * I) - 1 +
            (Scales.smoothingExponent : ℂ) * z) *
          Complex.exp ((((Scales.rightLine : ℂ) + (s : ℂ) * I) + z - 1) ^ 2) * D.M z *
            (D.zetaSCont (6 * z) * EulerDomain.Hu D u ((Scales.rightLine : ℂ) + (s : ℂ) * I) 1 z /
              D.Llam u ((Scales.rightLine : ℂ) + (s : ℂ) * I)))) z := by
    intro z hz
    have hz1 : 1 / 20 ≤ z.re := hz.1.1
    have hz6 : 6 * z ≠ 1 := by
      intro h
      apply hz.2
      show z = 1 / 6
      linear_combination h / 6
    have hmem : ((((Scales.rightLine : ℂ) + (s : ℂ) * I), (1 : ℂ), z) : EulerDomain.Coordinates) ∈
        EulerDomain.OmegaStar := by
      simp only [EulerDomain.OmegaStar, Set.mem_setOf_eq, Complex.one_re, hξre]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    exact wResidueExplicit_diffAt D u Z hZpos _ z hmem (by linarith) hz6
  refine DifferentiableOn.congr (fun z hz => (hat z hz).differentiableWithinAt) ?_
  intro z hz
  have hz6 : 6 * z ≠ 1 := by
    intro h
    apply hz.2
    show z = 1 / 6
    linear_combination h / 6
  have h20 : 1 / 20 - EulerDomain.pad ≤ z.re := by
    have := hz.1.1
    unfold EulerDomain.pad; linarith
  rw [PrincipalResidueFormulas.wResidue_eq D u hu _ z Z hZpos (by rw [hξre]; exact hx1) h20 hz6,
    PrincipalResidueFormulas.remainingKernel_principal D u hu]

theorem wResidue_z_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (s : ℝ) :
    DecayOn (fun z => wResidueLocal D u ((Scales.rightLine : ℂ) + (s : ℂ) * I) z Z)
      (1 / 20) (1 / 6 + Scales.contourOffset) :=
  DedekindZetaZeroFree.Quantitative.PrincipalPointwiseDecay.wResidue_z_decay D u hu Z hZ s

theorem wResidue_z_residue (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (s : ℝ) :
    Tendsto (fun z : ℂ => (z - 1 / 6) *
        wResidueLocal D u ((Scales.rightLine : ℂ) + (s : ℂ) * I) z Z)
      (𝓝[≠] (1 / 6 : ℂ))
      (𝓝 (zResidueExplicit D ((Scales.rightLine : ℂ) + (s : ℂ) * I) Z)) :=
  wResidue_tendsto u hu _ (by rw [re_x₁_line]; exact one_lt_x₁) Z (by linarith)

theorem zResidue_xi_holo (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    DifferentiableOn ℂ (fun ξ => zResidueLocal D u ξ Z)
      (comparisonClosedStrip Scales.rightLine 2) := by
  have hZpos : 0 < Z := by linarith
  have hZ0 : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
  have hsub : comparisonClosedStrip Scales.rightLine 2 ⊆ {s : ℂ | 1 < s.re} :=
    fun s hs => strip_re_one_lt le_rfl hs
  have hG : DifferentiableOn ℂ (Spectral.G D) {s : ℂ | 1 < s.re} :=
    SpectralData.G_differentiableOn D
  have hpow : Differentiable ℂ (fun ξ : ℂ => (Z : ℂ) ^ (ξ - 61 / 100)) := fun ξ =>
    (differentiableAt_id.sub_const _).const_cpow (Or.inl hZ0)
  have hex : DifferentiableOn ℂ (fun ξ => zResidueExplicit D ξ Z)
      (comparisonClosedStrip Scales.rightLine 2) :=
    ((differentiableOn_const _).mul hpow.differentiableOn).mul (hG.mono hsub)
  exact hex.congr fun ξ hξ =>
    PrincipalResidueFormulas.zResidue_eq D u hu ξ (strip_re_one_lt le_rfl hξ) Z hZpos

theorem zResidue_xi_gaussian_decay (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    ∃ C : ℝ, ∀ x ∈ Icc Scales.rightLine 2, ∀ y : ℝ,
      ‖zResidueLocal D u ((x : ℂ) + (y : ℂ) * I) Z‖ ≤ C * Real.exp (-(y ^ 2) / 2) := by
  have hZpos : 0 < Z := by linarith
  have hx1 := one_lt_x₁
  obtain ⟨CH, hCH, hH⟩ := EulerSubpower.Hu_subpower D (1 / 10) (by norm_num) 1 (by norm_num)
  obtain ⟨Cz, hCz, hz⟩ := RightHeckeBounds.zetaSCont_inv_norm_le_right D Scales.rightLine hx1
  have h16 : (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) := by
    first | norm_num | simp | (push_cast; ring)
  have h16re : ((1 / 6 : ℂ)).re = 1 / 6 := by rw [h16, Complex.ofReal_re]
  refine ⟨‖Spectral.c₀ D‖ * (Z ^ (139 / 100 : ℝ) * (Real.exp 2 * (CH * Cz))), fun x hx y => ?_⟩
  have hxx1 : Scales.rightLine ≤ x := hx.1
  have hx2 : x ≤ 2 := hx.2
  have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have hξ1 : 1 < ((x : ℂ) + (y : ℂ) * I).re := by rw [hre]; linarith
  rw [PrincipalResidueFormulas.zResidue_eq D u hu _ hξ1 Z hZpos]
  have hHb : ‖Spectral.H D ((x : ℂ) + (y : ℂ) * I)‖ ≤ CH := by
    rw [← PrincipalResidueFormulas.Hu_slice_eq_H D u hu _ hξ1]
    have hmem : ((((x : ℂ) + (y : ℂ) * I), (1 : ℂ), (1 / 6 : ℂ)) : EulerDomain.Coordinates) ∈
        EulerDomain.OmegaStarMargin (1 / 10) := by
      simp only [EulerDomain.OmegaStarMargin, Set.mem_setOf_eq, Complex.one_re, h16re, hre]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    have h := (hH u _ hmem).2
    rw [PrincipalResidueFormulas.q_principal D u hu, Real.one_rpow, mul_one] at h
    exact h
  have hζb : ‖(D.zetaSCont ((x : ℂ) + (y : ℂ) * I))⁻¹‖ ≤ Cz := hz _ (by rw [hre]; exact hxx1)
  have hsq : ((((x : ℂ) + (y : ℂ) * I) - 5 / 6) ^ 2).re = (x - 5 / 6) ^ 2 - y ^ 2 := by
    have : ((x : ℂ) + (y : ℂ) * I) - 5 / 6 = ((x - 5 / 6 : ℝ) : ℂ) + (y : ℂ) * I := by
      push_cast; ring
    rw [this, pow_two]
    simp [Complex.mul_re]
    ring
  have hGb : ‖Spectral.G D ((x : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp 2 * (CH * Cz) * Real.exp (-(y ^ 2) / 2) := by
    unfold Spectral.G
    rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_exp, hsq]
    have hE : Real.exp ((x - 5 / 6) ^ 2 - y ^ 2) ≤ Real.exp 2 * Real.exp (-(y ^ 2) / 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg y]
    have h1 : Real.exp ((x - 5 / 6) ^ 2 - y ^ 2) * ‖Spectral.H D ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (Real.exp 2 * Real.exp (-(y ^ 2) / 2)) * CH :=
      mul_le_mul hE hHb (norm_nonneg _) (by positivity)
    calc Real.exp ((x - 5 / 6) ^ 2 - y ^ 2) * ‖Spectral.H D ((x : ℂ) + (y : ℂ) * I)‖ *
          ‖(D.zetaSCont ((x : ℂ) + (y : ℂ) * I))⁻¹‖
        ≤ ((Real.exp 2 * Real.exp (-(y ^ 2) / 2)) * CH) * Cz :=
          mul_le_mul h1 hζb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hZn : ‖(Z : ℂ) ^ (((x : ℂ) + (y : ℂ) * I) - 61 / 100)‖ ≤ Z ^ (139 / 100 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZpos]
    have : (((x : ℂ) + (y : ℂ) * I) - 61 / 100).re = x - 61 / 100 := by
      have h61 : (61 / 100 : ℂ) = ((61 / 100 : ℝ) : ℂ) := by push_cast; ring
      rw [h61]; simp
    rw [this]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    linarith
  rw [norm_mul, norm_mul]
  calc ‖Spectral.c₀ D‖ * ‖(Z : ℂ) ^ (((x : ℂ) + (y : ℂ) * I) - 61 / 100)‖ *
        ‖Spectral.G D ((x : ℂ) + (y : ℂ) * I)‖
      ≤ ‖Spectral.c₀ D‖ * Z ^ (139 / 100 : ℝ) *
        (Real.exp 2 * (CH * Cz) * Real.exp (-(y ^ 2) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hZn (norm_nonneg _)) hGb (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

end

end DedekindZetaZeroFree.Quantitative.PrincipalStripControls

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.Deformation
section







namespace DedekindZetaZeroFree.Quantitative.PrincipalContourDeformation

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions DedekindZetaZeroFree.Quantitative.EulerDomain MeasureTheory Set Filter Complex
open scoped Classical Topology

theorem verticalIntegral_eq_of_decay {a b : ℝ} {f : ℂ → ℂ} (hab : a < b)
    (hf : DifferentiableOn ℂ f (comparisonClosedStrip a b)) (C T0 : ℝ)
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ, T0 ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ (-2 : ℝ)) :
    comparisonVerticalIntegral b f = comparisonVerticalIntegral a f := by
  set m : ℝ := (a + b) / 2 with hm
  have ham : a < ((m : ℂ)).re := by simp [hm]; linarith
  have hmb : ((m : ℂ)).re < b := by simp [hm]; linarith
  have hnb : comparisonClosedStrip a b ∈ 𝓝 (m : ℂ) := by
    apply Filter.mem_of_superset
      (((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        (show a < (m : ℂ).re ∧ (m : ℂ).re < b from ⟨ham, hmb⟩))
    intro z hz
    exact ⟨hz.1.le, hz.2.le⟩
  have hcont : ContinuousAt f (m : ℂ) := (hf.differentiableAt hnb).continuousAt
  have hres : Tendsto (fun z : ℂ => (z - (m : ℂ)) * f z) (𝓝[≠] (m : ℂ)) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ => (z - (m : ℂ)) * f z) (𝓝 (m : ℂ)) (𝓝 ((m - m : ℂ) * f m)) :=
      ((continuous_id.sub continuous_const).continuousAt.mul hcont).tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  have := SimplePoleVerticalShift.verticalIntegral_sub_eq_residue_of_decay ham hmb
    (hf.mono diff_subset) hres C T0 hbound
  linear_combination this

private theorem decay_two {f : ℂ → ℂ} {a b : ℝ}
    (h : PrincipalStripControls.DecayOn f a b) :
    ∃ C T0 : ℝ, ∀ x ∈ Icc a b, ∀ y : ℝ, T0 ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ (-2 : ℝ) :=
  h 2 (by norm_num)

private theorem re_eq (x s : ℝ) : ((x : ℂ) + (s : ℂ) * I).re = x := by simp

private theorem gauss_le (y : ℝ) : Real.exp (-(y ^ 2) / 2) ≤ 4 * (1 + |y|) ^ (-2 : ℝ) := by
  have h1 : (1 : ℝ) + y ^ 2 / 2 ≤ Real.exp (y ^ 2 / 2) := by
    have := Real.add_one_le_exp (y ^ 2 / 2); linarith
  have hpos : 0 < 1 + y ^ 2 / 2 := by positivity
  have hexp : Real.exp (-(y ^ 2) / 2) = (Real.exp (y ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have h2 : (Real.exp (y ^ 2 / 2))⁻¹ ≤ (1 + y ^ 2 / 2)⁻¹ := inv_anti₀ hpos h1
  have h3 : (1 + |y|) ^ (-2 : ℝ) = ((1 + |y|) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  rw [hexp, h3]
  refine h2.trans ?_
  have hab : 0 < (1 + |y|) ^ 2 := by positivity
  have h4 : (1 + |y|) ^ 2 ≤ 4 * (1 + y ^ 2 / 2) := by
    have : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
  calc (1 + y ^ 2 / 2)⁻¹ = 4 / (4 * (1 + y ^ 2 / 2)) := by field_simp
    _ ≤ 4 / (1 + |y|) ^ 2 := by gcongr
    _ = 4 * ((1 + |y|) ^ 2)⁻¹ := by rw [div_eq_mul_inv]

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def kern (u : D.Row) (Z : ℝ) (ξ w z : ℂ) : ℂ := kernelWith D (rowContLocal D) u ξ w z Z

def Iz (u : D.Row) (Z v : ℝ) (ξ w : ℂ) : ℂ :=
  comparisonVerticalIntegral v (fun z => kern D u Z ξ w z)

def Iwz (u : D.Row) (Z y v : ℝ) (ξ : ℂ) : ℂ :=
  comparisonVerticalIntegral y (fun w => Iz D u Z v ξ w)

theorem initial_z_shift (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z)
    (x y : ℝ) (hx : x ∈ Icc Scales.rightLine 4) (hy : y ∈ Icc Scales.rightLine 4) (s t : ℝ) :
    Iz D u Z 2 ((x : ℂ) + (s : ℂ) * I) ((y : ℂ) + (t : ℂ) * I) =
      Iz D u Z (1 / 6 + Scales.contourOffset) ((x : ℂ) + (s : ℂ) * I) ((y : ℂ) + (t : ℂ) * I) := by
  have hξ : ((x : ℂ) + (s : ℂ) * I).re ∈ Icc Scales.rightLine 4 := by rw [re_eq]; exact hx
  have hw : ((y : ℂ) + (t : ℂ) * I).re ∈ Icc Scales.rightLine 4 := by rw [re_eq]; exact hy
  have hlt : (1 / 6 + Scales.contourOffset : ℝ) < 2 := by unfold Scales.contourOffset; norm_num
  obtain ⟨C, T0, hb⟩ := decay_two
    (PrincipalStripControls.kern_z_decay D u hu Z hZ _ _ hξ hw)
  unfold Iz
  exact verticalIntegral_eq_of_decay hlt
    (PrincipalStripControls.kern_z_holo D u hu Z hZ _ _ hξ hw) C T0 hb

theorem initial_w_shift (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z)
    (x : ℝ) (hx : x ∈ Icc Scales.rightLine 4) (s : ℝ) :
    Iwz D u Z 4 (1 / 6 + Scales.contourOffset) ((x : ℂ) + (s : ℂ) * I) =
      Iwz D u Z Scales.rightLine (1 / 6 + Scales.contourOffset) ((x : ℂ) + (s : ℂ) * I) := by
  have hξ : ((x : ℂ) + (s : ℂ) * I).re ∈ Icc Scales.rightLine 4 := by rw [re_eq]; exact hx
  have hlt : Scales.rightLine < 4 := by unfold Scales.rightLine Scales.contourOffset; norm_num
  obtain ⟨C, T0, hb⟩ := decay_two (PrincipalStripControls.Iz_w_decay D u hu Z hZ _ hξ)
  unfold Iwz
  exact verticalIntegral_eq_of_decay hlt
    (PrincipalStripControls.Iz_w_holo D u hu Z hZ _ hξ) C T0 hb

theorem initial_xi_shift (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    comparisonVerticalIntegral 4 (fun ξ => Iwz D u Z Scales.rightLine (1 / 6 + Scales.contourOffset) ξ) =
      comparisonVerticalIntegral Scales.rightLine
        (fun ξ => Iwz D u Z Scales.rightLine (1 / 6 + Scales.contourOffset) ξ) := by
  have hlt : Scales.rightLine < 4 := by unfold Scales.rightLine Scales.contourOffset; norm_num
  obtain ⟨C, T0, hb⟩ := decay_two (PrincipalStripControls.Iwz_xi_decay D u hu Z hZ)
  exact verticalIntegral_eq_of_decay hlt
    (PrincipalStripControls.Iwz_xi_holo D u hu Z hZ) C T0 hb

theorem w_shift_across_one (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (s t : ℝ) :
    comparisonVerticalIntegral Scales.rightLine
        (fun w => kern D u Z ((Scales.rightLine : ℂ) + (s : ℂ) * I) w
          (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)) -
      comparisonVerticalIntegral (9 / 10)
        (fun w => kern D u Z ((Scales.rightLine : ℂ) + (s : ℂ) * I) w
          (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I)) =
      wResidueLocal D u ((Scales.rightLine : ℂ) + (s : ℂ) * I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I) Z := by
  have hres := PrincipalStripControls.kern_w_residue D u hu Z hZ s t
  have hlim : wResidueLocal D u ((Scales.rightLine : ℂ) + (s : ℂ) * I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I) Z =
      PrincipalStripControls.wResidueExplicit D u ((Scales.rightLine : ℂ) + (s : ℂ) * I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (t : ℂ) * I) Z := by
    unfold wResidueLocal
    exact hres.limUnder_eq
  rw [hlim]
  obtain ⟨C, T0, hb⟩ := decay_two (PrincipalStripControls.kern_w_decay D u hu Z hZ s t)
  have hap : (9 / 10 : ℝ) < (1 : ℂ).re := by rw [Complex.one_re]; norm_num
  have hpb : (1 : ℂ).re < Scales.rightLine := by
    rw [Complex.one_re]; unfold Scales.rightLine Scales.contourOffset; norm_num
  exact SimplePoleVerticalShift.verticalIntegral_sub_eq_residue_of_decay hap hpb
    (PrincipalStripControls.kern_w_holo D u hu Z hZ s t) hres C T0 hb

theorem wResidue_z_shift_across (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) (s : ℝ) :
    comparisonVerticalIntegral (1 / 6 + Scales.contourOffset)
        (fun z => wResidueLocal D u ((Scales.rightLine : ℂ) + (s : ℂ) * I) z Z) -
      comparisonVerticalIntegral (1 / 20)
        (fun z => wResidueLocal D u ((Scales.rightLine : ℂ) + (s : ℂ) * I) z Z) =
      zResidueLocal D u ((Scales.rightLine : ℂ) + (s : ℂ) * I) Z := by
  have hres := PrincipalStripControls.wResidue_z_residue D u hu Z hZ s
  have hlim : zResidueLocal D u ((Scales.rightLine : ℂ) + (s : ℂ) * I) Z =
      PrincipalStripControls.zResidueExplicit D ((Scales.rightLine : ℂ) + (s : ℂ) * I) Z := by
    unfold zResidueLocal
    exact hres.limUnder_eq
  rw [hlim]
  obtain ⟨C, T0, hb⟩ := decay_two (PrincipalStripControls.wResidue_z_decay D u hu Z hZ s)
  have hp : (1 / 6 : ℂ).re = 1 / 6 := by simp
  have hap : (1 / 20 : ℝ) < (1 / 6 : ℂ).re := by rw [hp]; norm_num
  have hpb : (1 / 6 : ℂ).re < 1 / 6 + Scales.contourOffset := by
    rw [hp]; unfold Scales.contourOffset; norm_num
  exact SimplePoleVerticalShift.verticalIntegral_sub_eq_residue_of_decay hap hpb
    (PrincipalStripControls.wResidue_z_holo D u hu Z hZ s) hres C T0 hb

theorem zResidue_xi_shift (u : D.Row) (hu : u.u = 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    comparisonVerticalIntegral Scales.rightLine (fun ξ => zResidueLocal D u ξ Z) =
      Spectral.c₀ D * Spectral.f D Z := by
  have hZ0 : 0 < Z := by linarith
  have hlt : Scales.rightLine < 2 := by unfold Scales.rightLine Scales.contourOffset; norm_num
  obtain ⟨C, hC⟩ := PrincipalStripControls.zResidue_xi_gaussian_decay D u hu Z hZ
  have hshift : comparisonVerticalIntegral 2 (fun ξ => zResidueLocal D u ξ Z) =
      comparisonVerticalIntegral Scales.rightLine (fun ξ => zResidueLocal D u ξ Z) := by
    refine verticalIntegral_eq_of_decay hlt
      (PrincipalStripControls.zResidue_xi_holo D u hu Z hZ) (4 * |C|) 0 ?_
    intro x hx y _
    refine (hC x hx y).trans ?_
    calc C * Real.exp (-(y ^ 2) / 2) ≤ |C| * Real.exp (-(y ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * (4 * (1 + |y|) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (gauss_le y) (abs_nonneg C)
      _ = 4 * |C| * (1 + |y|) ^ (-2 : ℝ) := by ring
  rw [← hshift]
  have hfun : ∀ t : ℝ, zResidueLocal D u (((2 : ℝ) : ℂ) + (t : ℂ) * I) Z =
      Spectral.c₀ D * (((Z : ℂ)) ^ ((((2 : ℝ) : ℂ) + (t : ℂ) * I) - 61 / 100) *
        Spectral.G D (((2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    intro t
    rw [PrincipalResidueFormulas.zResidue_eq D u hu (((2 : ℝ) : ℂ) + (t : ℂ) * I) (by simp) Z hZ0]
    ring
  have hcongr : comparisonVerticalIntegral 2 (fun ξ => zResidueLocal D u ξ Z) =
      comparisonVerticalIntegral 2 (fun s => Spectral.c₀ D *
        ((Z : ℂ) ^ (s - 61 / 100) * Spectral.G D s)) := by
    simp only [comparisonVerticalIntegral, hfun]
  rw [hcongr]
  unfold Spectral.f
  rw [if_pos hZ0]
  simp only [comparisonVerticalIntegral]
  rw [MeasureTheory.integral_const_mul]
  ring

end

end DedekindZetaZeroFree.Quantitative.PrincipalContourDeformation

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.WShift
section






namespace DedekindZetaZeroFree.Quantitative.PrincipalWShift

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def rowCont (u : D.Row) (ξ w z : ℂ) : ℂ :=
  D.zetaSCont (6 * z) * D.Lpsi u w * EulerDomain.Hu D u ξ w z / D.Llam u ξ

def JCont (C : Set D.Row) (x y v Z : ℝ) : ℂ :=
  ∑ᶠ u ∈ C, comparisonVerticalIntegral x (fun ξ =>
    comparisonVerticalIntegral y (fun w =>
      comparisonVerticalIntegral v (fun z => kernelWith D (rowCont D) u ξ w z Z)))

def wResidue (u : D.Row) (ξ z : ℂ) (Z : ℝ) : ℂ :=
  Filter.limUnder (nhdsWithin (1 : ℂ) {1}ᶜ)
    (fun w : ℂ => (w - 1) * kernelWith D (rowCont D) u ξ w z Z)

def Jwres (Z : ℝ) : ℂ :=
  ∑ᶠ u ∈ principalRows D, comparisonVerticalIntegral Scales.rightLine (fun ξ =>
    comparisonVerticalIntegral (1 / 6 + Scales.contourOffset) (fun z => wResidue D u ξ z Z))

def Rw (Z : ℝ) : ℂ :=
  JCont D (principalRows D) Scales.rightLine (9 / 10) (1 / 6 + Scales.contourOffset) Z

theorem E_remainder :
    Scales.kernelExponent Scales.rightLine (9 / 10) (1 / 6 + Scales.contourOffset) =
      Scales.mainExponent - 37749867 / 1000000000 := by
  unfold Scales.kernelExponent Scales.rightLine Scales.contourOffset Scales.xExponent Scales.smoothingExponent Scales.yExponent Scales.mainExponent
  norm_num

theorem rowFactor_eq_rowCont : rowFactor D = rowCont D := by
  funext u ξ w z
  unfold rowFactor rowCont
  ring

theorem Jpr_eq_JCont (Z : ℝ) :
    Jpr D Z = JCont D (principalRows D) 4 4 2 Z := by
  unfold Jpr J wzIntegral K JCont
  rw [rowFactor_eq_rowCont]

open MeasureTheory in

theorem lvl1 {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℂ) (m : α → ℝ)
    (hm : Integrable m ν) (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ m x) : ‖∫ x, f x ∂ν‖ ≤ ∫ x, m x ∂ν :=
  (norm_integral_le_integral_norm f).trans
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hm h)

open MeasureTheory in
theorem lvl2' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SFinite μ] [SFinite ν] (f : α → ℂ) (m : α × β → ℝ)
    (hm : Integrable m (μ.prod ν))
    (h : ∀ᵐ a ∂μ, ‖f a‖ ≤ ∫ b, m (a, b) ∂ν) : ‖∫ a, f a ∂μ‖ ≤ ∫ p, m p ∂(μ.prod ν) := by
  rw [integral_prod m hm]
  exact lvl1 μ f _ hm.integral_prod_left h

open MeasureTheory in
theorem lvl2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SFinite μ] [SFinite ν] (f : α → β → ℂ) (m : α × β → ℝ)
    (hm : Integrable m (μ.prod ν)) (h : ∀ a b, ‖f a b‖ ≤ m (a, b)) :
    ‖∫ a, ∫ b, f a b ∂ν ∂μ‖ ≤ ∫ p, m p ∂(μ.prod ν) := by
  refine lvl2' μ ν (fun a => ∫ b, f a b ∂ν) m hm ?_
  filter_upwards [hm.prod_right_ae] with a ha
  exact lvl1 ν (f a) (fun b => m (a, b)) ha (Filter.Eventually.of_forall (h a))

open MeasureTheory in
theorem lvl3 (F : ℝ → ℝ → ℝ → ℂ) (m : ℝ × ℝ × ℝ → ℝ) (hm : Integrable m)
    (h : ∀ a b d, ‖F a b d‖ ≤ m (a, b, d)) :
    ‖∫ a : ℝ, ∫ b : ℝ, ∫ d : ℝ, F a b d‖ ≤ ∫ p, m p := by
  have hm' : Integrable m ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod
      (volume : Measure ℝ))) := hm
  refine lvl2' (volume : Measure ℝ) ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (fun a => ∫ b : ℝ, ∫ d : ℝ, F a b d) m hm' ?_
  filter_upwards [hm'.prod_right_ae] with a ha
  exact lvl2 (volume : Measure ℝ) (volume : Measure ℝ) (F a) (fun q => m (a, q)) ha
    (fun b d => h a b d)

open MeasureTheory in
theorem cvi_iter_eq (x y v : ℝ) (k : ℂ → ℂ → ℂ → ℂ) :
    comparisonVerticalIntegral x (fun ξ => comparisonVerticalIntegral y (fun w =>
      comparisonVerticalIntegral v (fun z => k ξ w z))) =
      ((2 * (Real.pi : ℂ))⁻¹) ^ 3 * ∫ a : ℝ, ∫ b : ℝ, ∫ d : ℝ,
        k ((x : ℂ) + (a : ℂ) * Complex.I) ((y : ℂ) + (b : ℂ) * Complex.I)
          ((v : ℂ) + (d : ℂ) * Complex.I) := by
  unfold comparisonVerticalIntegral
  simp only [integral_const_mul]
  ring

theorem cvi_congr {σ : ℝ} {f g : ℂ → ℂ}
    (h : ∀ t : ℝ, f ((σ : ℂ) + (t : ℂ) * Complex.I) = g ((σ : ℂ) + (t : ℂ) * Complex.I)) :
    comparisonVerticalIntegral σ f = comparisonVerticalIntegral σ g := by
  unfold comparisonVerticalIntegral
  rw [show (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * Complex.I)) =
    fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * Complex.I) from funext h]

theorem principalRows_eq : principalRows D = {ActualRowCount.principalRow D} := by
  ext u
  exact ActualRowCount.u_eq_one_iff D

theorem JCont_eq (x y v Z : ℝ) :
    JCont D (principalRows D) x y v Z =
      comparisonVerticalIntegral x
        (fun ξ => PrincipalContourDeformation.Iwz D (ActualRowCount.principalRow D) Z y v ξ) := by
  unfold JCont
  rw [principalRows_eq, finsum_mem_singleton]
  rfl

theorem rowCont_eq_local : rowCont D = PrincipalKernelDefinitions.rowContLocal D := rfl

theorem JCont_shift_initial (Z : ℝ) (hZ : 2 ≤ Z) :
    JCont D (principalRows D) 4 4 2 Z =
      JCont D (principalRows D) Scales.rightLine Scales.rightLine (1 / 6 + Scales.contourOffset) Z := by
  classical
  have hu : (ActualRowCount.principalRow D).u = 1 := ActualRowCount.principalRow_u D
  have h4 : (4 : ℝ) ∈ Set.Icc Scales.rightLine 4 := ⟨by rw [Scales.rightLine_eq]; norm_num, le_rfl⟩
  rw [JCont_eq D, JCont_eq D]
  have e1 : comparisonVerticalIntegral 4
      (fun ξ => PrincipalContourDeformation.Iwz D (ActualRowCount.principalRow D) Z 4 2 ξ) =
      comparisonVerticalIntegral 4
      (fun ξ => PrincipalContourDeformation.Iwz D (ActualRowCount.principalRow D) Z 4
        (1 / 6 + Scales.contourOffset) ξ) := by
    refine cvi_congr fun s => ?_
    unfold PrincipalContourDeformation.Iwz
    refine cvi_congr fun t => ?_
    exact PrincipalContourDeformation.initial_z_shift D _ hu Z hZ 4 4 h4 h4 s t
  have e2 : comparisonVerticalIntegral 4
      (fun ξ => PrincipalContourDeformation.Iwz D (ActualRowCount.principalRow D) Z 4
        (1 / 6 + Scales.contourOffset) ξ) =
      comparisonVerticalIntegral 4
      (fun ξ => PrincipalContourDeformation.Iwz D (ActualRowCount.principalRow D) Z Scales.rightLine
        (1 / 6 + Scales.contourOffset) ξ) := by
    refine cvi_congr fun s => ?_
    exact PrincipalContourDeformation.initial_w_shift D _ hu Z hZ 4 h4 s
  exact e1.trans (e2.trans (PrincipalContourDeformation.initial_xi_shift D _ hu Z hZ))

open MeasureTheory in
theorem sec3 (F : ℝ → ℝ → ℝ → ℂ)
    (hF : Integrable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) :
    Integrable (fun a : ℝ => ∫ q : ℝ × ℝ, F a q.1 q.2) ∧
    (∀ᵐ a : ℝ, ∫ b : ℝ, ∫ d : ℝ, F a b d = ∫ q : ℝ × ℝ, F a q.1 q.2) ∧
    (∀ᵐ a : ℝ, ∫ d : ℝ, ∫ b : ℝ, F a b d = ∫ q : ℝ × ℝ, F a q.1 q.2) ∧
    (∀ᵐ a : ℝ, Integrable (fun d : ℝ => ∫ b : ℝ, F a b d)) := by
  have hF' : Integrable (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := hF
  refine ⟨hF'.integral_prod_left, ?_, ?_, ?_⟩
  · filter_upwards [hF'.prod_right_ae] with a ha
    exact (integral_prod (fun q : ℝ × ℝ => F a q.1 q.2) ha).symm
  · filter_upwards [hF'.prod_right_ae] with a ha
    exact (integral_prod_symm (fun q : ℝ × ℝ => F a q.1 q.2) ha).symm
  · filter_upwards [hF'.prod_right_ae] with a ha
    exact ha.integral_prod_right

def wsKP (r : D.Row) (Z y a b d : ℝ) : ℂ :=
  kernelWith D (PrincipalKernelDefinitions.rowContLocal D) r
    ((Scales.rightLine : ℂ) + (a : ℂ) * Complex.I) ((y : ℂ) + (b : ℂ) * Complex.I)
    (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (d : ℂ) * Complex.I) Z

def wsKR (r : D.Row) (Z a d : ℝ) : ℂ :=
  PrincipalKernelDefinitions.wResidueLocal D r ((Scales.rightLine : ℂ) + (a : ℂ) * Complex.I)
    (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (d : ℂ) * Complex.I) Z

theorem JCont_eq_wsKP (Z y : ℝ) :
    JCont D (principalRows D) Scales.rightLine y (1 / 6 + Scales.contourOffset) Z =
      ((2 * (Real.pi : ℂ))⁻¹) ^ 3 * ∫ a : ℝ, ∫ b : ℝ, ∫ d : ℝ,
        wsKP D (ActualRowCount.principalRow D) Z y a b d := by
  unfold JCont
  rw [principalRows_eq, finsum_mem_singleton, rowCont_eq_local]
  exact cvi_iter_eq _ _ _ _

theorem Jwres_eq_wsKR (Z : ℝ) :
    Jwres D Z = ((2 * (Real.pi : ℂ))⁻¹) * (((2 * (Real.pi : ℂ))⁻¹) *
      ∫ a : ℝ, ∫ d : ℝ, wsKR D (ActualRowCount.principalRow D) Z a d) := by
  unfold Jwres
  rw [principalRows_eq, finsum_mem_singleton]
  unfold comparisonVerticalIntegral
  simp only [MeasureTheory.integral_const_mul]
  rfl

theorem wsKR_eq (Z : ℝ) (hZ : 2 ≤ Z) (a d : ℝ) :
    wsKR D (ActualRowCount.principalRow D) Z a d =
      ((2 * (Real.pi : ℂ))⁻¹) *
        (∫ b : ℝ, wsKP D (ActualRowCount.principalRow D) Z Scales.rightLine a b d) -
      ((2 * (Real.pi : ℂ))⁻¹) *
        (∫ b : ℝ, wsKP D (ActualRowCount.principalRow D) Z (9 / 10) a b d) := by
  have h := PrincipalContourDeformation.w_shift_across_one D (ActualRowCount.principalRow D)
    (ActualRowCount.principalRow_u D) Z hZ a d
  unfold comparisonVerticalIntegral at h
  exact h.symm

set_option maxHeartbeats 1000000 in
theorem wsKP_integrable (Z y : ℝ) (hZ : 2 ≤ Z) (hy1 : 9 / 10 - EulerDomain.pad ≤ y)
    (hy2 : y ≠ 1) :
    MeasureTheory.Integrable
      (fun p : ℝ × ℝ × ℝ => wsKP D (ActualRowCount.principalRow D) Z y p.1 p.2.1 p.2.2) := by
  have hu := ActualRowCount.principalRow_u D
  have hδ : (0 : ℝ) < Scales.contourOffset := by unfold Scales.contourOffset; norm_num
  have hpad : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  obtain ⟨g, hgi, hg0, hg⟩ := PrincipalKernelMajorants.kernel_majorant_paddedBox₂ D _ hu
    Scales.rightLine Scales.rightLine y y (1 / 6 + Scales.contourOffset) (1 / 6 + Scales.contourOffset)
    (fun x hx => by linarith [hx.1])
    (fun y' hy' => by
      have h' : y' = y := le_antisymm hy'.2 hy'.1
      rw [h']
      exact ⟨hy1, hy2⟩)
    (fun v hv => by linarith [hv.1])
  have hcont : Continuous
      (fun p : ℝ × ℝ × ℝ => wsKP D (ActualRowCount.principalRow D) Z y p.1 p.2.1 p.2.2) := by
    have han := PrincipalKernelMajorants.kernel_analytic_paddedBox₂ D _ hu Z (by linarith)
    have hmap : Continuous (fun p : ℝ × ℝ × ℝ =>
        (((Scales.rightLine : ℂ) + (p.1 : ℂ) * Complex.I), ((y : ℂ) + (p.2.1 : ℂ) * Complex.I),
          (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p.2.2 : ℂ) * Complex.I))) := by fun_prop
    set G : (ℂ × ℂ × ℂ) → ℂ := fun p => kernelWith D (PrincipalKernelDefinitions.rowContLocal D)
      (ActualRowCount.principalRow D) p.1 p.2.1 p.2.2 Z with hG
    set f : ℝ × ℝ × ℝ → (ℂ × ℂ × ℂ) := fun p =>
        (((Scales.rightLine : ℂ) + (p.1 : ℂ) * Complex.I), ((y : ℂ) + (p.2.1 : ℂ) * Complex.I),
          (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p.2.2 : ℂ) * Complex.I)) with hf
    have hmaps : Set.MapsTo f Set.univ
        ((EulerDomain.paddedBox₂ ∩ PrincipalKernelMajorants.xiPrincipal ∩
          PrincipalKernelMajorants.zPrincipal) \ PrincipalKernelMajorants.singW) := by
      intro p _
      have e1 : ((Scales.rightLine : ℂ) + (p.1 : ℂ) * Complex.I).re = Scales.rightLine := by simp
      have e2 : ((y : ℂ) + (p.2.1 : ℂ) * Complex.I).re = y := by simp
      have e3 : (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (p.2.2 : ℂ) * Complex.I).re =
          1 / 6 + Scales.contourOffset := by simp
      have hne : ((y : ℂ) + (p.2.1 : ℂ) * Complex.I) ≠ 1 := by
        intro h
        apply hy2
        have := congrArg Complex.re h
        rw [e2] at this
        simpa using this
      simp only [Set.mem_diff, Set.mem_inter_iff, EulerDomain.paddedBox₂, EulerDomain.box,
        Set.mem_setOf_eq, PrincipalKernelMajorants.xiPrincipal, PrincipalKernelMajorants.zPrincipal,
        PrincipalKernelMajorants.singW]
      refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · linarith [e1, hpad]
      · linarith [e2, hy1]
      · linarith [e3, hpad]
      · linarith [e1, hδ]
      · linarith [e3, hδ]
      · exact hne
    have hcomp : ContinuousOn (G ∘ f) Set.univ :=
      (han.continuousOn : ContinuousOn G _).comp hmap.continuousOn hmaps
    exact continuousOn_univ.mp hcomp
  refine MeasureTheory.Integrable.mono'
    (hgi.const_mul (Z ^ Scales.kernelExponent Scales.rightLine y (1 / 6 + Scales.contourOffset))) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  exact hg Scales.rightLine ⟨le_rfl, le_rfl⟩ y ⟨le_rfl, le_rfl⟩ _ ⟨le_rfl, le_rfl⟩ Z hZ p

theorem JCont_w_shift (Z : ℝ) (hZ : 2 ≤ Z) :
    JCont D (principalRows D) Scales.rightLine Scales.rightLine (1 / 6 + Scales.contourOffset) Z =
      Jwres D Z + Rw D Z := by
  classical
  have hx1 : Scales.rightLine = 10000001 / 10000000 := Scales.rightLine_eq
  have hPi := wsKP_integrable D Z Scales.rightLine hZ
    (by rw [hx1]; unfold EulerDomain.pad; norm_num) (by rw [hx1]; norm_num)
  have hQi := wsKP_integrable D Z (9 / 10) hZ
    (by unfold EulerDomain.pad; norm_num) (by norm_num)
  obtain ⟨hVP, hP1, hP2, hP3⟩ := sec3 (wsKP D (ActualRowCount.principalRow D) Z Scales.rightLine) hPi
  obtain ⟨hVQ, hQ1, hQ2, hQ3⟩ := sec3 (wsKP D (ActualRowCount.principalRow D) Z (9 / 10)) hQi
  unfold Rw
  rw [JCont_eq_wsKP D Z Scales.rightLine, JCont_eq_wsKP D Z (9 / 10), Jwres_eq_wsKR]
  set c : ℂ := (2 * (Real.pi : ℂ))⁻¹ with hc
  have e1 : ∫ a : ℝ, ∫ b : ℝ, ∫ d : ℝ, wsKP D (ActualRowCount.principalRow D) Z Scales.rightLine a b d =
      ∫ a : ℝ, ∫ q : ℝ × ℝ, wsKP D (ActualRowCount.principalRow D) Z Scales.rightLine a q.1 q.2 :=
    MeasureTheory.integral_congr_ae hP1
  have e2 : ∫ a : ℝ, ∫ b : ℝ, ∫ d : ℝ, wsKP D (ActualRowCount.principalRow D) Z (9 / 10) a b d =
      ∫ a : ℝ, ∫ q : ℝ × ℝ, wsKP D (ActualRowCount.principalRow D) Z (9 / 10) a q.1 q.2 :=
    MeasureTheory.integral_congr_ae hQ1
  have e3 : ∫ a : ℝ, ∫ d : ℝ, wsKR D (ActualRowCount.principalRow D) Z a d =
      ∫ a : ℝ, (c * (∫ q : ℝ × ℝ, wsKP D (ActualRowCount.principalRow D) Z Scales.rightLine a q.1 q.2) -
        c * (∫ q : ℝ × ℝ, wsKP D (ActualRowCount.principalRow D) Z (9 / 10) a q.1 q.2)) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hP2, hP3, hQ2, hQ3] with a ha2 ha3 hb2 hb3
    have hd : ∀ d : ℝ, wsKR D (ActualRowCount.principalRow D) Z a d =
        c * (∫ b : ℝ, wsKP D (ActualRowCount.principalRow D) Z Scales.rightLine a b d) - c * (∫ b : ℝ, wsKP D (ActualRowCount.principalRow D) Z (9 / 10) a b d) :=
      fun d => wsKR_eq D Z hZ a d
    calc ∫ d : ℝ, wsKR D (ActualRowCount.principalRow D) Z a d
        = ∫ d : ℝ, (c * (∫ b : ℝ, wsKP D (ActualRowCount.principalRow D) Z Scales.rightLine a b d) - c * (∫ b : ℝ, wsKP D (ActualRowCount.principalRow D) Z (9 / 10) a b d)) := by
          simp only [hd]
      _ = c * (∫ d : ℝ, ∫ b : ℝ, wsKP D (ActualRowCount.principalRow D) Z Scales.rightLine a b d) - c * (∫ d : ℝ, ∫ b : ℝ, wsKP D (ActualRowCount.principalRow D) Z (9 / 10) a b d) := by
          rw [MeasureTheory.integral_sub (ha3.const_mul c) (hb3.const_mul c),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ = _ := by rw [ha2, hb2]
  have e4 : ∫ a : ℝ, (c * (∫ q : ℝ × ℝ, wsKP D (ActualRowCount.principalRow D) Z Scales.rightLine a q.1 q.2) -
        c * (∫ q : ℝ × ℝ, wsKP D (ActualRowCount.principalRow D) Z (9 / 10) a q.1 q.2)) =
      c * (∫ a : ℝ, ∫ q : ℝ × ℝ, wsKP D (ActualRowCount.principalRow D) Z Scales.rightLine a q.1 q.2) -
      c * (∫ a : ℝ, ∫ q : ℝ × ℝ, wsKP D (ActualRowCount.principalRow D) Z (9 / 10) a q.1 q.2) := by
    rw [MeasureTheory.integral_sub (hVP.const_mul c) (hVQ.const_mul c),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [e1, e2, e3, e4]
  ring

theorem Jpr_eq (Z : ℝ) (hZ : 2 ≤ Z) : Jpr D Z = Jwres D Z + Rw D Z := by
  rw [Jpr_eq_JCont, JCont_shift_initial D Z hZ, JCont_w_shift D Z hZ]

theorem Rw_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖Rw D Z‖ ≤ C * Z ^ (Scales.mainExponent - 37749867 / 1000000000) := by
  classical
  have hu : (ActualRowCount.principalRow D).u = 1 := ActualRowCount.principalRow_u D
  have hδ : (0 : ℝ) < Scales.contourOffset := by unfold Scales.contourOffset; norm_num
  have hpad : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  obtain ⟨g, hgi, hg0, hg⟩ := PrincipalKernelMajorants.kernel_majorant_paddedBox₂ D
    (ActualRowCount.principalRow D) hu
    Scales.rightLine Scales.rightLine (9 / 10) (9 / 10) (1 / 6 + Scales.contourOffset) (1 / 6 + Scales.contourOffset)
    (fun x hx => by linarith [hx.1])
    (fun y hy => by
      have h9 : y = 9 / 10 := le_antisymm hy.2 hy.1
      subst h9
      exact ⟨by linarith, by norm_num⟩)
    (fun v hv => by linarith [hv.1])
  have hI : 0 ≤ ∫ p, g p := MeasureTheory.integral_nonneg hg0
  set K : ℝ := ‖((2 * (Real.pi : ℂ))⁻¹)‖ ^ 3 * ∫ p, g p with hK
  have hK0 : 0 ≤ K := mul_nonneg (pow_nonneg (norm_nonneg _) _) hI
  refine ⟨K + 1, by linarith, fun Z hZ => ?_⟩
  have hZ0 : 0 ≤ Z ^ (Scales.mainExponent - 37749867 / 1000000000) :=
    Real.rpow_nonneg (by linarith) _
  have hE := E_remainder
  have hRw : Rw D Z = ((2 * (Real.pi : ℂ))⁻¹) ^ 3 * ∫ a : ℝ, ∫ b : ℝ, ∫ d : ℝ,
      kernelWith D (PrincipalKernelDefinitions.rowContLocal D) (ActualRowCount.principalRow D)
        ((Scales.rightLine : ℂ) + (a : ℂ) * Complex.I)
        (((9 / 10 : ℝ) : ℂ) + (b : ℂ) * Complex.I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (d : ℂ) * Complex.I) Z := by
    unfold Rw JCont
    rw [principalRows_eq, finsum_mem_singleton, rowCont_eq_local]
    exact cvi_iter_eq _ _ _ _
  have hbd := lvl3 (fun a b d => kernelWith D (PrincipalKernelDefinitions.rowContLocal D)
      (ActualRowCount.principalRow D)
      ((Scales.rightLine : ℂ) + (a : ℂ) * Complex.I)
      (((9 / 10 : ℝ) : ℂ) + (b : ℂ) * Complex.I)
      (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (d : ℂ) * Complex.I) Z)
    (fun p => Z ^ (Scales.kernelExponent Scales.rightLine (9 / 10) (1 / 6 + Scales.contourOffset)) * g p)
    (hgi.const_mul _)
    (fun a b d => hg Scales.rightLine ⟨le_rfl, le_rfl⟩ (9 / 10) ⟨le_rfl, le_rfl⟩ _ ⟨le_rfl, le_rfl⟩
      Z hZ (a, b, d))
  rw [hE] at hbd
  rw [hRw, norm_mul, norm_pow]
  calc ‖((2 * (Real.pi : ℂ))⁻¹)‖ ^ 3 * ‖∫ a : ℝ, ∫ b : ℝ, ∫ d : ℝ,
        kernelWith D (PrincipalKernelDefinitions.rowContLocal D) (ActualRowCount.principalRow D)
        ((Scales.rightLine : ℂ) + (a : ℂ) * Complex.I)
        (((9 / 10 : ℝ) : ℂ) + (b : ℂ) * Complex.I)
        (((1 / 6 + Scales.contourOffset : ℝ) : ℂ) + (d : ℂ) * Complex.I) Z‖
      ≤ ‖((2 * (Real.pi : ℂ))⁻¹)‖ ^ 3 *
          ∫ p, Z ^ (Scales.mainExponent - 37749867 / 1000000000) * g p :=
        mul_le_mul_of_nonneg_left hbd (pow_nonneg (norm_nonneg _) _)
    _ = K * Z ^ (Scales.mainExponent - 37749867 / 1000000000) := by
        rw [MeasureTheory.integral_const_mul, hK]; ring
    _ ≤ (K + 1) * Z ^ (Scales.mainExponent - 37749867 / 1000000000) :=
        mul_le_mul_of_nonneg_right (by linarith) hZ0

end

end DedekindZetaZeroFree.Quantitative.PrincipalWShift

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.ZResidueBounds
section







namespace DedekindZetaZeroFree.Quantitative.PrincipalZShiftAux

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel DedekindZetaZeroFree.Quantitative.PrincipalWShift
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def zResidue (u : D.Row) (ξ : ℂ) (Z : ℝ) : ℂ :=
  Filter.limUnder (nhdsWithin (1 / 6 : ℂ) {1 / 6}ᶜ)
    (fun z : ℂ => (z - 1 / 6) * wResidue D u ξ z Z)

theorem cvi_sub_aux (σ : ℝ) (f g : ℂ → ℂ)
    (hf : MeasureTheory.Integrable (fun t : ℝ => f ((σ : ℂ) + (t : ℂ) * Complex.I)))
    (hg : MeasureTheory.Integrable (fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * Complex.I))) :
    comparisonVerticalIntegral σ f - comparisonVerticalIntegral σ g =
      comparisonVerticalIntegral σ (fun z => f z - g z) := by
  unfold comparisonVerticalIntegral
  rw [← mul_sub, ← MeasureTheory.integral_sub hf hg]

theorem principalRows_eq_single :
    principalRows D = {ActualRowCount.principalRow D} := by
  ext r
  simp only [principalRows, Set.mem_setOf_eq, Set.mem_singleton_iff]
  exact ⟨fun h => ActualRowCount.eq_principalRow D h,
    fun h => by rw [h]; exact ActualRowCount.principalRow_u D⟩

theorem Jwres_sub_Rz (Z : ℝ) (hZ : 2 ≤ Z) :
    Jwres D Z -
        ∑ᶠ u ∈ principalRows D, comparisonVerticalIntegral Scales.rightLine (fun ξ =>
          comparisonVerticalIntegral (1 / 20) (fun z => wResidue D u ξ z Z)) =
      ∑ᶠ u ∈ principalRows D, comparisonVerticalIntegral Scales.rightLine (fun ξ => zResidue D u ξ Z) := by
  classical
  have hset := principalRows_eq_single D
  have hu : (ActualRowCount.principalRow D).u = (1 : ↥D.recipe.A.R) :=
    ActualRowCount.principalRow_u D
  obtain ⟨_, _, hw⟩ := PrincipalResidueIntegrability.residue_integrability_w D
    (ActualRowCount.principalRow D) hu
  obtain ⟨_, _, hz⟩ := PrincipalResidueIntegrability.residue_integrability_z D
    (ActualRowCount.principalRow D) hu
  have hWi := (hw Z hZ).2.2.1
  have hZi := (hz Z hZ).2.2.1
  have hpt : ∀ t : ℝ,
      comparisonVerticalIntegral (1 / 6 + Scales.contourOffset) (fun z =>
          wResidue D (ActualRowCount.principalRow D) ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) z Z) -
        comparisonVerticalIntegral (1 / 20) (fun z =>
          wResidue D (ActualRowCount.principalRow D) ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) z Z) =
      zResidue D (ActualRowCount.principalRow D) ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Z :=
    fun t => PrincipalContourDeformation.wResidue_z_shift_across D _ hu Z hZ t
  unfold Jwres
  simp only [hset, finsum_mem_singleton]
  have hsub := PrincipalZShiftAux.cvi_sub_aux Scales.rightLine
    (fun ξ => comparisonVerticalIntegral (1 / 6 + Scales.contourOffset) (fun z =>
      wResidue D (ActualRowCount.principalRow D) ξ z Z))
    (fun ξ => comparisonVerticalIntegral (1 / 20) (fun z =>
      wResidue D (ActualRowCount.principalRow D) ξ z Z)) hWi hZi
  rw [hsub]
  unfold comparisonVerticalIntegral
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  exact hpt t

theorem zResidue_sum_eq (Z : ℝ) (hZ : 2 ≤ Z) :
    ∑ᶠ u ∈ principalRows D, comparisonVerticalIntegral Scales.rightLine (fun ξ => zResidue D u ξ Z) =
      Spectral.c₀ D * Spectral.f D Z := by
  have hset : principalRows D = {ActualRowCount.principalRow D} := by
    ext r
    simp only [principalRows, Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun h => ActualRowCount.eq_principalRow D h,
      fun h => by rw [h]; exact ActualRowCount.principalRow_u D⟩
  rw [hset, finsum_mem_singleton]
  exact PrincipalContourDeformation.zResidue_xi_shift (D := D) (u := ActualRowCount.principalRow D)
    (hu := ActualRowCount.principalRow_u D) (Z := Z) (hZ := hZ)

theorem Rz_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖∑ᶠ u ∈ principalRows D, comparisonVerticalIntegral Scales.rightLine (fun ξ =>
          comparisonVerticalIntegral (1 / 20) (fun z => wResidue D u ξ z Z))‖ ≤
        C * Z ^ (Scales.mainExponent - 384999 / 10000000) := by
  classical
  have hset := principalRows_eq_single D
  have hu : (ActualRowCount.principalRow D).u = (1 : ↥D.recipe.A.R) :=
    ActualRowCount.principalRow_u D
  obtain ⟨C, hC, h⟩ := PrincipalResidueIntegrability.residue_integrability_z D
    (ActualRowCount.principalRow D) hu
  have hE : Scales.kernelExponent Scales.rightLine 1 (1 / 20) = Scales.mainExponent - 384999 / 10000000 := by
    unfold Scales.kernelExponent Scales.rightLine Scales.contourOffset Scales.xExponent Scales.smoothingExponent Scales.yExponent Scales.mainExponent
    norm_num
  refine ⟨C, hC, fun Z hZ => ?_⟩
  have hb := (h Z hZ).2.2.2
  rw [hset, finsum_mem_singleton, ← hE]
  exact hb

end

end DedekindZetaZeroFree.Quantitative.PrincipalZShiftAux

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.ZShift
section






namespace DedekindZetaZeroFree.Quantitative.PrincipalZShift

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel DedekindZetaZeroFree.Quantitative.PrincipalWShift
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def Rz (Z : ℝ) : ℂ :=
  ∑ᶠ u ∈ principalRows D, comparisonVerticalIntegral Scales.rightLine (fun ξ =>
    comparisonVerticalIntegral (1 / 20) (fun z => wResidue D u ξ z Z))

theorem E_remainder :
    Scales.kernelExponent Scales.rightLine 1 (1 / 20) = Scales.mainExponent - 384999 / 10000000 := by
  unfold Scales.kernelExponent Scales.rightLine Scales.contourOffset Scales.xExponent Scales.smoothingExponent Scales.yExponent Scales.mainExponent
  norm_num

theorem Jwres_eq (Z : ℝ) (hZ : 2 ≤ Z) :
    Jwres D Z = Spectral.c₀ D * Spectral.f D Z + Rz D Z := by
  have h1 := PrincipalZShiftAux.Jwres_sub_Rz D Z hZ
  rw [PrincipalZShiftAux.zResidue_sum_eq D Z hZ] at h1
  unfold Rz
  linear_combination h1

theorem Rz_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖Rz D Z‖ ≤ C * Z ^ (Scales.mainExponent - 384999 / 10000000) := by
  unfold Rz
  exact PrincipalZShiftAux.Rz_integral_bound D

end

end DedekindZetaZeroFree.Quantitative.PrincipalZShift

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.Transform
section






namespace DedekindZetaZeroFree.Quantitative.MellinTransform

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def g (Z : ℝ) : ℂ :=
  if 0 < Z then (Z : ℂ) ^ (61 / 100 : ℂ) * Spectral.f D Z else 0

def T (s : ℂ) : ℂ := mellin (g D) (-s)

theorem T_eq (s : ℂ) :
    T D s = ∫ Z : ℝ in Set.Ioi 0,
      Spectral.f D Z * (Z : ℂ) ^ (-s + 61 / 100) / (Z : ℂ) := by
  unfold T mellin
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
  intro Z hZ
  have hZ' : (0 : ℝ) < Z := hZ
  have hne : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ'.ne'
  have h1 : (Z : ℂ) ^ (-s - 1) = (Z : ℂ) ^ (-s) / (Z : ℂ) := by
    rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
  have h2 : (Z : ℂ) ^ (-s + 61 / 100) = (Z : ℂ) ^ (-s) * (Z : ℂ) ^ (61 / 100 : ℂ) :=
    Complex.cpow_add _ _ hne
  simp only [g, if_pos hZ', smul_eq_mul]
  rw [h1, h2]
  ring

theorem g_of_nonpos (Z : ℝ) (hZ : Z ≤ 0) : g D Z = 0 := by
  simp [g, not_lt.mpr hZ]

end

end DedekindZetaZeroFree.Quantitative.MellinTransform

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.GoodKernelBounds
section








namespace DedekindZetaZeroFree.Quantitative.RawGoodKernelBounds31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

private theorem L6_line_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = Scales.zLine → ‖D.recipe.L (6 * z)‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := RawRightHecke31.recipe_L_right D (2 / 5) (by norm_num)
  exact ⟨C, hC, fun z hz => (h z (by rw [hz]; norm_num [Scales.zLine])).2.1⟩

private theorem corr_box_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Frequency D.recipe, ∀ ξ w z : ℂ, Scales.goodLine ≤ ξ.re →
      Scales.wLine ≤ w.re → Scales.zLine ≤ z.re →
      ‖AllRowEuler.InitialSeparation.correctionProduct D.context (FixedData.rawFrequency D u)
          ξ w z‖ ≤ C * frequencyNorm D.recipe u ^ ε := by
  obtain ⟨C, hC, h⟩ := RawEulerProduct31.correctionProduct_subpower_boxes D ε hε
  refine ⟨C, hC, fun u ξ w z h1 h2 h3 => ?_⟩
  have hp : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.boxes := by
    refine Or.inl (Or.inl ?_)
    exact ⟨h1, h2, h3⟩
  have := (h (FixedData.rawFrequency D u) _ hp).2
  rw [FixedData.rawFrequency_norm D u] at this
  exact this

private theorem minus_inv_rect (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ ξ : ℂ, Scales.goodLine ≤ ξ.re → |ξ.im| ≤ 2 * U ^ ρ →
        ‖((FixedData.pkg D).minus u ξ)⁻¹‖ ≤ C * U ^ ε := by
  obtain ⟨C1, hC1, U1, hU1, h1⟩ :=
    RawReciprocalPrimitive31.raw_reciprocal_primitive D A ρ hA hconv hρ (ε / 2) (by positivity)
  obtain ⟨C2, hC2, h2⟩ := RawDeletionMask31.minus_mask_subpower D Scales.goodLine (ε / 2)
    (by norm_num [Scales.goodLine]) (by positivity)
  refine ⟨C1 * (C2 * 2 ^ (ε / 2)), by positivity, U1, hU1, ?_⟩
  intro U hU u hu hq1 hq2 hex ξ hξ him
  have hU0 : 0 < U := by linarith
  have hxg : (8801 / 10000 : ℝ) ≤ ξ.re := by simpa [Scales.goodLine] using hξ
  have hξ0 : 0 < ξ.re := by linarith
  have hnp := ((FixedData.pkg D).nonprincipal u hu).2
  obtain ⟨g, hg, hgeq⟩ := RowHeckeBridge.hecke_exists_entire D.recipe.A (FixedData.primMinus D u) hnp
  have hgL : ∀ s : ℂ, 1 < s.re → g s = Detector.idealLSeries F (FixedData.primMinus D u).character s :=
    fun s hs => (hgeq s (by linarith)).trans
      (RowHeckeBridge.hecke_eq_idealLSeries _ _ _ s hs)
  have hmin : (FixedData.pkg D).minus u ξ =
      g ξ * Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
          (fun v => (FixedData.primMinus D u).character v.asIdeal) ξ := by
    rw [RawHeckeIdentification31.minus_eq_hecke_mul_mask D u hu ξ hξ0, ← hgeq ξ hξ0]
  obtain ⟨-, hginv⟩ := h1 U hU u hu hq1 hq2 hex g hg hgL ξ hxg him
  obtain ⟨-, -, hmask⟩ := h2 u ξ hξ
  rw [hmin, mul_inv]
  have hq : frequencyNorm D.recipe u ^ (ε / 2) ≤ 2 ^ (ε / 2) * U ^ (ε / 2) := by
    rw [← Real.mul_rpow (by norm_num) hU0.le]
    exact Real.rpow_le_rpow (by linarith) hq2.le (by positivity)
  have hU3 : U ^ (ε / 2) * U ^ (ε / 2) = U ^ ε := by
    rw [← Real.rpow_add hU0]; congr 1; ring
  rw [norm_mul]
  calc ‖(g ξ)⁻¹‖ * ‖(Detector.finiteEulerDeletionMask F
          (RawHeckeRows.rawDeletionSet (FixedData.rawFrequency D u))
          (fun v => (FixedData.primMinus D u).character v.asIdeal) ξ)⁻¹‖
      ≤ (C1 * U ^ (ε / 2)) * (C2 * (2 ^ (ε / 2) * U ^ (ε / 2))) :=
        mul_le_mul hginv (hmask.trans (mul_le_mul_of_nonneg_left hq hC2.le))
          (norm_nonneg _) (by positivity)
    _ = C1 * (C2 * 2 ^ (ε / 2)) * (U ^ (ε / 2) * U ^ (ε / 2)) := by ring
    _ = _ := by rw [hU3]

private theorem rawKernel_norm_eq (u : Frequency D.recipe) (hq : 0 < frequencyNorm D.recipe u)
    (ξ : ℂ) (v y : ℝ) (p : ℝ × ℝ) (Z : ℝ) (hZ : 0 < Z) :
    ‖FixedData.rawKernel D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
        ((v : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ =
      Z ^ (Scales.kernelExponent ξ.re y v) * frequencyNorm D.recipe u ^ (-v) *
        WeightConvolution.weightModulus D ξ v y p *
        ‖FixedData.rawFactor D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
          ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ := by
  unfold FixedData.rawKernel
  have hZc : (0 : ℝ) < Z := hZ
  have hqc : (0 : ℝ) < frequencyNorm D.recipe u := hq
  have hre : ∀ A B C X E R : ℂ, A * B * C * X * E * R = A * E * (B * C * X) * R := by
    intro A B C X E R; ring
  have hkey : ∀ A E X R : ℂ, ‖A * E * X * R‖ = ‖A‖ * ‖E‖ * ‖X‖ * ‖R‖ := by
    intro A E X R; simp only [norm_mul]
  rw [hre, hkey]
  unfold WeightConvolution.weightModulus
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZc, Complex.norm_cpow_eq_rpow_re_of_pos hqc]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_natCast]
  simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_add, zero_sub]
  unfold Scales.kernelExponent
  try ring_nf

private theorem rawFactor_combine (u : Frequency D.recipe) (U : ℝ) (hU : 0 < U)
    (hq : frequencyNorm D.recipe u < 2 * U) (hq0 : 0 < frequencyNorm D.recipe u) (ε : ℝ)
    (hε : 0 < ε) (ξ w z : ℂ) (C1 C2 C3 C4 P : ℝ)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) (hP : 0 ≤ P)
    (hz : ‖D.recipe.L (6 * z)‖ ≤ C1)
    (hL : ‖(FixedData.pkg D).plus u w‖ ≤ C2 * U ^ ((11 / 25 : ℝ) + ε / 3) * P)
    (hcorr : ‖AllRowEuler.InitialSeparation.correctionProduct D.context
        (FixedData.rawFrequency D u) ξ w z‖ ≤ C3 * frequencyNorm D.recipe u ^ (ε / 3))
    (hinv : ‖((FixedData.pkg D).minus u ξ)⁻¹‖ ≤ C4 * U ^ (ε / 3)) :
    ‖FixedData.rawFactor D u ξ w z‖ ≤
      (C1 * C2 * C3 * C4 * 2 ^ (ε / 3)) * U ^ ((11 / 25 : ℝ) + ε) * P := by
  have e : ‖FixedData.rawFactor D u ξ w z‖ =
      ‖D.recipe.L (6 * z)‖ * ‖(FixedData.pkg D).plus u w‖ *
        ‖AllRowEuler.InitialSeparation.correctionProduct D.context
          (FixedData.rawFrequency D u) ξ w z‖ * ‖((FixedData.pkg D).minus u ξ)⁻¹‖ := by
    unfold FixedData.rawFactor
    simp only [div_eq_mul_inv, norm_mul]
  have hq2 : frequencyNorm D.recipe u ^ (ε / 3) ≤ 2 ^ (ε / 3) * U ^ (ε / 3) := by
    rw [← Real.mul_rpow (by norm_num) hU.le]
    exact Real.rpow_le_rpow hq0.le hq.le (by positivity)
  have hU3 : U ^ ((11 / 25 : ℝ) + ε / 3) * U ^ (ε / 3) * U ^ (ε / 3) =
      U ^ ((11 / 25 : ℝ) + ε) := by
    rw [← Real.rpow_add hU, ← Real.rpow_add hU]
    congr 1
    ring
  have hcorr' : ‖AllRowEuler.InitialSeparation.correctionProduct D.context
        (FixedData.rawFrequency D u) ξ w z‖ ≤ C3 * (2 ^ (ε / 3) * U ^ (ε / 3)) :=
    hcorr.trans (mul_le_mul_of_nonneg_left hq2 hC3)
  have hA : 0 ≤ C1 * (C2 * U ^ ((11 / 25 : ℝ) + ε / 3) * P) := by positivity
  have hB : 0 ≤ C1 * (C2 * U ^ ((11 / 25 : ℝ) + ε / 3) * P) *
      (C3 * (2 ^ (ε / 3) * U ^ (ε / 3))) := by positivity
  calc ‖FixedData.rawFactor D u ξ w z‖
      = ‖D.recipe.L (6 * z)‖ * ‖(FixedData.pkg D).plus u w‖ *
        ‖AllRowEuler.InitialSeparation.correctionProduct D.context
          (FixedData.rawFrequency D u) ξ w z‖ * ‖((FixedData.pkg D).minus u ξ)⁻¹‖ := e
    _ ≤ C1 * (C2 * U ^ ((11 / 25 : ℝ) + ε / 3) * P) *
          (C3 * (2 ^ (ε / 3) * U ^ (ε / 3))) * (C4 * U ^ (ε / 3)) :=
        mul_le_mul (mul_le_mul (mul_le_mul hz hL (norm_nonneg _) hC1) hcorr' (norm_nonneg _) hA)
          hinv (norm_nonneg _) hB
    _ = (C1 * C2 * C3 * C4 * 2 ^ (ε / 3)) *
          (U ^ ((11 / 25 : ℝ) + ε / 3) * U ^ (ε / 3) * U ^ (ε / 3)) * P := by ring
    _ = (C1 * C2 * C3 * C4 * 2 ^ (ε / 3)) * U ^ ((11 / 25 : ℝ) + ε) * P := by rw [hU3]

private theorem rawKernel_majorant_aux (u : Frequency D.recipe) (U : ℝ) (hU0 : 0 < U)
    (hqU : U ≤ frequencyNorm D.recipe u) (ε A C : ℝ) (hC : 0 ≤ C) (ξ : ℂ) (Z : ℝ) (hZ : 0 < Z)
    (p : ℝ × ℝ)
    (hR : ‖FixedData.rawFactor D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I)‖ ≤
      C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |p.2|) ^ A) :
    ‖FixedData.rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
      C * Z ^ (Scales.kernelExponent ξ.re Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) *
        (WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (2 + |p.2|) ^ A) := by
  have hq0 : 0 < frequencyNorm D.recipe u := lt_of_lt_of_le hU0 hqU
  rw [rawKernel_norm_eq D u hq0 ξ Scales.zLine Scales.wLine p Z hZ]
  unfold Scales.kernelExponent
  have hqz : frequencyNorm D.recipe u ^ (-Scales.zLine) ≤ U ^ (-Scales.zLine) :=
    Real.rpow_le_rpow_of_nonpos hU0 hqU (by unfold Scales.zLine; norm_num)
  have hsplit : U ^ ((1 / 25 : ℝ) + ε) = U ^ (-Scales.zLine) * U ^ ((11 / 25 : ℝ) + ε) := by
    rw [← Real.rpow_add hU0]
    congr 1
    unfold Scales.zLine
    ring
  rw [hsplit]
  have hW : 0 ≤ WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p := by
    unfold WeightConvolution.weightModulus
    exact norm_nonneg _
  have hZp : 0 ≤ Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
      Scales.yExponent * (Scales.wLine - 1)) := Real.rpow_nonneg hZ.le _
  have hUz : 0 ≤ U ^ (-Scales.zLine) := Real.rpow_nonneg hU0.le _
  have h1 : Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
        frequencyNorm D.recipe u ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p ≤
      Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
        U ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqz hZp) hW
  have h2 : 0 ≤ C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |p.2|) ^ A := by positivity
  calc _ ≤ Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)) *
        U ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
        (C * U ^ ((11 / 25 : ℝ) + ε) * (2 + |p.2|) ^ A) :=
        mul_le_mul h1 hR (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem rawKernel_majorant_rect (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
        u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ (ξ : ℂ) (Z : ℝ) (p : ℝ × ℝ), 0 < Z → Scales.goodLine ≤ ξ.re → ξ.re ≤ Scales.rightLine →
        |ξ.im| ≤ 2 * U ^ ρ →
        ‖FixedData.rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
            ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
          C * Z ^ (Scales.kernelExponent ξ.re Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) *
            (WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (2 + |p.2|) ^ A) := by
  obtain ⟨C1, hC1, h1⟩ := L6_line_bound D
  obtain ⟨C2, hC2, h2⟩ := hconv.1 (ε / 3) (by positivity)
  obtain ⟨C3, hC3, h3⟩ := corr_box_bound D (ε / 3) (by positivity)
  obtain ⟨C4, hC4, U4, hU4, h4⟩ := minus_inv_rect D A ρ hA hconv hρ (ε / 3) (by positivity)
  refine ⟨C1 * C2 * C3 * C4 * 2 ^ (ε / 3), by positivity, U4, hU4, ?_⟩
  intro U hU u hu hqU hqU2 hex ξ Z p hZ hξ1 _ hξim
  have hU2 : 2 ≤ U := hU4.trans hU
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < frequencyNorm D.recipe u := by linarith
  have hw : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).re = Scales.wLine := by simp
  have hz : (((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I).re = Scales.zLine := by simp
  have hinv := h4 U hU u hu hqU hqU2 hex ξ hξ1 hξim
  have hR := rawFactor_combine D u U hU0 hqU2 hq0 ε hε ξ
    (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)
    (((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) C1 C2 C3 C4 ((2 + |p.2|) ^ A)
    hC1.le hC2.le hC3.le hC4.le (by positivity) (h1 _ hz)
    (h2 u hu U hU2 hqU hqU2 p.2)
    (h3 u ξ _ _ hξ1 hw.ge hz.ge) hinv
  exact rawKernel_majorant_aux D u U hU0 hqU ε A _ (by positivity) ξ Z hZ p hR

theorem rawKernel_majorant_right (A : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U →
      ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
        U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
      ∀ (ξ : ℂ) (Z : ℝ) (p : ℝ × ℝ), 0 < Z → ξ.re = Scales.rightLine →
        ‖FixedData.rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
            ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
          C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) *
            (WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (2 + |p.2|) ^ A) := by
  obtain ⟨C1, hC1, h1⟩ := L6_line_bound D
  obtain ⟨C2, hC2, h2⟩ := hconv.1 (ε / 3) (by positivity)
  obtain ⟨C3, hC3, h3⟩ := corr_box_bound D (ε / 3) (by positivity)
  obtain ⟨C4, hC4, h4⟩ := RawReciprocal31.raw_reciprocal_right D
  refine ⟨C1 * C2 * C3 * C4 * 2 ^ (ε / 3), by positivity, ?_⟩
  intro U hU2 u hu hqU hqU2 ξ Z p hZ hξ
  have hU0 : 0 < U := by linarith
  have hq0 : 0 < frequencyNorm D.recipe u := by linarith
  have hxg : Scales.goodLine ≤ ξ.re := by
    rw [hξ, Scales.rightLine_eq]
    unfold Scales.goodLine
    norm_num
  have hw : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).re = Scales.wLine := by simp
  have hz : (((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I).re = Scales.zLine := by simp
  have hUe : 1 ≤ U ^ (ε / 3) := Real.one_le_rpow (by linarith) (by positivity)
  have hinv : ‖((FixedData.pkg D).minus u ξ)⁻¹‖ ≤ C4 * U ^ (ε / 3) :=
    (h4 u hu ξ hξ.ge).2.trans (le_mul_of_one_le_right hC4.le hUe)
  have hR := rawFactor_combine D u U hU0 hqU2 hq0 ε hε ξ
    (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)
    (((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) C1 C2 C3 C4 ((2 + |p.2|) ^ A)
    hC1.le hC2.le hC3.le hC4.le (by positivity) (h1 _ hz)
    (h2 u hu U hU2 hqU hqU2 p.2)
    (h3 u ξ _ _ hxg hw.ge hz.ge) hinv
  have := rawKernel_majorant_aux D u U hU0 hqU ε A _ (by positivity) ξ Z hZ p hR
  rwa [hξ] at this

end

end DedekindZetaZeroFree.Quantitative.RawGoodKernelBounds31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.LowContourBound
section








namespace DedekindZetaZeroFree.Quantitative.RawLowRowBound31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory Set Filter Complex
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

private theorem vertical_norm_le' (G : ℂ → ℂ) (x A B : ℝ) (hB : 1 < B)
    (h : ∀ t : ℝ, ‖G ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ A * (1 + |t|) ^ (-B)) :
    ‖comparisonVerticalIntegral x G‖ ≤
      (2 * Real.pi)⁻¹ * (A * ∫ t : ℝ, (1 + |t|) ^ (-B)) := by
  have hI : Integrable (fun t : ℝ => (1 + |t|) ^ (-B)) volume :=
    KernelWeightIntegration.one_add_abs_rpow_integrable B hB
  have hpi : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  unfold comparisonVerticalIntegral
  have h2 : ((2 * (Real.pi : ℂ))⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi]
  apply mul_le_mul_of_nonneg_left _ hpi
  calc ‖∫ t : ℝ, G ((x : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t : ℝ, ‖G ((x : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, A * (1 + |t|) ^ (-B) := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun t => norm_nonneg _) (hI.const_mul A)
          (Filter.Eventually.of_forall fun t => h t)
    _ = A * ∫ t : ℝ, (1 + |t|) ^ (-B) := integral_const_mul _ _

private theorem minus_ne_x1 (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (ξ : ℂ) (hξ : ξ.re = Scales.rightLine) :
    (pkg D).minus u ξ ≠ 0 := by
  have hx1 : (1 : ℝ) < Scales.rightLine := by rw [Scales.rightLine_eq]; norm_num
  refine RawKernelRegularity31.minus_ne_zero_of_not_isLZero D u hu ξ (by rw [hξ]; linarith) ?_
  intro h
  have := DedekindZetaZeroFree.Quantitative.DetectEuler.IsLZero.re_le_one h
  rw [hξ] at this
  linarith

private theorem hmem_omega : (((Scales.rightLine : ℝ) : ℂ), ((Scales.wLine : ℝ) : ℂ),
    ((Scales.zLine : ℝ) : ℂ)) ∈ EulerDomain.OmegaStar := by
  norm_num [EulerDomain.OmegaStar, Scales.rightLine_eq, Scales.wLine, Scales.zLine]

set_option maxHeartbeats 1000000 in

private theorem rawKernel_cont_heights (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ)
    (hξ : ξ.re = Scales.rightLine) :
    Continuous (fun p : ℝ × ℝ => rawKernel D u ξ
      ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I) ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z) := by
  have hmem := hmem_omega
  have hz6 : (1 / 6 : ℝ) < Scales.zLine := by unfold Scales.zLine; norm_num
  obtain ⟨t0, rfl⟩ : ∃ t0 : ℝ, ξ = ((Scales.rightLine : ℝ) : ℂ) + (t0 : ℂ) * Complex.I :=
    ⟨ξ.im, by apply Complex.ext <;> simp [hξ]⟩
  have hc : Continuous (fun t : ℝ × ℝ × ℝ => rawKernel D u
      (((Scales.rightLine : ℝ) : ℂ) + (t.1 : ℂ) * Complex.I)
      (((Scales.wLine : ℝ) : ℂ) + (t.2.1 : ℂ) * Complex.I)
      (((Scales.zLine : ℝ) : ℂ) + (t.2.2 : ℂ) * Complex.I) Z) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact RawKernelRegularity31.rawKernel_continuousAt_heights D u hu Z hZ _ _ _ hmem hz6 t
      (minus_ne_x1 D u hu _ (by simp))
  have hg : Continuous (fun p : ℝ × ℝ => (t0, p.2, p.1)) := by fun_prop
  have hcomp := hc.comp hg
  simpa only [Function.comp_def] using hcomp

private theorem triple_bound_of_majorant (k : ℝ) (hk : 0 ≤ k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
      (Z : ℝ) (hZ : 0 < Z) (Cc : ℝ) (hCc : 0 ≤ Cc),
      (∀ (ξ : ℂ), ξ.re = Scales.rightLine → ∀ p : ℝ × ℝ,
        ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
          ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
          Cc * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
            (2 + |p.1| + |p.2| + |ξ.im|) ^ k) →
      ‖triple D u Scales.rightLine Scales.wLine Scales.zLine Z‖ ≤ K * Cc := by
  have hz0 : 0 < Scales.zLine := by unfold Scales.zLine; norm_num
  obtain ⟨Cw, hCw0, hCw⟩ := KernelWeightIntegration.nested_integral_bound D Scales.zLine Scales.zLine
    Scales.wLine Scales.wLine Scales.rightLine Scales.rightLine hz0 le_rfl le_rfl le_rfl 2 k (by norm_num) hk
  have hI0 : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) :=
    integral_nonneg (fun t => Real.rpow_nonneg (by positivity) _)
  refine ⟨(2 * Real.pi)⁻¹ * (((2 * Real.pi)⁻¹) ^ 2 * Cw * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))),
    by positivity, ?_⟩
  intro u hu Z hZ Cc hCc hmaj
  have hdec : ∀ t : ℝ, ‖Iwz D u (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
      (((2 * Real.pi)⁻¹) ^ 2 * Cw * Cc) * (1 + |t|) ^ (-(2 : ℝ)) := by
    intro t
    set ξ : ℂ := ((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * Complex.I with hξ
    have hre : ξ.re = Scales.rightLine := by simp [hξ]
    have him : ξ.im = t := by simp [hξ]
    have hle := (hCw ξ hre.ge hre.le Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl Cc hCc
      (fun w z => rawKernel D u ξ w z Z)
      (rawKernel_cont_heights D u hu Z hZ ξ hre).aestronglyMeasurable
      (fun p => hmaj ξ hre p)).2.2.2
    rw [him] at hle
    have : Iwz D u ξ Scales.wLine Scales.zLine Z = comparisonVerticalIntegral Scales.wLine
        (fun w => comparisonVerticalIntegral Scales.zLine (fun z => rawKernel D u ξ w z Z)) := rfl
    rw [this]
    calc _ ≤ _ := hle
      _ = _ := by ring
  have hv := vertical_norm_le'
    (fun ξ => Iwz D u ξ Scales.wLine Scales.zLine Z) Scales.rightLine (((2 * Real.pi)⁻¹) ^ 2 * Cw * Cc) 2
    (by norm_num) hdec
  unfold DedekindZetaZeroFree.Quantitative.RawFixed.FixedData.triple
  calc _ ≤ _ := hv
    _ = _ := by ring

theorem raw_low_dyad_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe), u ≠ principalFrequency D.recipe →
      ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
      ∀ Z : ℝ, 2 ≤ Z →
        ‖triple D u Scales.rightLine Scales.wLine Scales.zLine Z‖ ≤
          C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 : ℝ) / 25 + ε) := by
  obtain ⟨A, ρ, hA, hconv, -⟩ := RawDetectorHeightPrefix31.height_exists D
  obtain ⟨C0, hC0, hmaj⟩ := RawGoodKernelBounds31.rawKernel_majorant_right D A hA hconv ε hε
  obtain ⟨K, hK0, hK⟩ := triple_bound_of_majorant D A hA
  refine ⟨K * C0 + 1, by positivity, ?_⟩
  intro u hu U hU hUq hUq2 Z hZ
  have hZ0 : 0 < Z := by linarith
  have hZp : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := Real.rpow_nonneg hZ0.le _
  have hUp : 0 ≤ U ^ ((1 : ℝ) / 25 + ε) := Real.rpow_nonneg (by linarith) _
  have hCc : 0 ≤ C0 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 : ℝ) / 25 + ε) :=
    mul_nonneg (mul_nonneg hC0.le hZp) hUp
  have := hK u hu Z hZ0 _ hCc (fun ξ hξ p => by
    have h1 := hmaj U hU u hu hUq hUq2 ξ Z p hZ0 hξ
    have hw : 0 ≤ WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p := norm_nonneg _
    have hP : (2 + |p.2|) ^ A ≤ (2 + |p.1| + |p.2| + |ξ.im|) ^ A :=
      Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg p.1, abs_nonneg ξ.im]) hA
    calc _ ≤ _ := h1
      _ = (C0 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 : ℝ) / 25 + ε)) *
          WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (2 + |p.2|) ^ A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP
          (mul_nonneg (mul_nonneg (mul_nonneg hC0.le hZp) hUp) hw))
  calc _ ≤ _ := this
    _ = (K * C0) * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 : ℝ) / 25 + ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hZp) hUp

theorem raw_low_fixed_row_bound (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖triple D u Scales.rightLine Scales.wLine Scales.zLine Z‖ ≤ Cu * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := by
  obtain ⟨C, k, hC, hk, hb⟩ := RawLowXiControls31.rawKernel_weight_bound D u hu 2 (by norm_num)
  obtain ⟨K, hK0, hK⟩ := triple_bound_of_majorant D k hk
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine := ⟨_, rfl⟩
  rw [← hE]
  refine ⟨K * ((2 : ℝ) ^ E)⁻¹ * C, by positivity, ?_⟩
  intro Z hZ
  have hZ0 : 0 < Z := by linarith
  have hZp : 0 ≤ Z ^ E := Real.rpow_nonneg hZ0.le _
  have h2p : 0 < (2 : ℝ) ^ E := Real.rpow_pos_of_pos (by norm_num) _
  have hCc : 0 ≤ Z ^ E * ((2 : ℝ) ^ E)⁻¹ * C := by positivity
  have := hK u hu Z hZ0 _ hCc (fun ξ hξ p => by
    have hx : 1 + Scales.contourOffset / 2 ≤ ξ.re := by
      rw [hξ]; unfold Scales.rightLine Scales.contourOffset; norm_num
    have hx5 : ξ.re ≤ 5 := by rw [hξ, Scales.rightLine_eq]; norm_num
    have h1 : ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
          ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) 2‖ ≤
        C * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
          (2 + |p.1| + |p.2| + |ξ.im|) ^ k := hb ξ hx hx5 p.1 p.2
    have n1 := RawKernelNorm.norm_rawKernel D u ξ Scales.zLine Scales.wLine p Z hZ0
    have n2 := RawKernelNorm.norm_rawKernel D u ξ Scales.zLine Scales.wLine p 2 (by norm_num)
    rw [hξ, ← hE] at n1 n2
    have hw : 0 ≤ WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p := norm_nonneg _
    have hq : 0 < frequencyNorm D.recipe u ^ (-Scales.zLine) :=
      Real.rpow_pos_of_pos (RawKernelNorm.frequencyNorm_pos D u) _
    have hrat : ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
          ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ = Z ^ E * ((2 : ℝ) ^ E)⁻¹ *
        ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
          ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) 2‖ := by
      rw [n1, n2]
      have key : ∀ a b c d e : ℝ, e ≠ 0 → a * b * c * d = a * e⁻¹ * (e * b * c * d) := by
        intro a b c d e he; field_simp
      exact key _ _ _ _ _ h2p.ne'
    rw [hrat]
    have hnn : 0 ≤ Z ^ E * ((2 : ℝ) ^ E)⁻¹ := by positivity
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h1 hnn
      _ = _ := by ring)
  calc _ ≤ _ := this
    _ = _ := by ring

end

end DedekindZetaZeroFree.Quantitative.RawLowRowBound31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.LowWControls
section










namespace DedekindZetaZeroFree.Quantitative.RawLowWControls31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory Set Filter Complex
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem W1Hat_mul_plus_decay (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y t : ℝ, Scales.wLine - EulerDomain.pad / 2 ≤ y → y ≤ 4 + EulerDomain.pad / 2 →
      ‖D.W1Hat ((y : ℂ) + (t : ℂ) * I)‖ * ‖(pkg D).plus u ((y : ℂ) + (t : ℂ) * I)‖ ≤
        C * (1 + |t|) ^ (-B) := by
  obtain ⟨A, CL, hA, hCL, hL⟩ := RawSharpConvexity31.plus_strip_growth D u hu
  set k : ℕ := ⌈A + B⌉₊ with hk
  obtain ⟨CW, hW⟩ := D.W1Hat_vertical_decay (Scales.wLine - EulerDomain.pad / 2)
    (4 + EulerDomain.pad / 2) (by unfold EulerDomain.pad Scales.wLine; norm_num) k
  refine ⟨CL * 2 ^ A * |CW|, by positivity, fun y t h1 h2 => ?_⟩
  have hw1 : Scales.wLine - EulerDomain.pad / 2 ≤ ((y : ℂ) + (t : ℂ) * I).re := by simpa using h1
  have hw2 : ((y : ℂ) + (t : ℂ) * I).re ≤ 4 + EulerDomain.pad / 2 := by simpa using h2
  have hL' := hL _ hw1 hw2
  have hW' := hW _ hw1 hw2
  have him : ((y : ℂ) + (t : ℂ) * I).im = t := by simp
  rw [him] at hL' hW'
  have hpos : (0 : ℝ) < 1 + |t| := by positivity
  have h2t : (2 + |t|) ^ A ≤ 2 ^ A * (1 + |t|) ^ A := by
    rw [← Real.mul_rpow (by norm_num) hpos.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hA
  have hkA : A + B ≤ k := Nat.le_ceil _
  have hexp : (1 + |t|) ^ (A - k) ≤ (1 + |t|) ^ (-B) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]); linarith
  have hsplit : (1 + |t|) ^ A * ((1 + |t|) ^ (-(k : ℝ))) = (1 + |t|) ^ (A - k) := by
    rw [← Real.rpow_add hpos]; ring_nf
  have hkk : ((1 + |t|) ^ k : ℝ) = (1 + |t|) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
  have ha0 : 0 ≤ ‖D.W1Hat ((y : ℂ) + (t : ℂ) * I)‖ := norm_nonneg _
  have ha : ‖D.W1Hat ((y : ℂ) + (t : ℂ) * I)‖ ≤ |CW| * (1 + |t|) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hpos.le, ← hkk, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos k)]
    nlinarith [le_abs_self CW]
  have hLn : ‖(pkg D).plus u ((y : ℂ) + (t : ℂ) * I)‖ ≤ CL * (2 ^ A * (1 + |t|) ^ A) :=
    hL'.trans (mul_le_mul_of_nonneg_left h2t hCL.le)
  have hp1 : 0 ≤ (1 + |t|) ^ A := Real.rpow_nonneg hpos.le _
  calc ‖D.W1Hat ((y : ℂ) + (t : ℂ) * I)‖ * ‖(pkg D).plus u ((y : ℂ) + (t : ℂ) * I)‖
      ≤ (|CW| * (1 + |t|) ^ (-(k : ℝ))) * (CL * (2 ^ A * (1 + |t|) ^ A)) :=
        mul_le_mul ha hLn (norm_nonneg _) (by positivity)
    _ = (CL * 2 ^ A * |CW|) * ((1 + |t|) ^ A * (1 + |t|) ^ (-(k : ℝ))) := by ring
    _ = (CL * 2 ^ A * |CW|) * (1 + |t|) ^ (A - k) := by rw [hsplit]
    _ ≤ (CL * 2 ^ A * |CW|) * (1 + |t|) ^ (-B) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

private theorem comb_aux {X Q G1 G2 Mn W P L cp mi bX bG bM bWP bL bcp bmi : ℝ}
    (hX : X ≤ bX) (hG : G1 * G2 ≤ bG) (hM : Mn ≤ bM) (hWP : W * P ≤ bWP) (hL : L ≤ bL)
    (hcp : cp ≤ bcp) (hmi : mi ≤ bmi)
    (hX0 : 0 ≤ X) (hQ : 0 ≤ Q) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2) (hMn : 0 ≤ Mn) (hW : 0 ≤ W)
    (hP : 0 ≤ P) (hL0 : 0 ≤ L) (hcp0 : 0 ≤ cp) (hmi0 : 0 ≤ mi) (hbX : 0 ≤ bX) (hbG : 0 ≤ bG)
    (hbM : 0 ≤ bM) (hbWP : 0 ≤ bWP) (hbL : 0 ≤ bL) (hbcp : 0 ≤ bcp) :
    X * Q * (G1 * G2 * Mn * W) * (L * P * cp * mi) ≤
      bX * Q * bG * bM * bWP * bL * bcp * bmi := by
  have h1 : X * Q ≤ bX * Q := mul_le_mul_of_nonneg_right hX hQ
  have h2 : G1 * G2 * Mn ≤ bG * bM := mul_le_mul hG hM hMn hbG
  have p3 : 0 ≤ bX * Q * (bG * bM) := mul_nonneg (mul_nonneg hbX hQ) (mul_nonneg hbG hbM)
  have h3 : X * Q * (G1 * G2 * Mn) ≤ bX * Q * (bG * bM) :=
    mul_le_mul h1 h2 (mul_nonneg (mul_nonneg hG1 hG2) hMn) (mul_nonneg hbX hQ)
  have h4 : X * Q * (G1 * G2 * Mn) * (W * P) ≤ bX * Q * (bG * bM) * bWP :=
    mul_le_mul h3 hWP (mul_nonneg hW hP) p3
  have p4 : 0 ≤ bX * Q * (bG * bM) * bWP := mul_nonneg p3 hbWP
  have h5 : X * Q * (G1 * G2 * Mn) * (W * P) * L ≤ bX * Q * (bG * bM) * bWP * bL :=
    mul_le_mul h4 hL hL0 p4
  have p5 : 0 ≤ bX * Q * (bG * bM) * bWP * bL := mul_nonneg p4 hbL
  have h6 : X * Q * (G1 * G2 * Mn) * (W * P) * L * cp ≤
      bX * Q * (bG * bM) * bWP * bL * bcp := mul_le_mul h5 hcp hcp0 p5
  have p6 : 0 ≤ bX * Q * (bG * bM) * bWP * bL * bcp := mul_nonneg p5 hbcp
  have h7 : X * Q * (G1 * G2 * Mn) * (W * P) * L * cp * mi ≤
      bX * Q * (bG * bM) * bWP * bL * bcp * bmi := mul_le_mul h6 hmi hmi0 p6
  calc X * Q * (G1 * G2 * Mn * W) * (L * P * cp * mi)
      = X * Q * (G1 * G2 * Mn) * (W * P) * L * cp * mi := by ring
    _ ≤ bX * Q * (bG * bM) * bWP * bL * bcp * bmi := h7
    _ = bX * Q * bG * bM * bWP * bL * bcp * bmi := by ring

theorem rawKernel_w_bound (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y s t : ℝ, Scales.wLine - EulerDomain.pad / 2 ≤ y → y ≤ 4 + EulerDomain.pad / 2 →
      ‖rawKernel D u ξ ((y : ℂ) + (t : ℂ) * I) ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖ ≤
        C * (1 + |s|) ^ (-(2 : ℝ)) * (1 + |t|) ^ (-B) := by
  have hq : 0 < frequencyNorm D.recipe u := RawKernelNorm.frequencyNorm_pos D u
  have hQ : 0 ≤ frequencyNorm D.recipe u ^ (-Scales.zLine) := Real.rpow_nonneg hq.le _
  have hp : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  obtain ⟨CWL, hCWL0, hWL⟩ := W1Hat_mul_plus_decay D u hu B
  obtain ⟨C1, hC1, hLz⟩ := RawRightHecke31.recipe_L_right D Scales.zLine
    (by unfold Scales.zLine; norm_num)
  obtain ⟨CH, hCH, hHu⟩ := RawEulerProduct31.correctionProduct_subpower_paddedBoxes D 1 one_pos
  obtain ⟨Hc, hHc⟩ : ∃ Hc : ℝ, ∀ p ∈ EulerDomain.paddedBoxes,
      ‖AllRowEuler.InitialSeparation.correctionProduct D.context (rawFrequency D u)
        p.1 p.2.1 p.2.2‖ ≤ Hc :=
    ⟨_, fun p hp => (hHu (rawFrequency D u) p hp).2⟩
  obtain ⟨C4, hC4, hminus⟩ := RawRightHecke31.minus_right D 4 (by norm_num)
  obtain ⟨CM, hCM⟩ := D.M_vertical_decay Scales.zLine Scales.zLine
    (by unfold Scales.zLine; norm_num) le_rfl 2
  have hcont : Continuous (fun y : ℝ => Z ^ (Scales.kernelExponent ξ.re y Scales.zLine)) :=
    continuous_const.rpow (by unfold Scales.kernelExponent; fun_prop) (fun _ => Or.inl hZ.ne')
  obtain ⟨CZ, hCZ⟩ := (isCompact_Icc (a := Scales.wLine - EulerDomain.pad / 2)
    (b := 4 + EulerDomain.pad / 2)).exists_bound_of_continuousOn hcont.continuousOn
  have hmi : ‖(pkg D).minus u ξ‖⁻¹ ≤ C4 := by
    rw [← norm_inv]; exact (hminus u ξ hξ.ge).2.2
  refine ⟨|CZ| * frequencyNorm D.recipe u ^ (-Scales.zLine) * Real.exp ((4 + Scales.zLine - 1) ^ 2) *
    |CM| * CWL * C1 * |Hc| * C4, by positivity, ?_⟩
  intro y s t h1y h2y
  have hwre : (((y : ℂ) + (t : ℂ) * I)).re = y := by simp
  have hzre : (((Scales.zLine : ℂ) + (s : ℂ) * I)).re = Scales.zLine := by simp
  have e : ‖rawKernel D u ξ ((y : ℂ) + (t : ℂ) * I) ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖ =
      Z ^ (Scales.kernelExponent ξ.re y Scales.zLine) * frequencyNorm D.recipe u ^ (-Scales.zLine) *
        (Real.exp ((ξ.re + Scales.zLine - 1) ^ 2) * Real.exp (-(ξ.im + s) ^ 2) *
          ‖D.M ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ * ‖D.W1Hat ((y : ℂ) + (t : ℂ) * I)‖) *
        (‖D.recipe.L (6 * ((Scales.zLine : ℂ) + (s : ℂ) * I))‖ *
          ‖(pkg D).plus u ((y : ℂ) + (t : ℂ) * I)‖ *
          ‖AllRowEuler.InitialSeparation.correctionProduct D.context (rawFrequency D u) ξ
            ((y : ℂ) + (t : ℂ) * I) ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ *
          ‖(pkg D).minus u ξ‖⁻¹) := by
    have e1 := RawKernelNorm.norm_rawKernel D u ξ Scales.zLine y (s, t) Z hZ
    rw [RawKernelNorm.weightModulus_eq, RawKernelNorm.norm_rawFactor] at e1
    exact e1
  rw [e]
  have hZb : Z ^ (Scales.kernelExponent ξ.re y Scales.zLine) ≤ |CZ| := by
    have h := hCZ y ⟨h1y, h2y⟩
    simp only [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_abs_self _))
  have hGb : Real.exp ((ξ.re + Scales.zLine - 1) ^ 2) * Real.exp (-(ξ.im + s) ^ 2) ≤
      Real.exp ((4 + Scales.zLine - 1) ^ 2) := by
    rw [hξ]
    calc Real.exp ((4 + Scales.zLine - 1) ^ 2) * Real.exp (-(ξ.im + s) ^ 2)
        ≤ Real.exp ((4 + Scales.zLine - 1) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
            (Real.exp_pos _).le
      _ = Real.exp ((4 + Scales.zLine - 1) ^ 2) := mul_one _
  have hpos : (0 : ℝ) < 1 + |s| := by positivity
  have hMb : ‖D.M ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ ≤ |CM| * (1 + |s|) ^ (-(2 : ℝ)) := by
    have h := hCM ((Scales.zLine : ℂ) + (s : ℂ) * I) hzre.ge hzre.le
    have him : (((Scales.zLine : ℂ) + (s : ℂ) * I)).im = s := by simp
    rw [him] at h
    have h' : (1 + |s|) ^ 2 * ‖D.M ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ ≤ |CM| :=
      h.trans (le_abs_self _)
    rw [Real.rpow_neg hpos.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2),
      mul_comm]
    exact h'
  have hmem : ((ξ, ((y : ℂ) + (t : ℂ) * I), ((Scales.zLine : ℂ) + (s : ℂ) * I)) :
      EulerDomain.Coordinates) ∈ EulerDomain.paddedBoxes := by
    have h1 : Scales.goodLine - EulerDomain.pad ≤ ξ.re := by
      rw [hξ]; unfold Scales.goodLine; linarith
    have h2 : (3 / 25 : ℝ) - EulerDomain.pad ≤ ((y : ℂ) + (t : ℂ) * I).re := by
      rw [hwre]; unfold Scales.wLine at h1y; linarith
    have h3 : (2 / 5 : ℝ) - EulerDomain.pad ≤ ((Scales.zLine : ℂ) + (s : ℂ) * I).re := by
      rw [hzre]; unfold Scales.zLine; linarith
    exact Or.inl (Or.inl ⟨h1, h2, h3⟩)
  have hcp : ‖AllRowEuler.InitialSeparation.correctionProduct D.context (rawFrequency D u) ξ
      ((y : ℂ) + (t : ℂ) * I) ((Scales.zLine : ℂ) + (s : ℂ) * I)‖ ≤ |Hc| :=
    (hHc _ hmem).trans (le_abs_self _)
  have hLb : ‖D.recipe.L (6 * ((Scales.zLine : ℂ) + (s : ℂ) * I))‖ ≤ C1 :=
    (hLz _ hzre.ge).2.1
  have hWP := hWL y t h1y h2y
  have hfin := comb_aux hZb hGb hMb hWP hLb hcp hmi
    (Real.rpow_nonneg hZ.le _) hQ (Real.exp_pos _).le (Real.exp_pos _).le (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (inv_nonneg.mpr (norm_nonneg _)) (abs_nonneg _) (Real.exp_pos _).le
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hpos.le _))
    (mul_nonneg hCWL0 (Real.rpow_nonneg (by positivity) _)) hC1.le (abs_nonneg _)
  refine le_trans hfin (le_of_eq ?_)
  ring

private theorem kdiff (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4) (w z : ℂ)
    (hw : Scales.wLine - EulerDomain.pad / 2 < w.re) (hz : z.re = Scales.zLine) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => rawKernel D u p.1 p.2.1 p.2.2 Z) (ξ, w, z) := by
  have hw0 : (1 / 10 : ℝ) < w.re := by
    have h := hw
    unfold Scales.wLine EulerDomain.pad at h
    linarith
  have hz' : z.re = 2 / 5 := by rw [hz]; unfold Scales.zLine; norm_num
  have hmemΩ : ((ξ, w, z) : ℂ × ℂ × ℂ) ∈ EulerDomain.OmegaStar := by
    show 0 < ξ.re ∧ 0 < w.re ∧ 0 < z.re ∧ 1 < 6 * z.re + w.re ∧ 1 < ξ.re + 6 * z.re ∧
      1 < ξ.re + w.re ∧ 2 < ξ.re + w.re + 6 * z.re ∧ 5 < 6 * ξ.re + 6 * z.re ∧
      1 / 2 < ξ.re ∧ 2 < 3 * ξ.re ∧ 5 / 2 < 3 * ξ.re + w.re
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨C4, _, hminus⟩ := RawRightHecke31.minus_right D 4 (by norm_num)
  have hne : (pkg D).minus u ξ ≠ 0 := (hminus u ξ hξ.ge).1
  exact RawKernelRegularity31.rawKernel_differentiableAt D u hu Z hZ (ξ, w, z) hmemΩ
    (by show (1 : ℝ) / 6 < z.re; rw [hz]; unfold Scales.zLine; norm_num) hne

theorem rawKernel_differentiableOn_w (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 0 < Z) (ξ z : ℂ) (hξ : ξ.re = 4)
    (hz : z.re = Scales.zLine) :
    DifferentiableOn ℂ (fun w : ℂ => rawKernel D u ξ w z Z)
      {w : ℂ | Scales.wLine - EulerDomain.pad / 2 < w.re ∧ w.re < 4 + EulerDomain.pad / 2} := by
  intro w hw
  obtain ⟨hw1, hw2⟩ := hw
  have hd := kdiff D u hu Z hZ ξ hξ w z hw1 hz
  have hf : DifferentiableAt ℂ (fun w : ℂ => ((ξ, w, z) : ℂ × ℂ × ℂ)) w := by fun_prop
  exact (hd.comp w hf).differentiableWithinAt

theorem Iz_differentiableOn_w (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4) :
    DifferentiableOn ℂ (fun w : ℂ => Iz D u ξ w Scales.zLine Z)
      (comparisonClosedStrip Scales.wLine 4) := by
  have hp : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  set lo : ℝ := Scales.wLine - EulerDomain.pad / 2 with hlo
  set hi : ℝ := 4 + EulerDomain.pad / 2 with hhi
  set U : Set ℂ := {w : ℂ | lo < w.re} ∩ {w : ℂ | w.re < hi} with hUdef
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hwU : ∀ w ∈ U, lo < w.re ∧ w.re < hi := fun w hw => hw
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℝ → ℂ, ∀ w s, G w s = (2 * (Real.pi : ℂ))⁻¹ *
      rawKernel D u ξ w ((Scales.zLine : ℂ) + (s : ℂ) * I) Z := ⟨_, fun _ _ => rfl⟩
  have hcont : ∀ w ∈ U, Continuous (G w) := by
    intro w hw
    have hfun : G w = fun s : ℝ => (2 * (Real.pi : ℂ))⁻¹ *
        rawKernel D u ξ w ((Scales.zLine : ℂ) + (s : ℂ) * I) Z := funext (hG w)
    rw [hfun]
    refine continuous_const.mul ?_
    refine continuous_iff_continuousAt.mpr (fun s => ?_)
    have hd := kdiff D u hu Z hZ ξ hξ w ((Scales.zLine : ℂ) + (s : ℂ) * I)
      (hwU w hw).1 (by simp)
    have hc : Continuous (fun s : ℝ =>
        ((ξ, w, ((Scales.zLine : ℂ) + (s : ℂ) * I)) : ℂ × ℂ × ℂ)) := by fun_prop
    exact ContinuousAt.comp
      (g := fun p : ℂ × ℂ × ℂ => rawKernel D u p.1 p.2.1 p.2.2 Z)
      (f := fun s : ℝ => ((ξ, w, ((Scales.zLine : ℂ) + (s : ℂ) * I)) : ℂ × ℂ × ℂ))
      (x := s) hd.continuousAt hc.continuousAt
  have hmeas : ∀ w ∈ U, AEStronglyMeasurable (G w) volume :=
    fun w hw => (hcont w hw).aestronglyMeasurable
  have hdiff : ∀ s : ℝ, DifferentiableOn ℂ (fun w => G w s) U := by
    intro s
    have h := (rawKernel_differentiableOn_w D u hu Z hZ ξ ((Scales.zLine : ℂ) + (s : ℂ) * I)
      hξ (by simp)).const_mul ((2 * (Real.pi : ℂ))⁻¹)
    have hfun : (fun w => G w s) = fun w : ℂ => (2 * (Real.pi : ℂ))⁻¹ *
        rawKernel D u ξ w ((Scales.zLine : ℂ) + (s : ℂ) * I) Z := funext fun w => hG w s
    rw [hfun]
    exact h
  obtain ⟨C, hC0, hCb⟩ := rawKernel_w_bound D u hu Z hZ ξ hξ 0
  have hdom : ∀ w0 ∈ U, ∃ r > (0 : ℝ), Metric.ball w0 r ⊆ U ∧
      ∃ g : ℝ → ℝ, Integrable g volume ∧ ∀ w ∈ Metric.ball w0 r, ∀ s, ‖G w s‖ ≤ g s := by
    intro w0 hw0
    obtain ⟨h1, h2⟩ := hwU w0 hw0
    obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ w0.re - lo ∧ r ≤ hi - w0.re :=
      ⟨min (w0.re - lo) (hi - w0.re), lt_min (by linarith) (by linarith), min_le_left _ _,
        min_le_right _ _⟩
    have hball : ∀ w ∈ Metric.ball w0 r, lo < w.re ∧ w.re < hi := by
      intro w hw
      have hd : |w.re - w0.re| < r := by
        have := Complex.abs_re_le_norm (w - w0)
        rw [Complex.sub_re] at this
        exact this.trans_lt (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw)
      have := abs_lt.mp hd
      constructor <;> linarith [this.1, this.2]
    refine ⟨r, hr, fun w hw => hball w hw, fun s => ‖(2 * (Real.pi : ℂ))⁻¹‖ * C *
      (1 + |s|) ^ (-(2 : ℝ)), ?_, ?_⟩
    · exact (KernelWeightIntegration.one_add_abs_rpow_integrable 2 (by norm_num)).const_mul _
    · intro w hw s
      obtain ⟨hw1, hw2⟩ := hball w hw
      have h := hCb w.re s w.im hw1.le hw2.le
      rw [Complex.re_add_im] at h
      simp only [neg_zero, Real.rpow_zero, mul_one] at h
      rw [hG, norm_mul]
      calc ‖(2 * (Real.pi : ℂ))⁻¹‖ *
            ‖rawKernel D u ξ w ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖
          ≤ ‖(2 * (Real.pi : ℂ))⁻¹‖ * (C * (1 + |s|) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = ‖(2 * (Real.pi : ℂ))⁻¹‖ * C * (1 + |s|) ^ (-(2 : ℝ)) := by ring
  have key := HolomorphicDominatedIntegral.differentiableOn_integral_of_locally_dominated
    (μ := volume) hU hmeas hdiff hdom
  have hEq : (fun w => Iz D u ξ w Scales.zLine Z) = fun w => ∫ s : ℝ, G w s := by
    funext w
    have : Iz D u ξ w Scales.zLine Z = (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s : ℝ, rawKernel D u ξ w ((Scales.zLine : ℂ) + (s : ℂ) * I) Z := rfl
    rw [this]
    simp only [hG]
    rw [integral_const_mul]
  rw [hEq]
  refine key.mono ?_
  intro w hw
  obtain ⟨hw1, hw2⟩ := hw
  show lo < w.re ∧ w.re < hi
  constructor
  · rw [hlo]; linarith
  · rw [hhi]; linarith

theorem Iz_decayOn_w (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4) :
    LowRowXiControls.DecayOn (fun w : ℂ => Iz D u ξ w Scales.zLine Z) Scales.wLine 4 := by
  intro B hB
  have hp : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
  obtain ⟨C, hC0, hCb⟩ := rawKernel_w_bound D u hu Z hZ ξ hξ B
  refine ⟨‖(2 * (Real.pi : ℂ))⁻¹‖ * (C * ∫ s : ℝ, (1 + |s|) ^ (-(2 : ℝ))), 0, ?_⟩
  intro x hx y _
  obtain ⟨hx1, hx2⟩ := hx
  have hx1' : Scales.wLine - EulerDomain.pad / 2 ≤ x := by linarith
  have hx2' : x ≤ 4 + EulerDomain.pad / 2 := by linarith
  have hint : Integrable (fun s : ℝ => C * (1 + |s|) ^ (-(2 : ℝ)) * (1 + |y|) ^ (-B)) volume :=
    ((KernelWeightIntegration.one_add_abs_rpow_integrable 2 (by norm_num)).const_mul C).mul_const _
  have hI : Iz D u ξ ((x : ℂ) + (y : ℂ) * I) Scales.zLine Z = (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s : ℝ, rawKernel D u ξ ((x : ℂ) + (y : ℂ) * I)
          ((Scales.zLine : ℂ) + (s : ℂ) * I) Z := rfl
  have hle : ‖∫ s : ℝ, rawKernel D u ξ ((x : ℂ) + (y : ℂ) * I)
          ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖ ≤
      ∫ s : ℝ, C * (1 + |s|) ^ (-(2 : ℝ)) * (1 + |y|) ^ (-B) :=
    norm_integral_le_of_norm_le hint
      (Filter.Eventually.of_forall fun s => hCb x s y hx1' hx2')
  rw [integral_mul_const, integral_const_mul] at hle
  show ‖Iz D u ξ ((x : ℂ) + (y : ℂ) * I) Scales.zLine Z‖ ≤ _
  rw [hI, norm_mul]
  calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖∫ s : ℝ, rawKernel D u ξ ((x : ℂ) + (y : ℂ) * I)
          ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖
      ≤ ‖(2 * (Real.pi : ℂ))⁻¹‖ * ((C * ∫ s : ℝ, (1 + |s|) ^ (-(2 : ℝ))) * (1 + |y|) ^ (-B)) :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = ‖(2 * (Real.pi : ℂ))⁻¹‖ * (C * ∫ s : ℝ, (1 + |s|) ^ (-(2 : ℝ))) * (1 + |y|) ^ (-B) := by
        ring

theorem Iwz_w_shift (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : ξ.re = 4) :
    Iwz D u ξ 4 Scales.zLine Z = Iwz D u ξ Scales.wLine Scales.zLine Z := by
  unfold Iwz
  exact LowRowXiControls.verticalIntegral_eq_of_decayOn (by norm_num [Scales.wLine])
    (Iz_differentiableOn_w D u hu Z hZ ξ hξ) (Iz_decayOn_w D u hu Z hZ ξ hξ)

end

end DedekindZetaZeroFree.Quantitative.RawLowWControls31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.LowContour
section








namespace DedekindZetaZeroFree.Quantitative.RawLowRowContour31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory Set Filter Complex
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem initialRowIntegral_eq_triple (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) :
    initialRowIntegral D u Z = triple D u Scales.rightLine Scales.wLine Scales.zLine Z := by
  rw [← RawLowXiControls31.triple_xi_shift D u hu Z hZ]
  unfold initialRowIntegral triple comparisonVerticalIntegral
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  have hξ : (((4 : ℝ) : ℂ) + (t : ℂ) * I).re = 4 := by simp
  rw [← RawLowWControls31.Iwz_w_shift D u hu Z hZ _ hξ]
  unfold Iwz comparisonVerticalIntegral
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only
  have hw : Scales.wLine ≤ (((4 : ℝ) : ℂ) + (s : ℂ) * I).re ∧
      (((4 : ℝ) : ℂ) + (s : ℂ) * I).re ≤ 4 := by
    simp [Scales.wLine]
    norm_num
  rw [RawLowZControls31.Iz_z_shift D u hu Z hZ _ _ hξ hw]

theorem initialRowIntegral_dyad_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Frequency D.recipe), u ≠ principalFrequency D.recipe →
      ∀ U : ℝ, 2 ≤ U → U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
      ∀ Z : ℝ, 2 ≤ Z →
        ‖initialRowIntegral D u Z‖ ≤
          C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 : ℝ) / 25 + ε) := by
  obtain ⟨C, hC, h⟩ := RawLowRowBound31.raw_low_dyad_bound D ε hε
  refine ⟨C, hC, fun u hu U hU h1 h2 Z hZ => ?_⟩
  rw [initialRowIntegral_eq_triple D u hu Z (by linarith)]
  exact h u hu U hU h1 h2 Z hZ

theorem initialRowIntegral_fixed_bound (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) :
    ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖initialRowIntegral D u Z‖ ≤ Cu * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := by
  obtain ⟨Cu, hC, h⟩ := RawLowRowBound31.raw_low_fixed_row_bound D u hu
  refine ⟨Cu, hC, fun Z hZ => ?_⟩
  rw [initialRowIntegral_eq_triple D u hu Z (by linarith)]
  exact h Z hZ

end

end DedekindZetaZeroFree.Quantitative.RawLowRowContour31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.ExceptionalSum
section








namespace DedekindZetaZeroFree.Quantitative.RawExceptionalRowsSum31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31
open DedekindZetaZeroFree.Quantitative.RawRowSumDefinitions31
open scoped Classical

private theorem dyad_geom (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ K : Finset ℕ, (∀ k ∈ K, (2:ℝ)^k ≤ X) →
      ∑ k ∈ K, ((2:ℝ)^k)^β ≤ C * X^β := by
  have ht : (1:ℝ) < (2:ℝ)^β := Real.one_lt_rpow (by norm_num) hβ
  have hid : ∀ k : ℕ, ((2:ℝ)^k)^β = ((2:ℝ)^β)^k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  refine ⟨(2:ℝ)^β / ((2:ℝ)^β - 1), div_pos (by linarith) (by linarith), ?_⟩
  intro X hX K hK
  set N := Nat.log 2 ⌊X⌋₊ with hN
  have hfl : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hpowN : (2:ℝ)^N ≤ X := by
    have h1 : 2^N ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2^N : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (Nat.floor_le (by linarith))
  have hsub : K ⊆ Finset.range (N+1) := by
    intro k hk
    rw [Finset.mem_range]
    have h1 : (2:ℝ)^k ≤ X := hK k hk
    have h2 : 2^k ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast h1)
    have h3 : k ≤ Nat.log 2 ⌊X⌋₊ := Nat.le_log_of_pow_le (by norm_num) h2
    omega
  calc ∑ k ∈ K, ((2:ℝ)^k)^β ≤ ∑ k ∈ Finset.range (N+1), ((2:ℝ)^k)^β :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range (N+1), ((2:ℝ)^β)^k := Finset.sum_congr rfl (fun k _ => hid k)
    _ = (((2:ℝ)^β)^(N+1) - 1) / ((2:ℝ)^β - 1) := geom_sum_eq (ne_of_gt ht) _
    _ ≤ (((2:ℝ)^β)^(N+1)) / ((2:ℝ)^β - 1) := by
        have : (0:ℝ) < (2:ℝ)^β - 1 := by linarith
        gcongr
        linarith [pow_pos (show (0:ℝ) < (2:ℝ)^β by positivity) (N+1)]
    _ = (2:ℝ)^β / ((2:ℝ)^β - 1) * (((2:ℝ)^N)^β) := by
        rw [hid N, pow_succ]; ring
    _ ≤ (2:ℝ)^β / ((2:ℝ)^β - 1) * X^β := by
        apply mul_le_mul_of_nonneg_left _ (by apply div_nonneg <;> linarith)
        exact Real.rpow_le_rpow (by positivity) hpowN (by linarith)

private theorem kappa_s_ge (U₀ Z : ℝ) (hU : 0 ≤ U₀) (hZ : (2*U₀)^5 ≤ Z) :
    2 * U₀ ≤ Z ^ DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent := by
  have h1 : ((2*U₀)^(5:ℕ) : ℝ) ^ (DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent) ≤ Z ^ (DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent) :=
    Real.rpow_le_rpow (by positivity) hZ (by unfold DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent; norm_num)
  have h2 : ((2*U₀)^(5:ℕ) : ℝ) ^ (DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent) = 2*U₀ := by
    have : DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent = ((5:ℕ):ℝ)⁻¹ := by
      unfold DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent; norm_num
    rw [this]
    exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  linarith

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

private theorem sum_reassoc (K : Finset ℕ) (C1 C2 Z E α c : ℝ) (hZ : 0 < Z) :
    ∑ k ∈ K, (C2 * ((2:ℝ)^k) ^ α) * (C1 * Z ^ E * ((2:ℝ)^k) ^ c)
      = (C1 * C2 * Z ^ E) * ∑ k ∈ K, ((2:ℝ)^k) ^ (α + c) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hpos : (0:ℝ) < (2:ℝ)^k := by positivity
  rw [Real.rpow_add hpos]
  ring

theorem finset_norm_sum_le (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z → ∀ G : Finset (Frequency D.recipe),
      (↑G : Set (Frequency D.recipe)) ⊆ exceptionalMedium D ρ Z →
        ∑ u ∈ G, ‖initialRowIntegral D u Z‖ ≤ C * Z ^ ((717 : ℝ) / 2000) := by
  obtain ⟨C1, hC1, hrow⟩ :=
    DedekindZetaZeroFree.Quantitative.RawLowRowContour31.initialRowIntegral_dyad_bound D ((1:ℝ)/4000) (by norm_num)
  obtain ⟨C2, hC2, U₀, hU₀, hcard⟩ :=
    DedekindZetaZeroFree.Quantitative.RawDetectorCount31.rawExceptionalSet_card D A ρ hA hρ
  obtain ⟨C3, hC3, hgeom⟩ := dyad_geom ((317:ℝ)/500 + ((1:ℝ)/25 + (1:ℝ)/4000)) (by norm_num)
  refine ⟨C1 * C2 * C3, by positivity, max 2 ((2 * U₀)^5), le_max_left _ _, ?_⟩
  intro Z hZ G hG
  have hZ2 : 2 ≤ Z := le_trans (le_max_left _ _) hZ
  have hZ1 : 1 ≤ Z := by linarith
  have hZ5 : (2 * U₀)^5 ≤ Z := le_trans (le_max_right _ _) hZ
  have hZs : 2 * U₀ ≤ Z ^ DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent := kappa_s_ge U₀ Z (by linarith) hZ5

  have hlow : ∀ u ∈ G, U₀ ≤ (2:ℝ) ^ dyadIndex D u ∧ (2:ℝ) ^ dyadIndex D u ≤ Z ^ DedekindZetaZeroFree.Quantitative.Scales.largeCutoffExponent := by
    intro u hu
    have hm := hG (Finset.mem_coe.mpr hu)
    have hd := dyadIndex_spec' D u
    have hs : Z ^ DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent < q D u := hm.1.2.1
    have hl : q D u ≤ Z ^ DedekindZetaZeroFree.Quantitative.Scales.largeCutoffExponent := hm.1.2.2
    constructor
    · linarith [hd.2]
    · linarith [hd.1]
  have hrowb : ∀ u ∈ G, ‖initialRowIntegral D u Z‖ ≤
      C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine)
        * ((2:ℝ) ^ dyadIndex D u) ^ ((1:ℝ)/25 + (1:ℝ)/4000) := by
    intro u hu
    have hm := hG (Finset.mem_coe.mpr hu)
    have hex := exceptionalMedium_mem_dyad D hm
    have hd := dyadIndex_spec' D u
    have hl := hlow u hu
    have h2 : (2:ℝ) ≤ (2:ℝ) ^ dyadIndex D u := le_trans hU₀ hl.1
    exact hrow u hm.1.1 ((2:ℝ) ^ dyadIndex D u) h2 hd.1 hd.2 Z hZ2

  set K : Finset ℕ := G.image (fun u => dyadIndex D u) with hK
  have hKmem : ∀ k ∈ K, ∃ u ∈ G, dyadIndex D u = k := by
    intro k hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨u, hu, rfl⟩
  have hKlow : ∀ k ∈ K, U₀ ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ Z ^ DedekindZetaZeroFree.Quantitative.Scales.largeCutoffExponent := by
    intro k hk
    obtain ⟨u, hu, rfl⟩ := hKmem k hk
    exact hlow u hu
  have hcount : ∀ k ∈ K, ((G.filter (fun u => dyadIndex D u = k)).card : ℝ) ≤
      C2 * ((2:ℝ)^k) ^ DedekindZetaZeroFree.Quantitative.DetectorDef.α := by
    intro k hk
    have hcb := (hcard ((2:ℝ)^k) (hKlow k hk).1)
    have hsub : ((G.filter (fun u => dyadIndex D u = k) : Finset (Frequency D.recipe)) : Set (Frequency D.recipe))
        ⊆ rawExceptionalSet D ρ ((2:ℝ)^k) := by
      intro u hu
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hu
      have hm := hG (Finset.mem_coe.mpr hu.1)
      have hex := (exceptionalMedium_mem_dyad D hm).1
      rw [hu.2] at hex
      exact hex
    have := Set.ncard_le_ncard hsub hcb.1
    rw [Set.ncard_coe_finset] at this
    have h3 : ((G.filter (fun u => dyadIndex D u = k)).card : ℝ) ≤
        ((rawExceptionalSet D ρ ((2:ℝ)^k)).ncard : ℝ) := by exact_mod_cast this
    exact h3.trans hcb.2
  have hfinal : Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine)
      * (Z ^ DedekindZetaZeroFree.Quantitative.Scales.largeCutoffExponent) ^ ((317:ℝ)/500 + ((1:ℝ)/25 + (1:ℝ)/4000))
      ≤ Z ^ ((717 : ℝ) / 2000) := by
    rw [← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hZ1
    norm_num [DedekindZetaZeroFree.Quantitative.Scales.kernelExponent, DedekindZetaZeroFree.Quantitative.Scales.xExponent, DedekindZetaZeroFree.Quantitative.Scales.yExponent,
      DedekindZetaZeroFree.Quantitative.Scales.smoothingExponent, DedekindZetaZeroFree.Quantitative.Scales.rightLine, DedekindZetaZeroFree.Quantitative.Scales.contourOffset,
      DedekindZetaZeroFree.Quantitative.Scales.wLine, DedekindZetaZeroFree.Quantitative.Scales.zLine, DedekindZetaZeroFree.Quantitative.Scales.largeCutoffExponent]
  have hZE : 0 ≤ Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine) :=
    Real.rpow_nonneg (by linarith) _
  have hC12 : 0 ≤ C1 * C2 := by positivity
  have hZpos : (0:ℝ) < Z := by linarith
  have hα : DedekindZetaZeroFree.Quantitative.DetectorDef.α = (317:ℝ)/500 := by
    norm_num [DedekindZetaZeroFree.Quantitative.DetectorDef.α]
  calc ∑ u ∈ G, ‖initialRowIntegral D u Z‖
      ≤ ∑ u ∈ G, C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine)
          * ((2:ℝ) ^ dyadIndex D u) ^ ((1:ℝ)/25 + (1:ℝ)/4000) := Finset.sum_le_sum hrowb
    _ = ∑ k ∈ K, ∑ u ∈ G.filter (fun u => dyadIndex D u = k),
          C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine)
          * ((2:ℝ) ^ dyadIndex D u) ^ ((1:ℝ)/25 + (1:ℝ)/4000) :=
        (Finset.sum_fiberwise_of_maps_to (g := fun u => dyadIndex D u)
          (fun u hu => Finset.mem_image_of_mem _ hu) _).symm
    _ = ∑ k ∈ K, ∑ u ∈ G.filter (fun u => dyadIndex D u = k),
          C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine)
          * ((2:ℝ) ^ k) ^ ((1:ℝ)/25 + (1:ℝ)/4000) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro u hu
        rw [(Finset.mem_filter.mp hu).2]
    _ = ∑ k ∈ K, ((G.filter (fun u => dyadIndex D u = k)).card : ℝ) *
          (C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine)
          * ((2:ℝ) ^ k) ^ ((1:ℝ)/25 + (1:ℝ)/4000)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ K, (C2 * ((2:ℝ)^k) ^ DedekindZetaZeroFree.Quantitative.DetectorDef.α) *
          (C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine)
          * ((2:ℝ) ^ k) ^ ((1:ℝ)/25 + (1:ℝ)/4000)) := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_right (hcount k hk)
        have : (0:ℝ) ≤ (2:ℝ)^k := by positivity
        have := Real.rpow_nonneg this ((1:ℝ)/25 + (1:ℝ)/4000)
        positivity
    _ = (C1 * C2 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine))
          * ∑ k ∈ K, ((2:ℝ)^k) ^ ((317:ℝ)/500 + ((1:ℝ)/25 + (1:ℝ)/4000)) := by
        rw [hα]
        exact sum_reassoc K C1 C2 _ _ _ _ hZpos
    _ ≤ (C1 * C2 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine))
          * (C3 * (Z ^ DedekindZetaZeroFree.Quantitative.Scales.largeCutoffExponent) ^ ((317:ℝ)/500 + ((1:ℝ)/25 + (1:ℝ)/4000))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hgeom (Z ^ DedekindZetaZeroFree.Quantitative.Scales.largeCutoffExponent) (Real.one_le_rpow hZ1 (by norm_num [DedekindZetaZeroFree.Quantitative.Scales.largeCutoffExponent])) K
          (fun k hk => (hKlow k hk).2)
    _ = (C1 * C2 * C3) * (Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine)
          * (Z ^ DedekindZetaZeroFree.Quantitative.Scales.largeCutoffExponent) ^ ((317:ℝ)/500 + ((1:ℝ)/25 + (1:ℝ)/4000))) := by ring
    _ ≤ (C1 * C2 * C3) * Z ^ ((717 : ℝ) / 2000) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)

theorem exceptionalRows_norm_tsum_le (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z →
      Summable (fun u : exceptionalMedium D ρ Z => ‖initialRowIntegral D u.1 Z‖) ∧
        ∑' u : exceptionalMedium D ρ Z, ‖initialRowIntegral D u.1 Z‖ ≤
          C * Z ^ ((717 : ℝ) / 2000) := by
  obtain ⟨C, hC, Z₀, hZ₀, h⟩ := finset_norm_sum_le D A ρ hA hconv hρ
  refine ⟨C, hC, Z₀, hZ₀, fun Z hZ => ?_⟩
  have hfin : (exceptionalMedium D ρ Z).Finite :=
    (mediumSet_finite D Z).subset (exceptionalMedium_subset D ρ Z)
  haveI : Finite (exceptionalMedium D ρ Z) := hfin.to_subtype
  refine ⟨Summable.of_finite, ?_⟩
  apply Summable.tsum_le_of_sum_le Summable.of_finite
  intro s
  have hsub : ((s.map (Function.Embedding.subtype _) : Finset (Frequency D.recipe)) : Set (Frequency D.recipe))
      ⊆ exceptionalMedium D ρ Z := by
    intro u hu
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu
    obtain ⟨v, _, rfl⟩ := hu
    exact v.2
  have := h Z hZ _ hsub
  rwa [Finset.sum_map] at this

end

end DedekindZetaZeroFree.Quantitative.RawExceptionalRowsSum31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.SmallFrequencySum
section








namespace DedekindZetaZeroFree.Quantitative.RawSmallRowsSum31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open DedekindZetaZeroFree.Quantitative.RawRowSumDefinitions31
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem finset_norm_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z → ∀ G : Finset (Frequency D.recipe),
      (↑G : Set (Frequency D.recipe)) ⊆ smallSet D Z →
        ∑ u ∈ G, ‖initialRowIntegral D u Z‖ ≤ C * Z ^ ((717 : ℝ) / 2000) := by
  classical
  have hEnum : DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
      DedekindZetaZeroFree.Quantitative.Scales.zLine + DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent * (1 + ((1:ℝ)/25 + 1/4000))
      ≤ (717:ℝ)/2000 := by
    simp only [DedekindZetaZeroFree.Quantitative.Scales.kernelExponent, DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent, DedekindZetaZeroFree.Quantitative.Scales.xExponent,
      DedekindZetaZeroFree.Quantitative.Scales.yExponent, DedekindZetaZeroFree.Quantitative.Scales.smoothingExponent, DedekindZetaZeroFree.Quantitative.Scales.rightLine,
      DedekindZetaZeroFree.Quantitative.Scales.contourOffset, DedekindZetaZeroFree.Quantitative.Scales.wLine, DedekindZetaZeroFree.Quantitative.Scales.zLine]
    norm_num
  have hκab : (0:ℝ) ≤ DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent * (1 + ((1:ℝ)/25 + 1/4000)) := by
    simp only [DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent]; norm_num
  have hfix : ∀ u : Frequency D.recipe, ∃ Cu : ℝ, 0 ≤ Cu ∧ (u ≠ principalFrequency D.recipe →
      ∀ Z : ℝ, 2 ≤ Z → ‖initialRowIntegral D u Z‖ ≤
        Cu * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
          DedekindZetaZeroFree.Quantitative.Scales.zLine)) := by
    intro u
    by_cases hu : u = principalFrequency D.recipe
    · exact ⟨0, le_rfl, fun h => absurd hu h⟩
    · obtain ⟨Cu, hC, h⟩ := RawLowRowContour31.initialRowIntegral_fixed_bound D u hu
      exact ⟨Cu, hC, fun _ Z hZ => h Z hZ⟩
  choose c hc0 hc using hfix
  obtain ⟨K, hK, hKcount⟩ := RawRowSumDefinitions31.rawDyad_finite_card D
  obtain ⟨Kf, hKf, hfc⟩ := RawFrequencyCount.fixedData_frequency_count_lt D
  obtain ⟨C1, hC1, hdy⟩ :=
    RawLowRowContour31.initialRowIntegral_dyad_bound D (1/4000) (by norm_num)
  obtain ⟨C2, hC2, hsum⟩ :=
    DyadicPowerSums.sum_dyadic_pos (1 + ((1:ℝ)/25 + 1/4000)) (by norm_num)
  have hF0 := (hfc 2 (by norm_num)).1
  have hM0 : 0 ≤ ∑ u ∈ hF0.toFinset, c u := Finset.sum_nonneg (fun u _ => hc0 u)
  refine ⟨(∑ u ∈ hF0.toFinset, c u) + C1 * K * C2,
    add_pos_of_nonneg_of_pos hM0 (mul_pos (mul_pos hC1 hK) hC2), fun Z hZ G hG => ?_⟩
  have hZ0 : (0:ℝ) < Z := by linarith
  have hZ1 : (1:ℝ) ≤ Z := by linarith
  have hκ1 : (1:ℝ) ≤ Z ^ DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent :=
    Real.one_le_rpow hZ1 (by simp only [DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent]; norm_num)
  have hsmall : ∀ u ∈ G, u ≠ principalFrequency D.recipe ∧
      q D u ≤ Z ^ DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent := fun u hu =>
    (mem_small_iff D Z u).1 (hG (Finset.mem_coe.2 hu))
  have hZE : 0 < Z ^ DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
      DedekindZetaZeroFree.Quantitative.Scales.zLine := Real.rpow_pos_of_pos hZ0 _
  have hEle : DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
      DedekindZetaZeroFree.Quantitative.Scales.zLine ≤ (717:ℝ)/2000 := by linarith
  have hZEle : Z ^ DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
      DedekindZetaZeroFree.Quantitative.Scales.zLine ≤ Z ^ ((717:ℝ)/2000) :=
    Real.rpow_le_rpow_of_exponent_le hZ1 hEle
  rw [← Finset.sum_filter_add_sum_filter_not G (fun u => (2:ℝ) ≤ q D u)]

  have hlow : ∑ u ∈ G.filter (fun u => ¬ (2:ℝ) ≤ q D u), ‖initialRowIntegral D u Z‖ ≤
      (∑ u ∈ hF0.toFinset, c u) * Z ^ ((717:ℝ)/2000) := by
    calc ∑ u ∈ G.filter (fun u => ¬ (2:ℝ) ≤ q D u), ‖initialRowIntegral D u Z‖
        ≤ ∑ u ∈ G.filter (fun u => ¬ (2:ℝ) ≤ q D u), c u * Z ^
            (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
              DedekindZetaZeroFree.Quantitative.Scales.zLine) := by
          apply Finset.sum_le_sum
          intro u hu
          exact hc u (hsmall u (Finset.mem_filter.1 hu).1).1 Z hZ
      _ = (∑ u ∈ G.filter (fun u => ¬ (2:ℝ) ≤ q D u), c u) * Z ^
            (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
              DedekindZetaZeroFree.Quantitative.Scales.zLine) := by rw [Finset.sum_mul]
      _ ≤ (∑ u ∈ hF0.toFinset, c u) * Z ^
            (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
              DedekindZetaZeroFree.Quantitative.Scales.zLine) := by
          apply mul_le_mul_of_nonneg_right _ hZE.le
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro u hu
            obtain ⟨_, hnot⟩ := Finset.mem_filter.1 hu
            rw [Set.Finite.mem_toFinset]
            exact lt_of_not_ge hnot
          · intro u _ _
            exact hc0 u
      _ ≤ (∑ u ∈ hF0.toFinset, c u) * Z ^ ((717:ℝ)/2000) :=
          mul_le_mul_of_nonneg_left hZEle hM0

  set T := Finset.range (Nat.log 2 ⌊Z ^ DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent⌋₊ + 1) with hTdef
  set G1 := G.filter (fun u => (2:ℝ) ≤ q D u) with hG1
  have hkey : ∀ u ∈ G1, 1 ≤ dyadIndex D u ∧ (2:ℝ) ^ dyadIndex D u ≤ frequencyNorm D.recipe u ∧
      frequencyNorm D.recipe u < 2 * (2:ℝ) ^ dyadIndex D u := by
    intro u hu
    have hu2 : (2:ℝ) ≤ frequencyNorm D.recipe u := (Finset.mem_filter.1 hu).2
    have hmem : u ∈ rawDyad D (dyadIndex D u) := rfl
    rw [rawDyad_eq, Set.mem_setOf_eq] at hmem
    obtain ⟨hlo, hhi⟩ := hmem
    refine ⟨?_, hlo, hhi⟩
    by_contra hk
    have h0 : dyadIndex D u = 0 := by omega
    rw [h0] at hhi
    norm_num at hhi
    linarith
  have hbd : ∀ u ∈ G1, ‖initialRowIntegral D u Z‖ ≤
      C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
        DedekindZetaZeroFree.Quantitative.Scales.zLine) * ((2:ℝ) ^ dyadIndex D u) ^ ((1:ℝ)/25 + 1/4000) := by
    intro u hu
    obtain ⟨hk1, hlo, hhi⟩ := hkey u hu
    have h2U : (2:ℝ) ≤ (2:ℝ) ^ dyadIndex D u := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ dyadIndex D u := pow_le_pow_right₀ (by norm_num) hk1
    have hne := (hsmall u (Finset.mem_filter.1 hu).1).1
    have := hdy u hne ((2:ℝ) ^ dyadIndex D u) h2U hlo hhi Z hZ
    exact this
  have hmaps : ∀ u ∈ G1, dyadIndex D u ∈ T := by
    intro u hu
    obtain ⟨hk1, hlo, _⟩ := hkey u hu
    have hq := (hsmall u (Finset.mem_filter.1 hu).1).2
    rw [hTdef, DyadicPowerSums.mem_dyadicRange_iff hκ1]
    exact le_trans hlo hq
  have hhigh : ∑ u ∈ G1, ‖initialRowIntegral D u Z‖ ≤
      C1 * K * C2 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
        DedekindZetaZeroFree.Quantitative.Scales.zLine + DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent * (1 + ((1:ℝ)/25 + 1/4000))) := by
    calc ∑ u ∈ G1, ‖initialRowIntegral D u Z‖
        ≤ ∑ u ∈ G1, C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine
            DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine) *
            ((2:ℝ) ^ dyadIndex D u) ^ ((1:ℝ)/25 + 1/4000) := Finset.sum_le_sum hbd
      _ = C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
            DedekindZetaZeroFree.Quantitative.Scales.zLine) * ∑ u ∈ G1, ((2:ℝ) ^ dyadIndex D u) ^ ((1:ℝ)/25 + 1/4000) := by
          rw [Finset.mul_sum]
      _ = C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
            DedekindZetaZeroFree.Quantitative.Scales.zLine) * ∑ j ∈ T, ∑ u ∈ G1 with dyadIndex D u = j,
              ((2:ℝ) ^ dyadIndex D u) ^ ((1:ℝ)/25 + 1/4000) := by
          rw [Finset.sum_fiberwise_of_maps_to hmaps]
      _ ≤ C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
            DedekindZetaZeroFree.Quantitative.Scales.zLine) * ∑ j ∈ T, K * ((2:ℝ) ^ j) ^ (1 + ((1:ℝ)/25 + 1/4000)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC1.le hZE.le)
          apply Finset.sum_le_sum
          intro j _
          have hfib : ∑ u ∈ G1 with dyadIndex D u = j,
              ((2:ℝ) ^ dyadIndex D u) ^ ((1:ℝ)/25 + 1/4000) =
              ((G1.filter (fun u => dyadIndex D u = j)).card : ℝ) * ((2:ℝ) ^ j) ^ ((1:ℝ)/25 + 1/4000) := by
            have hconst : ∀ u ∈ G1.filter (fun u => dyadIndex D u = j),
                ((2:ℝ) ^ dyadIndex D u) ^ ((1:ℝ)/25 + 1/4000) = ((2:ℝ) ^ j) ^ ((1:ℝ)/25 + 1/4000) :=
              fun u hu => by rw [(Finset.mem_filter.1 hu).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          rw [hfib]
          have hsub : ((G1.filter (fun u => dyadIndex D u = j) : Finset _) : Set (Frequency D.recipe))
              ⊆ rawDyad D j := by
            intro u hu
            exact (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
          have hnc := Set.ncard_le_ncard hsub (hKcount j).1
          rw [Set.ncard_coe_finset] at hnc
          have hnc' : ((G1.filter (fun u => dyadIndex D u = j)).card : ℝ) ≤
              (Set.ncard (rawDyad D j) : ℝ) := by exact_mod_cast hnc
          have hcard : ((G1.filter (fun u => dyadIndex D u = j)).card : ℝ) ≤ K * (2:ℝ) ^ j :=
            le_trans hnc' (hKcount j).2
          have hpos : 0 ≤ ((2:ℝ) ^ j) ^ ((1:ℝ)/25 + 1/4000) := by positivity
          calc _ ≤ (K * (2:ℝ) ^ j) * ((2:ℝ) ^ j) ^ ((1:ℝ)/25 + 1/4000) :=
                mul_le_mul_of_nonneg_right hcard hpos
            _ = K * ((2:ℝ) ^ j) ^ (1 + ((1:ℝ)/25 + 1/4000)) := by
                rw [Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ) ^ j) 1 ((1:ℝ)/25 + 1/4000), Real.rpow_one]; ring
      _ = C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
            DedekindZetaZeroFree.Quantitative.Scales.zLine) * (K * ∑ j ∈ T, ((2:ℝ) ^ j) ^ (1 + ((1:ℝ)/25 + 1/4000))) := by
          simp only [Finset.mul_sum]
      _ ≤ C1 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine DedekindZetaZeroFree.Quantitative.Scales.wLine
            DedekindZetaZeroFree.Quantitative.Scales.zLine) * (K * (C2 * (Z ^ DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent) ^
              (1 + ((1:ℝ)/25 + 1/4000)))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hsum (Z ^ DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent) hκ1) hK.le) (mul_nonneg hC1.le hZE.le)
      _ = C1 * K * C2 * Z ^ (DedekindZetaZeroFree.Quantitative.Scales.kernelExponent DedekindZetaZeroFree.Quantitative.Scales.rightLine
            DedekindZetaZeroFree.Quantitative.Scales.wLine DedekindZetaZeroFree.Quantitative.Scales.zLine +
            DedekindZetaZeroFree.Quantitative.Scales.smallCutoffExponent * (1 + ((1:ℝ)/25 + 1/4000))) := by
          rw [Real.rpow_add hZ0, ← Real.rpow_mul hZ0.le]; ring
  have hhigh' : ∑ u ∈ G1, ‖initialRowIntegral D u Z‖ ≤
      C1 * K * C2 * Z ^ ((717:ℝ)/2000) := by
    refine le_trans hhigh (mul_le_mul_of_nonneg_left ?_ (mul_pos (mul_pos hC1 hK) hC2).le)
    exact Real.rpow_le_rpow_of_exponent_le hZ1 hEnum
  rw [add_mul]
  linarith

theorem smallRows_norm_tsum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      Summable (fun u : smallSet D Z => ‖initialRowIntegral D u.1 Z‖) ∧
        ∑' u : smallSet D Z, ‖initialRowIntegral D u.1 Z‖ ≤ C * Z ^ ((717 : ℝ) / 2000) := by
  obtain ⟨C, hC, h⟩ := finset_norm_sum_le D
  refine ⟨C, hC, fun Z hZ => ?_⟩
  have hfin : (smallSet D Z).Finite := smallSet_finite D Z
  haveI : Finite (smallSet D Z) := hfin.to_subtype
  refine ⟨Summable.of_finite, ?_⟩
  refine Summable.tsum_le_of_sum_le Summable.of_finite (fun s => ?_)
  have key := h Z hZ (s.map (Function.Embedding.subtype _)) ?_
  · rwa [Finset.sum_map] at key
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2

end

end DedekindZetaZeroFree.Quantitative.RawSmallRowsSum31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.FixedLowContour
section






namespace DedekindZetaZeroFree.Quantitative.FixedLowRowContour

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def lowRowFactor (u : D.Row) (ξ w z : ℂ) : ℂ :=
  D.zetaSCont (6 * z) * D.Lpsi u w * EulerDomain.Hu D u ξ w z / D.Llam u ξ

def rowIntegral (Fu : D.Row → ℂ → ℂ → ℂ → ℂ) (u : D.Row) (x y v Z : ℝ) : ℂ :=
  comparisonVerticalIntegral x (fun ξ =>
    comparisonVerticalIntegral y (fun w =>
      comparisonVerticalIntegral v (fun z => kernelWith D Fu u ξ w z Z)))

theorem J_singleton (u : D.Row) (Z : ℝ) :
    J D {u} 4 4 2 Z = rowIntegral D (rowFactor D) u 4 4 2 Z := by
  classical
  simp [J, rowIntegral, wzIntegral, K]

theorem triple_eq_rowIntegral (u : D.Row) (x y v Z : ℝ) :
    LowRowKernelDefinitions.triple D u x y v Z = rowIntegral D (lowRowFactor D) u x y v Z := by
  unfold LowRowKernelDefinitions.triple LowRowKernelDefinitions.Iwz LowRowKernelDefinitions.Iz
    rowIntegral
  simp only [LowRowKernelDefinitions.K_eq_kernelWith]
  rfl

theorem fixedRow_initial_eq_all (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    J D {u} 4 4 2 Z =
      rowIntegral D (lowRowFactor D) u Scales.rightLine Scales.wLine Scales.zLine Z := by
  rw [J_singleton]
  have h := LowRowContourShifts.triple_shift D u hu Z (by linarith)
  rw [triple_eq_rowIntegral, triple_eq_rowIntegral] at h
  have e : rowIntegral D (rowFactor D) u 4 4 2 Z =
      LowRowKernelDefinitions.triple D u 4 4 2 Z := rfl
  rw [e, triple_eq_rowIntegral]
  exact h

theorem fixedRow_initial_eq_small (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 2 ≤ Z)
    (hq : D.q u < 2) :
    J D {u} 4 4 2 Z =
      rowIntegral D (lowRowFactor D) u Scales.rightLine Scales.wLine Scales.zLine Z :=
  fixedRow_initial_eq_all D u hu Z hZ

theorem Lpsi_line_fixed :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : D.Row, u.u ≠ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ s : ℂ, 1 < s.re → g s = D.Lpsi u s) →
        ∀ t : ℝ, ‖g (((3 / 25 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (2 + |t|) ^ A := by
  have hF : NumberField.IsTotallyComplex F :=
    primitive12_totallyComplex F D.recipe.A.zeta12 D.recipe.A.primitive_zeta12
  obtain ⟨A_F, hA0, hconv⟩ := convex_normalized F hF
  refine ⟨A_F, hA0, ?_⟩
  obtain ⟨C1, hC1, hnorm⟩ := hconv (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨Ce, hCe, heb⟩ :=
    EulerDeletion.euler_product_bound_with_S D (3 / 25) (by norm_num) 1 one_pos
  intro u hu
  obtain ⟨hnpP, -⟩ := RowNonprincipal.inducers_nonprincipal D u hu
  have hq1 : 1 ≤ D.q u := ActualRowCount.one_le_q D u
  have hq0 : 0 < D.q u := lt_of_lt_of_le one_pos hq1
  have hQpos : 0 < 1 + (Ideal.absNorm (D.inducers u).plus.conductor : ℝ) := by positivity
  refine ⟨Ce * D.q u ^ (1 : ℝ) * C1 *
    (1 + (Ideal.absNorm (D.inducers u).plus.conductor : ℝ)) ^ ((1 + 1 / 10 - 3 / 25 : ℝ) / 2) + 1,
    by positivity, ?_⟩
  intro g hg hgs t
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (((3 / 25 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := ⟨_, rfl⟩
  rw [← hs]
  have hsre : s.re = 3 / 25 := by rw [hs]; simp
  have hsim : s.im = t := by rw [hs]; simp
  have hg_eq := ConvexBridge.entire_eq_mask_mul D u hnpP hg hgs s (by rw [hsre]; norm_num)
  have hN_eq := nonprincipalHeckeEntireContinuation_eq F hF (D.inducers u).plus.conductor
      (D.inducers u).plus.conductor_ne_zero (D.inducers u).plus.character
      (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnpP) s (by rw [hsre]; norm_num)
  have hmask := (RowHeckeBridge.mask_norm_le D u (D.inducers u).plus (3 / 25) (by norm_num) s
      (by rw [hsre])).1
  have hprod := (heb u hq1).1
  have hNb := hnorm (D.inducers u).plus.conductor (D.inducers u).plus.conductor_ne_zero
      (D.inducers u).plus.character (D.inducers u).plus.primitive hnpP
      (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnpP) s (by rw [hsre]; norm_num)
      (by rw [hsre]; norm_num)
  rw [hsre, hsim] at hNb
  have hnorm_eq : ‖g s‖ = ‖Detector.finiteEulerDeletionMask F (RowHeckeBridge.deletionSet D u)
        (fun v => (D.inducers u).plus.character v.asIdeal) s‖ *
        ‖nonprincipalHeckeEntireContinuation F (D.inducers u).plus.conductor
          (D.inducers u).plus.character
          (RowHeckeBridge.hecke D.recipe.A (D.inducers u).plus hnpP) s‖ := by
    exact (congrArg norm hg_eq).trans ((norm_mul _ _).trans
        (congrArg (fun x => _ * ‖x‖) hN_eq.symm))
  rw [hnorm_eq]
  have hY : (0 : ℝ) ≤ (2 + |t|) ^ A_F := by positivity
  have hm2 := hmask.trans hprod
  have hQ0 : 0 ≤ (1 + (Ideal.absNorm (D.inducers u).plus.conductor : ℝ)) ^
      ((1 + 1 / 10 - 3 / 25 : ℝ) / 2) := by positivity
  have hbig : 0 ≤ Ce * D.q u ^ (1 : ℝ) * C1 *
      (1 + (Ideal.absNorm (D.inducers u).plus.conductor : ℝ)) ^ ((1 + 1 / 10 - 3 / 25 : ℝ) / 2) *
        (2 + |t|) ^ A_F := by positivity
  calc _ ≤ (Ce * D.q u ^ (1 : ℝ)) * (C1 *
        (1 + (Ideal.absNorm (D.inducers u).plus.conductor : ℝ)) ^ ((1 + 1 / 10 - 3 / 25 : ℝ) / 2) *
          (2 + |t|) ^ A_F) :=
        mul_le_mul hm2 hNb (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [hY, hbig]

theorem rowFactor_right_fixed :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : D.Row, u.u ≠ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ ξ w z : ℂ, ξ.re = Scales.rightLine → w.re = Scales.wLine → z.re = Scales.zLine →
        ‖rowFactor D u ξ w z‖ ≤ C * (2 + |w.im|) ^ A := by
  obtain ⟨A, hA, hL⟩ := Lpsi_line_fixed D
  obtain ⟨C1, hC1, h1⟩ := RowKernelGrowth.zetaSCont_line_bound D
  obtain ⟨C3, hC3, h3⟩ := RowKernelGrowth.Hu_box_bound D 1 one_pos
  have hx1 : (1 : ℝ) < Scales.rightLine := by rw [Scales.rightLine_eq]; norm_num
  obtain ⟨C4, hC4, h4⟩ := RightHeckeBounds.Llam_inv_norm_le_right D Scales.rightLine hx1
  refine ⟨A, hA, fun u hu => ?_⟩
  obtain ⟨C2, hC2, h2⟩ := hL u hu
  have hq0 : 0 < D.q u := lt_of_lt_of_le one_pos (ActualRowCount.one_le_q D u)
  obtain ⟨g, hg, hgeq⟩ := RowsGoodCentral.entireNumerator_of_ne_one D u hu
  refine ⟨C1 * C2 * C4 * (C3 * D.q u ^ (1 : ℝ)), by positivity, ?_⟩
  intro ξ w z hξ hw hz
  have hy : Scales.wLine = 3 / 25 := by unfold Scales.wLine; norm_num
  have hw0 : 0 < w.re := by rw [hw, hy]; norm_num
  have e : D.Lpsi u w = g w :=
    (RowAnalyticContinuation.entire_eq_Lpsi D u hu hg hgeq w hw0).symm
  have hwe : w = ((Scales.wLine : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hw]
  have key := h2 g hg hgeq w.im
  have hLb : ‖D.Lpsi u w‖ ≤ C2 * (2 + |w.im|) ^ A := by
    calc ‖D.Lpsi u w‖ = ‖g (((Scales.wLine : ℝ) : ℂ) + (w.im : ℂ) * Complex.I)‖ := by
          rw [e, ← hwe]
      _ ≤ C2 * (2 + |w.im|) ^ A := by rw [hy]; exact key
  have hz' : ‖D.zetaSCont (6 * z)‖ ≤ C1 := h1 z hz
  have hinv : ‖(D.Llam u ξ)⁻¹‖ ≤ C4 := h4 u ξ (by rw [hξ])
  have hHu : ‖EulerDomain.Hu D u ξ w z‖ ≤ C3 * D.q u ^ (1 : ℝ) := by
    refine h3 u ξ w z ?_ (by rw [hw]) (by rw [hz])
    rw [hξ, Scales.rightLine_eq]
    unfold Scales.goodLine
    norm_num
  have e2 : ‖rowFactor D u ξ w z‖ =
      ‖D.zetaSCont (6 * z)‖ * ‖D.Lpsi u w‖ * ‖(D.Llam u ξ)⁻¹‖ * ‖EulerDomain.Hu D u ξ w z‖ := by
    unfold rowFactor
    simp only [div_eq_mul_inv, norm_mul]
  rw [e2]
  have hY : 0 ≤ (2 + |w.im|) ^ A := by positivity
  calc _ ≤ C1 * (C2 * (2 + |w.im|) ^ A) * C4 * (C3 * D.q u ^ (1 : ℝ)) := by gcongr
    _ = _ := by ring

private theorem weight_dom' (D : FixedData S η) (ξ : ℂ) (v y : ℝ) (Cc A : ℝ) (hCc : 0 ≤ Cc)
    (hA' : 0 ≤ A) (p : ℝ × ℝ) (x : ℝ)
    (hx : x ≤ Cc * (WeightConvolution.weightModulus D ξ v y p * (2 + |p.2|) ^ A)) :
    x ≤ Cc * WeightConvolution.weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ A := by
  have hW : 0 ≤ WeightConvolution.weightModulus D ξ v y p := by
    unfold WeightConvolution.weightModulus
    exact norm_nonneg _
  have h0 := abs_nonneg p.1
  have h0' := abs_nonneg p.2
  have h0'' := abs_nonneg ξ.im
  have h2 : (2 + |p.2|) ^ A ≤ (2 + |p.1| + |p.2| + |ξ.im|) ^ A :=
    Real.rpow_le_rpow (by linarith) (by linarith) hA'
  calc x ≤ Cc * (WeightConvolution.weightModulus D ξ v y p * (2 + |p.2|) ^ A) := hx
    _ ≤ Cc * (WeightConvolution.weightModulus D ξ v y p *
          (2 + |p.1| + |p.2| + |ξ.im|) ^ A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hW) hCc
    _ = _ := by ring

theorem K_maj_fixed (u : D.Row) (hq0 : 0 < D.q u) (A CR : ℝ)
    (hR' : ∀ ξ w z : ℂ, ξ.re = Scales.rightLine → w.re = Scales.wLine → z.re = Scales.zLine →
        ‖rowFactor D u ξ w z‖ ≤ CR * (2 + |w.im|) ^ A)
    (ξ : ℂ) (hre : ξ.re = Scales.rightLine) (Z : ℝ) (hZ : 0 < Z) (p : ℝ × ℝ) :
    ‖K D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
      (CR * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * D.q u ^ (-Scales.zLine)) *
        (WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (2 + |p.2|) ^ A) := by
  have hw : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).re = Scales.wLine := by simp
  have hz : (((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I).re = Scales.zLine := by simp
  have him2 : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).im = p.2 := by simp
  have hRp := hR' ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
    ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) hre hw hz
  rw [him2] at hRp
  have hW : 0 ≤ WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p := by
    unfold WeightConvolution.weightModulus
    exact norm_nonneg _
  have hZp : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := Real.rpow_nonneg hZ.le _
  have hqz : 0 ≤ D.q u ^ (-Scales.zLine) := (Real.rpow_pos_of_pos hq0 _).le
  have hn := RowKernelGrowth.K_norm_eq D u hq0 ξ Scales.zLine Scales.wLine p Z hZ
  rw [hre] at hn
  have hEq : Scales.xExponent / 2 + Scales.rightLine - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1) =
      Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine := by unfold Scales.kernelExponent; ring
  rw [hEq] at hn
  rw [hn]
  calc _ ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * D.q u ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (CR * (2 + |p.2|) ^ A) :=
        mul_le_mul_of_nonneg_left hRp (mul_nonneg (mul_nonneg hZp hqz) hW)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in

theorem wz_decay_fixed (B : ℝ) (hB : 0 < B) (u : D.Row) (hu : u.u ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t Z : ℝ), 0 < Z →
      ‖wzIntegral D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
        C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * (1 + |t|) ^ (-B) := by
  obtain ⟨A, hA, hR⟩ := rowFactor_right_fixed D
  have hz0 : 0 < Scales.zLine := by unfold Scales.zLine; norm_num
  obtain ⟨Cw, hCw0, hCw⟩ := KernelWeightIntegration.nested_integral_bound D Scales.zLine Scales.zLine
    Scales.wLine Scales.wLine Scales.rightLine Scales.rightLine hz0 le_rfl le_rfl le_rfl B A hB hA
  obtain ⟨CR, hCR, hR'⟩ := hR u hu
  have hq0 : 0 < D.q u := lt_of_lt_of_le one_pos (ActualRowCount.one_le_q D u)
  have hqz : 0 < D.q u ^ (-Scales.zLine) := Real.rpow_pos_of_pos hq0 _
  have hx1 : (1 : ℝ) < Scales.rightLine := by rw [Scales.rightLine_eq]; norm_num
  refine ⟨CR * D.q u ^ (-Scales.zLine) * Cw * ((2 * Real.pi)⁻¹) ^ 2 + 1, by positivity, ?_⟩
  intro t Z hZ
  generalize hξ0 : (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * Complex.I) = ξ0
  have hre : ξ0.re = Scales.rightLine := by rw [← hξ0]; simp
  have him : ξ0.im = t := by rw [← hξ0]; simp
  have hne : D.Llam u ξ0 ≠ 0 :=
    RightHeckeBounds.Llam_ne_zero_of_one_lt D u ξ0 (by rw [hre]; exact hx1)
  have hxg : Scales.goodLine - EulerDomain.pad ≤
      ξ0.re := by
    rw [hre, Scales.rightLine_eq]
    unfold Scales.goodLine EulerDomain.pad
    norm_num
  have hc0 := RowAnalyticContinuation.K_continuous_heights D u hu hq0 Z hZ ξ0 hxg hne
  have hc1 := hc0.comp (continuous_swap (X := ℝ) (Y := ℝ))
  have hcont : Continuous (fun p : ℝ × ℝ => K D u ξ0
      ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I) ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z) := hc1
  have hZp : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := Real.rpow_nonneg hZ.le _
  have hCc : 0 ≤ CR * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * D.q u ^ (-Scales.zLine) := by
    positivity
  have hmaj : ∀ p : ℝ × ℝ, ‖K D u ξ0
      ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I) ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
      (CR * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * D.q u ^ (-Scales.zLine)) *
        (WeightConvolution.weightModulus D ξ0
          Scales.zLine Scales.wLine p * (2 + |p.2|) ^ A) :=
    fun p => K_maj_fixed D u hq0 A CR hR' ξ0 hre Z hZ p
  have hle := (hCw ξ0 hre.ge hre.le Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl _ hCc
    (fun w z => K D u ξ0 w z Z)
    hcont.aestronglyMeasurable
    (fun p => weight_dom' D ξ0 Scales.zLine Scales.wLine _ A hCc hA p _ (hmaj p))).2.2.2
  rw [him] at hle
  have hP : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * (1 + |t|) ^ (-B) := by positivity
  calc ‖wzIntegral D u ξ0 Scales.wLine Scales.zLine Z‖
      ≤ ((2 * Real.pi)⁻¹) ^ 2 * ((CR * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
          D.q u ^ (-Scales.zLine)) * Cw * (1 + |t|) ^ (-B)) := hle
    _ = (CR * D.q u ^ (-Scales.zLine) * Cw * ((2 * Real.pi)⁻¹) ^ 2) *
          (Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * (1 + |t|) ^ (-B)) := by ring
    _ ≤ (CR * D.q u ^ (-Scales.zLine) * Cw * ((2 * Real.pi)⁻¹) ^ 2 + 1) *
          (Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * (1 + |t|) ^ (-B)) :=
        mul_le_mul_of_nonneg_right (by linarith) hP
    _ = _ := by ring

theorem vertical_norm_le' (G : ℂ → ℂ) (x A B : ℝ) (hB : 1 < B)
    (h : ∀ t : ℝ, ‖G ((x : ℂ) + (t : ℂ) * Complex.I)‖ ≤ A * (1 + |t|) ^ (-B)) :
    ‖comparisonVerticalIntegral x G‖ ≤
      (2 * Real.pi)⁻¹ * (A * ∫ t : ℝ, (1 + |t|) ^ (-B)) := by
  have hI : Integrable (fun t : ℝ => (1 + |t|) ^ (-B)) volume :=
    KernelWeightIntegration.one_add_abs_rpow_integrable B hB
  have hpi : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  unfold comparisonVerticalIntegral
  have h2 : ((2 * (Real.pi : ℂ))⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi]
  apply mul_le_mul_of_nonneg_left _ hpi
  calc ‖∫ t : ℝ, G ((x : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∫ t : ℝ, ‖G ((x : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, A * (1 + |t|) ^ (-B) := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun t => norm_nonneg _) (hI.const_mul A)
          (Filter.Eventually.of_forall fun t => h t)
    _ = A * ∫ t : ℝ, (1 + |t|) ^ (-B) := integral_const_mul _ _

theorem fixedRow_low_bound_all (u : D.Row) (hu : u.u ≠ 1) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖rowIntegral D (lowRowFactor D) u Scales.rightLine Scales.wLine Scales.zLine Z‖ ≤
        Cu * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := by
  obtain ⟨C, hC, h⟩ := wz_decay_fixed D 2 (by norm_num) u hu
  have hI0 : 0 ≤ ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) :=
    integral_nonneg (fun t => Real.rpow_nonneg (by positivity) _)
  refine ⟨(2 * Real.pi)⁻¹ * (C * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))) + 1, by positivity, ?_⟩
  intro Z hZ
  have hZ0 : 0 < Z := by linarith
  have hZp : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := Real.rpow_nonneg hZ0.le _
  have e : rowIntegral D (lowRowFactor D) u Scales.rightLine Scales.wLine Scales.zLine Z =
      comparisonVerticalIntegral Scales.rightLine (fun ξ => wzIntegral D u ξ Scales.wLine Scales.zLine Z) :=
    (triple_eq_rowIntegral D u _ _ _ Z).symm.trans
      (LowRowKernelDefinitions.triple_eq_J D u _ _ _ Z)
  rw [e]
  have hv := vertical_norm_le' (fun ξ => wzIntegral D u ξ Scales.wLine Scales.zLine Z) Scales.rightLine
    (C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine)) 2 (by norm_num)
    (fun t => h t Z hZ0)
  have hpi : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hnn : 0 ≤ (2 * Real.pi)⁻¹ * (C * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))) := by positivity
  calc _ ≤ (2 * Real.pi)⁻¹ * (C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
        ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))) := hv
    _ = ((2 * Real.pi)⁻¹ * (C * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)))) *
        Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := by ring
    _ ≤ _ := by nlinarith [hZp, hnn]

theorem fixedRow_low_bound_small (u : D.Row) (hu : u.u ≠ 1) (hq : D.q u < 2) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖rowIntegral D (lowRowFactor D) u Scales.rightLine Scales.wLine Scales.zLine Z‖ ≤
        Cu * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) :=
  fixedRow_low_bound_all D u hu

theorem fixedRow_initial_eq (u : D.Row) (hu : u.u ≠ 1) (Z : ℝ) (hZ : 2 ≤ Z) :
    J D {u} 4 4 2 Z =
      rowIntegral D (lowRowFactor D) u Scales.rightLine Scales.wLine Scales.zLine Z :=
  fixedRow_initial_eq_all D u hu Z hZ

theorem fixedRow_low_bound (u : D.Row) (hu : u.u ≠ 1) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖rowIntegral D (lowRowFactor D) u Scales.rightLine Scales.wLine Scales.zLine Z‖ ≤
        Cu * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) :=
  fixedRow_low_bound_all D u hu

theorem fixedRow_initial_bound (u : D.Row) (hu : u.u ≠ 1) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖J D {u} 4 4 2 Z‖ ≤ Cu * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) := by
  obtain ⟨Cu, hC, h⟩ := fixedRow_low_bound D u hu
  exact ⟨Cu, hC, fun Z hZ => by rw [fixedRow_initial_eq D u hu Z hZ]; exact h Z hZ⟩

end

end DedekindZetaZeroFree.Quantitative.FixedLowRowContour

end
