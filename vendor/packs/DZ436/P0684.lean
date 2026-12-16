-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0683
public import DZ436.P0680
public import DZ436.P0678
public import DZ436.P0673
public import DZ436.P0645
public import DZ436.P0679

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.GoodNestedIntegrals
section







namespace DedekindZetaZeroFree.Quantitative.RawGoodNestedControls31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory Set Filter Complex
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

def NestedIntegrable (u : Frequency D.recipe) (ξ : ℂ) (Z : ℝ) : Prop :=
  Integrable (fun p : ℝ × ℝ => rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * I)
      ((Scales.zLine : ℂ) + (p.1 : ℂ) * I) Z) ∧
    (∀ t : ℝ, Integrable (fun s : ℝ => rawKernel D u ξ ((Scales.wLine : ℂ) + (t : ℂ) * I)
      ((Scales.zLine : ℂ) + (s : ℂ) * I) Z)) ∧
    Integrable (fun t : ℝ => Iz D u ξ ((Scales.wLine : ℂ) + (t : ℂ) * I) Scales.zLine Z)

def goodNbhd (u : Frequency D.recipe) : Set ℂ :=
  {ξ : ℂ | Scales.goodLine - EulerDomain.pad / 2 < ξ.re ∧ ξ.re < Scales.rightLine + EulerDomain.pad / 2 ∧
    (pkg D).minus u ξ ≠ 0}

theorem goodNbhd_isOpen (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe) :
    IsOpen (goodNbhd D u) := by
  have hxg : (0 : ℝ) < Scales.goodLine - EulerDomain.pad / 2 := by
    unfold Scales.goodLine EulerDomain.pad; norm_num
  rw [isOpen_iff_mem_nhds]
  intro ξ hξ
  obtain ⟨h1, h2, h3⟩ := hξ
  have hcont : ContinuousAt ((pkg D).minus u) ξ :=
    (DedekindZetaZeroFree.Quantitative.RawKernelRegularity31.minus_differentiableAt D u hu ξ
      (by linarith)).continuousAt
  have hne : ∀ᶠ z in nhds ξ, (pkg D).minus u z ≠ 0 := hcont.eventually_ne h3
  have e1 : ∀ᶠ z in nhds ξ, Scales.goodLine - EulerDomain.pad / 2 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1
  have e2 : ∀ᶠ z in nhds ξ, z.re < Scales.rightLine + EulerDomain.pad / 2 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds h2
  have e3 : ∀ᶠ z in nhds ξ, (0 : ℝ) < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0 : ℝ) < ξ.re by linarith)
  filter_upwards [e1, e2, e3, hne] with z hz1 hz2 hz3 hz4
  exact ⟨hz1, hz2, hz4⟩

private theorem z₀_pos : (0 : ℝ) < Scales.zLine := by unfold Scales.zLine; norm_num

private theorem x_g_le_x₁ : Scales.goodLine ≤ Scales.rightLine := by
  rw [Scales.rightLine_eq]; unfold Scales.goodLine; norm_num

private theorem pad_nn : (0 : ℝ) ≤ EulerDomain.pad := by unfold EulerDomain.pad; norm_num

private theorem freqNorm_pos (u : Frequency D.recipe) : 0 < frequencyNorm D.recipe u := by
  rw [← FixedData.rawFrequency_norm D u]
  exact_mod_cast D.recipe.A.exteriorNorm_pos _

private theorem zpow_bound (Z : ℝ) (hZ : 0 < Z) (c x x₀ : ℝ) (hx : |x - x₀| ≤ 1) :
    Z ^ (c + x) ≤ Real.exp (|Real.log Z| * (|c| + |x₀| + 1)) := by
  rw [Real.rpow_def_of_pos hZ]
  apply Real.exp_le_exp.2
  calc Real.log Z * (c + x) ≤ |Real.log Z * (c + x)| := le_abs_self _
    _ = |Real.log Z| * |c + x| := abs_mul _ _
    _ ≤ |Real.log Z| * (|c| + |x₀| + 1) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have h1 := abs_add_le c x
        have h2 := abs_sub_abs_le_abs_sub x x₀
        linarith

private theorem final_ineq (c C Cw P Q T x : ℝ) (hc : 0 ≤ c) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hT : 0 ≤ T) (hx : x ≤ c * (C * P * Q * Cw * T)) : x ≤ (C * Cw * c + 1) * P * Q * T := by
  have h0 : 0 ≤ P * Q * T := by positivity
  nlinarith

private theorem weight_dom (ξ : ℂ) (v y : ℝ) (Cc A A' : ℝ) (hCc : 0 ≤ Cc) (hA : A ≤ A')
    (hA' : 0 ≤ A') (p : ℝ × ℝ) (x : ℝ)
    (hx : x ≤ Cc * (WeightConvolution.weightModulus D ξ v y p * (2 + |p.2|) ^ A)) :
    x ≤ Cc * WeightConvolution.weightModulus D ξ v y p * (2 + |p.1| + |p.2| + |ξ.im|) ^ A' := by
  have hW : 0 ≤ WeightConvolution.weightModulus D ξ v y p := by
    unfold WeightConvolution.weightModulus
    exact norm_nonneg _
  have h0 := abs_nonneg p.1
  have h0' := abs_nonneg p.2
  have h0'' := abs_nonneg ξ.im
  have h1 : (2 + |p.2|) ^ A ≤ (2 + |p.2|) ^ A' :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hA
  have h2 : (2 + |p.2|) ^ A' ≤ (2 + |p.1| + |p.2| + |ξ.im|) ^ A' :=
    Real.rpow_le_rpow (by linarith) (by linarith) hA'
  calc x ≤ Cc * (WeightConvolution.weightModulus D ξ v y p * (2 + |p.2|) ^ A) := hx
    _ ≤ Cc * (WeightConvolution.weightModulus D ξ v y p *
          (2 + |p.1| + |p.2| + |ξ.im|) ^ A') :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans h2) hW) hCc
    _ = _ := by ring

private theorem rawKernel_norm_eq (u : Frequency D.recipe) (hq : 0 < frequencyNorm D.recipe u)
    (ξ : ℂ) (v y : ℝ) (p : ℝ × ℝ) (Z : ℝ) (hZ : 0 < Z) :
    ‖rawKernel D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
        ((v : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ =
      Z ^ (Scales.kernelExponent ξ.re y v) * frequencyNorm D.recipe u ^ (-v) *
        WeightConvolution.weightModulus D ξ v y p *
        ‖rawFactor D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I)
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

private theorem rawKernel_cont (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hx : Scales.goodLine - EulerDomain.pad ≤ ξ.re)
    (hξ : (pkg D).minus u ξ ≠ 0) :
    Continuous (fun p : ℝ × ℝ => rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * I)
      ((Scales.zLine : ℂ) + (p.1 : ℂ) * I) Z) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hcont : Continuous (fun q : ℝ × ℝ => ((ξ, (Scales.wLine : ℂ) + (q.2 : ℂ) * I,
      (Scales.zLine : ℂ) + (q.1 : ℂ) * I) : ℂ × ℂ × ℂ)) := by fun_prop
  have hw : (((Scales.wLine : ℝ) : ℂ) + (q.2 : ℂ) * I).re = Scales.wLine := by simp
  have hz : (((Scales.zLine : ℝ) : ℂ) + (q.1 : ℂ) * I).re = Scales.zLine := by simp
  have hmem := RowAnalyticContinuation.mem_OmegaStar_of_re ξ
    (((Scales.wLine : ℝ) : ℂ) + (q.2 : ℂ) * I) (((Scales.zLine : ℝ) : ℂ) + (q.1 : ℂ) * I) hx hw hz
  have hz6 : (1 : ℝ) / 6 < (((Scales.zLine : ℝ) : ℂ) + (q.1 : ℂ) * I).re := by
    rw [hz]; unfold Scales.zLine; norm_num
  have hd := DedekindZetaZeroFree.Quantitative.RawKernelRegularity31.rawKernel_differentiableAt D u hu Z hZ
    (ξ, ((Scales.wLine : ℝ) : ℂ) + (q.2 : ℂ) * I, ((Scales.zLine : ℝ) : ℂ) + (q.1 : ℂ) * I)
    hmem hz6 hξ
  exact ContinuousAt.comp
    (f := fun q : ℝ × ℝ => ((ξ, (Scales.wLine : ℂ) + (q.2 : ℂ) * I,
      (Scales.zLine : ℂ) + (q.1 : ℂ) * I) : ℂ × ℂ × ℂ)) (x := q) hd.continuousAt
    hcont.continuousAt

private theorem nested_of_bound (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hxg : Scales.goodLine ≤ ξ.re) (hx1 : ξ.re ≤ Scales.rightLine)
    (hne : (pkg D).minus u ξ ≠ 0) (Cf : ℝ) (hCf : 0 ≤ Cf) (A : ℝ) (hA : 0 ≤ A)
    (hbd : ∀ p : ℝ × ℝ, ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * I) Z‖ ≤
      Cf * (WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (2 + |p.2|) ^ A)) :
    NestedIntegrable D u ξ Z := by
  have hcont := rawKernel_cont D u hu Z hZ ξ (by linarith [pad_nn]) hne
  have hbd' : ∀ p : ℝ × ℝ, ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * I) Z‖ ≤
      Cf * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
        (2 + |p.1| + |p.2| + |ξ.im|) ^ A :=
    fun p => weight_dom D ξ Scales.zLine Scales.wLine Cf A A hCf le_rfl hA p _ (hbd p)
  obtain ⟨Cw, -, hCw⟩ := KernelWeightIntegration.nested_integral_bound D Scales.zLine Scales.zLine
    Scales.wLine Scales.wLine Scales.goodLine Scales.rightLine z₀_pos le_rfl le_rfl x_g_le_x₁ 2 A (by norm_num) hA
  have hH := hCw ξ hxg hx1 Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl Cf hCf
    (fun w z => rawKernel D u ξ w z Z) hcont.aestronglyMeasurable hbd'
  refine ⟨hH.1, fun t => ?_, hH.2.2.1⟩
  exact KernelWeightIntegration.section_integrable D Scales.zLine Scales.zLine Scales.wLine Scales.wLine
    Scales.goodLine Scales.rightLine z₀_pos le_rfl le_rfl x_g_le_x₁ A hA ξ hxg hx1 Scales.zLine Scales.wLine
    le_rfl le_rfl le_rfl le_rfl Cf _ hcont hbd' t

private theorem exists_Cw (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (u : Frequency D.recipe), u ≠ principalFrequency D.recipe →
      ∀ (Z : ℝ), 0 < Z → ∀ ξ : ℂ, Scales.goodLine ≤ ξ.re → ξ.re ≤ Scales.rightLine →
      (pkg D).minus u ξ ≠ 0 → ∀ Cf : ℝ, 0 ≤ Cf →
      (∀ p : ℝ × ℝ, ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * I) Z‖ ≤
        Cf * (WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (2 + |p.2|) ^ A)) →
      ‖Iwz D u ξ Scales.wLine Scales.zLine Z‖ ≤
        ((2 * Real.pi)⁻¹) ^ 2 * (Cf * Cw * (1 + |ξ.im|) ^ (-B)) := by
  obtain ⟨Cw, hCw0, hCw⟩ := KernelWeightIntegration.nested_integral_bound D Scales.zLine Scales.zLine
    Scales.wLine Scales.wLine Scales.goodLine Scales.rightLine z₀_pos le_rfl le_rfl x_g_le_x₁ B A hB hA
  refine ⟨Cw, hCw0, fun u hu Z hZ ξ hxg hx1 hne Cf hCf hbd => ?_⟩
  have hcont := rawKernel_cont D u hu Z hZ ξ (by linarith [pad_nn]) hne
  have hbd' : ∀ p : ℝ × ℝ, ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * I) Z‖ ≤
      Cf * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
        (2 + |p.1| + |p.2| + |ξ.im|) ^ A :=
    fun p => weight_dom D ξ Scales.zLine Scales.wLine Cf A A hCf le_rfl hA p _ (hbd p)
  exact (hCw ξ hxg hx1 Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl Cf hCf
    (fun w z => rawKernel D u ξ w z Z) hcont.aestronglyMeasurable hbd').2.2.2

private theorem plus_line_bound (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ w : ℂ, w.re = Scales.wLine →
      ‖(pkg D).plus u w‖ ≤ C * (2 + |w.im|) ^ A := by
  have hq0 := freqNorm_pos D u
  obtain ⟨Ap, Cp, hAp, hCp, hP⟩ := RawPrimitiveGrowth31.primPlus_fixed_strip D u hu
  obtain ⟨gp, hgp, hgpeq⟩ := RowHeckeBridge.hecke_exists_entire D.recipe.A
    (FixedData.primPlus D u) ((pkg D).nonprincipal u hu).1
  obtain ⟨Cm, hCm, hmask⟩ := RawDeletionMask31.plus_mask_subpower D Scales.wLine 1
    (by unfold Scales.wLine; norm_num) one_pos
  refine ⟨Cp * (Cm * frequencyNorm D.recipe u ^ (1 : ℝ)), Ap, by positivity, hAp, fun w hw => ?_⟩
  have hw0 : 0 < w.re := by rw [hw]; unfold Scales.wLine; norm_num
  rw [RawHeckeIdentification31.plus_eq_hecke_mul_mask D u hu w hw0, norm_mul, ← hgpeq w hw0]
  have h1 : ‖gp w‖ ≤ Cp * (2 + |w.im|) ^ Ap :=
    hP gp hgp (fun s hs => (hgpeq s (by linarith)).trans
      (RowHeckeBridge.hecke_eq_idealLSeries _ _ _ s hs)) w
      (by rw [hw]; unfold Scales.wLine; norm_num)
  have h2 := (hmask u w hw.ge).2.1
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

private theorem local_majorant (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ₀ : ℂ) (h₀ : ξ₀ ∈ goodNbhd D u) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball ξ₀ r ⊆ goodNbhd D u ∧ ∃ C k : ℝ, 0 ≤ C ∧ 0 ≤ k ∧
      ∀ ξ ∈ Metric.ball ξ₀ r, ∀ p : ℝ × ℝ,
        ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * I)
            ((Scales.zLine : ℂ) + (p.1 : ℂ) * I) Z‖ ≤
          C * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
            (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by
  have hq0 := freqNorm_pos D u
  have hxg0 : (0 : ℝ) < Scales.goodLine - EulerDomain.pad / 2 := by
    unfold Scales.goodLine EulerDomain.pad; norm_num
  obtain ⟨r0, hr0, hball0⟩ := Metric.isOpen_iff.1 (goodNbhd_isOpen D u hu) ξ₀ h₀
  obtain ⟨hξ1, hξ2, hξ3⟩ := h₀
  have hc : ContinuousAt ((pkg D).minus u) ξ₀ :=
    (DedekindZetaZeroFree.Quantitative.RawKernelRegularity31.minus_differentiableAt D u hu ξ₀
      (by linarith)).continuousAt
  have hnorm : 0 < ‖(pkg D).minus u ξ₀‖ := norm_pos_iff.2 hξ3
  obtain ⟨r1, hr1, hball1⟩ : ∃ r1 : ℝ, 0 < r1 ∧ ∀ ξ : ℂ, dist ξ ξ₀ < r1 →
      ‖(pkg D).minus u ξ₀‖ / 2 < ‖(pkg D).minus u ξ‖ := by
    have := hc.norm.eventually
      (lt_mem_nhds (show ‖(pkg D).minus u ξ₀‖ / 2 < ‖(pkg D).minus u ξ₀‖ by linarith))
    obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨e, he, fun ξ hξ => h hξ⟩
  obtain ⟨C1, hC1, h1⟩ := RawRightHecke31.recipe_L_right D (2 / 5) (by norm_num)
  obtain ⟨Cp, Ap, hCp, hAp, hplus⟩ := plus_line_bound D u hu
  obtain ⟨C3, hC3, h3⟩ := RawEulerProduct31.correctionProduct_subpower_paddedBoxes D 1 one_pos
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = Scales.kernelExponent 0 Scales.wLine Scales.zLine := ⟨_, rfl⟩
  obtain ⟨Zbd, hZbd⟩ : ∃ Zbd : ℝ,
      Zbd = Real.exp (|Real.log Z| * (|c0| + |ξ₀.re| + 1)) := ⟨_, rfl⟩
  obtain ⟨Cinv, hCinv⟩ : ∃ Cinv : ℝ, Cinv = (‖(pkg D).minus u ξ₀‖ / 2)⁻¹ := ⟨_, rfl⟩
  have hCinv0 : 0 < Cinv := by rw [hCinv]; exact inv_pos.2 (by linarith)
  have hZbd0 : 0 < Zbd := by rw [hZbd]; exact Real.exp_pos _
  have hrr0 : min (min r0 r1) 1 ≤ r0 := (min_le_left _ _).trans (min_le_left _ _)
  have hrr1 : min (min r0 r1) 1 ≤ r1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrr2 : min (min r0 r1) 1 ≤ 1 := min_le_right _ _
  refine ⟨min (min r0 r1) 1, lt_min (lt_min hr0 hr1) one_pos,
    fun ξ hξ => hball0 (Metric.ball_subset_ball hrr0 hξ),
    Zbd * frequencyNorm D.recipe u ^ (-Scales.zLine) *
      (C1 * Cp * (C3 * frequencyNorm D.recipe u ^ (1 : ℝ)) * Cinv), Ap, by positivity, hAp, ?_⟩
  intro ξ hξ p
  have hd : dist ξ ξ₀ < min (min r0 r1) 1 := hξ
  have hd1 : dist ξ ξ₀ < r1 := hd.trans_le hrr1
  have hd2 : dist ξ ξ₀ < 1 := hd.trans_le hrr2
  have hξG : ξ ∈ goodNbhd D u := hball0 (Metric.ball_subset_ball hrr0 hξ)
  have hxg : Scales.goodLine - EulerDomain.pad ≤ ξ.re := by
    have := hξG.1
    linarith [pad_nn]
  have hre : |ξ.re - ξ₀.re| ≤ dist ξ ξ₀ := by
    rw [dist_eq_norm]
    have := Complex.abs_re_le_norm (ξ - ξ₀)
    rwa [Complex.sub_re] at this
  have hLξ : ‖((pkg D).minus u ξ)⁻¹‖ ≤ Cinv := by
    rw [norm_inv, hCinv]
    exact inv_anti₀ (by linarith) (hball1 ξ hd1).le
  have hRb : ∀ w z : ℂ, w.re = Scales.wLine → z.re = Scales.zLine →
      ‖rawFactor D u ξ w z‖ ≤
        C1 * (Cp * (2 + |w.im|) ^ Ap) * (C3 * frequencyNorm D.recipe u ^ (1 : ℝ)) * Cinv := by
    intro w z hw hz
    have hz1 : ‖D.recipe.L (6 * z)‖ ≤ C1 :=
      (h1 z (by rw [hz]; unfold Scales.zLine; norm_num)).2.1
    have hmem : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.paddedBoxes := by
      refine Or.inl (Or.inl ?_)
      refine ⟨hxg, ?_, ?_⟩
      · show 3 / 25 - EulerDomain.pad ≤ w.re
        rw [hw]; unfold Scales.wLine EulerDomain.pad; norm_num
      · show 2 / 5 - EulerDomain.pad ≤ z.re
        rw [hz]; unfold Scales.zLine EulerDomain.pad; norm_num
    have hcorr : ‖AllRowEuler.InitialSeparation.correctionProduct D.context
        (FixedData.rawFrequency D u) ξ w z‖ ≤ C3 * frequencyNorm D.recipe u ^ (1 : ℝ) := by
      have := (h3 (FixedData.rawFrequency D u) _ hmem).2
      rw [FixedData.rawFrequency_norm D u] at this
      exact this
    have e : ‖rawFactor D u ξ w z‖ = ‖D.recipe.L (6 * z)‖ * ‖(pkg D).plus u w‖ *
        ‖AllRowEuler.InitialSeparation.correctionProduct D.context
          (FixedData.rawFrequency D u) ξ w z‖ * ‖((pkg D).minus u ξ)⁻¹‖ := by
      unfold FixedData.rawFactor
      simp only [div_eq_mul_inv, norm_mul]
    have hpl := hplus w hw
    have hA : 0 ≤ C1 * (Cp * (2 + |w.im|) ^ Ap) := by positivity
    have hB : 0 ≤ C1 * (Cp * (2 + |w.im|) ^ Ap) * (C3 * frequencyNorm D.recipe u ^ (1 : ℝ)) := by
      positivity
    rw [e]
    exact mul_le_mul (mul_le_mul (mul_le_mul hz1 hpl (norm_nonneg _) hC1.le) hcorr
      (norm_nonneg _) hA) hLξ (norm_nonneg _) hB
  have hw : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * I).re = Scales.wLine := by simp
  have hz : (((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * I).re = Scales.zLine := by simp
  have him : (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * I).im = p.2 := by simp
  have hRb' := hRb _ _ hw hz
  rw [him] at hRb'
  have hZe : Z ^ (Scales.kernelExponent ξ.re Scales.wLine Scales.zLine) ≤ Zbd := by
    have : Scales.kernelExponent ξ.re Scales.wLine Scales.zLine = c0 + ξ.re := by
      rw [hc0]; unfold Scales.kernelExponent; ring
    rw [this, hZbd]
    exact zpow_bound Z hZ c0 ξ.re ξ₀.re (hre.trans hd2.le)
  have hKn := rawKernel_norm_eq D u hq0 ξ Scales.zLine Scales.wLine p Z hZ
  rw [hKn]
  have hWn : 0 ≤ WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p := by
    unfold WeightConvolution.weightModulus; exact norm_nonneg _
  have hpoly : (2 + |p.2|) ^ Ap ≤ (2 + |p.1| + |p.2| + |ξ.im|) ^ Ap :=
    Real.rpow_le_rpow (by positivity)
      (by linarith [abs_nonneg p.1, abs_nonneg ξ.im]) hAp
  have hqz0 : 0 ≤ frequencyNorm D.recipe u ^ (-Scales.zLine) := Real.rpow_nonneg hq0.le _
  calc Z ^ (Scales.kernelExponent ξ.re Scales.wLine Scales.zLine) * frequencyNorm D.recipe u ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
        ‖rawFactor D u ξ (((Scales.wLine : ℝ) : ℂ) + (p.2 : ℂ) * I)
          (((Scales.zLine : ℝ) : ℂ) + (p.1 : ℂ) * I)‖
      ≤ Zbd * frequencyNorm D.recipe u ^ (-Scales.zLine) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
        (C1 * (Cp * (2 + |p.2|) ^ Ap) * (C3 * frequencyNorm D.recipe u ^ (1 : ℝ)) * Cinv) := by
        apply mul_le_mul _ hRb' (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZe hqz0) hWn
    _ = (Zbd * frequencyNorm D.recipe u ^ (-Scales.zLine) *
          (C1 * Cp * (C3 * frequencyNorm D.recipe u ^ (1 : ℝ)) * Cinv)) *
        WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p * (2 + |p.2|) ^ Ap := by
        ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left hpoly
        positivity

theorem rawKernel_nestedIntegrable_rect (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U → u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ (ξ : ℂ) (Z : ℝ), 0 < Z → Scales.goodLine ≤ ξ.re → ξ.re ≤ Scales.rightLine →
        |ξ.im| ≤ 2 * U ^ ρ → NestedIntegrable D u ξ Z := by
  obtain ⟨C, hC, U₀, hU₀, h⟩ :=
    RawGoodKernelBounds31.rawKernel_majorant_rect D A ρ hA hconv hρ 1 one_pos
  refine ⟨U₀, hU₀, ?_⟩
  intro U hU u hu hqU hqU2 hex ξ Z hZ hxg hx1 him
  have hU0 : 0 < U := by linarith
  have hnn : 0 ≤ U ^ ρ := Real.rpow_nonneg hU0.le ρ
  have hne : (pkg D).minus u ξ ≠ 0 :=
    (DedekindZetaZeroFree.Quantitative.RawKernelRegularity31.minus_ne_zero_of_not_exceptional D ρ U u hu hqU hqU2
      hex ξ (by unfold DedekindZetaZeroFree.Quantitative.DetectorDef.σ₀; unfold Scales.goodLine at hxg; linarith)
      (by unfold Scales.goodLine at hxg; linarith)
      (by linarith [abs_nonneg ξ.im])).2
  exact nested_of_bound D u hu Z hZ ξ hxg hx1 hne
    (C * Z ^ (Scales.kernelExponent ξ.re Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1)) (by positivity) A hA
    (fun p => h U hU u hu hqU hqU2 hex ξ Z p hZ hxg hx1 him)

theorem rawKernel_nestedIntegrable_right (A : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A) :
    ∀ U : ℝ, 2 ≤ U → ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
      U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
      ∀ (ξ : ℂ) (Z : ℝ), 0 < Z → ξ.re = Scales.rightLine → NestedIntegrable D u ξ Z := by
  obtain ⟨C, hC, h⟩ := RawGoodKernelBounds31.rawKernel_majorant_right D A hA hconv 1 one_pos
  obtain ⟨C4, hC4, h4⟩ := RawReciprocal31.raw_reciprocal_right D
  intro U hU2 u hu hqU hqU2 ξ Z hZ hξ
  have hU0 : 0 < U := by linarith
  have hxg : Scales.goodLine ≤ ξ.re := by
    rw [hξ, Scales.rightLine_eq]; unfold Scales.goodLine; norm_num
  have hne := (h4 u hu ξ hξ.ge).1
  exact nested_of_bound D u hu Z hZ ξ hxg hξ.le hne
    (C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1)) (by positivity) A hA
    (fun p => h U hU2 u hu hqU hqU2 ξ Z p hZ hξ)

theorem Iwz_differentiableOn_goodNbhd (A : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 0 < Z) :
    DifferentiableOn ℂ (fun ξ : ℂ => Iwz D u ξ Scales.wLine Scales.zLine Z) (goodNbhd D u) := by
  have hxgle : ∀ ξ ∈ goodNbhd D u, Scales.goodLine - EulerDomain.pad ≤ ξ.re := by
    intro ξ hξ
    have := hξ.1
    linarith [pad_nn]
  have hdiff : ∀ ξ ∈ goodNbhd D u, ∀ s t : ℝ, DifferentiableAt ℂ
      (fun x : ℂ => rawKernel D u x ((Scales.wLine : ℂ) + (s : ℂ) * I)
        ((Scales.zLine : ℂ) + (t : ℂ) * I) Z) ξ := by
    intro ξ hξ s t
    have hw : (((Scales.wLine : ℝ) : ℂ) + (s : ℂ) * I).re = Scales.wLine := by simp
    have hz : (((Scales.zLine : ℝ) : ℂ) + (t : ℂ) * I).re = Scales.zLine := by simp
    have hmem := RowAnalyticContinuation.mem_OmegaStar_of_re ξ
      (((Scales.wLine : ℝ) : ℂ) + (s : ℂ) * I) (((Scales.zLine : ℝ) : ℂ) + (t : ℂ) * I)
      (hxgle ξ hξ) hw hz
    have hz6 : (1 : ℝ) / 6 < (((Scales.zLine : ℝ) : ℂ) + (t : ℂ) * I).re := by
      rw [hz]; unfold Scales.zLine; norm_num
    have hd := DedekindZetaZeroFree.Quantitative.RawKernelRegularity31.rawKernel_differentiableAt D u hu Z hZ
      (ξ, ((Scales.wLine : ℝ) : ℂ) + (s : ℂ) * I, ((Scales.zLine : ℝ) : ℂ) + (t : ℂ) * I)
      hmem hz6 hξ.2.2
    have hf : DifferentiableAt ℂ (fun x : ℂ => ((x, ((Scales.wLine : ℝ) : ℂ) + (s : ℂ) * I,
        ((Scales.zLine : ℝ) : ℂ) + (t : ℂ) * I) : ℂ × ℂ × ℂ)) ξ := by fun_prop
    have := hd.comp ξ hf
    exact this
  have hcont : ∀ ξ ∈ goodNbhd D u, Continuous (fun p : ℝ × ℝ => rawKernel D u ξ
      ((Scales.wLine : ℂ) + (p.2 : ℂ) * I) ((Scales.zLine : ℂ) + (p.1 : ℂ) * I) Z) :=
    fun ξ hξ => rawKernel_cont D u hu Z hZ ξ (hxgle ξ hξ) hξ.2.2
  have hmaj : ∀ ξ₀ ∈ goodNbhd D u, ∃ r : ℝ, 0 < r ∧ Metric.ball ξ₀ r ⊆ goodNbhd D u ∧
      ∃ C k : ℝ, 0 ≤ C ∧ 0 ≤ k ∧ ∀ ξ ∈ Metric.ball ξ₀ r, ∀ p : ℝ × ℝ,
        ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * I)
            ((Scales.zLine : ℂ) + (p.1 : ℂ) * I) Z‖ ≤
          C * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
            (2 + |p.1| + |p.2| + |ξ.im|) ^ k :=
    fun ξ₀ h₀ => local_majorant D u hu Z hZ ξ₀ h₀
  exact RowKernelHolomorphy.differentiableOn_nested_integral D (goodNbhd D u)
    (goodNbhd_isOpen D u hu) (fun ξ w z => rawKernel D u ξ w z Z) Scales.wLine Scales.zLine z₀_pos
    hdiff hcont hmaj

theorem Iwz_decay_rect (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) (ε : ℝ) (hε : 0 < ε) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U → u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ (ξ : ℂ) (Z : ℝ), 0 < Z → Scales.goodLine ≤ ξ.re → ξ.re ≤ Scales.rightLine → |ξ.im| ≤ 2 * U ^ ρ →
        ‖Iwz D u ξ Scales.wLine Scales.zLine Z‖ ≤
          C * Z ^ (Scales.kernelExponent ξ.re Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) *
            (1 + |ξ.im|) ^ (-B) := by
  obtain ⟨C, hC, U₀, hU₀, h⟩ :=
    RawGoodKernelBounds31.rawKernel_majorant_rect D A ρ hA hconv hρ ε hε
  obtain ⟨Cw, hCw0, hCw⟩ := exists_Cw D A B hA hB
  refine ⟨C * Cw * ((2 * Real.pi)⁻¹) ^ 2 + 1, by positivity, U₀, hU₀, ?_⟩
  intro U hU u hu hqU hqU2 hex ξ Z hZ hxg hx1 him
  have hU0 : 0 < U := by linarith
  have hnn : 0 ≤ U ^ ρ := Real.rpow_nonneg hU0.le ρ
  have hne : (pkg D).minus u ξ ≠ 0 :=
    (DedekindZetaZeroFree.Quantitative.RawKernelRegularity31.minus_ne_zero_of_not_exceptional D ρ U u hu hqU hqU2
      hex ξ (by unfold DedekindZetaZeroFree.Quantitative.DetectorDef.σ₀; unfold Scales.goodLine at hxg; linarith)
      (by unfold Scales.goodLine at hxg; linarith)
      (by linarith [abs_nonneg ξ.im])).2
  have hle := hCw u hu Z hZ ξ hxg hx1 hne
    (C * Z ^ (Scales.kernelExponent ξ.re Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε)) (by positivity)
    (fun p => h U hU u hu hqU hqU2 hex ξ Z p hZ hxg hx1 him)
  exact final_ineq _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity)
    (by positivity) hle

theorem Iwz_decay_right (A : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (ε : ℝ) (hε : 0 < ε) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U →
      ∀ (ξ : ℂ) (Z : ℝ), 0 < Z → ξ.re = Scales.rightLine →
        ‖Iwz D u ξ Scales.wLine Scales.zLine Z‖ ≤
          C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) *
            (1 + |ξ.im|) ^ (-B) := by
  obtain ⟨C, hC, h⟩ := RawGoodKernelBounds31.rawKernel_majorant_right D A hA hconv ε hε
  obtain ⟨C4, hC4, h4⟩ := RawReciprocal31.raw_reciprocal_right D
  obtain ⟨Cw, hCw0, hCw⟩ := exists_Cw D A B hA hB
  refine ⟨C * Cw * ((2 * Real.pi)⁻¹) ^ 2 + 1, by positivity, ?_⟩
  intro U hU2 u hu hqU hqU2 ξ Z hZ hξ
  have hU0 : 0 < U := by linarith
  have hxg : Scales.goodLine ≤ ξ.re := by
    rw [hξ, Scales.rightLine_eq]; unfold Scales.goodLine; norm_num
  have hne := (h4 u hu ξ hξ.ge).1
  have hle := hCw u hu Z hZ ξ hxg hξ.le hne
    (C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε)) (by positivity)
    (fun p => h U hU2 u hu hqU hqU2 ξ Z p hZ hξ)
  exact final_ineq _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity)
    (by positivity) hle

theorem Iwz_integrable_right (A : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A) :
    ∀ U : ℝ, 2 ≤ U → ∀ u : Frequency D.recipe, u ≠ principalFrequency D.recipe →
      U ≤ frequencyNorm D.recipe u → frequencyNorm D.recipe u < 2 * U →
      ∀ Z : ℝ, 0 < Z → Integrable (fun t : ℝ =>
        Iwz D u ((Scales.rightLine : ℂ) + (t : ℂ) * I) Scales.wLine Scales.zLine Z) := by
  intro U hU u hu hqU hqU2 Z hZ
  obtain ⟨C, hC, h⟩ := Iwz_decay_right D A hA hconv 1 one_pos 2 two_pos
  obtain ⟨C4, hC4, h4⟩ := RawReciprocal31.raw_reciprocal_right D
  have hdiff := Iwz_differentiableOn_goodNbhd D A hA hconv u hu Z hZ
  have hmem : ∀ t : ℝ, ((Scales.rightLine : ℂ) + (t : ℂ) * I) ∈ goodNbhd D u := by
    intro t
    have hre : (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * I).re = Scales.rightLine := by simp
    refine ⟨?_, ?_, (h4 u hu _ hre.ge).1⟩
    · rw [hre, Scales.rightLine_eq]; unfold Scales.goodLine EulerDomain.pad; norm_num
    · rw [hre]
      have : (0 : ℝ) < EulerDomain.pad := by unfold EulerDomain.pad; norm_num
      linarith
  have hcont : Continuous (fun t : ℝ =>
      Iwz D u ((Scales.rightLine : ℂ) + (t : ℂ) * I) Scales.wLine Scales.zLine Z) :=
    hdiff.continuousOn.comp_continuous
      (f := fun t : ℝ => (Scales.rightLine : ℂ) + (t : ℂ) * I) (by fun_prop) hmem
  have hI : Integrable (fun t : ℝ => (C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
      U ^ ((1 / 25 : ℝ) + 1)) * (1 + |t|) ^ (-(2 : ℝ))) :=
    (KernelWeightIntegration.one_add_abs_rpow_integrable 2 (by norm_num)).const_mul _
  refine Integrable.mono' hI hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hre : (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * I).re = Scales.rightLine := by simp
  have him : (((Scales.rightLine : ℝ) : ℂ) + (t : ℂ) * I).im = t := by simp
  have := h U hU u hu hqU hqU2 _ Z hZ hre
  rw [him] at this
  exact this

end

end DedekindZetaZeroFree.Quantitative.RawGoodNestedControls31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.GoodSideBounds
section






namespace DedekindZetaZeroFree.Quantitative.RawGoodSideBounds31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory Set Filter Complex
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31
open DedekindZetaZeroFree.Quantitative.RawGoodNestedControls31
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

private theorem kernel_integrable_two :
    Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2:ℝ))) := by
  apply integrable_one_add_norm
  simp

private theorem kernel_mass_nonneg : 0 ≤ ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)) :=
  integral_nonneg (fun t => by positivity)

private theorem setIntegral_norm_le_weight {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℂ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ t ∈ s, ‖f t‖ ≤ c * (1 + ‖t‖) ^ (-(2:ℝ))) :
    ‖∫ t in s, f t‖ ≤ c * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)) := by
  have hint : Integrable (fun t : ℝ => c * (1 + ‖t‖) ^ (-(2:ℝ))) :=
    kernel_integrable_two.const_mul c
  calc ‖∫ t in s, f t‖ ≤ ∫ t in s, c * (1 + ‖t‖) ^ (-(2:ℝ)) :=
        norm_integral_le_of_norm_le hint.integrableOn (ae_restrict_of_forall_mem hs h)
    _ ≤ ∫ t : ℝ, c * (1 + ‖t‖) ^ (-(2:ℝ)) :=
        setIntegral_le_integral hint (Eventually.of_forall (fun t => mul_nonneg hc (by positivity)))
    _ = c * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)) := integral_const_mul c _

private theorem norm_two_pi_inv : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
  have h : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [norm_inv, h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem norm_two_pi_I_inv : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  have h : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [norm_inv, norm_mul, Complex.norm_I, mul_one, h, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem central_bound (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U → u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ Z : ℝ, 2 ≤ Z →
        ‖(2 * (Real.pi : ℂ))⁻¹ *
            (∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
              Iwz D u ((Scales.goodLine : ℂ) + (t : ℂ) * I) Scales.wLine Scales.zLine Z)‖ ≤
          C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) := by
  obtain ⟨C1, hC1, U₀, hU₀, hb⟩ :=
    Iwz_decay_rect D A ρ hA hconv hρ ε hε 2 (by norm_num)
  have hK := kernel_mass_nonneg
  have hCpos : 0 < (2 * Real.pi)⁻¹ * (C1 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) + 1 := by
    have : 0 ≤ (2 * Real.pi)⁻¹ * (C1 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) :=
      mul_nonneg (by positivity) (mul_nonneg hC1.le hK)
    linarith
  refine ⟨_, hCpos, U₀, hU₀, ?_⟩
  intro U hU u hu1 hu2 hu3 hu4 Z hZ
  have hU1 : 1 ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hUρ : 0 ≤ U ^ ρ := Real.rpow_nonneg hUpos.le _
  have hJ : ‖∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
      Iwz D u ((Scales.goodLine : ℂ) + (t : ℂ) * I) Scales.wLine Scales.zLine Z‖ ≤
      C1 * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) *
        ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)) := by
    apply setIntegral_norm_le_weight measurableSet_Icc _ _
    · exact mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg hUpos.le _)
    · intro t ht
      have hab : |t| ≤ U ^ ρ := abs_le.mpr ⟨ht.1, ht.2⟩
      have hre : ((Scales.goodLine : ℂ) + (t : ℂ) * I).re = Scales.goodLine := by simp
      have him : ((Scales.goodLine : ℂ) + (t : ℂ) * I).im = t := by simp
      have key := hb U hU u hu1 hu2 hu3 hu4 ((Scales.goodLine : ℂ) + (t : ℂ) * I) Z (by linarith)
        (by rw [hre]) (by rw [hre]; norm_num [Scales.goodLine, Scales.rightLine, Scales.contourOffset])
        (by rw [him]; linarith)
      rw [hre, him] at key
      rw [Real.norm_eq_abs]
      exact key
  calc ‖(2 * (Real.pi : ℂ))⁻¹ *
            (∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
              Iwz D u ((Scales.goodLine : ℂ) + (t : ℂ) * I) Scales.wLine Scales.zLine Z)‖
      = (2 * Real.pi)⁻¹ * ‖∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
              Iwz D u ((Scales.goodLine : ℂ) + (t : ℂ) * I) Scales.wLine Scales.zLine Z‖ := by
        rw [norm_mul, norm_two_pi_inv]
    _ ≤ (2 * Real.pi)⁻¹ * (C1 * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
          U ^ ((1 / 25 : ℝ) + ε) * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (C1 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)))) *
          (Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε)) := by ring
    _ ≤ ((2 * Real.pi)⁻¹ * (C1 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) + 1) *
          (Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε)) := by
        apply mul_le_mul_of_nonneg_right (by linarith)
        exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hUpos.le _)
    _ = _ := by ring

theorem horizontal_bound (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U → u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → ∀ Z : ℝ, 2 ≤ Z →
        ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
            (intervalIntegral
              (fun σ : ℝ =>
                Iwz D u ((σ : ℂ) + ((sgn * U ^ ρ : ℝ) : ℂ) * I) Scales.wLine Scales.zLine Z)
              Scales.goodLine Scales.rightLine volume)‖ ≤
          C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B) := by
  have hρpos : 0 < ρ := hρ.1
  have hMpos : 0 < (B + 1) / ρ := div_pos (by linarith) hρpos
  obtain ⟨C1, hC1, U₀, hU₀, hb⟩ :=
    Iwz_decay_rect D A ρ hA hconv hρ (1 / 100) (by norm_num) ((B + 1) / ρ) hMpos
  have hlen : 0 ≤ |Scales.rightLine - Scales.goodLine| := abs_nonneg _
  have hCpos : 0 < (2 * Real.pi)⁻¹ * (C1 * |Scales.rightLine - Scales.goodLine|) + 1 := by
    have : 0 ≤ (2 * Real.pi)⁻¹ * (C1 * |Scales.rightLine - Scales.goodLine|) :=
      mul_nonneg (by positivity) (mul_nonneg hC1.le hlen)
    linarith
  refine ⟨_, hCpos, U₀, hU₀, ?_⟩
  intro U hU u hu1 hu2 hu3 hu4 sgn hsgn Z hZ
  have hU1 : 1 ≤ U := by linarith
  have hUpos : 0 < U := by linarith
  have hUρ : 0 < U ^ ρ := Real.rpow_pos_of_pos hUpos _
  have hx : Scales.goodLine ≤ Scales.rightLine := by
    unfold Scales.goodLine Scales.rightLine Scales.contourOffset; norm_num
  have hpt : ∀ σ ∈ Set.uIoc Scales.goodLine Scales.rightLine,
      ‖Iwz D u ((σ : ℂ) + ((sgn * U ^ ρ : ℝ) : ℂ) * I) Scales.wLine Scales.zLine Z‖ ≤
        C1 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1 / 100) *
          U ^ (-(B + 1)) := by
    intro σ hσ
    rw [Set.uIoc_of_le hx] at hσ
    obtain ⟨h1, h2⟩ := hσ
    have him : ((σ : ℂ) + ((sgn * U ^ ρ : ℝ) : ℂ) * I).im = sgn * U ^ ρ := by simp
    have hre : ((σ : ℂ) + ((sgn * U ^ ρ : ℝ) : ℂ) * I).re = σ := by simp
    have habs : |sgn * U ^ ρ| = U ^ ρ := by
      rcases hsgn with rfl | rfl
      · simp [abs_of_pos hUρ]
      · simp [abs_of_pos hUρ]
    have key := hb U hU u hu1 hu2 hu3 hu4 ((σ : ℂ) + ((sgn * U ^ ρ : ℝ) : ℂ) * I) Z
      (by linarith) (by rw [hre]; linarith [h1, Scales.goodLine]) (by rw [hre]; linarith)
      (by rw [him, habs]; linarith)
    rw [hre, him, habs] at key
    have hZE : Z ^ (Scales.kernelExponent σ Scales.wLine Scales.zLine) ≤
        Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold Scales.kernelExponent; linarith)
    have hpow : (1 + U ^ ρ) ^ (-((B + 1) / ρ)) ≤ U ^ (-(B + 1)) := by
      calc (1 + U ^ ρ) ^ (-((B + 1) / ρ)) ≤ (U ^ ρ) ^ (-((B + 1) / ρ)) :=
            Real.rpow_le_rpow_of_nonpos hUρ (by linarith)
              (neg_nonpos.mpr (div_nonneg (by linarith) hρpos.le))
        _ = U ^ (-(B + 1)) := by
            rw [← Real.rpow_mul hUpos.le]
            congr 1
            field_simp
    have hC1U : 0 ≤ C1 * Z ^ (Scales.kernelExponent σ Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1 / 100) :=
      mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg hUpos.le _)
    calc _ ≤ C1 * Z ^ (Scales.kernelExponent σ Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1 / 100) *
            (1 + U ^ ρ) ^ (-((B + 1) / ρ)) := key
      _ ≤ C1 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1 / 100) *
            U ^ (-(B + 1)) := by
        apply mul_le_mul _ hpow (Real.rpow_nonneg (by linarith) _)
        · exact mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg (by linarith) _))
            (Real.rpow_nonneg hUpos.le _)
        · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hUpos.le _)
          exact mul_le_mul_of_nonneg_left hZE hC1.le
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun σ : ℝ => Iwz D u ((σ : ℂ) + ((sgn * U ^ ρ : ℝ) : ℂ) * I) Scales.wLine Scales.zLine Z)
    (a := Scales.goodLine) (b := Scales.rightLine) hpt
  have hUB : U ^ ((1 / 25 : ℝ) + 1 / 100) * U ^ (-(B + 1)) ≤ U ^ (-B) := by
    rw [← Real.rpow_add hUpos]
    apply Real.rpow_le_rpow_of_exponent_le hU1
    norm_num
    linarith
  have hW : Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
      (U ^ ((1 / 25 : ℝ) + 1 / 100) * U ^ (-(B + 1))) ≤
      Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B) :=
    mul_le_mul_of_nonneg_left hUB (Real.rpow_nonneg (by linarith) _)
  have hVnonneg : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hUpos.le _)
  have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ * (C1 * |Scales.rightLine - Scales.goodLine|) :=
    mul_nonneg (by positivity) (mul_nonneg hC1.le hlen)
  calc ‖(2 * (Real.pi : ℂ) * I)⁻¹ *
            (intervalIntegral
              (fun σ : ℝ =>
                Iwz D u ((σ : ℂ) + ((sgn * U ^ ρ : ℝ) : ℂ) * I) Scales.wLine Scales.zLine Z)
              Scales.goodLine Scales.rightLine volume)‖
      = (2 * Real.pi)⁻¹ * ‖intervalIntegral
              (fun σ : ℝ =>
                Iwz D u ((σ : ℂ) + ((sgn * U ^ ρ : ℝ) : ℂ) * I) Scales.wLine Scales.zLine Z)
              Scales.goodLine Scales.rightLine volume‖ := by
        rw [norm_mul, norm_two_pi_I_inv]
    _ ≤ (2 * Real.pi)⁻¹ * ((C1 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
            U ^ ((1 / 25 : ℝ) + 1 / 100) * U ^ (-(B + 1))) * |Scales.rightLine - Scales.goodLine|) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (C1 * |Scales.rightLine - Scales.goodLine|)) *
          (Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
            (U ^ ((1 / 25 : ℝ) + 1 / 100) * U ^ (-(B + 1)))) := by ring
    _ ≤ ((2 * Real.pi)⁻¹ * (C1 * |Scales.rightLine - Scales.goodLine|) + 1) *
          (Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B)) := by
        apply mul_le_mul (by linarith) hW
          (mul_nonneg (Real.rpow_nonneg (by linarith) _)
            (mul_nonneg (Real.rpow_nonneg hUpos.le _) (Real.rpow_nonneg hUpos.le _)))
          hCpos.le
    _ = _ := by ring

theorem tail_bound (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U → u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ Z : ℝ, 2 ≤ Z →
        ‖(2 * (Real.pi : ℂ))⁻¹ *
            (∫ t in {t : ℝ | U ^ ρ < |t|},
              Iwz D u ((Scales.rightLine : ℂ) + (t : ℂ) * I) Scales.wLine Scales.zLine Z)‖ ≤
          C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B) := by
  have hρpos : 0 < ρ := hρ.1
  have hMpos : 0 < (B + 1) / ρ := div_pos (by linarith) hρpos
  have hMneg : -((B + 1) / ρ) ≤ 0 := neg_nonpos.mpr hMpos.le
  obtain ⟨C1, hC1, hb⟩ :=
    Iwz_decay_right D A hA hconv (1 / 100) (by norm_num) (2 + (B + 1) / ρ) (by linarith)
  have hK := kernel_mass_nonneg
  have hCpos : 0 < (2 * Real.pi)⁻¹ * (C1 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) + 1 := by
    have : 0 ≤ (2 * Real.pi)⁻¹ * (C1 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) :=
      mul_nonneg (by positivity) (mul_nonneg hC1.le hK)
    linarith
  refine ⟨_, hCpos, 2, le_rfl, ?_⟩
  intro U hU u hu1 hu2 hu3 hu4 Z hZ
  have hUpos : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hUρ : 0 < U ^ ρ := Real.rpow_pos_of_pos hUpos _
  have hJ : ‖∫ t in {t : ℝ | U ^ ρ < |t|},
      Iwz D u ((Scales.rightLine : ℂ) + (t : ℂ) * I) Scales.wLine Scales.zLine Z‖ ≤
      C1 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1 / 100) *
        U ^ (-(B + 1)) * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)) := by
    apply setIntegral_norm_le_weight (measurableSet_lt measurable_const continuous_abs.measurable)
      _ _
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC1.le (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg hUpos.le _)) (Real.rpow_nonneg hUpos.le _)
    · intro t ht
      have ht' : U ^ ρ < |t| := ht
      have hre : ((Scales.rightLine : ℂ) + (t : ℂ) * I).re = Scales.rightLine := by simp
      have him : ((Scales.rightLine : ℂ) + (t : ℂ) * I).im = t := by simp
      have key := hb U hU u hu1 hu2 hu3 ((Scales.rightLine : ℂ) + (t : ℂ) * I) Z (by linarith) hre
      rw [him] at key
      rw [Real.norm_eq_abs]
      have hsplit : (1 + |t|) ^ (-(2 + (B + 1) / ρ)) =
          (1 + |t|) ^ (-(2:ℝ)) * (1 + |t|) ^ (-((B + 1) / ρ)) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
      have hpowM : (1 + |t|) ^ (-((B + 1) / ρ)) ≤ U ^ (-(B + 1)) := by
        calc (1 + |t|) ^ (-((B + 1) / ρ)) ≤ (U ^ ρ) ^ (-((B + 1) / ρ)) :=
              Real.rpow_le_rpow_of_nonpos hUρ (by linarith) hMneg
          _ = U ^ (-(B + 1)) := by
              rw [← Real.rpow_mul hUpos.le]
              congr 1
              field_simp
      have hk2 : 0 ≤ (1 + |t|) ^ (-(2:ℝ)) := by positivity
      have hC0 : 0 ≤ C1 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) :=
        mul_nonneg hC1.le (Real.rpow_nonneg (by linarith) _)
      rw [hsplit] at key
      have hC0' : 0 ≤ C1 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
          U ^ ((1 / 25 : ℝ) + 1 / 100) := mul_nonneg hC0 (Real.rpow_nonneg hUpos.le _)
      calc _ ≤ C1 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1 / 100) *
              ((1 + |t|) ^ (-(2:ℝ)) * (1 + |t|) ^ (-((B + 1) / ρ))) := key
        _ ≤ C1 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1 / 100) *
              ((1 + |t|) ^ (-(2:ℝ)) * U ^ (-(B + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowM hk2) hC0'
        _ = C1 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1 / 100) *
              U ^ (-(B + 1)) * (1 + |t|) ^ (-(2:ℝ)) := by ring
  have hUB : U ^ ((1 / 25 : ℝ) + 1 / 100) * U ^ (-(B + 1)) ≤ U ^ (-B) := by
    rw [← Real.rpow_add hUpos]
    apply Real.rpow_le_rpow_of_exponent_le hU1
    norm_num
    linarith
  have hW : Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1 / 100) *
      U ^ (-(B + 1)) ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B) := by
    calc _ = Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
          (U ^ ((1 / 25 : ℝ) + 1 / 100) * U ^ (-(B + 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hUB (Real.rpow_nonneg (by linarith) _)
  have hVnonneg : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hUpos.le _)
  have hnonneg : 0 ≤ (2 * Real.pi)⁻¹ * (C1 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) :=
    mul_nonneg (by positivity) (mul_nonneg hC1.le hK)
  calc ‖(2 * (Real.pi : ℂ))⁻¹ *
            (∫ t in {t : ℝ | U ^ ρ < |t|},
              Iwz D u ((Scales.rightLine : ℂ) + (t : ℂ) * I) Scales.wLine Scales.zLine Z)‖
      = (2 * Real.pi)⁻¹ * ‖∫ t in {t : ℝ | U ^ ρ < |t|},
              Iwz D u ((Scales.rightLine : ℂ) + (t : ℂ) * I) Scales.wLine Scales.zLine Z‖ := by
        rw [norm_mul, norm_two_pi_inv]
    _ ≤ (2 * Real.pi)⁻¹ * (C1 * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
            U ^ ((1 / 25 : ℝ) + 1 / 100) * U ^ (-(B + 1)) * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (C1 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)))) *
          (Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1 / 100) *
            U ^ (-(B + 1))) := by ring
    _ ≤ ((2 * Real.pi)⁻¹ * (C1 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ)))) *
          (Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B)) :=
        mul_le_mul_of_nonneg_left hW hnonneg
    _ ≤ ((2 * Real.pi)⁻¹ * (C1 * ∫ t : ℝ, (1 + ‖t‖) ^ (-(2:ℝ))) + 1) *
          (Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B)) :=
        mul_le_mul_of_nonneg_right (by linarith) hVnonneg
    _ = _ := by ring

end

end DedekindZetaZeroFree.Quantitative.RawGoodSideBounds31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.GoodRectangle
section







namespace DedekindZetaZeroFree.Quantitative.RawGoodRowRectangle31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

def rawCentral (u : Frequency D.recipe) (ρ U Z : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
      Iwz D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z

def rawUpper (u : Frequency D.recipe) (ρ U Z : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ σ in Scales.goodLine..Scales.rightLine,
      Iwz D u ((σ : ℂ) + ((1 * U ^ ρ : ℝ) : ℂ) * Complex.I) Scales.wLine Scales.zLine Z

def rawLower (u : Frequency D.recipe) (ρ U Z : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ σ in Scales.rightLine..Scales.goodLine,
      Iwz D u ((σ : ℂ) + (((-1) * U ^ ρ : ℝ) : ℂ) * Complex.I) Scales.wLine Scales.zLine Z

def rawRightTail (u : Frequency D.recipe) (ρ U Z : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t in {t : ℝ | U ^ ρ < |t|},
      Iwz D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z

theorem rawGood_rectangle_decomp (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U → u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ Z : ℝ, 0 < Z →
        triple D u Scales.rightLine Scales.wLine Scales.zLine Z =
          rawCentral D u ρ U Z + rawUpper D u ρ U Z + rawLower D u ρ U Z +
            rawRightTail D u ρ U Z := by
  refine ⟨2, le_rfl, fun U hU u hu hU1 hU2 hexc Z hZ => ?_⟩
  have hT : (0 : ℝ) ≤ U ^ ρ := Real.rpow_nonneg (by linarith) _
  have hab : Scales.goodLine ≤ Scales.rightLine := by
    norm_num [Scales.goodLine, Scales.rightLine, Scales.contourOffset]
  have hσ : DetectorDef.σ₀ ≤ Scales.goodLine - EulerDomain.pad / 2 := by
    norm_num [DetectorDef.σ₀, Scales.goodLine, EulerDomain.pad]
  have hpad : (0 : ℝ) < EulerDomain.pad := by norm_num [EulerDomain.pad]
  have hxg : (0 : ℝ) < Scales.goodLine := by norm_num [Scales.goodLine]
  have hf : DifferentiableOn ℂ (fun ξ : ℂ => Iwz D u ξ Scales.wLine Scales.zLine Z)
      (Set.uIcc Scales.goodLine Scales.rightLine ×ℂ Set.uIcc (-(U ^ ρ)) (U ^ ρ)) := by
    refine (RawGoodNestedControls31.Iwz_differentiableOn_goodNbhd D A hA hconv u hu Z hZ).mono ?_
    intro ξ hξ
    obtain ⟨hre, him⟩ := hξ
    rw [Set.uIcc_of_le hab] at hre
    rw [Set.uIcc_of_le (by linarith)] at him
    obtain ⟨h1, h2⟩ := hre
    obtain ⟨h3, h4⟩ := him
    have him' : |ξ.im| ≤ 4 * U ^ ρ := by
      rw [abs_le]; constructor <;> linarith
    refine ⟨by linarith, by linarith, ?_⟩
    exact (RawKernelRegularity31.minus_ne_zero_of_not_exceptional D ρ U u hu hU1 hU2 hexc ξ
      (by linarith) (by linarith) him').2
  have hint := RawGoodNestedControls31.Iwz_integrable_right D A hA hconv U hU u hu hU1 hU2 Z hZ
  have key := RowRectangleDeformation.rect_decomp
    (fun ξ : ℂ => Iwz D u ξ Scales.wLine Scales.zLine Z) Scales.goodLine Scales.rightLine (U ^ ρ) hab hT hf hint
  unfold triple rawCentral rawUpper rawLower rawRightTail
  simpa [comparisonVerticalIntegral] using key

private abbrev KK : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))

private theorem KK_int : Integrable (fun t : ℝ => (1 + |t|) ^ (-(2 : ℝ))) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
  simp only [Real.norm_eq_abs] at h
  exact h

private theorem KK_nonneg : 0 ≤ KK :=
  integral_nonneg fun t => by positivity

private theorem rpow_neg_le' {T s B : ℝ} (hT : 0 < T) (hs : T ≤ s) (hB : 0 ≤ B) :
    s ^ (-B) ≤ T ^ (-B) := by
  rw [Real.rpow_neg (hT.le.trans hs), Real.rpow_neg hT.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hT _) (Real.rpow_le_rpow hT.le hs hB)

private theorem pw_bound {U ρ B : ℝ} (hU : 1 ≤ U) (hρ : 0 < ρ) :
    U ^ ((1 / 25 : ℝ) + 1) * (U ^ ρ) ^ (-((B + 2) / ρ)) ≤ U ^ (-B) := by
  have hU0 : 0 ≤ U := by linarith
  rw [← Real.rpow_mul hU0, ← Real.rpow_add (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hU
  have : ρ * (-((B + 2) / ρ)) = -(B + 2) := by field_simp
  rw [this]
  linarith

private theorem final_mul {c C P V R W K : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hVR : V * R ≤ W) :
    c * (C * P * V * R * K) ≤ (C * (K + 1) * c) * P * W := by
  have h1 : 0 ≤ c * C * P * K := by positivity
  have h2 : (c * C * P * K) * (V * R) ≤ (c * C * P * K) * W :=
    mul_le_mul_of_nonneg_left hVR h1
  have h3 : 0 ≤ c * C * P * W := by positivity
  nlinarith [h2, h3]

private theorem tail_int (f : ℝ → ℂ) {T M B2 : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hB2 : 0 ≤ B2)
    (hf : ∀ t : ℝ, T < |t| → ‖f t‖ ≤ M * (1 + |t|) ^ (-(2 + B2))) :
    ‖∫ t in {t : ℝ | T < |t|}, f t‖ ≤ M * T ^ (-B2) * KK := by
  have hs : MeasurableSet {t : ℝ | T < |t|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hint : Integrable (fun t : ℝ => M * T ^ (-B2) * (1 + |t|) ^ (-(2 : ℝ))) :=
    KK_int.const_mul _
  have hpt : ∀ t : ℝ, T < |t| → ‖f t‖ ≤ M * T ^ (-B2) * (1 + |t|) ^ (-(2 : ℝ)) := by
    intro t ht
    have h1 := hf t ht
    have hpos : 0 < 1 + |t| := by positivity
    have h2 : (1 + |t|) ^ (-(2 + B2)) = (1 + |t|) ^ (-(2 : ℝ)) * (1 + |t|) ^ (-B2) := by
      rw [neg_add, Real.rpow_add hpos]
    have h3 : (1 + |t|) ^ (-B2) ≤ T ^ (-B2) := rpow_neg_le' hT (by linarith) hB2
    calc ‖f t‖ ≤ M * (1 + |t|) ^ (-(2 + B2)) := h1
      _ = M * ((1 + |t|) ^ (-(2 : ℝ)) * (1 + |t|) ^ (-B2)) := by rw [h2]
      _ ≤ M * ((1 + |t|) ^ (-(2 : ℝ)) * T ^ (-B2)) := by gcongr
      _ = M * T ^ (-B2) * (1 + |t|) ^ (-(2 : ℝ)) := by ring
  calc ‖∫ t in {t : ℝ | T < |t|}, f t‖
      ≤ ∫ t in {t : ℝ | T < |t|}, M * T ^ (-B2) * (1 + |t|) ^ (-(2 : ℝ)) :=
        norm_integral_le_of_norm_le hint.restrict
          (ae_restrict_of_forall_mem hs fun t ht => hpt t ht)
    _ ≤ ∫ t : ℝ, M * T ^ (-B2) * (1 + |t|) ^ (-(2 : ℝ)) :=
        setIntegral_le_integral hint
          (ae_of_all _ fun t => by show (0 : ℝ) ≤ _; positivity)
    _ = M * T ^ (-B2) * KK := integral_const_mul _ _

private theorem norm_inv_two_pi : ‖((2 : ℂ) * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul]
  simp [abs_of_pos Real.pi_pos]

private theorem norm_inv_two_pi_I :
    ‖((2 : ℂ) * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul]
  simp [abs_of_pos Real.pi_pos]

theorem rawGood_central_bound (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U → u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ Z : ℝ, 0 < Z →
        ‖rawCentral D u ρ U Z‖ ≤
          C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) := by
  obtain ⟨C, hC, U₀, hU₀, h⟩ :=
    RawGoodNestedControls31.Iwz_decay_rect D A ρ hA hconv hρ ε hε 2 (by norm_num)
  have hab : Scales.goodLine ≤ Scales.rightLine := by
    norm_num [Scales.goodLine, Scales.rightLine, Scales.contourOffset]
  refine ⟨C * (KK + 1) * (2 * Real.pi)⁻¹, by have := KK_nonneg; positivity, U₀, hU₀, ?_⟩
  intro U hU u hu hU1 hU2 hexc Z hZ
  have hUpos : 0 < U := by linarith
  have hT : (0 : ℝ) ≤ U ^ ρ := Real.rpow_nonneg hUpos.le _
  have hf : ∀ t ∈ Set.Icc (-(U ^ ρ)) (U ^ ρ),
      ‖Iwz D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
        C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) *
          (1 + |t|) ^ (-(2 : ℝ)) := by
    intro t ht
    have hre : ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I).re = Scales.goodLine := by simp
    have him : ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    have := h U hU u hu hU1 hU2 hexc ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Z hZ
      hre.symm.le (hre.le.trans hab)
      (by rw [him, abs_le]; constructor <;> linarith [ht.1, ht.2])
    rw [hre, him] at this
    exact this
  have hint : Integrable (fun t : ℝ =>
      C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) *
          (1 + |t|) ^ (-(2 : ℝ))) := KK_int.const_mul _
  have hbound : ‖∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
      Iwz D u ((Scales.goodLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
      C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) * KK := by
    calc _ ≤ ∫ t in Set.Icc (-(U ^ ρ)) (U ^ ρ),
          C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) *
            (1 + |t|) ^ (-(2 : ℝ)) :=
          norm_integral_le_of_norm_le hint.restrict
            (ae_restrict_of_forall_mem measurableSet_Icc hf)
      _ ≤ ∫ t : ℝ, C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) *
            (1 + |t|) ^ (-(2 : ℝ)) :=
          setIntegral_le_integral hint
            (ae_of_all _ fun t => by show (0 : ℝ) ≤ _; positivity)
      _ = _ := integral_const_mul _ _
  have hK := KK_nonneg
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hP : 0 ≤ C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) := by
    positivity
  unfold rawCentral
  rw [norm_mul, norm_inv_two_pi]
  have h1 := mul_le_mul_of_nonneg_left hbound hpi.le
  have h2 : 0 ≤ (2 * Real.pi)⁻¹ * (C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
      U ^ ((1 / 25 : ℝ) + ε)) := by positivity
  nlinarith [h1, h2]

theorem rawGood_horiz_bound (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U → u ∉ FixedData.rawExceptionalSet D ρ U →
      ∀ Z : ℝ, 1 ≤ Z →
        ‖rawUpper D u ρ U Z‖ ≤ C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B) ∧
        ‖rawLower D u ρ U Z‖ ≤ C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B) := by
  have hρ0 : 0 < ρ := hρ.1
  obtain ⟨C, hC, U₀, hU₀, h⟩ :=
    RawGoodNestedControls31.Iwz_decay_rect D A ρ hA hconv hρ 1 one_pos ((B + 2) / ρ)
      (by positivity)
  have hab : Scales.goodLine ≤ Scales.rightLine := by
    norm_num [Scales.goodLine, Scales.rightLine, Scales.contourOffset]
  refine ⟨C * (|Scales.rightLine - Scales.goodLine| + 1) * (2 * Real.pi)⁻¹,
    by positivity, U₀, hU₀, ?_⟩
  intro U hU u hu hU1 hU2 hexc Z hZ
  have hUpos : 0 < U := by linarith
  have hT0 : 0 < U ^ ρ := Real.rpow_pos_of_pos hUpos _
  have hZpos : 0 < Z := by linarith
  have hpt : ∀ s : ℝ, |s| = 1 → ∀ σ : ℝ, Scales.goodLine < σ → σ ≤ Scales.rightLine →
      ‖Iwz D u ((σ : ℂ) + ((s * U ^ ρ : ℝ) : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤
        C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1) *
          (U ^ ρ) ^ (-((B + 2) / ρ)) := by
    intro s hs σ h1 h2
    have hre : ((σ : ℂ) + ((s * U ^ ρ : ℝ) : ℂ) * Complex.I).re = σ := by simp
    have him : ((σ : ℂ) + ((s * U ^ ρ : ℝ) : ℂ) * Complex.I).im = s * U ^ ρ := by simp
    have habs : |s * U ^ ρ| = U ^ ρ := by
      rw [abs_mul, hs, one_mul, abs_of_pos hT0]
    have := h U hU u hu hU1 hU2 hexc ((σ : ℂ) + ((s * U ^ ρ : ℝ) : ℂ) * Complex.I) Z hZpos
      (h1.le.trans hre.symm.le) (hre.le.trans h2)
      (by rw [him, habs]; linarith)
    rw [hre, him, habs] at this
    have hE : Scales.kernelExponent σ Scales.wLine Scales.zLine ≤ Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine := by
      simp only [Scales.kernelExponent]; linarith
    have hZE : Z ^ (Scales.kernelExponent σ Scales.wLine Scales.zLine) ≤
        Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) :=
      Real.rpow_le_rpow_of_exponent_le hZ hE
    have hdec : (1 + U ^ ρ) ^ (-((B + 2) / ρ)) ≤ (U ^ ρ) ^ (-((B + 2) / ρ)) :=
      rpow_neg_le' hT0 (by linarith) (by positivity)
    refine this.trans ?_
    have hCU : 0 ≤ C * U ^ ((1 / 25 : ℝ) + 1) := by positivity
    have hpos : 0 ≤ (1 + U ^ ρ) ^ (-((B + 2) / ρ)) := by positivity
    calc C * Z ^ (Scales.kernelExponent σ Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1) *
          (1 + U ^ ρ) ^ (-((B + 2) / ρ))
        = (C * U ^ ((1 / 25 : ℝ) + 1)) * Z ^ (Scales.kernelExponent σ Scales.wLine Scales.zLine) *
          (1 + U ^ ρ) ^ (-((B + 2) / ρ)) := by ring
      _ ≤ (C * U ^ ((1 / 25 : ℝ) + 1)) * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
          (U ^ ρ) ^ (-((B + 2) / ρ)) := by
        gcongr
      _ = _ := by ring
  have hside : ∀ s : ℝ, |s| = 1 → ∀ a b : ℝ, (∀ σ ∈ Set.uIoc a b,
        Scales.goodLine < σ ∧ σ ≤ Scales.rightLine) →
      ‖∫ σ in a..b, Iwz D u ((σ : ℂ) + ((s * U ^ ρ : ℝ) : ℂ) * Complex.I)
          Scales.wLine Scales.zLine Z‖ ≤
        C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1) *
          (U ^ ρ) ^ (-((B + 2) / ρ)) * |b - a| := by
    intro s hs a b hab'
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun σ hσ => hpt s hs σ (hab' σ hσ).1 (hab' σ hσ).2)
  have hpw := pw_bound (B := B) (U := U) (ρ := ρ) (by linarith) hρ0
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  have key : ∀ s : ℝ, |s| = 1 → ∀ a b : ℝ, (∀ σ ∈ Set.uIoc a b,
        Scales.goodLine < σ ∧ σ ≤ Scales.rightLine) → |b - a| = |Scales.rightLine - Scales.goodLine| →
      ‖((2 : ℂ) * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ σ in a..b, Iwz D u ((σ : ℂ) + ((s * U ^ ρ : ℝ) : ℂ) * Complex.I)
          Scales.wLine Scales.zLine Z‖ ≤
        (C * (|Scales.rightLine - Scales.goodLine| + 1) * (2 * Real.pi)⁻¹) *
          Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B) := by
    intro s hs a b hab' hba
    rw [norm_mul, norm_inv_two_pi_I]
    have h1 := hside s hs a b hab'
    rw [hba] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
    refine h2.trans ?_
    exact final_mul hpi hC.le (by positivity) (abs_nonneg _) (by positivity) hpw
  constructor
  · unfold rawUpper
    refine key 1 (by simp) _ _ ?_ rfl
    intro σ hσ
    rw [Set.uIoc_of_le hab] at hσ
    exact hσ
  · unfold rawLower
    refine key (-1) (by simp) _ _ ?_ (abs_sub_comm _ _)
    intro σ hσ
    rw [Set.uIoc_of_ge hab] at hσ
    exact hσ

theorem rawGood_tail_bound (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U →
      ∀ Z : ℝ, 0 < Z →
        ‖rawRightTail D u ρ U Z‖ ≤
          C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-B) := by
  have hρ0 : 0 < ρ := hρ.1
  obtain ⟨C, hC, h⟩ :=
    RawGoodNestedControls31.Iwz_decay_right D A hA hconv 1 one_pos (2 + (B + 2) / ρ)
      (by positivity)
  refine ⟨C * (KK + 1) * (2 * Real.pi)⁻¹, by have := KK_nonneg; positivity, 2, le_rfl, ?_⟩
  intro U hU u hu hU1 hU2 Z hZ
  have hUpos : 0 < U := by linarith
  have hT0 : 0 < U ^ ρ := Real.rpow_pos_of_pos hUpos _
  have hK := KK_nonneg
  have hint := tail_int (fun t : ℝ =>
      Iwz D u ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Scales.wLine Scales.zLine Z)
    (T := U ^ ρ)
    (M := C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + 1))
    (B2 := (B + 2) / ρ) hT0 (by positivity) (by positivity) (by
      intro t _
      have hre : ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I).re = Scales.rightLine := by simp
      have him : ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      have := h U hU u hu hU1 hU2 ((Scales.rightLine : ℂ) + (t : ℂ) * Complex.I) Z hZ hre
      rw [him] at this
      exact this)
  have hpw := pw_bound (B := B) (U := U) (ρ := ρ) (by linarith) hρ0
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  unfold rawRightTail
  rw [norm_mul, norm_inv_two_pi]
  refine (mul_le_mul_of_nonneg_left hint hpi.le).trans ?_
  exact final_mul hpi hC.le (by positivity) hK (by positivity) hpw

end

end DedekindZetaZeroFree.Quantitative.RawGoodRowRectangle31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.GoodSum
section









namespace DedekindZetaZeroFree.Quantitative.RawGoodRowsSum31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open DedekindZetaZeroFree.Quantitative.RawDetectorHeightPrefix31
open DedekindZetaZeroFree.Quantitative.RawRowSumDefinitions31
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem tsum_set_finite {α : Type*} (G : Set α) (hG : G.Finite) (f : α → ℝ) :
    Summable (fun u : G => f u) ∧ ∑' u : G, f u = ∑ u ∈ hG.toFinset, f u := by
  haveI : Fintype G := hG.fintype
  refine ⟨Summable.of_finite, ?_⟩
  rw [tsum_fintype]
  exact (Finset.sum_subtype (p := (· ∈ G)) hG.toFinset (fun x => hG.mem_toFinset) (fun x => f x)).symm

theorem norm_add_four (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a + b + c) d
  have h2 := norm_add_le (a + b) c
  have h3 := norm_add_le a b
  linarith

theorem good_row_bound (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U → ∀ u : Frequency D.recipe,
      u ≠ principalFrequency D.recipe → U ≤ frequencyNorm D.recipe u →
      frequencyNorm D.recipe u < 2 * U →
      u ∉ DedekindZetaZeroFree.Quantitative.RawFixed.FixedData.rawExceptionalSet D ρ U →
      ∀ Z : ℝ, 1 ≤ Z →
        ‖initialRowIntegral D u Z‖ ≤
          C * (Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) +
            Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-(10 : ℝ))) := by
  obtain ⟨C1, hC1, U1, hU1, h1⟩ :=
    DedekindZetaZeroFree.Quantitative.RawGoodRowRectangle31.rawGood_central_bound D A ρ hA hconv hρ ε hε
  obtain ⟨C2, hC2, U2, hU2, h2⟩ :=
    DedekindZetaZeroFree.Quantitative.RawGoodRowRectangle31.rawGood_horiz_bound D A ρ hA hconv hρ 10 (by norm_num)
  obtain ⟨C3, hC3, U3, hU3, h3⟩ :=
    DedekindZetaZeroFree.Quantitative.RawGoodRowRectangle31.rawGood_tail_bound D A ρ hA hconv hρ 10 (by norm_num)
  obtain ⟨U4, hU4, h4⟩ :=
    DedekindZetaZeroFree.Quantitative.RawGoodRowRectangle31.rawGood_rectangle_decomp D A ρ hA hconv hρ
  refine ⟨C1 + C2 + C2 + C3, by positivity, max (max U1 U2) (max U3 U4),
    le_max_of_le_left (le_max_of_le_left hU1), ?_⟩
  intro U hU u hu hq1 hq2 hexc Z hZ1
  have hZ0 : 0 < Z := by linarith
  have hUU1 : U1 ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hU
  have hUU2 : U2 ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU
  have hUU3 : U3 ≤ U := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hU
  have hUU4 : U4 ≤ U := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hU
  have hc := h1 U hUU1 u hu hq1 hq2 hexc Z hZ0
  obtain ⟨hup, hlow⟩ := h2 U hUU2 u hu hq1 hq2 hexc Z hZ1
  have ht := h3 U hUU3 u hu hq1 hq2 Z hZ0
  have hdec := h4 U hUU4 u hu hq1 hq2 hexc Z hZ0
  rw [DedekindZetaZeroFree.Quantitative.RawLowRowContour31.initialRowIntegral_eq_triple D u hu Z hZ0, hdec]
  refine le_trans (norm_add_four _ _ _ _) ?_
  have hU0 : 0 < U := by linarith
  have hP : 0 ≤ Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) * U ^ ((1 / 25 : ℝ) + ε) := by
    positivity
  have hQ : 0 ≤ Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * U ^ (-(10 : ℝ)) := by
    positivity
  nlinarith [mul_nonneg hC1.le hQ, mul_nonneg hC2.le hP, mul_nonneg hC3.le hP,
    mul_nonneg hC2.le hQ, mul_nonneg hC3.le hQ, mul_nonneg hC1.le hP]

theorem raw_good_rows_sum_abs (A ρ : ℝ) (hA : 0 ≤ A) (hconv : RawConvexityExponent D A)
    (hρ : HeightSpec D A ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ Z₀ : ℝ, 2 ≤ Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z →
      Summable (fun u : ↥(goodMedium D ρ Z) => ‖initialRowIntegral D u.1 Z‖) ∧
      ∑' u : ↥(goodMedium D ρ Z), ‖initialRowIntegral D u.1 Z‖ ≤ C * Z ^ (717 / 2000 : ℝ) := by
  obtain ⟨C, hC, U₀, hU₀, hrow⟩ :=
    good_row_bound D A ρ hA hconv hρ (1 / 10000 : ℝ) (by norm_num)
  obtain ⟨K, hK, hKcard⟩ := rawDyad_finite_card D
  obtain ⟨Ca, hCa, hCaB⟩ :=
    DedekindZetaZeroFree.Quantitative.DyadicPowerSums.sum_dyadic_pos_interval ((1 : ℝ) + (1 / 25 + 1 / 10000))
      (by norm_num)
  obtain ⟨Cn, hCn, hCnB⟩ :=
    DedekindZetaZeroFree.Quantitative.DyadicPowerSums.sum_dyadic_neg_interval ((1 : ℝ) + -10) (by norm_num)
  refine ⟨K * C * Ca + K * C * Cn, by positivity, max 2 ((2 * U₀) ^ (5 : ℝ)),
    le_max_left _ _, fun Z hZ => ?_⟩
  have hZ2 : 2 ≤ Z := le_trans (le_max_left _ _) hZ
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hXU : U₀ ≤ Z ^ Scales.smallCutoffExponent / 2 := by
    have h1 : (2 * U₀) ^ (5 : ℝ) ≤ Z := le_trans (le_max_right _ _) hZ
    have h2 : ((2 * U₀) ^ (5 : ℝ)) ^ Scales.smallCutoffExponent ≤ Z ^ Scales.smallCutoffExponent :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1
        (by unfold Scales.smallCutoffExponent; norm_num)
    rw [← Real.rpow_mul (x := 2 * U₀) (by linarith)] at h2
    have h3 : (5 : ℝ) * Scales.smallCutoffExponent = 1 := by unfold Scales.smallCutoffExponent; norm_num
    rw [h3, Real.rpow_one] at h2
    linarith
  have hX1 : 1 ≤ Z ^ Scales.smallCutoffExponent / 2 := by linarith
  have hY : 1 ≤ Z ^ Scales.largeCutoffExponent :=
    Real.one_le_rpow hZ1 (by unfold Scales.largeCutoffExponent; norm_num)
  have hfin := goodMedium_finite D ρ Z
  obtain ⟨hsum, htsum⟩ := tsum_set_finite (goodMedium D ρ Z) hfin
    (fun u => ‖initialRowIntegral D u Z‖)
  refine ⟨hsum, le_trans (le_of_eq htsum) ?_⟩
  have hmaps : ∀ u ∈ hfin.toFinset,
      dyadIndex D u ∈ Finset.range (Nat.log 2 ⌊Z ^ Scales.largeCutoffExponent⌋₊ + 1) := by
    intro u hu
    have huG := hfin.mem_toFinset.1 hu
    rw [DedekindZetaZeroFree.Quantitative.DyadicPowerSums.mem_dyadicRange_iff hY]
    exact le_trans (dyadIndex_spec D u).1 huG.1.2.2
  have key : ∑ u ∈ hfin.toFinset, ‖initialRowIntegral D u Z‖ ≤
      ∑ k ∈ Finset.range (Nat.log 2 ⌊Z ^ Scales.largeCutoffExponent⌋₊ + 1),
        (if Z ^ Scales.smallCutoffExponent / 2 ≤ (2 : ℝ) ^ k then
          K * (2 : ℝ) ^ k * (C * (Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
              ((2 : ℝ) ^ k) ^ ((1 / 25 : ℝ) + 1 / 10000) +
            Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * ((2 : ℝ) ^ k) ^ (-(10 : ℝ))))
         else 0) := by
    refine le_trans (le_of_eq (Finset.sum_fiberwise_of_maps_to hmaps _).symm) ?_
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hXk : Z ^ Scales.smallCutoffExponent / 2 ≤ (2 : ℝ) ^ k
    · rw [if_pos hXk]
      have hrowk : ∀ u ∈ hfin.toFinset.filter (fun u => dyadIndex D u = k),
          ‖initialRowIntegral D u Z‖ ≤
            C * (Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
              ((2 : ℝ) ^ k) ^ ((1 / 25 : ℝ) + 1 / 10000) +
            Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * ((2 : ℝ) ^ k) ^ (-(10 : ℝ))) := by
        intro u hu
        obtain ⟨huT, huk⟩ := Finset.mem_filter.1 hu
        have huG := hfin.mem_toFinset.1 huT
        have hspec := dyadIndex_spec' D u
        rw [huk] at hspec
        have hexc : u ∉ DedekindZetaZeroFree.Quantitative.RawFixed.FixedData.rawExceptionalSet D ρ ((2 : ℝ) ^ k) := by
          have h := huG.2
          rw [huk] at h
          exact h
        exact hrow ((2 : ℝ) ^ k) (le_trans hXU hXk) u huG.1.1 hspec.1 hspec.2 hexc Z hZ1
      have hcard : ((hfin.toFinset.filter (fun u => dyadIndex D u = k)).card : ℝ) ≤
          K * (2 : ℝ) ^ k := by
        have hsub : ((hfin.toFinset.filter (fun u => dyadIndex D u = k) : Finset _) :
            Set (Frequency D.recipe)) ⊆ rawDyad D k := by
          intro u hu
          have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
          exact hu'.2
        have h1 := Set.ncard_le_ncard hsub (hKcard k).1
        rw [Set.ncard_coe_finset] at h1
        exact le_trans (Nat.cast_le.mpr h1) (hKcard k).2
      have hbk : 0 ≤ C * (Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
              ((2 : ℝ) ^ k) ^ ((1 / 25 : ℝ) + 1 / 10000) +
            Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * ((2 : ℝ) ^ k) ^ (-(10 : ℝ))) := by
        positivity
      calc ∑ u ∈ hfin.toFinset.filter (fun u => dyadIndex D u = k), ‖initialRowIntegral D u Z‖
          ≤ ∑ u ∈ hfin.toFinset.filter (fun u => dyadIndex D u = k),
            C * (Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
              ((2 : ℝ) ^ k) ^ ((1 / 25 : ℝ) + 1 / 10000) +
            Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * ((2 : ℝ) ^ k) ^ (-(10 : ℝ))) :=
            Finset.sum_le_sum hrowk
        _ = ((hfin.toFinset.filter (fun u => dyadIndex D u = k)).card : ℝ) *
            (C * (Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
              ((2 : ℝ) ^ k) ^ ((1 / 25 : ℝ) + 1 / 10000) +
            Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * ((2 : ℝ) ^ k) ^ (-(10 : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K * (2 : ℝ) ^ k * (C * (Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
              ((2 : ℝ) ^ k) ^ ((1 / 25 : ℝ) + 1 / 10000) +
            Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * ((2 : ℝ) ^ k) ^ (-(10 : ℝ)))) :=
            mul_le_mul_of_nonneg_right hcard hbk
    · rw [if_neg hXk]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro u hu
      exfalso
      obtain ⟨huT, huk⟩ := Finset.mem_filter.1 hu
      have huG := hfin.mem_toFinset.1 huT
      have hspec := dyadIndex_spec' D u
      rw [huk] at hspec
      have hq : Z ^ Scales.smallCutoffExponent < q D u := huG.1.2.1
      have hlt := not_le.mp hXk
      linarith [hspec.2]
  have h1 := hCaB (Z ^ Scales.smallCutoffExponent / 2) (Z ^ Scales.largeCutoffExponent) hY
  have h2 := hCnB (Z ^ Scales.smallCutoffExponent / 2) (Z ^ Scales.largeCutoffExponent) hX1
  rw [Finset.sum_filter] at h1 h2
  have hrhs : ∑ k ∈ Finset.range (Nat.log 2 ⌊Z ^ Scales.largeCutoffExponent⌋₊ + 1),
        (if Z ^ Scales.smallCutoffExponent / 2 ≤ (2 : ℝ) ^ k then
          K * (2 : ℝ) ^ k * (C * (Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
              ((2 : ℝ) ^ k) ^ ((1 / 25 : ℝ) + 1 / 10000) +
            Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) * ((2 : ℝ) ^ k) ^ (-(10 : ℝ))))
         else 0) =
      K * C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
        ∑ k ∈ Finset.range (Nat.log 2 ⌊Z ^ Scales.largeCutoffExponent⌋₊ + 1),
          (if Z ^ Scales.smallCutoffExponent / 2 ≤ (2 : ℝ) ^ k then
            ((2 : ℝ) ^ k) ^ ((1 : ℝ) + (1 / 25 + 1 / 10000)) else 0) +
      K * C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
        ∑ k ∈ Finset.range (Nat.log 2 ⌊Z ^ Scales.largeCutoffExponent⌋₊ + 1),
          (if Z ^ Scales.smallCutoffExponent / 2 ≤ (2 : ℝ) ^ k then
            ((2 : ℝ) ^ k) ^ ((1 : ℝ) + -10) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have e1 : ((2 : ℝ) ^ k) ^ ((1 : ℝ) + (1 / 25 + 1 / 10000)) =
        (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ ((1 / 25 : ℝ) + 1 / 10000) := by
      rw [Real.rpow_add hp (1 : ℝ) ((1 / 25 : ℝ) + 1 / 10000), Real.rpow_one]
    have e2 : ((2 : ℝ) ^ k) ^ ((1 : ℝ) + -10) =
        (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (-(10 : ℝ)) := by
      rw [Real.rpow_add hp (1 : ℝ) (-10), Real.rpow_one]
    split_ifs
    · rw [e1, e2]; ring
    · ring
  have hA1 : Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
      (Z ^ Scales.largeCutoffExponent) ^ ((1 : ℝ) + (1 / 25 + 1 / 10000)) ≤ Z ^ (717 / 2000 : ℝ) := by
    rw [← Real.rpow_mul hZ0.le, ← Real.rpow_add hZ0]
    refine Real.rpow_le_rpow_of_exponent_le hZ1 ?_
    norm_num [Scales.kernelExponent, Scales.xExponent, Scales.goodLine, Scales.wLine, Scales.zLine, Scales.smoothingExponent, Scales.yExponent,
      Scales.largeCutoffExponent]
  have hZ1W : Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) ≤ Z ^ (717 / 2000 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hZ1 ?_
    norm_num [Scales.kernelExponent, Scales.xExponent, Scales.rightLine, Scales.contourOffset, Scales.wLine, Scales.zLine, Scales.smoothingExponent,
      Scales.yExponent]
  have hXp : (Z ^ Scales.smallCutoffExponent / 2) ^ ((1 : ℝ) + -10) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  have hB1 : Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
      (Z ^ Scales.smallCutoffExponent / 2) ^ ((1 : ℝ) + -10) ≤ Z ^ (717 / 2000 : ℝ) := by
    have := mul_le_mul hZ1W hXp (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hZ0.le _)
    linarith
  have t1 := mul_le_mul_of_nonneg_left hA1 (by positivity : 0 ≤ K * C * Ca)
  have t2 := mul_le_mul_of_nonneg_left hB1 (by positivity : 0 ≤ K * C * Cn)
  calc ∑ u ∈ hfin.toFinset, ‖initialRowIntegral D u Z‖
      ≤ _ := key
    _ = _ := hrhs
    _ ≤ K * C * Z ^ (Scales.kernelExponent Scales.goodLine Scales.wLine Scales.zLine) *
          (Ca * (Z ^ Scales.largeCutoffExponent) ^ ((1 : ℝ) + (1 / 25 + 1 / 10000))) +
        K * C * Z ^ (Scales.kernelExponent Scales.rightLine Scales.wLine Scales.zLine) *
          (Cn * (Z ^ Scales.smallCutoffExponent / 2) ^ ((1 : ℝ) + -10)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ (K * C * Ca + K * C * Cn) * Z ^ (717 / 2000 : ℝ) := by nlinarith [t1, t2]

end

end DedekindZetaZeroFree.Quantitative.RawGoodRowsSum31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.FrequencyDecomposition
section






namespace DedekindZetaZeroFree.Quantitative.PoissonFrequencyDecomposition

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory PoissonKernel PoissonInitialBridge
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def rowIntegral (u : D.Row) (Z : ℝ) : ℂ :=
  comparisonVerticalIntegral 4 (fun ξ => wzIntegral D u ξ 4 2 Z)

def allowedIndices : Set (NormalizedProbe.MellinSeriesIndex D.recipe.probe) :=
  {i | ∃ u : D.Row, toProbeFrequency D u = i.1}

def omittedSum (Z : ℝ) : ℂ :=
  ∑' i : ↥(allowedIndices D)ᶜ, (2 * (Real.pi : ℂ))⁻¹ ^ 3 *
    ∫ t : ℝ × ℝ × ℝ, NormalizedProbe.initialTripleMellinSummand D.recipe.probe
      (Scales.xScale Z) (Scales.yScale Z) Z i.val t

private theorem exterior_countable'' : Countable D.recipe.A.Exterior := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have he := (DedekindZetaZeroFree.ProbeExteriorIdealCount.ideal_norm_summable F
    D.recipe.A.cS 2 (by norm_num)).countable_support
  have hall : Function.support (fun I : D.recipe.A.Exterior => (idealNorm I.val) ^ (-(2 : ℝ))) =
      Set.univ := by
    ext I
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (Real.rpow_pos_of_pos (D.recipe.A.exteriorNorm_pos I) _).ne'
  rw [hall] at he
  exact Set.countable_univ_iff.mp he

private theorem aIndex_countable'' :
    Countable (ExteriorSquarefreeIdeal D.recipe.A.cS × D.recipe.A.Exterior ×
      D.recipe.A.Exterior × D.recipe.A.Exterior) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI := exterior_countable'' D
  letI : Countable (ExteriorSquarefreeIdeal D.recipe.A.cS) := by
    change Countable {I : D.recipe.A.Exterior // Squarefree I.val}
    infer_instance
  infer_instance

private theorem integral_three'' {f : (ℝ × ℝ × ℝ) → ℂ} (hf : Integrable f) :
    (∫ t : ℝ × ℝ × ℝ, f t) =
      ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, f (x, y, z) := by
  rw [MeasureTheory.Measure.volume_eq_prod] at hf
  rw [MeasureTheory.Measure.volume_eq_prod, integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  rw [MeasureTheory.Measure.volume_eq_prod] at hx
  exact integral_prod _ hx

private theorem kernel_eq_sum' (Z : ℝ) (t : ℝ × ℝ × ℝ) :
    ∑' i : NormalizedProbe.MellinSeriesIndex D.recipe.probe,
        NormalizedProbe.initialTripleMellinSummand D.recipe.probe
          (Scales.xScale Z) (Scales.yScale Z) Z i t =
      NormalizedProbe.principalTripleMellinKernel D.recipe.A D.recipe.σ D.recipe.target
        D.recipe.traceBad D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z
        (NormalizedProbe.initialMellinPoint t).1 (NormalizedProbe.initialMellinPoint t).2.1
        (NormalizedProbe.initialMellinPoint t).2.2 := by
  dsimp [NormalizedProbe.initialTripleMellinSummand]
  rw [tsum_mul_left, NormalizedProbe.separatedSeries_eq_grouped D.recipe.probe]
  · rfl
  all_goals norm_num [NormalizedProbe.initialMellinPoint, Complex.mul_re]

private theorem Iscale_eq_whole' (Z : ℝ) (hZ : 0 < Z) :
    D.Iscale Z = (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ,
      ∑' i : NormalizedProbe.MellinSeriesIndex D.recipe.probe,
        NormalizedProbe.initialTripleMellinSummand D.recipe.probe
          (Scales.xScale Z) (Scales.yScale Z) Z i t := by
  have hX := Scales.xScale_pos Z hZ
  have hY := Scales.yScale_pos Z hZ
  have hwhole := (NormalizedProbe.tripleMellin_sum_integral_interchange D.recipe.probe
    (Scales.xScale Z) (Scales.yScale Z) Z hX hY hZ).1
  have hexact := NormalizedProbe.ExactTripleMellin.initial_order D.recipe.A D.recipe.σ
    D.recipe.target D.recipe.traceBad D.recipe.probe
    (NormalizedProbe.probe_exact_triple_mellin D.recipe.A D.recipe.σ D.recipe.target
      D.recipe.traceBad D.recipe.probe D.recipe.normalization)
    ⟨Scales.xScale Z, hX⟩ ⟨Scales.yScale Z, hY⟩ ⟨Z, hZ⟩
  change D.Iscale Z = _ at hexact
  rw [hexact, integral_three'' hwhole]
  congr 1
  · simp [NormalizedProbe.tripleMellinNormalization]
  · simp_rw [kernel_eq_sum' D Z]
    rfl

private theorem countable_mellin : Countable (NormalizedProbe.MellinSeriesIndex D.recipe.probe) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI : Countable D.recipe.A.R := by infer_instance
  letI := aIndex_countable'' D
  infer_instance

private theorem countable_row' : Countable D.Row := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  haveI : Countable D.recipe.A.R := by infer_instance
  exact (ActualRowCount.row_u_injective D).countable

private theorem norm_summable_pt (Z : ℝ) (t : ℝ × ℝ × ℝ) :
    Summable (fun i : NormalizedProbe.MellinSeriesIndex D.recipe.probe =>
      ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i t‖) := by
  have hd : NormalizedProbe.initialMellinPoint t ∈ NormalizedProbe.separatedSeriesDomain := by
    norm_num [NormalizedProbe.initialMellinPoint, NormalizedProbe.separatedSeriesDomain,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  have hn := (NormalizedProbe.separatedSeries_absolute_locallyUniform D.recipe.probe).1
    (NormalizedProbe.initialMellinPoint t) hd
  simpa only [NormalizedProbe.initialTripleMellinSummand, norm_mul] using
    hn.mul_left (‖NormalizedProbe.tripleMellinWeight D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z
      (NormalizedProbe.initialMellinPoint t).1
      (NormalizedProbe.initialMellinPoint t).2.1 (NormalizedProbe.initialMellinPoint t).2.2‖)

private theorem whole_integrable' (Z : ℝ) (hZ : 0 < Z) :
    Integrable (fun t : ℝ × ℝ × ℝ => ∑' i : NormalizedProbe.MellinSeriesIndex D.recipe.probe,
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i t) :=
  (NormalizedProbe.tripleMellin_sum_integral_interchange D.recipe.probe (Scales.xScale Z)
    (Scales.yScale Z) Z (Scales.xScale_pos Z hZ) (Scales.yScale_pos Z hZ) hZ).1

private theorem allowed_pt (Z : ℝ) (hZ : 0 < Z) (t : ℝ × ℝ × ℝ) :
    ∑' i : ↥(allowedIndices D), NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t = ∑' u : D.Row, initialRowIntegrand D u Z t := by
  have hs : Summable (fun i : NormalizedProbe.MellinSeriesIndex D.recipe.probe =>
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z i t) :=
    (norm_summable_pt D Z t).of_norm
  let g : D.Row × (ExteriorSquarefreeIdeal D.recipe.A.cS × D.recipe.A.Exterior ×
      D.recipe.A.Exterior × D.recipe.A.Exterior) → NormalizedProbe.MellinSeriesIndex D.recipe.probe :=
    fun p => (toProbeFrequency D p.1, p.2)
  have hg : Function.Injective g := by
    intro a b h
    have h' : (toProbeFrequency D a.1, a.2) = (toProbeFrequency D b.1, b.2) := h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    exact Prod.ext (toProbeFrequency_injective D h1) h2
  have hsupp : Function.support ((allowedIndices D).indicator fun i =>
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z i t) ⊆
      Set.range g := by
    intro i hi
    have hmem : i ∈ allowedIndices D := by
      by_contra h
      exact hi (Set.indicator_of_notMem h _)
    obtain ⟨u, hu⟩ := hmem
    exact ⟨(u, i.2), Prod.ext hu rfl⟩
  have hsum2 : Summable (fun p => (allowedIndices D).indicator (fun i =>
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z i t)
      (g p)) :=
    (hs.indicator _).comp_injective hg
  rw [tsum_subtype (allowedIndices D) (fun i =>
    NormalizedProbe.initialTripleMellinSummand D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z i t)]
  rw [← hg.tsum_eq hsupp, hsum2.tsum_prod' (fun u => hsum2.prod_factor u)]
  refine tsum_congr fun u => ?_
  rw [rowIntegrand_eq_tsum D u Z hZ t]
  refine tsum_congr fun a => ?_
  rw [Set.indicator_of_mem (show g (u, a) ∈ allowedIndices D from ⟨u, rfl⟩)]

private theorem split_pt (Z : ℝ) (hZ : 0 < Z) (t : ℝ × ℝ × ℝ) :
    ∑' i : ↥(allowedIndices D), NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t +
      ∑' i : ↥(allowedIndices D)ᶜ, NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t =
    ∑' i : NormalizedProbe.MellinSeriesIndex D.recipe.probe,
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z i t := by
  have hs : Summable (fun i : NormalizedProbe.MellinSeriesIndex D.recipe.probe =>
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z i t) :=
    (norm_summable_pt D Z t).of_norm
  exact (hs.subtype _).tsum_add_tsum_compl (hs.subtype _)

theorem Iscale_eq_rows_add_omitted (Z : ℝ) (hZ : 0 < Z) :
    (∀ u : D.Row, Integrable (initialRowIntegrand D u Z)) ∧
    Summable (fun u : D.Row => ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖) ∧
    (∀ u : D.Row, rowIntegral D u Z =
      (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, initialRowIntegrand D u Z t) ∧
    Summable (fun u : D.Row => rowIntegral D u Z) ∧
    Summable (fun i : ↥(allowedIndices D)ᶜ => ∫ t : ℝ × ℝ × ℝ,
      ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t‖) ∧
    Summable (fun i : ↥(allowedIndices D)ᶜ => (2 * (Real.pi : ℂ))⁻¹ ^ 3 *
      ∫ t : ℝ × ℝ × ℝ, NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t) ∧
    Integrable (fun t : ℝ × ℝ × ℝ => ∑' i : ↥(allowedIndices D)ᶜ,
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t) ∧
    omittedSum D Z = (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, ∑' i : ↥(allowedIndices D)ᶜ,
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t ∧
    D.Iscale Z = ∑' u : D.Row, rowIntegral D u Z + omittedSum D Z := by
  letI := countable_mellin D
  letI := countable_row' D
  have hint : ∀ u : D.Row, Integrable (initialRowIntegrand D u Z) :=
    fun u => rowIntegrand_integrable D u Z hZ
  have hnorm : Summable (fun u : D.Row => ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖) :=
    rowIntegrand_norm_summable D Z hZ
  obtain ⟨-, hmint, hmsum⟩ := initial_majorant D Z hZ
  have hwhole := whole_integrable' D Z hZ
  have hA : Integrable (fun t : ℝ × ℝ × ℝ => ∑' u : D.Row, initialRowIntegrand D u Z t) :=
    (integrable_tsum_norm_bound (fun u => initialRowIntegrand D u Z) hint hnorm).1
  have hO : Integrable (fun t : ℝ × ℝ × ℝ => ∑' i : ↥(allowedIndices D)ᶜ,
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t) := by
    have hfun : (fun t : ℝ × ℝ × ℝ => ∑' i : ↥(allowedIndices D)ᶜ,
        NormalizedProbe.initialTripleMellinSummand D.recipe.probe
          (Scales.xScale Z) (Scales.yScale Z) Z i.val t) =
        fun t => (∑' i : NormalizedProbe.MellinSeriesIndex D.recipe.probe,
          NormalizedProbe.initialTripleMellinSummand D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z i t)
          - ∑' u : D.Row, initialRowIntegrand D u Z t := by
      funext t
      have h1 := split_pt D Z hZ t
      rw [allowed_pt D Z hZ t] at h1
      linear_combination h1
    rw [hfun]
    exact hwhole.sub hA
  have hGO : ∀ t : ℝ × ℝ × ℝ, (∑' i : NormalizedProbe.MellinSeriesIndex D.recipe.probe,
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z i t) =
      (∑' u : D.Row, initialRowIntegrand D u Z t) + ∑' i : ↥(allowedIndices D)ᶜ,
        NormalizedProbe.initialTripleMellinSummand D.recipe.probe
          (Scales.xScale Z) (Scales.yScale Z) Z i.val t := fun t => by
    have h1 := split_pt D Z hZ t
    rw [allowed_pt D Z hZ t] at h1
    exact h1.symm
  have hIsplit : ∫ t : ℝ × ℝ × ℝ, ∑' i : NormalizedProbe.MellinSeriesIndex D.recipe.probe,
      NormalizedProbe.initialTripleMellinSummand D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z i t =
      (∫ t : ℝ × ℝ × ℝ, ∑' u : D.Row, initialRowIntegrand D u Z t) +
        ∫ t : ℝ × ℝ × ℝ, ∑' i : ↥(allowedIndices D)ᶜ,
          NormalizedProbe.initialTripleMellinSummand D.recipe.probe
            (Scales.xScale Z) (Scales.yScale Z) Z i.val t := by
    rw [← integral_add hA hO]
    exact integral_congr_ae (Filter.Eventually.of_forall hGO)
  have h3 : ∀ u : D.Row, rowIntegral D u Z =
      (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, initialRowIntegrand D u Z t := by
    intro u
    rw [integral_three'' (hint u)]
    simp only [rowIntegral, comparisonVerticalIntegral, wzIntegral, initialRowIntegrand,
      integral_const_mul, Complex.ofReal_ofNat]
    ring
  have hsumrow : Summable (fun u : D.Row => rowIntegral D u Z) := by
    have h1 : Summable (fun u : D.Row => (2 * (Real.pi : ℂ))⁻¹ ^ 3 *
        ∫ t : ℝ × ℝ × ℝ, initialRowIntegrand D u Z t) := by
      refine (hnorm.mul_left ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖).of_norm_bounded (fun u => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
    have hfun : (fun u : D.Row => rowIntegral D u Z) = fun u : D.Row =>
        (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, initialRowIntegrand D u Z t := funext h3
    rw [hfun]
    exact h1
  have hOsum : Summable (fun i : ↥(allowedIndices D)ᶜ => ∫ t : ℝ × ℝ × ℝ,
      ‖NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t‖) := hmsum.subtype _
  have hOsum' : Summable (fun i : ↥(allowedIndices D)ᶜ => (2 * (Real.pi : ℂ))⁻¹ ^ 3 *
      ∫ t : ℝ × ℝ × ℝ, NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t) := by
    refine (hOsum.mul_left ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖).of_norm_bounded (fun i => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  have hOmit : omittedSum D Z = (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ,
      ∑' i : ↥(allowedIndices D)ᶜ, NormalizedProbe.initialTripleMellinSummand D.recipe.probe
        (Scales.xScale Z) (Scales.yScale Z) Z i.val t := by
    unfold omittedSum
    rw [tsum_mul_left, integral_tsum_of_summable_integral_norm
      (fun i : ↥(allowedIndices D)ᶜ => hmint i.val) hOsum]
  have hsumU : ∑' u : D.Row, rowIntegral D u Z =
      (2 * (Real.pi : ℂ))⁻¹ ^ 3 * ∫ t : ℝ × ℝ × ℝ, ∑' u : D.Row, initialRowIntegrand D u Z t := by
    rw [tsum_congr h3, tsum_mul_left, integral_tsum_of_summable_integral_norm hint hnorm]
  refine ⟨hint, hnorm, h3, hsumrow, hOsum, hOsum', hO, hOmit, ?_⟩
  rw [Iscale_eq_whole' D Z hZ, hsumU, hOmit, hIsplit]
  ring

end

end DedekindZetaZeroFree.Quantitative.PoissonFrequencyDecomposition

end
