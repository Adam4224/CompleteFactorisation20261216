-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0434
public import DZ436.P0678
public import DZ436.P0679
public import DZ436.P0685
public import DZ436.P0672
public import DZ436.P0683

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.LargeFrequencyShift
section








namespace DedekindZetaZeroFree.Quantitative.LargeRowShift

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel MeasureTheory Set Filter Complex
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem K_analytic_z (u : D.Row) (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ) (hξ : ξ.re = 4)
    (hw : w.re = 4) :
    AnalyticOnNhd ℂ (fun z : ℂ => K D u ξ w z Z) {z : ℂ | 1 / 6 < z.re} := by
  have hq0 : 0 < D.q u := PoissonInitialBridge.q_pos D u
  have hopen : IsOpen {z : ℂ | 1 / 6 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro z hz
  have hz' : (1 / 6 : ℝ) < z.re := hz
  apply DifferentiableAt.differentiableWithinAt
  have hmem : ((ξ, w, z) : EulerDomain.Coordinates) ∈ EulerDomain.OmegaStar := by
    show 0 < ξ.re ∧ 0 < w.re ∧ 0 < z.re ∧ 1 < 6 * z.re + w.re ∧ 1 < ξ.re + 6 * z.re ∧
      1 < ξ.re + w.re ∧ 2 < ξ.re + w.re + 6 * z.re ∧ 5 < 6 * ξ.re + 6 * z.re ∧
      1 / 2 < ξ.re ∧ 2 < 3 * ξ.re ∧ 5 / 2 < 3 * ξ.re + w.re
    rw [hξ, hw]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hHu : DifferentiableAt ℂ (fun z : ℂ => EulerDomain.Hu D u ξ w z) z := by
    have h1 := (EulerDomain.Hu_normal_convergence D u).2.2.1
    have h2 : DifferentiableAt ℂ
        (fun p : EulerDomain.Coordinates => EulerDomain.Hu D u p.1 p.2.1 p.2.2) (ξ, w, z) :=
      h1.differentiableAt (EulerDomain.OmegaStar_isOpen.mem_nhds hmem)
    have h3 : DifferentiableAt ℂ (fun z : ℂ => ((ξ, w, z) : EulerDomain.Coordinates)) z :=
      (differentiableAt_const ξ).prodMk ((differentiableAt_const w).prodMk differentiableAt_id)
    exact h2.comp z h3
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hqc : (D.q u : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hzeta : DifferentiableAt ℂ (fun z : ℂ => D.zetaSCont (6 * z)) z := by
    have hs : (6 : ℂ) * z ∈ ({s : ℂ | 0 < s.re} \ {1} : Set ℂ) := by
      refine ⟨?_, ?_⟩
      · show 0 < ((6 : ℂ) * z).re
        have : ((6 : ℂ) * z).re = 6 * z.re := by simp
        rw [this]; linarith
      · intro h
        have h' := congrArg Complex.re (show (6 : ℂ) * z = 1 from h)
        have : ((6 : ℂ) * z).re = 6 * z.re := by simp
        rw [this] at h'
        simp at h'
        linarith
    exact ((RightHeckeBounds.zetaSCont_analyticOnNhd D) _ hs).differentiableAt.comp z
      (by fun_prop)
  have hM : DifferentiableAt ℂ D.M z :=
    D.M_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (0 : ℝ) < z.re by linarith))
  simp only [K, kernelWith, rowFactor]
  refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.mul
    (DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) hM) (differentiableAt_const _)) ?_) ?_
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hZc)
  · fun_prop
  · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hqc)
  · exact DifferentiableAt.mul (DifferentiableAt.div_const
      (DifferentiableAt.mul hzeta (differentiableAt_const _)) _) hHu

private lemma exp_norm_bound (ξ : ℂ) (v s B : ℝ) (hB : (ξ.re + v - 1) ^ 2 ≤ B) :
    ‖Complex.exp ((ξ + ((v : ℂ) + (s : ℂ) * I) - 1) ^ 2)‖ ≤
      Real.exp B * Real.exp (-(ξ.im + s) ^ 2) := by
  rw [Complex.norm_exp]
  have hre : ((ξ + ((v : ℂ) + (s : ℂ) * I) - 1) ^ 2).re =
      (ξ.re + v - 1) ^ 2 - (ξ.im + s) ^ 2 := by
    simp [pow_two] <;> ring
  rw [hre, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma key_ineq (A B Cc s : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ Cc)
    (hAs : A ≤ (1 + |s|) * Cc) :
    Real.exp (-s ^ 2) * ((Cc ^ 4)⁻¹ * (B ^ 2)⁻¹) ≤
      2 * ((A ^ 2)⁻¹ * ((B ^ 2)⁻¹ * (Cc ^ 2)⁻¹)) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hC0 : 0 < Cc := by linarith
  have he : Real.exp (-s ^ 2) * (1 + |s|) ^ 2 ≤ 2 := by
    have h1 : (1 + |s|) ^ 2 ≤ 2 * Real.exp (s ^ 2) := by
      have := Real.add_one_le_exp (s ^ 2)
      nlinarith [sq_abs s, abs_nonneg s, sq_nonneg (|s| - 1)]
    calc Real.exp (-s ^ 2) * (1 + |s|) ^ 2 ≤ Real.exp (-s ^ 2) * (2 * Real.exp (s ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 2 := by rw [mul_left_comm, ← Real.exp_add]; simp
  have hA2 : A ^ 2 ≤ ((1 + |s|) * Cc) ^ 2 := pow_le_pow_left₀ (by linarith) hAs 2
  have h2 : Real.exp (-s ^ 2) * A ^ 2 ≤ 2 * Cc ^ 2 := by
    calc Real.exp (-s ^ 2) * A ^ 2 ≤ Real.exp (-s ^ 2) * (((1 + |s|) * Cc) ^ 2) :=
          mul_le_mul_of_nonneg_left hA2 (Real.exp_pos _).le
      _ = (Real.exp (-s ^ 2) * (1 + |s|) ^ 2) * Cc ^ 2 := by ring
      _ ≤ 2 * Cc ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
  have e1 : Real.exp (-s ^ 2) * ((Cc ^ 4)⁻¹ * (B ^ 2)⁻¹) = Real.exp (-s ^ 2) / (Cc ^ 4 * B ^ 2) := by
    rw [div_eq_mul_inv, mul_inv]
  have e2 : 2 * ((A ^ 2)⁻¹ * ((B ^ 2)⁻¹ * (Cc ^ 2)⁻¹)) = 2 / (A ^ 2 * (B ^ 2 * Cc ^ 2)) := by
    rw [div_eq_mul_inv, mul_inv, mul_inv]
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.exp (-s ^ 2) * (A ^ 2 * (B ^ 2 * Cc ^ 2))
      = (Real.exp (-s ^ 2) * A ^ 2) * (B ^ 2 * Cc ^ 2) := by ring
    _ ≤ (2 * Cc ^ 2) * (B ^ 2 * Cc ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * (Cc ^ 4 * B ^ 2) := by ring

private lemma hI_inv_sq : Integrable (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹) := by
  have h0 : Integrable (fun x : ℝ => (1 + |x|) ^ (-2 : ℝ)) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
    simpa [Real.norm_eq_abs] using this
  refine h0.congr (Filter.Eventually.of_forall fun x => ?_)
  show (1 + |x|) ^ (-2 : ℝ) = ((1 + |x|) ^ 2)⁻¹
  rw [Real.rpow_neg (by positivity), Real.rpow_two]

private theorem K_bound_explicit (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : D.Row) (Z : ℝ), 2 ≤ Z → ∀ σ ∈ Icc (2 : ℝ) Scales.tailShift,
      ∀ t : ℝ × ℝ × ℝ,
        ‖K D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
            ((σ : ℂ) + (t.2.2 : ℂ) * I) Z‖ ≤
          Z ^ (Scales.kernelExponent 4 4 σ) * D.q u ^ (-σ + ε) *
            (c * (((1 + |t.1|) ^ 2)⁻¹ * (((1 + |t.2.1|) ^ 2)⁻¹ * ((1 + |t.2.2|) ^ 2)⁻¹))) := by
  obtain ⟨Cz, hCz0, hCz⟩ := RightHeckeBounds.zetaSCont_norm_le_right D 2 (by norm_num)
  obtain ⟨Cp, hCp0, hCp⟩ := RightHeckeBounds.Lpsi_norm_le_right D 2 (by norm_num)
  obtain ⟨Cl, hCl0, hCl⟩ := RightHeckeBounds.Llam_inv_norm_le_right D 2 (by norm_num)
  obtain ⟨CH, hCH0, hCH⟩ := EulerSubpower.Hu_subpower_boxes D ε hε
  obtain ⟨CM, hCM⟩ := D.M_vertical_decay 2 Scales.tailShift (by norm_num)
    (by norm_num [Scales.tailShift]) 4
  obtain ⟨CW, hCW⟩ := D.W1Hat_vertical_decay 4 4 le_rfl 2
  refine ⟨2 * Real.exp ((Scales.tailShift + 3) ^ 2) * |CM| * |CW| * Cz * Cp * Cl * CH,
    by positivity, ?_⟩
  intro u Z hZ σ hσ t
  have hZ0 : 0 < Z := by linarith
  have hq0 : 0 < D.q u := PoissonInitialBridge.q_pos D u
  have hσ1 : 2 ≤ σ := hσ.1
  have hσ2 : σ ≤ Scales.tailShift := hσ.2
  obtain ⟨t1, t2, t3⟩ := t
  dsimp only
  have hK := RowKernelGrowth.K_norm_eq D u hq0 ((4 : ℂ) + (t1 : ℂ) * I) σ 4 (t3, t2) Z hZ0
  dsimp only at hK
  simp only [Complex.ofReal_ofNat] at hK
  have hre1 : ((4 : ℂ) + (t1 : ℂ) * I).re = 4 := by simp
  have him1 : ((4 : ℂ) + (t1 : ℂ) * I).im = t1 := by simp
  have hw : ((4 : ℂ) + (t2 : ℂ) * I).re = 4 := by simp
  have hzre : ((σ : ℂ) + (t3 : ℂ) * I).re = σ := by simp
  have hzim : ((σ : ℂ) + (t3 : ℂ) * I).im = t3 := by simp
  rw [hre1] at hK
  rw [hK]
  have hE : Scales.kernelExponent 4 4 σ = Scales.xExponent / 2 + 4 - 1 + Scales.smoothingExponent * σ + Scales.yExponent * (4 - 1) := rfl
  rw [hE]

  have hrf : ‖rowFactor D u ((4 : ℂ) + (t1 : ℂ) * I) ((4 : ℂ) + (t2 : ℂ) * I)
      ((σ : ℂ) + (t3 : ℂ) * I)‖ ≤ Cz * Cp * Cl * (CH * D.q u ^ ε) := by
    have e : ‖rowFactor D u ((4 : ℂ) + (t1 : ℂ) * I) ((4 : ℂ) + (t2 : ℂ) * I)
        ((σ : ℂ) + (t3 : ℂ) * I)‖ =
        ‖D.zetaSCont (6 * ((σ : ℂ) + (t3 : ℂ) * I))‖ * ‖D.Lpsi u ((4 : ℂ) + (t2 : ℂ) * I)‖ *
          ‖(D.Llam u ((4 : ℂ) + (t1 : ℂ) * I))⁻¹‖ *
          ‖EulerDomain.Hu D u ((4 : ℂ) + (t1 : ℂ) * I) ((4 : ℂ) + (t2 : ℂ) * I)
            ((σ : ℂ) + (t3 : ℂ) * I)‖ := by
      unfold rowFactor
      simp only [div_eq_mul_inv, norm_mul]
    have h6 : (6 * ((σ : ℂ) + (t3 : ℂ) * I)).re = 6 * σ := by simp
    have hz1 := hCz (6 * ((σ : ℂ) + (t3 : ℂ) * I)) (by rw [h6]; linarith)
    have hp1 := hCp u ((4 : ℂ) + (t2 : ℂ) * I) (by rw [hw]; norm_num)
    have hl1 := hCl u ((4 : ℂ) + (t1 : ℂ) * I) (by rw [hre1]; norm_num)
    have hp : (((4 : ℂ) + (t1 : ℂ) * I, (4 : ℂ) + (t2 : ℂ) * I, (σ : ℂ) + (t3 : ℂ) * I) :
        EulerDomain.Coordinates) ∈ EulerDomain.boxes := by
      refine Or.inr ?_
      show Scales.rightLine ≤ ((4 : ℂ) + (t1 : ℂ) * I).re ∧ (1 : ℝ) ≤ ((4 : ℂ) + (t2 : ℂ) * I).re ∧
        (1 / 20 : ℝ) ≤ ((σ : ℂ) + (t3 : ℂ) * I).re
      rw [hre1, hw, hzre]
      refine ⟨?_, by norm_num, by linarith⟩
      norm_num [Scales.rightLine, Scales.contourOffset]
    have hH := (hCH u _ hp).2
    rw [e]
    have hB : 0 ≤ Cz * Cp * Cl := by positivity
    calc _ ≤ Cz * Cp * Cl * (CH * D.q u ^ ε) :=
          mul_le_mul (mul_le_mul (mul_le_mul hz1 hp1 (norm_nonneg _) hCz0.le) hl1
            (norm_nonneg _) (by positivity)) hH (norm_nonneg _) hB
      _ = _ := rfl

  have hex := exp_norm_bound ((4 : ℂ) + (t1 : ℂ) * I) σ t3 ((Scales.tailShift + 3) ^ 2)
    (by rw [hre1]; nlinarith)
  rw [him1] at hex
  have hMb := hCM ((σ : ℂ) + (t3 : ℂ) * I) (by rw [hzre]; exact hσ1) (by rw [hzre]; exact hσ2)
  rw [hzim] at hMb
  have hWb := hCW ((4 : ℂ) + (t2 : ℂ) * I) (by rw [hw]) (by rw [hw])
  have hwim : ((4 : ℂ) + (t2 : ℂ) * I).im = t2 := by simp
  rw [hwim] at hWb
  have hMn : ‖D.M ((σ : ℂ) + (t3 : ℂ) * I)‖ ≤ |CM| * ((1 + |t3|) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have := mul_comm ‖D.M ((σ : ℂ) + (t3 : ℂ) * I)‖ ((1 + |t3|) ^ 4)
    linarith [le_abs_self CM]
  have hWn : ‖D.W1Hat ((4 : ℂ) + (t2 : ℂ) * I)‖ ≤ |CW| * ((1 + |t2|) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have := mul_comm ‖D.W1Hat ((4 : ℂ) + (t2 : ℂ) * I)‖ ((1 + |t2|) ^ 2)
    linarith [le_abs_self CW]
  have hpeet : 1 + |t1| ≤ (1 + |t1 + t3|) * (1 + |t3|) := by
    have h : |t1| ≤ |t1 + t3| + |t3| := by
      rcases abs_cases t1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases abs_cases (t1 + t3) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rcases abs_cases t3 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;> linarith
    nlinarith [abs_nonneg (t1 + t3), abs_nonneg t3, mul_nonneg (abs_nonneg (t1 + t3)) (abs_nonneg t3)]
  have hkey := key_ineq (1 + |t1|) (1 + |t2|) (1 + |t3|) (t1 + t3)
    (by linarith [abs_nonneg t1]) (by linarith [abs_nonneg t2]) (by linarith [abs_nonneg t3])
    hpeet
  have hwm : WeightConvolution.weightModulus D ((4 : ℂ) + (t1 : ℂ) * I) σ 4 (t3, t2) ≤
      (2 * Real.exp ((Scales.tailShift + 3) ^ 2) * |CM| * |CW|) *
        (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + |t3|) ^ 2)⁻¹)) := by
    unfold WeightConvolution.weightModulus
    dsimp only
    simp only [Complex.ofReal_ofNat]
    rw [norm_mul, norm_mul]
    calc _ ≤ (Real.exp ((Scales.tailShift + 3) ^ 2) * Real.exp (-(t1 + t3) ^ 2)) *
          (|CM| * ((1 + |t3|) ^ 4)⁻¹) * (|CW| * ((1 + |t2|) ^ 2)⁻¹) :=
          mul_le_mul (mul_le_mul hex hMn (norm_nonneg _) (by positivity)) hWn
            (norm_nonneg _) (by positivity)
      _ = (Real.exp ((Scales.tailShift + 3) ^ 2) * |CM| * |CW|) *
          (Real.exp (-(t1 + t3) ^ 2) * (((1 + |t3|) ^ 4)⁻¹ * ((1 + |t2|) ^ 2)⁻¹)) := by ring
      _ ≤ (Real.exp ((Scales.tailShift + 3) ^ 2) * |CM| * |CW|) *
          (2 * (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + |t3|) ^ 2)⁻¹))) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = _ := by ring
  calc _ ≤ Z ^ (Scales.xExponent / 2 + 4 - 1 + Scales.smoothingExponent * σ + Scales.yExponent * (4 - 1)) * D.q u ^ (-σ) *
        ((2 * Real.exp ((Scales.tailShift + 3) ^ 2) * |CM| * |CW|) *
          (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + |t3|) ^ 2)⁻¹))) *
        (Cz * Cp * Cl * (CH * D.q u ^ ε)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwm (by positivity)) hrf (norm_nonneg _)
          (by positivity)
    _ = _ := by rw [Real.rpow_add hq0]; ring

private lemma mem_OmegaStar_line (p : EulerDomain.Coordinates) (h1 : p.1.re = 4)
    (h2 : p.2.1.re = 4) (h3 : 1 / 6 < p.2.2.re) : p ∈ EulerDomain.OmegaStar := by
  show 0 < p.1.re ∧ 0 < p.2.1.re ∧ 0 < p.2.2.re ∧ 1 < 6 * p.2.2.re + p.2.1.re ∧
    1 < p.1.re + 6 * p.2.2.re ∧ 1 < p.1.re + p.2.1.re ∧ 2 < p.1.re + p.2.1.re + 6 * p.2.2.re ∧
    5 < 6 * p.1.re + 6 * p.2.2.re ∧ 1 / 2 < p.1.re ∧ 2 < 3 * p.1.re ∧
    5 / 2 < 3 * p.1.re + p.2.1.re
  rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem re_facts (t : ℝ × ℝ × ℝ) :
    ((4 : ℂ) + (t.1 : ℂ) * I).re = 4 ∧ ((4 : ℂ) + (t.2.1 : ℂ) * I).re = 4 ∧
    (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I).re = Scales.tailShift ∧
    (6 * (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I)).re = 6 * Scales.tailShift := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

private theorem cont_M (u : D.Row) :
    Continuous fun t : ℝ × ℝ × ℝ => D.M (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) := by
  have hR0 : (0 : ℝ) < Scales.tailShift := by norm_num [Scales.tailShift]
  refine D.M_differentiableOn.continuousOn.comp_continuous (by fun_prop) (fun t => ?_)
  have := (re_facts t).2.2.1
  show 0 < (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I).re
  rw [this]; exact hR0

private theorem meas_W :
    Measurable fun t : ℝ × ℝ × ℝ => D.W1Hat ((4 : ℂ) + (t.2.1 : ℂ) * I) :=
  (PrincipalMellinComparison.principal_real_weight_measurable D.recipe).comp
    (Continuous.measurable (by fun_prop))

private theorem cont_zeta :
    Continuous fun t : ℝ × ℝ × ℝ =>
      D.zetaSCont (6 * (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I)) := by
  refine (RightHeckeBounds.zetaSCont_analyticOnNhd D).continuousOn.comp_continuous
      (by fun_prop) (fun t => ?_)
  have h6 := (re_facts t).2.2.2
  refine ⟨?_, ?_⟩
  · show 0 < (6 * (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I)).re
    rw [h6]; norm_num [Scales.tailShift]
  · intro h
    have h1 : (6 * (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I)) = 1 := h
    have h2 := congrArg Complex.re h1
    rw [h6] at h2
    norm_num [Scales.tailShift] at h2

private theorem cont_Lpsi (u : D.Row) :
    Continuous fun t : ℝ × ℝ × ℝ => D.Lpsi u ((4 : ℂ) + (t.2.1 : ℂ) * I) := by
  refine (D.Lpsi_analyticOnNhd u).continuousOn.comp_continuous (by fun_prop) (fun t => ?_)
  have h4 := (re_facts t).2.1
  refine ⟨?_, ?_⟩
  · show 0 < ((4 : ℂ) + (t.2.1 : ℂ) * I).re
    rw [h4]; norm_num
  · intro h
    have h1 : ((4 : ℂ) + (t.2.1 : ℂ) * I) = 1 := h
    have h2 := congrArg Complex.re h1
    rw [h4] at h2
    norm_num at h2

private theorem cont_Llam (u : D.Row) :
    Continuous fun t : ℝ × ℝ × ℝ => D.Llam u ((4 : ℂ) + (t.1 : ℂ) * I) := by
  refine (D.Llam_analyticOnNhd u).continuousOn.comp_continuous (by fun_prop) (fun t => ?_)
  have h4 := (re_facts t).1
  refine ⟨?_, ?_⟩
  · show 0 < ((4 : ℂ) + (t.1 : ℂ) * I).re
    rw [h4]; norm_num
  · intro h
    have h1 : ((4 : ℂ) + (t.1 : ℂ) * I) = 1 := h
    have h2 := congrArg Complex.re h1
    rw [h4] at h2
    norm_num at h2

private theorem cont_Hu (u : D.Row) :
    Continuous fun t : ℝ × ℝ × ℝ =>
      EulerDomain.Hu D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
        (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) := by
  have hc : Continuous fun t : ℝ × ℝ × ℝ =>
      (((4 : ℂ) + (t.1 : ℂ) * I, (4 : ℂ) + (t.2.1 : ℂ) * I,
        ((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) : EulerDomain.Coordinates) := by fun_prop
  have hHu := (EulerDomain.Hu_normal_convergence D u).2.2.1.continuousOn
  have hmem : ∀ t : ℝ × ℝ × ℝ, (((4 : ℂ) + (t.1 : ℂ) * I, (4 : ℂ) + (t.2.1 : ℂ) * I,
        ((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) : EulerDomain.Coordinates) ∈
        EulerDomain.OmegaStar := by
    intro t
    obtain ⟨h1, h2, h3, -⟩ := re_facts t
    refine mem_OmegaStar_line _ h1 h2 ?_
    show 1 / 6 < (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I).re
    rw [h3]; norm_num [Scales.tailShift]
  have hcomp : Continuous ((fun p : EulerDomain.Coordinates =>
      EulerDomain.Hu D u p.1 p.2.1 p.2.2) ∘ fun t : ℝ × ℝ × ℝ =>
      (((4 : ℂ) + (t.1 : ℂ) * I, (4 : ℂ) + (t.2.1 : ℂ) * I,
        ((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) : EulerDomain.Coordinates)) :=
    hHu.comp_continuous hc hmem
  exact hcomp

private theorem K_measurable_R (u : D.Row) (Z : ℝ) (hZ : 0 < Z) :
    Measurable (fun t : ℝ × ℝ × ℝ =>
      K D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
        (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z) := by
  have hq0 : 0 < D.q u := PoissonInitialBridge.q_pos D u
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hqc : (D.q u : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have f1 : Measurable fun t : ℝ × ℝ × ℝ => (Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) +
      ((4 : ℂ) + (t.1 : ℂ) * I) - 1 + (Scales.smoothingExponent : ℂ) * (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) +
      (Scales.yExponent : ℂ) * (((4 : ℂ) + (t.2.1 : ℂ) * I) - 1)) :=
    (Continuous.const_cpow (by fun_prop) (Or.inl hZc)).measurable
  have f2 : Measurable fun t : ℝ × ℝ × ℝ => Complex.exp
      ((((4 : ℂ) + (t.1 : ℂ) * I) + (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) - 1) ^ 2) :=
    Continuous.measurable (by fun_prop)
  have f3 : Measurable fun t : ℝ × ℝ × ℝ =>
      (D.q u : ℂ) ^ (-(((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I)) :=
    (Continuous.const_cpow (by fun_prop) (Or.inl hqc)).measurable
  have f4 : Measurable fun t : ℝ × ℝ × ℝ =>
      D.zetaSCont (6 * (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I)) * D.Lpsi u ((4 : ℂ) + (t.2.1 : ℂ) * I) /
        D.Llam u ((4 : ℂ) + (t.1 : ℂ) * I) *
      EulerDomain.Hu D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
        (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) :=
    Measurable.mul (Measurable.div (Measurable.mul (cont_zeta D).measurable
      (cont_Lpsi D u).measurable) (cont_Llam D u).measurable) (cont_Hu D u).measurable
  exact ((((f1.mul f2).mul (cont_M D u).measurable).mul (meas_W D)).mul f3).mul f4

theorem K_majorant_right (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      ∀ (u : D.Row) (Z : ℝ), 2 ≤ Z → ∀ σ ∈ Icc (2 : ℝ) Scales.tailShift, ∀ t : ℝ × ℝ × ℝ,
        ‖K D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
            ((σ : ℂ) + (t.2.2 : ℂ) * I) Z‖ ≤
          Z ^ (Scales.kernelExponent 4 4 σ) * D.q u ^ (-σ + ε) * g t := by
  obtain ⟨c, hc, h⟩ := K_bound_explicit D ε hε
  refine ⟨fun t => c * (((1 + |t.1|) ^ 2)⁻¹ * (((1 + |t.2.1|) ^ 2)⁻¹ *
    ((1 + |t.2.2|) ^ 2)⁻¹)), ?_, fun p => by positivity, ?_⟩
  · exact (hI_inv_sq.mul_prod (hI_inv_sq.mul_prod hI_inv_sq)).const_mul c
  · intro u Z hZ σ hσ t
    exact h u Z hZ σ hσ t

theorem K_integrable_line (u : D.Row) (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ) (hξ : ξ.re = 4)
    (hw : w.re = 4) (σ : ℝ) (hσ : σ ∈ Icc (2 : ℝ) Scales.tailShift) :
    Integrable (fun t : ℝ => K D u ξ w ((σ : ℂ) + (t : ℂ) * I) Z) := by
  obtain ⟨c, hc, h⟩ := K_bound_explicit D 1 one_pos
  have hZ0 : 0 < Z := by linarith
  have hσ1 : 2 ≤ σ := hσ.1
  obtain ⟨t1, rfl⟩ : ∃ t1 : ℝ, ξ = (4 : ℂ) + (t1 : ℂ) * I :=
    ⟨ξ.im, by apply Complex.ext <;> simp [hξ]⟩
  obtain ⟨t2, rfl⟩ : ∃ t2 : ℝ, w = (4 : ℂ) + (t2 : ℂ) * I :=
    ⟨w.im, by apply Complex.ext <;> simp [hw]⟩
  have hA := K_analytic_z D u Z hZ0 ((4 : ℂ) + (t1 : ℂ) * I) ((4 : ℂ) + (t2 : ℂ) * I) hξ hw
  have hcont : Continuous (fun t : ℝ =>
      K D u ((4 : ℂ) + (t1 : ℂ) * I) ((4 : ℂ) + (t2 : ℂ) * I) ((σ : ℂ) + (t : ℂ) * I) Z) :=
    hA.continuousOn.comp_continuous (by fun_prop) (fun t => by
      show 1 / 6 < ((σ : ℂ) + (t : ℂ) * I).re
      simp
      linarith)
  refine Integrable.mono'
    ((hI_inv_sq.const_mul (Z ^ (Scales.kernelExponent 4 4 σ) * D.q u ^ (-σ + 1) *
      (c * (((1 + |t1|) ^ 2)⁻¹ * ((1 + |t2|) ^ 2)⁻¹))))) hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun t => ?_)
  have := h u Z hZ σ hσ (t1, t2, t)
  refine this.trans (le_of_eq ?_)
  simp only []
  ring

theorem K_horizontal_tendsto_zero (u : D.Row) (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ) (hξ : ξ.re = 4)
    (hw : w.re = 4) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in (2 : ℝ)..Scales.tailShift,
        K D u ξ w ((x : ℂ) + ((ε * T : ℝ) : ℂ) * I) Z) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := K_bound_explicit D 1 one_pos
  have hZ0 : 0 < Z := by linarith
  have hq0 : 0 < D.q u := PoissonInitialBridge.q_pos D u
  obtain ⟨t1, rfl⟩ : ∃ t1 : ℝ, ξ = (4 : ℂ) + (t1 : ℂ) * I :=
    ⟨ξ.im, by apply Complex.ext <;> simp [hξ]⟩
  obtain ⟨t2, rfl⟩ : ∃ t2 : ℝ, w = (4 : ℂ) + (t2 : ℂ) * I :=
    ⟨w.im, by apply Complex.ext <;> simp [hw]⟩
  have hcontf : ContinuousOn (fun x : ℝ => Z ^ (Scales.kernelExponent 4 4 x) * D.q u ^ (-x + 1))
      (Icc (2 : ℝ) Scales.tailShift) := by
    apply Continuous.continuousOn
    apply Continuous.mul
    · exact Continuous.rpow continuous_const (by unfold Scales.kernelExponent; fun_prop)
        (fun _ => Or.inl hZ0.ne')
    · exact Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl hq0.ne')
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontf
  set Kc : ℝ := Mx * (c * (((1 + |t1|) ^ 2)⁻¹ * ((1 + |t2|) ^ 2)⁻¹)) with hKc
  have h1 : Tendsto (fun T : ℝ => (1 + T) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have h2 := tendsto_inv_atTop_zero.comp h1
  have h3 : Tendsto (fun T : ℝ => Kc * ((1 + T) ^ 2)⁻¹ * |Scales.tailShift - 2|) atTop (𝓝 0) := by
    have := (h2.const_mul Kc).mul_const |Scales.tailShift - 2|
    simpa [Function.comp_def] using this
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have habs : |ε * T| = T := by
    rcases hε with rfl | rfl <;> simp [abs_of_nonneg hT]
  have hle : (2 : ℝ) ≤ Scales.tailShift := by norm_num [Scales.tailShift]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
  rw [Set.uIoc_of_le hle] at hx
  have hxI : x ∈ Icc (2 : ℝ) Scales.tailShift := ⟨hx.1.le, hx.2⟩
  have hb := h u Z hZ x hxI (t1, t2, ε * T)
  simp only [habs] at hb
  have hm := hMx x hxI
  rw [Real.norm_eq_abs] at hm
  have hm2 := le_abs_self (Z ^ (Scales.kernelExponent 4 4 x) * D.q u ^ (-x + 1))
  refine hb.trans ?_
  have hG : 0 ≤ c * (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + T) ^ 2)⁻¹)) := by
    positivity
  calc Z ^ (Scales.kernelExponent 4 4 x) * D.q u ^ (-x + 1) *
        (c * (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + T) ^ 2)⁻¹)))
      ≤ Mx * (c * (((1 + |t1|) ^ 2)⁻¹ * (((1 + |t2|) ^ 2)⁻¹ * ((1 + T) ^ 2)⁻¹))) :=
        mul_le_mul_of_nonneg_right (hm2.trans hm) hG
    _ = Kc * ((1 + T) ^ 2)⁻¹ := by rw [hKc]; ring

theorem large_row_z_shift (u : D.Row) (Z : ℝ) (hZ : 2 ≤ Z) (ξ w : ℂ) (hξ : ξ.re = 4)
    (hw : w.re = 4) :
    comparisonVerticalIntegral 2 (fun z => K D u ξ w z Z) =
      comparisonVerticalIntegral Scales.tailShift (fun z => K D u ξ w z Z) := by
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hA := K_analytic_z D u Z hZ0 ξ w hξ hw
  have hR : (3 : ℝ) < Scales.tailShift := by norm_num [Scales.tailShift]
  have h2 : (2 : ℝ) < 3 := by norm_num
  have hcont : ContinuousAt (fun z : ℂ => K D u ξ w z Z) 3 :=
    (hA 3 (by simp only [Set.mem_setOf_eq]; norm_num)).continuousAt
  have hres : Tendsto (fun z : ℂ => (z - 3) * K D u ξ w z Z) (𝓝[≠] (3 : ℂ)) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ => (z - 3) * K D u ξ w z Z) (𝓝 (3 : ℂ))
        (𝓝 ((3 - 3) * K D u ξ w 3 Z)) :=
      ((continuous_id.sub continuous_const).continuousAt.mul hcont).tendsto
    simp only [sub_self, zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hf : DifferentiableOn ℂ (fun z : ℂ => K D u ξ w z Z)
      (comparisonClosedStrip 2 Scales.tailShift \ {(3 : ℂ)}) := by
    intro z hz
    have hz1 : z ∈ {z : ℂ | 1 / 6 < z.re} := by
      have h1 : (2 : ℝ) ≤ z.re := hz.1.1
      show 1 / 6 < z.re
      linarith
    exact ((hA z hz1).differentiableAt).differentiableWithinAt
  have hbot0 := K_horizontal_tendsto_zero D u Z hZ ξ w hξ hw (-1) (Or.inr rfl)
  have htop0 := K_horizontal_tendsto_zero D u Z hZ ξ w hξ hw 1 (Or.inl rfl)
  simp only [neg_one_mul] at hbot0
  simp only [one_mul] at htop0
  have key := DedekindZetaZeroFree.Quantitative.SimplePoleVerticalShift.verticalIntegral_sub_eq_residue
    (a := 2) (b := Scales.tailShift) (p := (3 : ℂ)) (f := fun z : ℂ => K D u ξ w z Z) (res := 0)
    (by norm_num) (by norm_num; exact hR) hf hres
    (K_integrable_line D u Z hZ ξ w hξ hw 2 ⟨le_rfl, by linarith⟩)
    (K_integrable_line D u Z hZ ξ w hξ hw Scales.tailShift ⟨by linarith, le_rfl⟩)
    hbot0 htop0
  linear_combination -key

theorem large_row_triple_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : D.Row) (Z : ℝ), 2 ≤ Z →
      Integrable (fun t : ℝ × ℝ × ℝ =>
        K D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
          (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z) ∧
      ∫ t : ℝ × ℝ × ℝ, ‖K D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
          (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z‖ ≤
        C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) * D.q u ^ (-Scales.tailShift + ε) := by
  obtain ⟨c, hc, h⟩ := K_bound_explicit D ε hε
  obtain ⟨I0, hI0⟩ : ∃ I0 : ℝ, I0 = ∫ x : ℝ, ((1 + |x|) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hI0nn : 0 ≤ I0 := by
    rw [hI0]; exact integral_nonneg (fun x => by positivity)
  refine ⟨c * I0 ^ 3 + 1, by positivity, ?_⟩
  intro u Z hZ
  have hZ0 : 0 < Z := by linarith
  have hq0 : 0 < D.q u := PoissonInitialBridge.q_pos D u
  have hRmem : Scales.tailShift ∈ Icc (2 : ℝ) Scales.tailShift := ⟨by norm_num [Scales.tailShift], le_rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = Z ^ (Scales.kernelExponent 4 4 Scales.tailShift) * D.q u ^ (-Scales.tailShift + ε) :=
    ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBd]; positivity
  have hgint : Integrable (fun t : ℝ × ℝ × ℝ => B * (c * (((1 + |t.1|) ^ 2)⁻¹ *
      (((1 + |t.2.1|) ^ 2)⁻¹ * ((1 + |t.2.2|) ^ 2)⁻¹)))) :=
    ((hI_inv_sq.mul_prod (hI_inv_sq.mul_prod hI_inv_sq)).const_mul c).const_mul B
  have hmeas := K_measurable_R D u Z hZ0
  have hbound : ∀ t : ℝ × ℝ × ℝ,
      ‖K D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
        (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z‖ ≤
      B * (c * (((1 + |t.1|) ^ 2)⁻¹ * (((1 + |t.2.1|) ^ 2)⁻¹ * ((1 + |t.2.2|) ^ 2)⁻¹))) := by
    intro t
    rw [hBd]
    exact h u Z hZ Scales.tailShift hRmem t
  have hKint : Integrable (fun t : ℝ × ℝ × ℝ =>
      K D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
        (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z) :=
    Integrable.mono' hgint hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  refine ⟨hKint, ?_⟩
  have e2 : ∫ y : ℝ × ℝ, ((1 + |y.1|) ^ 2)⁻¹ * ((1 + |y.2|) ^ 2)⁻¹ = I0 * I0 := by
    rw [hI0]
    exact integral_prod_mul (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹) (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹)
  have e3 : ∫ t : ℝ × ℝ × ℝ, ((1 + |t.1|) ^ 2)⁻¹ *
      (((1 + |t.2.1|) ^ 2)⁻¹ * ((1 + |t.2.2|) ^ 2)⁻¹) = I0 * (I0 * I0) := by
    have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
      (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹)
      (fun y : ℝ × ℝ => ((1 + |y.1|) ^ 2)⁻¹ * ((1 + |y.2|) ^ 2)⁻¹)
    rw [e2, ← hI0] at this
    exact this
  have hE : Scales.kernelExponent 4 4 Scales.tailShift = (44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift := by
    norm_num [Scales.kernelExponent, Scales.xExponent, Scales.yExponent, Scales.smoothingExponent, Scales.tailShift]
  calc ∫ t : ℝ × ℝ × ℝ, ‖K D u ((4 : ℂ) + (t.1 : ℂ) * I) ((4 : ℂ) + (t.2.1 : ℂ) * I)
          (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * I) Z‖
      ≤ ∫ t : ℝ × ℝ × ℝ, B * (c * (((1 + |t.1|) ^ 2)⁻¹ *
          (((1 + |t.2.1|) ^ 2)⁻¹ * ((1 + |t.2.2|) ^ 2)⁻¹))) :=
        integral_mono hKint.norm hgint hbound
    _ = B * (c * I0 ^ 3) := by
        rw [integral_const_mul, integral_const_mul, e3]; ring
    _ ≤ (Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) * D.q u ^ (-Scales.tailShift + ε)) *
          (c * I0 ^ 3 + 1) := by
        rw [hBd, hE]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end

end DedekindZetaZeroFree.Quantitative.LargeRowShift

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.LargeFrequencySum
section






namespace DedekindZetaZeroFree.Quantitative.RowsLarge

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

noncomputable def dyadNP (U : ℝ) (v Z : ℝ) : ℂ :=
  J D (dyadRows D U \ principalRows D) 4 4 v Z

private lemma iter_triple (g : ℝ → ℝ → ℝ → ℂ)
    (hg : MeasureTheory.Integrable (fun t : ℝ × ℝ × ℝ => g t.1 t.2.1 t.2.2)) :
    ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, g a b c = ∫ t : ℝ × ℝ × ℝ, g t.1 t.2.1 t.2.2 := by
  have h1 : ∀ᵐ a : ℝ ∂MeasureTheory.volume,
      MeasureTheory.Integrable (fun y : ℝ × ℝ => g a y.1 y.2) MeasureTheory.volume :=
    MeasureTheory.Integrable.prod_right_ae hg
  calc ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, g a b c
      = ∫ a : ℝ, ∫ y : ℝ × ℝ, g a y.1 y.2 := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [h1] with a ha
        exact (MeasureTheory.integral_prod (fun y : ℝ × ℝ => g a y.1 y.2) ha).symm
    _ = ∫ t : ℝ × ℝ × ℝ, g t.1 t.2.1 t.2.2 :=
        (MeasureTheory.integral_prod (fun t : ℝ × ℝ × ℝ => g t.1 t.2.1 t.2.2) hg).symm

private lemma cvi_congr {σ : ℝ} {f g : ℂ → ℂ}
    (h : ∀ t : ℝ, f ((σ : ℂ) + (t : ℂ) * Complex.I) = g ((σ : ℂ) + (t : ℂ) * Complex.I)) :
    comparisonVerticalIntegral σ f = comparisonVerticalIntegral σ g := by
  unfold comparisonVerticalIntegral
  simp only [h]

private lemma wz_shift (u : D.Row) (Z : ℝ) (hZ : 2 ≤ Z) (ξ : ℂ) (hξ : ξ.re = 4) :
    wzIntegral D u ξ 4 2 Z = wzIntegral D u ξ 4 Scales.tailShift Z := by
  unfold wzIntegral
  refine cvi_congr (fun t => ?_)
  exact LargeRowShift.large_row_z_shift D u Z hZ ξ _ hξ (by simp)

private lemma row_val (u : D.Row) (Z : ℝ)
    (hint : MeasureTheory.Integrable (fun t : ℝ × ℝ × ℝ =>
      K D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I) ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
        (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * Complex.I) Z)) :
    comparisonVerticalIntegral 4 (fun ξ => wzIntegral D u ξ 4 Scales.tailShift Z) =
      (2 * (Real.pi : ℂ))⁻¹ * ((2 * (Real.pi : ℂ))⁻¹ * ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ × ℝ × ℝ,
          K D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I) ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
            (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * Complex.I) Z)) := by
  have h := iter_triple (fun a b c => K D u ((4 : ℂ) + (a : ℂ) * Complex.I)
    ((4 : ℂ) + (b : ℂ) * Complex.I) (((Scales.tailShift : ℝ) : ℂ) + (c : ℂ) * Complex.I) Z) hint
  rw [← h]
  simp only [comparisonVerticalIntegral, wzIntegral, MeasureTheory.integral_const_mul,
    Complex.ofReal_ofNat]

theorem rows_large_shift :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z → ∀ U : ℝ, Z ^ Scales.largeCutoffExponent < U →
        dyadNP D U 2 Z = dyadNP D U Scales.tailShift Z ∧
        ‖dyadNP D U Scales.tailShift Z‖ ≤
          C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) * U ^ (1 - Scales.tailShift + ε) := by
  classical
  refine ⟨1, one_pos, fun ε hε hε1 => ?_⟩
  obtain ⟨C0, hC0, hK⟩ := LargeRowShift.large_row_triple_bound D ε hε
  obtain ⟨Cc, hCc, hcnt⟩ := ActualRowCount.dyadRows_nonprincipal_count D
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ‖(2 * (Real.pi : ℂ))⁻¹‖ *
      (‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖(2 * (Real.pi : ℂ))⁻¹‖) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨(A + 1) * C0 * Cc, by positivity, fun Z hZ U hU => ⟨?_, ?_⟩⟩
  · unfold dyadNP J
    refine finsum_mem_congr rfl (fun u _ => ?_)
    refine cvi_congr (fun t => ?_)
    exact wz_shift D u Z hZ _ (by simp)
  · have hZpos : 0 < Z := by linarith
    have hκ : (0 : ℝ) ≤ Scales.largeCutoffExponent := by unfold Scales.largeCutoffExponent; norm_num
    have h1Z : (1 : ℝ) ≤ Z := by linarith
    have hU1' : (1 : ℝ) ≤ Z ^ Scales.largeCutoffExponent := Real.one_le_rpow h1Z hκ
    have hU1 : 1 ≤ U := hU1'.trans hU.le
    have hUpos : 0 < U := by linarith
    obtain ⟨hfin, hcard⟩ := hcnt U hU1
    have hexp : -Scales.tailShift + ε ≤ 0 := by unfold Scales.tailShift; linarith
    have hZe : 0 ≤ Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) :=
      Real.rpow_nonneg hZpos.le _
    have hUe : 0 ≤ U ^ (-Scales.tailShift + ε) := Real.rpow_nonneg hUpos.le _
    have hrow : ∀ u ∈ (dyadRows D U \ principalRows D),
        ‖comparisonVerticalIntegral 4 (fun ξ => wzIntegral D u ξ 4 Scales.tailShift Z)‖ ≤
          A * (C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) * U ^ (-Scales.tailShift + ε)) := by
      intro u hu
      obtain ⟨hint, hb⟩ := hK u Z hZ
      rw [row_val D u Z hint]
      simp only [norm_mul]
      have h1 : ‖∫ t : ℝ × ℝ × ℝ,
          K D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I) ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
            (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ ≤
          C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) * U ^ (-Scales.tailShift + ε) := by
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans (hb.trans ?_)
        have hq : D.q u ^ (-Scales.tailShift + ε) ≤ U ^ (-Scales.tailShift + ε) :=
          Real.rpow_le_rpow_of_nonpos hUpos hu.1.1 hexp
        exact mul_le_mul_of_nonneg_left hq (mul_nonneg hC0.le hZe)
      rw [hA]
      have hn : 0 ≤ ‖(2 * (Real.pi : ℂ))⁻¹‖ := norm_nonneg _
      calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ *
            ‖∫ t : ℝ × ℝ × ℝ,
          K D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I) ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
            (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖))
          = (‖(2 * (Real.pi : ℂ))⁻¹‖ * (‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖(2 * (Real.pi : ℂ))⁻¹‖)) *
            ‖∫ t : ℝ × ℝ × ℝ,
          K D u ((4 : ℂ) + (t.1 : ℂ) * Complex.I) ((4 : ℂ) + (t.2.1 : ℂ) * Complex.I)
            (((Scales.tailShift : ℝ) : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hmain : dyadNP D U Scales.tailShift Z =
        ∑ u ∈ hfin.toFinset,
          comparisonVerticalIntegral 4 (fun ξ => wzIntegral D u ξ 4 Scales.tailShift Z) := by
      unfold dyadNP J
      exact finsum_mem_eq_finite_toFinset_sum _ hfin
    have hpow : U ^ (1 - Scales.tailShift + ε) = U ^ (-Scales.tailShift + ε) * U := by
      rw [show (1 - Scales.tailShift + ε) = (-Scales.tailShift + ε) + 1 by ring, Real.rpow_add_one hUpos.ne']
    rw [hmain, hpow]
    have hB : 0 ≤ C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) * U ^ (-Scales.tailShift + ε) :=
      mul_nonneg (mul_nonneg hC0.le hZe) hUe
    have hextra : 0 ≤ C0 * Cc * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
        U ^ (-Scales.tailShift + ε) * U :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0.le hCc.le) hZe) hUe) hUpos.le
    calc ‖∑ u ∈ hfin.toFinset,
          comparisonVerticalIntegral 4 (fun ξ => wzIntegral D u ξ 4 Scales.tailShift Z)‖
        ≤ ∑ u ∈ hfin.toFinset,
          ‖comparisonVerticalIntegral 4 (fun ξ => wzIntegral D u ξ 4 Scales.tailShift Z)‖ :=
          norm_sum_le _ _
      _ ≤ hfin.toFinset.card • (A * (C0 * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
            U ^ (-Scales.tailShift + ε))) :=
          Finset.sum_le_card_nsmul _ _ _ (fun u hu => hrow u ((Set.Finite.mem_toFinset hfin).1 hu))
      _ = (Set.ncard (dyadRows D U \ principalRows D) : ℝ) * (A * (C0 *
            Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) * U ^ (-Scales.tailShift + ε))) := by
          rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin]
      _ ≤ (Cc * U) * (A * (C0 *
            Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) * U ^ (-Scales.tailShift + ε))) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hA0 hB)
      _ ≤ (A + 1) * C0 * Cc * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
            (U ^ (-Scales.tailShift + ε) * U) := by nlinarith [hextra]

private lemma tail_geom (X : ℝ) (hX : 0 < X) :
    Summable (fun k : ℕ => if X < (2 : ℝ) ^ k then ((1 : ℝ) / 2) ^ k else 0) ∧
    ∑' k : ℕ, (if X < (2 : ℝ) ^ k then ((1 : ℝ) / 2) ^ k else 0) ≤ 2 / X := by
  classical
  have hex : ∃ k : ℕ, X < (2 : ℝ) ^ k := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
  have hk0 : X < (2 : ℝ) ^ (Nat.find hex) := Nat.find_spec hex
  have hfun : (fun k : ℕ => if X < (2 : ℝ) ^ k then ((1 : ℝ) / 2) ^ k else 0) =
      fun k : ℕ => if Nat.find hex ≤ k then ((1 : ℝ) / 2) ^ k else 0 := by
    funext k
    by_cases h : Nat.find hex ≤ k
    · have h' : X < (2 : ℝ) ^ k := lt_of_lt_of_le hk0 (pow_le_pow_right₀ (by norm_num) h)
      rw [if_pos h', if_pos h]
    · have h' : ¬ X < (2 : ℝ) ^ k := Nat.find_min hex (not_le.mp h)
      rw [if_neg h', if_neg h]
  have hsum : Summable (fun k : ℕ => if X < (2 : ℝ) ^ k then ((1 : ℝ) / 2) ^ k else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> first | positivity | simp)
      (fun k => by split_ifs <;> first | positivity | simp | exact le_rfl) summable_geometric_two
  refine ⟨hsum, ?_⟩
  have hs : Summable (fun k : ℕ => if Nat.find hex ≤ k then ((1 : ℝ) / 2) ^ k else 0) := by
    rw [← hfun]; exact hsum
  rw [hfun]
  have h1 := hs.sum_add_tsum_nat_add (Nat.find hex)
  have h2 : ∑ i ∈ Finset.range (Nat.find hex),
      (if Nat.find hex ≤ i then ((1 : ℝ) / 2) ^ i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (not_le.mpr (Finset.mem_range.mp hi))]
  have h3 : ∀ i : ℕ, (if Nat.find hex ≤ i + Nat.find hex then ((1 : ℝ) / 2) ^ (i + Nat.find hex)
      else 0) = ((1 : ℝ) / 2) ^ (Nat.find hex) * ((1 : ℝ) / 2) ^ i := by
    intro i
    rw [if_pos (Nat.le_add_left _ _), pow_add, mul_comm]
  rw [← h1, h2, zero_add, tsum_congr h3, tsum_mul_left, tsum_geometric_two]
  have h4 : ((1 : ℝ) / 2) ^ (Nat.find hex) = 1 / (2 : ℝ) ^ (Nat.find hex) := by
    rw [one_div_pow]
  have h5 : 1 / (2 : ℝ) ^ (Nat.find hex) < 1 / X := one_div_lt_one_div_of_lt hX hk0
  rw [h4]
  calc 1 / (2 : ℝ) ^ (Nat.find hex) * 2 ≤ 1 / X * 2 := by linarith
    _ = 2 / X := by ring

theorem rows_large (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      Summable (fun k : ℕ =>
        if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then ‖dyadNP D ((2 : ℝ) ^ k) 2 Z‖ else 0) ∧
      ‖∑' k : ℕ, (if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then dyadNP D ((2 : ℝ) ^ k) 2 Z else 0)‖ ≤
        C * Z ^ (Scales.mainExponent - 1481 / 2500 + ε) := by
  classical
  obtain ⟨ε₀, hε₀, H⟩ := rows_large_shift D
  obtain ⟨ε₁, h1, h2, h3, h4⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε₀ ∧ ε₁ ≤ ε ∧ ε₁ ≤ 1 :=
    ⟨min (min ε (ε₀ / 2)) 1, lt_min (lt_min hε (by linarith)) one_pos,
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), min_le_right _ _⟩
  obtain ⟨C, hC, hCb⟩ := H ε₁ h1 h2
  have hθ : (1 - Scales.tailShift + ε₁) + 1 ≤ 0 := by simp only [Scales.tailShift]; linarith
  refine ⟨2 * C, by positivity, fun Z hZ => ?_⟩
  have hZpos : 0 < Z := by linarith
  have hX : 0 < Z ^ Scales.largeCutoffExponent := Real.rpow_pos_of_pos hZpos _
  obtain ⟨hsum, htail⟩ := tail_geom (Z ^ Scales.largeCutoffExponent) hX
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
      (Z ^ Scales.largeCutoffExponent) ^ ((1 - Scales.tailShift + ε₁) + 1) := ⟨_, rfl⟩
  have hcnn : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hZpos.le _))
      (Real.rpow_nonneg hX.le _)
  have hCZ : 0 ≤ C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) :=
    mul_nonneg hC.le (Real.rpow_nonneg hZpos.le _)
  have hpt : ∀ k : ℕ, (if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then ‖dyadNP D ((2 : ℝ) ^ k) 2 Z‖ else 0)
      ≤ c * (if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then ((1 : ℝ) / 2) ^ k else 0) := by
    intro k
    by_cases h : Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k
    · rw [if_pos h, if_pos h]
      obtain ⟨heq, hb⟩ := hCb Z hZ ((2 : ℝ) ^ k) h
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hpow : ((2 : ℝ) ^ k) ^ (1 - Scales.tailShift + ε₁) =
          ((2 : ℝ) ^ k) ^ ((1 - Scales.tailShift + ε₁) + 1) * ((1 : ℝ) / 2) ^ k := by
        have h5 := Real.rpow_add h2k ((1 - Scales.tailShift + ε₁) + 1) (-1)
        rw [show (1 - Scales.tailShift + ε₁) + 1 + -1 = 1 - Scales.tailShift + ε₁ by ring,
          Real.rpow_neg_one] at h5
        rw [h5, one_div, inv_pow]
      have hmono : ((2 : ℝ) ^ k) ^ ((1 - Scales.tailShift + ε₁) + 1) ≤
          (Z ^ Scales.largeCutoffExponent) ^ ((1 - Scales.tailShift + ε₁) + 1) :=
        Real.rpow_le_rpow_of_nonpos hX h.le hθ
      calc ‖dyadNP D ((2 : ℝ) ^ k) 2 Z‖ = ‖dyadNP D ((2 : ℝ) ^ k) Scales.tailShift Z‖ := by rw [heq]
        _ ≤ C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
            ((2 : ℝ) ^ k) ^ (1 - Scales.tailShift + ε₁) := hb
        _ = C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
            (((2 : ℝ) ^ k) ^ ((1 - Scales.tailShift + ε₁) + 1) * ((1 : ℝ) / 2) ^ k) := by rw [hpow]
        _ ≤ C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift) *
            ((Z ^ Scales.largeCutoffExponent) ^ ((1 - Scales.tailShift + ε₁) + 1) * ((1 : ℝ) / 2) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono (by positivity)) hCZ
        _ = c * ((1 : ℝ) / 2) ^ k := by rw [hc]; ring
    · rw [if_neg h, if_neg h]; simp
  have hnorm : ∀ k : ℕ,
      ‖(if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then dyadNP D ((2 : ℝ) ^ k) 2 Z else 0)‖ =
      (if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then ‖dyadNP D ((2 : ℝ) ^ k) 2 Z‖ else 0) := by
    intro k; split_ifs <;> simp
  have hsumm : Summable (fun k : ℕ =>
      if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then ‖dyadNP D ((2 : ℝ) ^ k) 2 Z‖ else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> first | positivity | simp) hpt (hsum.mul_left c)
  refine ⟨hsumm, ?_⟩
  have e1 := Real.rpow_add hZpos ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift)
    (Scales.largeCutoffExponent * (1 - Scales.tailShift + ε₁))
  have e2 := Real.rpow_mul hZpos.le Scales.largeCutoffExponent (1 - Scales.tailShift + ε₁)
  have e3 := Real.rpow_add_one hX.ne' (1 - Scales.tailShift + ε₁)
  have hfin : c * (2 / Z ^ Scales.largeCutoffExponent) = 2 * C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift +
      Scales.largeCutoffExponent * (1 - Scales.tailShift + ε₁)) := by
    rw [hc, e3, e1, e2]
    have hXne := hX.ne'
    first | (field_simp; ring) | field_simp
  have hexp : (44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift + Scales.largeCutoffExponent * (1 - Scales.tailShift + ε₁) ≤
      Scales.mainExponent - 1481 / 2500 + ε := by
    simp only [Scales.tailShift, Scales.largeCutoffExponent, Scales.mainExponent]; linarith
  have hZ1 : (1 : ℝ) ≤ Z := by linarith
  calc ‖∑' k : ℕ, (if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then dyadNP D ((2 : ℝ) ^ k) 2 Z else 0)‖
      ≤ ∑' k : ℕ, ‖(if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then dyadNP D ((2 : ℝ) ^ k) 2 Z else 0)‖ :=
        norm_tsum_le_tsum_norm (by simp only [hnorm]; exact hsumm)
    _ = ∑' k : ℕ, (if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then ‖dyadNP D ((2 : ℝ) ^ k) 2 Z‖ else 0) :=
        tsum_congr hnorm
    _ ≤ ∑' k : ℕ, c * (if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then ((1 : ℝ) / 2) ^ k else 0) :=
        hsumm.tsum_le_tsum hpt (hsum.mul_left c)
    _ = c * ∑' k : ℕ, (if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then ((1 : ℝ) / 2) ^ k else 0) :=
        tsum_mul_left
    _ ≤ c * (2 / Z ^ Scales.largeCutoffExponent) := mul_le_mul_of_nonneg_left htail hcnn
    _ = 2 * C * Z ^ ((44675 / 10000 : ℝ) + 33 / 100 * Scales.tailShift +
      Scales.largeCutoffExponent * (1 - Scales.tailShift + ε₁)) := hfin
    _ ≤ 2 * C * Z ^ (Scales.mainExponent - 1481 / 2500 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ1 hexp) (by positivity)

end DedekindZetaZeroFree.Quantitative.RowsLarge

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.DyadicDecomposition
section









namespace DedekindZetaZeroFree.Quantitative.RowDyadDecomposition

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory DedekindZetaZeroFree.Quantitative.PoissonKernel
  DedekindZetaZeroFree.Quantitative.DetectorDef DedekindZetaZeroFree.Quantitative.DetectorHeight DedekindZetaZeroFree.Quantitative.RowsGoodCentral
  DedekindZetaZeroFree.Quantitative.RowsExceptional DedekindZetaZeroFree.Quantitative.RowsHeightErrors DedekindZetaZeroFree.Quantitative.RowsSmall
  DedekindZetaZeroFree.Quantitative.RowsLarge
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem dyadNP_eq_union (ρ U : ℝ) :
    dyadRows D U \ principalRows D = exceptionalSet D ρ U ∪ goodRows D ρ U := by
  ext u
  constructor
  · intro hu
    by_cases he : u ∈ exceptionalSet D ρ U
    · exact Or.inl he
    · exact Or.inr ⟨hu.1, hu.2, he⟩
  · rintro (he | hg)
    · refine ⟨⟨he.2.1, he.2.2.1⟩, ?_⟩
      intro h1
      exact he.1 h1
    · exact ⟨hg.1, hg.2.1⟩

theorem exceptional_disjoint_good (ρ U : ℝ) :
    Disjoint (exceptionalSet D ρ U) (goodRows D ρ U) := by
  rw [Set.disjoint_left]
  intro u hu hg
  exact hg.2.2 hu

theorem exceptionalSet_finite (ρ U : ℝ) : (exceptionalSet D ρ U).Finite :=
  (ActualRowCount.dyadRows_finite D U).subset fun u hu => ⟨hu.2.1, hu.2.2.1⟩

theorem goodRows_finite (ρ U : ℝ) : (goodRows D ρ U).Finite :=
  (ActualRowCount.dyadRows_finite D U).subset fun u hu => hu.1

theorem J_dyadNP_split (ρ U Z : ℝ) :
    J D (dyadRows D U \ principalRows D) 4 4 2 Z =
      J D (exceptionalSet D ρ U) 4 4 2 Z + J D (goodRows D ρ U) 4 4 2 Z := by
  rw [dyadNP_eq_union D ρ U]
  unfold J
  exact finsum_mem_union (exceptional_disjoint_good D ρ U) (exceptionalSet_finite D ρ U)
    (goodRows_finite D ρ U)

private def scaleExp : ℝ := Scales.xExponent / 2 + 4 - 1 + Scales.smoothingExponent * 2 + Scales.yExponent * (4 - 1)

private theorem K_norm_scale (u : D.Row) (ξ w z : ℂ) (Z : ℝ) (hZ : 0 < Z) :
    ‖K D u ξ w z Z‖ =
      Z ^ ((Scales.xExponent / 2 : ℝ) + ξ.re - 1 + Scales.smoothingExponent * z.re + Scales.yExponent * (w.re - 1)) *
        ‖K D u ξ w z 1‖ := by
  have h1 : K D u ξ w z 1 = Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w *
      (D.q u : ℂ) ^ (-z) * rowFactor D u ξ w z := by
    unfold K kernelWith
    simp
  have h2 : K D u ξ w z Z =
      (Z : ℂ) ^ ((Scales.xExponent / 2 : ℝ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z + (Scales.yExponent : ℂ) * (w - 1)) *
        (Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w *
          (D.q u : ℂ) ^ (-z) * rowFactor D u ξ w z) := by
    unfold K kernelWith
    ring
  rw [h2, norm_mul, ← h1, Complex.norm_cpow_eq_rpow_re_of_pos hZ]
  congr 2
  simp

private theorem rowIntegrand_norm_scale (u : D.Row) (Z : ℝ) (hZ : 0 < Z) (t : ℝ × ℝ × ℝ) :
    ‖PoissonIdentity.rowIntegrand D u Z t‖ =
      Z ^ scaleExp * ‖PoissonIdentity.rowIntegrand D u 1 t‖ := by
  unfold PoissonIdentity.rowIntegrand
  rw [K_norm_scale D u _ _ _ Z hZ]
  congr 2
  simp [scaleExp]

private theorem tsum_scale (Z : ℝ) (hZ : 0 < Z) :
    ∑' u : D.Row, ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖ =
      Z ^ scaleExp * ∑' u : D.Row, ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u 1 t‖ := by
  rw [← tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [← integral_const_mul]
  congr 1
  funext t
  exact rowIntegrand_norm_scale D u Z hZ t

private theorem J_norm_le_finset (A : Set D.Row) (hA : A.Finite) (s : Finset D.Row)
    (hs : A ⊆ ↑s) (Z : ℝ) (hZ : 0 < Z) :
    ‖J D A 4 4 2 Z‖ ≤ ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ *
      ∑ u ∈ s, ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖ := by
  have hJ : J D A 4 4 2 Z = ∑ᶠ u ∈ A, PoissonIdentity.rowIntegral D u Z := rfl
  have hu : ∀ u : D.Row, ‖PoissonIdentity.rowIntegral D u Z‖ ≤
      ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ *
        ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖ := by
    intro u
    obtain ⟨-, -, heq, -⟩ := PoissonIdentity.Iscale_eq_sum_rowIntegral D Z hZ
    rw [heq u (PoissonInitialBridge.row_mem_reps D u), norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  rw [hJ, finsum_mem_eq_finite_toFinset_sum _ hA]
  calc ‖∑ u ∈ hA.toFinset, PoissonIdentity.rowIntegral D u Z‖
      ≤ ∑ u ∈ hA.toFinset, ‖PoissonIdentity.rowIntegral D u Z‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ hA.toFinset, ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ *
          ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖ :=
        Finset.sum_le_sum fun u _ => hu u
    _ = ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ *
          ∑ u ∈ hA.toFinset, ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖ := by
        rw [Finset.mul_sum]
    _ ≤ ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ *
          ∑ u ∈ s, ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun u _ _ => integral_nonneg fun t => norm_nonneg _)
        intro u hu'
        exact hs (hA.mem_toFinset.mp hu')

private theorem lt_floor_iff {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    k < ⌊Real.logb 2 x⌋₊ + 1 ↔ (2 : ℝ) ^ k ≤ x := by
  have hpos : 0 < x := by linarith
  rw [Nat.lt_succ_iff, Nat.le_floor_iff (Real.logb_nonneg (by norm_num) hx),
    Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos]
  simp

private theorem mem_intermediate_iff {Z : ℝ} (hZ : 1 ≤ Z) (k : ℕ) :
    k ∈ intermediateDyads Z ↔
      Z ^ Scales.smallCutoffExponent < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ Z ^ Scales.largeCutoffExponent := by
  have h1 : (1 : ℝ) ≤ Z ^ Scales.largeCutoffExponent := Real.one_le_rpow hZ (by unfold Scales.largeCutoffExponent; norm_num)
  unfold intermediateDyads
  rw [Finset.mem_filter, Finset.mem_range, lt_floor_iff h1]
  exact and_comm

private theorem dyad_disjoint (k l : ℕ) (hkl : k ≠ l) :
    Disjoint (dyadRows D ((2 : ℝ) ^ k)) (dyadRows D ((2 : ℝ) ^ l)) := by
  rw [Set.disjoint_left]
  intro u hk hl
  rcases Nat.lt_or_gt_of_ne hkl with h | h
  · have h1 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have h3 : D.q u < 2 * (2 : ℝ) ^ k := hk.2
    have h4 : (2 : ℝ) ^ l ≤ D.q u := hl.1
    linarith
  · have h1 : (2 : ℝ) ^ (l + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)
    have h2 : (2 : ℝ) ^ (l + 1) = 2 * 2 ^ l := by ring
    have h3 : D.q u < 2 * (2 : ℝ) ^ l := hl.2
    have h4 : (2 : ℝ) ^ k ≤ D.q u := hk.1
    linarith

private theorem dyad_bound_summable (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun k : ℕ => ∑ u ∈ (ActualRowCount.dyadRows_finite D ((2 : ℝ) ^ k)).toFinset,
      ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖) := by
  have hsum := PoissonInitialBridge.rowIntegrand_norm_summable D Z hZ
  refine summable_of_sum_range_le
    (c := ∑' u : D.Row, ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖)
    (fun k => Finset.sum_nonneg fun u _ => integral_nonneg fun t => norm_nonneg _)
    (fun n => ?_)
  have hd : Set.PairwiseDisjoint (↑(Finset.range n : Finset ℕ))
      (fun k : ℕ => (ActualRowCount.dyadRows_finite D ((2 : ℝ) ^ k)).toFinset) := by
    intro k _ l _ hkl
    refine Finset.disjoint_left.mpr ?_
    intro u hu hu'
    exact Set.disjoint_left.mp (dyad_disjoint D k l hkl)
      ((Set.Finite.mem_toFinset _).mp hu) ((Set.Finite.mem_toFinset _).mp hu')
  refine le_of_eq_of_le (Finset.sum_biUnion
    (f := fun u => ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖) hd).symm ?_
  exact hsum.sum_le_tsum _ (fun u _ => integral_nonneg fun t => norm_nonneg _)

private theorem dyad_norm_le (Z : ℝ) (hZ : 0 < Z) (k : ℕ) :
    ‖J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z‖ ≤
      ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ *
        ∑ u ∈ (ActualRowCount.dyadRows_finite D ((2 : ℝ) ^ k)).toFinset,
          ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖ := by
  have hfin := ActualRowCount.dyadRows_finite D ((2 : ℝ) ^ k)
  exact J_norm_le_finset D _ (hfin.subset Set.diff_subset) hfin.toFinset
    (fun u hu => hfin.mem_toFinset.mpr hu.1) Z hZ

private theorem dyad_summable (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun k : ℕ => J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z) :=
  Summable.of_norm_bounded
    ((dyad_bound_summable D Z hZ).mul_left ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖)
    (fun k => dyad_norm_le D Z hZ k)

theorem good_initial_eq (ρ U Z : ℝ) (hU : 2 ≤ U) (hZ : 2 ≤ Z) :
    J D (goodRows D ρ U) 4 4 2 Z =
      RowLowContour.JCont D (goodRows D ρ U) Scales.rightLine Scales.wLine Scales.zLine Z := by
  refine RowLowContour.J_initial_eq D U Z hU hZ _ ?_ (goodRows_finite D ρ U)
  intro u hu
  exact ⟨hu.2.1, hu.1⟩

theorem J_eq_JCont (C : Set D.Row) (x y v Z : ℝ) :
    J D C x y v Z = RowLowContour.JCont D C x y v Z := by
  have h : ∀ u ξ w z, K D u ξ w z Z =
      kernelWith D (RowLowContour.rowCont D) u ξ w z Z := by
    intro u ξ w z
    unfold K kernelWith RowLowContour.rowCont rowFactor
    rw [mul_div_right_comm (D.zetaSCont (6 * z) * D.Lpsi u w)]
  unfold J RowLowContour.JCont wzIntegral
  simp only [h]

theorem good_dyad_split (A_F ρ : ℝ) (hA : 0 ≤ A_F) (hconv : ConvexityExponent D A_F)
    (hρ : HeightSpec D A_F ρ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U Z : ℝ, U₀ ≤ U → 2 ≤ Z →
      J D (goodRows D ρ U) 4 4 2 Z =
        Jcentral D (goodRows D ρ U) Scales.goodLine Scales.wLine Scales.zLine (U ^ ρ) Z +
          heightErrors D ρ U Z := by
  obtain ⟨U₀, hU₀, hdeform⟩ := RowGoodDeform.row_good_deform D A_F ρ hA hconv hρ
  refine ⟨U₀, hU₀, fun U Z hU hZ => ?_⟩
  have hU2 : 2 ≤ U := le_trans hU₀ hU
  have hZ0 : 0 < Z := by linarith
  have hC : ∀ u ∈ goodRows D ρ U, FixedData.Row.u u ≠ 1 ∧ U ≤ D.q u ∧ D.q u < 2 * U ∧
      u ∉ exceptionalSet D ρ U := by
    intro u hu
    exact ⟨hu.2.1, hu.1.1, hu.1.2, hu.2.2⟩
  have hdef := (hdeform U hU (goodRows D ρ U) (goodRows_finite D ρ U) hC Z hZ0).2.2
  rw [good_initial_eq D ρ U Z hU2 hZ, ← J_eq_JCont D (goodRows D ρ U) Scales.rightLine Scales.wLine
    Scales.zLine Z, hdef]
  unfold heightErrors
  ring

theorem dyad_five_piece (ρ Z : ℝ) (hZ : 2 ≤ Z) :
    Summable (fun k : ℕ => J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z) ∧
    ∑' k : ℕ, J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z =
      smallDyadSum D Z + exceptionalDyadSum D ρ Z +
        ∑ k ∈ intermediateDyads Z, J D (goodRows D ρ ((2 : ℝ) ^ k)) 4 4 2 Z +
        ∑' k : ℕ, (if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then dyadNP D ((2 : ℝ) ^ k) 2 Z else 0) := by
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  refine ⟨dyad_summable D Z hZ0, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, ∀ k : ℕ,
      T k = J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z :=
    ⟨fun k => J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z, fun k => rfl⟩
  have hTf : T = fun k : ℕ => J D (dyadRows D ((2 : ℝ) ^ k) \ principalRows D) 4 4 2 Z :=
    funext hT
  have hTs : Summable T := by rw [hTf]; exact dyad_summable D Z hZ0
  rw [← hTf]
  have hN : ∀ k : ℕ, dyadNP D ((2 : ℝ) ^ k) 2 Z = T k := fun k => (hT k).symm
  simp only [hN]
  have hs0 : (1 : ℝ) ≤ Z ^ Scales.smallCutoffExponent := Real.one_le_rpow hZ1 (by unfold Scales.smallCutoffExponent; norm_num)
  have hsl : Z ^ Scales.smallCutoffExponent ≤ Z ^ Scales.largeCutoffExponent :=
    Real.rpow_le_rpow_of_exponent_le hZ1 (by unfold Scales.smallCutoffExponent Scales.largeCutoffExponent; norm_num)
  have hdec : ∀ k : ℕ, T k = (if (2 : ℝ) ^ k ≤ Z ^ Scales.smallCutoffExponent then T k else 0) +
      (if k ∈ intermediateDyads Z then T k else 0) +
      (if Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k then T k else 0) := by
    intro k
    by_cases h1 : (2 : ℝ) ^ k ≤ Z ^ Scales.smallCutoffExponent
    · have h2 : k ∉ intermediateDyads Z := by
        rw [mem_intermediate_iff hZ1]
        exact fun h => absurd h.1 (not_lt.mpr h1)
      have h3 : ¬ Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k := by
        rw [not_lt]; linarith
      rw [if_pos h1, if_neg h2, if_neg h3, add_zero, add_zero]
    · have h1' : Z ^ Scales.smallCutoffExponent < (2 : ℝ) ^ k := not_le.mp h1
      by_cases h4 : (2 : ℝ) ^ k ≤ Z ^ Scales.largeCutoffExponent
      · have h2 : k ∈ intermediateDyads Z := (mem_intermediate_iff hZ1 k).mpr ⟨h1', h4⟩
        have h3 : ¬ Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k := not_lt.mpr h4
        rw [if_neg h1, if_pos h2, if_neg h3, zero_add, add_zero]
      · have h4' : Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k := not_le.mp h4
        have h2 : k ∉ intermediateDyads Z := by
          rw [mem_intermediate_iff hZ1]
          exact fun h => h4 h.2
        rw [if_neg h1, if_neg h2, if_pos h4', zero_add, zero_add]
  have hite : ∀ (p : ℕ → Prop) [DecidablePred p], Summable (fun k : ℕ => if p k then T k else 0) := by
    intro p
    refine Summable.of_norm_bounded
      ((dyad_bound_summable D Z hZ0).mul_left ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖) (fun k => ?_)
    by_cases h : p k
    · rw [if_pos h, hT k]; exact dyad_norm_le D Z hZ0 k
    · rw [if_neg h, norm_zero]
      exact mul_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun u _ => integral_nonneg fun t => norm_nonneg _)
  have hss := hite (fun k => (2 : ℝ) ^ k ≤ Z ^ Scales.smallCutoffExponent)
  have hse := hite (fun k => k ∈ intermediateDyads Z)
  have hsL := hite (fun k => Z ^ Scales.largeCutoffExponent < (2 : ℝ) ^ k)
  have hS : ∑' k : ℕ, (if (2 : ℝ) ^ k ≤ Z ^ Scales.smallCutoffExponent then T k else 0) = smallDyadSum D Z := by
    rw [tsum_eq_sum (s := Finset.range (⌊Real.logb 2 (Z ^ Scales.smallCutoffExponent)⌋₊ + 1))]
    · unfold smallDyadSum
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range, lt_floor_iff hs0] at hk
      rw [if_pos hk, hT k]
    · intro k hk
      rw [Finset.mem_range, lt_floor_iff hs0] at hk
      exact if_neg hk
  have hE : ∑' k : ℕ, (if k ∈ intermediateDyads Z then T k else 0) =
      exceptionalDyadSum D ρ Z +
        ∑ k ∈ intermediateDyads Z, J D (goodRows D ρ ((2 : ℝ) ^ k)) 4 4 2 Z := by
    rw [tsum_eq_sum (s := intermediateDyads Z) (fun k hk => if_neg hk)]
    have hc : ∀ k ∈ intermediateDyads Z,
        (if k ∈ intermediateDyads Z then T k else 0) =
          J D (exceptionalSet D ρ ((2 : ℝ) ^ k)) 4 4 2 Z +
            J D (goodRows D ρ ((2 : ℝ) ^ k)) 4 4 2 Z := by
      intro k hk
      rw [if_pos hk, hT k]
      exact J_dyadNP_split D ρ _ Z
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
    rfl
  have h1 := Summable.tsum_add (hss.add hse) hsL
  have h2 := Summable.tsum_add hss hse
  rw [tsum_congr hdec, h1, h2, hS, hE]
  ring

theorem rowIntegrand_norm_summable (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun u : D.Row => ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖) :=
  PoissonInitialBridge.rowIntegrand_norm_summable D Z hZ

theorem rowIntegrand_norm_summable_dyad (U Z : ℝ) (hZ : 0 < Z) :
    Summable (fun u : dyadRows D U =>
      ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖) :=
  (rowIntegrand_norm_summable D Z hZ).comp_injective Subtype.val_injective

theorem rowIntegrand_norm_tsum_locally_bounded (Z₀ : ℝ) :
    ∃ C : ℝ, ∀ Z ∈ Set.Icc (2 : ℝ) Z₀,
      ∑' u : D.Row, ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u Z t‖ ≤ C := by
  have he : 0 ≤ scaleExp := by
    unfold scaleExp Scales.xExponent Scales.smoothingExponent Scales.yExponent; norm_num
  have hT0 : 0 ≤ ∑' u : D.Row, ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u 1 t‖ :=
    tsum_nonneg fun u => integral_nonneg fun t => norm_nonneg _
  refine ⟨Z₀ ^ scaleExp *
    ∑' u : D.Row, ∫ t : ℝ × ℝ × ℝ, ‖PoissonIdentity.rowIntegrand D u 1 t‖, fun Z hZ => ?_⟩
  have hZ0 : 0 < Z := by linarith [hZ.1]
  rw [tsum_scale D Z hZ0]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hZ0.le hZ.2 he) hT0

theorem Jdyad_locally_bounded (Z₀ : ℝ) :
    ∃ C : ℝ, ∀ Z ∈ Set.Icc (2 : ℝ) Z₀, ∀ U : ℝ,
      ‖J D (dyadRows D U \ principalRows D) 4 4 2 Z‖ ≤ C := by
  obtain ⟨C, hC⟩ := rowIntegrand_norm_tsum_locally_bounded D Z₀
  refine ⟨‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ * C, fun Z hZ U => ?_⟩
  have hZ0 : 0 < Z := by linarith [hZ.1]
  have hfin := ActualRowCount.dyadRows_finite D U
  refine le_trans (J_norm_le_finset D _ (hfin.subset Set.diff_subset) hfin.toFinset
    (fun u hu => hfin.mem_toFinset.mpr hu.1) Z hZ0) ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact le_trans ((rowIntegrand_norm_summable D Z hZ0).sum_le_tsum _
    (fun u _ => integral_nonneg fun t => norm_nonneg _)) (hC Z hZ)

end

end DedekindZetaZeroFree.Quantitative.RowDyadDecomposition

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.ResidueNonvanishing
section






namespace DedekindZetaZeroFree.Quantitative.ResidueNonzero

noncomputable section

variable {F : Type} [Field F] [NumberField F]
variable {S : DedekindZetaZeroFree.SArithmeticData F}
variable {η : DedekindZetaZeroFree.RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem RS_ne_zero : Spectral.RS D ≠ 0 := by
  unfold Spectral.RS DedekindZetaZeroFree.comparisonPrincipalResidue
  apply mul_ne_zero
  · exact DedekindZetaZeroFree.PrincipalMellinComparison.principal_regularization_ne_zero F
      D.recipe.A.modulus D.recipe.A.modulus_ne_zero D.recipe.target D.recipe.probe.principal
      D.recipe.continuation
  · exact DedekindZetaZeroFree.MellinZeroFree.comparisonPrincipalIncompleteL_eulerFactors_ne_zero
      F D.recipe.A D.recipe.target 1 (by norm_num)

theorem c₀_ne_zero : Spectral.c₀ D ≠ 0 := by
  unfold Spectral.c₀
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (RS_ne_zero D)) D.M_one_sixth_ne_zero)
      D.W1Hat_one_ne_zero) (by norm_num)

end

end DedekindZetaZeroFree.Quantitative.ResidueNonzero

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.Comparison
section







namespace DedekindZetaZeroFree.Quantitative.Principal

noncomputable section

open DedekindZetaZeroFree.Quantitative.PoissonKernel

variable {F : Type} [Field F] [NumberField F]
variable {S : DedekindZetaZeroFree.SArithmeticData F}
variable {η : DedekindZetaZeroFree.RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem savings_gt : (1 / 32 : ℝ) < 37749867 / 1000000000 ∧ (1 / 32 : ℝ) < 384999 / 10000000 := by
  norm_num

theorem principal_comparison :
    Spectral.c₀ D ≠ 0 ∧
    (∀ Z : ℝ, 2 ≤ Z →
      Jpr D Z = Spectral.c₀ D * Spectral.f D Z + PrincipalWShift.Rw D Z +
        PrincipalZShift.Rz D Z) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖PrincipalWShift.Rw D Z‖ ≤ C * Z ^ (Scales.mainExponent - 37749867 / 1000000000)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖PrincipalZShift.Rz D Z‖ ≤ C * Z ^ (Scales.mainExponent - 384999 / 10000000)) ∧
    (1 / 32 : ℝ) < 37749867 / 1000000000 ∧ (1 / 32 : ℝ) < 384999 / 10000000 := by
  refine ⟨ResidueNonzero.c₀_ne_zero D, fun Z hZ => ?_, PrincipalWShift.Rw_bound D,
    PrincipalZShift.Rz_bound D, savings_gt.1, savings_gt.2⟩
  rw [PrincipalWShift.Jpr_eq D Z hZ, PrincipalZShift.Jwres_eq D Z hZ]
  ring

end

end DedekindZetaZeroFree.Quantitative.Principal

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.DyadicDomination
section






namespace DedekindZetaZeroFree.Quantitative.InitialDyadDomination

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory PoissonKernel PoissonInitialBridge
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem J_singleton_eq (u : D.Row) (Z : ℝ) (hZ : 0 < Z) :
    J D {u} 4 4 2 Z =
      ((2 * (Real.pi : ℂ)) ^ 3)⁻¹ * ∫ t : ℝ × ℝ × ℝ, initialRowIntegrand D u Z t := by
  have hint := rowIntegrand_integrable D u Z hZ
  have hint' : Integrable (initialRowIntegrand D u Z) (volume.prod (volume.prod volume)) := hint
  unfold J
  rw [finsum_mem_singleton]
  unfold comparisonVerticalIntegral wzIntegral comparisonVerticalIntegral
  simp only [integral_const_mul]
  have h1 := integral_prod _ hint'
  have h2 : ∀ᵐ s : ℝ ∂volume, Integrable (fun p : ℝ × ℝ => initialRowIntegrand D u Z (s, p))
      (volume.prod volume) := hint'.prod_right_ae
  have h3 : ∫ s : ℝ, (∫ p : ℝ × ℝ, initialRowIntegrand D u Z (s, p) ∂(volume.prod volume)) =
      ∫ s : ℝ, ∫ t : ℝ, ∫ r : ℝ, initialRowIntegrand D u Z (s, t, r) := by
    refine integral_congr_ae ?_
    filter_upwards [h2] with s hs
    rw [integral_prod _ hs]
  rw [show (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod (volume.prod volume) from rfl, h1, h3]
  simp only [initialRowIntegrand, Complex.ofReal_ofNat]
  ring

theorem J_finset_eq (C : Finset D.Row) (Z : ℝ) :
    J D (C : Set D.Row) 4 4 2 Z = ∑ u ∈ C, J D {u} 4 4 2 Z := by
  unfold J
  rw [finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [finsum_mem_singleton]

theorem norm_J_finset_le (C : Finset D.Row) (Z : ℝ) (hZ : 0 < Z) :
    ‖J D (C : Set D.Row) 4 4 2 Z‖ ≤
      ((2 * Real.pi) ^ 3)⁻¹ * ∑ u ∈ C, ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖ := by
  have hn : ‖((2 * (Real.pi : ℂ)) ^ 3)⁻¹‖ = ((2 * Real.pi) ^ 3)⁻¹ := by
    have : (2 * (Real.pi : ℂ)) ^ 3 = (((2 * Real.pi) ^ 3 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (by have := Real.pi_pos; positivity)]
  rw [J_finset_eq, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [J_singleton_eq D u Z hZ, norm_mul, hn]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (by have := Real.pi_pos; positivity)

theorem norm_J_set_le (C : Set D.Row) (hC : C.Finite) (Z : ℝ) (hZ : 0 < Z) :
    ‖J D C 4 4 2 Z‖ ≤
      ((2 * Real.pi) ^ 3)⁻¹ *
        ∑ u ∈ hC.toFinset, ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖ := by
  have h := norm_J_finset_le D hC.toFinset Z hZ
  rwa [Set.Finite.coe_toFinset] at h

theorem finset_partition_sum {ι : Type*} (f : ι → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f)
    (T : ℕ → Finset ι) (hT : Pairwise (Function.onFun Disjoint T)) :
    Summable (fun k => ∑ u ∈ T k, f u) ∧ ∑' k, ∑ u ∈ T k, f u ≤ ∑' u, f u := by
  have hnn : ∀ k, 0 ≤ ∑ u ∈ T k, f u := fun k => Finset.sum_nonneg fun u _ => hf0 u
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, ∑ u ∈ T k, f u ≤ ∑' u, f u := by
    intro n
    rw [← Finset.sum_biUnion (fun i _ j _ hij => hT hij)]
    exact hf.sum_le_tsum _ (fun i _ => hf0 i)
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

theorem dyadRows_disjoint {k j : ℕ} (h : k ≠ j) :
    Disjoint (dyadRows D ((2 : ℝ) ^ k)) (dyadRows D ((2 : ℝ) ^ j)) := by
  rw [Set.disjoint_left]
  intro u hk hj
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have h1 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hlt
    have h2 := hk.2
    have h3 := hj.1
    rw [pow_succ] at h1
    linarith
  · have h1 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hlt
    have h2 := hj.2
    have h3 := hk.1
    rw [pow_succ] at h1
    linarith

def nonprincipalDyad (k : ℕ) : Set D.Row := dyadRows D ((2 : ℝ) ^ k) \ principalRows D

theorem nonprincipalDyad_finite (k : ℕ) : (nonprincipalDyad D k).Finite :=
  (ActualRowCount.dyadRows_finite D _).subset Set.diff_subset

def Jnp (k : ℕ) (Z : ℝ) : ℂ := J D (nonprincipalDyad D k) 4 4 2 Z

theorem norm_Jnp_le (k : ℕ) (Z : ℝ) (hZ : 0 < Z) :
    ‖Jnp D k Z‖ ≤ ((2 * Real.pi) ^ 3)⁻¹ *
      ∑ u ∈ (nonprincipalDyad_finite D k).toFinset,
        ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖ :=
  norm_J_set_le D _ (nonprincipalDyad_finite D k) Z hZ

def rowNormTotal (Z : ℝ) : ℝ := ∑' u : D.Row, ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖

private theorem partition_facts (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun k : ℕ => ∑ u ∈ (nonprincipalDyad_finite D k).toFinset,
      ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖) ∧
    ∑' k : ℕ, ∑ u ∈ (nonprincipalDyad_finite D k).toFinset,
      ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖ ≤ rowNormTotal D Z := by
  refine finset_partition_sum _ (fun u => integral_nonneg fun t => norm_nonneg _)
    (rowIntegrand_norm_summable D Z hZ) (fun k => (nonprincipalDyad_finite D k).toFinset) ?_
  intro k j hkj
  rw [Function.onFun, Finset.disjoint_left]
  intro u hk hj
  rw [Set.Finite.mem_toFinset] at hk hj
  exact Set.disjoint_left.mp (dyadRows_disjoint D hkj) hk.1 hj.1

theorem Jnp_norm_summable (Z : ℝ) (hZ : 0 < Z) : Summable (fun k : ℕ => ‖Jnp D k Z‖) := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => norm_Jnp_le D k Z hZ)
    ((partition_facts D Z hZ).1.mul_left _)

theorem Jnp_norm_tsum_le (Z : ℝ) (hZ : 0 < Z) :
    ∑' k : ℕ, ‖Jnp D k Z‖ ≤ ((2 * Real.pi) ^ 3)⁻¹ * rowNormTotal D Z := by
  obtain ⟨hs, hle⟩ := partition_facts D Z hZ
  calc ∑' k : ℕ, ‖Jnp D k Z‖ ≤ ∑' k : ℕ, ((2 * Real.pi) ^ 3)⁻¹ *
        ∑ u ∈ (nonprincipalDyad_finite D k).toFinset,
          ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖ :=
        (Jnp_norm_summable D Z hZ).tsum_le_tsum (fun k => norm_Jnp_le D k Z hZ) (hs.mul_left _)
    _ = ((2 * Real.pi) ^ 3)⁻¹ * ∑' k : ℕ, ∑ u ∈ (nonprincipalDyad_finite D k).toFinset,
          ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖ := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by have := Real.pi_pos; positivity)

def weightExp : ℝ := Scales.xExponent / 2 + 3 + 2 * Scales.smoothingExponent + 3 * Scales.yExponent

theorem weightExp_nonneg : 0 ≤ weightExp := by
  unfold weightExp Scales.xExponent Scales.smoothingExponent Scales.yExponent; norm_num

theorem norm_weight_scale (Z : ℝ) (hZ : 0 < Z) (ξ w z : ℂ) (hξ : ξ.re = 4) (hw : w.re = 4)
    (hz : z.re = 2) :
    ‖NormalizedProbe.tripleMellinWeight D.recipe.probe (Scales.xScale Z) (Scales.yScale Z) Z ξ w z‖ =
      (Z / 2) ^ weightExp *
        ‖NormalizedProbe.tripleMellinWeight D.recipe.probe (Scales.xScale 2) (Scales.yScale 2) 2 ξ w z‖ := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [tripleMellinWeight_eq D Z hZ, tripleMellinWeight_eq D 2 h2]
  simp only [norm_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ, Complex.norm_cpow_eq_rpow_re_of_pos h2]
  have hre : ((((Scales.xExponent / 2 : ℝ)) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
      (Scales.yExponent : ℂ) * (w - 1)).re = weightExp := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, hξ, hw, hz, weightExp]
    ring
  rw [hre, Real.div_rpow hZ.le h2.le]
  have : (2 : ℝ) ^ weightExp ≠ 0 := (Real.rpow_pos_of_pos h2 _).ne'
  field_simp

theorem norm_row_scale (u : D.Row) (Z : ℝ) (hZ : 0 < Z) (t : ℝ × ℝ × ℝ) :
    ‖initialRowIntegrand D u Z t‖ = (Z / 2) ^ weightExp * ‖initialRowIntegrand D u 2 t‖ := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : (NormalizedProbe.initialMellinPoint t).1.re = 4 := by
    simp [NormalizedProbe.initialMellinPoint]
  have h2' : (NormalizedProbe.initialMellinPoint t).2.1.re = 4 := by
    simp [NormalizedProbe.initialMellinPoint]
  have h3 : (NormalizedProbe.initialMellinPoint t).2.2.re = 2 := by
    simp [NormalizedProbe.initialMellinPoint]
  have hw := norm_weight_scale D Z hZ (NormalizedProbe.initialMellinPoint t).1
    (NormalizedProbe.initialMellinPoint t).2.1 (NormalizedProbe.initialMellinPoint t).2.2 h1 h2' h3
  rw [rowIntegrand_eq_tsum D u Z hZ, rowIntegrand_eq_tsum D u 2 h2]
  simp only [NormalizedProbe.initialTripleMellinSummand]
  rw [tsum_mul_left, tsum_mul_left]
  simp only [norm_mul, hw]
  ring

theorem rowNormTotal_scale (Z : ℝ) (hZ : 0 < Z) :
    rowNormTotal D Z = (Z / 2) ^ weightExp * rowNormTotal D 2 := by
  unfold rowNormTotal
  have : ∀ u : D.Row, ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u Z t‖ =
      (Z / 2) ^ weightExp * ∫ t : ℝ × ℝ × ℝ, ‖initialRowIntegrand D u 2 t‖ := by
    intro u
    rw [← integral_const_mul]
    congr 1
    funext t
    exact norm_row_scale D u Z hZ t
  simp_rw [this]
  exact tsum_mul_left

theorem rowNormTotal_bdd_on_compact (Z₀ : ℝ) :
    ∃ C : ℝ, ∀ Z ∈ Set.Icc (2 : ℝ) Z₀, rowNormTotal D Z ≤ C := by
  refine ⟨(Z₀ / 2) ^ weightExp * rowNormTotal D 2, fun Z hZ => ?_⟩
  rw [rowNormTotal_scale D Z (by linarith [hZ.1])]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · exact Real.rpow_le_rpow (by linarith [hZ.1]) (by linarith [hZ.2]) weightExp_nonneg
  · exact tsum_nonneg fun u => integral_nonneg fun t => norm_nonneg _

theorem Jnp_norm_tsum_bdd_on_compact (Z₀ : ℝ) :
    ∃ C : ℝ, ∀ Z ∈ Set.Icc (2 : ℝ) Z₀, ∑' k : ℕ, ‖Jnp D k Z‖ ≤ C := by
  obtain ⟨C, hC⟩ := rowNormTotal_bdd_on_compact D Z₀
  refine ⟨((2 * Real.pi) ^ 3)⁻¹ * C, fun Z hZ => ?_⟩
  refine (Jnp_norm_tsum_le D Z (by linarith [hZ.1])).trans ?_
  exact mul_le_mul_of_nonneg_left (hC Z hZ) (by have := Real.pi_pos; positivity)

end

end DedekindZetaZeroFree.Quantitative.InitialDyadDomination

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllowedRows.Summability
section







namespace DedekindZetaZeroFree.Quantitative.Rows

noncomputable section

open DedekindZetaZeroFree NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

def nonprincipalDyad (k : ℕ) : Set D.Row :=
  {u | u.u ≠ 1} ∩ PoissonKernel.dyadRows D ((2 : ℝ) ^ k)

def dyadIntegral (k : ℕ) (Z : ℝ) : ℂ :=
  PoissonKernel.J D (nonprincipalDyad D k) 4 4 2 Z

def nonprincipalSum (Z : ℝ) : ℂ := ∑' k : ℕ, dyadIntegral D k Z

theorem dyadIntegral_summable (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun k : ℕ => ‖dyadIntegral D k Z‖) := by
  have hset : ∀ k : ℕ, nonprincipalDyad D k = InitialDyadDomination.nonprincipalDyad D k := by
    intro k
    ext u
    simp only [nonprincipalDyad, InitialDyadDomination.nonprincipalDyad, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_diff, PoissonKernel.principalRows]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => h1 h⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 h, h1⟩
  have key : ∀ k : ℕ, dyadIntegral D k Z = InitialDyadDomination.Jnp D k Z := by
    intro k
    unfold dyadIntegral InitialDyadDomination.Jnp
    rw [hset k]
  simp only [key]
  exact InitialDyadDomination.Jnp_norm_summable D Z hZ

private theorem dyadIntegral_eq (k : ℕ) (Z : ℝ) :
    dyadIntegral D k Z =
      PoissonKernel.J D (PoissonKernel.dyadRows D ((2 : ℝ) ^ k) \ PoissonKernel.principalRows D)
        4 4 2 Z := by
  have hset : nonprincipalDyad D k = InitialDyadDomination.nonprincipalDyad D k := by
    ext u
    simp only [nonprincipalDyad, InitialDyadDomination.nonprincipalDyad, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_diff, PoissonKernel.principalRows]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => h1 h⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 h, h1⟩
  unfold dyadIntegral
  rw [hset]
  try rfl

theorem nonprincipalSum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖nonprincipalSum D Z‖ ≤ C * Z ^ (717 / 2000 : ℝ) := by
  obtain ⟨A_F, ρ, hA, hconv, hρ⟩ := DetectorHeight.detector_height_exists D
  have hρpos : 0 < ρ := hρ.1
  obtain ⟨Cs, hCs, hS⟩ := RowsSmall.rows_small D (1 / 10000) (by norm_num)
  obtain ⟨Ce, hCe, Ze, hZe, hE⟩ :=
    RowsExceptional.rows_exceptional D A_F ρ hA hconv hρ (1 / 10000) (by norm_num)
  obtain ⟨Cg, hCg, Zg, hZg, hG⟩ :=
    RowsGoodCentral.rows_good_central D A_F ρ hA hconv hρ (1 / 10000) (by norm_num)
  obtain ⟨Ch, hCh, Zh, hZh, hH⟩ :=
    RowsHeightErrors.rows_height_errors D A_F ρ hA hconv hρ (10 / ρ + 1) (by linarith)
  obtain ⟨Cl, hCl, hL⟩ := RowsLarge.rows_large D (1 / 10000) (by norm_num)
  obtain ⟨U₀, hU₀, hsplit⟩ := RowDyadDecomposition.good_dyad_split D A_F ρ hA hconv hρ
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : ℝ, Z₀ = max (max (max Ze Zg) (max Zh (U₀ ^ 5))) 2 := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ := InitialDyadDomination.Jnp_norm_tsum_bdd_on_compact D Z₀
  have hC1 : 1 ≤ max (Cs + Ce + Cg + Ch + Cl) (max Cc 1) :=
    le_max_of_le_right (le_max_right _ _)
  refine ⟨max (Cs + Ce + Cg + Ch + Cl) (max Cc 1), lt_of_lt_of_le one_pos hC1, fun Z hZ => ?_⟩
  have hZ1 : 1 ≤ Z := by linarith
  have hZpos : 0 < Z := by linarith
  have hpow1 : 1 ≤ Z ^ (717 / 2000 : ℝ) := Real.one_le_rpow hZ1 (by norm_num)
  have hCpos : 0 < max (Cs + Ce + Cg + Ch + Cl) (max Cc 1) := lt_of_lt_of_le one_pos hC1
  by_cases hbig : Z₀ ≤ Z
  ·
    have hZe' : Ze ≤ Z := le_trans (by rw [hZ₀]; simp [le_max_iff]) hbig
    have hZg' : Zg ≤ Z := le_trans (by rw [hZ₀]; simp [le_max_iff]) hbig
    have hZh' : Zh ≤ Z := le_trans (by rw [hZ₀]; simp [le_max_iff]) hbig
    have hZU : U₀ ^ 5 ≤ Z := le_trans (by rw [hZ₀]; simp [le_max_iff]) hbig
    have hU0nn : 0 ≤ U₀ := by linarith
    have hU : ∀ k ∈ RowsExceptional.intermediateDyads Z, U₀ ≤ (2 : ℝ) ^ k := by
      intro k hk
      obtain ⟨h1, h2⟩ := RowsGoodCentral.mem_intermediateDyads hZ1 hk
      have : U₀ ≤ Z ^ Scales.smallCutoffExponent := by
        calc U₀ = (U₀ ^ 5) ^ Scales.smallCutoffExponent := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hU0nn]
              unfold Scales.smallCutoffExponent; norm_num
          _ ≤ Z ^ Scales.smallCutoffExponent :=
              Real.rpow_le_rpow (pow_nonneg hU0nn 5) hZU (by unfold Scales.smallCutoffExponent; norm_num)
      exact this.trans h1.le
    have hgood : ∑ k ∈ RowsExceptional.intermediateDyads Z,
          PoissonKernel.J D (RowsGoodCentral.goodRows D ρ ((2 : ℝ) ^ k)) 4 4 2 Z =
        ∑ k ∈ RowsExceptional.intermediateDyads Z,
            PoissonKernel.Jcentral D (RowsGoodCentral.goodRows D ρ ((2 : ℝ) ^ k))
              Scales.goodLine Scales.wLine Scales.zLine (((2 : ℝ) ^ k) ^ ρ) Z +
          ∑ k ∈ RowsExceptional.intermediateDyads Z,
            RowsHeightErrors.heightErrors D ρ ((2 : ℝ) ^ k) Z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => hsplit _ Z (hU k hk) hZ
    obtain ⟨_, heq⟩ := RowDyadDecomposition.dyad_five_piece D ρ Z hZ
    have hns : nonprincipalSum D Z = ∑' k : ℕ,
        PoissonKernel.J D (PoissonKernel.dyadRows D ((2 : ℝ) ^ k) \ PoissonKernel.principalRows D)
          4 4 2 Z := by
      unfold nonprincipalSum
      exact tsum_congr fun k => dyadIntegral_eq D k Z
    have key : ∀ a b c d e : ℂ, ‖a + b + (c + d) + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
      intro a b c d e
      have h1 := norm_add_le (a + b + (c + d)) e
      have h2 := norm_add_le (a + b) (c + d)
      have h3 := norm_add_le a b
      have h4 := norm_add_le c d
      linarith
    rw [hns, heq, hgood]
    have bs := hS Z hZ
    have be := hE Z hZe'
    have bg := hG Z hZg'
    have bh := hH Z hZh'
    have bl := (hL Z hZ).2
    have hp : ∀ e : ℝ, e ≤ 717 / 2000 → Z ^ e ≤ Z ^ (717 / 2000 : ℝ) :=
      fun e he => Real.rpow_le_rpow_of_exponent_le hZ1 he
    have e1 := mul_le_mul_of_nonneg_left
      (hp (Scales.mainExponent - 471999 / 10000000 + 1 / 10000) (by unfold Scales.mainExponent; norm_num)) hCs.le
    have e2 := mul_le_mul_of_nonneg_left
      (hp (Scales.mainExponent - 2617 / 80000 + 1 / 10000) (by unfold Scales.mainExponent; norm_num)) hCe.le
    have e3 := mul_le_mul_of_nonneg_left
      (hp (Scales.mainExponent - 7949 / 250000 + 1 / 10000) (by unfold Scales.mainExponent; norm_num)) hCg.le
    have e4 := mul_le_mul_of_nonneg_left
      (hp (Scales.mainExponent - 1) (by unfold Scales.mainExponent; norm_num)) hCh.le
    have e5 := mul_le_mul_of_nonneg_left
      (hp (Scales.mainExponent - 1481 / 2500 + 1 / 10000) (by unfold Scales.mainExponent; norm_num)) hCl.le
    have hfin : (Cs + Ce + Cg + Ch + Cl) * Z ^ (717 / 2000 : ℝ) ≤
        max (Cs + Ce + Cg + Ch + Cl) (max Cc 1) * Z ^ (717 / 2000 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    refine (key _ _ _ _ _).trans ?_
    linarith
  ·
    have hZc : Z ∈ Set.Icc (2 : ℝ) Z₀ := ⟨hZ, (not_le.mp hbig).le⟩
    have hb := hCc Z hZc
    have hsum := dyadIntegral_summable D Z hZpos
    calc ‖nonprincipalSum D Z‖ ≤ ∑' k : ℕ, ‖dyadIntegral D k Z‖ :=
          norm_tsum_le_tsum_norm hsum
      _ = ∑' k : ℕ, ‖InitialDyadDomination.Jnp D k Z‖ := by
          refine tsum_congr fun k => ?_
          exact congrArg norm (dyadIntegral_eq D k Z)
      _ ≤ Cc := hb
      _ ≤ max (Cs + Ce + Cg + Ch + Cl) (max Cc 1) :=
          (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ _ := le_mul_of_one_le_right hCpos.le hpow1

end

end DedekindZetaZeroFree.Quantitative.Rows

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.GeneralSupportMoment
section






namespace DedekindZetaZeroFree.MomentSources
open PrincipalMellin
open Filter Asymptotics
variable {F : Type} [Field F] [NumberField F]

private theorem actual_allowed_section
    (S : SArithmeticData F) (η : RayClassCharacter F S.modulus)
    (R : ActualRecipe S η) :
    ActualRowTransfer.AllowedSection R.A R.probe.coefficients R.probe.correction.B := by
  intro I
  have he : R.probe.allowed.generator I = ThetaReflectionData.rowUnit R.A
      ⟨R.probe.coefficients.generator I, (R.probe.coefficients.generates I).1⟩ := by
    apply Units.ext
    exact R.probe.sameGenerator I
  have h := R.probe.allowed.allowed I
  rw [R.probe.sameComplement, he] at h
  exact h

noncomputable section
open scoped Classical NumberField

private theorem mask_reindex (A : SArithmeticData F) (P Q : ℝ)
    (f : A.Exterior → A.Exterior → ℝ) :
    (∑' h : A.Exterior, ∑' d : A.Exterior,
      if Powerful h.val ∧ Squarefree d.val ∧ h.val ⊔ d.val = ⊤ ∧
        P ≤ A.exteriorNorm h ∧ A.exteriorNorm h < 2 * P ∧
        Q ≤ A.exteriorNorm d ∧ A.exteriorNorm d < 2 * Q then f h d else 0) =
    ∑' h : exteriorPowerfulDyad A.cS P,
      ∑' d : RMRetainedAggregation.rowDyad A h.val Q, f h.val d.val.val := by
  change _ = ∑' h : exteriorPowerfulDyad A.cS P,
    (fun h : A.Exterior => ∑' d : RMRetainedAggregation.rowDyad A h Q, f h d.val.val) h.val
  rw [tsum_subtype (exteriorPowerfulDyad A.cS P)
    (fun h : A.Exterior => ∑' d : RMRetainedAggregation.rowDyad A h Q, f h d.val.val)]
  apply tsum_congr
  intro h
  by_cases hh : h ∈ exteriorPowerfulDyad A.cS P
  · rw [Set.indicator_of_mem hh]
    rw [tsum_subtype (RMRetainedAggregation.rowDyad A h Q)
      (fun d : ExteriorSquarefreeIdeal A.cS => f h d.val)]
    simp only [RMRetainedAggregation.rowDyad, Set.indicator_apply, Set.mem_setOf_eq]
    change _ = ∑' d : {d : A.Exterior | Squarefree d.val},
      (fun d : A.Exterior =>
        if Q ≤ A.exteriorNorm d ∧ A.exteriorNorm d < 2 * Q ∧ d.val ⊔ h.val = ⊤
        then f h d else 0) d.val
    rw [tsum_subtype {d : A.Exterior | Squarefree d.val}
      (fun d : A.Exterior =>
        if Q ≤ A.exteriorNorm d ∧ A.exteriorNorm d < 2 * Q ∧ d.val ⊔ h.val = ⊤
        then f h d else 0)]
    apply tsum_congr
    intro d
    by_cases hd : Squarefree d.val
    · rw [Set.indicator_of_mem hd]
      have hhh : Powerful h.val ∧ P ≤ A.exteriorNorm h ∧
          A.exteriorNorm h < 2 * P := hh
      simp only [hhh.1, hhh.2.1, hhh.2.2, hd, true_and, and_true]
      congr 1
      simp [sup_comm, and_comm, and_left_comm, and_assoc]
    · rw [Set.indicator_of_notMem hd]
      simp [hd]
  · rw [Set.indicator_of_notMem hh]
    have hz : ∀ d : A.Exterior,
        (if Powerful h.val ∧ Squarefree d.val ∧ h.val ⊔ d.val = ⊤ ∧
          P ≤ A.exteriorNorm h ∧ A.exteriorNorm h < 2 * P ∧
          Q ≤ A.exteriorNorm d ∧ A.exteriorNorm d < 2 * Q then f h d else 0) = 0 := by
      intro d
      have hhh : ¬ (Powerful h.val ∧ P ≤ A.exteriorNorm h ∧
          A.exteriorNorm h < 2 * P) := hh
      split_ifs with hm
      · exact False.elim (hhh ⟨hm.1, hm.2.2.2.1, hm.2.2.2.2.1⟩)
      · rfl
    simp only [hz, tsum_zero]

private theorem dyadicBound_general
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
    (R : ActualRecipe S η) (M : SelectedMomentSource R)
    (Mexp : ℝ) (hMexp : 1 < Mexp)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    ActualRowTransfer.DyadicBound R.A R.probe.coefficients M.Ur
      Mexp Cstar := by
  obtain ⟨𝓕, h𝓕⟩ := PrincipalMellinGrowth.actual_quadratic_family_exists R
  letI := RMTailCutoff.Reindex.unit_finite R.A
  letI := Fintype.ofFinite R.A.UnitQuotient
  intro δ hδ
  obtain ⟨K, hK, hb⟩ := ReflectedMoment.separated_mean_square_bound
    R.A R.probe.allowed R.probe.unitReps R.σ M.psi M.primitive M.L M.norm_one M.H M.profiles 𝓕 h𝓕
    Mexp Cstar δ hMexp hCstar hδ
  refine ⟨(Fintype.card R.A.UnitQuotient + 1) * K, by positivity, ?_⟩
  intro Z P Q hZ hP hQ hPQ u hu
  rw [mask_reindex]
  letI := (exteriorPowerfulDyad_finite R.A.cS P).fintype
  letI (h : exteriorPowerfulDyad R.A.cS P) :=
    (RMRetainedAggregation.rowDyad_finite R.A h.val Q).fintype
  simp only [tsum_fintype]
  calc
    _ ≤ ∑ h : exteriorPowerfulDyad R.A.cS P,
        ∑ d : RMRetainedAggregation.rowDyad R.A h.val Q,
          ∑ v : R.A.UnitQuotient,
            ‖RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps
              R.σ M.psi (M.L v) (M.H v) h.val d.val.val Z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro h _
      apply Finset.sum_le_sum
      intro d _
      obtain ⟨v, hv⟩ := M.reflected_domination u hu h.val d.val.val h.property.1
        d.val.property (by simpa only [sup_comm] using d.property.2.2) Z (by linarith)
      exact hv.trans (Finset.single_le_sum (fun (w : R.A.UnitQuotient) _ =>
        sq_nonneg ‖RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps
          R.σ M.psi (M.L w) (M.H w) h.val d.val.val Z‖) (Finset.mem_univ v))
    _ = ∑ v : R.A.UnitQuotient,
        ReflectedMoment.separatedSquareMass R.A R.probe.allowed R.probe.unitReps
          R.σ M.psi (M.L v) (M.H v) Z P Q := by
      simp only [ReflectedMoment.separatedSquareMass, tsum_fintype]
      calc
        _ = ∑ h : exteriorPowerfulDyad R.A.cS P, ∑ v : R.A.UnitQuotient,
            ∑ d : RMRetainedAggregation.rowDyad R.A h.val Q,
              ‖RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps
                R.σ M.psi (M.L v) (M.H v) h.val d.val.val Z‖ ^ 2 :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ ≤ ∑ _v : R.A.UnitQuotient,
        K * Z ^ δ * Real.sqrt P * (Q + Q ^ 2 * P / Z) := by
      exact Finset.sum_le_sum (fun v _ => hb v Z P Q hZ hP hQ hPQ)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hscale : 0 ≤ K * Z ^ δ * Real.sqrt P * (Q + Q ^ 2 * P / Z) := by
        positivity
      nlinarith

end

end DedekindZetaZeroFree.MomentSources

namespace DedekindZetaZeroFree.Quantitative

open DedekindZetaZeroFree
open scoped NumberField Classical

theorem FixedData.moment {F : Type} [Field F] [NumberField F]
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus} (D : FixedData S η)
    (m : ℝ) (hm : 1 < m) (B : Set D.recipe.A.G) (hB : IsCompact B)
    (Cstar : ℝ) (hCstar : 0 < Cstar) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ∀ rows : Finset (ThetaReflectionData.Row D.recipe.A),
        (∀ r ∈ rows, ActualRowTransfer.rowShape D.recipe.A r ∈ B ∧
          D.recipe.A.exteriorNorm (ActualRowTransfer.rowIdeal D.recipe.A r) ≤ Cstar * Z ^ m) →
        (∑ r ∈ rows, ‖ThetaReflectionData.forwardB D.recipe.A D.recipe.probe.coefficients r Z‖ ^ 2) ≤
          C * Z ^ (2 * m - 1 + ε) := by
  classical
  obtain ⟨K, hK, hbound⟩ := ActualRowTransfer.balancedRowMass_bound_of_dyadic
    D.recipe.A D.recipe.probe.coefficients D.recipe.classKilled D.recipe.probe.correction.H
    D.recipe.probe.correction.B D.recipe.probe.correction.B_complement
    (MomentSources.actual_allowed_section S η D.recipe) D.recipe.probe.sixthUnitCharacters
    D.source.Ur D.source.units B hB m Cstar ε hm hCstar hε
    (MomentSources.dyadicBound_general D.recipe D.source m hm Cstar hCstar)
  refine ⟨K, hK, ?_⟩
  intro Z hZ rows hrows
  exact hbound Z (by linarith) rows hrows

theorem FixedData.moment_m₀ {F : Type} [Field F] [NumberField F]
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus} (D : FixedData S η)
    (B : Set D.recipe.A.G) (hB : IsCompact B)
    (Cstar : ℝ) (hCstar : 0 < Cstar) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
      ∀ rows : Finset (ThetaReflectionData.Row D.recipe.A),
        (∀ r ∈ rows, ActualRowTransfer.rowShape D.recipe.A r ∈ B ∧
          D.recipe.A.exteriorNorm (ActualRowTransfer.rowIdeal D.recipe.A r) ≤
            Cstar * Z ^ Scales.supportExponent) →
        (∑ r ∈ rows, ‖ThetaReflectionData.forwardB D.recipe.A D.recipe.probe.coefficients r Z‖ ^ 2) ≤
          C * Z ^ (2 * Scales.supportExponent - 1 + ε) := by
  refine D.moment Scales.supportExponent ?_ B hB Cstar hCstar ε hε
  unfold Scales.supportExponent; norm_num

end DedekindZetaZeroFree.Quantitative

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.FixedProbeBound
section






set_option synthInstance.maxHeartbeats 160000

namespace DedekindZetaZeroFree.Quantitative.ReflectedProbe

open DedekindZetaZeroFree PoissonProbe
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000
open scoped NumberField Classical
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]

private theorem norm_continuous (A : SArithmeticData F) : Continuous A.norm := by
  unfold SArithmeticData.norm
  fun_prop

private theorem normalizeShape_continuous (A : SArithmeticData F) :
    Continuous (normalizeShape A) := by
  exact continuous_id.div' (A.continuous_radialSection.comp
    ((norm_continuous A).subtype_mk (norm_pos A)))

private theorem localPoint_injective (A : SArithmeticData F) :
    Function.Injective (NormalizedProbe.asLocalPoint A) := by
  intro x y h
  apply Prod.ext
  · funext w
    apply Units.ext
    exact congrFun (congrArg Prod.fst h) w
  · funext v
    apply Units.ext
    exact congrFun (congrArg Prod.snd h) v

private theorem scaled_row_shape (A : SArithmeticData F) (T : ℝ) (hT : 0 < T)
    (K : Set A.G) (m : ThetaReflectionData.Row A)
    (hm : m.val ∈ NormalizedProbe.scaledIntegralRows A T K) :
    ∃ k ∈ K, ActualRowTransfer.rowShape A m = normalizeShape A k ∧
      A.exteriorNorm (ActualRowTransfer.rowIdeal A m) = T * A.norm k := by
  obtain ⟨k, hk, he⟩ := hm
  have hd : NormalizedProbe.asLocalPoint A (A.diagonal (ThetaReflectionData.rowUnit A m)) =
      sLocalDiagonal F A.Sf (m.val : F) := by
    ext w <;> rfl
  have hg : A.diagonal (ThetaReflectionData.rowUnit A m) =
      A.radialSection T hT * k := by
    apply localPoint_injective A
    rw [hd, he]
    simp only [NormalizedProbe.radialSection, dif_pos hT]
  have hn : A.exteriorNorm (ActualRowTransfer.rowIdeal A m) = T * A.norm k := by
    rw [← A.generator_norm (ActualRowTransfer.rowIdeal A m) m.val
      ⟨m.property, ActualRowTransfer.span_rowIdeal A m⟩
      (ThetaReflectionData.rowUnit A m) (by rfl), hg]
    have hmul (x y : A.G) : A.norm (x * y) = A.norm x * A.norm y := by
      simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
        Units.val_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
      ring
    rw [hmul, A.norm_radialSection]
  refine ⟨k, hk, ?_, hn⟩
  unfold ActualRowTransfer.rowShape normalizeShape
  rw [hg]
  simp only [hn, A.radialSection_mul T (A.norm k) hT (norm_pos A k)]
  simp only [mul_div_mul_left_eq_div]

private theorem integrand_eq_rows (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (P : NormalizedProbe.DomainData A)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (X Y Z : ℝ) (hY : 0 < Y) (t : A.G1) (rs : Finset A.R)
    (hterm : ∀ (s : A.Exterior) (m : A.R), W1 (A.exteriorNorm s / Y) ≠ 0 →
      W0 (sLocalDiagonal F A.Sf (m : F) *
        NormalizedProbe.asLocalPoint A (((t : A.G) *
          NormalizedProbe.radialSection A (A.exteriorNorm s * X))⁻¹)) ≠ 0 → m ∈ rs) :
    NormalizedProbe.integrand A D P W0 W1 X Y Z t =
      ∑ m ∈ rs, NormalizedProbe.additiveCoefficient A D W0 W1 X Y t m *
        NormalizedProbe.rowB A D m Z := by
  classical
  let ss := (NormalizedProbe.exterior_weight_finite A W1 Y hY).toFinset
  let c : A.Exterior → A.R → ℂ := fun s m =>
    (W1 (A.exteriorNorm s / Y) : ℂ) *
      (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ * NormalizedProbe.gaussRow A D s m *
      W0 (sLocalDiagonal F A.Sf (m : F) *
        NormalizedProbe.asLocalPoint A (((t : A.G) *
          NormalizedProbe.radialSection A (A.exteriorNorm s * X))⁻¹))
  have hcs (s : A.Exterior) (hs : s ∉ ss) (m : A.R) : c s m = 0 := by
    have hw : W1 (A.exteriorNorm s / Y) = 0 := by
      simpa only [ss, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] using hs
    simp [c, hw]
  have hcm (s : A.Exterior) (m : A.R) (hm : m ∉ rs) : c s m = 0 := by
    by_cases hw : W1 (A.exteriorNorm s / Y) = 0
    · simp [c, hw]
    · have hw0 : W0 (sLocalDiagonal F A.Sf (m : F) *
        NormalizedProbe.asLocalPoint A (((t : A.G) *
          NormalizedProbe.radialSection A (A.exteriorNorm s * X))⁻¹)) = 0 := by
        by_contra hh
        exact hm (hterm s m hw hh)
      simp only [c, hw0, mul_zero]
  have hinner (s : A.Exterior) :
      ((W1 (A.exteriorNorm s / Y) : ℂ) *
        (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹) *
      (∑' m : A.R, NormalizedProbe.gaussRow A D s m *
        W0 (sLocalDiagonal F A.Sf (m : F) *
          NormalizedProbe.asLocalPoint A (((t : A.G) *
            NormalizedProbe.radialSection A (A.exteriorNorm s * X))⁻¹)) *
        NormalizedProbe.rowB A D m Z) =
      ∑ m ∈ rs, c s m * NormalizedProbe.rowB A D m Z := by
    rw [← tsum_mul_left]
    simp only [← mul_assoc]
    change (∑' m, c s m * NormalizedProbe.rowB A D m Z) = _
    exact tsum_eq_sum (fun m hm => by rw [hcm s m hm, zero_mul])
  unfold NormalizedProbe.integrand
  simp_rw [hinner]
  rw [tsum_eq_sum (s := ss) (fun s hs => by simp [hcs s hs])]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  unfold NormalizedProbe.additiveCoefficient
  change _ = (Y⁻¹ : ℂ) * (∑' s, c s m) * NormalizedProbe.rowB A D m Z
  rw [tsum_eq_sum (s := ss) (fun s hs => hcs s hs m), mul_assoc, Finset.sum_mul]

private theorem general_bound (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (hmoment : ∀ Kshape : Set A.G, IsCompact Kshape → ∀ Cstar : ℝ, 0 < Cstar →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
        ∀ rows : Finset (ThetaReflectionData.Row A),
          (∀ r ∈ rows, ActualRowTransfer.rowShape A r ∈ Kshape ∧
            A.exteriorNorm (ActualRowTransfer.rowIdeal A r) ≤ Cstar * Z ^ Scales.supportExponent) →
          (∑ r ∈ rows, ‖ThetaReflectionData.forwardB A P.coefficients r Z‖ ^ 2) ≤
            C * Z ^ (2 * Scales.supportExponent - 1 + ε))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 ≤ Cε ∧ ∀ Z : ℝ, 2 ≤ Z →
      ‖NormalizedProbe.probe A P.coefficients P.domain P.W0 P.W1
        (Scales.xScale Z) (Scales.yScale Z) Z‖ ≤ Cε * Z ^ (Scales.reflectedExponent + ε) := by
  classical
  letI : MeasurableSpace A.G1 := borel _
  letI : BorelSpace A.G1 := ⟨rfl⟩
  letI : MeasureTheory.Measure.IsHaarMeasure P.domain.measure := P.domain.haar
  obtain ⟨Kbox, hKbox, hsupport⟩ := NormalizedProbe.additiveCoefficient_uniform_support A
    P.domain.domain P.domain.relativelyCompact P.W0 P.compactSupport P.supportUnits P.W1
  let Kshape := normalizeShape A '' Kbox
  have hKshape : IsCompact Kshape := hKbox.image (normalizeShape_continuous A)
  obtain ⟨Cstar, hCstar⟩ := hKbox.exists_bound_of_continuousOn (norm_continuous A).continuousOn
  let Cnorm := max Cstar 1
  have hCnorm : 0 < Cnorm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨KB, hKB, hmomentB⟩ := hmoment Kshape hKshape Cnorm hCnorm (2 * ε) (by positivity)
  obtain ⟨CA, hCA, henergy⟩ := NormalizedProbe.principal_additiveCoefficient_square_energy
    A σ η hS P P.domain.domain P.domain.relativelyCompact
  have hmass : P.domain.measure P.domain.domain < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono subset_closure)
      P.domain.relativelyCompact.measure_lt_top
  refine ⟨Real.sqrt (2 * CA * KB) * P.domain.measure.real P.domain.domain, by positivity, ?_⟩
  intro Z hZ
  have hZpos : 0 < Z := by linarith
  have hZone : 1 ≤ Z := by linarith
  have hX : 1 ≤ Scales.xScale Z := Real.one_le_rpow hZone (by unfold Scales.xExponent; norm_num)
  have hY : 1 ≤ Scales.yScale Z := Real.one_le_rpow hZone (by unfold Scales.yExponent; norm_num)
  have hXpos : 0 < Scales.xScale Z := lt_of_lt_of_le zero_lt_one hX
  have hYpos : 0 < Scales.yScale Z := lt_of_lt_of_le zero_lt_one hY
  have hYX : Scales.yScale Z ≤ Scales.xScale Z :=
    Real.rpow_le_rpow_of_exponent_le hZone (by unfold Scales.xExponent Scales.yExponent; norm_num)
  have hXY : Scales.xScale Z * Scales.yScale Z = Z ^ Scales.supportExponent := by
    unfold Scales.xScale Scales.yScale; rw [← Real.rpow_add hZpos]; congr 1
    unfold Scales.xExponent Scales.yExponent Scales.supportExponent; norm_num
  have key : Z ^ (2 * Scales.supportExponent - 1 + 2 * ε) =
      Z ^ ((Scales.reflectedExponent + ε) * 2) * Scales.yScale Z := by
    unfold Scales.yScale
    rw [← Real.rpow_add hZpos]
    congr 1
    unfold Scales.supportExponent Scales.reflectedExponent Scales.yExponent
    norm_num
    ring
  generalize hXg : Scales.xScale Z = X at *
  generalize hYg : Scales.yScale Z = Y at *
  have hYt : Y = Z ^ Scales.yExponent := by rw [← hYg]; rfl
  obtain ⟨hf, hs⟩ := hsupport X Y hXpos hYpos
  let rs := hf.toFinset
  let rows : Finset (ThetaReflectionData.Row A) := rs.subtype (fun m => m ≠ 0)
  have hB : (∑ m ∈ rows, ‖ThetaReflectionData.forwardB A P.coefficients m Z‖ ^ 2) ≤
      KB * Z ^ (2 * Scales.supportExponent - 1 + 2 * ε) := by
    apply hmomentB Z hZ rows
    intro m hm
    have hmem : m.val ∈ NormalizedProbe.scaledIntegralRows A (X * Y) Kbox := by
      exact hf.mem_toFinset.mp (Finset.mem_subtype.mp hm)
    obtain ⟨k, hk, hshape, hn⟩ := scaled_row_shape A (X * Y) (mul_pos hXpos hYpos)
      Kbox m hmem
    constructor
    · exact ⟨k, hk, hshape.symm⟩
    · rw [hn, hXY, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hZpos.le _)
      exact (le_abs_self (A.norm k)).trans ((hCstar k hk).trans (le_max_left _ _))
  have hBrs : (∑ m ∈ rs, ‖NormalizedProbe.rowB A P.coefficients m Z‖ ^ 2) ≤
      KB * Z ^ (2 * Scales.supportExponent - 1 + 2 * ε) := by
    have heq : (∑ m ∈ rows, ‖ThetaReflectionData.forwardB A P.coefficients m Z‖ ^ 2) =
        ∑ m ∈ rs, ‖NormalizedProbe.rowB A P.coefficients m Z‖ ^ 2 := by
      simp_rw [← NormalizedProbe.rowB_nonzero]
      dsimp only [rows]
      rw [Finset.sum_subtype_eq_sum_filter
        (fun m : A.R => ‖NormalizedProbe.rowB A P.coefficients m Z‖ ^ 2)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m hm hn
      have hz : m = 0 := by simpa only [Finset.mem_filter, hm, true_and, not_not] using hn
      simp [hz, NormalizedProbe.rowB]
    rwa [heq] at hB
  have hpoint : ∀ t ∈ P.domain.domain,
      ‖NormalizedProbe.integrand A P.coefficients P.domain P.W0 P.W1 X Y Z t‖ ≤
        Real.sqrt (2 * CA * KB) * Z ^ (Scales.reflectedExponent + ε) := by
    intro t ht
    have hterm := (hs t ht).1
    rw [integrand_eq_rows A P.coefficients P.domain P.W0 P.W1 X Y Z hYpos t rs
      (fun s m hw1 hw0 => hf.mem_toFinset.mpr (hterm s m hw1 hw0))]
    obtain ⟨hsummable, _, hsmall⟩ := henergy X Y hX hY t ht
    have hArs : (∑ m ∈ rs,
        ‖NormalizedProbe.additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m‖ ^ 2) ≤
        2 * CA / Y :=
      (Summable.sum_le_tsum rs (fun m _ => sq_nonneg _) hsummable).trans (hsmall hYX)
    calc
      _ ≤ ∑ m ∈ rs,
          ‖NormalizedProbe.additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m‖ *
          ‖NormalizedProbe.rowB A P.coefficients m Z‖ := by
        simpa only [norm_mul] using norm_sum_le rs (fun m =>
          NormalizedProbe.additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m *
            NormalizedProbe.rowB A P.coefficients m Z)
      _ ≤ Real.sqrt (∑ m ∈ rs,
          ‖NormalizedProbe.additiveCoefficient A P.coefficients P.W0 P.W1 X Y t m‖ ^ 2) *
          Real.sqrt (∑ m ∈ rs, ‖NormalizedProbe.rowB A P.coefficients m Z‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt (2 * CA / Y) *
          Real.sqrt (KB * Z ^ (2 * Scales.supportExponent - 1 + 2 * ε)) :=
        mul_le_mul (Real.sqrt_le_sqrt hArs) (Real.sqrt_le_sqrt hBrs)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * CA * KB) * Z ^ (Scales.reflectedExponent + ε) := by
        rw [← Real.sqrt_mul (by positivity), key]
        have hW : Z ^ ((Scales.reflectedExponent + ε) * 2) = (Z ^ (Scales.reflectedExponent + ε)) ^ 2 := by
          rw [Real.rpow_mul hZpos.le, Real.rpow_two]
        have hYne : Y ≠ 0 := hYpos.ne'
        rw [hW, show 2 * CA / Y * (KB * ((Z ^ (Scales.reflectedExponent + ε)) ^ 2 * Y)) =
          (2 * CA * KB) * (Z ^ (Scales.reflectedExponent + ε)) ^ 2 by field_simp]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hZpos.le _)]
  have hint := MeasureTheory.norm_setIntegral_le_of_norm_le_const hmass hpoint
  change ‖∫ t in P.domain.domain,
    NormalizedProbe.integrand A P.coefficients P.domain P.W0 P.W1 X Y Z t
      ∂P.domain.measure‖ ≤ _
  exact hint.trans_eq (by ring)

end DedekindZetaZeroFree.Quantitative.ReflectedProbe

namespace DedekindZetaZeroFree.Quantitative

open DedekindZetaZeroFree

theorem FixedData.Iscale_bound {F : Type} [Field F] [NumberField F]
    {S : SArithmeticData F} {η : RayClassCharacter F S.modulus} (D : FixedData S η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 < Cε ∧ ∀ Z : ℝ, 2 ≤ Z → ‖D.Iscale Z‖ ≤ Cε * Z ^ (Scales.reflectedExponent + ε) := by
  obtain ⟨C, hC0, hC⟩ := ReflectedProbe.general_bound D.recipe.A D.recipe.σ D.recipe.target
    D.recipe.traceBad D.recipe.probe
    (fun Kshape hK Cstar hCstar ε' hε' => D.moment_m₀ Kshape hK Cstar hCstar ε' hε') ε hε
  refine ⟨C + 1, by linarith, fun Z hZ => ?_⟩
  have h2 : 0 ≤ Z ^ (Scales.reflectedExponent + ε) := Real.rpow_nonneg (by linarith) _
  exact (hC Z hZ).trans (mul_le_mul_of_nonneg_right (by linarith) h2)

end DedekindZetaZeroFree.Quantitative

end
