-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0309
public import DZ436.P0299

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Sphere.RotationCalculus
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse
open MeasureTheory
open scoped BigOperators

noncomputable def radialExtension (F : Sphere → ℂ) (x : Ambient) : ℂ :=
  if hx : x ≠ 0 then
    F ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  else 0

def IsSphereSmooth (F : Sphere → ℂ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (radialExtension F) {x : Ambient | x ≠ 0}

noncomputable def rotationVector (i : Fin 3) (x : Ambient) : Ambient :=
  WithLp.toLp 2 (fun j : Fin 3 =>
    if j = i + 1 then -x (i + 2) else if j = i + 2 then x (i + 1) else 0)

noncomputable def rotationDeriv (i : Fin 3) (F : Sphere → ℂ) (x : Sphere) : ℂ :=
  fderiv ℝ (radialExtension F) (x : Ambient) (rotationVector i x)

noncomputable def rotationWord : List (Fin 3) → (Sphere → ℂ) → (Sphere → ℂ)
  | [], F => F
  | i :: w, F => rotationDeriv i (rotationWord w F)

noncomputable def rotationSup (n : ℕ) (F : Sphere → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ w : List (Fin 3), w.length ≤ n ∧
    ∃ x : Sphere, r = ‖rotationWord w F x‖}

noncomputable def positiveLaplacian (F : Sphere → ℂ) (x : Sphere) : ℂ :=
  -∑ i : Fin 3, rotationDeriv i (rotationDeriv i F) x

private theorem sphere_norm (x : Sphere) : ‖(x : Ambient)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property
private theorem sphere_ne_zero (x : Sphere) : (x : Ambient) ≠ 0 := by
  intro h
  have := sphere_norm x
  simp [h] at this
theorem radialExtension_sphere (F : Sphere → ℂ) (x : Sphere) : radialExtension F x = F x := by
  simp only [radialExtension, dif_pos (sphere_ne_zero x), sphere_norm, inv_one, one_smul]
private theorem puncture_open : IsOpen {x : Ambient | x ≠ 0} := isOpen_ne
private theorem normalize_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Ambient => ‖x‖⁻¹ • x) {x | x ≠ 0} := by
  intro x hx
  exact (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id).contDiffWithinAt
private theorem restrict_smooth (G : Ambient → ℂ)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G {x | x ≠ 0}) :
    IsSphereSmooth (fun x : Sphere => G x) := by
  have h := hG.comp normalize_smooth (fun x hx => by
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx)
  apply h.congr
  intro x hx
  simp only [radialExtension, dif_pos (show x ≠ 0 from hx), Function.comp_apply]
theorem rotationVector_smooth (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (rotationVector i) := by
  unfold rotationVector
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  simp only [rotationVector]
  split_ifs
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i + 2)).contDiff.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i + 1)).contDiff
  · exact contDiff_const
theorem rotationDeriv_smooth (i : Fin 3) {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    IsSphereSmooth (rotationDeriv i F) := by
  unfold rotationDeriv
  apply restrict_smooth (fun x : Ambient => fderiv ℝ (radialExtension F) x (rotationVector i x))
  exact (hF.fderiv_of_isOpen puncture_open (by simp)).clm_apply (rotationVector_smooth i).contDiffOn
theorem rotationWord_smooth (w : List (Fin 3)) {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    IsSphereSmooth (rotationWord w F) := by
  induction w with
  | nil => exact hF
  | cons i w ih => exact rotationDeriv_smooth i ih
theorem IsSphereSmooth.continuous {F : Sphere → ℂ} (hF : IsSphereSmooth F) : Continuous F := by
  have h : Continuous (fun x : Sphere => radialExtension F x) :=
    hF.continuousOn.comp_continuous continuous_subtype_val (fun x => sphere_ne_zero x)
  simpa only [radialExtension_sphere] using h
theorem IsSphereSmooth.add {F G : Sphere → ℂ} (hF : IsSphereSmooth F) (hG : IsSphereSmooth G) :
    IsSphereSmooth (fun x => F x + G x) := by
  apply (ContDiffOn.add hF hG).congr
  intro x hx
  simp only [radialExtension, dif_pos (show x ≠ 0 from hx), Function.comp_apply]
theorem IsSphereSmooth.neg {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    IsSphereSmooth (fun x => -F x) := by
  apply (ContDiffOn.neg hF).congr
  intro x hx
  simp only [radialExtension, dif_pos (show x ≠ 0 from hx), Function.comp_apply]
theorem IsSphereSmooth.const_mul (c : ℂ) {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    IsSphereSmooth (fun x => c * F x) := by
  apply ((contDiffOn_const (c := c)).mul hF).congr
  intro x hx
  simp only [radialExtension, dif_pos (show x ≠ 0 from hx), Function.comp_apply]
theorem IsSphereSmooth.sum {ι : Type*} (s : Finset ι) (F : ι → Sphere → ℂ)
    (hF : ∀ i ∈ s, IsSphereSmooth (F i)) : IsSphereSmooth (fun x => ∑ i ∈ s, F i x) := by
  classical
  apply (ContDiffOn.sum (fun i hi => hF i hi)).congr
  intro x hx
  simp only [radialExtension, dif_pos (show x ≠ 0 from hx)]
theorem positiveLaplacian_smooth {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    IsSphereSmooth (positiveLaplacian F) := by
  apply IsSphereSmooth.neg
  exact IsSphereSmooth.sum Finset.univ _ (fun i _ => rotationDeriv_smooth i (rotationDeriv_smooth i hF))
theorem rotationSup_nonneg (n : ℕ) (F : Sphere → ℂ) : 0 ≤ rotationSup n F := by
  apply Real.sSup_nonneg
  rintro r ⟨w, hw, x, rfl⟩
  exact norm_nonneg _
theorem rotationSup_bddAbove (n : ℕ) {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    BddAbove {r : ℝ | ∃ w : List (Fin 3), w.length ≤ n ∧ ∃ x : Sphere, r = ‖rotationWord w F x‖} := by
  have hc : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Ambient) 1)
  have hb : BddAbove (⋃ w ∈ {w : List (Fin 3) | w.length ≤ n}, Set.range (fun x : Sphere => ‖rotationWord w F x‖)) := by
    apply (List.finite_length_le (Fin 3) n).bddAbove_biUnion.mpr
    intro w hw
    simpa only [Set.image_univ] using isCompact_univ.bddAbove_image (IsSphereSmooth.continuous (rotationWord_smooth w hF)).norm.continuousOn
  apply hb.mono
  rintro r ⟨w, hw, x, rfl⟩
  exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hw, Set.mem_range_self x⟩⟩
theorem rotationWord_norm_le_rotationSup {F : Sphere → ℂ} (hF : IsSphereSmooth F) (w : List (Fin 3))
    {n : ℕ} (hw : w.length ≤ n) (x : Sphere) : ‖rotationWord w F x‖ ≤ rotationSup n F := by
  exact le_csSup (rotationSup_bddAbove n hF) ⟨w, hw, x, rfl⟩
theorem radialExtension_add (F G : Sphere → ℂ) :
    radialExtension (fun x => F x + G x) = fun x => radialExtension F x + radialExtension G x := by
  funext x
  unfold radialExtension
  split_ifs <;> simp
theorem radialExtension_const_mul (c : ℂ) (F : Sphere → ℂ) :
    radialExtension (fun x => c * F x) = fun x => c * radialExtension F x := by
  funext x
  unfold radialExtension
  split_ifs <;> simp
theorem radialExtension_neg (F : Sphere → ℂ) :
    radialExtension (fun x => -F x) = fun x => -radialExtension F x := by
  funext x
  unfold radialExtension
  split_ifs <;> simp
private theorem radial_diff_at {F : Sphere → ℂ} (hF : IsSphereSmooth F) (x : Sphere) :
    DifferentiableAt ℝ (radialExtension F) (x : Ambient) :=
  ((hF x (sphere_ne_zero x)).contDiffAt (puncture_open.mem_nhds (sphere_ne_zero x))).differentiableAt (by simp)
theorem rotationDeriv_add (i : Fin 3) {F G : Sphere → ℂ}
    (hF : IsSphereSmooth F) (hG : IsSphereSmooth G) :
    rotationDeriv i (fun x => F x + G x) = fun x => rotationDeriv i F x + rotationDeriv i G x := by
  funext x
  simp only [rotationDeriv, radialExtension_add, fderiv_fun_add (radial_diff_at hF x) (radial_diff_at hG x), ContinuousLinearMap.add_apply]
theorem rotationDeriv_const_mul (i : Fin 3) (c : ℂ) {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    rotationDeriv i (fun x => c * F x) = fun x => c * rotationDeriv i F x := by
  funext x
  simp only [rotationDeriv, radialExtension_const_mul, fderiv_const_mul (radial_diff_at hF x), ContinuousLinearMap.smul_apply, smul_eq_mul]
theorem rotationDeriv_neg (i : Fin 3) (F : Sphere → ℂ) :
    rotationDeriv i (fun x => -F x) = fun x => -rotationDeriv i F x := by
  funext x
  simp only [rotationDeriv, radialExtension_neg, fderiv_fun_neg, ContinuousLinearMap.neg_apply]
theorem rotationWord_add (w : List (Fin 3)) {F G : Sphere → ℂ}
    (hF : IsSphereSmooth F) (hG : IsSphereSmooth G) :
    rotationWord w (fun x => F x + G x) = fun x => rotationWord w F x + rotationWord w G x := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [rotationWord, ih, rotationDeriv_add i (rotationWord_smooth w hF) (rotationWord_smooth w hG)]
theorem rotationWord_const_mul (w : List (Fin 3)) (c : ℂ) {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    rotationWord w (fun x => c * F x) = fun x => c * rotationWord w F x := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [rotationWord, ih, rotationDeriv_const_mul i c (rotationWord_smooth w hF)]
theorem rotationWord_neg (w : List (Fin 3)) (F : Sphere → ℂ) :
    rotationWord w (fun x => -F x) = fun x => -rotationWord w F x := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [rotationWord, ih, rotationDeriv_neg]
theorem rotationWord_sum {ι : Type*} (s : Finset ι) (w : List (Fin 3)) (F : ι → Sphere → ℂ)
    (hF : ∀ i ∈ s, IsSphereSmooth (F i)) :
    rotationWord w (fun x => ∑ i ∈ s, F i x) = fun x => ∑ i ∈ s, rotationWord w (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    induction w with
    | nil => simp [rotationWord]
    | cons i w ih =>
      simp only [Finset.sum_empty] at ih ⊢
      simp only [rotationWord, ih, rotationDeriv]
      have hz : radialExtension (fun _ : Sphere => (0 : ℂ)) = fun _ => 0 := by
        funext x; simp [radialExtension]
      funext x
      unfold rotationDeriv
      rw [hz]
      simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [rotationWord_add w (hF a (Finset.mem_insert_self a s)) (IsSphereSmooth.sum s F (fun i hi => hF i (Finset.mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
theorem rotationWord_append (w v : List (Fin 3)) (F : Sphere → ℂ) :
    rotationWord (w ++ v) F = rotationWord w (rotationWord v F) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, rotationWord, ih]
theorem rotationWord_positiveLaplacian (w : List (Fin 3)) {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    rotationWord w (positiveLaplacian F) = fun x => -∑ i : Fin 3, rotationWord (w ++ [i,i]) F x := by
  unfold positiveLaplacian
  rw [rotationWord_neg, rotationWord_sum Finset.univ w _ (fun i _ => rotationDeriv_smooth i (rotationDeriv_smooth i hF))]
  simp only [rotationWord_append, rotationWord]

 theorem fractionalIntegral_integrable (α : ℝ) (hα : 0 < α)
    {F : Sphere → ℂ} (hF : IsSphereSmooth F) (x : Sphere) :
    Integrable (fun y => (fractionalKernel α x y : ℂ) * F y) sphereArea := by
  have hK := (fractionalKernel_mass α hα).2 x
  apply hK.1.ofReal.mul_bdd hF.continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => rotationWord_norm_le_rotationSup hF [] (n := 0) (by simp) y)

 theorem rotationSup_const_mul_le (n : ℕ) (c : ℂ) {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    rotationSup n (fun x => c * F x) ≤ ‖c‖ * rotationSup n F := by
  apply Real.sSup_le _ (mul_nonneg (norm_nonneg c) (rotationSup_nonneg n F))
  rintro r ⟨w, hw, x, rfl⟩
  rw [rotationWord_const_mul w c hF, norm_mul]
  exact mul_le_mul_of_nonneg_left (rotationWord_norm_le_rotationSup hF w hw x) (norm_nonneg c)
 theorem rotationSup_mono {n m : ℕ} (hnm : n ≤ m) {F : Sphere → ℂ} (hF : IsSphereSmooth F) :
    rotationSup n F ≤ rotationSup m F := by
  apply Real.sSup_le _ (rotationSup_nonneg m F)
  rintro r ⟨w, hw, x, rfl⟩
  exact rotationWord_norm_le_rotationSup hF w (hw.trans hnm) x

 theorem fractionalIntegral_add (α : ℝ) (hα : 0 < α)
    {F G : Sphere → ℂ} (hF : IsSphereSmooth F) (hG : IsSphereSmooth G) :
    fractionalIntegral α (fun x => F x + G x) =
      fun x => fractionalIntegral α F x + fractionalIntegral α G x := by
  funext x
  unfold fractionalIntegral
  simp only [mul_add]
  exact integral_add (fractionalIntegral_integrable α hα hF x) (fractionalIntegral_integrable α hα hG x)
 theorem fractionalIntegral_const_mul (α : ℝ) (c : ℂ) (F : Sphere → ℂ) :
    fractionalIntegral α (fun x => c * F x) = fun x => c * fractionalIntegral α F x := by
  funext x
  unfold fractionalIntegral
  simp only [← mul_assoc]
  conv_lhs => arg 2; ext y; rw [mul_comm _ c, mul_assoc]
  exact integral_const_mul c _
 theorem fractionalIntegral_neg (α : ℝ) (F : Sphere → ℂ) :
    fractionalIntegral α (fun x => -F x) = fun x => -fractionalIntegral α F x := by
  funext x
  simp only [fractionalIntegral, mul_neg, integral_neg]
 theorem fractionalIntegral_norm_le_of_bound (α : ℝ) (hα : 0 < α)
    (F : Sphere → ℂ) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) (x : Sphere) :
    ‖fractionalIntegral α F x‖ ≤ C := by
  have hK := (fractionalKernel_mass α hα).2 x
  calc
    _ ≤ ∫ y, fractionalKernel α x y * C ∂sphereArea := by
      apply norm_integral_le_of_norm_le (hK.1.mul_const _) (Filter.Eventually.of_forall _)
      intro y
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK.2.1 y)]
      exact mul_le_mul_of_nonneg_left (hC y) (hK.2.1 y)
    _ = _ := by rw [integral_mul_const, hK.2.2, one_mul]
 theorem fractionalIntegral_rotationSup_of_commutes (α : ℝ) (hα : 0 < α)
    {F : Sphere → ℂ} (hF : IsSphereSmooth F)
    (hcomm : ∀ w : List (Fin 3), rotationWord w (fractionalIntegral α F) =
      fractionalIntegral α (rotationWord w F)) (n : ℕ) :
    rotationSup n (fractionalIntegral α F) ≤ rotationSup n F := by
  apply Real.sSup_le _ (rotationSup_nonneg n F)
  rintro r ⟨w, hw, x, rfl⟩
  rw [hcomm]
  exact fractionalIntegral_norm_le_of_bound α hα _ _
    (fun y => rotationWord_norm_le_rotationSup hF w hw y) x

 theorem fractionalIntegral_rotationWord_of_deriv (α : ℝ)
    (hcomm : ∀ (i : Fin 3) (F : Sphere → ℂ), IsSphereSmooth F →
      rotationDeriv i (fractionalIntegral α F) = fractionalIntegral α (rotationDeriv i F))
    {F : Sphere → ℂ} (hF : IsSphereSmooth F) (w : List (Fin 3)) :
    rotationWord w (fractionalIntegral α F) = fractionalIntegral α (rotationWord w F) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [rotationWord, ih]
    exact hcomm i _ (rotationWord_smooth w hF)

theorem fractionalIntegral_rotation (α : ℝ) (hα : 0 < α)
    (F : Sphere → ℂ) (hF : IsSphereSmooth F) :
    (∀ x : Sphere, Integrable
      (fun y => (fractionalKernel α x y : ℂ) * F y) sphereArea) ∧
    IsSphereSmooth (fractionalIntegral α F) ∧
    (∀ w : List (Fin 3), rotationWord w (fractionalIntegral α F) =
      fractionalIntegral α (rotationWord w F)) ∧
    (∀ n : ℕ, rotationSup n (fractionalIntegral α F) ≤ rotationSup n F) := by
  have hsmooth : IsSphereSmooth (fractionalIntegral α F) :=
    RotationCalculus.fractionalIntegral_raw_smooth α hα F hF
  have hderiv : ∀ (i : Fin 3) (G : Sphere → ℂ), IsSphereSmooth G →
      rotationDeriv i (fractionalIntegral α G) = fractionalIntegral α (rotationDeriv i G) := by
    intro i G hG
    exact RotationCalculus.fractionalIntegral_raw_rotationDeriv α hα i G hG
  have hword : ∀ w : List (Fin 3), rotationWord w (fractionalIntegral α F) =
      fractionalIntegral α (rotationWord w F) :=
    fractionalIntegral_rotationWord_of_deriv α hderiv hF
  exact ⟨fractionalIntegral_integrable α hα hF, hsmooth, hword,
    fractionalIntegral_rotationSup_of_commutes α hα hF hword⟩

theorem positiveLaplacian_rotation_bound (F : Sphere → ℂ) (hF : IsSphereSmooth F) :
    IsSphereSmooth (positiveLaplacian F) ∧
    (∀ n : ℕ, 0 ≤ rotationSup n F) ∧
    (∀ n : ℕ, rotationSup n (fun x => F x + (9 / 2 : ℂ) * positiveLaplacian F x) ≤
      (29 / 2 : ℝ) * rotationSup (n + 2) F) := by
  refine ⟨positiveLaplacian_smooth hF, fun n => rotationSup_nonneg n F, fun n => ?_⟩
  apply Real.sSup_le _ (mul_nonneg (by norm_num) (rotationSup_nonneg (n + 2) F))
  rintro r ⟨w, hw, x, rfl⟩
  rw [rotationWord_add w hF (IsSphereSmooth.const_mul _ (positiveLaplacian_smooth hF)), rotationWord_const_mul w _ (positiveLaplacian_smooth hF)]
  simp only [rotationWord_positiveLaplacian w hF, norm_mul, norm_neg]
  have h1 : ‖rotationWord w F x‖ ≤ rotationSup (n + 2) F :=
    rotationWord_norm_le_rotationSup hF w (by omega) x
  have h2 : ‖∑ i : Fin 3, rotationWord (w ++ [i, i]) F x‖ ≤ 3 * rotationSup (n + 2) F := by
    calc
      _ ≤ ∑ i : Fin 3, ‖rotationWord (w ++ [i,i]) F x‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 3, rotationSup (n + 2) F := Finset.sum_le_sum (fun i _ =>
        rotationWord_norm_le_rotationSup hF _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) x)
      _ = _ := by simp
  have hnorm : ‖(9 / 2 : ℂ)‖ = (9 / 2 : ℝ) := by norm_num
  calc
    _ ≤ ‖rotationWord w F x‖ + (9 / 2 : ℝ) * ‖∑ i : Fin 3, rotationWord (w ++ [i,i]) F x‖ := by
      simpa only [norm_mul, norm_neg, hnorm] using
        norm_add_le (rotationWord w F x) ((9 / 2 : ℂ) * -∑ i : Fin 3, rotationWord (w ++ [i,i]) F x)
    _ ≤ rotationSup (n + 2) F + (9 / 2 : ℝ) * (3 * rotationSup (n + 2) F) :=
      add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = _ := by ring

open Set
open scoped Pointwise

noncomputable def sphereOrthogonal (e : Ambient ≃ₗᵢ[ℝ] Ambient) : Sphere ≃ₜ Sphere :=
  e.toHomeomorph.subtype (fun x => by
    change ‖x - 0‖ = 1 ↔ ‖e x - 0‖ = 1
    simp only [sub_zero, e.norm_map])
@[simp] theorem sphereOrthogonal_coe (e : Ambient ≃ₗᵢ[ℝ] Ambient) (x : Sphere) :
    (sphereOrthogonal e x : Ambient) = e x := rfl

theorem sphereOrthogonal_measurePreserving (e : Ambient ≃ₗᵢ[ℝ] Ambient) :
    MeasurePreserving (sphereOrthogonal e) sphereArea sphereArea := by
  have hraw : MeasurePreserving (sphereOrthogonal e) volume.toSphere volume.toSphere := by
    refine ⟨(sphereOrthogonal e).measurable, Measure.ext fun s hs => ?_⟩
    rw [(sphereOrthogonal e).measurableEmbedding.map_apply,
      Measure.toSphere_apply' _ ((sphereOrthogonal e).measurable hs), Measure.toSphere_apply' _ hs]
    congr 1
    have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' ((sphereOrthogonal e) ⁻¹' s)) =
        e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext z
      constructor
      · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨t, ht, e y, ⟨sphereOrthogonal e y, hy, rfl⟩, by simp⟩
      · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, heq⟩
        refine ⟨t, ht, e.symm y, ⟨(sphereOrthogonal e).symm y, ?_, rfl⟩, ?_⟩
        · simpa using hy
        · have := congrArg e.symm heq
          simpa using this
    rw [hset]
    exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _
  exact hraw.smul_measure _

noncomputable def rotationFlowMap (i : Fin 3) (t : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun x := WithLp.toLp 2 (fun j : Fin 3 =>
    if j = i then x i else if j = i + 1 then
      Real.cos t * x (i+1) - Real.sin t * x (i+2)
    else Real.sin t * x (i+1) + Real.cos t * x (i+2))
  map_add' x y := by ext j; simp only [PiLp.toLp_apply, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by ext j; simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem rotationFlowMap_inverse (i : Fin 3) (t : ℝ) (x : Ambient) :
    rotationFlowMap i (-t) (rotationFlowMap i t x) = x := by
  have ht := Real.cos_sq_add_sin_sq t
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [rotationFlowMap, Fin.reduceAdd, Real.sin_neg, Real.cos_neg] <;>
    nlinarith [congrArg (fun a : ℝ => a * x 0) ht,
      congrArg (fun a : ℝ => a * x 1) ht,
      congrArg (fun a : ℝ => a * x 2) ht]

theorem rotationFlowMap_norm (i : Fin 3) (t : ℝ) (x : Ambient) :
    ‖rotationFlowMap i t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have ht := Real.cos_sq_add_sin_sq t
  fin_cases i <;> simp only [Fin.sum_univ_three, rotationFlowMap, LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.toLp_apply, Fin.reduceAdd, Real.norm_eq_abs, sq_abs] <;>
    simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

noncomputable def rotationFlow (i : Fin 3) (t : ℝ) : Ambient ≃ₗᵢ[ℝ] Ambient where
  toLinearEquiv :=
    { rotationFlowMap i t with
      invFun := rotationFlowMap i (-t)
      left_inv := rotationFlowMap_inverse i t
      right_inv := fun x => by
        change rotationFlowMap i t (rotationFlowMap i (-t) x) = x
        simpa only [neg_neg] using rotationFlowMap_inverse i (-t) x }
  norm_map' := rotationFlowMap_norm i t

@[simp] theorem rotationFlow_apply (i : Fin 3) (t : ℝ) (x : Ambient) :
    rotationFlow i t x = rotationFlowMap i t x := rfl
@[simp] theorem rotationFlow_zero (i : Fin 3) (x : Ambient) : rotationFlow i 0 x = x := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [rotationFlowMap, rotationFlow, Fin.reduceAdd]
theorem rotationFlow_hasDerivAt (i : Fin 3) (x : Ambient) (t : ℝ) :
    HasDerivAt (fun t => rotationFlow i t x) (rotationVector i (rotationFlow i t x)) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hp : HasDerivAt (fun t => (rotationFlow i t x).ofLp)
      ((rotationVector i (rotationFlow i t x)).ofLp) t := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [rotationFlow_apply, rotationFlowMap, rotationVector, Fin.reduceAdd]
    all_goals
      first
      | exact hasDerivAt_const t _
      | convert ((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _) using 1 <;> ring
      | convert ((Real.hasDerivAt_sin t).mul_const _).add ((Real.hasDerivAt_cos t).mul_const _) using 1 <;> ring
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp

theorem sphereOrthogonal_rotationFlow_hasDerivAt (i : Fin 3) {F : Sphere → ℂ}
    (hF : IsSphereSmooth F) (x : Sphere) (t : ℝ) :
    HasDerivAt (fun t => F (sphereOrthogonal (rotationFlow i t) x))
      (rotationDeriv i F (sphereOrthogonal (rotationFlow i t) x)) t := by
  have hn : (sphereOrthogonal (rotationFlow i t) x : Ambient) ≠ 0 := by
    intro hz
    have hs := (sphereOrthogonal (rotationFlow i t) x).property
    simp [Metric.mem_sphere, hz] at hs
  have hd := ((hF _ hn).contDiffAt (isOpen_ne.mem_nhds hn)).differentiableAt (by simp)
  have hc := hd.hasFDerivAt.comp_hasDerivAt t (rotationFlow_hasDerivAt i (x : Ambient) t)
  simpa only [Function.comp_def, ← sphereOrthogonal_coe, radialExtension_sphere, rotationDeriv] using hc

end DedekindZetaZeroFree.ComplexFractionalInverse

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Sphere.ZonalRotationCommutation
section







namespace DedekindZetaZeroFree.ComplexFractionalInverse
open MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable def zonalPolynomial (N : ℕ) (p : Ambient × Ambient) : ℂ :=
  ((N + 1 : ℂ) / 2^N) * ((1 + inner ℝ p.1 p.2) : ℂ)^N

private theorem zonalPolynomial_smooth (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (zonalPolynomial N) := by
  exact contDiff_const.mul ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp
    (contDiff_fst.inner ℝ contDiff_snd))).pow N)

instance instCompactSpaceZonalRotationSphere : CompactSpace Sphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Ambient) 1)

set_option maxHeartbeats 800000 in
private theorem zonal_ambient_differentiable (N : ℕ) {F : Sphere → ℂ}
    (hF : Continuous F) (x : Ambient) :
    DifferentiableAt ℝ (fun z : Ambient => ∫ y : Sphere,
      zonalPolynomial N (z, y) * F y ∂sphereArea) x := by
  letI := sphereArea_isProbabilityMeasure
  let K := zonalPolynomial N
  let D (z : Ambient) (y : Sphere) : Ambient →L[ℝ] ℂ :=
    F y • (fderiv ℝ K (z, y)).comp (ContinuousLinearMap.inl ℝ Ambient Ambient)
  have hD : Continuous (fun p : Ambient × Sphere => D p.1 p.2) := by
    exact (hF.comp continuous_snd).smul
      ((((zonalPolynomial_smooth N).continuous_fderiv (by simp)).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).clm_comp
          continuous_const)
  have hK (z : Ambient) : Continuous (fun y : Sphere => K (z, y) * F y) :=
    (((zonalPolynomial_smooth N).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).mul hF)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x 1 |>.prod (isCompact_univ : IsCompact (univ : Set Sphere))).bddAbove_image hD.norm.continuousOn
  have hb : ∀ y z, z ∈ Metric.closedBall x 1 → ‖D z y‖ ≤ C := by
    intro y z hz
    exact hC (show ‖D z y‖ ∈ (fun p : Ambient × Sphere => ‖D p.1 p.2‖) ''
      (Metric.closedBall x 1 ×ˢ (univ : Set Sphere)) from ⟨(z, y), ⟨hz, mem_univ y⟩, rfl⟩)
  have hd : ∀ (y : Sphere) (z : Ambient), HasFDerivAt (fun z => K (z, y) * F y) (D z y) z := by
    intro y z
    have hp : HasFDerivAt (fun z : Ambient => (z, (y : Ambient)))
        (ContinuousLinearMap.inl ℝ Ambient Ambient) z := by
      convert (hasFDerivAt_id z).prodMk (hasFDerivAt_const (y : Ambient) z) using 1
      · rfl
      · ext v <;> rfl
    exact (((zonalPolynomial_smooth N).differentiable (by simp)
      (z, (y : Ambient))).hasFDerivAt.comp z hp).mul_const (F y)
  have hi := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := sphereArea) (F := fun z y => K (z, y) * F y) (F' := D)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall (fun z => (hK z).aestronglyMeasurable))
    ((hK x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun y z hz => hb y z hz)) (integrable_const C)
    (Filter.Eventually.of_forall (fun y z _ => hd y z))
  exact hi.differentiableAt

private theorem zonal_radial_differentiable (N : ℕ) {F : Sphere → ℂ}
    (hF : Continuous F) (x : Sphere) :
    DifferentiableAt ℝ (radialExtension (rawZonalIntegral N F)) (x : Ambient) := by
  have hn : (x : Ambient) ≠ 0 := by
    intro h
    have := x.property
    simp [Metric.mem_sphere, h] at this
  have hs : ‖(x : Ambient)‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using x.property
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Ambient => ‖z‖⁻¹ • z) (x : Ambient) :=
    ((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id
  have hd : DifferentiableAt ℝ
      ((fun v : Ambient => ∫ y : Sphere, zonalPolynomial N (v, y) * F y ∂sphereArea) ∘
        (fun z : Ambient => ‖z‖⁻¹ • z)) (x : Ambient) := by
    exact DifferentiableAt.comp (g := fun v : Ambient => ∫ y : Sphere,
        zonalPolynomial N (v, y) * F y ∂sphereArea)
      (f := fun z : Ambient => ‖z‖⁻¹ • z) (x : Ambient)
      (zonal_ambient_differentiable N hF _) (hnorm.differentiableAt (by simp))
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hn] with z hz
  simp only [radialExtension, dif_pos hz, Function.comp_def, rawZonalIntegral,
    zonalPolynomial]

private theorem zonal_orthogonal (N : ℕ) (e : Ambient ≃ₗᵢ[ℝ] Ambient)
    (F : Sphere → ℂ) (x : Sphere) :
    rawZonalIntegral N F (sphereOrthogonal e x) =
      rawZonalIntegral N (fun y => F (sphereOrthogonal e y)) x := by
  unfold rawZonalIntegral
  rw [← (sphereOrthogonal_measurePreserving e).integral_comp
    (sphereOrthogonal e).measurableEmbedding]
  simp only [sphereOrthogonal_coe, e.inner_map_map]

private theorem zonal_flow_derivative (N : ℕ) (i : Fin 3) {F : Sphere → ℂ}
    (hF : IsSphereSmooth F) (x : Sphere) (t : ℝ) :
    HasDerivAt (fun t => rawZonalIntegral N F (sphereOrthogonal (rotationFlow i t) x))
      (rawZonalIntegral N (rotationDeriv i F) (sphereOrthogonal (rotationFlow i t) x)) t := by
  letI := sphereArea_isProbabilityMeasure
  let K : Sphere → ℂ := fun y => zonalPolynomial N ((x : Ambient), y)
  let P : ℝ → Sphere → ℂ := fun t y => K y * F (sphereOrthogonal (rotationFlow i t) y)
  let P' : ℝ → Sphere → ℂ := fun t y => K y * rotationDeriv i F (sphereOrthogonal (rotationFlow i t) y)
  have hK : Continuous K := (zonalPolynomial_smooth N).continuous.comp
    (continuous_const.prodMk continuous_subtype_val)
  have hKi : Integrable K sphereArea :=
    hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : ∀ t, AEStronglyMeasurable (P t) sphereArea := by
    intro t
    exact hKi.aestronglyMeasurable.mul
      (hF.continuous.comp (sphereOrthogonal (rotationFlow i t)).continuous).aestronglyMeasurable
  have hm' : ∀ t, AEStronglyMeasurable (P' t) sphereArea := by
    intro t
    exact hKi.aestronglyMeasurable.mul
      ((rotationDeriv_smooth i hF).continuous.comp (sphereOrthogonal (rotationFlow i t)).continuous).aestronglyMeasurable
  have hi : Integrable (P t) sphereArea := by
    apply hKi.mul_bdd
      (hF.continuous.comp (sphereOrthogonal (rotationFlow i t)).continuous).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun y => rotationWord_norm_le_rotationSup hF [] (n := 0) (by simp) _)
  have hb : ∀ y t, ‖P' t y‖ ≤ ‖K y‖ * rotationSup 1 F := by
    intro y t
    dsimp [P']
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (rotationWord_norm_le_rotationSup hF [i] (n := 1) (by simp) _) (norm_nonneg _)
  have hd : ∀ y t, HasDerivAt (fun t => P t y) (P' t y) t := by
    intro y t
    exact (sphereOrthogonal_rotationFlow_hasDerivAt i hF y t).const_mul (K y)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := sphereArea) (s := univ) (F := P) (F' := P') (bound := fun y => ‖K y‖ * rotationSup 1 F)
    (x₀ := t) Filter.univ_mem (Filter.Eventually.of_forall hm) hi (hm' t)
    (Filter.Eventually.of_forall (fun y t _ => hb y t)) (hKi.norm.mul_const _)
    (Filter.Eventually.of_forall (fun y t _ => hd y t))
  have heq (u : ℝ) : (∫ y, P u y ∂sphereArea) =
      rawZonalIntegral N F (sphereOrthogonal (rotationFlow i u) x) :=
    (zonal_orthogonal N (rotationFlow i u) F x).symm
  have heq' : (∫ y, P' t y ∂sphereArea) =
      rawZonalIntegral N (rotationDeriv i F) (sphereOrthogonal (rotationFlow i t) x) :=
    (zonal_orthogonal N (rotationFlow i t) (rotationDeriv i F) x).symm
  simpa only [heq, heq'] using h.2

private theorem zonal_rotationDeriv (N : ℕ) (i : Fin 3) {F : Sphere → ℂ}
    (hF : IsSphereSmooth F) :
    rotationDeriv i (rawZonalIntegral N F) = rawZonalIntegral N (rotationDeriv i F) := by
  funext x
  have hf : HasFDerivAt (radialExtension (rawZonalIntegral N F))
      (fderiv ℝ (radialExtension (rawZonalIntegral N F)) (x : Ambient))
      (rotationFlow i 0 (x : Ambient)) := by
    simpa only [rotationFlow_zero] using
      (zonal_radial_differentiable N hF.continuous x).hasFDerivAt
  have hd := hf.comp_hasDerivAt 0 (rotationFlow_hasDerivAt i (x : Ambient) 0)
  have he : sphereOrthogonal (rotationFlow i 0) x = x := by
    apply Subtype.ext
    exact rotationFlow_zero i x
  have hd' : HasDerivAt
      (fun t => rawZonalIntegral N F (sphereOrthogonal (rotationFlow i t) x))
      (rotationDeriv i (rawZonalIntegral N F) x) 0 := by
    simpa only [Function.comp_def, ← sphereOrthogonal_coe, radialExtension_sphere,
      he, rotationDeriv] using hd
  have hc := zonal_flow_derivative N i hF x 0
  rw [he] at hc
  exact hd'.unique hc

theorem rawZonalIntegral_rotationWord (N : ℕ) (F : Sphere → ℂ)
    (hF : IsSphereSmooth F) (w : List (Fin 3)) :
    rotationWord w (rawZonalIntegral N F) =
      rawZonalIntegral N (rotationWord w F) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [rotationWord, ih]
    exact zonal_rotationDeriv N i (rotationWord_smooth w hF)

end DedekindZetaZeroFree.ComplexFractionalInverse

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.HopfMatrixCoordinates
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open KPCplxCharacterHaar KPCplxIntertwinerEigenvalues

def HasHopfCoordinates (H : ComplexSU2 → Sphere) : Prop :=
  ∀ k, (H k : Ambient) =
    WithLp.toLp 2 (fun i => (compactSphereCoordinate k i).re)

theorem upperTriangular_coe_matrix (a d : ℂˣ) (b : ℂ) :
    ((KPCplxPrincipalSeriesCharts.upperTriangular a d b : KPCplxCharacterHaar.ComplexGL2) :
      Matrix (Fin 2) (Fin 2) ℂ) = !![(a : ℂ), b; 0, (d : ℂ)] := by
  rfl

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Sphere.SmoothPolynomialDensity
section








namespace DedekindZetaZeroFree.ComplexFractionalInverse
open KPCplxIntertwinerEigenvalues
open scoped BigOperators

noncomputable def polynomialSphere (p : MvPolynomial (Fin 3) ℂ) (x : Sphere) : ℂ :=
  MvPolynomial.eval (fun i => ((x : Ambient) i : ℂ)) p

theorem homogeneous_eval_scale {p : MvPolynomial (Fin 3) ℂ} {ℓ : ℕ}
    (hp : p.IsHomogeneous ℓ) (t : ℂ) (x : Fin 3 → ℂ) :
    MvPolynomial.eval (fun i => t * x i) p = t ^ ℓ * MvPolynomial.eval x p := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i : Fin 3, d i = ℓ := by
    have hh := hp (MvPolynomial.mem_support_iff.mp hd)
    change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) d = ℓ at hh
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at hh
    exact hh
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hdeg]
  ring
theorem homogeneous_sphere_eq_zero {p : MvPolynomial (Fin 3) ℂ} {ℓ : ℕ}
    (hp : p.IsHomogeneous ℓ) (h : ∀ x : Sphere, polynomialSphere p x = 0) : p = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => by simpa using Set.infinite_univ.image Complex.ofReal_injective.injOn)
  intro z hz
  have hreal : ∀ i : Fin 3, ∃ r : ℝ, (r : ℂ) = z i := fun i => hz i (Set.mem_univ _)
  choose r hr using hreal
  let x : Ambient := WithLp.toLp 2 r
  have eval_real (y : Ambient) (hy : y ≠ 0) :
      MvPolynomial.eval (fun i => (y i : ℂ)) p = 0 := by
    let u : Sphere := ⟨‖y‖⁻¹ • y, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
    have hu := h u
    change MvPolynomial.eval (fun i => ((u : Ambient) i : ℂ)) p = 0 at hu
    have hs := homogeneous_eval_scale hp (‖y‖ : ℂ) (fun i => ((u : Ambient) i : ℂ))
    have he : (fun i => (‖y‖ : ℂ) * ((u : Ambient) i : ℂ)) = (fun i => (y i : ℂ)) := by
      funext i
      change (‖y‖ : ℂ) * ((‖y‖⁻¹ * y i : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_mul]
    rw [he] at hs
    simpa only [polynomialSphere] using hs.trans (by rw [hu]; simp)
  have hx : x ≠ 0 ∨ x = 0 := ne_or_eq x 0
  rcases hx with hx | hx
  · have hh := eval_real x hx
    simpa only [x, hr, PiLp.toLp_apply, map_zero] using hh
  · have he : MvPolynomial.eval (fun i => (x i : ℂ)) p = 0 := by
      by_cases hℓ : ℓ = 0
      · subst ℓ
        have htd : p.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := Fin 3)).mpr hp
        have hc : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
        rw [hc]
        have hs := h (⟨WithLp.toLp 2 ![1,0,0], by simp [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_succ]⟩ : Sphere)
        rw [hc] at hs
        simpa only [polynomialSphere, MvPolynomial.eval_C] using hs
      · have hs := homogeneous_eval_scale hp 0 (fun _ => 0)
        simp [hℓ] at hs
        simpa [hx] using hs
    simpa only [x, hr, PiLp.toLp_apply, map_zero] using he

theorem finite_fischer_spanning (p : MvPolynomial (Fin 3) ℂ) :
    ∃ (I : Finset ℕ) (h : ℕ → MvPolynomial (Fin 3) ℂ),
      (∀ ℓ ∈ I, h ℓ ∈ harmonicPolynomials ℓ) ∧
      ∀ x : Sphere, polynomialSphere p x = ∑ ℓ ∈ I, polynomialSphere (h ℓ) x := by
  obtain ⟨I, h, hh, he⟩ := FiniteFischerRaw.unit_radius_spanning p
  refine ⟨I, h, hh, fun x => ?_⟩
  apply he
  have hn : ‖(x : Ambient)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hs := EuclideanSpace.norm_sq_eq (x : Ambient)
  rw [hn] at hs
  simpa using hs.symm

private theorem polynomial_eval_smooth (p : MvPolynomial (Fin 3) ℂ)
    {f : Fin 3 → Ambient → ℂ} {s : Set Ambient}
    (hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (f i) s) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => MvPolynomial.eval (fun i => f i x) p) s := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : Ambient => a) s)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hf i)

theorem polynomialSphere_smooth (p : MvPolynomial (Fin 3) ℂ) :
    IsSphereSmooth (polynomialSphere p) := by
  have hn : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Ambient => ‖x‖⁻¹)
      {x : Ambient | x ≠ 0} :=
    ((contDiffOn_id.norm ℝ (fun x hx => hx)).inv
      (fun x hx => norm_ne_zero_iff.mpr hx))
  have hc (i : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Ambient => ((‖x‖⁻¹ • x) i : ℂ)) {x : Ambient | x ≠ 0} := by
    have h := Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj i).contDiff.comp_contDiffOn (hn.smul contDiffOn_id))
    convert h using 1
    rfl
  apply (polynomial_eval_smooth p hc).congr
  intro x hx
  have hx' : x ≠ 0 := hx
  simp [radialExtension, polynomialSphere, hx']

noncomputable def densityOuterBump : ContDiffBump (0 : Ambient) :=
  ⟨3 / 2, 2, by norm_num, by norm_num⟩

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable def zonalFactor (i : Option (Fin 3)) : MvPolynomial (Fin 3) ℂ :=
  match i with | none => 1 | some j => MvPolynomial.X j
noncomputable def zonalCoord (i : Option (Fin 3)) (x : Sphere) : ℂ :=
  match i with | none => 1 | some j => ((x : Ambient) j : ℂ)
private theorem zonal_kernel_expand (N : ℕ) (x y : Sphere) :
    ((1 + inner ℝ (x : Ambient) (y : Ambient)) : ℂ)^N =
      ∑ w : Fin N → Option (Fin 3),
        (∏ k : Fin N, zonalCoord (w k) x) * (∏ k : Fin N, zonalCoord (w k) y) := by
  have hs : ((1 + inner ℝ (x : Ambient) (y : Ambient)) : ℂ) =
      ∑ i : Option (Fin 3), zonalCoord i x * zonalCoord i y := by
    simp [zonalCoord, PiLp.inner_apply, mul_comm]
  rw [hs]
  calc
    _ = ∏ k : Fin N, ∑ i : Option (Fin 3), zonalCoord i x * zonalCoord i y := by simp
    _ = _ := by rw [Fintype.prod_sum]; simp_rw [Finset.prod_mul_distrib]
private theorem zonalCoord_continuous (i : Option (Fin 3)) : Continuous (zonalCoord i) := by
  cases i with
  | none => exact continuous_const
  | some j =>
    exact Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val)

noncomputable def polynomialZonalApproximant (N : ℕ) (F : Sphere → ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C ((N + 1 : ℂ) / 2^N) *
    ∑ w : Fin N → Option (Fin 3),
      MvPolynomial.C (∫ y : Sphere, (∏ k : Fin N, zonalCoord (w k) y) * F y ∂sphereArea) *
        ∏ k : Fin N, zonalFactor (w k)
private theorem zonalFactor_eval (i : Option (Fin 3)) (x : Sphere) :
    MvPolynomial.eval (fun i => ((x : Ambient) i : ℂ)) (zonalFactor i) = zonalCoord i x := by
  cases i <;> simp [zonalFactor, zonalCoord, polynomialSphere]

theorem polynomialZonalApproximant_eq_integral (N : ℕ) (F : Sphere → ℂ) (hF : Continuous F) (x : Sphere) :
    polynomialSphere (polynomialZonalApproximant N F) x =
      ∫ y : Sphere, ((N + 1 : ℂ) / 2^N) *
        ((1 + inner ℝ (x : Ambient) (y : Ambient)) : ℂ)^N * F y ∂sphereArea := by
  letI := sphereArea_isProbabilityMeasure
  simp only [polynomialZonalApproximant, polynomialSphere, map_mul, map_sum, map_prod, MvPolynomial.eval_C]
  simp_rw [zonalFactor_eval]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  congr 1
  simp_rw [zonal_kernel_expand, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro w hw
    simp_rw [mul_assoc]
    rw [integral_const_mul, mul_comm]
  · intro w hw
    exact ((continuous_const.mul (continuous_finsetProd _ (fun k hk => zonalCoord_continuous (w k)))).mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem polynomialZonal_affine_bounds (x y : Sphere) :
    0 ≤ (1 + inner ℝ (x : Ambient) (y : Ambient)) / 2 ∧
    (1 + inner ℝ (x : Ambient) (y : Ambient)) / 2 ≤ 1 := by
  have h := abs_real_inner_le_norm (x : Ambient) (y : Ambient)
  simp only [mem_sphere_zero_iff_norm.mp x.property,
    mem_sphere_zero_iff_norm.mp y.property, one_mul] at h
  have hh := abs_le.mp h
  constructor <;> linarith [hh.1, hh.2]

theorem polynomialZonal_far_bound (N : ℕ) (x y : Sphere) (δ : ℝ) (hd : δ ≤ dist x y) (hδ : 0 ≤ δ) :
    (N + 1 : ℝ) * ((1 + inner ℝ (x : Ambient) (y : Ambient)) / 2)^N ≤
      (N + 1 : ℝ) * (1 - δ^2 / 4)^N := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (polynomialZonal_affine_bounds x y).1
  have hs := norm_sub_sq_real (x : Ambient) (y : Ambient)
  simp only [mem_sphere_zero_iff_norm.mp x.property,
    mem_sphere_zero_iff_norm.mp y.property, one_pow] at hs
  have hd' : δ ≤ ‖(x : Ambient) - (y : Ambient)‖ := by
    change δ ≤ dist (x : Ambient) (y : Ambient) at hd
    simpa [dist_eq_norm] using hd
  have hsq : δ^2 ≤ ‖(x : Ambient) - (y : Ambient)‖^2 :=
    pow_le_pow_left₀ hδ hd' 2
  nlinarith

theorem polynomialZonal_concentration (δ : ℝ) (hδ : 0 < δ) (hd : δ ≤ 2) :
    Filter.Tendsto (fun N : ℕ => (N + 1 : ℝ) * (1 - δ^2/4)^N)
      Filter.atTop (nhds 0) := by
  have h : |1 - δ^2 / 4| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hh := (tendsto_self_mul_const_pow_of_abs_lt_one h).add
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h)
  simpa only [zero_add, add_mul, one_mul] using hh

theorem polynomialZonal_mass (N : ℕ) (x : Sphere) :
    (∫ y : Sphere, (N + 1 : ℝ) *
      ((1 + inner ℝ (x : Ambient) (y : Ambient)) / 2)^N ∂sphereArea) = 1 := by
  let φ : Sphere → ℝ := fun y => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2
  have hc : Continuous φ := by
    dsimp [φ]
    fun_prop
  have hf : Continuous (fun t : ℝ => (N + 1 : ℝ) * (1 - t)^N) := by fun_prop
  have hmap := integral_map_of_stronglyMeasurable (μ := sphereArea) hc.measurable hf.stronglyMeasurable
  rw [sphereArea_uniform_projection x] at hmap
  calc
    _ = ∫ y : Sphere, (N + 1 : ℝ) * (1 - φ y)^N ∂sphereArea := by
      congr 1
      ext y
      congr 2
      dsimp [φ]
      ring
    _ = ∫ t in Set.Icc (0 : ℝ) 1, (N + 1 : ℝ) * (1 - t)^N := hmap.symm
    _ = ∫ t in (0 : ℝ)..1, (N + 1 : ℝ) * (1 - t)^N := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
    _ = (N + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t)^N := by
      rw [intervalIntegral.integral_const_mul]
    _ = 1 := by
      rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^N) 1]
      simp [integral_pow]
      exact mul_inv_cancel₀ (by positivity)

theorem finite_polynomial_smooth_density_of_finite_order (F : Sphere → ℂ)
    (ha : ∀ N : ℕ, ∃ p : MvPolynomial (Fin 3) ℂ,
      ∀ (w : List (Fin 3)), w.length ≤ N → ∀ x : Sphere,
        ‖rotationWord w (fun y => F y - polynomialSphere p y) x‖ ≤ 1 / (N + 1 : ℝ)) :
    ∃ p : ℕ → MvPolynomial (Fin 3) ℂ, ∀ n : ℕ,
      Filter.Tendsto (fun N => rotationSup n (fun x => F x - polynomialSphere (p N) x))
        Filter.atTop (nhds 0) := by
  classical
  choose p hp using ha
  refine ⟨p, fun n => ?_⟩
  apply squeeze_zero' (Filter.Eventually.of_forall (fun N => rotationSup_nonneg n _)) _
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [Filter.eventually_ge_atTop n] with N hN
  apply Real.sSup_le _ (by positivity)
  rintro r ⟨w, hw, x, rfl⟩
  exact hp N w (hw.trans hN) x

theorem rawZonalIntegral_uniform_approximation (F : Sphere → ℂ) (hF : Continuous F) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∀ x : Sphere,
      ‖F x - rawZonalIntegral N F x‖ ≤ ε := by
  letI := sphereArea_isProbabilityMeasure
  have hh := positiveKernel_uniform_approximation
    (fun N x y => (N + 1 : ℝ) * ((1 + inner ℝ (x : Ambient) (y : Ambient)) / 2)^N)
    (fun δ N => (N + 1 : ℝ) * (1 - δ^2 / 4)^N)
    (by intro N x; fun_prop)
    (by intro N x y; exact mul_nonneg (by positivity) (pow_nonneg (polynomialZonal_affine_bounds x y).1 _))
    polynomialZonal_mass
    (by intro δ hd hu N; apply mul_nonneg (by positivity); apply pow_nonneg; nlinarith)
    (by intro δ hd hu N x y hxy; exact polynomialZonal_far_bound N x y δ hxy hd.le)
    (by intro δ hd hu; exact polynomialZonal_concentration δ hd (by linarith)) F hF
  intro ε hε
  filter_upwards [hh ε hε] with N hN x
  convert hN x using 2
  unfold rawZonalIntegral
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_ofNat, div_pow]
  ring

theorem finite_polynomial_smooth_density (F : Sphere → ℂ) (hF : IsSphereSmooth F) :
    ∃ p : ℕ → MvPolynomial (Fin 3) ℂ,
      ∀ n : ℕ, Filter.Tendsto
        (fun N => rotationSup n (fun x => F x - polynomialSphere (p N) x))
        Filter.atTop (nhds 0) := by
  apply finite_polynomial_smooth_density_of_finite_order F
  intro n
  have h : ∀ᶠ N : ℕ in Filter.atTop, ∀ w : List (Fin 3), w.length ≤ n →
      ∀ x : Sphere,
        ‖rotationWord w F x - rawZonalIntegral N (rotationWord w F) x‖ ≤
          1 / (n + 1 : ℝ) := by
    apply ((List.finite_length_le (Fin 3) n).eventually_all).2
    intro w hw
    exact rawZonalIntegral_uniform_approximation _ ((rotationWord_smooth w hF).continuous) _ (by positivity)
  obtain ⟨N, hN⟩ := h.exists
  refine ⟨polynomialZonalApproximant N F, fun w hw x => ?_⟩
  have hc : Continuous F := hF.continuous
  have hpoly := polynomialSphere_smooth (polynomialZonalApproximant N F)
  rw [show (fun y => F y - polynomialSphere (polynomialZonalApproximant N F) y) =
      (fun y => F y + -(polynomialSphere (polynomialZonalApproximant N F) y)) by funext; ring]
  rw [rotationWord_add w hF (IsSphereSmooth.neg hpoly), rotationWord_neg]
  simp only [Pi.add_apply, Pi.neg_apply]
  rw [show polynomialSphere (polynomialZonalApproximant N F) =
      rawZonalIntegral N F from funext (fun z => polynomialZonalApproximant_eq_integral N F hc z)]
  rw [rawZonalIntegral_rotationWord N F hF w]
  exact hN w hw x

end DedekindZetaZeroFree.ComplexFractionalInverse

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.SphericalHarmonics.RotationLaplacian
section






namespace DedekindZetaZeroFree.ComplexFractionalInverse.HarmonicIdentity
open KPCplxIntertwinerEigenvalues
open scoped BigOperators
open MvPolynomial

noncomputable def rot (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :=
  X (i + 1) * pderiv (i + 2) p - X (i + 2) * pderiv (i + 1) p

private theorem rot_X (i j : Fin 3) (x : Ambient) :
    eval (fun k => (x k : ℂ)) (rot i (X j)) = ((rotationVector i x) j : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [rot, pderiv_X, Pi.single_apply, rotationVector, Fin.reduceAdd]

private theorem rot_eval_flow (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ)
    (x : Ambient) (t : ℝ) :
    HasDerivAt (fun t => eval (fun j => ((rotationFlow i t x) j : ℂ)) p)
      (eval (fun j => ((rotationFlow i t x) j : ℂ)) (rot i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [rot] using (hasDerivAt_const t a)
  | add p q hp hq =>
    have hd := hp.add hq
    change HasDerivAt (fun t => eval _ p + eval _ q) _ t at hd
    convert hd using 1
    · simp only [map_add]
    · simp only [rot, map_add, map_sub, map_mul, eval_X]
      ring
  | mul_X p j hp =>
    have hj := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
        (rotationFlow_hasDerivAt i x t))
    change HasDerivAt (fun t => ((rotationFlow i t x) j : ℂ))
      ((rotationVector i (rotationFlow i t x)) j : ℂ) t at hj
    have hd := hp.mul hj
    change HasDerivAt (fun t => eval _ p * ((rotationFlow i t x) j : ℂ)) _ t at hd
    convert hd using 1
    · simp only [map_mul, eval_X]
    · rw [← rot_X i j (rotationFlow i t x)]
      simp only [rot, pderiv_mul, map_sub, map_add, map_mul, eval_X]
      ring

private theorem rotationDeriv_polynomial (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :
    rotationDeriv i (polynomialSphere p) = polynomialSphere (rot i p) := by
  funext x
  have h := sphereOrthogonal_rotationFlow_hasDerivAt i (polynomialSphere_smooth p) x 0
  have g := rot_eval_flow i p (x : Ambient) 0
  have he : (fun t => polynomialSphere p (sphereOrthogonal (rotationFlow i t) x)) =
      (fun t => eval (fun j => ((rotationFlow i t (x : Ambient)) j : ℂ)) p) := rfl
  rw [he] at h
  have hh := h.unique g
  have hz : sphereOrthogonal (rotationFlow i 0) x = x := by
    apply Subtype.ext
    exact rotationFlow_zero i x
  simpa only [hz, rotationFlow_zero, polynomialSphere] using hh

noncomputable def euler (p : MvPolynomial (Fin 3) ℂ) :=
  ∑ i : Fin 3, X i * pderiv i p

private theorem casimir (p : MvPolynomial (Fin 3) ℂ) :
    -(∑ i : Fin 3, rot i (rot i p)) =
      euler (euler p) + euler p - (∑ i : Fin 3, X i ^ 2) * polynomialLaplacian p := by
  simp only [rot, euler, polynomialLaplacian, Fin.sum_univ_three,
    LinearMap.add_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    map_add, map_sub, pderiv_mul, Fin.reduceAdd, pderiv_X, Pi.single_apply]
  norm_num
  ring

theorem homogeneous_positiveLaplacian (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ) :
    positiveLaplacian (polynomialSphere p) = fun x =>
      ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * polynomialSphere p x -
        polynomialSphere (polynomialLaplacian p) x := by
  have he : euler p = ℓ • p :=
    (MvPolynomial.mem_homogeneousSubmodule ℓ p).mp hp |>.sum_X_mul_pderiv
  have hee : euler (euler p) = ℓ • (ℓ • p) := by
    calc
      euler (euler p) = euler (ℓ • p) := by rw [he]
      _ = ℓ • euler p := by
        simp only [euler, Fin.sum_univ_three, map_nsmul]
        simp only [nsmul_eq_mul]
        ring
      _ = ℓ • (ℓ • p) := by rw [he]
  funext x
  have hn : ‖(x : Ambient)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp x.property
  have hs : ∑ i : Fin 3, ((x : Ambient) i : ℂ)^2 = 1 := by
    have hr : ∑ i : Fin 3, ((x : Ambient) i)^2 = 1 := by
      simpa [Real.norm_eq_abs, sq_abs, hn] using
        (EuclideanSpace.norm_sq_eq (x : Ambient)).symm
    exact_mod_cast hr
  simp only [positiveLaplacian]
  simp_rw [rotationDeriv_polynomial]
  unfold polynomialSphere
  rw [← map_sum, ← map_neg, casimir, hee, he]
  simp only [map_add, map_sub, map_mul, map_sum, map_pow, eval_X, hs, one_mul,
    map_nsmul]
  simp only [nsmul_eq_mul]
  ring

end DedekindZetaZeroFree.ComplexFractionalInverse.HarmonicIdentity

end

-- Begin source: DedekindZetaZeroFree.Geometry.HarmonicPolynomialLatitudeAverage
section







namespace DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke.CircleAverage
open MeasureTheory KPCplxIntertwinerEigenvalues
open scoped BigOperators

private lemma shift (f : ℝ → ℂ) (hf : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    (∫ t, f (θ + t) ∂angleMeasure) = ∫ t, f t ∂angleMeasure := by
  rw [angleMeasure, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_of_le (by positivity)]
  simp_rw [add_comm θ]
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm θ] using hf.intervalIntegral_add_eq θ 0
noncomputable def moment (i j : ℕ) : ℂ :=
  ∫ θ : ℝ, (Real.cos θ : ℂ)^i * (Real.sin θ : ℂ)^j ∂angleMeasure
private lemma moment_odd (i j : ℕ) (h : Odd (i+j)) : moment i j = 0 := by
  let f : ℝ → ℂ := fun θ => (Real.cos θ : ℂ)^i * (Real.sin θ : ℂ)^j
  have hp : Function.Periodic f (2*Real.pi) := by
    intro θ
    dsimp only [f]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hn (θ : ℝ) : f (Real.pi + θ) = - f θ := by
    dsimp only [f]
    rw [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi]
    simp only [Complex.ofReal_neg]
    rw [neg_eq_neg_one_mul (Real.cos θ : ℂ), neg_eq_neg_one_mul (Real.sin θ : ℂ),
      mul_pow, mul_pow]
    calc
      (-1 : ℂ)^i * (Real.cos θ : ℂ)^i * ((-1 : ℂ)^j * (Real.sin θ : ℂ)^j) =
          (-1 : ℂ)^(i+j) * ((Real.cos θ : ℂ)^i * (Real.sin θ : ℂ)^j) := by rw [pow_add]; ring
      _ = - ((Real.cos θ : ℂ)^i * (Real.sin θ : ℂ)^j) := by rw [h.neg_one_pow]; ring
  have he := shift f hp Real.pi
  simp_rw [hn] at he
  rw [integral_neg] at he
  change -moment i j = moment i j at he
  linear_combination -he / 2
private lemma mono_formula (d : Fin 3 →₀ ℕ) (a : ℂ) (u θ : ℝ)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    polynomialSphere (MvPolynomial.monomial d a) (latitudePoint (.refl ℝ Ambient) u θ) =
      a * ((1-2*u : ℝ):ℂ)^(d 0) * (Real.sqrt (4*u*(1-u)) : ℂ)^(d 1+d 2) *
        ((Real.cos θ : ℂ)^(d 1) * (Real.sin θ : ℂ)^(d 2)) := by
  rw [polynomialSphere, MvPolynomial.eval_monomial, latitudePoint_val _ _ _ hu]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [latitudeAmbient, Fin.prod_univ_succ, mul_pow, pow_add]
  ring
private lemma mono_integral (d : Fin 3 →₀ ℕ) (a : ℂ) (u : ℝ)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (∫ θ : ℝ, polynomialSphere (MvPolynomial.monomial d a)
      (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) =
      a * ((1-2*u : ℝ):ℂ)^(d 0) * (Real.sqrt (4*u*(1-u)) : ℂ)^(d 1+d 2) * moment (d 1) (d 2) := by
  simp_rw [mono_formula d a u _ hu]
  exact integral_const_mul _ _
private lemma poly_integrable (p : MvPolynomial (Fin 3) ℂ) (u : ℝ)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun θ => polynomialSphere p (latitudePoint (.refl ℝ Ambient) u θ)) angleMeasure := by
  have hc : Continuous (fun θ => polynomialSphere p (latitudePoint (.refl ℝ Ambient) u θ)) := by
    simp only [polynomialSphere, latitudePoint_val _ _ _ hu]
    apply (MvPolynomial.continuous_eval p).comp
    apply continuous_pi
    intro i
    fin_cases i <;> change Continuous _ <;> dsimp [latitudeAmbient]
    all_goals fun_prop
  exact (hc.integrableOn_Icc).smul_measure (by simp [ENNReal.inv_ne_top]; positivity)
private lemma exists_profile (p : MvPolynomial (Fin 3) ℂ) :
    ∃ Q : Polynomial ℂ, ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 →
      (∫ θ : ℝ, polynomialSphere p (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) = Q.eval (u:ℂ) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rcases Nat.even_or_odd (d 1 + d 2) with he | ho
    · obtain ⟨k, hk⟩ := he
      refine ⟨Polynomial.C (a * moment (d 1) (d 2)) *
        (1 - Polynomial.C 2 * Polynomial.X)^(d 0) *
        (Polynomial.C 4 * Polynomial.X * (1-Polynomial.X))^k, ?_⟩
      intro u hu
      rw [mono_integral d a u hu]
      have hs : (Real.sqrt (4*u*(1-u)) : ℂ)^(d 1+d 2) = ((4*u*(1-u) : ℝ):ℂ)^k := by
        rw [hk, ← two_mul, pow_mul]
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [hu.1, hu.2])]
      rw [hs]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    · refine ⟨0, ?_⟩
      intro u hu
      rw [mono_integral d a u hu, moment_odd _ _ ho]
      simp
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    refine ⟨P+Q, ?_⟩
    intro u hu
    simp only [polynomialSphere, map_add]
    change (∫ θ : ℝ, polynomialSphere p (latitudePoint (.refl ℝ Ambient) u θ) +
      polynomialSphere q (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) = _
    rw [integral_add (poly_integrable p u hu) (poly_integrable q u hu)]
    exact (congrArg₂ (· + ·) (hP u hu) (hQ u hu)).trans (Polynomial.eval_add).symm

theorem latitude_average_polynomial (p : MvPolynomial (Fin 3) ℂ) :
    ∃ Q : Polynomial ℂ,
      (∀ (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
        (∫ θ : ℝ, polynomialSphere p
          (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) = Q.eval (u : ℂ)) ∧
      Q.eval 0 = polynomialSphere p
        ⟨north, mem_sphere_zero_iff_norm.mpr north_norm⟩ := by
  obtain ⟨Q,hQ⟩ := exists_profile p
  refine ⟨Q,hQ,?_⟩
  have hm : angleMeasure Set.univ = 1 := by
    rw [angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    simp only [sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  have hz (θ : ℝ) : latitudePoint (.refl ℝ Ambient) 0 θ =
      ⟨north, mem_sphere_zero_iff_norm.mpr north_norm⟩ := by
    apply Subtype.ext
    rw [latitudePoint_val _ _ _ (by constructor <;> norm_num)]
    ext i
    fin_cases i <;> simp [latitudeAmbient, north, PiLp.single_apply]
  have he := hQ 0 (by constructor <;> norm_num)
  simp only [hz, Complex.ofReal_zero, integral_const, Measure.real, hm,
    ENNReal.toReal_one, one_smul] at he
  exact he.symm

end DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke.CircleAverage

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.StereographicHaarIntegral
section







namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open MeasureTheory

theorem haar_fractionalIntegral_of_stereographic_pushforward (β : ℂˣ) (p : ℂ → Sphere) (hp : Measurable p)
    (hpush : Measure.map p (euclideanArea.withDensity
      (fun z => ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-2 : ℝ) / Real.pi))) = sphereArea)
    (F : Sphere → ℂ) (hF : IsSphereSmooth F) (x : Sphere) (g : ℂ → ℂ)
    (hg : ∀ᵐ z ∂euclideanArea, g z = (3 * Real.pi : ℂ) *
      (((1 + ‖z‖ ^ 2) ^ (-2 : ℝ) / Real.pi : ℝ) : ℂ) *
      ((fractionalKernel (1 / 3) x (p z) : ℂ) * F (p z))) :
    (∫ z, g z ∂characterHaar β) =
      (sphericalScalar β : ℂ) * fractionalIntegral (1 / 3) F x := by
  let d : ℂ → ℝ := fun z => (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) / Real.pi
  let K : Sphere → ℂ := fun y => (fractionalKernel (1 / 3) x y : ℂ) * F y
  have hd : Measurable (fun z => ENNReal.ofReal (d z)) := by
    dsimp [d]
    fun_prop
  have hdpos (z : ℂ) : 0 ≤ d z := by
    dsimp [d]
    exact div_nonneg (Real.rpow_nonneg (by positivity) _) Real.pi_pos.le
  have hi : AEStronglyMeasurable K sphereArea :=
    (fractionalIntegral_integrable (1 / 3) (by norm_num) hF x).aestronglyMeasurable
  have hm := integral_map hp.aemeasurable (hpush ▸ hi)
  have he : (∫ z, (d z : ℂ) * K (p z) ∂euclideanArea) =
      fractionalIntegral (1 / 3) F x := by
    rw [hpush] at hm
    rw [integral_withDensity_eq_integral_toReal_smul hd
      (Filter.Eventually.of_forall (fun z => ENNReal.ofReal_lt_top))] at hm
    simpa only [ENNReal.toReal_ofReal (hdpos _), Complex.real_smul,
      fractionalIntegral, K] using hm.symm
  have hc : 0 ≤ characterScale β / (2 * Real.pi) :=
    div_nonneg (characterScale_pos β).le (mul_pos (by norm_num) Real.pi_pos).le
  rw [characterHaar, integral_smul_measure, ENNReal.toReal_ofReal hc,
    Complex.real_smul]
  rw [integral_congr_ae hg]
  change ((characterScale β / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ z, (3 * Real.pi : ℂ) * (d z : ℂ) * K (p z) ∂euclideanArea) = _
  simp_rw [show ∀ z, (3 * Real.pi : ℂ) * (d z : ℂ) * K (p z) =
    (3 * Real.pi : ℂ) * ((d z : ℂ) * K (p z)) from fun z => mul_assoc _ _ _]
  rw [integral_const_mul (3 * Real.pi : ℂ), he]
  unfold sphericalScalar
  push_cast
  field_simp
  <;> ring

theorem intertwiner_hopf_integral (H : ComplexSU2 → Sphere) (hH : HasHopfCoordinates H)
    (β : ℂˣ) (f : PrincipalSeries positiveParameter) (F : Sphere → ℂ)
    (hF : IsSphereSmooth F)
    (hf : ∀ k : ComplexSU2, compactRestriction positiveParameter f k = F (H k))
    (k : ComplexSU2) :
    (∫ z : ℂ, f (weyl * upperUnipotent z * complexSU2Embedding k) ∂characterHaar β) =
      (sphericalScalar β : ℂ) * fractionalIntegral (1 / 3) F (H k) := by
  have hraw : ComplexLocal.StereographicTransport.HasRawHopfCoordinates H := hH
  obtain ⟨hmp, heval⟩ :=
    ComplexLocal.StereographicTransport.positive_section_stereographic H hraw f F hf k
  apply haar_fractionalIntegral_of_stereographic_pushforward β
    (fun z => H (ComplexLocal.StereographicTransport.kappa z * k)) hmp.measurable
    hmp.map_eq F hF (H k)
  exact Filter.Eventually.of_forall (fun z => by
    simpa only [ComplexLocal.StereographicTransport.denominator, fractionalKernel,
      Real.rpow_eq_pow, mul_assoc] using heval z)

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.HopfChartRotationBounds
section






section

namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open scoped BigOperators

private lemma radial_pos_smul (F : Sphere → ℂ) (t : ℝ) (ht : 0 < t) (x : Ambient) :
    radialExtension F (t • x) = radialExtension F x := by
  by_cases hx : x = 0
  · simp [hx, radialExtension]
  have htx : t • x ≠ 0 := smul_ne_zero (ne_of_gt ht) hx
  simp only [radialExtension, dif_pos hx, dif_pos htx]
  congr 1
  apply Subtype.ext
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt ht), mul_one]

private lemma radial_diff {F : Sphere → ℂ} (hF : IsSphereSmooth F)
    {x : Ambient} (hx : x ≠ 0) : DifferentiableAt ℝ (radialExtension F) x :=
  (hF.contDiffAt (isOpen_ne.mem_nhds hx)).differentiableAt (by simp)

private lemma radial_diff_smul (F : Sphere → ℂ) (hF : IsSphereSmooth F)
    (t : ℝ) (ht : 0 < t) (x : Ambient) (hx : x ≠ 0) (v : Ambient) :
    fderiv ℝ (radialExtension F) (t • x) (t • v) =
      fderiv ℝ (radialExtension F) x v := by
  have he : (fun y : Ambient => radialExtension F (t • y)) = radialExtension F :=
    funext (radial_pos_smul F t ht)
  have h := (radial_diff hF (smul_ne_zero (ne_of_gt ht) hx)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul t)
  change HasFDerivAt (fun y : Ambient => radialExtension F (t • y)) _ x at h
  rw [he] at h
  have hh := congrArg (fun L : Ambient →L[ℝ] ℂ => L v) h.fderiv
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply] using hh.symm

private lemma radial_diff_self (F : Sphere → ℂ) (hF : IsSphereSmooth F)
    (x : Ambient) (hx : x ≠ 0) : fderiv ℝ (radialExtension F) x x = 0 := by
  have hx' : HasFDerivAt (radialExtension F) (fderiv ℝ (radialExtension F) x)
      ((1 : ℝ) • x) := by simpa using (radial_diff hF hx).hasFDerivAt
  have h := hx'.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const x)
  have he : (fun t : ℝ => radialExtension F (t • x)) =ᶠ[nhds 1]
      (fun _ => radialExtension F x) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact radial_pos_smul F t ht x
  have hz := (hasDerivAt_const (1 : ℝ) (radialExtension F x)).congr_of_eventuallyEq he
  simpa only [one_smul] using h.unique hz

private lemma rotation_scale (i : Fin 3) (t : ℝ) (x : Ambient) :
    rotationVector i (t • x) = t • rotationVector i x := by
  apply PiLp.ext
  intro j
  simp only [rotationVector, PiLp.smul_apply, WithLp.toLp]
  split_ifs <;> simp

private lemma radial_rotation (F : Sphere → ℂ) (hF : IsSphereSmooth F)
    (x : Ambient) (hx : x ≠ 0) (i : Fin 3) :
    radialExtension (rotationDeriv i F) x =
      fderiv ℝ (radialExtension F) x (rotationVector i x) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp only [radialExtension, dif_pos hx, rotationDeriv]
  rw [rotation_scale]
  exact radial_diff_smul F hF _ (inv_pos.mpr hn) x hx _

private lemma frame_sum (x v : Ambient) :
    ∑ i : Fin 3, (inner ℝ (rotationVector i x) v) • rotationVector i x =
      ‖x‖ ^ 2 • v - (inner ℝ x v) • x := by
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [Fin.sum_univ_three, rotationVector, PiLp.inner_apply,
      Fin.isValue, PiLp.sub_apply, PiLp.smul_apply,
      EuclideanSpace.norm_sq_eq] <;> ring

theorem radial_fderiv_rotation_frame (F : Sphere → ℂ) (hF : IsSphereSmooth F)
    (x : Ambient) (hx : x ≠ 0) (v : Ambient) :
    fderiv ℝ (radialExtension F) x v =
      ∑ i : Fin 3, (inner ℝ (rotationVector i x) v / ‖x‖ ^ 2) •
        radialExtension (rotationDeriv i F) x := by
  simp_rw [radial_rotation F hF x hx, div_eq_mul_inv, mul_comm _ (‖x‖ ^ 2)⁻¹,
    mul_smul]
  simp_rw [← map_smul]
  rw [← map_sum]
  rw [← Finset.smul_sum, frame_sum, map_smul, map_sub, map_smul, map_smul,
    radial_diff_self F hF x hx]
  simp only [smul_zero, sub_zero, smul_smul]
  rw [inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul]

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

section
namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open scoped BigOperators

noncomputable def frameCoeff (i : Fin 3) (x : Ambient) : Ambient →L[ℝ] ℂ :=
  (‖x‖ ^ 2)⁻¹ • Complex.ofRealCLM.comp (innerSL ℝ (rotationVector i x))

private lemma frameCoeff_smooth (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (frameCoeff i) {x : Ambient | x ≠ 0} := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ambient =>
      Complex.ofRealCLM.comp (innerSL ℝ (rotationVector i x))) :=
    contDiff_const.clm_comp ((innerSL ℝ).contDiff.comp (rotationVector_smooth i))
  exact ((contDiff_norm_sq ℝ).contDiffOn.inv (fun x hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).smul hs.contDiffOn

private lemma sphere_ne (p : Sphere) : (p : Ambient) ≠ 0 := by
  have hn : ‖(p : Ambient)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  intro hz
  simp [hz] at hn

private lemma toWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ambient → E} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f {x : Ambient | x ≠ 0})
    (n : ℕ) {x : Ambient} (hx : x ≠ 0) :
    iteratedFDerivWithin ℝ n f {x : Ambient | x ≠ 0} x = iteratedFDeriv ℝ n f x :=
  iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ne.uniqueDiffOn
    ((hf.contDiffAt (isOpen_ne.mem_nhds hx)).of_le (by simp)) hx

private lemma frameCoeff_bound (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i : Fin 3, ∀ j ≤ n, ∀ p : Sphere,
      ‖iteratedFDeriv ℝ j (frameCoeff i) (p : Ambient)‖ ≤ D := by
  classical
  have hb : ∀ ij : Fin 3 × Fin (n + 1), ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Sphere,
      ‖iteratedFDeriv ℝ ij.2.val (frameCoeff ij.1) (p : Ambient)‖ ≤ D := by
    intro ij
    have hcont : ContinuousOn (fun x : Ambient =>
        ‖iteratedFDeriv ℝ ij.2.val (frameCoeff ij.1) x‖) {x | x ≠ 0} := by
      have h := (frameCoeff_smooth ij.1).continuousOn_iteratedFDerivWithin
        (m := ij.2.val) (by simp) isOpen_ne.uniqueDiffOn
      apply h.norm.congr
      intro x hx
      exact congrArg norm (toWithin (frameCoeff_smooth ij.1) _ hx).symm
    obtain ⟨D, hD⟩ := (isCompact_sphere (0 : Ambient) 1).bddAbove_image
      (hcont.mono (fun x hx => sphere_ne ⟨x, hx⟩))
    exact ⟨max 0 D, le_max_left _ _, fun p =>
      (hD (Set.mem_image_of_mem _ p.property)).trans (le_max_right _ _)⟩
  choose D hD0 hD using hb
  refine ⟨∑ ij, D ij, Finset.sum_nonneg (fun ij _ => hD0 ij), ?_⟩
  intro i j hj p
  let ij : Fin 3 × Fin (n + 1) := ⟨i, ⟨j, by omega⟩⟩
  exact (hD ij p).trans (Finset.single_le_sum (fun k _ => hD0 k) (Finset.mem_univ ij))

private lemma fderiv_frame (F : Sphere → ℂ) (hF : IsSphereSmooth F)
    (x : Ambient) (hx : x ≠ 0) :
    fderiv ℝ (radialExtension F) x =
      ∑ i : Fin 3, radialExtension (rotationDeriv i F) x • frameCoeff i x := by
  ext v
  rw [ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply, frameCoeff, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [radial_fderiv_rotation_frame F hF x hx v]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_eq_mul, div_eq_mul_inv, Complex.ofReal_mul]
  ring

private lemma rotationSup_deriv (i : Fin 3) (n : ℕ) (F : Sphere → ℂ)
    (hF : IsSphereSmooth F) : rotationSup n (rotationDeriv i F) ≤ rotationSup (n + 1) F := by
  apply Real.sSup_le _ (rotationSup_nonneg _ _)
  rintro r ⟨w, hw, p, rfl⟩
  have h := rotationWord_norm_le_rotationSup hF (w ++ [i]) (n := n + 1)
    (by simp; omega) p
  simpa only [rotationWord_append, rotationWord] using h

theorem radial_jet_bound_direct (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ F : Sphere → ℂ, IsSphereSmooth F → ∀ p : Sphere,
      ‖iteratedFDeriv ℝ n (radialExtension F) p‖ ≤ A * rotationSup n F := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      intro F hF p
      simpa only [norm_iteratedFDeriv_zero, radialExtension_sphere, one_mul, rotationWord] using
        rotationWord_norm_le_rotationSup hF [] (n := 0) (by simp) p
    | succ n =>
      have hb : ∀ j : Fin (n + 1), ∃ A : ℝ, 0 ≤ A ∧ ∀ F : Sphere → ℂ,
          IsSphereSmooth F → ∀ p : Sphere,
          ‖iteratedFDeriv ℝ j.val (radialExtension F) p‖ ≤ A * rotationSup j.val F :=
        fun j => ih j.val j.isLt
      choose A hA0 hA using hb
      obtain ⟨D, hD0, hD⟩ := frameCoeff_bound n
      let B := ∑ j : Fin (n + 1), A j
      have hB0 : 0 ≤ B := Finset.sum_nonneg (fun j _ => hA0 j)
      have hBj (j : Fin (n + 1)) : A j ≤ B :=
        Finset.single_le_sum (fun k _ => hA0 k) (Finset.mem_univ j)
      let C := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * B * D
      have hC0 : 0 ≤ C := Finset.sum_nonneg (fun j _ => by positivity)
      refine ⟨3 * C, by positivity, ?_⟩
      intro F hF p
      have hne := sphere_ne p
      let S : Set Ambient := {x | x ≠ 0}
      have hprod (i : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => radialExtension (rotationDeriv i F) x • frameCoeff i x) S :=
        (rotationDeriv_smooth i hF).smul (frameCoeff_smooth i)
      have he : fderiv ℝ (radialExtension F) =ᶠ[nhds (p : Ambient)]
          (fun x => ∑ i : Fin 3,
            radialExtension (rotationDeriv i F) x • frameCoeff i x) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with x hx
        exact fderiv_frame F hF x hx
      rw [← norm_iteratedFDeriv_fderiv]
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
      rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
        ((hprod i).contDiffAt (isOpen_ne.mem_nhds hne)).of_le (by simp))]
      calc
        ‖∑ i : Fin 3, iteratedFDeriv ℝ n
            (fun x => radialExtension (rotationDeriv i F) x • frameCoeff i x) p‖
            ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ n
              (fun x => radialExtension (rotationDeriv i F) x • frameCoeff i x) p‖ :=
          norm_sum_le _ _
        _ ≤ ∑ i : Fin 3, C * rotationSup (n + 1) F := by
          apply Finset.sum_le_sum
          intro i _
          rw [← toWithin (hprod i) n hne]
          have h := norm_iteratedFDerivWithin_smul_le (rotationDeriv_smooth i hF)
            (frameCoeff_smooth i) isOpen_ne.uniqueDiffOn hne (n := n) (by simp)
          simp_rw [toWithin (rotationDeriv_smooth i hF) _ hne,
            toWithin (frameCoeff_smooth i) _ hne] at h
          apply h.trans
          calc
            _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
                (B * rotationSup (n + 1) F) * D := by
              apply Finset.sum_le_sum
              intro j hj
              have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
              have hrad := hA ⟨j, by omega⟩ (rotationDeriv i F) (rotationDeriv_smooth i hF) p
              have hrot := (rotationSup_mono hjn (rotationDeriv_smooth i hF)).trans
                (rotationSup_deriv i n F hF)
              have hbnd : ‖iteratedFDeriv ℝ j (radialExtension (rotationDeriv i F)) p‖ ≤
                  B * rotationSup (n + 1) F := hrad.trans
                (mul_le_mul (hBj _) hrot (rotationSup_nonneg _ _) hB0)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hbnd (Nat.cast_nonneg _))
                (hD i (n-j) (Nat.sub_le _ _) p) (norm_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB0 (rotationSup_nonneg _ _)))
            _ = C * rotationSup (n + 1) F := by
              simp only [C, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = (3 * C) * rotationSup (n + 1) F := by simp [mul_assoc]

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

section

namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped NNReal Matrix Matrix.Norms.Elementwise
noncomputable def chartToRotationSU2OfUnitRow (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : ComplexSU2 :=
  ⟨!![star b, -star a; a, b], by
    have h' : ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 := by linarith
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_add, h, h', mul_comm]
    · simp [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj',
        mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_add, h, h']⟩
noncomputable def rowScale (x : ℂ) : ℝ := (Real.sqrt (1 + Complex.normSq x))⁻¹
lemma rowScale_pos (x : ℂ) : 0 < rowScale x := by
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  have := Complex.normSq_nonneg x
  linarith
private lemma rowScale_sq (x : ℂ) : rowScale x ^ 2 * (1 + ‖x‖ ^ 2) = 1 := by
  have hp : 0 < 1 + Complex.normSq x := by have := Complex.normSq_nonneg x; linarith
  simp only [rowScale, Complex.normSq_eq_norm_sq, inv_pow, Real.sq_sqrt (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity)]
  exact inv_mul_cancel₀ (ne_of_gt (show 0 < 1 + ‖x‖ ^ 2 by positivity))
lemma rowScale_row (x : ℂ) :
    ‖(rowScale x : ℂ)‖ ^ 2 + ‖(rowScale x : ℂ) * x‖ ^ 2 = 1 := by
  have hs := rowScale_sq x
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rowScale_pos x)]
  nlinarith
noncomputable def openSU2 (x : ℂ) : ComplexSU2 :=
  chartToRotationSU2OfUnitRow (rowScale x) ((rowScale x : ℂ) * x) (rowScale_row x)
noncomputable def infinitySU2 (x : ℂ) : ComplexSU2 :=
  chartToRotationSU2OfUnitRow ((rowScale x : ℂ) * x) (rowScale x) (by linarith [rowScale_row x])
noncomputable def rowUnit (x : ℂ) : ℂˣ := Units.mk0 (rowScale x : ℂ)
  (by exact_mod_cast ne_of_gt (rowScale_pos x))

private lemma upperTriangular_matrix (a d : ℂˣ) (b : ℂ) :
    ((upperTriangular a d b : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(a : ℂ), b; 0, (d : ℂ)] := by
  rfl
private lemma open_decomposition (x : ℂ) :
    weyl * upperUnipotent x =
      upperTriangular (-(rowUnit x)) (rowUnit x)⁻¹
        ((rowScale x : ℂ) * star x) * complexSU2Embedding (openSU2 x) := by
  have hr : (rowScale x : ℂ) ^ 2 * (1 + (‖x‖ ^ 2 : ℂ)) = 1 := by
    exact_mod_cast rowScale_sq x
  have hx : x * star x = (‖x‖ ^ 2 : ℂ) := by
    simp [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hn : (rowScale x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (rowScale_pos x)
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [weyl, upperUnipotent, Matrix.GeneralLinearGroup.coe_mul, upperTriangular_matrix, complexSU2Embedding, openSU2, chartToRotationSU2OfUnitRow,
      rowUnit, Matrix.mul_apply, Fin.sum_univ_two, star_mul, Complex.star_def, hn]
  · ring
  · rw [← hx] at hr
    simp only [Complex.star_def] at hr
    linear_combination -hr
private lemma infinity_decomposition (x : ℂ) :
    lowerUnipotent x =
      upperTriangular (rowUnit x) (rowUnit x)⁻¹
        ((rowScale x : ℂ) * star x) * complexSU2Embedding (infinitySU2 x) := by
  have hr : (rowScale x : ℂ) ^ 2 * (1 + (‖x‖ ^ 2 : ℂ)) = 1 := by
    exact_mod_cast rowScale_sq x
  have hx : x * star x = (‖x‖ ^ 2 : ℂ) := by
    simp [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hn : (rowScale x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (rowScale_pos x)
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerUnipotent, Matrix.GeneralLinearGroup.coe_mul, upperTriangular_matrix, complexSU2Embedding, infinitySU2, chartToRotationSU2OfUnitRow,
      rowUnit, Matrix.mul_apply, Fin.sum_univ_two, star_mul, Complex.star_def, hn]
  · rw [← hx] at hr
    simp only [Complex.star_def] at hr
    linear_combination -hr
  · ring

private lemma open_weight (s : ℝ) (x : ℂ) :
    inductionWeight s (-(rowUnit x)) (rowUnit x)⁻¹ =
      inductionWeight s (rowUnit x) (rowUnit x)⁻¹ := by
  simp [inductionWeight, complexAbs, rowUnit, norm_div]

noncomputable def openHopfChart (z : ℂ) : Ambient :=
  WithLp.toLp 2 ![2 * rowScale z ^ 2 * z.re,
    -(2 * rowScale z ^ 2 * z.im), rowScale z ^ 2 * (1 - ‖z‖ ^ 2)]

noncomputable def infinityHopfChart (z : ℂ) : Ambient :=
  WithLp.toLp 2 ![2 * rowScale z ^ 2 * z.re,
    2 * rowScale z ^ 2 * z.im, rowScale z ^ 2 * (‖z‖ ^ 2 - 1)]

private lemma open_hopf_chart (H : ComplexSU2 → Sphere) (hH : HasHopfCoordinates H)
    (z : ℂ) : (H (openSU2 z) : Ambient) = openHopfChart z := by
  rw [hH]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [compactSphereCoordinate, openSU2, chartToRotationSU2OfUnitRow, openHopfChart,
      Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.norm_real,
      norm_mul, mul_pow, sq_abs, ← Complex.ofReal_pow] <;> ring

private lemma infinity_hopf_chart (H : ComplexSU2 → Sphere) (hH : HasHopfCoordinates H)
    (z : ℂ) : (H (infinitySU2 z) : Ambient) = infinityHopfChart z := by
  rw [hH]
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [compactSphereCoordinate, infinitySU2, chartToRotationSU2OfUnitRow, infinityHopfChart,
      Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.norm_real,
      norm_mul, mul_pow, sq_abs, ← Complex.ofReal_pow] <;> ring

private lemma rowScale_smooth : ContDiff ℝ (⊤ : ℕ∞) rowScale := by
  have hp (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have he : rowScale = fun z : ℂ => (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ := by
    funext z
    simp [rowScale, Complex.normSq_eq_norm_sq]
  rw [he]
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun z => ne_of_gt (hp z)) |>.inv
    (fun z => ne_of_gt (Real.sqrt_pos.mpr (hp z)))

theorem hopfCharts_smooth : ContDiff ℝ (⊤ : ℕ∞) openHopfChart ∧
    ContDiff ℝ (⊤ : ℕ∞) infinityHopfChart := by
  have hs := rowScale_smooth
  have hn := contDiff_norm_sq (n := (⊤ : ℕ∞)) ℝ (E := ℂ)
  have hr := Complex.reCLM.contDiff (n := (⊤ : ℕ∞))
  have hi := Complex.imCLM.contDiff (n := (⊤ : ℕ∞))
  constructor
  all_goals
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
  · exact (contDiff_const.mul (hs.pow 2)).mul hr
  · exact ((contDiff_const.mul (hs.pow 2)).mul hi).neg
  · exact (hs.pow 2).mul (contDiff_const.sub hn)
  · exact (contDiff_const.mul (hs.pow 2)).mul hr
  · exact (contDiff_const.mul (hs.pow 2)).mul hi
  · exact (hs.pow 2).mul (hn.sub contDiff_const)

noncomputable def chartInductionMultiplier (s : ℝ) (z : ℂ) : ℂ :=
  (inductionWeight s (rowUnit z) (rowUnit z)⁻¹ : ℂ)

theorem chartInductionMultiplier_smooth (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (chartInductionMultiplier s) := by
  have he : chartInductionMultiplier s = fun z : ℂ =>
      (Real.rpow ((rowScale z * rowScale z) ^ 2) (1/2+s) : ℂ) := by
    funext z
    simp [chartInductionMultiplier, inductionWeight, complexAbs, rowUnit, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rowScale_pos z), div_inv_eq_mul]
  rw [he]
  apply Complex.ofRealCLM.contDiff.comp
  exact ((rowScale_smooth.mul rowScale_smooth).pow 2).rpow_const_of_ne
    (fun z => pow_ne_zero 2 (mul_ne_zero (ne_of_gt (rowScale_pos z))
      (ne_of_gt (rowScale_pos z))))

theorem chart_profile_formula (H : ComplexSU2 → Sphere) (hH : HasHopfCoordinates H)
    (s : ℝ) (f : PrincipalSeries s) (F : Sphere → ℂ)
    (hf : ∀ k : ComplexSU2, compactRestriction s f k = F (H k)) :
    openCoordinate f = (fun z => chartInductionMultiplier s z *
      radialExtension F (openHopfChart z)) ∧
    infinityCoordinate f = (fun z => chartInductionMultiplier s z *
      radialExtension F (infinityHopfChart z)) := by
  constructor
  · funext z
    change f (weyl * upperUnipotent z) = _
    rw [open_decomposition, f.property.1, open_weight]
    rw [← open_hopf_chart H hH, radialExtension_sphere]
    exact congrArg (fun v => chartInductionMultiplier s z * v) (hf (openSU2 z))
  · funext z
    change f (lowerUnipotent z) = _
    rw [infinity_decomposition, f.property.1]
    rw [← infinity_hopf_chart H hH, radialExtension_sphere]
    exact congrArg (fun v => chartInductionMultiplier s z * v) (hf (infinitySU2 z))

private lemma compact_jet_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : ℂ → V) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ n, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ i g z‖ ≤ D := by
  classical
  have hb : ∀ i : Fin (n + 1), ∃ B : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ (i : ℕ) g z‖ ≤ max 1 B := by
    intro i
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
      ((ContDiff.continuous_iteratedFDeriv (m := (i : ℕ)) (by simp) hg).norm.continuousOn)
    exact ⟨B, fun z hz => (hB (Set.mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩
  choose B hB using hb
  let D := ∑ i : Fin (n + 1), max 1 (B i)
  have hle (i : Fin (n + 1)) : max 1 (B i) ≤ D :=
    Finset.single_le_sum (fun j _ => le_trans zero_le_one (le_max_left _ _))
      (Finset.mem_univ i)
  refine ⟨D, (le_max_left 1 (B ⟨0, by omega⟩)).trans (hle _), ?_⟩
  intro i hi z hz
  exact (hB ⟨i, by omega⟩ z hz).trans (hle _)

private lemma weighted_pullback_bound (H : ComplexSU2 → Sphere) (hH : HasHopfCoordinates H)
    (φ : ℂ → Ambient) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : ∀ z, ∃ p : Sphere, φ z = (p : Ambient))
    (s : ℝ) (n : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Sphere → ℂ, IsSphereSmooth F →
      (∀ i ≤ n, ∀ p : Sphere, ‖iteratedFDeriv ℝ i (radialExtension F) p‖ ≤
        A * rotationSup n F) →
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖iteratedFDeriv ℝ n (fun z => chartInductionMultiplier s z *
          radialExtension F (φ z)) z‖ ≤ C * rotationSup n F := by
  obtain ⟨D, hD1, hD⟩ := compact_jet_bound φ hφ n
  obtain ⟨W, hW1, hW⟩ := compact_jet_bound (chartInductionMultiplier s)
    (chartInductionMultiplier_smooth s) n
  let C := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * W * ((n - i).factorial * A * D ^ (n - i))
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  refine ⟨C, Finset.sum_nonneg (fun i _ => by positivity), ?_⟩
  intro F hF hrad z hz
  have hne (z : ℂ) : φ z ≠ 0 := by
    obtain ⟨p, hp⟩ := hφs z
    rw [hp]
    have hn : ‖(p : Ambient)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using p.property
    intro hzero
    simp [hzero] at hn
  have hpull : ContDiff ℝ (⊤ : ℕ∞) (radialExtension F ∘ φ) :=
    hF.comp_contDiff hφ hne
  have hcomp (m : ℕ) (hm : m ≤ n) :
      ‖iteratedFDeriv ℝ m (radialExtension F ∘ φ) z‖ ≤
        (m.factorial * A * D ^ m) * rotationSup n F := by
    have h := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (n := m)
      (t := {x : Ambient | x ≠ 0})
      (by rintro _ ⟨y, rfl⟩; exact hne y)
      isOpen_ne.uniqueDiffOn hF hφ (by simp) z
      (C := A * rotationSup n F) (D := D) ?_ ?_
    · convert h using 1 <;> ring
    · intro i hi
      rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ne.uniqueDiffOn
        ((hF.contDiffAt (isOpen_ne.mem_nhds (hne z))).of_le (by simp)) (hne z)]
      obtain ⟨p, hp⟩ := hφs z
      rw [hp]
      exact hrad i (hi.trans hm) p
    · intro i hi him
      exact (hD i (him.trans hm) z hz).trans (le_self_pow₀ hD1 (by omega))
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (chartInductionMultiplier s) z‖ *
        ‖iteratedFDeriv ℝ (n - i) (radialExtension F ∘ φ) z‖ :=
      norm_iteratedFDeriv_mul_le (chartInductionMultiplier_smooth s) hpull z (by simp)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * W *
        (((n-i).factorial * A * D ^ (n-i)) * rotationSup n F) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hW i hin z hz) (Nat.cast_nonneg _))
        (hcomp (n-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = C * rotationSup n F := by
      simp only [C, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem chart_le_rotation_of_radial_jet_bounds (H : ComplexSU2 → Sphere)
    (hH : HasHopfCoordinates H) (s : ℝ) (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hrad : ∀ F : Sphere → ℂ, IsSphereSmooth F → ∀ i ≤ n, ∀ p : Sphere,
      ‖iteratedFDeriv ℝ i (radialExtension F) p‖ ≤ A * rotationSup n F) :
    ∃ C : ℝ≥0, C ≠ 0 ∧ ∀ (f : PrincipalSeries s) (F : Sphere → ℂ),
      IsSphereSmooth F → (∀ k, compactRestriction s f k = F (H k)) →
      chartSeminorm s n f ≤ (C : ℝ) * rotationSup n F := by
  have ho (z : ℂ) : ∃ p : Sphere, openHopfChart z = (p : Ambient) :=
    ⟨H (openSU2 z), (open_hopf_chart H hH z).symm⟩
  have hi (z : ℂ) : ∃ p : Sphere, infinityHopfChart z = (p : Ambient) :=
    ⟨H (infinitySU2 z), (infinity_hopf_chart H hH z).symm⟩
  obtain ⟨B, hB0, hB⟩ := weighted_pullback_bound H hH _ hopfCharts_smooth.1 ho s n A hA
  obtain ⟨D, hD0, hD⟩ := weighted_pullback_bound H hH _ hopfCharts_smooth.2 hi s n A hA
  let C : ℝ≥0 := ⟨1 + B + D, by positivity⟩
  have hCpos : 0 < (C : ℝ) := by change 0 < 1 + B + D; positivity
  refine ⟨C, ne_of_gt hCpos, ?_⟩
  intro f F hF hf
  obtain ⟨hopen, hinf⟩ := chart_profile_formula H hH s f F hf
  have hR := rotationSup_nonneg n F
  change max _ _ ≤ _
  apply max_le
  · apply Real.sSup_le _ (mul_nonneg hCpos.le hR)
    rintro r ⟨z, hz, rfl⟩
    rw [hopen]
    exact (hB F hF (hrad F hF) z hz).trans
      (mul_le_mul_of_nonneg_right (by change B ≤ 1 + B + D; linarith) hR)
  · apply Real.sSup_le _ (mul_nonneg hCpos.le hR)
    rintro r ⟨z, hz, rfl⟩
    rw [hinf]
    exact (hD F hF (hrad F hF) z hz).trans
      (mul_le_mul_of_nonneg_right (by change D ≤ 1 + B + D; linarith) hR)

private theorem radial_all_orders_bound (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ F : Sphere → ℂ, IsSphereSmooth F →
      ∀ i ≤ n, ∀ p : Sphere,
        ‖iteratedFDeriv ℝ i (radialExtension F) p‖ ≤ A * rotationSup n F := by
  classical
  have hb : ∀ i : Fin (n + 1), ∃ A : ℝ, 0 ≤ A ∧
      ∀ F : Sphere → ℂ, IsSphereSmooth F → ∀ p : Sphere,
        ‖iteratedFDeriv ℝ i.val (radialExtension F) p‖ ≤ A * rotationSup i.val F :=
    fun i => radial_jet_bound_direct i.val
  choose A hA hbound using hb
  refine ⟨∑ i : Fin (n + 1), A i, Finset.sum_nonneg (fun i _ => hA i), ?_⟩
  intro F hF i hi p
  let j : Fin (n + 1) := ⟨i, by omega⟩
  have hle : A j ≤ ∑ j : Fin (n + 1), A j :=
    Finset.single_le_sum (fun k _ => hA k) (Finset.mem_univ j)
  exact (hbound j F hF p).trans
    ((mul_le_mul_of_nonneg_left (rotationSup_mono hi hF) (hA j)).trans
      (mul_le_mul_of_nonneg_right hle (rotationSup_nonneg n F)))

theorem chart_le_rotation_raw (H : ComplexSU2 → Sphere) (hH : HasHopfCoordinates H)
    (s : ℝ) (n : ℕ) :
    ∃ C : ℝ≥0, C ≠ 0 ∧
      ∀ (f : PrincipalSeries s) (F : Sphere → ℂ), IsSphereSmooth F →
        (∀ k : ComplexSU2, compactRestriction s f k = F (H k)) →
        chartSeminorm s n f ≤ (C : ℝ) * rotationSup n F := by
  obtain ⟨A, hA, hrad⟩ := radial_all_orders_bound n
  exact chart_le_rotation_of_radial_jet_bounds H hH s n A hA hrad

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.InverseHopfJetBounds
section






section

namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts.RotationToChartsSteps
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

def hemisphereSign (north : Bool) : ℝ := if north then 1 else -1

noncomputable def inverseHopfCoordinate (north : Bool) (x : Ambient) : ℂ :=
  ((x 0 : ℂ) - (hemisphereSign north : ℂ) * Complex.I * (x 1 : ℂ)) /
    ((‖x‖ : ℂ) + (hemisphereSign north : ℂ) * (x 2 : ℂ))

noncomputable def inverseHopfWeight (s : ℝ) (north : Bool) (x : Ambient) : ℂ :=
  (Real.rpow (2 * ‖x‖ / (‖x‖ + hemisphereSign north * x 2)) (1 + 2 * s) : ℂ)

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts.RotationToChartsSteps

end

section

namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open RotationToChartsSteps

theorem inverse_hopf_disc_cover (p : Sphere) :
    ∃ north : Bool,
      0 ≤ hemisphereSign north * (p : Ambient) 2 ∧
      (p : Ambient) ≠ 0 ∧
      0 < ‖(p : Ambient)‖ + hemisphereSign north * (p : Ambient) 2 ∧
      inverseHopfCoordinate north p ∈ Metric.closedBall (0 : ℂ) 1 := by
  have hn : ‖(p : Ambient)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  have hp : (p : Ambient) ≠ 0 := by
    intro h
    simp [h] at hn
  have hs : (p : Ambient) 0 ^ 2 + (p : Ambient) 1 ^ 2 + (p : Ambient) 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hn
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
      sq_abs, one_pow] using h
  have hdisc : ∀ north, 0 ≤ hemisphereSign north * (p : Ambient) 2 →
      inverseHopfCoordinate north p ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro north hside
    rw [Metric.mem_closedBall, dist_zero_right, inverseHopfCoordinate, norm_div]
    have hd : 0 < 1 + hemisphereSign north * (p : Ambient) 2 := by linarith
    have hnorm : ‖((p : Ambient) 0 : ℂ) - (hemisphereSign north : ℂ) * Complex.I * ((p : Ambient) 1 : ℂ)‖ ≤
        1 + hemisphereSign north * (p : Ambient) 2 := by
      have hsq : ‖((p : Ambient) 0 : ℂ) - (hemisphereSign north : ℂ) * Complex.I * ((p : Ambient) 1 : ℂ)‖ ^ 2 =
          (p : Ambient) 0 ^ 2 + (p : Ambient) 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        cases north <;> simp [hemisphereSign, Complex.normSq_apply, Complex.mul_re,
          Complex.mul_im, sq]
      nlinarith [sq_nonneg (hemisphereSign north * (p : Ambient) 2), norm_nonneg
        (((p : Ambient) 0 : ℂ) - (hemisphereSign north : ℂ) * Complex.I * ((p : Ambient) 1 : ℂ))]
    have hdennorm : ‖((‖(p : Ambient)‖ : ℂ) + (hemisphereSign north : ℂ) * ((p : Ambient) 2 : ℂ))‖ =
        1 + hemisphereSign north * (p : Ambient) 2 := by
      rw [hn, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hd]
    rw [hdennorm, div_le_one hd]
    exact hnorm
  by_cases h : 0 ≤ (p : Ambient) 2
  · refine ⟨true, ?_, hp, ?_, hdisc true ?_⟩ <;> simp [hemisphereSign, hn] <;> linarith
  · refine ⟨false, ?_, hp, ?_, hdisc false ?_⟩ <;> simp [hemisphereSign, hn] <;> linarith

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

section

namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open RotationToChartsSteps
open scoped BigOperators

def hopfDomain (north : Bool) : Set Ambient :=
  {x | x ≠ 0 ∧ 0 < ‖x‖ + hemisphereSign north * x 2}

private lemma hopfDomain_open (north : Bool) : IsOpen (hopfDomain north) := by
  exact isOpen_ne.inter (isOpen_lt continuous_const
    (show Continuous (fun x : Ambient => ‖x‖ + hemisphereSign north * x 2) by fun_prop))

private lemma inverseHopf_smooth (north : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (inverseHopfCoordinate north) (hopfDomain north) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  unfold inverseHopfCoordinate
  have hreal : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  simp only [div_eq_mul_inv]
  apply ContDiffAt.mul
  · have hc : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    fun_prop
  · apply ContDiffAt.inv
    · have hn : ContDiffAt ℝ (⊤ : ℕ∞) (norm : Ambient → ℝ) x := contDiffAt_norm ℝ hx.1
      have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp x hn
      exact hc.add (by fun_prop)
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx.2)

private lemma inverseHopfWeight_smooth (s : ℝ) (north : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (inverseHopfWeight s north) (hopfDomain north) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  unfold inverseHopfWeight
  apply Complex.ofRealCLM.contDiff.contDiffAt.comp x
  apply ContDiffAt.rpow_const_of_ne
  · apply ContDiffAt.div
    · exact contDiffAt_const.mul (contDiffAt_norm ℝ hx.1)
    · exact (contDiffAt_norm ℝ hx.1).add (by fun_prop)
    · exact ne_of_gt hx.2
  · exact ne_of_gt (div_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hx.1)) hx.2)

private lemma hemisphere_compact (north : Bool) :
    IsCompact {x : Ambient | ‖x‖ = 1 ∧ 0 ≤ hemisphereSign north * x 2} := by
  have hs : {x : Ambient | ‖x‖ = 1} = Metric.sphere (0 : Ambient) 1 := by
    ext x
    simp [Metric.mem_sphere, dist_zero_right]
  rw [show {x : Ambient | ‖x‖ = 1 ∧ 0 ≤ hemisphereSign north * x 2} =
    {x | ‖x‖ = 1} ∩ {x | 0 ≤ hemisphereSign north * x 2} from rfl, hs]
  exact (isCompact_sphere (0 : Ambient) 1).inter_right
    (isClosed_le continuous_const (by fun_prop))

private lemma hemisphere_mem (north : Bool) (p : Sphere)
    (hp : 0 ≤ hemisphereSign north * (p : Ambient) 2) : (p : Ambient) ∈ hopfDomain north := by
  have hn : ‖(p : Ambient)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  exact ⟨by intro h; simp [h] at hn, by rw [hn]; linarith⟩

private lemma hemisphere_jet_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (north : Bool) (f : Ambient → E)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (hopfDomain north)) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ n, ∀ p : Sphere,
      0 ≤ hemisphereSign north * (p : Ambient) 2 → ‖iteratedFDeriv ℝ i f p‖ ≤ D := by
  classical
  have hb : ∀ i : Fin (n + 1), ∃ D : ℝ, ∀ p : Sphere,
      0 ≤ hemisphereSign north * (p : Ambient) 2 → ‖iteratedFDeriv ℝ i.val f p‖ ≤ max 1 D := by
    intro i
    have hc := (ContinuousOn.continuousOn_iteratedFDeriv hf (hopfDomain_open north) (k := i.val) (by simp)).norm
    have hsub : {x : Ambient | ‖x‖ = 1 ∧ 0 ≤ hemisphereSign north * x 2} ⊆ hopfDomain north := by
      intro x hx
      exact ⟨by intro h; simp [h] at hx, by rw [hx.1]; linarith [hx.2]⟩
    obtain ⟨D, hD⟩ := (hemisphere_compact north).bddAbove_image (hc.mono hsub)
    refine ⟨D, fun p hp => ?_⟩
    apply (hD (Set.mem_image_of_mem _ ?_)).trans (le_max_right _ _)
    exact ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using p.property, hp⟩
  choose D hD using hb
  let A := ∑ i : Fin (n + 1), max 1 (D i)
  have hA (i : Fin (n + 1)) : max 1 (D i) ≤ A :=
    Finset.single_le_sum (fun _ _ => (zero_le_one.trans (le_max_left _ _))) (Finset.mem_univ i)
  refine ⟨A, (le_max_left 1 (D ⟨0, by omega⟩)).trans (hA _), ?_⟩
  intro i hi p hp
  exact (hD ⟨i, by omega⟩ p hp).trans (hA _)

private lemma within_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {north : Bool} {f : Ambient → E} {N : WithTop ℕ∞}
    (hf : ContDiffOn ℝ N f (hopfDomain north)) {p : Ambient} (hp : p ∈ hopfDomain north)
    (j : ℕ) (hj : (j : WithTop ℕ∞) ≤ N) :
    iteratedFDerivWithin ℝ j f (hopfDomain north) p = iteratedFDeriv ℝ j f p :=
  iteratedFDerivWithin_eq_iteratedFDeriv (hopfDomain_open north).uniqueDiffOn
    ((hf.contDiffAt ((hopfDomain_open north).mem_nhds hp)).of_le hj) hp

theorem inverse_hopf_jet_bound (s : ℝ) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (north : Bool) (g : ℂ → ℂ), ContDiff ℝ (n : ℕ∞) g →
        ∀ (B : ℝ), 0 ≤ B →
          ∀ (p : Sphere), 0 ≤ hemisphereSign north * (p : Ambient) 2 →
            (∀ k ≤ n, ‖iteratedFDeriv ℝ k g (inverseHopfCoordinate north p)‖ ≤ B) →
            ∀ j ≤ n,
              ‖iteratedFDeriv ℝ j
                (fun y : Ambient => inverseHopfWeight s north y *
                  g (inverseHopfCoordinate north y)) p‖ ≤ A * B := by
  classical
  have hb : ∀ north : Bool, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (g : ℂ → ℂ), ContDiff ℝ (n : ℕ∞) g → ∀ B : ℝ, 0 ≤ B →
        ∀ p : Sphere, 0 ≤ hemisphereSign north * (p : Ambient) 2 →
          (∀ k ≤ n, ‖iteratedFDeriv ℝ k g (inverseHopfCoordinate north p)‖ ≤ B) →
          ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y : Ambient =>
            inverseHopfWeight s north y * g (inverseHopfCoordinate north y)) p‖ ≤ A * B := by
    intro north
    obtain ⟨D, hD1, hD⟩ := hemisphere_jet_bounds north _ (inverseHopf_smooth north) n
    obtain ⟨W, hW1, hW⟩ := hemisphere_jet_bounds north _ (inverseHopfWeight_smooth s north) n
    let C : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * W * ((j-i).factorial * D ^ (j-i))
    have hC : ∀ j, 0 ≤ C j := fun j => Finset.sum_nonneg (fun _ _ => by positivity)
    let A := ∑ j : Fin (n+1), C j.val
    refine ⟨A, Finset.sum_nonneg (fun _ _ => hC _), ?_⟩
    intro g hg B hB p hp hjet j hj
    have hpm := hemisphere_mem north p hp
    have hc : ContDiffOn ℝ (n : ℕ∞) (inverseHopfCoordinate north) (hopfDomain north) :=
      (inverseHopf_smooth north).of_le (by simp)
    have hw : ContDiffOn ℝ (n : ℕ∞) (inverseHopfWeight s north) (hopfDomain north) :=
      (inverseHopfWeight_smooth s north).of_le (by simp)
    have hgcomp : ContDiffOn ℝ (n : ℕ∞) (g ∘ inverseHopfCoordinate north) (hopfDomain north) :=
      hg.comp_contDiffOn hc
    have hm := hw.mul hgcomp
    have hcomp (k : ℕ) (hk : k ≤ n) :
        ‖iteratedFDerivWithin ℝ k (g ∘ inverseHopfCoordinate north) (hopfDomain north) p‖ ≤
          k.factorial * B * D ^ k := by
      apply norm_iteratedFDerivWithin_comp_le hg.contDiffOn hc (by exact_mod_cast hk)
        uniqueDiffOn_univ (hopfDomain_open north).uniqueDiffOn
        (fun _ _ => Set.mem_univ _) hpm
      · intro i hi
        rw [iteratedFDerivWithin_univ]
        exact hjet i (hi.trans hk)
      · intro i hi hik
        rw [within_eq hc hpm i (by exact_mod_cast hik.trans hk)]
        exact (hD i (hik.trans hk) p hp).trans (le_self_pow₀ hD1 (by omega))
    change ‖iteratedFDeriv ℝ j (fun y => inverseHopfWeight s north y *
      (g ∘ inverseHopfCoordinate north) y) p‖ ≤ A * B
    rw [← within_eq hm hpm j (by exact_mod_cast hj)]
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (inverseHopfWeight s north) (hopfDomain north) p‖ *
          ‖iteratedFDerivWithin ℝ (j-i) (g ∘ inverseHopfCoordinate north) (hopfDomain north) p‖ :=
        norm_iteratedFDerivWithin_mul_le hw hgcomp (hopfDomain_open north).uniqueDiffOn hpm
          (by exact_mod_cast hj)
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * W * ((j-i).factorial * B * D ^ (j-i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ≤ n := (Finset.mem_range_succ_iff.mp hi).trans hj
        rw [within_eq hw hpm i (by exact_mod_cast hin)]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hW i hin p hp) (Nat.cast_nonneg _))
          (hcomp (j-i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)
      _ = C j * B := by
        dsimp only [C]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ A * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact Finset.single_le_sum (f := fun k : Fin (n+1) => C k.val)
          (fun k _ => hC k.val) (Finset.mem_univ (⟨j, by omega⟩ : Fin (n+1)))
  choose A hA hb using hb
  refine ⟨A false + A true, add_nonneg (hA false) (hA true), ?_⟩
  intro north g hg B hB p hp hj j hjn
  apply (hb north g hg B hB p hp hj j hjn).trans
  apply mul_le_mul_of_nonneg_right _ hB
  cases north
  · exact le_add_of_nonneg_right (hA true)
  · exact le_add_of_nonneg_left (hA false)

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

section

namespace DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
open scoped NNReal

theorem actual_chart_jet_le_range_sup (s : ℝ) (n j : ℕ) (hj : j ≤ n)
    (f : PrincipalSeries s) (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖iteratedFDeriv ℝ j (openCoordinate f) z‖ ≤
      ((Finset.range (n + 1)).sup (chartSeminorm s)) f ∧
    ‖iteratedFDeriv ℝ j (infinityCoordinate f) z‖ ≤
      ((Finset.range (n + 1)).sup (chartSeminorm s)) f := by
  have hfo : ContDiff ℝ (⊤ : ℕ∞) (openCoordinate f) := f.property.2.1
  have hfi : ContDiff ℝ (⊤ : ℕ∞) (infinityCoordinate f) := f.property.2.2
  have hbo : BddAbove ((fun z : ℂ => ‖iteratedFDeriv ℝ j (openCoordinate f) z‖) ''
      Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
      (hfo.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  have hbi : BddAbove ((fun z : ℂ => ‖iteratedFDeriv ℝ j (infinityCoordinate f) z‖) ''
      Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
      (hfi.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  have hjs : chartSeminorm s j f ≤ ((Finset.range (n + 1)).sup (chartSeminorm s)) f :=
    Finset.le_sup (f := chartSeminorm s) (Finset.mem_range.mpr (by omega)) f
  constructor
  · apply le_trans _ hjs
    change ‖iteratedFDeriv ℝ j (openCoordinate f) z‖ ≤ max _ _
    exact (le_csSup hbo (Set.mem_image_of_mem _ hz)).trans (le_max_left _ _)
  · apply le_trans _ hjs
    change ‖iteratedFDeriv ℝ j (infinityCoordinate f) z‖ ≤ max _ _
    exact (le_csSup hbi (Set.mem_image_of_mem _ hz)).trans (le_max_right _ _)

theorem rotation_le_charts_of_word_bounds (H : ComplexSU2 → Sphere)
    (s : ℝ) (n : ℕ)
    (hword : ∀ w : List (Fin 3), w.length ≤ n →
      ∃ C : ℝ≥0, ∀ (f : PrincipalSeries s) (F : Sphere → ℂ), IsSphereSmooth F →
        (∀ k : ComplexSU2, compactRestriction s f k = F (H k)) →
        ∀ x : Sphere, ‖rotationWord w F x‖ ≤
          (C • (Finset.range (n + 1)).sup (chartSeminorm s)) f) :
    ∃ D : ℝ≥0, D ≠ 0 ∧
      ∀ (f : PrincipalSeries s) (F : Sphere → ℂ), IsSphereSmooth F →
        (∀ k : ComplexSU2, compactRestriction s f k = F (H k)) →
        rotationSup n F ≤
          (D • (Finset.range (n + 1)).sup (chartSeminorm s)) f := by
  classical
  let W := {w : List (Fin 3) // w.length ≤ n}
  letI : Fintype W := (List.finite_length_le (Fin 3) n).fintype
  let C : W → ℝ≥0 := fun w => Classical.choose (hword w.val w.property)
  have hC : ∀ w : W, ∀ (f : PrincipalSeries s) (F : Sphere → ℂ), IsSphereSmooth F →
      (∀ k : ComplexSU2, compactRestriction s f k = F (H k)) →
      ∀ x : Sphere, ‖rotationWord w.val F x‖ ≤
        (C w • (Finset.range (n + 1)).sup (chartSeminorm s)) f :=
    fun w => Classical.choose_spec (hword w.val w.property)
  let D : ℝ≥0 := 1 + Finset.univ.sup C
  refine ⟨D, ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le zero_lt_one (show 1 ≤ D from le_add_of_nonneg_right (zero_le)))
  · intro f F hF hf
    apply Real.sSup_le _ (apply_nonneg _ _)
    rintro r ⟨w, hw, x, rfl⟩
    have hCD : C ⟨w, hw⟩ ≤ D := by
      exact (Finset.le_sup (f := C) (Finset.mem_univ ⟨w, hw⟩)).trans
        (le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ 1))
    exact (hC ⟨w, hw⟩ f F hF hf x).trans
      (by
        simp only [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hCD)
          (apply_nonneg _ _))

private lemma rt_sphere_ne (p : Sphere) : (p : Ambient) ≠ 0 := by
  have hn : ‖(p : Ambient)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  intro hz
  simp [hz] at hn

private lemma rt_radial_pos_smul (F : Sphere → ℂ) (t : ℝ) (ht : 0 < t) (x : Ambient) :
    radialExtension F (t • x) = radialExtension F x := by
  by_cases hx : x = 0
  · simp [hx, radialExtension]
  have htx : t • x ≠ 0 := smul_ne_zero (ne_of_gt ht) hx
  simp only [radialExtension, dif_pos hx, dif_pos htx]
  congr 1
  apply Subtype.ext
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt ht), mul_one]

private lemma rt_radial_rotation (F : Sphere → ℂ) (hF : IsSphereSmooth F)
    (x : Ambient) (hx : x ≠ 0) (i : Fin 3) :
    radialExtension (rotationDeriv i F) x =
      fderiv ℝ (radialExtension F) x (rotationVector i x) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let t := ‖x‖⁻¹
  have ht : 0 < t := inv_pos.mpr hn
  have htx : t • x ≠ 0 := smul_ne_zero (ne_of_gt ht) hx
  have he : (fun y : Ambient => radialExtension F (t • y)) = radialExtension F :=
    funext (rt_radial_pos_smul F t ht)
  have hd := ((hF.contDiffAt (isOpen_ne.mem_nhds htx)).differentiableAt
    (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  change HasFDerivAt (fun y : Ambient => radialExtension F (t • y)) _ x at hd
  rw [he] at hd
  have hh := congrArg (fun L : Ambient →L[ℝ] ℂ => L (rotationVector i x)) hd.fderiv
  have hs : rotationVector i (t • x) = t • rotationVector i x := by
    apply PiLp.ext
    intro j
    simp only [rotationVector, PiLp.smul_apply, WithLp.toLp]
    split_ifs <;> simp
  simp only [radialExtension, dif_pos hx, rotationDeriv]
  rw [hs]
  exact hh.symm

private lemma rt_toWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ambient → E} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f {x : Ambient | x ≠ 0})
    (n : ℕ) {x : Ambient} (hx : x ≠ 0) :
    iteratedFDerivWithin ℝ n f {x : Ambient | x ≠ 0} x = iteratedFDeriv ℝ n f x :=
  iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ne.uniqueDiffOn
    ((hf.contDiffAt (isOpen_ne.mem_nhds hx)).of_le (by simp)) hx

private lemma rt_vector_jet_bound (i : Fin 3) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j ≤ n, ∀ p : Sphere,
      ‖iteratedFDeriv ℝ j (rotationVector i) p‖ ≤ D := by
  classical
  have hb : ∀ j : Fin (n + 1), ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Sphere,
      ‖iteratedFDeriv ℝ j.val (rotationVector i) p‖ ≤ D := by
    intro j
    obtain ⟨D, hD⟩ := (isCompact_sphere (0 : Ambient) 1).bddAbove_image
      ((rotationVector_smooth i).continuous_iteratedFDeriv (by simp)).norm.continuousOn
    exact ⟨max 0 D, le_max_left _ _, fun p =>
      (hD (Set.mem_image_of_mem _ p.property)).trans (le_max_right _ _)⟩
  choose D hD0 hD using hb
  refine ⟨∑ j, D j, Finset.sum_nonneg (fun j _ => hD0 j), ?_⟩
  intro j hj p
  exact (hD ⟨j, by omega⟩ p).trans
    (Finset.single_le_sum (fun k _ => hD0 k) (Finset.mem_univ _))

theorem rotation_word_radial_jet_bound (w : List (Fin 3)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Sphere → ℂ, IsSphereSmooth F →
      ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ m + w.length, ∀ p : Sphere,
        ‖iteratedFDeriv ℝ j (radialExtension F) p‖ ≤ B) →
      ∀ j ≤ m, ∀ p : Sphere,
        ‖iteratedFDeriv ℝ j (radialExtension (rotationWord w F)) p‖ ≤ C * B := by
  classical
  induction w generalizing m with
  | nil =>
    refine ⟨1, zero_le_one, ?_⟩
    intro F hF B hB hb j hj p
    simpa only [rotationWord, List.length_nil, add_zero, one_mul] using hb j hj p
  | cons i w ih =>
    obtain ⟨A, hA0, hA⟩ := ih (m + 1)
    obtain ⟨D, hD0, hD⟩ := rt_vector_jet_bound i m
    let C := ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (j + 1),
      (j.choose k : ℝ) * A * D
    have hC0 : 0 ≤ C := Finset.sum_nonneg (fun j _ =>
      Finset.sum_nonneg (fun k _ => by positivity))
    refine ⟨C, hC0, ?_⟩
    intro F hF B hB hb j hj p
    have htail : ∀ k ≤ m + 1, ∀ p : Sphere,
        ‖iteratedFDeriv ℝ k (radialExtension (rotationWord w F)) p‖ ≤ A * B := by
      apply hA F hF B hB
      intro k hk p
      apply hb k _ p
      simp only [List.length_cons]
      omega
    have hG := rotationWord_smooth w hF
    have hne := rt_sphere_ne p
    have hd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fderiv ℝ (radialExtension (rotationWord w F))) {x : Ambient | x ≠ 0} :=
      hG.fderiv_of_isOpen isOpen_ne (by simp)
    have he : radialExtension (rotationWord (i :: w) F) =ᶠ[nhds (p : Ambient)]
        (fun x => fderiv ℝ (radialExtension (rotationWord w F)) x (rotationVector i x)) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with x hx
      exact rt_radial_rotation _ hG x hx i
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    rw [← rt_toWithin (hd.clm_apply (rotationVector_smooth i).contDiffOn) j hne]
    apply (norm_iteratedFDerivWithin_clm_apply hd (rotationVector_smooth i).contDiffOn
      isOpen_ne.uniqueDiffOn hne (by simp)).trans
    simp_rw [rt_toWithin hd _ hne, rt_toWithin (rotationVector_smooth i).contDiffOn _ hne]
    calc
      _ ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (A * B) * D := by
        apply Finset.sum_le_sum
        intro k hk
        have hkj : k ≤ j := by have := Finset.mem_range.mp hk; omega
        rw [norm_iteratedFDeriv_fderiv]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (htail (k + 1) (by omega) p)
          (Nat.cast_nonneg _)) (hD (j-k) (by omega) p) (norm_nonneg _)
          (by positivity)
      _ = (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * A * D) * B := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ C * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact Finset.single_le_sum
          (f := fun k => ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * A * D)
          (fun k _ => Finset.sum_nonneg (fun l _ => by positivity))
          (Finset.mem_range.mpr (by omega))

theorem rotation_le_charts_of_radial_jet_bounds (H : ComplexSU2 → Sphere)
    (s : ℝ) (n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hrad : ∀ (f : PrincipalSeries s) (F : Sphere → ℂ), IsSphereSmooth F →
      (∀ k : ComplexSU2, compactRestriction s f k = F (H k)) →
      ∀ j ≤ n, ∀ p : Sphere,
        ‖iteratedFDeriv ℝ j (radialExtension F) p‖ ≤
          A * ((Finset.range (n + 1)).sup (chartSeminorm s)) f) :
    ∃ D : ℝ≥0, D ≠ 0 ∧
      ∀ (f : PrincipalSeries s) (F : Sphere → ℂ), IsSphereSmooth F →
        (∀ k : ComplexSU2, compactRestriction s f k = F (H k)) →
        rotationSup n F ≤
          (D • (Finset.range (n + 1)).sup (chartSeminorm s)) f := by
  apply rotation_le_charts_of_word_bounds
  intro w hw
  obtain ⟨C, hC0, hC⟩ := rotation_word_radial_jet_bound w 0
  refine ⟨⟨C * A, mul_nonneg hC0 hA⟩, ?_⟩
  intro f F hF hf p
  have hb : 0 ≤ A * ((Finset.range (n + 1)).sup (chartSeminorm s)) f :=
    mul_nonneg hA (apply_nonneg _ _)
  have h := hC F hF _ hb (fun j hj p => hrad f F hF hf j (by omega) p) 0 (by omega) p
  change ‖rotationWord w F p‖ ≤ (C * A) * ((Finset.range (n + 1)).sup (chartSeminorm s)) f
  simpa only [norm_iteratedFDeriv_zero, radialExtension_sphere, mul_assoc] using h

end DedekindZetaZeroFree.ComplexFractionalInverse.CompactCharts

end

end
