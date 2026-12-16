-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0519
public import DZ436.P0407
public import DZ436.P0499
public import DZ436.P0475
public import DZ436.P0507
public import DZ436.P0489
public import DZ436.P0503
public import DZ436.P0470
public import DZ436.P0395
public import DZ436.P0484
public import DZ436.P0523
public import DZ436.P0481
public import DZ436.P0526
public import DZ436.P0468

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.HaarLocalizers.AveragedZeroExtension
section







noncomputable section
open scoped Classical NumberField ENNReal Pointwise
open MeasureTheory Topology Set

namespace DedekindZetaZeroFree.KPFixedHaarNormalBallMaps

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualFixedHaarCoreLocalizers KPContSectorSmoothFramesSupport
  KPContSectorLineL2Isometry

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

attribute [local instance 5000] KPContSectorLineL2Isometry.instNormedAddCommGroupL2Line
attribute [local instance 5000] KPContSectorLineL2Isometry.instNormedSpaceL2Line
attribute [local instance 5000] KPContSectorLineL2Isometry.instInnerProductSpaceL2Line

 abbrev instTopologicalSpaceL2LineLocal : TopologicalSpace (L2Line F ζ hζ U R P H) :=
  (KPContSectorLineL2Isometry.instNormedAddCommGroupL2Line F ζ hζ U R P H).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

attribute [local instance 5000] instTopologicalSpaceL2LineLocal

 abbrev instAddCommMonoidL2LineLocal : AddCommMonoid (L2Line F ζ hζ U R P H) :=
  (KPContSectorLineL2Isometry.instNormedAddCommGroupL2Line F ζ hζ U R P H).toSeminormedAddCommGroup.toAddCommMonoid

attribute [local instance 5000] instAddCommMonoidL2LineLocal

 abbrev instTopologicalSpaceHULocal : TopologicalSpace (H_U F ζ hζ U R) :=
  (inferInstance : NormedAddCommGroup (H_U F ζ hζ U R)).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

attribute [local instance 5000] instTopologicalSpaceHULocal

 abbrev instTopologicalSpaceHKLocal (K : Set (X_U F ζ hζ U)) :
    TopologicalSpace (H_K F ζ hζ U R P H K) :=
  (inferInstance : NormedAddCommGroup (H_K F ζ hζ U R P H K)).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

attribute [local instance 5000] instTopologicalSpaceHKLocal

 abbrev instAddCommMonoidHKLocal (K : Set (X_U F ζ hζ U)) :
    AddCommMonoid (H_K F ζ hζ U R P H K) :=
  (inferInstance : NormedAddCommGroup (H_K F ζ hζ U R P H K)).toSeminormedAddCommGroup.toAddCommMonoid

attribute [local instance 5000] instAddCommMonoidHKLocal

variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
  [MeasurableSpace X] [MeasurableConstSMul G X]
private theorem countable_equivariant_extension (S : Set X) (hS : MeasurableSet S) (T : Subgroup G)
    (χ : G →* ℂˣ) (V : Submodule ℂ ℂ) (b : X → ℂ) (hb : Measurable b)
    (hbV : ∀ x ∈ S, b x ∈ V)
    (hsep : ∀ g : G, ∀ x ∈ S, g • x ∈ S → g ∈ T)
    (heq : ∀ g : T, ∀ x ∈ S, b (g.val • x) = (χ g.val : ℂ) * b x) :
    ∃ p : X → ℂ, Measurable p ∧ (∀ x, p x ∈ V) ∧
      (∀ g : G, ∀ x, p (g • x) = (χ g : ℂ) * p x) ∧
      (∀ x ∈ S, p x = b x) ∧
      (∀ x, (∀ g : G, g • x ∉ S) → p x = 0) := by
  let A : G → Set X := fun g => (fun x => g⁻¹ • x) ⁻¹' S
  have hA : ∀ g, MeasurableSet (A g) := fun g => hS.preimage (measurable_const_smul _)
  let v : G → X → ℂ := fun g x => (χ g : ℂ) * b (g⁻¹ • x)
  have hv : ∀ g, Measurable (v g) := fun g => measurable_const.mul (hb.comp (measurable_const_smul _))
  have hcompat : Pairwise fun g h => EqOn (v g) (v h) (A g ∩ A h) := by
    intro g h _ x hx
    have hxg : g⁻¹ • x ∈ S := hx.1
    have hxh : h⁻¹ • x ∈ S := hx.2
    have hm : h⁻¹ * g ∈ T := hsep _ _ hxg (by simpa only [mul_smul, smul_inv_smul] using hxh)
    have hc := heq ⟨h⁻¹ * g, hm⟩ (g⁻¹ • x) hx.1
    change b ((h⁻¹ * g) • (g⁻¹ • x)) = (χ (h⁻¹ * g) : ℂ) * b (g⁻¹ • x) at hc
    simp only [mul_smul, smul_inv_smul] at hc
    change (χ g : ℂ) * b (g⁻¹ • x) = (χ h : ℂ) * b (h⁻¹ • x)
    rw [hc]
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  obtain ⟨q, hq, hqv⟩ := exists_measurable_piecewise A hA v hv hcompat
  let W := ⋃ g, A g
  have hW : MeasurableSet W := MeasurableSet.iUnion hA
  let p := W.indicator q
  have hp (g : G) (x : X) (hx : x ∈ A g) : p x = v g x := by
    rw [show p x = q x by exact indicator_of_mem (mem_iUnion.mpr ⟨g,hx⟩) _]
    exact hqv g hx
  have hWinv (g : G) (x : X) : g • x ∈ W ↔ x ∈ W := by
    simp only [W, mem_iUnion, A, mem_preimage]
    constructor
    · rintro ⟨h,hh⟩
      refine ⟨g⁻¹ * h, ?_⟩
      simpa only [mul_inv_rev, inv_inv, mul_smul] using hh
    · rintro ⟨h,hh⟩
      refine ⟨g * h, ?_⟩
      simpa only [mul_inv_rev, mul_smul, inv_smul_smul] using hh
  refine ⟨p, hq.indicator hW, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ W
    · obtain ⟨g,hg⟩ := mem_iUnion.mp hx
      rw [hp g x hg]
      exact V.smul_mem (χ g : ℂ) (hbV _ hg)
    · rw [show p x = 0 from indicator_of_notMem hx _]
      exact V.zero_mem
  · intro g x
    by_cases hx : x ∈ W
    · obtain ⟨h,hh⟩ := mem_iUnion.mp hx
      have hgh : g • x ∈ A (g * h) := by
        simpa only [A, mem_preimage, mul_inv_rev, mul_smul, inv_smul_smul] using hh
      rw [hp h x hh, hp (g * h) (g • x) hgh]
      simp only [v, map_mul, Units.val_mul, mul_inv_rev, mul_smul, inv_smul_smul]
      ring
    · rw [show p x = 0 from indicator_of_notMem hx _,
        show p (g • x) = 0 from indicator_of_notMem (fun h => hx ((hWinv g x).mp h)) _]
      simp
  · intro x hx
    have h1 : x ∈ A 1 := by simpa [A] using hx
    rw [hp 1 x h1]
    simp [v]
  · intro x hx
    have hw : x ∉ W := by
      intro h
      obtain ⟨g, hg⟩ := mem_iUnion.mp h
      exact hx g⁻¹ hg
    exact indicator_of_notMem hw _

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

private theorem normal_coefficient_extension
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (b : KPCoreChartLocalizers.E C.n → ℂ) (hb : Measurable b)
    (hbV : ∀ x, b x ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
    (heq : ∀ g : C.G F ζ hζ H.totallyComplex U, ∀ x ∈ Metric.ball 0 C.radius,
      b (C.orthogonal g x) = (C.rho F ζ hζ H.totallyComplex U g : ℂ) * b x) :
    ∃ t : KPCuspGenuineMonodromy.sections F ζ hζ U
        ((H.atlas U).representative C.component) ((H.atlas U).line C.component).rho,
      Measurable t.val ∧ (∀ x ∈ Metric.ball 0 C.radius, t.val (C.coordinates x) = b x) ∧
      (∀ x, (∀ g : KPCuspGenuineMonodromy.Component F ζ hζ U
        ((H.atlas U).representative C.component),
        g.val • x ∉ C.coordinates '' Metric.ball 0 C.radius) → t.val x = 0) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by
    change Countable (Fin 2 → Fin 2 → F); infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) :=
    Function.Surjective.countable Matrix.ProjGenLinGroup.mk_surjective
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative C.component)
  letI : MeasurableConstSMul Γ (KPFiniteCuspAtlas.SymmetricSpace F) :=
    ⟨fun g => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val).measurable⟩
  let B := Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius
  let S := C.coordinates '' B
  have hB : B ⊆ C.extendedDomain := subset_closure.trans C.closed_ball_in_extension
  have hS : IsOpen S := by
    have hi := C.coordinates_ball_open_map F ζ hζ H.totallyComplex U _ isOpen_univ
    convert hi using 1
    ext z
    simp only [S, image_univ, Set.range, mem_image]
    exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩, fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩⟩
  obtain ⟨inv, hinv, hleft⟩ := C.smooth_inverse
  have hc : Continuous (fun z : S => inv z.val) :=
    continuousOn_iff_continuous_restrict.mp (hinv.continuousOn.mono (Set.image_mono hB))
  let β : KPFiniteCuspAtlas.SymmetricSpace F → ℂ := fun z =>
    if hz : z ∈ S then b (inv z) else 0
  have hβ : Measurable β := by
    exact (hb.comp hc.measurable).dite measurable_const hS.measurableSet
  have hβV : ∀ z ∈ S, β z ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U := by
    intro z hz
    simp only [β, dif_pos hz]
    exact hbV _
  have hβcoord (x) (hx : x ∈ B) : β (C.coordinates x) = b x := by
    have hs : C.coordinates x ∈ S := ⟨x,hx,rfl⟩
    simp only [β, dif_pos hs, hleft x (hB hx)]
  have hsep : ∀ g : Γ, ∀ z ∈ S, g • z ∈ S → g ∈ MulAction.stabilizer Γ C.center := by
    intro g z hz hgz
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨y,hy,hyz⟩ := hgz
    exact C.separated g x y (hB hx) (hB hy) hyz.symm
  have hβeq : ∀ g : MulAction.stabilizer Γ C.center, ∀ z ∈ S,
      β (g.val • z) = (KPCuspGenuineMonodromy.chi F ζ hζ
        (((H.atlas U).line C.component).rho g.val) : ℂ) * β z := by
    intro g z hz
    obtain ⟨x,hx,rfl⟩ := hz
    have hgx : C.orthogonal g x ∈ B := (C.orthogonal_mem_ball F ζ hζ H.totallyComplex U g x).mpr hx
    change β (g.val.val • C.coordinates x) = _
    rw [← C.equivariance g x (hB hx), hβcoord _ hgx, hβcoord _ hx]
    exact heq g x hx
  obtain ⟨p,hp,hpV,hpeq,hpb,hpzero⟩ := countable_equivariant_extension S hS.measurableSet
    (MulAction.stabilizer Γ C.center)
    ((KPCuspGenuineMonodromy.chi F ζ hζ).comp ((H.atlas U).line C.component).rho)
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) β hβ hβV hsep hβeq
  refine ⟨⟨p, hpV, hpeq⟩, hp, ?_, hpzero⟩
  intro x hx
  exact (hpb _ ⟨x,hx,rfl⟩).trans (hβcoord x hx)

private theorem projected_average_measurable
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a))) :
    Measurable (fun x =>
      ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
        (C.average F ζ hζ H.totallyComplex U f x) : ℂ)) := by
  apply measurable_subtype_coe.comp
  apply (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto.measurable.comp
  unfold KPCoreChartLocalizers.Chart.average
  apply Measurable.indicator _ Metric.isOpen_ball.measurableSet
  exact measurable_const.mul (Finset.measurable_sum _ (fun g _ =>
    measurable_const.mul ((Lp.stronglyMeasurable f).measurable.comp (C.orthogonal g).continuous.measurable)))

private theorem projected_average_equivariant
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)))
    (g : C.G F ζ hζ H.totallyComplex U) (x : KPCoreChartLocalizers.E C.n) :
    ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      (C.average F ζ hζ H.totallyComplex U f (C.orthogonal g x)) : ℂ) =
      (C.rho F ζ hζ H.totallyComplex U g : ℂ) *
        ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
          (C.average F ζ hζ H.totallyComplex U f x) : ℂ) := by
  rw [C.average_equivariant F ζ hζ H.totallyComplex U]
  change ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      ((C.rho F ζ hζ H.totallyComplex U g : ℂ) • _) : ℂ) = _
  rw [map_smul]
  rfl

 def singleComponent
    (i : Fin (H.atlas U).componentCount)
    (t : KPCuspGenuineMonodromy.sections F ζ hζ U
      ((H.atlas U).representative i) ((H.atlas U).line i).rho) :
    KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H :=
  fun j => if h : i = j then h ▸ t else 0

private theorem singleComponent_apply
    (i : Fin (H.atlas U).componentCount)
    (t : KPCuspGenuineMonodromy.sections F ζ hζ U
      ((H.atlas U).representative i) ((H.atlas U).line i).rho) :
    singleComponent F ζ hζ U R P H i t i = t := by
  simp [singleComponent]

private theorem singleComponent_measurable
    (i : Fin (H.atlas U).componentCount)
    (t : KPCuspGenuineMonodromy.sections F ζ hζ U
      ((H.atlas U).representative i) ((H.atlas U).line i).rho)
    (ht : Measurable t.val) :
    ∀ j, Measurable ((singleComponent F ζ hζ U R P H i t) j).val := by
  intro j
  by_cases h : i = j
  · subst j
    simpa [singleComponent] using ht
  · simpa [singleComponent, h] using (measurable_zero : Measurable (0 : KPFiniteCuspAtlas.SymmetricSpace F → ℂ))

private theorem singleComponent_zero_off_chart
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (t : KPCuspGenuineMonodromy.sections F ζ hζ U
      ((H.atlas U).representative C.component) ((H.atlas U).line C.component).rho)
    (ht : ∀ x, (∀ g : KPCuspGenuineMonodromy.Component F ζ hζ U
      ((H.atlas U).representative C.component),
      g.val • x ∉ C.coordinates '' Metric.ball 0 C.radius) → t.val x = 0) :
    ∀ b, b ∉ C.O F ζ hζ H.totallyComplex U →
      KPContSectorLineL2Isometry.squaredNorm F ζ hζ U R P H
        (singleComponent F ζ hζ U R P H C.component t) b = 0 := by
  intro b
  rw [show b = (H.atlas U).components ((H.atlas U).components.symm b) from
    ((H.atlas U).components.apply_symm_apply b).symm]
  obtain ⟨i,q⟩ := (H.atlas U).components.symm b
  refine Quotient.inductionOn q (fun x => ?_)
  intro hb
  rw [KPContSectorLineL2Isometry.squaredNorm,
    KPContSectorSmoothFramesSupport.sectionNorm_component]
  by_cases hi : C.component = i
  · subst i
    rw [singleComponent_apply]
    have hz : t.val x = 0 := ht x (by
      intro g hg
      apply hb
      obtain ⟨y,hy,he⟩ := hg
      refine ⟨y,hy,?_⟩
      rw [KPCoreChartLocalizers.Chart.toBase, ← (H.atlas U).components_formula]
      apply congrArg (fun q => (H.atlas U).components ⟨C.component,q⟩)
      apply Quotient.sound
      exact ⟨g, he.symm⟩)
    simp [hz]
  · simp [singleComponent, hi]

private theorem lp_norm_squared {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
  change (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = ‖f‖ₑ ^ (2 : ℝ)
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' (f := fun x => f x) (show (0 : ℝ) < 2 by norm_num)]
  have he := eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Lp.aestronglyMeasurable f)
  simp only [ENNReal.toReal_ofNat] at he
  rw [← he, ← Lp.enorm_def]

private theorem projected_average_integral_le
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a))) :
    (∫⁻ x in Metric.ball 0 C.radius, ENNReal.ofReal
      (‖((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
        (C.average F ζ hζ H.totallyComplex U f x) : ℂ)‖ ^ 2)) ≤
      ENNReal.ofReal (‖f‖ ^ 2) := by
  let B := Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius
  have hsub : B ⊆ KPCoreChartLocalizers.cube C.n C.a :=
    subset_closure.trans (C.closed_ball_in_cube.trans interior_subset)
  have hf := (Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)
  let r : Lp ℂ 2 (volume.restrict B) := hf.toLp f
  have hr : (r : KPCoreChartLocalizers.E C.n → ℂ) =ᵐ[volume.restrict B] f := hf.coeFn_toLp
  let q := C.averageLp F ζ hζ H.totallyComplex U r
  have hq : (q : KPCoreChartLocalizers.E C.n → ℂ) =ᵐ[volume.restrict B]
      C.average F ζ hζ H.totallyComplex U f :=
    (C.averageLp_formula F ζ hζ H.totallyComplex U r).trans
      (C.average_congr_ae F ζ hζ H.totallyComplex U hr)
  calc
    _ ≤ ∫⁻ x in B, ENNReal.ofReal (‖C.average F ζ hζ H.totallyComplex U f x‖ ^ 2) := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      exact (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).norm_orthogonalProjectionOnto_apply_le _
    _ = ENNReal.ofReal (‖q‖ ^ 2) := by
      rw [← lp_norm_squared (volume.restrict B) q]
      apply lintegral_congr_ae
      filter_upwards [hq] with x hx
      rw [hx]
    _ ≤ ENNReal.ofReal (‖r‖ ^ 2) := ENNReal.ofReal_le_ofReal
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (C.norm_averageLp_le F ζ hζ H.totallyComplex U r))
    _ ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hr]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))

private theorem actual_integral_bound
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)))
    (t : KPCuspGenuineMonodromy.sections F ζ hζ U
      ((H.atlas U).representative C.component) ((H.atlas U).line C.component).rho)
    (htm : Measurable t.val)
    (htb : ∀ x ∈ Metric.ball 0 C.radius, t.val (C.coordinates x) =
      ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
        (C.average F ζ hζ H.totallyComplex U f x) : ℂ))
    (ht0 : ∀ b, b ∉ C.O F ζ hζ H.totallyComplex U →
      KPContSectorLineL2Isometry.squaredNorm F ζ hζ U R P H
        (singleComponent F ζ hζ U R P H C.component t) b = 0) :
    KPContSectorLineL2Isometry.normIntegral F ζ hζ U R P H
      (singleComponent F ζ hζ U R P H C.component t) ≤
      (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ *
        ((H.disintegration U).componentWeight C.component * ENNReal.ofReal C.upper) * ENNReal.ofReal (‖f‖ ^ 2) := by
  let B := Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius
  let c := (H.disintegration U).componentWeight C.component
  let d : KPCoreChartLocalizers.E C.n → ℝ≥0∞ := fun x => ENNReal.ofReal (c.toReal * C.weight x)
  let ν := (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ • (volume.restrict B).withDensity d
  let N := KPContSectorLineL2Isometry.squaredNorm F ζ hζ U R P H
    (singleComponent F ζ hζ U R P H C.component t)
  have hNm : Measurable N := KPContSectorLineL2Isometry.squaredNorm_measurable F ζ hζ U R P H _
    (singleComponent_measurable F ζ hζ U R P H _ t htm)
  have hsupport : Function.support N ⊆ C.O F ζ hζ H.totallyComplex U := by
    intro b hb
    by_contra h
    exact hb (ht0 b h)
  have hbase : AEMeasurable (C.toBase F ζ hζ H.totallyComplex U) (volume.restrict B) :=
    (continuousOn_iff_continuous_restrict.mpr
      (C.toBase_ball_continuous F ζ hζ H.totallyComplex U)).aemeasurable Metric.isOpen_ball.measurableSet
  have hνac : ν ≪ volume.restrict B :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hd : d ≤ᵐ[volume.restrict B] fun _ => c * ENNReal.ofReal C.upper := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    dsimp [d]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_of_lt ((H.disintegration U).finite_componentWeight C.component))]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (C.finite_bounds x (subset_closure hx)).2) c
  have hnule : ν ≤ ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ * (c * ENNReal.ofReal C.upper)) • volume.restrict B := by
    calc ν ≤ (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
        ((c * ENNReal.ofReal C.upper) • volume.restrict B) := by
          intro s
          simp only [Measure.smul_apply, smul_eq_mul]
          exact mul_le_mul_right (((withDensity_mono hd).trans_eq (withDensity_const _)) s) _
      _ = _ := by rw [smul_smul]
  have hNcoord : ∀ x ∈ B, N (C.toBase F ζ hζ H.totallyComplex U x) =
      ENNReal.ofReal (‖((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
        (C.average F ζ hζ H.totallyComplex U f x) : ℂ)‖ ^ 2) := by
    intro x hx
    dsimp [N]
    rw [KPContSectorLineL2Isometry.squaredNorm, KPCoreChartLocalizers.Chart.toBase,
      ← (H.atlas U).components_formula]
    change ENNReal.ofReal (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H _
      ((H.atlas U).components ⟨C.component, Quotient.mk _ (C.coordinates x)⟩) ^ 2) = _
    rw [KPContSectorSmoothFramesSupport.sectionNorm_component, singleComponent_apply, htb x hx]
    rfl
  calc
    _ = ∫⁻ b in C.O F ζ hζ H.totallyComplex U, N b
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U :=
      (setLIntegral_eq_of_support_subset hsupport).symm
    _ = ∫⁻ x, N (C.toBase F ζ hζ H.totallyComplex U x) ∂ν := by
      rw [← KPFixedHaarLocalizersBodies.actual_chart_measure F ζ hζ U R P H C]
      exact lintegral_map' hNm.aemeasurable (hbase.mono_ac hνac)
    _ ≤ ∫⁻ x, N (C.toBase F ζ hζ H.totallyComplex U x)
        ∂(((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ * (c * ENNReal.ofReal C.upper)) • volume.restrict B) := lintegral_mono' hnule le_rfl
    _ = ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ * (c * ENNReal.ofReal C.upper)) *
        ∫⁻ x in B, ENNReal.ofReal (‖((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
          (C.average F ζ hζ H.totallyComplex U f x) : ℂ)‖ ^ 2) := by
      rw [lintegral_smul_measure]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hNcoord x hx
    _ ≤ _ := mul_le_mul_right (projected_average_integral_le F ζ hζ U R P H C f) _

 theorem averaged_section_descent
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a))) :
    ∃ t : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H,
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 C.radius),
        (t.val C.component).val (C.coordinates x) =
          ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
            (C.average F ζ hζ H.totallyComplex U f x) : ℂ)) ∧
      (∀ b, b ∉ C.O F ζ hζ H.totallyComplex U →
        KPContSectorLineL2Isometry.squaredNorm F ζ hζ U R P H t.val b = 0) ∧
      KPContSectorLineL2Isometry.normIntegral F ζ hζ U R P H t.val ≤
        (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ *
          ((H.disintegration U).componentWeight C.component * ENNReal.ofReal C.upper) * ENNReal.ofReal (‖f‖ ^ 2) := by
  let b := fun x =>
    ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      (C.average F ζ hζ H.totallyComplex U f x) : ℂ)
  have hb : Measurable b := projected_average_measurable F ζ hζ U R P H C f
  have hbV : ∀ x, b x ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U := fun x =>
    ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto _).property
  have heq : ∀ g : C.G F ζ hζ H.totallyComplex U, ∀ x ∈ Metric.ball 0 C.radius,
      b (C.orthogonal g x) = (C.rho F ζ hζ H.totallyComplex U g : ℂ) * b x :=
    fun g x _ => projected_average_equivariant F ζ hζ U R P H C f g x
  obtain ⟨t,htm,htb,ht0⟩ := normal_coefficient_extension F ζ hζ U R P H C b hb hbV heq
  let s := singleComponent F ζ hζ U R P H C.component t
  have hsm : ∀ i, Measurable (s i).val := singleComponent_measurable F ζ hζ U R P H _ t htm
  have hs0 := singleComponent_zero_off_chart F ζ hζ U R P H C t ht0
  have hbound := actual_integral_bound F ζ hζ U R P H C f t htm htb hs0
  have hsfin : KPContSectorLineL2Isometry.normIntegral F ζ hζ U R P H s < ⊤ := by
    refine lt_of_le_of_lt hbound ?_
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp only [ENNReal.inv_lt_top, Nat.cast_pos]; exact Fintype.card_pos)
        (ENNReal.mul_lt_top ((H.disintegration U).finite_componentWeight C.component)
          ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top
  refine ⟨⟨s,hsm,hsfin⟩, ?_, hs0, hbound⟩
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  change (singleComponent F ζ hζ U R P H C.component t C.component).val (C.coordinates x) = b x
  rw [singleComponent_apply]
  exact htb x hx

private theorem sectionNorm_nonneg (s : Sections F ζ hζ U R P H)
    (b : X_U F ζ hζ U) : 0 ≤ sectionNorm F ζ hζ U R P H s b := by
  dsimp [sectionNorm]
  refine Quotient.inductionOn ((H.atlas U).components.symm b).2 (fun x => ?_)
  exact norm_nonneg _

private theorem norm_difference_le (s t : Sections F ζ hζ U R P H) (b : X_U F ζ hζ U) :
    sectionNorm F ζ hζ U R P H (s - t) b ≤
      sectionNorm F ζ hζ U R P H s b + sectionNorm F ζ hζ U R P H t b := by
  dsimp [sectionNorm]
  refine Quotient.inductionOn ((H.atlas U).components.symm b).2 (fun x => ?_)
  exact norm_sub_le _ _

private theorem squaredNorm_zero_iff (s : Sections F ζ hζ U R P H) (b : X_U F ζ hζ U) :
    squaredNorm F ζ hζ U R P H s b = 0 ↔ sectionNorm F ζ hζ U R P H s b = 0 := by
  rw [squaredNorm, ENNReal.ofReal_eq_zero]
  constructor
  · intro h
    nlinarith [sectionNorm_nonneg F ζ hζ U R P H s b]
  · intro h
    simp [h]

private theorem zero_difference (s t : Sections F ζ hζ U R P H) (b : X_U F ζ hζ U)
    (hs : squaredNorm F ζ hζ U R P H s b = 0)
    (ht : squaredNorm F ζ hζ U R P H t b = 0) :
    squaredNorm F ζ hζ U R P H (s - t) b = 0 := by
  apply (squaredNorm_zero_iff F ζ hζ U R P H _ b).mpr
  have h := norm_difference_le F ζ hζ U R P H s t b
  rw [(squaredNorm_zero_iff F ζ hζ U R P H s b).mp hs,
    (squaredNorm_zero_iff F ζ hζ U R P H t b).mp ht, zero_add] at h
  exact le_antisymm h (sectionNorm_nonneg F ζ hζ U R P H _ b)

private theorem zero_sum (s t : Sections F ζ hζ U R P H) (b : X_U F ζ hζ U)
    (hs : squaredNorm F ζ hζ U R P H s b = 0)
    (ht : squaredNorm F ζ hζ U R P H t b = 0) :
    squaredNorm F ζ hζ U R P H (s + t) b = 0 := by
  apply (squaredNorm_zero_iff F ζ hζ U R P H _ b).mpr
  have h : sectionNorm F ζ hζ U R P H (s + t) b ≤
      sectionNorm F ζ hζ U R P H s b + sectionNorm F ζ hζ U R P H t b := by
    dsimp [sectionNorm]
    refine Quotient.inductionOn ((H.atlas U).components.symm b).2 (fun x => ?_)
    exact norm_add_le _ _
  rw [(squaredNorm_zero_iff F ζ hζ U R P H s b).mp hs,
    (squaredNorm_zero_iff F ζ hζ U R P H t b).mp ht, zero_add] at h
  exact le_antisymm h (sectionNorm_nonneg F ζ hζ U R P H _ b)

private theorem zero_smul (z : ℂ) (s : Sections F ζ hζ U R P H) (b : X_U F ζ hζ U)
    (hs : squaredNorm F ζ hζ U R P H s b = 0) :
    squaredNorm F ζ hζ U R P H (z • s) b = 0 := by
  apply (squaredNorm_zero_iff F ζ hζ U R P H _ b).mpr
  have h : sectionNorm F ζ hζ U R P H (z • s) b = ‖z‖ * sectionNorm F ζ hζ U R P H s b := by
    dsimp [sectionNorm]
    refine Quotient.inductionOn ((H.atlas U).components.symm b).2 (fun x => ?_)
    exact norm_mul _ _
  rw [h, (squaredNorm_zero_iff F ζ hζ U R P H s b).mp hs, mul_zero]

set_option maxHeartbeats 1200000 in
private theorem class_eq_of_ball (K : Set (X_U F ζ hζ U))
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (hchart : Measure.map (C.toBase F ζ hζ H.totallyComplex U)
      ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 C.radius)).withDensity
          (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x))) =
      (muU F ζ hζ U R P).restrict (C.O F ζ hζ H.totallyComplex U))
    (s t : BorelL2Sections F ζ hζ U R P H)
    (heq : ∀ᵐ x ∂volume.restrict (Metric.ball 0 C.radius),
      (s.val C.component).val (C.coordinates x) = (t.val C.component).val (C.coordinates x))
    (hs : ∀ b, b ∉ C.O F ζ hζ H.totallyComplex U → squaredNorm F ζ hζ U R P H s.val b = 0)
    (ht : ∀ b, b ∉ C.O F ζ hζ H.totallyComplex U → squaredNorm F ζ hζ U R P H t.val b = 0) :
    mkK F ζ hζ U R P H K s = mkK F ζ hζ U R P H K t := by
  apply (mkK_eq_iff F ζ hζ U R P H K s t).mpr
  apply Filter.Eventually.filter_mono (ae_restrict_le)
  let ν := ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 C.radius)).withDensity
          (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x)))
  let N := squaredNorm F ζ hζ U R P H (s.val - t.val)
  have hν : ν ≪ volume.restrict (Metric.ball 0 C.radius) :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hcoord : ∀ᵐ x ∂ν, N (C.toBase F ζ hζ H.totallyComplex U x) = 0 := by
    filter_upwards [hν.ae_le heq] with x hx
    dsimp [N]
    rw [squaredNorm, KPCoreChartLocalizers.Chart.toBase, ← (H.atlas U).components_formula, KPCuspSiegel.projection,
      sectionNorm_component]
    change ENNReal.ofReal (‖(s.val C.component).val (C.coordinates x) -
      (t.val C.component).val (C.coordinates x)‖ ^ 2) = 0
    simp [hx]
  have hm : Measurable N := squaredNorm_measurable F ζ hζ U R P H _
    (s - t).property.1
  have hb : AEMeasurable (C.toBase F ζ hζ H.totallyComplex U) ν :=
    ((continuousOn_iff_continuous_restrict.mpr
      (C.toBase_ball_continuous F ζ hζ H.totallyComplex U)).aemeasurable
      Metric.isOpen_ball.measurableSet).mono_ac hν
  have hon : ∀ᵐ b ∂(muU F ζ hζ U R P).restrict (C.O F ζ hζ H.totallyComplex U), N b = 0 := by
    rw [← hchart]
    have hmeas : MeasurableSet {b | N b = 0} := hm (measurableSet_singleton 0)
    exact (ae_map_iff hb hmeas).mpr hcoord
  have hO : MeasurableSet (C.O F ζ hζ H.totallyComplex U) :=
    (C.open_image F ζ hζ H.totallyComplex U).measurableSet
  rw [ae_restrict_iff' hO] at hon
  filter_upwards [hon] with b hb
  by_cases h : b ∈ C.O F ζ hζ H.totallyComplex U
  · exact hb h
  · exact zero_difference F ζ hζ U R P H s.val t.val b (hs b h) (ht b h)

 def descended (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a))) :
    BorelL2Sections F ζ hζ U R P H := Classical.choose (averaged_section_descent F ζ hζ U R P H C f)

private theorem descended_ball (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a))) :
    ∀ᵐ x ∂volume.restrict (Metric.ball 0 C.radius),
      ((descended F ζ hζ U R P H C f).val C.component).val (C.coordinates x) =
        ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
          (C.average F ζ hζ H.totallyComplex U f x) : ℂ) :=
  (Classical.choose_spec (averaged_section_descent F ζ hζ U R P H C f)).1

private theorem descended_zero (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a))) :
    ∀ b, b ∉ C.O F ζ hζ H.totallyComplex U →
      squaredNorm F ζ hζ U R P H (descended F ζ hζ U R P H C f).val b = 0 :=
  (Classical.choose_spec (averaged_section_descent F ζ hζ U R P H C f)).2.1

private theorem projection_add (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f g : KPCoreChartLocalizers.E C.n → ℂ) (x : KPCoreChartLocalizers.E C.n) :
    ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      (C.average F ζ hζ H.totallyComplex U (f + g) x) : ℂ) =
    ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      (C.average F ζ hζ H.totallyComplex U f x) : ℂ) +
    ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      (C.average F ζ hζ H.totallyComplex U g x) : ℂ) := by
  have ha : C.average F ζ hζ H.totallyComplex U (f + g) x =
      C.average F ζ hζ H.totallyComplex U f x + C.average F ζ hζ H.totallyComplex U g x := by
    by_cases hx : x ∈ Metric.ball 0 C.radius
    · simp only [KPCoreChartLocalizers.Chart.average, indicator_of_mem hx, Pi.add_apply,
        mul_add, Finset.sum_add_distrib]
    · simp [C.average_zero_outside F ζ hζ H.totallyComplex U _ hx]
  rw [ha, map_add]
  rfl

private theorem projection_smul (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (z : ℂ) (f : KPCoreChartLocalizers.E C.n → ℂ) (x : KPCoreChartLocalizers.E C.n) :
    ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      (C.average F ζ hζ H.totallyComplex U (z • f) x) : ℂ) =
    z * ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      (C.average F ζ hζ H.totallyComplex U f x) : ℂ) := by
  have ha : C.average F ζ hζ H.totallyComplex U (z • f) x =
      z • C.average F ζ hζ H.totallyComplex U f x := by
    by_cases hx : x ∈ Metric.ball 0 C.radius
    · simp only [KPCoreChartLocalizers.Chart.average, indicator_of_mem hx, Pi.smul_apply, smul_eq_mul]
      have he : (∑ g : C.G F ζ hζ H.totallyComplex U,
          ((C.rho F ζ hζ H.totallyComplex U g)⁻¹ : ℂˣ) * (z * f (C.orthogonal g x))) =
          z * ∑ g : C.G F ζ hζ H.totallyComplex U,
          ((C.rho F ζ hζ H.totallyComplex U g)⁻¹ : ℂˣ) * f (C.orthogonal g x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g hg
        ring
      rw [he]
      ring
    · simp [C.average_zero_outside F ζ hζ H.totallyComplex U _ hx]
  rw [ha, map_smul]
  rfl

private theorem projection_congr (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f g : KPCoreChartLocalizers.E C.n → ℂ)
    (h : f =ᵐ[volume.restrict (KPCoreChartLocalizers.cube C.n C.a)] g) :
    (fun x => ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      (C.average F ζ hζ H.totallyComplex U f x) : ℂ)) =ᵐ[volume.restrict (Metric.ball 0 C.radius)]
    (fun x => ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      (C.average F ζ hζ H.totallyComplex U g x) : ℂ)) := by
  have hsub : Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius ⊆ KPCoreChartLocalizers.cube C.n C.a :=
    subset_closure.trans (C.closed_ball_in_cube.trans interior_subset)
  have ha := C.average_congr_ae F ζ hζ H.totallyComplex U
    (h.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl)))
  filter_upwards [ha] with x hx
  rw [hx]

set_option maxHeartbeats 1200000 in
private theorem descended_norm (K : Set (X_U F ζ hζ U)) (hK : IsCompact K)
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (f : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a))) :
    ‖mkK F ζ hζ U R P H K (descended F ζ hζ U R P H C f)‖ ≤
      Real.sqrt (((H.disintegration U).componentWeight C.component).toReal * C.upper /
        (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ)) * ‖f‖ := by
  let c := ((H.disintegration U).componentWeight C.component).toReal * C.upper /
    (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ)
  have hu : 0 ≤ C.upper := le_trans C.positive_lower.le
    (le_trans (C.finite_bounds 0 (subset_closure (by simpa using C.positive_radius))).1
      (C.finite_bounds 0 (subset_closure (by simpa using C.positive_radius))).2)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg ENNReal.toReal_nonneg hu) (Nat.cast_nonneg _)
  have hb : normIntegral F ζ hζ U R P H (descended F ζ hζ U R P H C f).val ≤
      (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ *
      ((H.disintegration U).componentWeight C.component * ENNReal.ofReal C.upper) * ENNReal.ofReal (‖f‖ ^ 2) :=
    (Classical.choose_spec (averaged_section_descent F ζ hζ U R P H C f)).2.2
  have hconst : (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ *
      ((H.disintegration U).componentWeight C.component * ENNReal.ofReal C.upper) * ENNReal.ofReal (‖f‖ ^ 2) =
      ENNReal.ofReal (c * ‖f‖ ^ 2) := by
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_of_lt ((H.disintegration U).finite_componentWeight C.component)),
      ENNReal.ofReal_natCast, div_eq_mul_inv]
    ring
  rw [hconst] at hb
  have hs : ‖mkK F ζ hζ U R P H K (descended F ζ hζ U R P H C f)‖ ^ 2 ≤ c * ‖f‖ ^ 2 := by
    rw [norm_mkK_sq F ζ hζ U R P H K]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc (sq_nonneg _))
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hb)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hc]
  exact hs

set_option maxHeartbeats 1200000 in

theorem averagedZeroExtension_exists
    (K : Set (X_U F ζ hζ U)) (hK : IsCompact K)
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (hchart : Measure.map (C.toBase F ζ hζ H.totallyComplex U)
        ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
          (volume.restrict (Metric.ball 0 C.radius)).withDensity
            (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x))) =
      (muU F ζ hζ U R P).restrict (C.O F ζ hζ H.totallyComplex U)) :
    ∃ Rmap : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)) →L[ℂ]
        H_K F ζ hζ U R P H K,
      ‖Rmap‖ ≤ Real.sqrt (((H.disintegration U).componentWeight C.component).toReal *
        C.upper / (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ)) ∧
      ∀ f, ∃ t : BorelL2Sections F ζ hζ U R P H,
        Rmap f = mkK F ζ hζ U R P H K t ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball 0 C.radius),
          C.toBase F ζ hζ H.totallyComplex U x ∈ K →
          (t.val C.component).val (C.coordinates x) =
            ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
              (C.average F ζ hζ H.totallyComplex U f x) : ℂ)) ∧
        (∀ᵐ b ∂(muU F ζ hζ U R P).restrict K,
          b ∉ C.O F ζ hζ H.totallyComplex U → squaredNorm F ζ hζ U R P H t.val b = 0) := by
  let L : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)) →ₗ[ℂ] H_K F ζ hζ U R P H K := {
    toFun := fun f => mkK F ζ hζ U R P H K (descended F ζ hζ U R P H C f)
    map_add' := by
      intro f g
      rw [← map_add]
      apply class_eq_of_ball F ζ hζ U R P H K C hchart
      · have ha := projection_congr F ζ hζ U R P H C _ _ (Lp.coeFn_add f g)
        filter_upwards [descended_ball F ζ hζ U R P H C (f+g),
          descended_ball F ζ hζ U R P H C f, descended_ball F ζ hζ U R P H C g, ha] with x hx hf hg ha
        change _ = ((descended F ζ hζ U R P H C f).val C.component).val (C.coordinates x) +
          ((descended F ζ hζ U R P H C g).val C.component).val (C.coordinates x)
        rw [hx, ha, projection_add, hf, hg]
      · exact descended_zero F ζ hζ U R P H C (f+g)
      · intro b hb
        exact zero_sum F ζ hζ U R P H _ _ b
          (descended_zero F ζ hζ U R P H C f b hb)
          (descended_zero F ζ hζ U R P H C g b hb)
    map_smul' := by
      intro z f
      rw [← map_smul]
      apply class_eq_of_ball F ζ hζ U R P H K C hchart
      · have ha := projection_congr F ζ hζ U R P H C _ _ (Lp.coeFn_smul z f)
        filter_upwards [descended_ball F ζ hζ U R P H C (z • f),
          descended_ball F ζ hζ U R P H C f, ha] with x hx hf ha
        change _ = z * ((descended F ζ hζ U R P H C f).val C.component).val (C.coordinates x)
        rw [hx, ha, projection_smul, hf]
      · exact descended_zero F ζ hζ U R P H C (z • f)
      · intro b hb
        exact zero_smul F ζ hζ U R P H z _ b (descended_zero F ζ hζ U R P H C f b hb) }
  let c := Real.sqrt (((H.disintegration U).componentWeight C.component).toReal * C.upper /
        (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ))
  let Lc := L.mkContinuous c (descended_norm F ζ hζ U R P H K hK C)
  refine ⟨Lc, ?_, ?_⟩
  · apply LinearMap.mkContinuous_norm_le
    exact Real.sqrt_nonneg _
  · intro f
    refine ⟨descended F ζ hζ U R P H C f, rfl, ?_, ?_⟩
    · filter_upwards [descended_ball F ζ hζ U R P H C f] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall (descended_zero F ζ hζ U R P H C f)

end DedekindZetaZeroFree.KPFixedHaarNormalBallMaps

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RadialCutoffs.SmoothZeroExtension
section







noncomputable section
open scoped Classical NumberField
open Topology

namespace DedekindZetaZeroFree.KPContActualRadialCutoff

open KPContActualSectorTestDifferentialDescent

section Helpers
open KPContActualCollarBuffer KPContActualSectorSmoothTestModules
open KPContActualCotangentCountableShrinking KPContCotangentOverlapRationalBranches
open KPContCotangentActualOverlap
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
 abbrev S := KPContSectorCoveredQuotientVocabulary.SymmetricSpace F
 def Q (i : Fin (H.atlas U).componentCount) (x : S (F := F)) : Base F ζ hζ U :=
 KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i)
   (KPCuspSiegel.projection F _ x)
private theorem Q_cont (i : Fin (H.atlas U).componentCount) : Continuous (Q (H := H) i) :=
 continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
private theorem act_smooth (γ : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : S (F := F) => γ • x) := by
  change ContDiff ℝ (⊤ : ℕ∞) (KPCuspSiegel.action F γ)
  unfold KPCuspSiegel.action KPCuspSiegel.glAction
  exact (KPArch.productAction_contDiff _ _).of_le (by simp)
private theorem Q_invariant (i : Fin (H.atlas U).componentCount)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
    (x : S (F := F)) : Q (H := H) i (g.val • x) = Q (H := H) i x := by
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i))
  apply Quotient.sound
  exact ⟨g,rfl⟩
private theorem component_injective (i : Fin (H.atlas U).componentCount) :
    Function.Injective (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i)) := by
  intro x y he
  have hh : (H.atlas U).components ⟨i,x⟩ = (H.atlas U).components ⟨i,y⟩ := by
    simpa only [(H.atlas U).components_formula, Q, chartLift,
      KPFiniteCuspAtlas.componentMap, KPCuspSiegel.projection, Quotient.lift_mk] using he
  exact eq_of_heq (Sigma.mk.inj ((H.atlas U).components.injective hh)).2
private theorem same_component (i : Fin (H.atlas U).componentCount)
    (c : CuspIndex F ζ hζ U R P H) (x : S (F := F)) (z : KPCuspCharts.Coordinates F)
    (he : Q (H := H) i x = chartLift F ζ hζ U R P H c z) : i = c.1 := by
  have hh : (H.atlas U).components ⟨i, KPCuspSiegel.projection F _ x⟩ =
      (H.atlas U).components ⟨c.1, KPCuspSiegel.projection F _
        (((H.atlas U).cuspAtlas c.1).representative c.2 • KPCuspCharts.toArch F z)⟩ := by
    simpa only [(H.atlas U).components_formula, Q, chartLift,
      KPFiniteCuspAtlas.componentMap, KPCuspSiegel.projection, Quotient.lift_mk] using he
  exact congrArg Sigma.fst ((H.atlas U).components.injective hh)
 def localHeight (γ : KPCuspArithmetic.PGL2 F) (x : S (F := F)) : ℝ :=
  KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (γ • x)
private theorem localHeight_smooth (γ : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (localHeight γ) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞)
      (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)) := by
    unfold KPCuspLogShape.meanHeight
    fun_prop
  exact ht.comp (act_smooth γ)
private theorem local_lift (c : CuspIndex F ζ hζ U R P H)
    (hd : 0 < KPCuspLogShape.dimension F)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative c.1))
    (y : S (F := F)) :
    chartLift F ζ hζ U R P H c
      ((KPCuspCharts.toArchHomeomorph F hd).symm
        ((((H.atlas U).cuspAtlas c.1).representative c.2)⁻¹ • g.val⁻¹ • y)) =
      Q (H := H) c.1 y := by
  change Q (H := H) c.1
    (((H.atlas U).cuspAtlas c.1).representative c.2 •
      (KPCuspCharts.toArchHomeomorph F hd)
        ((KPCuspCharts.toArchHomeomorph F hd).symm _)) = _
  rw [Homeomorph.apply_symm_apply, smul_inv_smul]
  simpa only [Subgroup.coe_inv] using Q_invariant (H := H) c.1 g⁻¹ y
private theorem interior_height (A : ℝ)
    (buffer : CollarBuffer F ζ hζ U R P H A)
    (c : CuspIndex F ζ hζ U R P H) (x : S (F := F))
    (hx : Q (H := H) c.1 x ∈ endSet F ζ hζ U R P H buffer.τ c) :
    ∃ γ : KPCuspArithmetic.PGL2 F, buffer.τ < localHeight γ x ∧
      (fun y => height F ζ hζ U R P H buffer.τ c (Q (H := H) c.1 y)) =ᶠ[𝓝 x]
        localHeight γ := by
  rw [← buffer.lift_range c] at hx
  obtain ⟨z,hz,he⟩ := hx
  have he' : KPCuspSiegel.projection F _
      (((H.atlas U).cuspAtlas c.1).representative c.2 • KPCuspCharts.toArch F z) =
      KPCuspSiegel.projection F _ x :=
    component_injective (H := H) c.1 he
  obtain ⟨g,hg⟩ := Quotient.exact he'.symm
  change g.val • (((H.atlas U).cuspAtlas c.1).representative c.2 •
    KPCuspCharts.toArch F z) = x at hg
  let γ := (((H.atlas U).cuspAtlas c.1).representative c.2)⁻¹ * g.val⁻¹
  have ht : localHeight γ x = z.2 := by
    dsimp [localHeight, γ]
    rw [mul_smul, ← hg, inv_smul_smul, inv_smul_smul]
    exact KPCuspCharts.toArch_meanHeight F buffer.positive_dimension z
  refine ⟨γ, ht ▸ hz, ?_⟩
  have hopen : IsOpen {y : S (F := F) | buffer.τ < localHeight γ y} :=
    isOpen_lt continuous_const (localHeight_smooth γ).continuous
  have htx : x ∈ {y : S (F := F) | buffer.τ < localHeight γ y} := by
    change buffer.τ < localHeight γ x
    rw [ht]; exact hz
  filter_upwards [hopen.mem_nhds htx] with y hy
  let w := (KPCuspCharts.toArchHomeomorph F buffer.positive_dimension).symm (γ • y)
  have hw : w.2 = localHeight γ y := rfl
  have hl : chartLift F ζ hζ U R P H c w = Q (H := H) c.1 y := by
    dsimp only [w, γ]
    rw [mul_smul]
    exact local_lift c buffer.positive_dimension g y
  rw [← hl, buffer.height_coordinates c w (hw ▸ hy), hw]
private theorem zero_germ (A : ℝ) (buffer : CollarBuffer F ζ hζ U R P H A)
    (c : CuspIndex F ζ hζ U R P H) (φ : ℝ → ℝ)
    (hzero : ∀ t, t ≤ A → φ t = 0) (p : Base F ζ hζ U)
    (hp : p ∉ endSet F ζ hζ U R P H buffer.τ c) :
    KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buffer.τ c φ =ᶠ[𝓝 p] 0 := by
  by_cases hc : p ∈ closure (endSet F ζ hζ U R P H buffer.τ c)
  · have hf : p ∈ frontier (endSet F ζ hζ U R P H buffer.τ c) := by
      rw [frontier, (buffer.open_ends c).interior_eq]
      exact ⟨hc,hp⟩
    obtain ⟨V,hV,hpV,hbound⟩ := buffer.boundary_height_buffer c p hf
    filter_upwards [hV.mem_nhds hpV] with y hy
    by_cases he : y ∈ endSet F ζ hζ U R P H buffer.τ c
    · simp only [KPContActualCollarBuffer.zeroExtension, Set.indicator_of_mem he, Pi.zero_apply]
      exact hzero _ (le_of_lt (hbound y hy he))
    · simp [KPContActualCollarBuffer.zeroExtension, he]
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
    have he : y ∉ endSet F ζ hζ U R P H buffer.τ c := fun he => hy (subset_closure he)
    simp [KPContActualCollarBuffer.zeroExtension, he]
private theorem upstairs_smooth (A : ℝ) (buffer : CollarBuffer F ζ hζ U R P H A)
    (c : CuspIndex F ζ hζ U R P H) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hzero : ∀ t, t ≤ A → φ t = 0)
    (i : Fin (H.atlas U).componentCount) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : S (F := F) =>
      KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buffer.τ c φ
        (Q (H := H) i x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Q (H := H) i x ∈ endSet F ζ hζ U R P H buffer.τ c
  · have hi : i = c.1 := by
      have hh := hx
      rw [← buffer.lift_range c] at hh
      obtain ⟨z,hz,he⟩ := hh
      exact same_component i c x z he.symm
    subst i
    obtain ⟨γ,hγ,he⟩ := interior_height A buffer c x hx
    have hf : (fun y : S (F := F) =>
        KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buffer.τ c φ
          (Q (H := H) c.1 y)) =ᶠ[𝓝 x] (fun y => φ (localHeight γ y)) := by
      filter_upwards [he, ((buffer.open_ends c).preimage (Q_cont c.1)).mem_nhds hx] with y hy hmem
      change Q (H := H) c.1 y ∈ endSet F ζ hζ U R P H buffer.τ c at hmem
      simp only [KPContActualCollarBuffer.zeroExtension, Set.indicator_of_mem hmem, hy]
    exact ((hφ.comp (localHeight_smooth γ)).contDiffAt).congr_of_eventuallyEq hf
  · have he := (zero_germ A buffer c φ hzero (Q (H := H) i x) hx).comp_tendsto
      (Q_cont i).continuousAt
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he
private theorem labeledA_smooth : ContDiff ℝ (⊤ : ℕ∞)
    (labeledA (placeEquiv F ζ hζ) : KPContCotangentActualOverlap.M F → S (F := F)) := by
  apply contDiff_pi.mpr
  intro k
  exact (contDiff_apply ℝ _ ((placeEquiv F ζ hζ).symm k)).comp
    (CotangentLogCoframe.A (KPContCotangentActualOverlap.d F)).contDiff
private theorem continuous_iff_quotient {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {q : X → Y} (hq : IsQuotientMap q)
    (f : Y → Z) : Continuous f ↔ Continuous (f ∘ q) := by
  refine ⟨fun h => h.comp hq.continuous, fun h => ?_⟩
  exact Continuous.mk fun s hs => by
    rw [← hq.isOpen_preimage]
    exact h.isOpen_preimage s hs
private theorem upstairs_continuous_descends (f : Base F ζ hζ U → ℝ)
    (hf : ∀ i, Continuous (fun x : S (F := F) => f (Q (H := H) i x))) : Continuous f := by
  obtain ⟨cover⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  refine continuous_of_cover_nhds (s := fun n => (cover.chart n).baseDomain) ?_ ?_
  · intro x
    have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨n, (cover.properties n).base_open.mem_nhds hn⟩
  · intro n
    let a := cover.chart n
    have hloc : Continuous (fun y : a.domain => f (a.toBase y)) :=
      (hf a.component).comp continuous_subtype_val
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_iff_quotient
      (every_shrunkChart_properties F ζ hζ U R P H a).quotient _).mpr hloc
end Helpers

theorem exists_smooth_zero_extension
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (A : ℝ) (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H A)
    (c : KPContActualCollarBuffer.CuspIndex F ζ hζ U R P H)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hzero : ∀ t, t ≤ A → φ t = 0) :
    ∃ η : RealSmoothCutoff F ζ hζ U R P H,
      η.val = KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buffer.τ c φ ∧
      Continuous η.val := by
  let val := KPContActualCollarBuffer.zeroExtension F ζ hζ U R P H buffer.τ c φ
  have hs := upstairs_smooth A buffer c φ hφ hzero
  refine ⟨⟨val, ?_⟩, rfl, upstairs_continuous_descends val (fun i => (hs i).continuous)⟩
  intro a
  refine ⟨fun x => val (KPContCotangentOverlapRationalBranches.q a x), ?_, fun _ => rfl⟩
  exact ((hs a.component).comp labeledA_smooth).contDiffOn

end DedekindZetaZeroFree.KPContActualRadialCutoff

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.TestCodifferential
section










noncomputable section
set_option maxHeartbeats 1200000
open scoped Classical NumberField ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContFriedrichsChartTestDifferential

open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

 def flatCLM : Space (KPCuspLogShape.dimension F * 3) →L[ℝ] KPArch.Space (KPCuspLogShape.dimension F) :=
  LinearMap.toContinuousLinearMap {
    toFun := coordinates F
    map_add' := by intro p q; funext i; apply Prod.ext <;> simp [coordinates, KPArchRealCoordinates.coordinates]; rfl
    map_smul' := by
      intro c p
      funext i
      apply Prod.ext <;> simp [coordinates, KPArchRealCoordinates.coordinates, Complex.real_smul]
      apply Complex.ext <;> simp }
private theorem flat_vector (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
    flatCLM F (EuclideanSpace.single (finProdFinEquiv (i,k)) 1) =
      KPContFlatCuspCasimirSpecialization.coordinateDirection (KPCuspLogShape.dimension F) i k := by
  funext j
  by_cases hj : j = i
  · subst j
    fin_cases k <;> simp [flatCLM, coordinates, KPArchRealCoordinates.coordinates,
      KPContFlatCuspCasimirSpecialization.coordinateDirection, Complex.ext_iff]
  · fin_cases k <;> simp [flatCLM, coordinates, KPArchRealCoordinates.coordinates,
      KPContFlatCuspCasimirSpecialization.coordinateDirection, hj, Complex.ext_iff]
private theorem flat_first (f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ)
    (hf : Differentiable ℝ f) (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    fderiv ℝ (f ∘ coordinates F) p (EuclideanSpace.single (finProdFinEquiv (i,k)) 1) =
      fderiv ℝ f (coordinates F p)
        (KPContFlatCuspCasimirSpecialization.coordinateDirection (KPCuspLogShape.dimension F) i k) := by
  have hh := ((hf _).hasFDerivAt.comp p (flatCLM F).hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ flatCLM F) p _ = _
  rw [hh, ContinuousLinearMap.comp_apply, flat_vector]
  rfl
private theorem diagonal_sum (p : Space (KPCuspLogShape.dimension F * 3))
    (i : Fin (KPCuspLogShape.dimension F * 3)) (v : Fin (KPCuspLogShape.dimension F * 3) → ℂ) :
    (∑ j, ((Matrix.diagonal (fun j =>
      let ik := finProdFinEquiv.symm j
      if ik.2 = 2 then 1 else Real.exp (2 * (coordinates F p ik.1).2)) :
      Matrix (Fin (KPCuspLogShape.dimension F * 3)) (Fin (KPCuspLogShape.dimension F * 3)) ℝ) i j : ℂ) * v j) =
      (KPContFlatCuspCasimirSpecialization.inverseMetricWeight (KPCuspLogShape.dimension F)
        (coordinates F p) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 : ℂ) * v i := by
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    congr 2
    unfold KPContFlatCuspCasimirSpecialization.inverseMetricWeight KPArch.height
    by_cases h : (finProdFinEquiv.symm i).2 = 2
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      rw [← Real.exp_nat_mul]
      norm_num
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne' _ hj]
    simp
  · intro h; exact (h (Finset.mem_univ i)).elim
private theorem divergence_flat {A : LocalBall (KPCuspLogShape.dimension F * 3)}
    {cρ Cρ κ Λ : ℝ} (D : KPContLocalEnergy.Coefficients A cρ Cρ κ Λ)
    (hρ : D.density = density F)
    (hg : D.matrix = fun p => Matrix.diagonal (fun j =>
      let ik := finProdFinEquiv.symm j
      if ik.2 = 2 then 1 else Real.exp (2 * (coordinates F p ik.1).2)))
    (f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    KPContLocalEnergy.divergenceOperator D (fun q => f (coordinates F q)) p =
      KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F) f (coordinates F p) := by
  change KPContLocalEnergy.divergenceOperator D (fun q => f (coordinates F q)) p =
    KPContFlatCuspCasimirSpecialization.Δloc _ f _
  unfold KPContLocalEnergy.divergenceOperator KPContFlatCuspCasimirSpecialization.Δloc
  rw [hρ]
  have hmatrix : ∀ y i, (∑ j, (D.matrix y i j : ℂ) * coordinateDerivativeList [j] (fun q => f (coordinates F q)) y) =
      (KPContFlatCuspCasimirSpecialization.inverseMetricWeight (KPCuspLogShape.dimension F)
        (coordinates F y) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 : ℂ) *
          coordinateDerivativeList [i] (fun q => f (coordinates F q)) y := by
    intro y i
    simp only [hg]
    exact diagonal_sum F y i _
  simp_rw [hmatrix]
  simp only [coordinateDerivativeList]
  rw [show density F p = KPArch.volumeDensity (KPCuspLogShape.dimension F) (coordinates F p) from rfl]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  simp_rw [show ∀ q i k, fderiv ℝ (fun q => f (coordinates F q)) q
      (EuclideanSpace.single (finProdFinEquiv (i,k)) 1) =
      fderiv ℝ f (coordinates F q)
        (KPContFlatCuspCasimirSpecialization.coordinateDirection (KPCuspLogShape.dimension F) i k)
      from fun q i k => flat_first F f (hf.differentiable (by simp)) i k q]
  simp only [smul_eq_mul, neg_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  have hm : (fun q => (density F q : ℂ) *
      (KPContFlatCuspCasimirSpecialization.inverseMetricWeight (KPCuspLogShape.dimension F)
        (coordinates F q) i k : ℂ) *
        fderiv ℝ f (coordinates F q) (KPContFlatCuspCasimirSpecialization.coordinateDirection (KPCuspLogShape.dimension F) i k)) =
      (fun y => ((KPArch.volumeDensity (KPCuspLogShape.dimension F) y *
        KPContFlatCuspCasimirSpecialization.inverseMetricWeight (KPCuspLogShape.dimension F) y i k : ℝ) : ℂ) *
        fderiv ℝ f y (KPContFlatCuspCasimirSpecialization.coordinateDirection (KPCuspLogShape.dimension F) i k)) ∘ coordinates F := by
    funext q; simp [density, coordinates, KPArchRealCoordinates.density, Function.comp_def, Complex.ofReal_mul, mul_assoc]
  rw [show (fun q => (density F q : ℂ) *
      ((KPContFlatCuspCasimirSpecialization.inverseMetricWeight (KPCuspLogShape.dimension F)
        (coordinates F q) i k : ℂ) *
        fderiv ℝ f (coordinates F q) (KPContFlatCuspCasimirSpecialization.coordinateDirection (KPCuspLogShape.dimension F) i k))) =
      (fun q => (density F q : ℂ) *
      (KPContFlatCuspCasimirSpecialization.inverseMetricWeight (KPCuspLogShape.dimension F)
        (coordinates F q) i k : ℂ) *
        fderiv ℝ f (coordinates F q) (KPContFlatCuspCasimirSpecialization.coordinateDirection (KPCuspLogShape.dimension F) i k)) by funext q; ring, hm]
  have hdf : Differentiable ℝ (fun y => fderiv ℝ f y
      (KPContFlatCuspCasimirSpecialization.coordinateDirection (KPCuspLogShape.dimension F) i k)) :=
    ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  exact flat_first F _ (by
    unfold KPContFlatCuspCasimirSpecialization.inverseMetricWeight KPArch.volumeDensity KPArch.height
    simp only [← Real.exp_neg]
    split_ifs <;> fun_prop) i k p

section ActualHelpers
open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContCotangentActualGenuineTwistIsotropy KPContCotangentOverlapRationalBranches
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
private theorem restriction_iota
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) :
    ∀ᵐ p ∂volume.restrict A.carrier,
      restriction F ζ hζ U R P H i x O m A hA (KPContActualSectorTestEmbeddings.iota f) p =
        (liftFrame F ζ hζ U (coordinates F p)
          (phaseCoefficient F ζ hζ U R P H
            (KPContActualSectorSmoothTestModules.scalarSections f) i m (coordinates F p)) : ℂ) := by
  let fB : BorelL2Scalars F ζ hζ U R :=
    ⟨KPContActualSectorSmoothTestModules.scalarCovered f,
      (KPContSectorLineL2Isometry.borel_iff F ζ hζ U R P H _).mp
        (fun i => ((Classical.choose_spec
          (KPContActualSectorSmoothTestModules.scalar_gluing f)).1.1 i).continuous.measurable),
      KPContActualSectorTestEmbeddings.scalar_memLp f⟩
  have hf : scalarEmbedding F ζ hζ U R P H fB = KPContActualSectorTestEmbeddings.iota f := by
    apply Subtype.ext
    exact scalarEmbedding_coe F ζ hζ U R P H fB
  have ha := restriction_representative F ζ hζ U R P H i x O m A hA _ fB hf
  have hS : KPContSectorScalarLineAlgebra.S F ζ hζ U R P H fB.val =
      KPContActualSectorSmoothTestModules.scalarSections f := by
    change KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
      (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H
        (KPContActualSectorSmoothTestModules.scalarSections f)) = _
    rw [scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply]
  change _ =ᵐ[_] (fun p => (liftFrame F ζ hζ U (coordinates F p)
    (phaseCoefficient F ζ hζ U R P H (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H fB.val)
      i m (coordinates F p)) : ℂ)) at ha
  filter_upwards [ha] with p hp
  rw [hS] at hp
  exact hp

private theorem coefficient_eq (s : Sections F ζ hζ U R P H)
    (a : ShrunkChart F ζ hζ U R P H) (x : omega a) :
    sectionFields s a x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
  simp [sectionFields, LiftedChart.coefficient,
    KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]
private theorem fields_sections (f : S_U F ζ hζ U R P H) :
    sectionFields (scalarSections f) = f.val :=
  (Classical.choose_spec (scalar_gluing f)).1.2.2
private theorem shrink_exists (i : Fin (H.atlas U).componentCount) (p : SymmetricSpace F) :
    ∃ C : ShrunkChart F ζ hζ U R P H, C.component = i ∧ C.center = p ∧ p ∈ C.domain := by
  let O := Classical.choice (orbifoldChart_exists F ζ hζ U R P H i p)
  letI : Finite (MulAction.stabilizer (Component F ζ hζ U R P H i) p) :=
    chart_stabilizer_finite F ζ hζ U R P H i p O
  letI := Fintype.ofFinite (MulAction.stabilizer (Component F ζ hζ U R P H i) p)
  obtain ⟨W,hWo,hpW,hWsub,hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) O.isOpen (Set.singleton_subset_iff.mpr O.center_mem)
  let V := ⋂ g : MulAction.stabilizer (Component F ζ hζ U R P H i) p,
    (fun x : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • x) ⁻¹' W
  have hopen : IsOpen V := isOpen_iInter_of_finite fun g =>
    hWo.preimage (KPCuspSiegel.continuous_action F g.val.val)
  have hsub : V ⊆ W := by
    intro x hx
    simpa using Set.mem_iInter.mp hx (1 : MulAction.stabilizer (Component F ζ hζ U R P H i) p)
  have hp : p ∈ V := by
    apply Set.mem_iInter.mpr; intro g
    change g.val • p ∈ W
    rw [MulAction.mem_stabilizer_iff.mp g.property]
    exact hpW (Set.mem_singleton p)
  refine ⟨⟨i,p,O,V,hopen,hWc.of_isClosed_subset isClosed_closure (closure_mono hsub),
    (closure_mono hsub).trans hWsub,?_⟩,rfl,rfl,hp⟩
  intro g
  ext x; constructor
  · rintro ⟨y,hy,rfl⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, ← mul_smul] using Set.mem_iInter.mp hy (h*g)
  · intro hx
    refine ⟨(g.val : KPCuspArithmetic.PGL2 F)⁻¹ • x,?_, smul_inv_smul _ _⟩
    apply Set.mem_iInter.mpr; intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul]
      using Set.mem_iInter.mp hx (h*g⁻¹)

private theorem section_laplacian
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (f : S_U F ζ hζ U R P H) (i : Fin (H.atlas U).componentCount) (y : SymmetricSpace F) :
    (scalarSections (δ_U (D_U f)) i).val y =
      KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
        (scalarSections f i).val y := by
  obtain ⟨a, ha, _, hy⟩ := shrink_exists F ζ hζ U R P H i y
  let q := labeledAInv (placeEquiv F ζ hζ) y
  have hq : labeledA (placeEquiv F ζ hζ) q = y := by
    funext k; simp [q, labeledA, labeledAInv]
  have hqy : q ∈ omega a := by change labeledA (placeEquiv F ζ hζ) q ∈ a.domain; rw [hq]; exact hy
  have hcoef (g : S_U F ζ hζ U R P H) : g.val a ⟨q,hqy⟩ = (scalarSections g i).val y := by
    rw [← fields_sections F ζ hζ U R P H g, coefficient_eq, hq, ha]
  rw [← hcoef (δ_U (D_U f))]
  rw [(kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H realization).laplacian_chart]
  have hs : ContDiff ℝ (⊤ : ℕ∞) (scalarSections f i).val :=
    (Classical.choose_spec (scalar_gluing f)).1.1 i
  have hb := KPContArchLaplacianCoordinateBridge.bridge_equiv (d F)
    (KPCuspLogShape.dimension F) (placeEquiv F ζ hζ) (scalarSections f i).val hs q
  change KPContActualSphericalFlatStage.localLaplacian _ (scalarSections f i).val
    (labeledA (placeEquiv F ζ hζ) q) =
    HyperbolicChart.laplacian _ (fun z => (scalarSections f i).val (labeledA (placeEquiv F ζ hζ) z)) q at hb
  rw [hq] at hb
  rw [hb]
  apply KPCuspCutoffGraphApproximation.laplacian_congr_nhds
  have hopen : IsOpen (omega a) := by
    apply a.domain_open.preimage
    unfold labeledA
    fun_prop
  filter_upwards [hopen.mem_nhds hqy] with z hz
  simp only [liftExtension, dite_eq_left hz]
  rw [← fields_sections F ζ hζ U R P H f, coefficient_eq, ha]

end ActualHelpers

theorem differential_on_tests
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    {cρ Cρ κ Λ : ℝ} (D : KPContLocalEnergy.Coefficients A cρ Cρ κ Λ)
    (hρ : D.density = density F)
    (hg : D.matrix = fun p => Matrix.diagonal (fun j =>
      let ik := finProdFinEquiv.symm j
      if ik.2 = 2 then 1 else Real.exp (2 * (coordinates F p ik.1).2)))
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) :
    ∀ᵐ p ∂volume.restrict A.carrier,
      restriction F ζ hζ U R P H i x O m A hA
        (KPContActualSectorTestEmbeddings.iota
          (KPContActualSectorTestDifferentialDescent.δ_U
            (KPContActualSectorTestDifferentialDescent.D_U f))) p =
      KPContLocalEnergy.divergenceOperator D
        (fun q => (liftFrame F ζ hζ U (coordinates F q)
          (phaseCoefficient F ζ hζ U R P H
            (KPContActualSectorSmoothTestModules.scalarSections f) i m
              (coordinates F q)) : ℂ)) p := by
  obtain ⟨ε, hε⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
  change phaseClass F ζ hζ U ε = m at hε
  subst m
  let c : ℂ := (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)
  have hframe (g : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) (q : Space (KPCuspLogShape.dimension F * 3)) :
      (liftFrame F ζ hζ U (coordinates F q)
        (phaseCoefficient F ζ hζ U R P H (KPContActualSectorSmoothTestModules.scalarSections g) i (phaseClass F ζ hζ U ε) (coordinates F q)) : ℂ) =
      (KPContActualSectorSmoothTestModules.scalarSections (c • g) i).val (coordinates F q) := by
    rw [show (liftFrame F ζ hζ U (coordinates F q)) = LinearIsometryEquiv.refl ℂ _ from rfl]
    change (phaseCoefficient F ζ hζ U R P H (KPContActualSectorSmoothTestModules.scalarSections g) i (phaseClass F ζ hζ U ε) (coordinates F q) : ℂ) = _
    rw [phaseCoefficient_class, map_smul]
    rfl
  have hfun : (fun q => (liftFrame F ζ hζ U (coordinates F q)
        (phaseCoefficient F ζ hζ U R P H (KPContActualSectorSmoothTestModules.scalarSections f) i (phaseClass F ζ hζ U ε) (coordinates F q)) : ℂ)) =
      (fun q => (KPContActualSectorSmoothTestModules.scalarSections (c • f) i).val (coordinates F q)) := funext (hframe f)
  rw [hfun]
  have hs : ContDiff ℝ (⊤ : ℕ∞) (KPContActualSectorSmoothTestModules.scalarSections (c • f) i).val :=
    (Classical.choose_spec (KPContActualSectorSmoothTestModules.scalar_gluing (c • f))).1.1 i
  filter_upwards [restriction_iota F ζ hζ U R P H i x O (phaseClass F ζ hζ U ε) A hA (KPContActualSectorTestDifferentialDescent.δ_U (KPContActualSectorTestDifferentialDescent.D_U f))] with p hp
  rw [hp, hframe, divergence_flat F D hρ hg _ hs]
  have heq := section_laplacian F ζ hζ U R P H μG hμG hR realization (c • f) i (coordinates F p)
  rw [map_smul, map_smul] at heq
  exact heq

end DedekindZetaZeroFree.KPContFriedrichsChartTestDifferential

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.WeakGradientCoordinates
section








noncomputable section
open scoped Classical NumberField ContDiff ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContFriedrichsWeakGradientCoordinates

open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContActualCotangentMeasurableFamilies KPContCotangentOverlapRationalBranches
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

 def permIsometry {n m : ℕ} (e : Fin n ≃ Fin m) : Space n ≃ₗᵢ[ℝ] Space m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

 def permBall {n m : ℕ} (e : Fin n ≃ Fin m) (B : LocalBall n) : LocalBall m :=
  ⟨by
    have h : n = m := by simpa using Fintype.card_congr e
    exact h ▸ B.dimension_pos,
   permIsometry e B.center, B.radius, B.radius_pos⟩

private theorem permBall_preimage {n m : ℕ} (e : Fin n ≃ Fin m) (B : LocalBall n) :
    permIsometry e ⁻¹' (permBall e B).carrier = B.carrier := by
  ext x
  change dist (permIsometry e x) (permIsometry e B.center) < B.radius ↔ _
  rw [(permIsometry e).dist_map]
  rfl

private theorem perm_preserving {n m : ℕ} (e : Fin n ≃ Fin m) (B : LocalBall n) :
    MeasurePreserving (permIsometry e) (volume.restrict B.carrier)
      (volume.restrict (permBall e B).carrier) := by
  have h := (permIsometry e).measurePreserving.restrict_preimage_emb
    (permIsometry e).toHomeomorph.measurableEmbedding (permBall e B).carrier
  rwa [permBall_preimage] at h

private theorem perm_single {n m : ℕ} (e : Fin n ≃ Fin m) (j : Fin n) :
    permIsometry e (EuclideanSpace.single j 1) = EuclideanSpace.single (e j) 1 := by
  ext k
  simp only [permIsometry, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Pi.single_apply, Equiv.symm_apply_eq]

 def permTest {n m : ℕ} (e : Fin n ≃ Fin m) (B : LocalBall n)
    (φ : TestFunction B.toOpens ℂ ⊤) : TestFunction (permBall e B).toOpens ℂ ⊤ :=
  ⟨fun x => φ ((permIsometry e).symm x),
    φ.contDiff.comp (permIsometry e).symm.contDiff,
    by
      exact φ.hasCompactSupport.comp_homeomorph (permIsometry e).symm.toHomeomorph,
    by
      have hs := tsupport_comp_eq_preimage (fun x => φ x) (permIsometry e).symm.toHomeomorph
      change tsupport (fun x => φ ((permIsometry e).symm x)) = _ at hs
      rw [hs]
      intro x hx
      have h := φ.tsupport_subset hx
      change dist x (permIsometry e B.center) < B.radius
      have he := (permIsometry e).dist_map ((permIsometry e).symm x) B.center
      rw [(permIsometry e).apply_symm_apply] at he
      rwa [he]⟩

private theorem permTest_deriv {n m : ℕ} (e : Fin n ≃ Fin m) (B : LocalBall n)
    (φ : TestFunction B.toOpens ℂ ⊤) (j : Fin n) (x : Space n) :
    coordinateDerivativeList [e j] (permTest e B φ) (permIsometry e x) =
      coordinateDerivativeList [j] φ x := by
  change fderiv ℝ (fun y => φ ((permIsometry e).symm y)) (permIsometry e x)
    (EuclideanSpace.single (e j) 1) = _
  have hc := fderiv_comp (permIsometry e x)
    (f := fun y => (permIsometry e).symm y) (g := fun y => φ y)
    ((φ.contDiff.differentiable (by simp)).differentiableAt)
    (permIsometry e).symm.differentiableAt
  change fderiv ℝ (fun y => φ ((permIsometry e).symm y)) (permIsometry e x) = _ at hc
  rw [hc]
  simp only [ContinuousLinearMap.comp_apply, (permIsometry e).symm_apply_apply]
  have hd : fderiv ℝ (fun y => (permIsometry e).symm y) (permIsometry e x) =
      (permIsometry e).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    (permIsometry e).symm.toContinuousLinearEquiv.toContinuousLinearMap.fderiv
  rw [hd]
  change fderiv ℝ (fun y => φ y) x ((permIsometry e).symm
    (EuclideanSpace.single (e j) 1)) = _
  have hs : (permIsometry e).symm (EuclideanSpace.single (e j) 1) =
      EuclideanSpace.single j 1 := by
    have h := perm_single e.symm (e j)
    simpa only [permIsometry, LinearIsometryEquiv.piLpCongrLeft_symm,
      Equiv.symm_apply_apply] using h
  rw [hs]
  rfl

private theorem first_dirs {n : ℕ} (j : Fin n) :
    (KPContLocalEnergy.firstIndex j).directions = [j] :=
  KPContLocalEnergy.SobolevEnergyEstimates.firstIndex_directions j

private theorem first_degree {n : ℕ} (j : Fin n) :
    (KPContLocalEnergy.firstIndex j).degree = 1 := by
  simp only [KPContLocalEnergy.firstIndex, MultiIndex.degree,
    apply_ite Fin.val, Fin.val_one, Fin.val_zero]
  simp

private theorem pull_weak_first {n m : ℕ} (e : Fin n ≃ Fin m) (B : LocalBall n)
    (h : IntegerSobolev (permBall e B) 1) (j : Fin n) :
    IsWeakDerivative B (KPContLocalEnergy.firstIndex j)
      (Lp.compMeasurePreserving (permIsometry e) (perm_preserving e B) (KPContLocalEnergy.value h))
      (Lp.compMeasurePreserving (permIsometry e) (perm_preserving e B)
        (KPContLocalEnergy.gradient h (e j))) := by
  intro φ
  have hw := h.weak_derivatives (KPContLocalEnergy.firstIndex (e j)) (permTest e B φ)
  change (∫ x in (permBall e B).carrier, KPContLocalEnergy.value h x *
    coordinateDerivative (KPContLocalEnergy.firstIndex (e j)) (permTest e B φ) x) =
    (-1 : ℂ) ^ _ * (∫ x in (permBall e B).carrier,
      KPContLocalEnergy.gradient h (e j) x * permTest e B φ x) at hw
  simp only [coordinateDerivative, first_dirs, first_degree] at hw ⊢
  have ht : ∀ x, permTest e B φ (permIsometry e x) = φ x := by
    intro x
    exact congrArg φ ((permIsometry e).symm_apply_apply x)
  rw [← (perm_preserving e B).integral_comp
    (permIsometry e).toHomeomorph.measurableEmbedding
    (fun x => KPContLocalEnergy.value h x * coordinateDerivativeList [e j] (permTest e B φ) x),
    ← (perm_preserving e B).integral_comp
    (permIsometry e).toHomeomorph.measurableEmbedding
    (fun x => KPContLocalEnergy.gradient h (e j) x * permTest e B φ x)] at hw
  simp only [permTest_deriv, ht] at hw
  calc
    _ = ∫ x in B.carrier, KPContLocalEnergy.value h (permIsometry e x) *
        coordinateDerivativeList [j] φ x := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving (KPContLocalEnergy.value h)
        (perm_preserving e B)] with x hx
      rw [hx]
      rfl
    _ = _ := hw
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving (KPContLocalEnergy.gradient h (e j))
        (perm_preserving e B)] with x hx
      rw [hx]
      rfl

private theorem ballLp_locallyIntegrable {n : ℕ} (B : LocalBall n) (u : BallL2 B) :
    LocallyIntegrableOn u B.carrier (volume.restrict B.carrier) := by
  apply (locallyIntegrableOn_iff (μ := volume.restrict B.carrier)
    (f := (fun x => u x)) (s := B.carrier) B.toOpens.isOpen.isLocallyClosed).2
  intro K hK hKc
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hKc.measure_ne_top
  change Integrable _ ((volume.restrict B.carrier).restrict K)
  rw [Measure.restrict_restrict hKc.measurableSet, Set.inter_eq_left.mpr hK]
  exact ((Lp.memLp u).mono_measure (Measure.restrict_mono hK le_rfl)).integrable (by norm_num)

private theorem weakDerivative_unique {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k)
    (u₁ u₂ d₁ d₂ : BallL2 B)
    (hu : u₁ =ᵐ[volume.restrict B.carrier] u₂)
    (h₁ : IsWeakDerivative B α u₁ d₁) (h₂ : IsWeakDerivative B α u₂ d₂) : d₁ = d₂ := by
  have hi₁ := ballLp_locallyIntegrable B d₁
  have hi₂ := ballLp_locallyIntegrable B d₂
  have hz : ∀ᵐ x ∂volume.restrict B.carrier, x ∈ B.carrier → d₁ x - d₂ x = 0 := by
    apply Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi₁.sub hi₂)
    intro φ hφ hφc hφs
    have hcast : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
    have hsupp : tsupport (fun x => (φ x : ℂ)) = tsupport φ := by
      unfold tsupport
      congr 1
      ext x
      simp
    let ψ : TestFunction B.toOpens ℂ ⊤ :=
      ⟨fun x => (φ x : ℂ), hcast, by change IsCompact _; rw [hsupp]; exact hφc,
        hsupp ▸ hφs⟩
    let ψR : TestFunction B.toOpens ℝ ⊤ := ⟨φ, hφ, hφc, hφs⟩
    have heq : (∫ x in B.carrier, d₁ x * ψ x) = ∫ x in B.carrier, d₂ x * ψ x := by
      apply mul_left_cancel₀ (pow_ne_zero α.degree (by norm_num : (-1 : ℂ) ≠ 0))
      rw [← h₁ ψ, ← h₂ ψ]
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
    have heq' : (∫ x in B.carrier, φ x • d₁ x) = ∫ x in B.carrier, φ x • d₂ x := by
      simpa only [show (fun x => ψ x) = (fun x => (φ x : ℂ)) from rfl,
        Complex.real_smul, mul_comm] using heq
    change (∫ x in B.carrier, ψR x • (d₁ x - d₂ x)) = 0
    simp only [smul_sub]
    rw [integral_sub (ψR.integrable_smul hi₁) (ψR.integrable_smul hi₂)]
    change (∫ x in B.carrier, φ x • d₁ x) - (∫ x in B.carrier, φ x • d₂ x) = 0
    rw [heq', sub_self]
  apply Lp.ext
  filter_upwards [hz, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxB
  exact sub_eq_zero.mp (hx hxB)

open KPContActualSectorFormWeakLocalization KPContActualCotangentChartRestriction
open KPContActualSectorChartEquivariantInputs
open KPContCotangentActualOverlap

 def coordinateIndex : Fin (KPCuspLogShape.dimension F * 3) ≃ Fin (3 * d F) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (placeEquiv F ζ hζ).symm (Equiv.refl (Fin 3))).trans coefficientIndex)

private theorem coordinateIndex_inverse (ik : Fin (d F) × Fin 3) :
    (coordinateIndex (F := F) (ζ := ζ) (hζ := hζ)).symm (coefficientIndex ik) =
      finProdFinEquiv ((placeEquiv F ζ hζ) ik.1, ik.2) := by
  change finProdFinEquiv
    ((Equiv.prodCongr (placeEquiv F ζ hζ).symm (Equiv.refl (Fin 3))).symm
      (coefficientIndex.symm (coefficientIndex ik))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem coordinate_compat (p : Space (KPCuspLogShape.dimension F * 3)) :
    (baseReindex (F := F)).symm
      (permIsometry (coordinateIndex (F := F) (ζ := ζ) (hζ := hζ)) p) =
      labeledAInv (placeEquiv F ζ hζ) (coordinates F p) := by
  apply PiLp.ext
  intro ik
  have hleft : ((baseReindex (F := F)).symm
      (permIsometry (coordinateIndex (F := F) (ζ := ζ) (hζ := hζ)) p)) ik =
        p (finProdFinEquiv ((placeEquiv F ζ hζ) ik.1, ik.2)) := by
    simp only [baseReindex, LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply, permIsometry]
    change p ((coordinateIndex (F := F) (ζ := ζ) (hζ := hζ)).symm
      (coefficientIndex ik)) = _
    rw [coordinateIndex_inverse]
  rw [hleft]
  obtain ⟨i,k⟩ := ik
  fin_cases k <;> simp [labeledAInv, coordinates, KPArchRealCoordinates.coordinates,
    CotangentLogCoframe.A]

private theorem labeled_inverse (x : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) x) = x := by
  funext k
  simp [labeledAInv, labeledA]

private theorem coord_ball_inside (a : ShrunkChart F ζ hζ U R P H)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : coordinates F '' KPContLocalCubeEmbedding.closedCarrier A ⊆ a.domain) :
    InteriorBall a (permBall (coordinateIndex (F := F) (ζ := ζ) (hζ := hζ)) A) := by
  let e := coordinateIndex (F := F) (ζ := ζ) (hζ := hζ)
  constructor
  · change IsCompact (closure (Metric.ball (permIsometry e A.center) A.radius))
    rw [closure_ball _ (ne_of_gt A.radius_pos)]
    exact isCompact_closedBall _ _
  · intro x hx
    let p := (permIsometry e).symm x
    have hp : p ∈ KPContLocalCubeEmbedding.closedCarrier A := by
      change x ∈ closure (Metric.ball (permIsometry e A.center) A.radius) at hx
      rw [closure_ball _ (ne_of_gt A.radius_pos)] at hx
      change dist p A.center ≤ A.radius
      have he := (permIsometry e).dist_map p A.center
      change dist ((permIsometry e) ((permIsometry e).symm x)) _ = _ at he
      rw [(permIsometry e).apply_symm_apply] at he
      rwa [← he]
    have hcoord := coordinate_compat (F := F) (ζ := ζ) (hζ := hζ) p
    change (baseReindex (F := F)).symm ((permIsometry e) ((permIsometry e).symm x)) = _ at hcoord
    rw [(permIsometry e).apply_symm_apply] at hcoord
    change labeledA (placeEquiv F ζ hζ) ((baseReindex (F := F)).symm x) ∈ a.domain
    rw [hcoord, labeled_inverse]
    exact hA ⟨p, hp, rfl⟩

private theorem sectionFields_apply (s : Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H)) (x : omega a) :
    sectionFields s a x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
  have hcoe : (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).coefficient s x.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ
          ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).splitting x.val) : ℂ) *
        (s a.component).val
          ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).kind.representative •
            labeledA (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).places x.val) :=
    rfl
  rw [sectionFields, hcoe]
  simp [KPContCotangentActualGenuineTwistIsotropy.isotropyChart, ChartKind.representative]

theorem coordinate_weak_gradient_decode (s : BorelL2Sections F ζ hζ U R P H)
    (W : Family (U := U) (H := H))
    (hsW : KPContActualSectorFormWeakLocalization.WeakChartData s W)
    (a : ShrunkChart F ζ hζ U R P H)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : coordinates F '' KPContLocalCubeEmbedding.closedCarrier A ⊆ a.domain)
    (ε : rootsOfUnity 3 F) (ξ : IntegerSobolev A 1)
    (hξ : (fun p => KPContLocalEnergy.value ξ p) =ᵐ[volume.restrict A.carrier]
      (fun p => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        (s.val a.component).val (coordinates F p))) :
    ∀ j : Fin (KPCuspLogShape.dimension F * 3),
      (fun p => KPContLocalEnergy.gradient ξ j p) =ᵐ[volume.restrict A.carrier]
      (fun p =>
        let ik := finProdFinEquiv.symm j
        let q := labeledAInv (placeEquiv F ζ hζ) (coordinates F p)
        let k := (placeEquiv F ζ hζ).symm ik.1
        let v := liftExtension a (coefficient W a) q
        (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
          ![(Real.exp (-q (k, 2)) : ℂ) * v (k, 1),
            (Real.exp (-q (k, 2)) : ℂ) * v (k, 2), v (k, 0)] ik.2) := by
  let e := coordinateIndex (F := F) (ζ := ζ) (hζ := hζ)
  let B := permBall e A
  have hB : InteriorBall a B := coord_ball_inside a A hA
  obtain ⟨h, h0, hgrad⟩ := hsW a B hB ε
  have hmp := perm_preserving e A
  have h0pull := hmp.quasiMeasurePreserving.ae_eq_comp h0
  have hu : (Lp.compMeasurePreserving (permIsometry e) hmp (KPContLocalEnergy.value h) : BallL2 A)
      =ᵐ[volume.restrict A.carrier]
        (fun p => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
          (s.val a.component).val (coordinates F p)) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (KPContLocalEnergy.value h) hmp,
      h0pull, ae_restrict_mem A.toOpens.isOpen.measurableSet] with p hp hrep hpA
    rw [hp]
    change KPContLocalEnergy.value h (permIsometry e p) = _
    change KPContLocalEnergy.value h (permIsometry e p) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * scalarCoordinate s a (permIsometry e p) at hrep
    rw [hrep]
    congr 1
    have hdom : coordinates F p ∈ a.domain :=
      hA ⟨p, Metric.ball_subset_closedBall hpA, rfl⟩
    have hq : labeledAInv (placeEquiv F ζ hζ) (coordinates F p) ∈ omega a := by
      change labeledA (placeEquiv F ζ hζ) _ ∈ a.domain
      rwa [labeled_inverse]
    simp only [scalarCoordinate]
    rw [show (baseReindex (F := F)).symm (permIsometry e p) =
      labeledAInv (placeEquiv F ζ hζ) (coordinates F p) from coordinate_compat p]
    rw [liftExtension, dite_eq_left hq, sectionFields_apply, labeled_inverse]
  intro j
  have hj : ((KPContLocalEnergy.firstIndex (e j)).val (e j)).val = 1 := by
    simp [KPContLocalEnergy.firstIndex]
  have hg := hgrad (KPContLocalEnergy.firstIndex (e j)) (e j) hj
  have hgpull := hmp.quasiMeasurePreserving.ae_eq_comp hg
  have heq := weakDerivative_unique A (KPContLocalEnergy.firstIndex j)
    (KPContLocalEnergy.value ξ)
    (Lp.compMeasurePreserving (permIsometry e) hmp (KPContLocalEnergy.value h))
    (KPContLocalEnergy.gradient ξ j)
    (Lp.compMeasurePreserving (permIsometry e) hmp (KPContLocalEnergy.gradient h (e j)))
    (hξ.trans hu.symm) (ξ.weak_derivatives _) (pull_weak_first e A h j)
  have hidx : coefficientIndex.symm (e j) =
      ((placeEquiv F ζ hζ).symm (finProdFinEquiv.symm j).1,
        (finProdFinEquiv.symm j).2) := by
    change coefficientIndex.symm (coefficientIndex _) = _
    rw [Equiv.symm_apply_apply]
    rfl
  filter_upwards [Lp.coeFn_compMeasurePreserving (KPContLocalEnergy.gradient h (e j)) hmp,
    hgpull] with p hp hgp
  rw [heq, hp]
  change KPContLocalEnergy.gradient h (e j) (permIsometry e p) = _ at hgp
  simp only [Function.comp_apply] at hgp ⊢
  rw [hgp]
  simp only [covariantCoordinate, hidx]
  rw [show (baseReindex (F := F)).symm (permIsometry e p) =
    labeledAInv (placeEquiv F ζ hζ) (coordinates F p) from coordinate_compat p]

end DedekindZetaZeroFree.KPContFriedrichsWeakGradientCoordinates

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.CompactTestIdentities
section







section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
open Filter

namespace DedekindZetaZeroFree.KPCompactGreen
open KPMeanZeroWeightedEnergy

private theorem arch_real (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]
private theorem smooth_arch (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff.prodMk
       (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff
 def heightCLM (d : ℕ) : HyperbolicChart.Space d →L[ℝ] ℝ :=
  (d : ℝ)⁻¹ • ∑ i : Fin d, EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))
private theorem height_eq (d : ℕ) (x : HyperbolicChart.Space d) :
    KPCuspLogShape.meanHeight d (arch d x) = heightCLM d x := by
  simp [KPCuspLogShape.meanHeight, arch, heightCLM, Finset.sum_apply, div_eq_mul_inv, mul_comm]
private theorem height_vector (d : ℕ) (i : Fin d) (k : Fin 3) :
    heightCLM d (HyperbolicChart.coordinateVector d i k) =
      if k = 2 then (d : ℝ)⁻¹ else 0 := by
  by_cases hk : k = 2
  · subst k
    simp [heightCLM, HyperbolicChart.coordinateVector, Finset.sum_apply]
  · simp [heightCLM, HyperbolicChart.coordinateVector, Finset.sum_apply, hk, Ne.symm hk]
private theorem radial_derivative (d : ℕ) (η : ℝ → ℝ) (hη : Differentiable ℝ η)
    (x : HyperbolicChart.Space d) (i : Fin d) (k : Fin 3) :
    HyperbolicChart.coordinateDerivative d i k
      (fun q => (η (heightCLM d q) : ℂ)) x =
      ((deriv η (heightCLM d x) * (if k = 2 then (d : ℝ)⁻¹ else 0) : ℝ) : ℂ) := by
  have hh := Complex.ofRealCLM.hasFDerivAt.comp x
    ((hη (heightCLM d x)).hasDerivAt.comp_hasFDerivAt x (heightCLM d).hasFDerivAt)
  simpa [HyperbolicChart.coordinateDerivative, height_vector, ContinuousLinearMap.smul_apply,
    Function.comp_def, ← Complex.ofReal_mul]
    using congrArg (fun A : HyperbolicChart.Space d →L[ℝ] ℂ =>
      A (HyperbolicChart.coordinateVector d i k)) hh.fderiv
private theorem differential_mul_radial (d : ℕ) (η : ℝ → ℝ) (hη : Differentiable ℝ η)
    (f : HyperbolicChart.Space d → ℂ) (x : HyperbolicChart.Space d)
    (hf : DifferentiableAt ℝ f x) (i : Fin d) (k : Fin 3) :
    HyperbolicChart.differential d (fun q => (η (heightCLM d q) : ℂ) * f q) x i k =
      (η (heightCLM d x) : ℂ) * HyperbolicChart.differential d f x i k +
        (if k = 0 then ((deriv η (heightCLM d x) * (d : ℝ)⁻¹ : ℝ) : ℂ) * f x else 0) := by
  have hr : DifferentiableAt ℝ (fun q => (η (heightCLM d q) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x ((hη _).comp x (heightCLM d).differentiableAt)
  have hm (j : Fin 3) : HyperbolicChart.coordinateDerivative d i j
      (fun q => (η (heightCLM d q) : ℂ) * f q) x =
      (η (heightCLM d x) : ℂ) * HyperbolicChart.coordinateDerivative d i j f x +
      f x * HyperbolicChart.coordinateDerivative d i j (fun q => (η (heightCLM d q) : ℂ)) x := by
    simpa [HyperbolicChart.coordinateDerivative, Pi.mul_def] using
      congrArg (fun A : HyperbolicChart.Space d →L[ℝ] ℂ =>
        A (HyperbolicChart.coordinateVector d i j)) (hr.hasFDerivAt.mul hf.hasFDerivAt).fderiv
  fin_cases k <;> simp [HyperbolicChart.differential, hm, radial_derivative d η hη] <;> ring
private theorem ims_scalar (a b : ℝ) (u z : ℂ) :
    ‖(a : ℂ) * u + (b : ℂ) * z‖ ^ 2 =
      (star (((a^2 : ℝ) : ℂ) * u + ((2*a*b : ℝ) : ℂ) * z) * u).re +
        b^2 * ‖z‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring
private theorem ims_upstairs (d : ℕ) (hd : 0 < d) (η : ℝ → ℝ)
    (hη : Differentiable ℝ η) (f : HyperbolicChart.Space d → ℂ)
    (x : HyperbolicChart.Space d) (hf : DifferentiableAt ℝ f x) :
    (∑ i, ∑ k, ‖HyperbolicChart.differential d
      (fun q => (η (heightCLM d q) : ℂ) * f q) x i k‖^2) =
    (HyperbolicChart.pairing d
      (HyperbolicChart.differential d (fun q => ((η (heightCLM d q)^2 : ℝ) : ℂ) * f q) x)
      (HyperbolicChart.differential d f x)).re +
    (d : ℝ)⁻¹ * (deriv η (heightCLM d x)^2 * ‖f x‖^2) := by
  have hη2 : Differentiable ℝ (fun t => η t ^ 2) := hη.pow 2
  have hd2 (t : ℝ) : deriv (fun t => η t ^ 2) t = 2 * η t * deriv η t := by
    convert ((hη t).hasDerivAt.pow 2).deriv using 1 <;> simp [pow_succ, pow_zero, mul_assoc]
  have hi (i : Fin d) :
      (∑ k, ‖HyperbolicChart.differential d
        (fun q => (η (heightCLM d q) : ℂ) * f q) x i k‖^2) =
      (∑ k, (star (HyperbolicChart.differential d
        (fun q => ((η (heightCLM d q)^2 : ℝ) : ℂ) * f q) x i k) *
        HyperbolicChart.differential d f x i k).re) +
      (deriv η (heightCLM d x) * (d : ℝ)⁻¹)^2 * ‖f x‖^2 := by
    simp only [Fin.sum_univ_three, differential_mul_radial d η hη f x hf,
      differential_mul_radial d (fun t => η t^2) hη2 f x hf, hd2]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero]
    have h0 := ims_scalar (η (heightCLM d x))
      (deriv η (heightCLM d x) * (d : ℝ)⁻¹) (HyperbolicChart.differential d f x i 0) (f x)
    have h1 := ims_scalar (η (heightCLM d x)) 0 (HyperbolicChart.differential d f x i 1) (f x)
    have h2 := ims_scalar (η (heightCLM d x)) 0 (HyperbolicChart.differential d f x i 2) (f x)
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)] at h1 h2
    rw [h1, h2]
    have he : 2 * η (heightCLM d x) * deriv η (heightCLM d x) * (d : ℝ)⁻¹ =
        2 * η (heightCLM d x) * (deriv η (heightCLM d x) * (d : ℝ)⁻¹) := by ring
    rw [he, h0]
    ring
  unfold HyperbolicChart.pairing
  simp only [Complex.re_sum]
  simp_rw [hi]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  congr 1
  field_simp
private theorem continuous_height (d : ℕ) : Continuous (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  exact (continuous_finsetSum _ (fun i _ => (continuous_apply i).snd)).div_const _
private theorem cutoff_zero (d : ℕ) (η : ℝ → ℝ) (f : HyperbolicChart.Space d → ℂ)
    (x : HyperbolicChart.Space d) (hx : heightCLM d x ∉ tsupport η) :
    HyperbolicChart.differential d (fun q => (η (heightCLM d q) : ℂ) * f q) x = 0 := by
  have hz : (fun q => (η (heightCLM d q) : ℂ) * f q) =ᶠ[nhds x] 0 := by
    have hh := ((notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
      (heightCLM d).continuous.continuousAt)
    filter_upwards [hh] with q hq
    change η (heightCLM d q) = 0 at hq
    simp [hq]
  have hd := hz.fderiv_eq (𝕜 := ℝ)
  have hd0 : fderiv ℝ (0 : HyperbolicChart.Space d → ℂ) x = 0 :=
    congrFun fderiv_zero x
  rw [hd0] at hd
  funext i k
  fin_cases k <;> simp [HyperbolicChart.differential, HyperbolicChart.coordinateDerivative, hd]

theorem mean_height_cutoff_ims
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ}
    (hd : 0 < KPCuspLogShape.dimension F)
    {T : ℝ} (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) (p : KPCuspCharts.Coordinates F) :
    cutoffGradientSq v η p = weightedGreenDensity v η p +
      (KPCuspLogShape.dimension F : ℝ)⁻¹ *
        (deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) := by
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F p)
  have hx : arch d x = KPCuspCharts.toArch F p := arch_real d _
  have ht : heightCLM d x = p.2 := by
    rw [← height_eq, hx, KPCuspCharts.toArch_meanHeight F hd]
  have hu : cutoffUpstairs v η = fun q => (η (heightCLM d q) : ℂ) * (v.val ∘ arch d) q := by
    funext q
    simp [cutoffUpstairs, height_eq, d]
  have hu2 : cutoffUpstairs v (fun t => η t^2) =
      fun q => ((η (heightCLM d q)^2 : ℝ) : ℂ) * (v.val ∘ arch d) q := by
    funext q
    simp [cutoffUpstairs, height_eq, d]
  by_cases hp : p.2 ∈ tsupport η
  · have htx : T < KPCuspLogShape.meanHeight d (arch d x) := by
      rw [hx, KPCuspCharts.toArch_meanHeight F hd]
      exact hη.2.2 hp
    have hopen : IsOpen {z : KPArch.Space d | T < KPCuspLogShape.meanHeight d z} :=
      isOpen_lt continuous_const (continuous_height d)
    have hv : DifferentiableAt ℝ v.val (arch d x) :=
      (v.smooth.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds htx)
    have hf : DifferentiableAt ℝ (v.val ∘ arch d) x :=
      hv.comp x ((smooth_arch d).differentiable (by simp) x)
    have hi := ims_upstairs d hd η (hη.1.differentiable (by simp)) (v.val ∘ arch d) x hf
    simpa only [cutoffGradientSq, weightedGreenDensity, hu, hu2, ht,
      Representative.scalar, Function.comp_apply, hx] using hi
  · have hnx : heightCLM d x ∉ tsupport η := by simpa only [ht] using hp
    have hnx2 : heightCLM d x ∉ tsupport (fun t => η t^2) := by
      intro hh
      exact hnx ((tsupport_comp_subset (f := η) (g := fun t : ℝ => t^2) (by simp)) hh)
    have hz := cutoff_zero d η (v.val ∘ arch d) x hnx
    have hz2 := cutoff_zero d (fun t => η t^2) (v.val ∘ arch d) x hnx2
    simp only [cutoffGradientSq, weightedGreenDensity, hu, hu2]
    change (∑ i, ∑ k, ‖HyperbolicChart.differential d
      (fun q => (η (heightCLM d q) : ℂ) * (v.val ∘ arch d) q) x i k‖ ^ 2) = _
    rw [hz, hz2]
    simp [HyperbolicChart.pairing, deriv_of_notMem_tsupport hp]

end DedekindZetaZeroFree.KPCompactGreen

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPCompactGreen
open KPMeanZeroWeightedEnergy

private theorem arch_real_for_compactEnergy (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  funext i
  apply Prod.ext
  · apply Complex.ext <;> simp [arch, real]
  · simp [arch, real]
private theorem contDiff_arch_for_compactEnergy (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff (n := (⊤ : ℕ∞))
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff (n := (⊤ : ℕ∞))
    have hh := (Complex.ofRealCLM.contDiff.comp h0).add
      ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const (g := fun _ => Complex.I))
    convert hh using 1
    funext x
    apply Complex.ext <;> simp [arch, PiLp.proj_apply]
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff
private theorem smooth_mean (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  exact (contDiff_snd.comp (contDiff_apply ℝ _ i))
private theorem mean_deriv (d : ℕ) (x : HyperbolicChart.Space d) :
    HasFDerivAt (fun q : HyperbolicChart.Space d => KPCuspLogShape.meanHeight d (arch d q))
      ((d : ℝ)⁻¹ • ∑ i : Fin d, EuclideanSpace.proj (𝕜 := ℝ) (i,(2 : Fin 3))) x := by
  have hs : HasFDerivAt (fun q : HyperbolicChart.Space d => ∑ i : Fin d, q (i,2))
      (∑ i : Fin d, EuclideanSpace.proj (𝕜 := ℝ) (i,(2 : Fin 3))) x := by
    apply HasFDerivAt.fun_sum
    intro j hj
    exact (EuclideanSpace.proj (𝕜 := ℝ) (j,(2 : Fin 3))).hasFDerivAt
  simpa [KPCuspLogShape.meanHeight, arch, div_eq_mul_inv, mul_comm] using hs.const_mul (d : ℝ)⁻¹
private theorem cutoff_deriv (d : ℕ) (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (x : HyperbolicChart.Space d) (i : Fin d) (k : Fin 3) :
    HyperbolicChart.coordinateDerivative d i k
      (fun q => (η (KPCuspLogShape.meanHeight d (arch d q)) : ℂ)) x =
        if k = 2 then (deriv η (KPCuspLogShape.meanHeight d (arch d x)) / d : ℝ) else 0 := by
  have hh := Complex.ofRealCLM.hasFDerivAt.comp x
    (((hη.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x (mean_deriv d x))
  have he := congrArg (fun A : HyperbolicChart.Space d →L[ℝ] ℂ =>
    A (HyperbolicChart.coordinateVector d i k)) hh.fderiv
  by_cases hk : k = 2
  · subst k
    simpa [HyperbolicChart.coordinateDerivative, HyperbolicChart.coordinateVector,
      PiLp.proj_apply, Function.comp_def, Finset.sum_apply, Finset.sum_ite,
      div_eq_mul_inv, mul_comm] using he
  · simpa [HyperbolicChart.coordinateDerivative, HyperbolicChart.coordinateVector,
      PiLp.proj_apply, Function.comp_def, Finset.sum_apply, Finset.sum_ite,
      hk, Ne.symm hk] using he
private theorem differential_mul_cutoff (d : ℕ) (η : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (f : HyperbolicChart.Space d → ℂ)
    (x : HyperbolicChart.Space d) (hf : DifferentiableAt ℝ f x) (i : Fin d) (k : Fin 3) :
    HyperbolicChart.differential d (fun q => (η (KPCuspLogShape.meanHeight d (arch d q)) : ℂ) * f q) x i k =
      (η (KPCuspLogShape.meanHeight d (arch d x)) : ℂ) * HyperbolicChart.differential d f x i k +
      if k = 0 then (deriv η (KPCuspLogShape.meanHeight d (arch d x)) / d : ℝ) * f x else 0 := by
  have ha : DifferentiableAt ℝ (fun q : HyperbolicChart.Space d =>
      (η (KPCuspLogShape.meanHeight d (arch d q)) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      ((hη.differentiable (by simp) _).comp x (mean_deriv d x).differentiableAt)
  have hm (j : Fin 3) : HyperbolicChart.coordinateDerivative d i j
      (fun q => (η (KPCuspLogShape.meanHeight d (arch d q)) : ℂ) * f q) x =
        (η (KPCuspLogShape.meanHeight d (arch d x)) : ℂ) * HyperbolicChart.coordinateDerivative d i j f x +
        f x * (if j = 2 then (deriv η (KPCuspLogShape.meanHeight d (arch d x)) / d : ℝ) else 0) := by
    have he := congrArg (fun A : HyperbolicChart.Space d →L[ℝ] ℂ => A (HyperbolicChart.coordinateVector d i j))
        (ha.hasFDerivAt.mul hf.hasFDerivAt).fderiv
    change HyperbolicChart.coordinateDerivative d i j _ x =
      (η (KPCuspLogShape.meanHeight d (arch d x)) : ℂ) * HyperbolicChart.coordinateDerivative d i j f x +
        f x * HyperbolicChart.coordinateDerivative d i j _ x at he
    rw [cutoff_deriv d η hη x i j] at he
    exact he
  fin_cases k
  · simpa [HyperbolicChart.differential, mul_comm] using hm 2
  · simp [HyperbolicChart.differential, hm, mul_left_comm]
  · simp [HyperbolicChart.differential, hm, mul_left_comm]
private theorem norm_reverse (a b : ℂ) : ‖a‖ ^ 2 ≤ 2 * ‖a+b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hh := parallelogram_law_with_norm ℂ (a+b) b
  have hn := sq_nonneg ‖a+b+b‖
  have he : a + b - b = a := by ring
  rw [he] at hh
  nlinarith
private theorem norm_real_mul_sq (a : ℝ) (b : ℂ) : ‖(a : ℂ) * b‖ ^ 2 = a ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem mean_height_reverse_cutoff_bound
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ}
    (hd : 0 < KPCuspLogShape.dimension F)
    {T : ℝ} (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) (p : KPCuspCharts.Coordinates F) :
    η p.2 ^ 2 * v.gradientSq p ≤
      2 * cutoffGradientSq v η p +
        2 * (KPCuspLogShape.dimension F : ℝ)⁻¹ *
          (deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) := by
  by_cases hz : η p.2 = 0
  · simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_mul]
    apply add_nonneg
    · apply mul_nonneg (by norm_num)
      exact Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun k hk => sq_nonneg _))
    · positivity
  let d := KPCuspLogShape.dimension F
  let x := real d (KPCuspCharts.toArch F p)
  have hx : arch d x = KPCuspCharts.toArch F p := arch_real_for_compactEnergy _ _
  have ht : KPCuspLogShape.meanHeight d (arch d x) = p.2 := by
    rw [hx]; exact KPCuspCharts.toArch_meanHeight F hd p
  have hp : p.2 ∈ Set.Ioi T := hη.2.2 (subset_tsupport η (by exact hz))
  have hs : {z : KPArch.Space d | T < KPCuspLogShape.meanHeight d z} ∈
      nhds (arch d x) :=
    (isOpen_lt continuous_const (smooth_mean d).continuous).mem_nhds (by simpa [ht] using hp)
  have hv : DifferentiableAt ℝ (v.val ∘ arch d) x :=
    ((v.smooth.differentiableOn (by simp)).differentiableAt hs).comp x
      ((contDiff_arch_for_compactEnergy d).differentiable (by simp) x)
  have hprod (i : Fin d) (k : Fin 3) := differential_mul_cutoff d η hη.1 (v.val ∘ arch d) x hv i k
  simp only [ht, Function.comp_apply] at hprod
  simp only [hx] at hprod
  let w := HyperbolicChart.differential d (v.val ∘ arch d) x
  let c := HyperbolicChart.differential d (cutoffUpstairs v η) x
  have hi (i : Fin d) (k : Fin 3) :
      η p.2 ^ 2 * ‖w i k‖ ^ 2 ≤ 2 * ‖c i k‖ ^ 2 +
        2 * (if k = 0 then (deriv η p.2 / d) ^ 2 * ‖v.scalar p‖ ^ 2 else 0) := by
    have hn := norm_reverse ((η p.2 : ℂ) * w i k)
      (if k = 0 then (deriv η p.2 / d : ℝ) * v.scalar p else 0)
    have he : c i k = (η p.2 : ℂ) * w i k +
        if k = 0 then (deriv η p.2 / d : ℝ) * v.scalar p else 0 := by
      exact hprod i k
    rw [← he, norm_real_mul_sq] at hn
    by_cases hk : k = 0
    · simp only [hk, if_true] at hn ⊢
      rw [norm_real_mul_sq] at hn
      exact hn
    · simpa only [hk, if_false, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hn
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hi i k))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have herr : (∑ i : Fin d, ∑ k : Fin 3,
      if k = 0 then (deriv η p.2 / d) ^ 2 * ‖v.scalar p‖ ^ 2 else 0) =
      (d : ℝ)⁻¹ * (deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    <;> ring
  rw [herr] at hsum
  simpa only [Representative.gradientSq, cutoffGradientSq, d, x, w, c, mul_assoc] using hsum

end DedekindZetaZeroFree.KPCompactGreen

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy

theorem compact_green_specialization
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ}
    (G : KPCuspCharts.ChartOutput F hF S D)
    {T : ℝ} (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : CompactRadialTest T η) :
    (Integrable (fun p => η p.2 ^ 2 * v.gradientSq p) (chartMeasure G) ∧
      Integrable (fun p => deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) (chartMeasure G) ∧
      Integrable (fun p => Real.exp (2 * p.2) * η p.2 ^ 2 * ‖v.scalar p‖ ^ 2)
        (chartMeasure G) ∧
      Integrable (fun p => η p.2 ^ 2 *
        (star (v.scalar p) * v.laplacian p).re) (chartMeasure G)) ∧
    (∃ q : ℝ, 0 ≤ q ∧
      q = (∫ p, η p.2 ^ 2 * (star (v.scalar p) * v.laplacian p).re ∂chartMeasure G) +
        (KPCuspLogShape.dimension F : ℝ)⁻¹ *
          (∫ p, deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂chartMeasure G) ∧
      (∫ p, η p.2 ^ 2 * v.gradientSq p ∂chartMeasure G) ≤
        2 * q + 2 * (KPCuspLogShape.dimension F : ℝ)⁻¹ *
          (∫ p, deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂chartMeasure G)) := by
  have hi := KPCompactGreen.compact_radial_densities_integrable G v η hη
  rcases hi with ⟨hgrad, herror, hpotential, hlap, hcutoff, hpair⟩
  refine ⟨⟨hgrad, herror, hpotential, hlap⟩, ?_⟩
  refine ⟨∫ p, KPCompactGreen.cutoffGradientSq v η p ∂chartMeasure G, ?_, ?_, ?_⟩
  · apply integral_nonneg
    intro p
    unfold KPCompactGreen.cutoffGradientSq
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
  · calc
      (∫ p, KPCompactGreen.cutoffGradientSq v η p ∂chartMeasure G) =
          ∫ p, KPCompactGreen.weightedGreenDensity v η p +
            (KPCuspLogShape.dimension F : ℝ)⁻¹ *
              (deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) ∂chartMeasure G := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall
          (KPCompactGreen.mean_height_cutoff_ims G.positive_dimension v η hη)
      _ = (∫ p, KPCompactGreen.weightedGreenDensity v η p ∂chartMeasure G) +
          (KPCuspLogShape.dimension F : ℝ)⁻¹ *
            (∫ p, deriv η p.2 ^ 2 * ‖v.scalar p‖ ^ 2 ∂chartMeasure G) := by
        rw [integral_add hpair (herror.const_mul _), integral_const_mul]
      _ = _ := by
        rw [KPCompactGreen.compact_radial_green_descent G v η hη]
  · have hbound := integral_mono hgrad
        ((hcutoff.const_mul 2).add
          (herror.const_mul (2 * (KPCuspLogShape.dimension F : ℝ)⁻¹)))
        (KPCompactGreen.mean_height_reverse_cutoff_bound G.positive_dimension v η hη)
    simpa only [Pi.add_apply, integral_add (hcutoff.const_mul 2)
      (herror.const_mul (2 * (KPCuspLogShape.dimension F : ℝ)⁻¹)),
      integral_const_mul] using hbound

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy

theorem kernel_torus_haar_specialization
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V) :
    ∃ μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ),
      μ.IsAddHaarMeasure ∧ IsProbabilityMeasure μ ∧
      ∀ {T : ℝ} (v : Representative ζ hζ S ρ V T) b t,
        Integrable (v.torusSlice G H b t) μ := by
  letI := H.compact
  obtain ⟨hd, _⟩ := G.lattice
  have hle : KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ) ≤
      KPCuspCharts.translationLattice F D.L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, H.kernel_le hx, rfl⟩
  letI : DiscreteTopology (KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice S D ρ)) :=
    DiscreteTopology.of_subset hd hle
  letI : IsClosed (KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice S D ρ) : Set (KPCuspCharts.Horizontal F)) :=
    AddSubgroup.isClosed_of_discreteTopology
  let K : TopologicalSpace.PositiveCompacts (KPCuspGenuineMonodromy.KernelTorus S D ρ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  refine ⟨Measure.addHaarMeasure K, inferInstance, ⟨Measure.addHaarMeasure_self⟩, ?_⟩
  intro T v b t
  have hc : Continuous (v.torusSlice G H b t) := by
    apply (QuotientAddGroup.isQuotientMap_mk
      (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ))).continuous_iff.mpr
    have he : (v.torusSlice G H b t) ∘ QuotientAddGroup.mk =
        fun y => v.val (KPCuspCharts.toArch F ((y,b),t.val)) := by
      funext y
      have h := H.realization_formula (H.realization.symm (v.horizontalSlice G b t)) y
      simpa only [Function.comp_apply, Representative.torusSlice, LinearEquiv.apply_symm_apply,
        Representative.horizontalSlice, Representative.scalar] using h.symm
    rw [he]
    apply v.smooth.continuousOn.comp_continuous
    · unfold KPCuspCharts.toArch
      exact continuous_pi fun i => (continuous_apply i).prodMk
        (show Continuous (fun _ : KPCuspCharts.Horizontal F =>
          t.val + (b : Fin (KPCuspLogShape.dimension F) → ℝ) i) from continuous_const)
    · intro y
      change T < KPCuspLogShape.meanHeight _ _
      rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
      exact t.property
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy

theorem actual_structural_inputs
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)}
    {g : KPFiniteCuspAtlas.FiniteCover F ζ hζ}
    {line : KPCuspGenuineMonodromy.LineOutput F ζ hζ U g}
    (A : KPFiniteCuspAtlas.ComponentAtlas F ζ hζ hF U g line)
    (a : Fin A.cuspCount) :
    Nonempty (StructuralInputs ζ hζ _ (A.parabolic a)
      (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
        (KPCuspGenuineMonodromy.Component F ζ hζ U g)
        (A.cusp a) (A.representative a)))
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U)
      (A.geometry a) (A.monodromy a)) := by
  obtain ⟨μ, hμ, hprob, hslice⟩ :=
    kernel_torus_haar_specialization (A.geometry a) (A.monodromy a)
  obtain ⟨c, hc, hgap⟩ := mean_zero_gap_specialization A a μ hμ hprob
  exact ⟨{
    fiberMeasure := μ
    fiberHaar := hμ
    fiberProbability := hprob
    slice_integrable := hslice
    compact_integrable := fun v η hη =>
      (compact_green_specialization (A.geometry a) v η hη).1
    cutoffEnergy := fun v η hη =>
      (compact_green_specialization (A.geometry a) v η hη).2
    potential := c
    positive_potential := hc
    meanZero_coercivity := hgap }⟩

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy

end

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.ArchSliceGeometry
section






noncomputable section
open scoped Classical NumberField NNReal
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal
open KPLiteralChamber
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion

 def diagonalUnit (x : ℂ) : ℂˣ := if h : x = 0 then 1 else Units.mk0 x h

private theorem mapped_diagonalUnit
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : InfinitePlace F) (x : ℂ) :
    Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (diagonalUnit x) =
      (if h : x = 0 then (1 : (w.Completion)ˣ) else Units.mk0
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm x)
        (by
          intro hx
          apply h
          simpa using congrArg (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F ζ hζ w)) hx)) := by
  by_cases hx : x = 0
  · simp [diagonalUnit, hx]
  · simp only [diagonalUnit, hx, ↓reduceDIte]
    apply Units.ext
    rfl

 def lowerCoordinates
    (F : Type) [Field F] [NumberField F] (w : InfinitePlace F) (u : ℂ) :
    KPGlobalTorusBorelTwistCompatibility.GroupArch F :=
  fun v => ![if v = w then u else 0, 1, 0]

 theorem lowerCoordinates_smooth
    (F : Type) [Field F] [NumberField F] (w : InfinitePlace F) :
    ContDiff ℝ (⊤ : ℕ∞) (lowerCoordinates F w) := by
  apply contDiff_pi.mpr
  intro v
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [lowerCoordinates] <;> (try split_ifs) <;> fun_prop

 theorem lowerCoordinates_insertion
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : InfinitePlace F) (u : ℂ) :
    KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ (lowerCoordinates F w u) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update (fun _ => 1) w
          (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.lowerUnipotent u))) := by
  rw [KPLiteralChamber.left_insertion]
  congr 1
  funext v
  by_cases hv : v = w
  · subst v
    simp only [Function.update_self]
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    rw [KPLiteralChamber.leftMatrix_val _ (by simp [lowerCoordinates])]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerCoordinates, KPCplxCharacterHaar.lowerUnipotent]
  · simp only [Function.update_of_ne hv]
    rw [← map_one Matrix.ProjGenLinGroup.mk]
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    rw [KPLiteralChamber.leftMatrix_val _ (by simp [lowerCoordinates])]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lowerCoordinates, hv]

 theorem update_left_mul
    (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
    (a : KPSmoothActualFlowData.GInfinity F)
    (g h : Matrix.ProjGenLinGroup (Fin 2) ℂ) :
    Function.update (fun _ => 1) w g * Function.update a w h =
      Function.update a w (g * h) := by
  funext v
  by_cases hv : v = w <;> simp [hv]

 theorem weyl_upper (u : ℂ) :
    KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent u =
      KPCplxCharacterHaar.lowerUnipotent u * KPCplxCharacterHaar.weyl := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [KPCplxCharacterHaar.weyl,
    KPCplxCharacterHaar.upperUnipotent, KPCplxCharacterHaar.lowerUnipotent,
    Matrix.mul_apply, Fin.sum_univ_two]

 def singleDiagonal (F : Type) [Field F] [NumberField F]
    (w : InfinitePlace F) (z : ℂˣ) : KPGlobalTorusFunctionData.TorusArch F :=
  Function.update (fun _ => 1) w z

 theorem diagonal_insertion
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (z : KPGlobalTorusFunctionData.TorusArch F) :
    (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (diagonalUnit (z w)) 1)) := by
  rw [← sectionTuple_insertion]
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ _) = _
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q => rfl
  | inl w =>
    change KPStandardLocalRootLifts.A F ζ hζ (Sum.inl w) _ = _
    unfold KPStandardLocalRootLifts.A
    rw [← mapped_diagonalUnit F ζ hζ]
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]

 def singleAdele (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (w : InfinitePlace F) (u : ℂ) :
    KPGlobalTorusFunctionData.Adeles F :=
  (Pi.single w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).symm u), 0)

 theorem unipotent_insertion
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : InfinitePlace F) (u : ℂ) :
    KPGlobalTorusFunctionData.N F ζ hζ (singleAdele F ζ hζ w u) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update (fun _ => 1) w
          (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.upperUnipotent u))) := by
  let r : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 :=
    fun v => KPCplxCharacterHaar.upperUnipotent (if v = w then u else 0)
  have he : (fun v => Matrix.ProjGenLinGroup.mk (r v)) =
      Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.upperUnipotent u)) := by
    funext v
    by_cases hv : v = w
    · subst v
      simp [r]
    · have hzero : KPCplxCharacterHaar.upperUnipotent 0 = 1 := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [KPCplxCharacterHaar.upperUnipotent]
      simp [r, hv, hzero]
  rw [← he, ← sectionTuple_insertion]
  unfold KPGlobalTorusFunctionData.N
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q =>
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) 0 = 1
    exact KPStandardLocalRootLifts.N_zero F ζ hζ (Sum.inr q)
  | inl v =>
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inl v) _ = _
    unfold KPStandardLocalRootLifts.N
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    by_cases hv : v = w
    · subst v
      fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map,
        singleAdele, KPAdelicCoverRestrictedProduct.adeleEval, r,
        KPCplxCharacterHaar.upperUnipotent, RingHom.comp_apply, RingHom.fst, Pi.evalRingHom_apply]
    · fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map,
        singleAdele, KPAdelicCoverRestrictedProduct.adeleEval, r, hv,
        KPCplxCharacterHaar.upperUnipotent, RingHom.comp_apply, RingHom.fst, Pi.evalRingHom_apply]

 theorem upper_projective (a d : ℂˣ) (b : ℂ) :
    Matrix.ProjGenLinGroup.mk (KPCplxPrincipalSeriesCharts.upperTriangular a d b) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (a / d) 1 *
        KPCplxCharacterHaar.upperUnipotent (b / a)) := by
  apply (Matrix.ProjGenLinGroup.mk_eq_mk_iff).mpr
  refine ⟨Units.mk0 ((d : ℂ)⁻¹) (inv_ne_zero d.ne_zero), ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPCplxPrincipalSeriesCharts.upperTriangular, KPCplxCharacterHaar.upperUnipotent,
      Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  field_simp

 theorem compact_insertion
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : InfinitePlace F) (h : KPCplxCharacterHaar.ComplexSU2) :
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (Function.update (fun _ => 1) w
        (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding h))) =
      KPGlobalResidualConstruction.complexCompactLift F ζ hζ w h := by
  let r : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 :=
    Function.update (fun _ => 1) w (KPCplxCharacterHaar.complexSU2Embedding h)
  have he : (fun v => Matrix.ProjGenLinGroup.mk (r v)) =
      Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding h)) := by
    funext v
    by_cases hv : v = w <;> simp [r, hv]
  rw [← he, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2]
  rw [List.prod_map_eq_pow_single w _ (by
    intro v hv _
    simp only [r, Function.update_of_ne hv, map_one]
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v) 1) = 1
    simp)]
  have hc : ((Finset.univ : Finset (InfinitePlace F)).toList.count w) = 1 := by
    exact (List.nodup_iff_count_le_one.mp (Finset.nodup_toList _) w).antisymm
      (Nat.succ_le_of_lt (List.count_pos_iff.mpr (by simp)))
  simp only [hc, pow_one, r, Function.update_self]
  rfl

 theorem insertion_commutes_finite
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) c.val := by
  let r : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 := fun w => (a w).out
  have he : (fun w => Matrix.ProjGenLinGroup.mk (r w)) = a := by
    funext w
    exact Quotient.out_eq (a w)
  rw [← he, ← sectionTuple_insertion]
  obtain ⟨x, hx, hxc⟩ := Subgroup.mem_map.mp c.property
  have hcomm : Commute (sectionTuple F ζ hζ r) x := by
    change sectionTuple F ζ hζ r * x = x * sectionTuple F ζ hζ r
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w =>
      have hw : x (Sum.inl w) = 1 := Subgroup.mem_iInf.mp hx w
      change _ * x (Sum.inl w) = x (Sum.inl w) * _
      rw [hw, mul_one, one_mul]
    | inr q =>
      change 1 * x (Sum.inr q) = x (Sum.inr q) * 1
      simp
  exact hxc ▸ hcomm.map
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.LiteralArchSlices
section









noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open NumberField KPLiteralRaw KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open _root_.DedekindZetaZeroFree.RepresentationTheory.KPContHolomorphicKGenerationProve renaming orbit_span_invariant → orbit_span_invariant
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming diagonalUnit → diagonalUnit
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming lowerCoordinates → lowerCoordinates
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming lowerCoordinates_smooth → lowerCoordinates_smooth
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming lowerCoordinates_insertion → lowerCoordinates_insertion
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming update_left_mul → update_left_mul
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming weyl_upper → weyl_upper
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming singleDiagonal → singleDiagonal
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming diagonal_insertion → diagonal_insertion
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming singleAdele → singleAdele
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming unipotent_insertion → unipotent_insertion
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming upper_projective → upper_projective
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming compact_insertion → compact_insertion
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal renaming insertion_commutes_finite → insertion_commutes_finite
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def literalArchSlice (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K)
    (w : InfinitePlace F) (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (g : ComplexGL2) : ℂ :=
  f.val 0 (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val)

theorem literalArchSlice_lower_smooth
    (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K)
    (w : InfinitePlace F) (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (g : ComplexGL2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ => literalArchSlice F ζ hζ K f w a c
      (lowerUnipotent u * g)) := by
  have hs := (KPLiteralChamber.literal_raw_group_chart_contDiffOn F ζ hζ
    (f.val 0) (f.property.1 0).1
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val)).comp
    ((lowerCoordinates_smooth F w).contDiffOn (s := Set.univ))
    (fun u _ => by intro v; simp [lowerCoordinates])
  apply contDiffOn_univ.mp
  apply hs.congr
  intro u _
  dsimp only [Function.comp_def, literalArchSlice]
  rw [lowerCoordinates_insertion, ← mul_assoc,
    ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1,
    update_left_mul, map_mul]

theorem literalArchSlice_charts_smooth
    (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K)
    (w : InfinitePlace F) (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    ContDiff ℝ (⊤ : ℕ∞) (openCoordinate (literalArchSlice F ζ hζ K f w a c)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (infinityCoordinate (literalArchSlice F ζ hζ K f w a c)) := by
  constructor
  · change ContDiff ℝ (⊤ : ℕ∞) (fun u => literalArchSlice F ζ hζ K f w a c (weyl * upperUnipotent u))
    simpa only [weyl_upper] using
      literalArchSlice_lower_smooth F ζ hζ K f w a c weyl
  · change ContDiff ℝ (⊤ : ℕ∞) (fun u => literalArchSlice F ζ hζ K f w a c (lowerUnipotent u))
    simpa only [mul_one] using
      literalArchSlice_lower_smooth F ζ hζ K f w a c 1

theorem literalArchSlice_covariance
    (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K)
    (w : InfinitePlace F) (a₀ : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    HasCovariance positiveParameter (literalArchSlice F ζ hζ K f w a₀ c) := by
  intro a d b g
  let z := singleDiagonal F w (a / d)
  have hz : z ∈ KPGlobalTorusFunctionData.torusArchDomain F := by
    intro v
    by_cases hv : v = w
    · subst v; simp [z, singleDiagonal, Units.ne_zero]
    · simp [z, singleDiagonal, hv]
  have hd : (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (a / d) 1))) := by
    rw [diagonal_insertion]
    congr 1
    funext v
    by_cases hv : v = w
    · subst v
      simp only [z, singleDiagonal, Function.update_self]
      have hh : diagonalUnit ((a / d : ℂˣ) : ℂ) = a / d := by
        apply Units.ext; simp [diagonalUnit, Units.ne_zero]
      rw [hh]
    · have hh : KubotaRankTwo.d ℂ 1 1 = 1 := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp
      simp [z, singleDiagonal, diagonalUnit, hv, hh]
  have he : ((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val *
        KPGlobalTorusFunctionData.N F ζ hζ (singleAdele F ζ hζ w (b / a))) *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (Function.update a₀ w (Matrix.ProjGenLinGroup.mk g)) * c.val) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a₀ w (Matrix.ProjGenLinGroup.mk (upperTriangular a d b * g))) * c.val := by
    rw [hd, unipotent_insertion, ← mul_assoc,
      ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1,
      ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    rw [update_left_mul]
    congr 2
    funext v
    by_cases hv : v = w
    · subst v
      simp only [Pi.mul_apply, Function.update_self, map_mul, upper_projective]
    · simp [hv]
  have hp : (∏ v : InfinitePlace F, ‖z v‖ ^ 2) = ‖(a : ℂ) / (d : ℂ)‖ ^ 2 := by
    calc _ = ∏ v : InfinitePlace F, if v = w then ‖(a : ℂ) / (d : ℂ)‖ ^ 2 else 1 := by
          apply Finset.prod_congr rfl
          intro v _
          by_cases hv : v = w <;> simp [z, singleDiagonal, hv]
      _ = _ := by simp
  have hc := CompactPeriodAnalyticity.ArchValue.literal_arch_borel_covariance F ζ hζ K f 0 z hz
    (singleAdele F ζ hζ w (b / a))
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (Function.update a₀ w (Matrix.ProjGenLinGroup.mk g)) * c.val)
  rw [he, hp] at hc
  change f.val 0 _ = (inductionWeight positiveParameter a d : ℂ) * f.val 0 _
  rw [hc]
  congr 1
  have hn : 0 < ‖(a : ℂ) / (d : ℂ)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (div_ne_zero a.ne_zero d.ne_zero)) _
  change KPGlobalExceptionalParameter.realLogPower (‖(a : ℂ) / (d : ℂ)‖ ^ 2) (2 / 3 + 0) =
    ((‖(a : ℂ) / (d : ℂ)‖ ^ 2) ^ (1 / 2 + (1 / 6 : ℝ)) : ℝ)
  rw [show (1 / 2 + (1 / 6 : ℝ)) = 2 / 3 by norm_num,
    Real.rpow_def_of_pos hn, Complex.ofReal_exp]
  unfold KPGlobalExceptionalParameter.realLogPower
  congr 1
  push_cast
  ring

def literalArchPrincipalSeries
    (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K)
    (w : InfinitePlace F) (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) : PrincipalSeries positiveParameter :=
  ⟨literalArchSlice F ζ hζ K f w a c, literalArchSlice_covariance F ζ hζ K f w a c,
    literalArchSlice_charts_smooth F ζ hζ K f w a c⟩

theorem literalArchPrincipalSeries_kfinite
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (w : InfinitePlace F)
    (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    KPContHolomorphicKGeneration.IsKFinite positiveParameter
      (literalArchPrincipalSeries F ζ hζ K f w a c) := by
  obtain ⟨U, hU, hfU, hstable⟩ := f.property.2.2
  letI : Module.Finite ℂ U := hU
  let L : Functions F ζ hζ →ₗ[ℂ] (ComplexGL2 → ℂ) :=
    { toFun := fun h g => h (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let p := literalArchPrincipalSeries F ζ hζ K f w a c
  let O := Submodule.span ℂ (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi positiveParameter k p))
  have hle : O.map (principalSeriesSubmodule positiveParameter).subtype ≤ U.map L := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ := k.property
    change Matrix.ProjGenLinGroup.mk (complexSU2Embedding u) = k.val at hu
    refine Submodule.mem_map.mpr
      ⟨rightAction F ζ hζ (KPGlobalResidualConstruction.complexCompactLift F ζ hζ w u)
        (f.val 0), hstable ⟨_, hK.2.2 w u⟩ _ hfU, ?_⟩
    funext g
    change L (rightAction F ζ hζ
      (KPGlobalResidualConstruction.complexCompactLift F ζ hζ w u) (f.val 0)) g =
        (KPCplxPrincipalSeriesCharts.pi positiveParameter k.val p) g
    rw [← hu, pi_mk]
    change f.val 0 (_ * KPGlobalResidualConstruction.complexCompactLift F ζ hζ w u) =
      f.val 0 (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk (g * complexSU2Embedding u))) * c.val)
    rw [← compact_insertion]
    have hc := insertion_commutes_finite F ζ hζ
      (Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk (complexSU2Embedding u))) c
    rw [mul_assoc, hc.eq.symm, ← mul_assoc,
      ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    apply congrArg (fun x => f.val 0
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ x * c.val))
    funext v
    by_cases hv : v = w <;> simp [hv, map_mul]
  letI : FiniteDimensional ℂ (O.map (principalSeriesSubmodule positiveParameter).subtype) :=
    Submodule.finiteDimensional_of_le hle
  let T := (principalSeriesSubmodule positiveParameter).subtype.domRestrict O
  have hi : Function.Injective T.rangeRestrict := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : T.range => z.val) hxy
  have heq : T.range = O.map (principalSeriesSubmodule positiveParameter).subtype :=
    LinearMap.range_domRestrict _ _
  letI : FiniteDimensional ℂ T.range := heq.symm ▸ inferInstance
  change FiniteDimensional ℂ O
  exact FiniteDimensional.of_injective T.rangeRestrict hi

theorem literalArchPrincipalSeries_uniform_band
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) :
    ∃ B : ℕ, ∀ (w : InfinitePlace F)
      (a : KPSmoothActualFlowData.GInfinity F)
      (c : KPGlobalTorusFunctionData.finitePart F ζ hζ),
      literalArchPrincipalSeries F ζ hζ K f w a c ∈
        KPLiteralScalarArchIndependentSlices.harmonicBand positiveParameter B := by
  obtain ⟨U, hU, hfU, hstable⟩ := f.property.2.2
  letI : Module.Finite ℂ U := hU
  refine ⟨Module.finrank ℂ U, ?_⟩
  intro w a c
  let p := literalArchPrincipalSeries F ζ hζ K f w a c
  let O := Submodule.span ℂ (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi positiveParameter k p))
  let L : Functions F ζ hζ →ₗ[ℂ] (ComplexGL2 → ℂ) :=
    { toFun := fun h g => h (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hle : O.map (principalSeriesSubmodule positiveParameter).subtype ≤ U.map L := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ := k.property
    change Matrix.ProjGenLinGroup.mk (complexSU2Embedding u) = k.val at hu
    refine Submodule.mem_map.mpr
      ⟨rightAction F ζ hζ (KPGlobalResidualConstruction.complexCompactLift F ζ hζ w u)
        (f.val 0), hstable ⟨_, hK.2.2 w u⟩ _ hfU, ?_⟩
    funext g
    change L (rightAction F ζ hζ
      (KPGlobalResidualConstruction.complexCompactLift F ζ hζ w u) (f.val 0)) g =
        (KPCplxPrincipalSeriesCharts.pi positiveParameter k.val p) g
    rw [← hu, pi_mk]
    change f.val 0 (_ * KPGlobalResidualConstruction.complexCompactLift F ζ hζ w u) =
      f.val 0 (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk (g * complexSU2Embedding u))) * c.val)
    rw [← compact_insertion]
    have hc := insertion_commutes_finite F ζ hζ
      (Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk (complexSU2Embedding u))) c
    rw [mul_assoc, hc.eq.symm, ← mul_assoc,
      ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    apply congrArg (fun x => f.val 0
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ x * c.val))
    funext v
    by_cases hv : v = w <;> simp [hv, map_mul]
  letI : FiniteDimensional ℂ O := literalArchPrincipalSeries_kfinite F ζ hζ K hK f w a c
  letI : FiniteDimensional ℂ (O.map (principalSeriesSubmodule positiveParameter).subtype) :=
    Submodule.finiteDimensional_of_le hle
  have hrank : Module.finrank ℂ O ≤ Module.finrank ℂ U := by
    have he := Submodule.equivMapOfInjective (principalSeriesSubmodule positiveParameter).subtype
      (principalSeriesSubmodule positiveParameter).injective_subtype O
    calc
      Module.finrank ℂ O = Module.finrank ℂ (O.map (principalSeriesSubmodule positiveParameter).subtype) :=
        he.finrank_eq
      _ ≤ Module.finrank ℂ (U.map L) := Submodule.finrank_mono hle
      _ ≤ Module.finrank ℂ U := Submodule.finrank_map_le L U
  have hpinv : KPCplxIntertwinerEigenvalues.IsKInvariant positiveParameter O :=
    orbit_span_invariant positiveParameter p
  have hp : p ∈ O := by
    exact Submodule.subset_span ⟨1, by simp only [OneMemClass.coe_one, pi_one]⟩
  have hb := KPLiteralScalarArchUniformBands.invariant_subspace_le_band positiveParameter O hpinv hp
  apply (show KPLiteralScalarArchIndependentSlices.harmonicBand positiveParameter (Module.finrank ℂ O) ≤
      KPLiteralScalarArchIndependentSlices.harmonicBand positiveParameter (Module.finrank ℂ U) from ?_) hb
  apply Finset.sup_le
  intro i hi
  exact Finset.le_sup ((Finset.range_mono (Nat.add_le_add_right hrank 1)) hi)

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.LiteralArchSeparation
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open NumberField KPLiteralRaw KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPLiteralScalarArchIndependentSlices
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def literalArchProduct (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (a : InfinitePlace F → ComplexGL2) : ℂ :=
  f.val 0 (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val)

theorem literalArchProduct_slice (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (w : InfinitePlace F) (a : InfinitePlace F → ComplexGL2) (g : ComplexGL2) :
    literalArchProduct F ζ hζ K f c (Function.update a w g) =
      literalArchSlice F ζ hζ K f w (fun v => Matrix.ProjGenLinGroup.mk (a v)) c g := by
  unfold literalArchProduct literalArchSlice
  have he : (fun v => Matrix.ProjGenLinGroup.mk (Function.update a w g v)) =
      Function.update (fun v => Matrix.ProjGenLinGroup.mk (a v)) w
        (Matrix.ProjGenLinGroup.mk g) := by
    funext v
    by_cases hv : v = w <;> simp [hv]
  rw [he]

theorem literalArchProduct_separation
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (p : Fin n → (InfinitePlace F → ComplexGL2))
      (b : Fin n → ℂ) (h : Fin n → InfinitePlace F → KPLiteralTensor.harmonicPlus),
      ∀ (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
        (a : InfinitePlace F → ComplexGL2),
        literalArchProduct F ζ hζ K f c a =
          ∑ i, b i * literalArchProduct F ζ hζ K f c (p i) * ∏ w, (h i w).val (a w) := by
  obtain ⟨B, hB⟩ := literalArchPrincipalSeries_uniform_band F ζ hζ K hK f
  apply KPLiteralScalarArchCoefficientGeneration.harmonic_family_sampling
    (fun _ : InfinitePlace F => B) (literalArchProduct F ζ hζ K f)
  intro c w a
  refine ⟨⟨literalArchPrincipalSeries F ζ hζ K f w
    (fun v => Matrix.ProjGenLinGroup.mk (a v)) c, hB w _ c⟩, ?_⟩
  funext g
  exact (literalArchProduct_slice F ζ hζ K f c w a g).symm

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Archimedean.PrincipalSeriesSlices
section









noncomputable section
open scoped Classical NumberField NNReal
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal

section InsertionCharts
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def leftMatrix (x : Fin 3 → ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KPStandardLocalRootLifts.lowerN ℂ (x 0) * KubotaRankTwo.d ℂ (diagonalUnit (x 1)) 1 *
    KubotaRankTwo.n ℂ (x 2)

 def sectionTuple (r : InfinitePlace F → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ :=
  ⟨fun v => match v with
    | Sum.inl w => KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom (r w))
    | Sum.inr _ => 1,
    Filter.Eventually.of_forall (by
      intro v; cases v <;> simp [KPAdelicCoverRestrictedProduct.compact])⟩

 def complexSectionHom (w : InfinitePlace F) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ →* KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) where
  toFun r := KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
    (Matrix.GeneralLinearGroup.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom r)
  map_one' := by simp [KPLocalCover.sectionMap]; rfl
  map_mul' := by
    intro r s
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ _
    congr 1
    · simp
    · simp [KPLocalChartTopology.complex_sigmaTwo_eq_one]

end InsertionCharts

private theorem source_chart_smooth
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => t.val.val
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  have ht : t.val ∈ KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
    have hle : KPMsRationalCompactCrossPairing.sourceCore F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ) ≤
        KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
          (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
      unfold KPMsRationalCompactCrossPairing.sourceCore KPGlobalEisensteinData.hcHeckeCore
      exact iSup_le fun _ => iSup_le fun _ => inf_le_left.trans inf_le_left
    exact hle t.property
  obtain ⟨v, hv⟩ := ht
  have hs := v.property
  change v.val ∈ ⨆ J, KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ _ J at hs
  have hd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (v.val.val (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)).val.val 1)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
    exact Submodule.iSup_induction (motive := fun x => ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => (x.val (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)).val.val 1)
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)) _ hs
      (fun _ _ hx => hx.1 g) contDiffOn_const (fun _ _ hx hy => hx.add hy)
  simpa only [← hv, KPGlobalTorusBorelTwistCompatibility.scalarSection_formula] using hd

private theorem slice_lower_smooth
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (w : InfinitePlace F) (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ => t.val.val
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.lowerUnipotent u * g))) * c.val)) := by
  have hs := (source_chart_smooth F ζ hζ t
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val)).comp
      ((lowerCoordinates_smooth F w).contDiffOn (s := Set.univ))
      (fun u _ => by intro v; simp [lowerCoordinates])
  apply contDiffOn_univ.mp
  apply hs.congr
  intro u _
  dsimp only [Function.comp_def]
  rw [lowerCoordinates_insertion, ← mul_assoc,
    ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1,
    update_left_mul, map_mul]

private theorem slice_charts_smooth
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (w : InfinitePlace F) (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    let f := fun g : KPCplxCharacterHaar.ComplexGL2 => t.val.val
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val)
    ContDiff ℝ (⊤ : ℕ∞) (KPCplxPrincipalSeriesCharts.openCoordinate f) ∧
    ContDiff ℝ (⊤ : ℕ∞) (KPCplxPrincipalSeriesCharts.infinityCoordinate f) := by
  dsimp only
  constructor
  · change ContDiff ℝ (⊤ : ℕ∞) (fun u => _)
    simpa only [KPCplxPrincipalSeriesCharts.openCoordinate, weyl_upper] using slice_lower_smooth F ζ hζ t w a c KPCplxCharacterHaar.weyl
  · change ContDiff ℝ (⊤ : ℕ∞) (fun u => _)
    simpa only [KPCplxPrincipalSeriesCharts.infinityCoordinate, mul_one] using
      slice_lower_smooth F ζ hζ t w a c 1

private theorem slice_covariance
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (w : InfinitePlace F) (a₀ : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    KPCplxPrincipalSeriesCharts.HasCovariance KPCplxPrincipalSeriesCharts.positiveParameter
      (fun g => t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a₀ w (Matrix.ProjGenLinGroup.mk g)) * c.val)) := by
  intro a d b g
  let z := singleDiagonal F w (a / d)
  have hz : z ∈ KPGlobalTorusFunctionData.torusArchDomain F := by
    intro v
    by_cases hv : v = w
    · subst v; simp [z, singleDiagonal, Units.ne_zero]
    · simp [z, singleDiagonal, hv]
  have hd : (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (a / d) 1))) := by
    rw [diagonal_insertion]
    congr 1
    funext v
    by_cases hv : v = w
    · subst v
      simp only [z, singleDiagonal, Function.update_self]
      have hh : diagonalUnit ((a / d : ℂˣ) : ℂ) = a / d := by
        apply Units.ext; simp [diagonalUnit, Units.ne_zero]
      rw [hh]
    · have hh : KubotaRankTwo.d ℂ 1 1 = 1 := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp
      simp [z, singleDiagonal, diagonalUnit, hv, hh]
  have he : ((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val *
        KPGlobalTorusFunctionData.N F ζ hζ (singleAdele F ζ hζ w (b / a))) *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (Function.update a₀ w (Matrix.ProjGenLinGroup.mk g)) * c.val) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a₀ w (Matrix.ProjGenLinGroup.mk
          (KPCplxPrincipalSeriesCharts.upperTriangular a d b * g))) * c.val := by
    rw [hd, unipotent_insertion, ← mul_assoc,
      ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1,
      ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    rw [update_left_mul]
    congr 2
    funext v
    by_cases hv : v = w
    · subst v
      simp only [Pi.mul_apply, Function.update_self, map_mul, upper_projective]
    · simp [hv]
  have hp : (∏ v : InfinitePlace F, ‖z v‖ ^ 2) = ‖(a : ℂ) / (d : ℂ)‖ ^ 2 := by
    calc _ = ∏ v : InfinitePlace F, if v = w then ‖(a : ℂ) / (d : ℂ)‖ ^ 2 else 1 := by
          apply Finset.prod_congr rfl
          intro v _
          by_cases hv : v = w <;> simp [z, singleDiagonal, hv]
      _ = _ := by simp
  have hc := ActualRaisingGeometry.source_arch_borel_covariance F ζ hζ t z hz
    (singleAdele F ζ hζ w (b / a))
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (Function.update a₀ w (Matrix.ProjGenLinGroup.mk g)) * c.val)
  rw [he, hp] at hc
  convert hc using 2
  unfold KPCplxPrincipalSeriesCharts.inductionWeight KPCplxPrincipalSeriesCharts.complexAbs
  norm_num [KPCplxPrincipalSeriesCharts.positiveParameter]

 def restrictionLinear
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : InfinitePlace F) (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    (KPGlobalTorusFunctionData.G F ζ hζ → ℂ) →ₗ[ℂ] (KPCplxCharacterHaar.ComplexGL2 → ℂ) where
  toFun f g := f (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem slice_kfinite
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (w : InfinitePlace F) (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (hf : ∀ g, f g = t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val)) :
    KPContHolomorphicKGeneration.IsKFinite KPCplxPrincipalSeriesCharts.positiveParameter f := by
  let O := Submodule.span ℂ (Set.range (fun k : (KPContFlatSourceRecipe.D F ζ hζ).K =>
    fun g => t.val.val (g * k.val)))
  letI : FiniteDimensional ℂ O :=
    KPGlobalResidualKernel.ScatteringResidue.SourceCoreCompactOrbit.source_finiteDimensional t
  let R := restrictionLinear F ζ hζ w a c
  let S := Submodule.span ℂ (Set.range (fun k : KPCplxPrincipalSeriesCharts.compactSubgroup =>
    KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.positiveParameter k f))
  have hle : S.map (KPCplxPrincipalSeriesCharts.principalSeriesSubmodule _).subtype ≤ O.map R := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ := h.property
    change Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding u) = h.val at hu
    refine Submodule.mem_map.mpr ⟨fun g => t.val.val
      (g * KPGlobalResidualConstruction.complexCompactLift F ζ hζ w u), ?_, ?_⟩
    · exact Submodule.subset_span ⟨⟨_, KPContFlatFullProductIwasawa.complexCompactLift_mem F ζ hζ w u⟩, rfl⟩
    · funext g
      change R (fun g => t.val.val (g * KPGlobalResidualConstruction.complexCompactLift F ζ hζ w u)) g =
        (KPCplxPrincipalSeriesCharts.pi _ h.val f) g
      rw [← hu, KPCplxPrincipalSeriesCharts.pi_mk]
      change t.val.val _ = f (g * KPCplxCharacterHaar.complexSU2Embedding u)
      rw [hf, ← compact_insertion]
      have hc := insertion_commutes_finite F ζ hζ
        (Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding u))) c
      rw [mul_assoc, hc.eq.symm, ← mul_assoc,
        ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
      apply congrArg (fun x => t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ x * c.val))
      funext v
      by_cases hv : v = w <;> simp [hv, map_mul]
  letI : FiniteDimensional ℂ (S.map (KPCplxPrincipalSeriesCharts.principalSeriesSubmodule _).subtype) :=
    Submodule.finiteDimensional_of_le hle
  let L := (KPCplxPrincipalSeriesCharts.principalSeriesSubmodule
    KPCplxPrincipalSeriesCharts.positiveParameter).subtype.domRestrict S
  have hL : Function.Injective L := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext hxy)
  have heq : L.range = S.map (KPCplxPrincipalSeriesCharts.principalSeriesSubmodule
      KPCplxPrincipalSeriesCharts.positiveParameter).subtype := by
    exact LinearMap.range_domRestrict _ _
  letI : FiniteDimensional ℂ L.range := heq.symm ▸ inferInstance
  change FiniteDimensional ℂ S
  have hi : Function.Injective L.rangeRestrict := by
    intro x y hxy
    apply hL
    exact congrArg (fun z : L.range => z.val) hxy
  exact FiniteDimensional.of_injective L.rangeRestrict hi

theorem actual_one_slot_source_principal_series
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (w : NumberField.InfinitePlace F)
    (k : KPContSectorArchSphericalFibers.KInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    ∃ f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter,
      KPContHolomorphicKGeneration.IsKFinite KPCplxPrincipalSeriesCharts.positiveParameter f ∧
      ∀ a : KPCplxCharacterHaar.ComplexGL2,
        f a = t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (Function.update k.val w (Matrix.ProjGenLinGroup.mk a)) * c.val) := by
  let f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter :=
    ⟨_, slice_covariance F ζ hζ t w k.val c, slice_charts_smooth F ζ hζ t w k.val c⟩
  exact ⟨f, slice_kfinite F ζ hζ t w k.val c f (fun _ => rfl), fun _ => rfl⟩

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.LiteralArchNorm
section








noncomputable section
open scoped Classical NumberField Topology BigOperators NNReal
namespace DedekindZetaZeroFree.SheetRescaling
open NumberField KPLiteralRaw KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open KPLiteralScalarHCCompactOrbit KPLiteralScalarHCSliceCharts
open KPGlobalTorusBorelTwistCompatibility KPComplexIntertwinerParameterMajorant
open ArchMatrixGeometry
open RepresentationTheory.KPComplexStandardIntertwinerGermProve
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem literal_archMatrixInsertion (a : InfinitePlace F → ComplexGL2) :
    archMatrixInsertion F ζ hζ a =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) := by
  exact sectionTuple_insertion F ζ hζ a

theorem literal_archNorm_factor
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (g : InfinitePlace F → ComplexGL2) :
    (((iwasawaNorm F ζ hζ (KPLiteralChamber.literalIwasawa F ζ hζ K hK)
      (c.val * archMatrixInsertion F ζ hζ g) : ℝ≥0) : ℝ)) =
      (((iwasawaNorm F ζ hζ (KPLiteralChamber.literalIwasawa F ζ hζ K hK)
        c.val : ℝ≥0) : ℝ)) * ∏ w, rowRatio (g w) ^ 2 := by
  obtain ⟨a, d, u, hg, hr⟩ := chosen_factorization F g
  have he : g = (fun w => upperTriangular (a w) (d w) (u w) *
      complexSU2Embedding (chosenCompact F g w)) := funext hg
  rw [he, inserted_factorization]
  have hk := archMatrixInsertion_compact_mem F ζ hζ K hK (chosenCompact F g)
  rw [iwasawaNorm_right_compact F ζ hζ _ _ ⟨_, hk⟩,
    iwasawaNorm_borel_mul, Units.val_mul, NNReal.coe_mul]
  rw [KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula F ζ hζ _
    (fun w => Units.ne_zero (a w / d w))]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  rw [rowRatio_upper_mul, rowRatio_su2, mul_one]
  simp only [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]

def literalLocalDeformation (s : ℂ) (h : KPLiteralTensor.harmonicPlus)
    (g : ComplexGL2) : ℂ :=
  Complex.exp (2 * s * (Real.log (rowRatio g) : ℂ)) * h.val g

def literalFiniteDeformation (K : Subgroup (KPLiteralRaw.G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (s : ℂ)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) : ℂ :=
  Complex.exp (s * (Real.log (((iwasawaNorm F ζ hζ
    (KPLiteralChamber.literalIwasawa F ζ hζ K hK) c.val : ℝ≥0) : ℝ)) : ℂ))

theorem literal_archNorm_exp_factor
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (s : ℂ) (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (g : InfinitePlace F → ComplexGL2) :
    Complex.exp (s * (Real.log (((iwasawaNorm F ζ hζ
      (KPLiteralChamber.literalIwasawa F ζ hζ K hK)
      (c.val * archMatrixInsertion F ζ hζ g) : ℝ≥0) : ℝ)) : ℂ)) =
      literalFiniteDeformation F ζ hζ K hK s c *
        ∏ w, Complex.exp (2 * s * (Real.log (rowRatio (g w)) : ℂ)) := by
  have hc : (((iwasawaNorm F ζ hζ
      (KPLiteralChamber.literalIwasawa F ζ hζ K hK) c.val : ℝ≥0) : ℝ)) ≠ 0 :=
    NNReal.coe_ne_zero.mpr (Units.ne_zero _)
  have hp : (∏ w, rowRatio (g w) ^ 2) ≠ 0 :=
    (Finset.prod_pos (fun w _ => pow_pos (rowRatio_positive _) 2)).ne'
  rw [literal_archNorm_factor, Real.log_mul hc hp, Complex.ofReal_add, mul_add,
    Complex.exp_add]
  congr 1
  rw [Real.log_prod (fun w _ => (pow_pos (rowRatio_positive _) 2).ne')]
  simp only [Real.log_pow, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro w _
  congr 1
  ring

theorem literalFlat_full_separation
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (p : Fin n → (InfinitePlace F → ComplexGL2))
      (b : Fin n → ℂ) (h : Fin n → InfinitePlace F → KPLiteralTensor.harmonicPlus),
      ∀ (s : ℂ) (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
        (a : InfinitePlace F → ComplexGL2),
        f.val s (c.val * archMatrixInsertion F ζ hζ a) =
          ∑ i, (b i * literalArchProduct F ζ hζ K f c (p i) *
            literalFiniteDeformation F ζ hζ K hK s c) *
              ∏ w, literalLocalDeformation s (h i w) (a w) := by
  obtain ⟨n, p, b, h, he⟩ := literalArchProduct_separation F ζ hζ K hK f
  refine ⟨n, p, b, h, ?_⟩
  intro s c a
  rw [KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK,
    literal_archNorm_exp_factor]
  have hz : f.val 0 (c.val * archMatrixInsertion F ζ hζ a) =
      literalArchProduct F ζ hζ K f c a := by
    unfold literalArchProduct
    rw [← literal_archMatrixInsertion]
    rw [(archMatrixInsertion_commutes_finite F ζ hζ a c).eq]
  rw [hz, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [literalLocalDeformation, Finset.prod_mul_distrib]
  ring

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.SphericalCoefficientSupport
section







noncomputable section
open scoped Classical NumberField BigOperators
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def evalCoefficient
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    {m : ℕ} (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F)
    (A : Fin m → ℂ) (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) : ℂ :=
  ∑ ν, A ν * t.val.val
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * c.val)

def sphericalProduct
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) : ℂ :=
  ∏ w, KPCplxPrincipalSeriesCharts.sphericalSection
    KPCplxPrincipalSeriesCharts.positiveParameter (a w)

def fibreValue
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (e : KPGlobalTorusFunctionData.E F ζ hζ) : ℂ :=
  (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e)⁻¹ * t.val.val (e.val * g)

theorem fibreValue_eq_owned_lift
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (T : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (hT : KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) T = t.val)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (e : KPGlobalTorusFunctionData.E F ζ hζ) :
    fibreValue F ζ hζ t g e = (T.val.val g).val.val e := by
  rw [KPGlobalTorusBorelTwistCompatibility.scalar_transitivity, hT]
  rfl

@[simp] theorem sphericalProduct_one : sphericalProduct F (fun _ => 1) = 1 := by
  simp [sphericalProduct, KPCplxPrincipalSeriesCharts.sphericalSection_one]

private theorem insertion_commutes_finite
    (r : KPSmoothActualFlowData.GInfinity F)
    (a : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ r) a.val := by
  have ht : a.val ∈ ActualFiniteFactor.tupleFactor F ζ hζ := by
    obtain ⟨b, hb, he⟩ := a.property
    refine ⟨b, ?_, he⟩
    intro w
    exact (Subgroup.mem_iInf.mp hb) w
  have ha : a.val ∈ ActualFiniteFactor.finiteSubgroup F ζ hζ := by
    rw [ActualFiniteFactor.finiteSubgroup_eq_tupleFactor]
    exact ht
  exact ActualFiniteFactor.archInsertion_commutes F ζ hζ r ⟨a.val, ha⟩

variable (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
variable {m : ℕ} (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F) (A : Fin m → ℂ)

theorem evalCoefficient_right_level
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (htU : t ∈ KPContFlatCommonLevelKernel.CommonLevel F ζ hζ U)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (u : U.toOpenSubgroup) :
    evalCoefficient F ζ hζ t k A (c * u.val) = evalCoefficient F ζ hζ t k A c := by
  apply Finset.sum_congr rfl
  intro ν _
  congr 1
  change t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val *
    (c.val * u.val.val)) = _
  rw [← mul_assoc]
  exact (htU _ ⟨u.val.val, Subgroup.mem_map_of_mem
    (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype u.property⟩).1

theorem evalCoefficient_finite_borel_covariance
    (h : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).H)
    (x : KPGlobalTorusFunctionData.Adeles F)
    (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (hb : b.val = h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    evalCoefficient F ζ hζ t k A (b * c) =
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ h.val *
        ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character h : ℂ)) *
      evalCoefficient F ζ hζ t k A c := by
  rw [evalCoefficient, evalCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  have hc := insertion_commutes_finite F ζ hζ (k ν).val b
  change A ν * t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val *
    (b.val * c.val)) = _
  rw [← mul_assoc, hc.eq, mul_assoc, hb, t.val.property h x]
  ring

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FiniteEvaluation.SphericalPGLCoreRealization
section








noncomputable section
open scoped Classical NumberField BigOperators NNReal
open NumberField
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem finiteSubgroup_eq_finitePart :
    PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ =
      KPGlobalTorusFunctionData.finitePart F ζ hζ := by
  unfold PGLComplex.AdelicSlicesRaw.finiteSubgroup KPGlobalTorusFunctionData.finitePart
  congr 1
  ext x
  simp [PGLComplex.AdelicSlicesRaw.finiteTuples, Subgroup.mem_iInf]

 theorem exists_archFiniteEquiv :
    ∃ e : (KPSmoothActualFlowData.GInfinity F × KPGlobalTorusFunctionData.finitePart F ζ hζ) ≃ₜ*
      KPGlobalTorusFunctionData.G F ζ hζ,
      ∀ a c, e (a, c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have h : ∃ e : (PGLComplex.AdelicSlicesRaw.ArchGroup F ×
      PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ) ≃ₜ*
      PGLComplex.AdelicSlicesRaw.ActualCover F ζ hζ,
      ∀ a c, e (a, c) = PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a * c.val :=
    ⟨e, he⟩
  rw [finiteSubgroup_eq_finitePart F ζ hζ] at h
  exact h

def archFiniteEquiv :
    (KPSmoothActualFlowData.GInfinity F × KPGlobalTorusFunctionData.finitePart F ζ hζ) ≃ₜ*
      KPGlobalTorusFunctionData.G F ζ hζ :=
  (exists_archFiniteEquiv F ζ hζ).choose

@[simp] theorem archFiniteEquiv_apply (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    archFiniteEquiv F ζ hζ (a, c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val :=
  (exists_archFiniteEquiv F ζ hζ).choose_spec a c

def sphericalPGL (a : KPSmoothActualFlowData.GInfinity F) : ℂ :=
  ∏ w, (KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.positiveParameter (a w)
    (KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter)) 1

@[simp] theorem sphericalPGL_mk
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    sphericalPGL F (fun w => Matrix.ProjGenLinGroup.mk (a w)) = sphericalProduct F a := by
  simp only [sphericalPGL, sphericalProduct, KPCplxPrincipalSeriesCharts.pi_mk,
    KPCplxPrincipalSeriesCharts.rightTranslate, one_mul]

def scalarSeed
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    {m : ℕ} (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F)
    (A : Fin m → ℂ) (g : KPGlobalTorusFunctionData.G F ζ hζ) : ℂ :=
  sphericalPGL F ((archFiniteEquiv F ζ hζ).symm g).1 *
    evalCoefficient F ζ hζ t k A ((archFiniteEquiv F ζ hζ).symm g).2

@[simp] theorem scalarSeed_arch_finite
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    {m : ℕ} (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F) (A : Fin m → ℂ)
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    scalarSeed F ζ hζ t k A (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
      sphericalProduct F a * evalCoefficient F ζ hζ t k A c := by
  rw [← archFiniteEquiv_apply]
  simp only [scalarSeed, (archFiniteEquiv F ζ hζ).symm_apply_apply, sphericalPGL_mk]

private theorem diagonal_projective (B : KPCplxCharacterHaar.ComplexGL2)
    (h10 : B 1 0 = 0) (h01 : B 0 1 = 0) :
    ∃ z : ℂˣ, Matrix.ProjGenLinGroup.mk B = Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ z 1) := by
  let u := (KPGlobalTorusMatrixCertificates.diagonal_units B h10).1.unit
  let v := (KPGlobalTorusMatrixCertificates.diagonal_units B h10).2.unit
  refine ⟨u / v, ?_⟩
  have hB : B = Matrix.GeneralLinearGroup.scalar (Fin 2) v * KubotaRankTwo.d ℂ (u / v) 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar,
      KubotaRankTwo.d, Matrix.mul_apply, Fin.sum_univ_two, u, v, h10, h01, div_eq_mul_inv]
    have hv : B 1 1 ≠ 0 := (KPGlobalTorusMatrixCertificates.diagonal_units B h10).2.ne_zero
    field_simp
  rw [hB, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul]

private theorem archProjection_torus_diagonal (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (e : KPGlobalTorusFunctionData.E F ζ hζ) :
    ∃ z : InfinitePlace F → ℂˣ,
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ e.val =
        fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (z w) 1) := by
  obtain ⟨B, hB, h10, h01⟩ := e.property
  let f := fun w : InfinitePlace F => (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
    (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w))
  have hd : ∀ w, ∃ z : ℂˣ,
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (f w) B) =
        Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ z 1) := by
    intro w
    apply diagonal_projective
    · change f w (B 1 0) = 0
      rw [h10, map_zero]
    · change f w (B 0 1) = 0
      rw [h01, map_zero]
  choose z hz using hd
  refine ⟨z, ?_⟩
  unfold PGLComplex.AdelicSlicesRaw.archProjection
  rw [MonoidHom.comp_apply, ← hB]
  change PGLComplex.AdelicSlicesRaw.glArchProjection F ζ hζ B = _
  funext w
  exact hz w

 theorem full_torus_split (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (e : KPGlobalTorusFunctionData.E F ζ hζ) :
    ∃ (z : InfinitePlace F → ℂˣ) (ef : KPGlobalTorusFunctionData.E F ζ hζ),
      ef.val ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ ∧
      e = KPGlobalTorusFunctionData.torusArchChart F ζ hζ (fun w => (z w : ℂ)) * ef := by
  obtain ⟨z, hz⟩ := archProjection_torus_diagonal F ζ hζ e
  let d := KPGlobalTorusFunctionData.torusArchChart F ζ hζ (fun w => (z w : ℂ))
  let ef := d⁻¹ * e
  refine ⟨z, ef, ?_, ?_⟩
  · have hi : d.val = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (z w) 1)) := by
      exact (KPContinuation.ChamberFlatCasimir.arch_diagonal_insertion F ζ hζ
        (fun w => (z w : ℂ)) (fun w => Units.ne_zero (z w))).symm
    have hp : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ d.val =
        PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ e.val := by
      rw [hi]
      change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
        (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ _) = _
      rw [PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion, hz]
    have hker := (PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose_spec.2.2.2.1
    have hf : ef.val ∈ (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ).ker := by
      change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (d.val⁻¹ * e.val) = 1
      rw [map_mul, map_inv, hp, inv_mul_cancel]
    rw [hker] at hf
    unfold PGLComplex.AdelicSlicesRaw.finiteSubgroup KPGlobalTorusFunctionData.finitePart at *
    have hh : PGLComplex.AdelicSlicesRaw.finiteTuples F ζ hζ =
        ⨅ w : InfinitePlace F, (RestrictedProduct.evalMonoidHom
          (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v) (Sum.inl w)).ker := by
      ext t
      simp [PGLComplex.AdelicSlicesRaw.finiteTuples, Subgroup.mem_iInf]
    rw [hh] at hf
    exact hf
  · change e = d * (d⁻¹ * e)
    simp

private theorem sphericalProduct_diagonal_covariance (F : Type) [Field F] [NumberField F]
    (z : InfinitePlace F → ℂˣ) (a : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    sphericalProduct F (fun w => KubotaRankTwo.d ℂ (z w) 1 * a w) =
      (((∏ w : InfinitePlace F, ‖(z w : ℂ)‖ ^ 2) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * sphericalProduct F a := by
  have hd (w : InfinitePlace F) : KubotaRankTwo.d ℂ (z w) 1 =
      KPCplxPrincipalSeriesCharts.upperTriangular (z w) 1 0 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.d, KPCplxPrincipalSeriesCharts.upperTriangular]
  have hc (w : InfinitePlace F) := (KPCplxPrincipalSeriesCharts.sphericalSection
    KPCplxPrincipalSeriesCharts.positiveParameter).property.1 (z w) 1 0 (a w)
  simp only [← hd, KPCplxPrincipalSeriesCharts.inductionWeight,
    KPCplxPrincipalSeriesCharts.complexAbs, Units.val_one, div_one,
    KPCplxPrincipalSeriesCharts.positiveParameter] at hc
  have hexp : (1 / 2 : ℝ) + 1 / 6 = 2 / 3 := by norm_num
  simp only [hexp] at hc
  unfold sphericalProduct
  simp_rw [hc]
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod]
  change (((∏ w, (‖(z w : ℂ)‖ ^ 2) ^ (2 / 3 : ℝ) : ℝ) : ℂ) * _) = _
  rw [Real.finsetProd_rpow Finset.univ (fun w => ‖(z w : ℂ)‖ ^ 2) (by intros; positivity)]

variable (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
variable {m : ℕ} (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F) (A : Fin m → ℂ)

theorem scalarSeed_right_level
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (htU : t ∈ KPContFlatCommonLevelKernel.CommonLevel F ζ hζ U)
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (u : U.toOpenSubgroup) :
    scalarSeed F ζ hζ t k A (g * u.val.val) = scalarSeed F ζ hζ t k A g := by
  let e := archFiniteEquiv F ζ hζ
  have hex : ∃ a c, (a, c) = e.symm g := ⟨(e.symm g).1, (e.symm g).2, rfl⟩
  obtain ⟨a, c, hac⟩ := hex
  have hg : e (a, c) = g := by rw [hac]; exact e.apply_symm_apply g
  have hu : e (1, u.val) = u.val.val := by
    rw [archFiniteEquiv_apply, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, one_mul]
  rw [← hg, ← hu, ← map_mul]
  change sphericalPGL F (e.symm (e (a * 1, c * u.val))).1 *
      evalCoefficient F ζ hζ t k A (e.symm (e (a * 1, c * u.val))).2 = _
  change sphericalPGL F (e.symm (e (a * 1, c * u.val))).1 *
      evalCoefficient F ζ hζ t k A (e.symm (e (a * 1, c * u.val))).2 =
    sphericalPGL F (e.symm (e (a, c))).1 * evalCoefficient F ζ hζ t k A (e.symm (e (a, c))).2
  simp only [e.symm_apply_apply, mul_one]
  exact congrArg (fun z => sphericalPGL F a * z)
    (evalCoefficient_right_level F ζ hζ t k A U htU c u)

def seedFibre (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ) : ℂ :=
  (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e)⁻¹ * scalarSeed F ζ hζ t k A (e.val * g)

theorem scalarSeed_finite_borel_covariance
    (h : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).H)
    (x : KPGlobalTorusFunctionData.Adeles F)
    (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (hb : b.val = h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    scalarSeed F ζ hζ t k A (b.val * g) =
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ h.val *
        ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character h : ℂ)) *
      scalarSeed F ζ hζ t k A g := by
  let e := archFiniteEquiv F ζ hζ
  have hex : ∃ a c, (a, c) = e.symm g := ⟨(e.symm g).1, (e.symm g).2, rfl⟩
  obtain ⟨a, c, hac⟩ := hex
  have hg : e (a, c) = g := by rw [hac]; exact e.apply_symm_apply g
  have hb' : e (1, b) = b.val := by
    rw [archFiniteEquiv_apply, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, one_mul]
  rw [← hg, ← hb', ← map_mul]
  change sphericalPGL F (e.symm (e (1 * a, b * c))).1 *
      evalCoefficient F ζ hζ t k A (e.symm (e (1 * a, b * c))).2 =
    _ * (sphericalPGL F (e.symm (e (a, c))).1 * evalCoefficient F ζ hζ t k A (e.symm (e (a, c))).2)
  simp only [e.symm_apply_apply, one_mul]
  rw [evalCoefficient_finite_borel_covariance F ζ hζ t k A h x b hb c]
  ring

private theorem archInsertion_commutes_finite
    (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) c.val := by
  apply RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ a
    ⟨c.val, ?_⟩
  change c.val ∈ PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ
  rw [finiteSubgroup_eq_finitePart F ζ hζ]
  exact c.property

theorem seedFibre_arch_finite_at_finite_torus
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (he : e.val ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    seedFibre F ζ hζ t k A (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) e =
      sphericalProduct F a * ∑ ν, A ν * fibreValue F ζ hζ t
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * c.val) e := by
  let ef : KPGlobalTorusFunctionData.finitePart F ζ hζ := ⟨e.val, he⟩
  have ha := archInsertion_commutes_finite F ζ hζ
    (fun w => Matrix.ProjGenLinGroup.mk (a w)) ef
  unfold seedFibre
  rw [← mul_assoc, ha.eq.symm, mul_assoc]
  change _ * scalarSeed F ζ hζ t k A
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (a w)) * (ef * c).val) = _
  rw [scalarSeed_arch_finite]
  unfold evalCoefficient fibreValue
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  have hk := archInsertion_commutes_finite F ζ hζ (k ν).val ef
  change _ * (_ * (A ν * t.val.val
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * (e.val * c.val)))) = _
  have hk' : e.val * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * e.val := hk.eq.symm
  have heq : e.val * (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * c.val) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * (e.val * c.val) := by
    rw [← mul_assoc, hk', mul_assoc]
  rw [heq]
  ring

theorem scalarSeed_arch_diagonal_covariance
    (z : InfinitePlace F → ℂˣ) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    scalarSeed F ζ hζ t k A
      ((KPGlobalTorusFunctionData.torusArchChart F ζ hζ (fun w => (z w : ℂ))).val * g) =
      (((∏ w : InfinitePlace F, ‖(z w : ℂ)‖ ^ 2) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        scalarSeed F ζ hζ t k A g := by
  let e := archFiniteEquiv F ζ hζ
  let a : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 := fun w => (e.symm g).1 w |>.out
  let c := (e.symm g).2
  have ha : (fun w => Matrix.ProjGenLinGroup.mk (a w)) = (e.symm g).1 := by
    funext w
    exact Quotient.out_eq _
  have hg : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val = g := by
    rw [ha, ← archFiniteEquiv_apply]
    exact e.apply_symm_apply g
  have hd := KPContinuation.ChamberFlatCasimir.arch_diagonal_insertion F ζ hζ
    (fun w => (z w : ℂ)) (fun w => Units.ne_zero (z w))
  change scalarSeed F ζ hζ t k A
    (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (z w : ℂ)) * g) = _
  rw [← hg, ← hd]
  change scalarSeed F ζ hζ t k A
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (z w) 1)) *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val)) = _
  rw [← mul_assoc, ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  have hm : ((fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (z w) 1)) *
      (fun w => Matrix.ProjGenLinGroup.mk (a w))) =
      fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (z w) 1 * a w) := by
    funext w
    exact (map_mul (Matrix.ProjGenLinGroup.mk : KPCplxCharacterHaar.ComplexGL2 →*
      Matrix.ProjGenLinGroup (Fin 2) ℂ) _ _).symm
  rw [hm, scalarSeed_arch_finite, scalarSeed_arch_finite,
    sphericalProduct_diagonal_covariance]
  ring

theorem seedFibre_arch_finite_all_torus
    (a : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (e : KPGlobalTorusFunctionData.E F ζ hζ) :
    seedFibre F ζ hζ t k A (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) e =
      sphericalProduct F a * ∑ ν, A ν * fibreValue F ζ hζ t
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * c.val) e := by
  obtain ⟨z, ef, hef, he⟩ := full_torus_split F ζ hζ e
  let d := KPGlobalTorusFunctionData.torusArchChart F ζ hζ (fun w => (z w : ℂ))
  let M : ℂ := (((∏ w : InfinitePlace F, ‖(z w : ℂ)‖ ^ 2) ^ (2 / 3 : ℝ) : ℝ) : ℂ)
  have ht (g : KPGlobalTorusFunctionData.G F ζ hζ) : t.val.val (d.val * g) = M * t.val.val g := by
    have hh := ActualRaisingGeometry.source_arch_borel_covariance F ζ hζ t
      (fun w => (z w : ℂ)) (fun w => Units.ne_zero (z w)) 0 g
    have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
      (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
    simpa only [hn, mul_one] using hh
  have hs (g : KPGlobalTorusFunctionData.G F ζ hζ) :
      scalarSeed F ζ hζ t k A (d.val * g) = M * scalarSeed F ζ hζ t k A g :=
    scalarSeed_arch_diagonal_covariance F ζ hζ t k A z g
  have hf := seedFibre_arch_finite_at_finite_torus F ζ hζ t k A a c ef hef
  unfold seedFibre fibreValue at hf ⊢
  have he' : e.val = d.val * ef.val := congrArg Subtype.val he
  have hte (ν : Fin m) : t.val.val (e.val *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * c.val)) =
      M * t.val.val (ef.val *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * c.val)) := by
    rw [he', mul_assoc, ht]
  simp_rw [hte]
  rw [he', mul_assoc, hs]
  have hd : KPGlobalTorusFunctionData.deltaHalf F ζ hζ ef ≠ 0 := by
    unfold KPGlobalTorusFunctionData.deltaHalf
    have hn : (((KPGlobalTorusFunctionData.delta F ζ hζ ef : ℝ≥0) : ℝ)) ≠ 0 :=
      NNReal.coe_ne_zero.mpr (Units.ne_zero _)
    have hp := Real.sqrt_pos.mpr (lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hn))
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  have hh := congrArg (fun x : ℂ => KPGlobalTorusFunctionData.deltaHalf F ζ hζ ef * x) hf
  have hclear : scalarSeed F ζ hζ t k A (ef.val *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val)) =
      sphericalProduct F a * ∑ ν, A ν * t.val.val (ef.val *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * c.val)) := by
    calc
      _ = KPGlobalTorusFunctionData.deltaHalf F ζ hζ ef *
          ((KPGlobalTorusFunctionData.deltaHalf F ζ hζ ef)⁻¹ *
            scalarSeed F ζ hζ t k A (ef.val *
              (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
                (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val))) := by
            exact (mul_inv_cancel_left₀ hd _).symm
      _ = _ := by
        rw [hf]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ν _
        field_simp
  rw [hclear]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  ring

def smoothSeedFibre
    (T : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    KPGlobalTorusBorelTwistCompatibility.Smooth F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) :=
  sphericalPGL F ((archFiniteEquiv F ζ hζ).symm g).1 •
    ∑ ν, A ν • T.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val *
      ((archFiniteEquiv F ζ hζ).symm g).2.val)

theorem smoothSeedFibre_value
    (T : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (hT : KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) T = t.val)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (e : KPGlobalTorusFunctionData.E F ζ hζ) :
    (smoothSeedFibre F ζ hζ k A T g).val.val e = seedFibre F ζ hζ t k A g e := by
  let E := archFiniteEquiv F ζ hζ
  let a : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 := fun w => (E.symm g).1 w |>.out
  let c := (E.symm g).2
  have ha : (fun w => Matrix.ProjGenLinGroup.mk (a w)) = (E.symm g).1 := by
    funext w
    exact Quotient.out_eq _
  have hg : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val = g := by
    rw [ha, ← archFiniteEquiv_apply]
    exact E.apply_symm_apply g
  have hf := seedFibre_arch_finite_all_torus F ζ hζ t k A a c e
  rw [hg] at hf
  rw [hf]
  unfold smoothSeedFibre
  change sphericalPGL F (E.symm g).1 *
      (∑ ν, A ν • T.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * c.val)).val.val e = _
  rw [← ha, sphericalPGL_mk]
  congr 1
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ν _
  rw [← fibreValue_eq_owned_lift F ζ hζ t T hT]

theorem smoothSeedFibre_torus_covariance
    (T : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (hT : KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) T = t.val)
    (b : KPGlobalTorusFunctionData.E F ζ hζ) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    smoothSeedFibre F ζ hζ k A T (b.val * g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ b •
        KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
          (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) b
          (smoothSeedFibre F ζ hζ k A T g) := by
  apply Subtype.ext
  apply Subtype.ext
  funext e
  change _ = KPGlobalTorusFunctionData.deltaHalf F ζ hζ b * _
  rw [KPGlobalTorusPeriodizationInverse.rightAction_formula]
  rw [smoothSeedFibre_value F ζ hζ t k A T hT,
    smoothSeedFibre_value F ζ hζ t k A T hT]
  unfold seedFibre
  have hd : KPGlobalTorusFunctionData.deltaHalf F ζ hζ (e * b) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ e * KPGlobalTorusFunctionData.deltaHalf F ζ hζ b := by
    unfold KPGlobalTorusFunctionData.deltaHalf
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul]
  rw [hd]
  have hb : KPGlobalTorusFunctionData.deltaHalf F ζ hζ b ≠ 0 := by
    unfold KPGlobalTorusFunctionData.deltaHalf
    have hn : (((KPGlobalTorusFunctionData.delta F ζ hζ b : ℝ≥0) : ℝ)) ≠ 0 :=
      NNReal.coe_ne_zero.mpr (Units.ne_zero _)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hn))).ne'
  change _ * scalarSeed F ζ hζ t k A (e.val * (b.val * g)) =
    _ * (_ * scalarSeed F ζ hζ t k A ((e.val * b.val) * g))
  rw [mul_assoc e.val b.val g, mul_inv_rev]
  field_simp

theorem scalarSeed_upper_root_invariant
    (x : KPGlobalTorusFunctionData.Adeles F)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    scalarSeed F ζ hζ t k A (KPGlobalTorusFunctionData.N F ζ hζ x * g) =
      scalarSeed F ζ hζ t k A g := by
  let nf := KPGlobalTorusFunctionData.N F ζ hζ (0, x.2)
  have hnf : nf ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ := by
    refine ⟨KPGlobalTorusFunctionData.rootTuple F ζ hζ (0, x.2), ?_, rfl⟩
    apply Subgroup.mem_iInf.mpr
    intro w
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) 0 = 1
    exact KPStandardLocalRootLifts.N_zero F ζ hζ (Sum.inl w)
  have hfinite (g : KPGlobalTorusFunctionData.G F ζ hζ) :
      scalarSeed F ζ hζ t k A (nf * g) = scalarSeed F ζ hζ t k A g := by
    have hh := scalarSeed_finite_borel_covariance F ζ hζ t k A 1 (0, x.2) ⟨nf, hnf⟩
      (by change nf = 1 * nf; simp) g
    simpa [KPGlobalTorusFunctionData.deltaHalf] using hh
  let E := archFiniteEquiv F ζ hζ
  let a : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 := fun w => (E.symm g).1 w |>.out
  let c := (E.symm g).2
  have ha : (fun w => Matrix.ProjGenLinGroup.mk (a w)) = (E.symm g).1 := by
    funext w
    exact Quotient.out_eq _
  have hg : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val = g := by
    rw [ha, ← archFiniteEquiv_apply]
    exact E.apply_symm_apply g
  let z := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.complexParameter F ζ hζ x.1
  have harch (g : KPGlobalTorusFunctionData.G F ζ hζ) :
      scalarSeed F ζ hζ t k A (KPGlobalTorusFunctionData.N F ζ hζ (x.1, 0) * g) =
        scalarSeed F ζ hζ t k A g := by
    let aa : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 := fun w => (E.symm g).1 w |>.out
    let cc := (E.symm g).2
    have haa : (fun w => Matrix.ProjGenLinGroup.mk (aa w)) = (E.symm g).1 := by
      funext w; exact Quotient.out_eq _
    have hgg : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (aa w)) * cc.val = g := by
      rw [haa, ← archFiniteEquiv_apply]; exact E.apply_symm_apply g
    rw [KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.root_arch_insertion,
      ← hgg, ← mul_assoc, ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    have hm : (KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.archRoot z *
        (fun w => Matrix.ProjGenLinGroup.mk (aa w))) =
        fun w => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n ℂ (z w) * aa w) := by
      funext w
      exact (map_mul (Matrix.ProjGenLinGroup.mk : KPCplxCharacterHaar.ComplexGL2 →*
        Matrix.ProjGenLinGroup (Fin 2) ℂ) _ _).symm
    rw [hm, scalarSeed_arch_finite, scalarSeed_arch_finite]
    congr 1
    unfold sphericalProduct
    apply Finset.prod_congr rfl
    intro w _
    have hu : KubotaRankTwo.n ℂ (z w) = KPCplxPrincipalSeriesCharts.upperTriangular 1 1 (z w) := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.n, KPCplxPrincipalSeriesCharts.upperTriangular]
    change (KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter)
      (KubotaRankTwo.n ℂ (z w) * aa w) = _
    rw [hu]
    simpa [KPCplxPrincipalSeriesCharts.inductionWeight, KPCplxPrincipalSeriesCharts.complexAbs] using
      (KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter).property.1
        1 1 (z w) (aa w)
  have hx : x = ((x.1, 0) : KPGlobalTorusFunctionData.Adeles F) +
      ((0, x.2) : KPGlobalTorusFunctionData.Adeles F) := by
    apply Prod.ext <;> simp
  have hN := KPGlobalTorusFunctionData.N_add F ζ hζ
    ((x.1, 0) : KPGlobalTorusFunctionData.Adeles F) ((0, x.2) : KPGlobalTorusFunctionData.Adeles F)
  have hN' : KPGlobalTorusFunctionData.N F ζ hζ x =
      KPGlobalTorusFunctionData.N F ζ hζ (x.1, 0) * KPGlobalTorusFunctionData.N F ζ hζ (0, x.2) := by
    calc
      _ = KPGlobalTorusFunctionData.N F ζ hζ
          (((x.1, 0) : KPGlobalTorusFunctionData.Adeles F) + ((0, x.2) : KPGlobalTorusFunctionData.Adeles F)) :=
        congrArg (KPGlobalTorusFunctionData.N F ζ hζ) hx
      _ = _ := hN
  rw [hN', mul_assoc, harch, hfinite]

theorem smoothSeedFibre_borel_covariance
    (T : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (hT : KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) T = t.val)
    (b : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPGlobalTorusFunctionData.Adeles F)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    smoothSeedFibre F ζ hζ k A T ((b.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ b •
        KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
          (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) b
          (smoothSeedFibre F ζ hζ k A T g) := by
  rw [mul_assoc, smoothSeedFibre_torus_covariance F ζ hζ t k A T hT]
  congr 2
  apply Subtype.ext
  apply Subtype.ext
  funext e
  rw [smoothSeedFibre_value F ζ hζ t k A T hT, smoothSeedFibre_value F ζ hζ t k A T hT]
  unfold seedFibre
  congr 1
  have hh := ActualBorelRetraction.torus_conjugates_root F ζ hζ e x
  have hr : e.val * KPGlobalTorusFunctionData.N F ζ hζ x =
      KPGlobalTorusFunctionData.N F ζ hζ ((KPGlobalTorusFunctionData.p F ζ hζ e : KPGlobalTorusFunctionData.Adeles F) * x) * e.val := by
    rw [← hh]
    group
  rw [← mul_assoc, hr, mul_assoc, scalarSeed_upper_root_invariant F ζ hζ t k A]

def seededInducedFunctions
    (T : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (hT : KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) T = t.val) :
    KPGlobalTorusBorelTwistCompatibility.InducedFunctions F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) :=
  ⟨smoothSeedFibre F ζ hζ k A T,
    smoothSeedFibre_borel_covariance F ζ hζ t k A T hT⟩

open scoped Matrix.Norms.Elementwise in
private theorem sphericalProduct_left_chart_smooth
    (a : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : KPGlobalTorusBorelTwistCompatibility.GroupArch F =>
        sphericalProduct F (fun w => KPLiteralChamber.leftMatrix (z w) * a w))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  unfold sphericalProduct
  apply contDiffOn_prod
  intro w _
  let P := fun z : KPGlobalTorusBorelTwistCompatibility.GroupArch F =>
    (!![z w 1, z w 1*z w 2; z w 0*z w 1, 1+z w 0*z w 1*z w 2]) * (a w).val
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := by
    unfold P
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  have he (z : KPGlobalTorusBorelTwistCompatibility.GroupArch F)
      (hz : z ∈ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :
      P z = (KPLiteralChamber.leftMatrix (z w) * a w).val := by
    simp only [P, Units.val_mul, KPLiteralChamber.leftMatrix_val _ (hz w)]
  have hs := (KPCplxPrincipalSeriesCharts.principalSeries_mem_iff _ _).mp
    (KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter).property
  have hm := hs.2.comp hP.contDiffOn (fun z hz => by
    rw [he z hz]
    exact Matrix.GeneralLinearGroup.det_ne_zero _)
  apply hm.congr
  intro z hz
  dsimp only [Function.comp_apply]
  rw [he z hz]
  unfold KPCplxPrincipalSeriesCharts.matrixFunction
  rw [dite_eq_left (Matrix.GeneralLinearGroup.det_ne_zero _)]
  congr 1

theorem scalarSeed_group_chart_smooth
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => scalarSeed F ζ hζ t k A
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  let E := archFiniteEquiv F ζ hζ
  let a : InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 := fun w => (E.symm g).1 w |>.out
  let c := (E.symm g).2
  have ha : (fun w => Matrix.ProjGenLinGroup.mk (a w)) = (E.symm g).1 := by
    funext w; exact Quotient.out_eq _
  have hg : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val = g := by
    rw [ha, ← archFiniteEquiv_apply]; exact E.apply_symm_apply g
  have he (z : KPGlobalTorusBorelTwistCompatibility.GroupArch F) :
      scalarSeed F ζ hζ t k A (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) =
      sphericalProduct F (fun w => KPLiteralChamber.leftMatrix (z w) * a w) *
        evalCoefficient F ζ hζ t k A c := by
    rw [KPLiteralChamber.left_insertion, ← hg, ← mul_assoc,
      ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    have hh : ((fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.leftMatrix (z w))) *
        (fun w => Matrix.ProjGenLinGroup.mk (a w))) =
        fun w => Matrix.ProjGenLinGroup.mk (KPLiteralChamber.leftMatrix (z w) * a w) := by
      funext w
      exact (map_mul (Matrix.ProjGenLinGroup.mk : KPCplxCharacterHaar.ComplexGL2 →*
        Matrix.ProjGenLinGroup (Fin 2) ℂ) _ _).symm
    rw [hh, scalarSeed_arch_finite]
  simpa only [he] using (sphericalProduct_left_chart_smooth F a).mul contDiffOn_const

def seededInducedLevel
    (T : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (hT : KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) T = t.val)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (htU : t ∈ KPContFlatCommonLevelKernel.CommonLevel F ζ hζ U) :
    KPGlobalTorusBorelTwistCompatibility.InducedLevel F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) U := by
  refine ⟨seededInducedFunctions F ζ hζ t k A T hT, ?_, ?_⟩
  · intro g
    have hv (z : KPGlobalTorusBorelTwistCompatibility.GroupArch F) :
        ((seededInducedFunctions F ζ hζ t k A T hT).val
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)).val.val 1 =
        scalarSeed F ζ hζ t k A (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g) := by
      change (smoothSeedFibre F ζ hζ k A T _).val.val 1 = _
      rw [smoothSeedFibre_value F ζ hζ t k A T hT]
      simp [seedFibre, KPGlobalTorusFunctionData.deltaHalf]
    simpa only [hv] using scalarSeed_group_chart_smooth F ζ hζ t k A g
  · intro g u
    apply Subtype.ext
    apply Subtype.ext
    funext e
    change (smoothSeedFibre F ζ hζ k A T (g * u.val)).val.val e =
      (smoothSeedFibre F ζ hζ k A T g).val.val e
    rw [smoothSeedFibre_value F ζ hζ t k A T hT, smoothSeedFibre_value F ζ hζ t k A T hT]
    unfold seedFibre
    rw [← mul_assoc]
    congr 1
    obtain ⟨v, hv, he⟩ := u.property
    let v' : U.toOpenSubgroup := ⟨v, hv⟩
    have hh := scalarSeed_right_level F ζ hζ t k A U htU (e.val * g) v'
    have hvu : v.val = u.val := he
    simpa only [v', hvu] using hh

theorem seededInducedLevel_value
    (T : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (hT : KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) T = t.val)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (htU : t ∈ KPContFlatCommonLevelKernel.CommonLevel F ζ hζ U)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) (e : KPGlobalTorusFunctionData.E F ζ hζ) :
    ((seededInducedLevel F ζ hζ t k A T hT U htU).val.val g).val.val e =
      seedFibre F ζ hζ t k A g e :=
  smoothSeedFibre_value F ζ hζ t k A T hT g e

include ζ hζ in

theorem sphericalPGL_right_KInfinity
    (a : KPSmoothActualFlowData.GInfinity F)
    (q : KPContSectorArchSphericalFibers.KInfinity F) :
    sphericalPGL F (a * q.val) = sphericalPGL F a := by
  obtain ⟨r, hr⟩ := KPContinuation.ArchCompact.KInfinity_has_su2 F ζ hζ q
  unfold sphericalPGL
  apply Finset.prod_congr rfl
  intro w _
  have hmem : q.val w ∈ KPCplxPrincipalSeriesCharts.compactSubgroup := by
    exact ⟨r w, hr w⟩
  change (KPCplxPrincipalSeriesCharts.pi _ (a w * q.val w) _) 1 = _
  rw [KPCplxPrincipalSeriesCharts.pi_mul,
    KPCplxPrincipalSeriesCharts.sphericalSection_fixed _ ⟨q.val w, hmem⟩]

theorem scalarSeed_right_KInfinity
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    {m : ℕ} (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F) (A : Fin m → ℂ)
    (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (q : KPContSectorArchSphericalFibers.KInfinity F) :
    scalarSeed F ζ hζ t k A (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ q.val) =
      scalarSeed F ζ hζ t k A g := by
  let E := archFiniteEquiv F ζ hζ
  let a := (E.symm g).1
  let c := (E.symm g).2
  have hg : g = E (a, c) := (E.apply_symm_apply g).symm
  have hq : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ q.val = E (q.val, 1) := by
    simp [E, archFiniteEquiv_apply]
  rw [hg, hq, ← map_mul]
  change sphericalPGL F (E.symm (E (a * q.val, c * 1))).1 *
    evalCoefficient F ζ hζ t k A (E.symm (E (a * q.val, c * 1))).2 =
    sphericalPGL F (E.symm (E (a, c))).1 *
    evalCoefficient F ζ hζ t k A (E.symm (E (a, c))).2
  simp only [E.symm_apply_apply, mul_one]
  rw [sphericalPGL_right_KInfinity F ζ hζ]

def scalarReset {m : ℕ} (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F)
    (A : Fin m → ℂ) :
    (KPGlobalTorusFunctionData.G F ζ hζ → ℂ) →ₗ[ℂ]
      (KPGlobalTorusFunctionData.G F ζ hζ → ℂ) where
  toFun f g := sphericalPGL F ((archFiniteEquiv F ζ hζ).symm g).1 *
    ∑ ν, A ν * f (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val *
      ((archFiniteEquiv F ζ hζ).symm g).2.val)
  map_add' f h := by
    funext g
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z f := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    ring

@[simp] theorem scalarReset_source
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    {m : ℕ} (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F) (A : Fin m → ℂ) :
    scalarReset F ζ hζ k A t.val.val = scalarSeed F ζ hζ t k A := rfl

theorem scalarReset_finite_equivariant
    {m : ℕ} (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F) (A : Fin m → ℂ)
    (f : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    scalarReset F ζ hζ k A (fun x => f (x * b.val)) g =
      scalarReset F ζ hζ k A f (g * b.val) := by
  let E := archFiniteEquiv F ζ hζ
  let a := (E.symm g).1
  let c := (E.symm g).2
  have hg : g = E (a, c) := (E.apply_symm_apply g).symm
  have hb : b.val = E (1, b) := by
    dsimp only [E]
    rw [archFiniteEquiv_apply,
      (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, one_mul]
  rw [hg, hb, ← map_mul]
  change sphericalPGL F (E.symm (E (a, c))).1 *
    (∑ ν, A ν * f ((KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val *
      (E.symm (E (a, c))).2.val) * E (1, b))) =
    sphericalPGL F (E.symm (E (a * 1, c * b))).1 *
      (∑ ν, A ν * f (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val *
        (E.symm (E (a * 1, c * b))).2.val))
  simp only [E.symm_apply_apply, mul_one]
  rw [← hb]
  simp only [Subgroup.coe_mul, mul_assoc]

private theorem archProjection_compact
    (q : (KPContFlatSourceRecipe.D F ζ hζ).K) (w : InfinitePlace F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ q.val w ∈
      KPCplxPrincipalSeriesCharts.compactSubgroup := by
  have hq : q.val ∈ PrincipalOfKP.iwasawaCompactSubgroupMax F ζ hζ := q.property
  obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp hq
  rw [← he]
  rw [MonoidHom.comp_apply, PGLComplex.AdelicSlicesRaw.archProjection_restricted_eval]
  let p : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) →*
      Matrix.ProjGenLinGroup (Fin 2) ℂ :=
    Matrix.ProjGenLinGroup.mk.comp ((Matrix.GeneralLinearGroup.map
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom).comp
      (KPLocalCover.projection F ζ hζ (Sum.inl w)))
  have hp : PrincipalOfKP.archimedeanLocalCompact F ζ hζ w ≤
      KPCplxPrincipalSeriesCharts.compactSubgroup.comap p := by
    apply (Subgroup.closure_le _).mpr
    rintro y ⟨r, rfl⟩
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    change Matrix.ProjGenLinGroup.mk ((Matrix.GeneralLinearGroup.map e.toRingHom)
      ((Matrix.GeneralLinearGroup.map e.symm.toRingHom)
        (KPCplxCharacterHaar.complexSU2Embedding r))) ∈ KPCplxPrincipalSeriesCharts.compactSubgroup
    have hi : (Matrix.GeneralLinearGroup.map e.toRingHom)
        ((Matrix.GeneralLinearGroup.map e.symm.toRingHom)
          (KPCplxCharacterHaar.complexSU2Embedding r)) =
        KPCplxCharacterHaar.complexSU2Embedding r := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      simp [Matrix.GeneralLinearGroup.map_apply]
    rw [hi]
    exact ⟨r, rfl⟩
  exact hp (hx (Sum.inl w))

private theorem split_archProjection (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ((archFiniteEquiv F ζ hζ).symm g).1 =
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g := by
  obtain ⟨⟨a, c⟩, hg⟩ := (archFiniteEquiv F ζ hζ).surjective g
  rw [← hg, (archFiniteEquiv F ζ hζ).symm_apply_apply, archFiniteEquiv_apply, map_mul]
  have hc : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ c.val = 1 := by
    have hk := (PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose_spec.2.2.2.1
    have hle : KPGlobalTorusFunctionData.finitePart F ζ hζ ≤
        (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ).ker := by
      rw [hk, finiteSubgroup_eq_finitePart F ζ hζ]
    exact hle c.property
  have ha : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) = a :=
    PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion F ζ hζ a
  rw [ha, hc, mul_one]

theorem full_compact_arch_finite_factor
    (q : (KPContFlatSourceRecipe.D F ζ hζ).K) :
    ∃ (a : KPSmoothActualFlowData.GInfinity F)
      (b : KPGlobalTorusFunctionData.finitePart F ζ hζ),
      (∀ w, a w ∈ KPCplxPrincipalSeriesCharts.compactSubgroup) ∧
      b.val ∈ (KPContFlatSourceRecipe.D F ζ hζ).K ∧
      q.val = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * b.val := by
  let E := archFiniteEquiv F ζ hζ
  let a := (E.symm q.val).1
  let b := (E.symm q.val).2
  have ha (w : InfinitePlace F) : a w ∈ KPCplxPrincipalSeriesCharts.compactSubgroup := by
    dsimp only [a, E]
    rw [split_archProjection F ζ hζ]
    exact archProjection_compact F ζ hζ q w
  have hrep (w : InfinitePlace F) : ∃ r : KPCplxCharacterHaar.ComplexSU2,
      Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding r) = a w := ha w
  choose r hr using hrep
  have hae : a = fun w => Matrix.ProjGenLinGroup.mk
      (KPCplxCharacterHaar.complexSU2Embedding (r w)) := by
    funext w
    exact (hr w).symm
  have hak : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a ∈
      (KPContFlatSourceRecipe.D F ζ hζ).K := by
    rw [hae, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2]
    apply Subgroup.list_prod_mem
    intro g hg
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    exact KPContFlatFullProductIwasawa.complexCompactLift_mem F ζ hζ w (r w)
  have he : q.val = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * b.val :=
    (E.apply_symm_apply q.val).symm.trans (archFiniteEquiv_apply F ζ hζ a b)
  refine ⟨a, b, ha, ?_, he⟩
  have hb : b.val = (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a)⁻¹ * q.val := by
    rw [he, inv_mul_cancel_left]
  rw [hb]
  exact (KPContFlatSourceRecipe.D F ζ hζ).K.mul_mem
    ((KPContFlatSourceRecipe.D F ζ hζ).K.inv_mem hak) q.property

theorem scalarSeed_raw_compact_orbit_finiteDimensional
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    {m : ℕ} (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F) (A : Fin m → ℂ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun q : (KPContFlatSourceRecipe.D F ζ hζ).K =>
        fun g => scalarSeed F ζ hζ t k A (g * q.val)))) := by
  let W := Submodule.span ℂ (Set.range
    (fun q : (KPContFlatSourceRecipe.D F ζ hζ).K => fun g => t.val.val (g * q.val)))
  let L := scalarReset F ζ hζ k A
  haveI : FiniteDimensional ℂ W :=
    KPGlobalResidualKernel.ScatteringResidue.source_raw_compact_orbit_finiteDimensional_public t
  haveI : FiniteDimensional ℂ (W.map L) := inferInstance
  apply Submodule.finiteDimensional_of_le (S₂ := W.map L)
  apply Submodule.span_le.mpr
  rintro f ⟨q, rfl⟩
  obtain ⟨a, b, ha, hb, hq⟩ := full_compact_arch_finite_factor F ζ hζ q
  let qf : (KPContFlatSourceRecipe.D F ζ hζ).K := ⟨b.val, hb⟩
  refine Submodule.mem_map.mpr ⟨(fun g => t.val.val (g * qf.val)),
    Submodule.subset_span ⟨qf, rfl⟩, ?_⟩
  funext g
  rw [scalarReset_finite_equivariant F ζ hζ, scalarReset_source]
  change scalarSeed F ζ hζ t k A (g * b.val) = scalarSeed F ζ hζ t k A (g * q.val)
  rw [hq]
  let E := archFiniteEquiv F ζ hζ
  have he : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * b.val = E (a, b) :=
    (archFiniteEquiv_apply F ζ hζ a b).symm
  rw [he]
  have hg : g = E (E.symm g) := (E.apply_symm_apply g).symm
  have heb : b.val = E (1, b) := by
    dsimp only [E]
    rw [archFiniteEquiv_apply,
      (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, one_mul]
  rw [hg, heb, ← map_mul, ← map_mul]
  change sphericalPGL F (E.symm (E (E.symm g * (1, b)))).1 *
    evalCoefficient F ζ hζ t k A (E.symm (E (E.symm g * (1, b)))).2 =
    sphericalPGL F (E.symm (E (E.symm g * (a, b)))).1 *
    evalCoefficient F ζ hζ t k A (E.symm (E (E.symm g * (a, b)))).2
  simp only [E.symm_apply_apply, Prod.fst_mul, Prod.snd_mul, mul_one]
  congr 1
  unfold sphericalPGL
  apply Finset.prod_congr rfl
  intro w _
  change (KPCplxPrincipalSeriesCharts.pi _ ((E.symm g).1 w) _) 1 =
    (KPCplxPrincipalSeriesCharts.pi _ ((E.symm g).1 w * a w) _) 1
  rw [KPCplxPrincipalSeriesCharts.pi_mul,
    KPCplxPrincipalSeriesCharts.sphericalSection_fixed _ ⟨a w, ha w⟩]

set_option backward.isDefEq.respectTransparency false in
private theorem seed_sourceCore_mem_of_raw_compact_orbit
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (v : KPMsRationalCompactCrossPairing.Source F ζ hζ 0)
    (hv : v ∈ KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0))
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (hU : ∀ g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
      v.val (g * u.val) = v.val g)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun k : D.K => fun g => v.val (g * k.val))))) :
    v ∈ KPMsRationalCompactCrossPairing.sourceCore F ζ hζ D := by
  let ρ := (KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp D.K.subtype
  let W := Submodule.span ℂ (Set.range (fun k : D.K => ρ k v))
  let i := (KPGlobalTorusFunctionData.BorelFunctions F ζ hζ
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).subtype
  have himage : W.map i = Submodule.span ℂ (Set.range
      (fun k : D.K => fun g => v.val (g * k.val))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  haveI : FiniteDimensional ℂ (W.map i) := by rw [himage]; exact hfin
  haveI : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective
      ((i.comp W.subtype).codRestrict (W.map i) (fun w =>
        Submodule.mem_map.mpr ⟨w.val, w.property, rfl⟩))
      (by
        intro x y h
        apply Subtype.ext
        apply Subtype.ext
        simpa only [LinearMap.codRestrict_apply, LinearMap.comp_apply,
          Submodule.subtype_apply, i] using congrArg (fun z : W.map i => z.val) h)
  have hstable : CompactProjectors.IsStable ρ W := by
    intro k w hw
    apply Submodule.span_induction (p := fun w _ => ρ k w ∈ W) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨l, rfl⟩
      have heq : ρ k (ρ l v) = ρ (k * l) v := by
        rw [map_mul]; rfl
      rw [heq]
      exact Submodule.subset_span ⟨k * l, rfl⟩
    · simpa using W.zero_mem
    · intro x y hx hy hxm hym
      simpa only [map_add] using W.add_mem hxm hym
    · intro c x hx hxm
      simpa only [map_smul] using W.smul_mem c hxm
  let τ : KPGlobalEisensteinData.CompactTypeStage ρ := ⟨W, inferInstance, hstable⟩
  apply Submodule.mem_iSup_of_mem U
  apply Submodule.mem_iSup_of_mem τ
  refine ⟨⟨hv, ?_⟩, ?_⟩
  · intro u
    ext g
    exact hU g ⟨u.val.val, Subgroup.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩
  · have heq : ρ 1 v = v := by rw [map_one]; rfl
    rw [← heq]
    exact Submodule.subset_span ⟨1, rfl⟩

theorem actual_source_finite_evaluation_spherical_reseeding
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ))
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (htU : t ∈ KPContFlatCommonLevelKernel.CommonLevel F ζ hζ U)
    (hUK : KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤
      (KPContFlatSourceRecipe.D F ζ hζ).K)
    (m : ℕ) (k : Fin m → KPContSectorArchSphericalFibers.KInfinity F)
    (A : Fin m → ℂ) :
    ∃ (U' : KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (v : KPContActualSphericalFlatStage.Stage F ζ hζ U'),
      U'.toOpenSubgroup ≤ U.toOpenSubgroup ∧
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U' ≤
        (KPContFlatSourceRecipe.D F ζ hζ).K ∧
      (∀ (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
        (c : KPGlobalTorusFunctionData.finitePart F ζ hζ),
        v.val.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
          sphericalProduct F a * evalCoefficient F ζ hζ t k A c) ∧
      (∀ (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
        (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
        (e : KPGlobalTorusFunctionData.E F ζ hζ),
        fibreValue F ζ hζ v.val
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
            (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) e =
          sphericalProduct F a * ∑ ν, A ν * fibreValue F ζ hζ t
            (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (k ν).val * c.val) e) := by
  have ht : t.val ∈ KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
    have hle : KPMsRationalCompactCrossPairing.sourceCore F ζ hζ
        (KPContFlatSourceRecipe.D F ζ hζ) ≤
        KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
          (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
      unfold KPMsRationalCompactCrossPairing.sourceCore KPGlobalEisensteinData.hcHeckeCore
      exact iSup_le fun _ => iSup_le fun _ => inf_le_left.trans inf_le_left
    exact hle t.property
  obtain ⟨T, hT⟩ := ht
  let R := seededInducedLevel F ζ hζ t k A T hT U htU
  let RI : KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) :=
    ⟨R.val, Submodule.mem_iSup_of_mem U R.property⟩
  let r := KPGlobalTorusBorelTwistCompatibility.scalarSection F ζ hζ
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) RI
  have hr (g : KPGlobalTorusFunctionData.G F ζ hζ) : r.val g = scalarSeed F ζ hζ t k A g := by
    change (R.val.val g).val.val 1 = _
    rw [seededInducedLevel_value F ζ hζ t k A T hT U htU]
    simp [seedFibre, KPGlobalTorusFunctionData.deltaHalf]
  have hsmooth : r ∈ KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := ⟨RI, rfl⟩
  have hright (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U) : r.val (g * u.val) = r.val g := by
    rw [hr, hr]
    obtain ⟨v, hv, he⟩ := u.property
    let v' : U.toOpenSubgroup := ⟨v, hv⟩
    have hvu : v.val = u.val := he
    simpa only [v', hvu] using scalarSeed_right_level F ζ hζ t k A U htU g v'
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun q : (KPContFlatSourceRecipe.D F ζ hζ).K => fun g => r.val (g * q.val)))) := by
    have hre : r.val = scalarSeed F ζ hζ t k A := funext hr
    rw [hre]
    exact scalarSeed_raw_compact_orbit_finiteDimensional F ζ hζ t k A
  let v : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ) :=
    ⟨r, seed_sourceCore_mem_of_raw_compact_orbit F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ) r hsmooth U hright hfin⟩
  have hvU : v ∈ KPContFlatCommonLevelKernel.CommonLevel F ζ hζ U := by
    rw [KPContFlatCommonLevelKernel.commonLevel_eq_fixedPlus_of_le F ζ hζ U hUK]
    exact hright
  have hvK : v ∈ KPContFlatCommonLevelKernel.rightKInfinityFixed F ζ hζ := by
    intro g q
    change r.val _ = r.val g
    rw [hr, hr]
    exact scalarSeed_right_KInfinity F ζ hζ t k A g q
  let vs : KPContActualSphericalFlatStage.Stage F ζ hζ U := ⟨v, hvU, hvK⟩
  refine ⟨U, vs, le_rfl, hUK, ?_, ?_⟩
  · intro a c
    change r.val _ = _
    rw [hr, scalarSeed_arch_finite]
  · intro a c e
    change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e)⁻¹ * r.val _ = _
    rw [hr]
    exact seedFibre_arch_finite_all_torus F ζ hζ t k A a c e

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding

end

end
