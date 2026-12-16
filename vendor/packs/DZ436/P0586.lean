-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0523
public import DZ436.P0572
public import DZ436.P0567
public import DZ436.P0560
public import DZ436.P0503
public import DZ436.P0470
public import DZ436.P0549
public import DZ436.P0327
public import DZ436.P0556
public import DZ436.P0318
public import DZ436.P0545
public import DZ436.P0535
public import DZ436.P0468
public import DZ436.P0506
public import DZ436.P0499
public import DZ436.P0575
public import DZ436.P0326
public import DZ436.P0558
public import DZ436.P0518
public import DZ436.P0515

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Convolution.SourceSmoothness
section







noncomputable section
open MeasureTheory Filter Set Topology
open scoped NumberField Classical Topology Matrix.Norms.Elementwise
namespace DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.SourceSpatialRegularity
open KPSpatialSmoothing KPSpatialSmoothing.ArchKernel KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming arch_insertion_continuous → arch_insertion_continuous
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming rightConv_integrable → rightConv_integrable
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming rightConv_linear → rightConv_linear
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming rightConv_continuous → rightConv_continuous
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming globalLevel_le_finite → globalLevel_le_finite
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming arch_commutes_finite → arch_commutes_finite
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming actual_kernel_pointwise_approximation → actual_kernel_pointwise_approximation
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming actual_cover_of_torus_cosets → actual_cover_of_torus_cosets
open _root_.DedekindZetaZeroFree.KPSpatialSamplingClosure renaming covariant_smooth_approximation_closed → covariant_smooth_approximation_closed
open _root_.DedekindZetaZeroFree.KPSpatialCovariantOrbit renaming orbit_finiteDimensional → orbit_finiteDimensional
open _root_.DedekindZetaZeroFree.KPSpatialCovariantOrbit renaming orbit_stable → orbit_stable
open _root_.DedekindZetaZeroFree.KPSpatialCovariantOrbit renaming orbit_continuous → orbit_continuous
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming pgl_t2 → pgl_t2
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel renaming pgl_locallyCompact → pgl_locallyCompact
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
private theorem character_right_convolution_calculus
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (χ : actualC F ζ hζ →* ℂ)
    (J0 : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hnormalize : ∀ (k : D.K)
      (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J0),
      k.val⁻¹ * j.val * k.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J0)
    (μL : Measure (L F)) [μL.IsHaarMeasure]
    (μK : Measure D.K) [μK.IsHaarMeasure] [IsProbabilityMeasure μK]
    (b : ℕ → ContDiffBump (e0 F)) (hb : BumpSequence F μL b) :
  (∀ m (u v : KPLiteralRaw.G F ζ hζ → ℂ) (c : ℂ), Continuous u → Continuous v →
    rightConv F ζ hζ D μL μK (b m) (u + v) =
      rightConv F ζ hζ D μL μK (b m) u + rightConv F ζ hζ D μL μK (b m) v ∧
    rightConv F ζ hζ D μL μK (b m) (c • v) =
      c • rightConv F ζ hζ D μL μK (b m) v) ∧
  (∀ (v : CovariantSampling.V_J (actualC F ζ hζ)
        (KPGlobalTorusFunctionData.globalLevel F ζ hζ J0) χ), Continuous v.val →
    (∀ m g, Integrable (fun a : L F =>
      (kappa F ζ hζ D μL μK (b m) a : ℂ) *
      v.val (g * PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a)) μL) ∧
    (∀ m, Continuous (rightConv F ζ hζ D μL μK (b m) v.val)) ∧
    (∀ m, rightConv F ζ hζ D μL μK (b m) v.val ∈ CovariantSampling.V_J (actualC F ζ hζ)
        (KPGlobalTorusFunctionData.globalLevel F ζ hζ J0) χ) ∧
    (∀ m (k : D.K),
      rightConv F ζ hζ D μL μK (b m)
        ((CovariantSampling.rho_J (actualC F ζ hζ) D.K
          (KPGlobalTorusFunctionData.globalLevel F ζ hζ J0)
          χ hnormalize k v).val) =
        fun g => rightConv F ζ hζ D μL μK (b m) v.val (g * k.val)) ∧
    (∀ m (g : KPLiteralRaw.G F ζ hζ), ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => rightConv F ζ hζ D μL μK (b m) v.val
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)) (D0 F)) ∧
    (∀ g, Tendsto (fun m => rightConv F ζ hζ D μL μK (b m) v.val g)
      atTop (𝓝 (v.val g)))) := by
  obtain ⟨hmap, _, hk, _⟩ :=
    actual_compact_averaged_kernels F ζ hζ D μL μK b hb
  refine ⟨?_, ?_⟩
  · intro m u v c hu hv
    exact rightConv_linear F ζ hζ D μL μK (b m)
      (hk m).1 (hk m).2.2.1 u v c hu hv
  · intro v hv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m g
      exact rightConv_integrable F ζ hζ D μL μK (b m) v.val hv
        (hk m).1 (hk m).2.2.1 g
    · intro m
      exact rightConv_continuous F ζ hζ D μL μK (b m) v.val hv
        (hk m).1 (hk m).2.2.1
    · intro m
      constructor
      · intro c g
        simp only [rightConv, mul_assoc, v.property.1]
        simp_rw [mul_left_comm (kappa F ζ hζ D μL μK (b m) _ : ℂ) (χ c)]
        exact integral_const_mul _ _
      · intro j g
        unfold rightConv
        apply integral_congr_ae
        filter_upwards with a
        have hm := arch_commutes_finite F ζ hζ a
          ⟨j.val, globalLevel_le_finite F ζ hζ J0 j.property⟩
        rw [mul_assoc, ← hm, ← mul_assoc, v.property.2]
    · intro m k
      funext g
      simp only [rightConv, CovariantSampling.rho_J_apply]
      exact RightConvolution.conjugation_equivariance F ζ hζ μL
        (kappa F ζ hζ D μL μK (b m)) k.val (hmap k)
        (fun a => (hk m).2.2.2.2.2 k a) v.val g
    · intro m g
      let : IsTopologicalGroup (KPLiteralRaw.G F ζ hζ) :=
        (KPCubicCoverConstruction.adelic_topological_covers F ζ hζ).2.2.2.1
      obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
      let p := e.symm g
      have hg : g = PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ p.1 * p.2.val := by
        rw [← he]
        exact (e.apply_symm_apply g).symm
      have hf : Continuous (fun y : L F => v.val
          (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ y * p.2.val)) :=
        hv.comp ((arch_insertion_continuous F ζ hζ).mul continuous_const)
      have hd := RightConvolution.shifted_kernel_contDiffOn F μL
        (kappa F ζ hζ D μL μK (b m)) (hk m).1 (hk m).2.2.1 (hk m).2.1
        (fun y : L F => v.val
          (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ y * p.2.val)) hf p.1
      have hid : (fun z => rightConv F ζ hζ D μL μK (b m) v.val
          (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g)) =
          (fun z => ∫ y : L F,
            (kappa F ζ hζ D μL μK (b m) (p.1⁻¹ * (ell F z)⁻¹ * y) : ℂ) *
            v.val (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ y * p.2.val) ∂μL) := by
        funext z
        rw [hg]
        exact RightConvolution.left_chart_substitution F ζ hζ μL
          (kappa F ζ hζ D μL μK (b m)) v.val p.1 p.2 z
      rw [hid]
      exact hd
    · intro g
      exact actual_kernel_pointwise_approximation F ζ hζ D μL μK b hb v.val hv g

private theorem kfinite_raw_orbit
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (v : KPLiteralRaw.Functions F ζ hζ)
    (hv : KFinite F ζ hζ K v) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range (fun k : K => fun g => v (g * k.val)))) := by
  obtain ⟨S, hS, hvS, hstable⟩ := hv
  have hs : Submodule.span ℂ
      (Set.range (fun k : K => fun g => v (g * k.val))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hstable k v hvS
  let : FiniteDimensional ℂ S := hS
  exact FiniteDimensional.of_injective (Submodule.inclusion hs)
    (Submodule.inclusion_injective hs)

private theorem covariant_source_left_smooth
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (χ : actualC F ζ hζ →* ℂ)
    (v : KPLiteralRaw.Functions F ζ hζ)
    (hv : Continuous v)
    (hc : ∀ c : actualC F ζ hζ, ∀ g, v (c.val * g) = χ c * v g)
    (hf : KFinite F ζ hζ D.K v)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hJ : ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
      v (g * j.val) = v g) :
    ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => v (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  let : IsTopologicalGroup (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let : T2Space (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  let : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  let : LocallyCompactSpace D.K := inferInstance
  let : T2Space PGLComplex.Group := pgl_t2
  let : LocallyCompactSpace PGLComplex.Group := pgl_locallyCompact
  let : LocallyCompactSpace (L F) := by
    change LocallyCompactSpace (NumberField.InfinitePlace F → PGLComplex.Group)
    infer_instance
  let : T2Space (L F) := by
    change T2Space (NumberField.InfinitePlace F → PGLComplex.Group)
    infer_instance
  let μL : Measure (L F) := Measure.haar
  let μK : Measure D.K := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts D.K)
  let : μL.IsHaarMeasure := inferInstance
  let : μK.IsHaarMeasure := inferInstance
  let : IsProbabilityMeasure μK := ⟨Measure.haarMeasure_self⟩
  obtain ⟨J0, n, r, hle, hn, htorus⟩ :=
    actual_normalized_torus_finite_cover F ζ hζ D J
  have hcover := actual_cover_of_torus_cosets F ζ hζ D J0 n r hn htorus
  let C := actualC F ζ hζ
  let JG := KPGlobalTorusFunctionData.globalLevel F ζ hζ J0
  let ρ := CovariantSampling.rho_J C D.K JG χ hn
  let u : CovariantSampling.V_J C JG χ := ⟨v, hc,
    fun j g => hJ g ⟨j.val, hle j.property⟩⟩
  let W := Submodule.span ℂ (Set.range (fun k : D.K => ρ k u))
  let : FiniteDimensional ℂ W := orbit_finiteDimensional C D.K JG χ hn u
    (kfinite_raw_orbit F ζ hζ D.K v hf)
  let τ := ρ.subrepresentation W (orbit_stable C D.K JG χ hn u)
  let incl : τ.IntertwiningMap ρ :=
    W.subtype.intertwiningMap_of_isIntertwiningMap τ ρ (fun _ _ => rfl)
  have hwc (w : W) : Continuous w.val.val := orbit_continuous C D.K JG χ hn u hv w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, b, hb⟩ :=
    actual_chart_bridge_and_normalized_bumps F ζ hζ μL
  obtain ⟨hlin, hcal⟩ :=
    character_right_convolution_calculus F ζ hζ D χ J0 hn μL μK b hb
  let Lm : ℕ → W →ₗ[ℂ] CovariantSampling.V_J C JG χ := fun m => {
    toFun := fun w => ⟨rightConv F ζ hζ D μL μK (b m) w.val.val,
      (hcal w.val (hwc w)).2.2.1 m⟩
    map_add' := by
      intro w y
      apply Subtype.ext
      exact (hlin m w.val.val y.val.val 1 (hwc w) (hwc y)).1
    map_smul' := by
      intro c w
      apply Subtype.ext
      exact (hlin m w.val.val w.val.val c (hwc w) (hwc w)).2 }
  let tm : ℕ → τ.IntertwiningMap ρ := fun m =>
    (Lm m).intertwiningMap_of_isIntertwiningMap τ ρ (by
      intro k w
      apply Subtype.ext
      exact (hcal w.val (hwc w)).2.2.2.1 m k)
  let w0 : W := ⟨u, by
    have he : ρ 1 u = u := by rw [map_one]; rfl
    rw [← he]
    exact Submodule.subset_span ⟨1, rfl⟩⟩
  have hcov : ∀ g : KPLiteralRaw.G F ζ hζ,
      ∃ (i : Fin n) (c : C) (k : D.K) (j : JG),
        g = c.val * (r i).val * k.val * j.val := by
    intro g
    obtain ⟨i, h, x, k, j, he⟩ := hcover g
    exact ⟨i, ⟨h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x,
      (mem_actualC_iff F ζ hζ _).mpr ⟨h, x, rfl⟩⟩, k, j, he⟩
  exact covariant_smooth_approximation_closed C D.K JG χ n (fun i => (r i).val)
    hcov hn τ (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ)
    (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) incl tm
    (fun m w g => (hcal w.val (hwc w)).2.2.2.2.1 m g) w0
    (fun g => (hcal u hv).2.2.2.2.2 g)

 theorem covariant_source_smooth
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (χ : actualC F ζ hζ →* ℂ)
    (v : KPLiteralRaw.Functions F ζ hζ)
    (hv : Continuous v)
    (hc : ∀ c : actualC F ζ hζ, ∀ g, v (c.val * g) = χ c * v g)
    (hf : KFinite F ζ hζ D.K v)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hJ : ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
      v (g * j.val) = v g) : Smooth F ζ hζ v := by
  refine ⟨hv, ?_, ⟨J, fun g u hu => hJ g ⟨u, hu⟩⟩⟩
  intro g
  apply contDiffOn_of_locally_contDiffOn
  intro x₀ hx₀
  obtain ⟨O, q, hO, hxO, hq, hqO, heq⟩ :=
    KPLiteralChamber.literal_right_to_left_chart_local_transition
      F ζ hζ g x₀ hx₀
  refine ⟨O, hO, hxO, ?_⟩
  have hb := covariant_source_left_smooth F ζ hζ D χ v hv hc hf J hJ
    (g * KPGlobalResidualConstruction.archChart F ζ hζ x₀)
  have hcomp := hb.comp hq hqO
  apply (hcomp.congr (fun x hx => ?_)).mono Set.inter_subset_right
  rw [heq x hx]
  rfl

open KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage
local instance (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NormalizedFiniteSource renaming sourceChi → sourceChi
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NormalizedFiniteSource renaming source_covariant → source_covariant

end DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.SourceSpatialRegularity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Convolution.ProjectedFlatExpansion
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion
open KPLiteralRaw
open KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NormalizedFiniteSource renaming target_subgroup_eq → target_subgroup_eq
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NormalizedFiniteSource renaming sourceH → sourceH
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NormalizedFiniteSource renaming sourceChi → sourceChi
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NormalizedFiniteSource renaming sourceChi_hN → sourceChi_hN
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NormalizedFiniteSource renaming source_covariant → source_covariant
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NormalizedFiniteSource renaming normalized_entire_finite_expansion → normalized_entire_finite_expansion
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.SourceSpatialRegularity renaming covariant_source_smooth → covariant_source_smooth
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming normalized_multiplier → normalized_multiplier
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming cToBorel → cToBorel
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

 theorem kfinite_add
    (K : Subgroup (G F ζ hζ)) (f v : Functions F ζ hζ)
    (hf : KFinite F ζ hζ K f) (hv : KFinite F ζ hζ K v) :
    KFinite F ζ hζ K (f + v) := by
  obtain ⟨S, hS, hfS, hSinv⟩ := hf
  obtain ⟨T, hT, hvT, hTinv⟩ := hv
  let := hS
  let := hT
  refine ⟨S ⊔ T, inferInstance, Submodule.add_mem_sup hfS hvT, ?_⟩
  intro k w hw
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hw
  exact Submodule.add_mem_sup (hSinv k s hs) (hTinv k t ht)

 theorem kfinite_smul
    (K : Subgroup (G F ζ hζ)) (f : Functions F ζ hζ)
    (hf : KFinite F ζ hζ K f) (c : ℂ) :
    KFinite F ζ hζ K (c • f) := by
  obtain ⟨S, hS, hfS, hSinv⟩ := hf
  exact ⟨S, hS, S.smul_mem c hfS, hSinv⟩

 def reweight (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (s : ℂ) : Functions F ζ hζ →ₗ[ℂ] Functions F ζ hζ where
  toFun v g := Complex.exp (s * alpha F ζ hζ K hK g) * v g
  map_add' := by intros; ext g; simp [mul_add]
  map_smul' := by intros; ext g; simp [mul_left_comm]

 def parameterChi (s : ℂ) : KPSpatialSmoothing.actualC F ζ hζ →* ℂ where
  toFun c := (KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
    (sourceH F ζ hζ c).val : ℂ) * sourceChi F ζ hζ c
  map_one' := by simp
  map_mul' := by intros; simp only [map_mul, Subgroup.coe_mul, Units.val_mul]; ring

private theorem sourceH_hN (r : (KPSpatialSmoothing.P0 F ζ hζ).H)
    (x : KPAdeles F) (c : KPSpatialSmoothing.actualC F ζ hζ)
    (he : c.val = r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) :
    sourceH F ζ hζ c = (MulEquiv.subgroupCongr (target_subgroup_eq F ζ hζ)) r := by
  have hh : KPSpatialSmoothing.actualHCoordinate F ζ hζ c = r := by
    have hb : cToBorel F ζ hζ c =
      ActualBorelRetraction.torusInBorel F ζ hζ r.val *
      ActualBorelRetraction.rootInBorel F ζ hζ (Multiplicative.ofAdd x) := Subtype.ext he
    apply Subtype.ext
    change ActualBorelRetraction.retraction F ζ hζ _ = r.val
    rw [hb, map_mul, ActualBorelRetraction.retraction_torus,
      ActualBorelRetraction.retraction_root, mul_one]
  change (MulEquiv.subgroupCongr (target_subgroup_eq F ζ hζ))
    (KPSpatialSmoothing.actualHCoordinate F ζ hζ c) = _
  rw [hh]

private theorem reweight_covariant
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (v : Functions F ζ hζ)
    (hv : ∀ c : KPSpatialSmoothing.actualC F ζ hζ, ∀ g,
      v (c.val * g) = sourceChi F ζ hζ c * v g)
    (s : ℂ) (c : KPSpatialSmoothing.actualC F ζ hζ) (g : G F ζ hζ) :
    reweight F ζ hζ K hK s v (c.val * g) =
      parameterChi F ζ hζ s c * reweight F ζ hζ K hK s v g := by
  obtain ⟨r, x, he⟩ := (KPSpatialSmoothing.mem_actualC_iff F ζ hζ c.val).mp c.property
  change Complex.exp (s * alpha F ζ hζ K hK (c.val * g)) * v (c.val * g) = _
  rw [hv]
  have hew : Complex.exp (s * alpha F ζ hζ K hK (c.val * g)) =
      (KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
        (sourceH F ζ hζ c).val : ℂ) * Complex.exp (s * alpha F ζ hζ K hK g) := by
    rw [sourceH_hN F ζ hζ r x c he, he]
    rw [alpha_borel, mul_add, Complex.exp_add]
    rfl
  rw [hew]
  change _ = (↑(KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
    (sourceH F ζ hζ c).val) * sourceChi F ζ hζ c) *
      (Complex.exp (s * alpha F ζ hζ K hK g) * v g)
  ring

private theorem reweight_continuous
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (s : ℂ) (v : Functions F ζ hζ) (hv : Continuous v) :
    Continuous (reweight F ζ hζ K hK s v) := by
  have ha : Continuous (alpha F ζ hζ K hK) :=
    Complex.continuous_ofReal.comp
      (KPLiteralChamber.JointProfile.literal_log_modulus_continuous F ζ hζ K hK)
  exact ((continuous_const.mul ha).cexp).mul hv

private theorem reweight_kfinite
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (s : ℂ) (v : Functions F ζ hζ) (hv : KFinite F ζ hζ K v) :
    KFinite F ζ hζ K (reweight F ζ hζ K hK s v) := by
  obtain ⟨S, hS, hvS, hSinv⟩ := hv
  let := hS
  let L := (reweight F ζ hζ K hK s).comp S.subtype
  refine ⟨L.range, Module.Finite.range L, ⟨⟨v, hvS⟩, rfl⟩, ?_⟩
  intro k u hu
  obtain ⟨w, rfl⟩ := hu
  refine ⟨⟨rightAction F ζ hζ k.val w.val, hSinv k w.val w.property⟩, ?_⟩
  ext g
  change Complex.exp (s * alpha F ζ hζ K hK g) * w.val (g * k.val) =
    Complex.exp (s * alpha F ζ hζ K hK (g * k.val)) * w.val (g * k.val)
  rw [alpha_right_compact]

private theorem normalized_source_span_properties
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ) (h : C(K, ℂ))
    (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ v ∈ Submodule.span ℂ
        (Set.range (fun s : ℂ => source F ζ hζ K hK μ f a s h)),
        Continuous v ∧
        (∀ c : KPSpatialSmoothing.actualC F ζ hζ, ∀ g,
          v (c.val * g) = sourceChi F ζ hζ c * v g) ∧
        (∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
          v (g * u) = v g) ∧ KFinite F ζ hζ K v := by
  obtain ⟨J, hJ⟩ := CommonLevel.source_uniform_level F ζ hζ K hK f a
  refine ⟨J, ?_⟩
  intro v hv
  apply Submodule.span_induction (p := fun v _ => Continuous v ∧
      (∀ c : KPSpatialSmoothing.actualC F ζ hζ, ∀ g,
        v (c.val * g) = sourceChi F ζ hζ c * v g) ∧
      (∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
        v (g * u) = v g) ∧ KFinite F ζ hζ K v) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨s, rfl⟩
    exact ⟨source_continuous F ζ hζ K hK μ f a s h,
      source_covariant F ζ hζ K hK μ f a s h,
      hJ μ s h, normalized_source_kfinite F ζ hζ K hK μ f a s h hh⟩
  · refine ⟨continuous_const, ?_, ?_, ?_⟩
    · intro c g; simp
    · intro g u hu; simp
    · exact ⟨⊥, inferInstance, Submodule.zero_mem _, fun k w hw => by
        rw [Submodule.mem_bot] at hw ⊢
        rw [hw, map_zero]⟩
  · intro u v hu hv hu' hv'
    rcases hu' with ⟨huc, hucov, huJ, hufin⟩
    rcases hv' with ⟨hvc, hvcov, hvJ, hvfin⟩
    refine ⟨huc.add hvc, ?_, ?_, kfinite_add F ζ hζ K u v hufin hvfin⟩
    · intro c g; simp only [Pi.add_apply, hucov, hvcov, mul_add]
    · intro g j hj; simp only [Pi.add_apply, huJ g j hj, hvJ g j hj]
  · intro z v hv hv'
    rcases hv' with ⟨hvc, hvcov, hvJ, hvfin⟩
    refine ⟨continuous_const.mul hvc, ?_, ?_, kfinite_smul F ζ hζ K v hvfin z⟩
    · intro c g; simp only [Pi.smul_apply, smul_eq_mul, hvcov]; ring
    · intro g j hj; simp only [Pi.smul_apply, hvJ g j hj]

private theorem reweight_uniform_level
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (v : Functions F ζ hζ)
    (hv : ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
      v (g * u) = v g) :
    ∃ J' : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ s g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J'),
        reweight F ζ hζ K hK s v (g * j.val) =
          reweight F ζ hζ K hK s v g := by
  let D := KPLiteralChamber.literalIwasawa F ζ hζ K hK
  obtain ⟨U, hU⟩ :=
    KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps.exists_iwasawaNorm_right_level D
  let J' : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨J.toOpenSubgroup ⊓ U.toOpenSubgroup,
      J.isCompact.inter_right U.toOpenSubgroup.isClosed⟩
  refine ⟨J', ?_⟩
  intro s g j
  have hJ : j.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J :=
    Subgroup.map_mono (by dsimp [J']; exact inf_le_left) j.property
  have hU' : j.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    Subgroup.map_mono (by dsimp [J']; exact inf_le_right) j.property
  change Complex.exp (s * alpha F ζ hζ K hK (g * j.val)) * v (g * j.val) =
    Complex.exp (s * alpha F ζ hζ K hK g) * v g
  rw [hv g j.val hJ]
  unfold alpha
  rw [hU g ⟨j.val, hU'⟩]

private theorem reweight_mem_flat
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (v : Functions F ζ hζ) (hv : Continuous v)
    (hc : ∀ c : KPSpatialSmoothing.actualC F ζ hζ, ∀ g,
      v (c.val * g) = sourceChi F ζ hζ c * v g)
    (hf : KFinite F ζ hζ K v)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hJ : ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
      v (g * u) = v g) :
    (∀ s, Induced F ζ hζ s (reweight F ζ hζ K hK s v)) ∧
    (∀ s (t : KPGlobalTorusFunctionData.E F ζ hζ) (k : K),
      reweight F ζ hζ K hK s v (t.val * k.val) =
        KPGlobalExceptionalParameter.realLogPower
          (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) s *
          reweight F ζ hζ K hK 0 v (t.val * k.val)) ∧
    KFinite F ζ hζ K (reweight F ζ hζ K hK 0 v) := by
  obtain ⟨J', hJ'⟩ := reweight_uniform_level F ζ hζ K hK J v hJ
  refine ⟨?_, ?_, reweight_kfinite F ζ hζ K hK 0 v hf⟩
  · intro s
    refine ⟨covariant_source_smooth F ζ hζ
      (KPLiteralChamber.literalIwasawa F ζ hζ K hK) (parameterChi F ζ hζ s)
      (reweight F ζ hζ K hK s v) (reweight_continuous F ζ hζ K hK s v hv)
      (reweight_covariant F ζ hζ K hK v hc s)
      (reweight_kfinite F ζ hζ K hK s v hf) J' (hJ' s), ?_⟩
    intro r x g
    let e := MulEquiv.subgroupCongr (target_subgroup_eq F ζ hζ)
    let u : (KPSpatialSmoothing.P0 F ζ hζ).H := e.symm r
    have hu : u.val.val = r.val.val := rfl
    let c : KPSpatialSmoothing.actualC F ζ hζ :=
      ⟨r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x,
        (KPSpatialSmoothing.mem_actualC_iff F ζ hζ _).mpr ⟨u, x, rfl⟩⟩
    have hχ : parameterChi F ζ hζ s c =
        KPGlobalExceptionalParameter.realLogPower
          (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1 / 2 + s) *
        (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) := by
      change (KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ s
        (sourceH F ζ hζ c).val : ℂ) * sourceChi F ζ hζ c = _
      rw [sourceH_hN F ζ hζ u x c rfl, sourceChi_hN F ζ hζ u x c rfl,
        normalized_multiplier F ζ hζ s r.val]
      change KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s r.val *
          (KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val *
            (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ)) = _
      ring
    have h := reweight_covariant F ζ hζ K hK v hc s c g
    rw [hχ] at h
    exact h
  · intro s t k
    change Complex.exp (s * alpha F ζ hζ K hK (t.val * k.val)) * v (t.val * k.val) = _
    have hn : KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
        (KPLiteralChamber.literalIwasawa F ζ hζ K hK) (t.val * k.val) =
          KPGlobalTorusFunctionData.delta F ζ hζ t := by
      have h := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_formula F ζ hζ
        (KPLiteralChamber.literalIwasawa F ζ hζ K hK) t 0 k
      have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
        (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
      simpa only [hN, mul_one] using h
    simp only [reweight, LinearMap.coe_mk, AddHom.coe_mk, alpha, hn,
      zero_mul, Complex.exp_zero, one_mul, KPGlobalExceptionalParameter.realLogPower]

 theorem projected_family_finite_flat_expansion
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ) (h : C(K, ℂ))
    (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    ∃ (n : ℕ) (b : Fin n → Flat F ζ hζ K) (c : Fin n → ℂ → ℂ),
      (∀ j, AnalyticOnNhd ℂ (c j) Set.univ) ∧
      ∀ s g, (∫ k : K, h k * f.val s (g * k.val * a) ∂μ) =
        ∑ j, c j s * (b j).val s g := by
  obtain ⟨J, hJ⟩ := normalized_source_span_properties F ζ hζ K hK μ f a h hh
  obtain ⟨n, v, c, hv, hc, he⟩ :=
    normalized_entire_finite_expansion F ζ hζ K hK μ f a h hh
  let b : Fin n → Flat F ζ hζ K := fun j =>
    ⟨fun s => reweight F ζ hζ K hK s (v j),
      reweight_mem_flat F ζ hζ K hK (v j) (hJ _ (hv j)).1
        (hJ _ (hv j)).2.1 (hJ _ (hv j)).2.2.2 J (hJ _ (hv j)).2.2.1⟩
  refine ⟨n, b, c, hc, ?_⟩
  intro s g
  have hEq := congrArg (fun v : Functions F ζ hζ => reweight F ζ hζ K hK s v g) (he s)
  have hn : reweight F ζ hζ K hK s (source F ζ hζ K hK μ f a s h) g =
      ∫ k : K, h k * f.val s (g * k.val * a) ∂μ := by
    change Complex.exp (s * alpha F ζ hζ K hK g) *
      (Complex.exp (-s * alpha F ζ hζ K hK g) * _) = _
    rw [← mul_assoc, ← Complex.exp_add]
    simp

  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b,
    LinearMap.sum_apply, hn] using hEq

end DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.TensorProducts.FlatSectionsAndResidues
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.TensorActionSource
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_zero → smooth_zero
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_smul → smooth_smul
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming finite_level_exists → finite_level_exists
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion renaming kfinite_add → kfinite_add
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion renaming kfinite_smul → kfinite_smul
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def literalFlatModule (K : Subgroup (G F ζ hζ)) :
    Submodule ℂ (ℂ → Functions F ζ hζ) where
  carrier := {f | (∀ s, Induced F ζ hζ s (f s)) ∧
    (∀ s (t : KPGlobalTorusFunctionData.E F ζ hζ) (k : K),
      f s (t.val * k.val) = KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) s *
        f 0 (t.val * k.val)) ∧ KFinite F ζ hζ K (f 0)}
  zero_mem' := by
    obtain ⟨U⟩ := finite_level_exists F ζ hζ
    refine ⟨fun s => ⟨smooth_zero F ζ hζ U, ?_⟩, ?_, ?_⟩
    · intros; simp
    · intros; simp
    · exact ⟨⊥, inferInstance, Submodule.zero_mem _, fun k v hv => by
        rw [Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero]⟩
  add_mem' := by
    rintro f g ⟨hf, hff, hfk⟩ ⟨hg, hgf, hgk⟩
    refine ⟨fun s => ⟨smooth_add F ζ hζ _ _ (hf s).1 (hg s).1, ?_⟩,
      ?_, kfinite_add F ζ hζ K _ _ hfk hgk⟩
    · intro r x a
      simp only [Pi.add_apply, (hf s).2 r x a, (hg s).2 r x a]
      ring
    · intro s t k
      simp only [Pi.add_apply, hff s t k, hgf s t k]
      ring
  smul_mem' := by
    rintro c f ⟨hf, hff, hfk⟩
    refine ⟨fun s => ⟨smooth_smul F ζ hζ c _ (hf s).1, ?_⟩,
      ?_, kfinite_smul F ζ hζ K _ hfk c⟩
    · intro r x a
      simp only [Pi.smul_apply, smul_eq_mul, (hf s).2 r x a]
      ring
    · intro s t k
      simp only [Pi.smul_apply, smul_eq_mul, hff s t k]
      ring

abbrev asLiteralFlat {K : Subgroup (G F ζ hζ)} (f : literalFlatModule K) : Flat F ζ hζ K := f

def literalFlatZero (K : Subgroup (G F ζ hζ)) :
    literalFlatModule K →ₗ[ℂ] Functions F ζ hζ :=
  (LinearMap.proj (0 : ℂ)).comp (literalFlatModule K).subtype

theorem literalFlatZero_injective {K : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) : Function.Injective (literalFlatZero K) := by
  intro f g h
  apply Subtype.ext
  funext z x
  have he := KPLiteralTensorEquivariance.FiniteClearedCovariance.flat_finite_combination_of_zero
    F ζ hζ K hK (asLiteralFlat f) 1 (fun _ => 1) (fun _ => asLiteralFlat g)
    (by
      intro x
      simp only [Fin.sum_univ_one, one_mul]
      exact congrFun h x) z x
  simpa using he

def literalFlatResidue {K : Subgroup (G F ζ hζ)} (hK : IwasawaCompact F ζ hζ K)
    (E N : Flat F ζ hζ K → ℂ → Functions F ζ hζ)
    (hg : ExceptionalGerm F ζ hζ K E N)
    (hm : ∀ f g, MeromorphicOn (fun z => E f z g) KPContinuation.spectralDomain) :
    literalFlatModule K →ₗ[ℂ] Functions F ζ hζ where
  toFun f := N (asLiteralFlat f) 0
  map_add' f g := by
    funext x
    let v : Fin 2 → Flat F ζ hζ K := ![asLiteralFlat f, asLiteralFlat g]
    have ht := literal_cleared_finite_transfer E N hg hm (asLiteralFlat (f + g)) v
      (fun _ _ => 1) (fun _ => analyticOnNhd_const) 1 (by
        intro z hz a
        simp_rw [hg.1 _ z hz]
        unfold eisenstein
        simp only [mul_one]
        have hs := Summable.tsum_add
          (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK (asLiteralFlat f) z hz a)
          (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK (asLiteralFlat g) z hz a)
        simpa [v, Fin.sum_univ_two, asLiteralFlat] using hs) x
    simpa [v, Fin.sum_univ_two] using ht
  map_smul' c f := by
    funext x
    have ht := literal_cleared_finite_transfer E N hg hm (asLiteralFlat (c • f))
      (fun _ : Fin 1 => asLiteralFlat f) (fun _ _ => c)
      (fun _ => analyticOnNhd_const) 1 (by
        intro z hz a
        simp_rw [hg.1 _ z hz]
        unfold eisenstein
        simp only [mul_one, Fin.sum_univ_one]
        exact tsum_mul_left) x
    simpa using ht

end DedekindZetaZeroFree.FourierContinuation.TensorActionSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.FiniteSphericalSpan
section








noncomputable section
namespace DedekindZetaZeroFree.SharedSource
open MomentSources
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_zero → smooth_zero
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_smul → smooth_smul
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion renaming kfinite_add → kfinite_add
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion renaming kfinite_smul → kfinite_smul
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}

def flatScalarStage (Q : AdmissibleFlatSources R) : Submodule ℂ (Functions R) :=
  Submodule.span ℂ (Set.range (fun v => (Q.flat v).val 0))

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Convolution.ProjectedChamberInterchange
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ProjectedChamberComparison
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion renaming projected_family_finite_flat_expansion → projected_family_finite_flat_expansion
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

private theorem projected_chamber_interchange
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a g : G F ζ hζ) (h : C(K, ℂ))
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) :
    (∫ k : K, h k * eisenstein F ζ hζ K f s (g * k.val * a) ∂μ) =
      ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
        ∫ k : K, h k * f.val s (rationalLift F ζ hζ (Quotient.out c) * g * k.val * a) ∂μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  let : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let : Countable (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  let : Countable (Matrix.GeneralLinearGroup (Fin 2) F) := Units.val_injective.countable
  let : Countable (Matrix.ProjGenLinGroup (Fin 2) F) := Matrix.ProjGenLinGroup.mk_surjective.countable
  let o : K → G F ζ hζ := fun k => g * k.val * a
  have ho : Continuous o := (continuous_const.mul continuous_subtype_val).mul continuous_const
  obtain ⟨b, hb, hbound⟩ := KPLiteralChamber.chamber_scalar_compact_majorants
    F ζ hζ K hK f {s} (isCompact_singleton) (by simpa using hs)
    (Set.range o) (isCompact_range ho)
  let A : KPChamberBruhatTwoCells.RationalQuotient F → K → ℂ := fun c k =>
    h k * f.val s (rationalLift F ζ hζ (Quotient.out c) * g * k.val * a)
  have hAi (c) : Integrable (A c) μ := by
    exact (h.continuous.mul ((f.property.1 s).1.1.comp
      ((continuous_const.mul continuous_subtype_val).mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hA_bound (c) (k : K) : ‖A c k‖ ≤ ‖h‖ * |b c| := by
    rw [norm_mul]
    apply mul_le_mul (h.norm_coe_le_norm k) _ (norm_nonneg _) (norm_nonneg _)
    have hbnd := hbound c s (Set.mem_singleton s) (o k) ⟨k, rfl⟩
    have hbnd' : ‖f.val s (rationalLift F ζ hζ (Quotient.out c) * g * k.val * a)‖ ≤ b c := by
      simpa only [o, mul_assoc] using hbnd
    exact hbnd'.trans (le_abs_self _)
  have hsum : Summable (fun c => ∫ k : K, ‖A c k‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun c => integral_nonneg (fun k => norm_nonneg _))
      (fun c => ?_) (hb.abs.mul_left ‖h‖)
    have hi := integral_mono_of_nonneg (Eventually.of_forall (fun k => norm_nonneg _)) (integrable_const (μ := μ) (‖h‖ * |b c|))
      (Eventually.of_forall (hA_bound c))
    simpa using hi
  have hi := integral_tsum_of_summable_integral_norm hAi hsum
  calc
    (∫ k : K, h k * eisenstein F ζ hζ K f s (g * k.val * a) ∂μ) =
        ∫ k : K, ∑' c, A c k ∂μ := by
      apply integral_congr_ae
      filter_upwards with k
      change h k * (∑' c, f.val s
        (rationalLift F ζ hζ (Quotient.out c) * (g * k.val * a))) =
        ∑' c, h k * f.val s
          (rationalLift F ζ hζ (Quotient.out c) * g * k.val * a)
      rw [← tsum_mul_left]
      congr 1
      funext c
      congr 1
      group
    _ = _ := hi.symm

 theorem finite_flat_projected_chamber
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ) (h : C(K, ℂ))
    (n : ℕ) (v : Fin n → Flat F ζ hζ K) (c : Fin n → ℂ → ℂ)
    (he : ∀ s g, (∫ k : K, h k * f.val s (g * k.val * a) ∂μ) =
      ∑ j, c j s * (v j).val s g)
    (s : ℂ) (hs : (1 : ℝ) / 3 < s.re) (g : G F ζ hζ) :
    (∫ k : K, h k * eisenstein F ζ hζ K f s (g * k.val * a) ∂μ) =
      ∑ j, c j s * eisenstein F ζ hζ K (v j) s g := by
  rw [projected_chamber_interchange F ζ hζ K hK μ f a g h s hs]
  have hsub : (fun q : KPChamberBruhatTwoCells.RationalQuotient F =>
      ∫ k : K, h k * f.val s
        (rationalLift F ζ hζ (Quotient.out q) * g * k.val * a) ∂μ) =
      (fun q => ∑ j, c j s * (v j).val s
        (rationalLift F ζ hζ (Quotient.out q) * g)) := by
    funext q
    exact he s (rationalLift F ζ hζ (Quotient.out q) * g)
  rw [hsub]
  rw [Summable.tsum_finsetSum (fun j _ =>
    (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK (v j) s hs g).mul_left (c j s))]
  exact Finset.sum_congr rfl (fun j _ => tsum_mul_left)

end DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ProjectedChamberComparison

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ScalarSections.FlatInsertion
section









noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages ThetaExpansion MomentSources
open KPGlobalTorusFunctionData KPGlobalExceptionalParameter TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

 theorem height_borel (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) (g : Group R) :
    iwasawaLogHeight R ((t.val * N F ζ hζ x) * g) =
      Real.log ((delta F ζ hζ t : NNReal) : ℝ) + iwasawaLogHeight R g := by
  unfold iwasawaLogHeight
  rw [KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul]
  simp only [Units.val_mul, NNReal.coe_mul]
  exact Real.log_mul (by exact_mod_cast Units.ne_zero _) (by exact_mod_cast Units.ne_zero _)

 theorem height_compact (g : Group R) (k : fullProductCompact R) :
    iwasawaLogHeight R (g * k.val) = iwasawaLogHeight R g := by
  unfold iwasawaLogHeight
  rw [KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_right_compact]

 theorem height_one : iwasawaLogHeight R 1 = 0 := by
  unfold iwasawaLogHeight
  have h := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_compact F ζ hζ
    (fullProductIwasawaData R) (1 : fullProductCompact R)
  change KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (fullProductIwasawaData R) 1 = 1 at h
  rw [h]; simp

 def refinedLevel (J : FiniteLevel F ζ hζ) : FiniteLevel F ζ hζ :=
  let L := EisensteinReferenceSections.SourceLevels.level F ζ hζ P C
  ⟨J.toOpenSubgroup ⊓ L.toOpenSubgroup, J.isCompact.inter_right L.toOpenSubgroup.isClosed⟩

 theorem refinedLevel_le (J : FiniteLevel F ζ hζ) :
    globalLevel F ζ hζ (refinedLevel R P C J) ≤ fullProductCompact R := by
  apply le_trans (Subgroup.map_mono (show (refinedLevel R P C J).toOpenSubgroup.toSubgroup ≤
    (EisensteinReferenceSections.SourceLevels.level F ζ hζ P C).toOpenSubgroup.toSubgroup from inf_le_right))
  change globalLevel F ζ hζ (EisensteinReferenceSections.SourceLevels.level F ζ hζ P C) ≤ fullProductCompact R
  rw [EisensteinReferenceSections.SourceLevels.globalLevel_eq]
  exact EisensteinReferenceSections.SourceLevels.refined_compact_le R P C

def scalarTwist (f : Functions R) (z : ℂ) : Functions R :=
  fun g => Complex.exp (z * (iwasawaLogHeight R g : ℂ)) * f g

@[simp] theorem scalarTwist_zero (f : Functions R) : scalarTwist R f 0 = f := by
  funext g
  simp [scalarTwist]

include P C

 theorem scalarTwist_induced (f : Functions R)
    (hf : KPLiteralRaw.Induced F ζ hζ 0 f) (z : ℂ) :
    KPLiteralRaw.Induced F ζ hζ z (scalarTwist R f z) := by
  obtain ⟨J, hJ⟩ := hf.1.2.2
  refine ⟨⟨?_, ?_, refinedLevel R P C J, ?_⟩, ?_⟩
  · exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (HeightGeometry.height_continuous R))).cexp).mul hf.1.1
  · intro g
    exact ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (HeightGeometry.height_right_chart_smooth R g))).cexp).mul (hf.1.2.1 g)
  · intro g u hu
    unfold scalarTwist
    rw [height_compact R g ⟨u, refinedLevel_le R P C J hu⟩,
      hJ g u (Subgroup.map_mono inf_le_left hu)]
  · intro r x g
    unfold scalarTwist
    rw [height_borel, hf.2 r x g]
    unfold realLogPower
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    simp only [add_zero]
    rw [show (1 / 2 + z) * (Real.log ((delta F ζ hζ r.val : NNReal) : ℝ) : ℂ) =
      z * (Real.log ((delta F ζ hζ r.val : NNReal) : ℝ) : ℂ) +
      (1 / 2) * (Real.log ((delta F ζ hζ r.val : NNReal) : ℝ) : ℂ) by ring,
      Complex.exp_add]
    ring

 theorem scalarTwist_flat (f : Functions R)
    (hf : KPLiteralRaw.Induced F ζ hζ 0 f)
    (hk : KPLiteralRaw.KFinite F ζ hζ (fullProductCompact R) f) :
    scalarTwist R f ∈ literalFlatModule (fullProductCompact R) := by
  refine ⟨scalarTwist_induced R P C f hf, ?_, ?_⟩
  · intro z t k
    have hN : N F ζ hζ 0 = 1 := (Nhom F ζ hζ).map_one
    have hk : iwasawaLogHeight R k.val = 0 := by
      simpa [height_one R] using height_compact R 1 k
    have ht := height_borel R t 0 k.val
    simp only [hN, mul_one, hk, add_zero] at ht
    rw [scalarTwist_zero]
    simp only [scalarTwist, ht, realLogPower]
  · rwa [scalarTwist_zero]

def coreFlatInsertion :
    RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) →ₗ[ℂ]
      literalFlatModule (fullProductCompact R) where
  toFun x := ⟨scalarTwist R (quotientCoreEvaluator R.A P C x), scalarTwist_flat R P C _
    (quotientCoreEvaluator_induced R.A P C x) (quotientCoreEvaluator_kFinite R P C x)⟩
  map_add' x y := by
    apply Subtype.ext
    funext z g
    change Complex.exp _ * (quotientCoreEvaluator R.A P C (x + y) g) =
      Complex.exp _ * quotientCoreEvaluator R.A P C x g +
        Complex.exp _ * quotientCoreEvaluator R.A P C y g
    rw [map_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    apply Subtype.ext
    funext z g
    change Complex.exp _ * (quotientCoreEvaluator R.A P C (c • x) g) =
      c * (Complex.exp _ * quotientCoreEvaluator R.A P C x g)
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    ring

@[simp] theorem coreFlatInsertion_zero
    (x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)) :
    (coreFlatInsertion R P C x).val 0 = quotientCoreEvaluator R.A P C x :=
  scalarTwist_zero R _

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ZeroProfiles.FiniteCovariance
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.TensorActionSource
open KPLiteralRaw
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {K : Subgroup (G F ζ hζ)}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

abbrev literalZeroProfiles (K : Subgroup (G F ζ hζ)) := (literalFlatZero K).range

def literalZeroProfileEquiv (hK : IwasawaCompact F ζ hζ K) :
    literalFlatModule K ≃ₗ[ℂ] literalZeroProfiles K :=
  LinearEquiv.ofInjective (literalFlatZero K) (literalFlatZero_injective hK)

@[simp] theorem literalZeroProfileEquiv_val (hK : IwasawaCompact F ζ hζ K)
    (f : literalFlatModule K) :
    (literalZeroProfileEquiv hK f).val = f.val 0 := rfl

theorem literalZeroProfiles_finite_mem (hK : IwasawaCompact F ζ hζ K)
    (q : KPFinitePlace F) (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (f : literalZeroProfiles K) :
    rightAction F ζ hζ
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a))
      f.val ∈ literalZeroProfiles K := by
  obtain ⟨u, hu⟩ := f.property
  obtain ⟨n, c, v, hv⟩ :=
    KPLiteralTensorEquivariance.FiniteClearedCovariance.finite_translate_exponential_expansion
      F ζ hζ K hK (asLiteralFlat u) q a
  have he : rightAction F ζ hζ
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)) f.val =
      ∑ i, (v i).val 0 := by
    funext g
    change f.val (g * _) = _
    rw [← hu]
    simpa only [literalFlatZero, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.subtype_apply, zero_mul, Complex.exp_zero, one_mul,
      Finset.sum_apply] using hv 0 g
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact ⟨(v i : literalFlatModule K), rfl⟩

def literalZeroProfileResidue (hK : IwasawaCompact F ζ hζ K)
    (E N : Flat F ζ hζ K → ℂ → Functions F ζ hζ)
    (hg : ExceptionalGerm F ζ hζ K E N)
    (hm : ∀ f g, MeromorphicOn (fun z => E f z g) KPContinuation.spectralDomain) :
    literalZeroProfiles K →ₗ[ℂ] Functions F ζ hζ :=
  (literalFlatResidue hK E N hg hm).comp (literalZeroProfileEquiv hK).symm.toLinearMap

@[simp] theorem literalZeroProfileResidue_flat (hK : IwasawaCompact F ζ hζ K)
    (E N : Flat F ζ hζ K → ℂ → Functions F ζ hζ)
    (hg : ExceptionalGerm F ζ hζ K E N)
    (hm : ∀ f g, MeromorphicOn (fun z => E f z g) KPContinuation.spectralDomain)
    (f : literalFlatModule K) :
    literalZeroProfileResidue hK E N hg hm (literalZeroProfileEquiv hK f) =
      N (asLiteralFlat f) 0 := by
  simp only [literalZeroProfileResidue, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rfl

def literalZeroProfileFinite (hK : IwasawaCompact F ζ hζ K)
    (q : KPFinitePlace F) (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    literalZeroProfiles K →ₗ[ℂ] literalZeroProfiles K :=
  ((rightAction F ζ hζ
    (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a))).comp
    (literalZeroProfiles K).subtype).codRestrict _
      (fun f => literalZeroProfiles_finite_mem hK q a f)

theorem literalZeroProfileResidue_finite (hK : IwasawaCompact F ζ hζ K)
    (E N : Flat F ζ hζ K → ℂ → Functions F ζ hζ)
    (hg : ExceptionalGerm F ζ hζ K E N)
    (hm : ∀ f g, MeromorphicOn (fun z => E f z g) KPContinuation.spectralDomain)
    (q : KPFinitePlace F) (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (f : literalZeroProfiles K) (g : G F ζ hζ) :
    literalZeroProfileResidue hK E N hg hm (literalZeroProfileFinite hK q a f) g =
      literalZeroProfileResidue hK E N hg hm f
        (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)) := by
  let u := (literalZeroProfileEquiv hK).symm f
  let v := (literalZeroProfileEquiv hK).symm (literalZeroProfileFinite hK q a f)
  have hu : u.val 0 = f.val := congrArg Subtype.val
    ((literalZeroProfileEquiv hK).apply_symm_apply f)
  have hv : v.val 0 = (literalZeroProfileFinite hK q a f).val := congrArg Subtype.val
    ((literalZeroProfileEquiv hK).apply_symm_apply (literalZeroProfileFinite hK q a f))
  change N (asLiteralFlat v) 0 g = N (asLiteralFlat u) 0 _
  apply literal_finite_residue_covariance hK E N hg hm
  intro x
  rw [hv, hu]
  rfl

end DedekindZetaZeroFree.FourierContinuation.TensorActionSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.FlatSectionExtension
section






noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open _root_.DedekindZetaZeroFree.RestrictedTensorSimple renaming inclusion_insert → inclusion_insert
open KPLiteralRaw KPGlobalTorusFiniteStages KPLocalPrincipalSeries
open KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def cofactorSourceLevel (E : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E) :
    RestrictedTensorSimple.Level (bad R.A P C) :=
  ⟨Finset.univ.disjSum E, by
    intro p hp
    rcases p with w | q
    · simp
    · exact Finset.inr_mem_disjSum.mpr (hE (Finset.inr_mem_disjSum.mp hp))⟩

def cofactorSourceTuple (E : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E)
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus) :
    ∀ j : (cofactorSourceLevel R P C E hE).val, Plus R.A P C j.val :=
  fun j ↦ match j with
  | ⟨Sum.inl w, _⟩ => plusReference R.A P C (Sum.inl w)
  | ⟨Sum.inr q, hq⟩ =>
    compactTrivialization (C.canonical q).borel (C.polarization q)
      (C.canonical q).iwasawa .plus 0 (φ ⟨q, Finset.inr_mem_disjSum.mp hq⟩)

def cofactorSourceCore (E : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E)
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus) :=
  RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
    (cofactorSourceLevel R P C E hE) (PiTensorProduct.tprod ℂ (cofactorSourceTuple R P C E hE φ))

def cofactorExtendedTuple (E : Finset (KPFinitePlace F)) (hE : C.exceptional ⊆ E)
    (φ : ∀ q : E, compactPicture (C.canonical q.val).borel (C.polarization q.val)
      (C.canonical q.val).iwasawa .plus)
    (t : RestrictedTensorSimple.Level (bad R.A P C)) :
    ∀ j : t.val, Plus R.A P C j.val := fun j ↦
      if h : j.val ∈ (cofactorSourceLevel R P C E hE).val then
        cofactorSourceTuple R P C E hE φ ⟨j.val,h⟩ else plusReference R.A P C j.val

theorem coreFlatInsertion_raw (x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)) (z : ℂ) (g : Raw R.A) :
    (coreFlatInsertion R P C x).val z
      (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) =
      Complex.exp (z * (ThetaExpansion.iwasawaLogHeight R
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) : ℂ)) *
        rawCoreInsertion R.A P C x g := by
  rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.LocalModels.VectorAndFiberEquivalences
section








noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open NumberField MomentSources KPGlobalTorusFiniteStages
open PrincipalOfKP.ResidueCoreBridge.CanonicalBinding
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def plusEquiv (v : KPHilbert.Place F) :
    FaithfulSource.RepairedInducing.Plus R N P C v ≃ₗ[ℂ] LiteralSource.Plus R.A P C v := by
  cases v <;> exact LinearEquiv.refl ℂ _

theorem reference_eq (v : KPHilbert.Place F) :
    plusEquiv R N P C v (FaithfulSource.RepairedInducing.plusReference R N P C v) =
      LiteralSource.plusReference R.A P C v := by
  cases v with
  | inl w => rfl
  | inr q =>
    rfl

theorem localValue_eq (v : KPHilbert.Place F)
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 v)
    (x : FaithfulSource.RepairedInducing.Plus R N P C v) :
    FaithfulSource.RepairedInducing.localValue R N P C v g x =
      LiteralSource.localValue R.A P C v g (plusEquiv R N P C v x) := by
  cases v <;> rfl

def coreEquiv : FaithfulSource.RepairedInducing.PlusCore R N P C ≃ₗ[ℂ]
    RestrictedTensorSimple.Core (LiteralSource.Plus R.A P C)
      (LiteralSource.plusReference R.A P C) (LiteralSource.bad R.A P C) := by
  change RestrictedTensorSimple.Core (LiteralSource.Plus R.A P C)
    (LiteralSource.plusReference R.A P C) (FaithfulSource.RepairedInducing.bad R P C) ≃ₗ[ℂ] _
  exact RestrictedTensorSimple.equalBadEquiv _ _ _ _
    (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.badSet_eq_fullBad
      F R.A.zeta12 R.A.primitive_zeta12 P C)

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Iwasawa.FiniteIntegralDecomposition
section







noncomputable section
open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPAdelicCoverRestrictedProduct
open ThetaExpansion MomentSources
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem canonical_projection (q : KPFinitePlace F) (g : ActualCover F ζ hζ q) :
    (C.canonical q).borel.projection g = KPLocalSmoothRepresentation.projection F ζ hζ q g := by
  induction g using QuotientGroup.induction_on with
  | H g => exact ((C.canonical q).openCell (C.polarization q)).projection_eq g

theorem finite_borel_ratio (q : KPFinitePlace F) (b : (C.canonical q).borel.B)
    (hb : b.val ∈ KPLocalSmoothRepresentation.Borel F ζ hζ q) :
    (C.canonical q).borel.coordinate ((C.canonical q).borel.retract b) =
      KPRankOneInduction.borelRatio F q
        ⟨KPLocalSmoothRepresentation.projection F ζ hζ q b,hb⟩ := by
  let T := C.canonical q
  let r := (KPRankOneInduction.borelRatio F q).comp
    ((KPRankOneInduction.borelProjection F q (KPLocalSmoothRepresentation.projection F ζ hζ q)).comp
      { toFun := fun b : T.borel.B => (⟨b.val, by
          change b.val ∈ actualBorel F ζ hζ q
          rw [← T.borel_eq]
          exact b.property⟩ : KPLocalSmoothRepresentation.Borel F ζ hζ q)
        map_one' := rfl
        map_mul' := fun _ _ => rfl })
  have ht (t : actualTorus F ζ hζ q) : r (T.borel.torus t) = T.borel.coordinate t := by
    apply Units.ext
    have hp := T.borel.torus_projection t
    rw [canonical_projection R P C] at hp
    dsimp only [r, MonoidHom.comp_apply]
    rw [KPRankOneInduction.borelRatio_eq F q _
      (KubotaRankTwo.d (LocalField F q) (T.borel.coordinate t) 1) hp.symm]
    · simp [KubotaRankTwo.d, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · simp [KubotaRankTwo.d, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hn (x : Multiplicative (LocalField F q)) : r (T.borel.upperRoot x) = 1 := by
    apply Units.ext
    have hp := T.borel.upperRoot_projection x
    rw [canonical_projection R P C] at hp
    dsimp only [r, MonoidHom.comp_apply]
    rw [KPRankOneInduction.borelRatio_eq F q _ (KubotaRankTwo.n (LocalField F q) x.toAdd) hp.symm]
    · simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  change _ = r b
  obtain ⟨x,hx⟩ := T.borel.borel_decomposition b
  conv_rhs => rw [hx,map_mul,ht,hn,mul_one]

def finiteIntegralIwasawa (q : KPFinitePlace F) : IwasawaData (C.canonical q).borel :=
  (ActualFiniteBorel.actual_compact_iwasawa F ζ hζ q
    (ActualFiniteBorel.chartDepth F ζ hζ q) (ActualFiniteBorel.chartDepth_admissible F ζ hζ q)
    (C.canonical q).heisenberg (C.canonical q).borel (C.canonical q).borel_eq
    (finite_borel_ratio R P C q)).choose

theorem finiteIntegralIwasawa_compact (q : KPFinitePlace F) :
    ((finiteIntegralIwasawa R P C q).compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) =
      KPRankOneCartanGeometry.coveredK0 F ζ hζ q := by
  have hJ := (ActualFiniteBorel.actual_compact_iwasawa F ζ hζ q
    (ActualFiniteBorel.chartDepth F ζ hζ q) (ActualFiniteBorel.chartDepth_admissible F ζ hζ q)
    (C.canonical q).heisenberg (C.canonical q).borel (C.canonical q).borel_eq
    (finite_borel_ratio R P C q)).choose_spec
  change (finiteIntegralIwasawa R P C q).compact = _ at hJ
  rw [hJ]
  rfl

theorem finiteMax_mem_integral (q : KPFinitePlace F)
    (k : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (hk : k ∈ iwasawaCompactFactor R (Sum.inr q)) :
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) k ∈
      (finiteIntegralIwasawa R P C q).compact.toOpenSubgroup := by
  change _ ∈ (finiteIntegralIwasawa R P C q).compact.toOpenSubgroup.toSubgroup
  rw [finiteIntegralIwasawa_compact]
  apply (PrincipalOfKP.integralRawCompact_projection F ζ hζ q ▸
    Subgroup.mem_map.mpr ?_)
  refine ⟨k, ?_, rfl⟩
  by_cases hb : Bad F q
  · simpa only [iwasawaCompactFactor, if_pos hb, integralRawCompact,
      PrincipalOfKP.integralRawCompact] using hk
  · apply PrincipalOfKP.finiteCompact_le_integralRawCompact F ζ hζ q
    simpa only [iwasawaCompactFactor, if_neg hb] using hk

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FiniteSpanDescent
section







noncomputable section
open scoped Classical BigOperators
namespace DedekindZetaZeroFree.SharedSource
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}

def flatSourcePresentation (Q : AdmissibleFlatSources R) :
    (R.A.UnitQuotient →₀ ℂ) →ₗ[ℂ] flatScalarStage Q :=
  (Finsupp.linearCombination ℂ (fun v => (Q.flat v).val 0)).codRestrict _ (fun c => by
    unfold flatScalarStage
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ c)

theorem flatSourcePresentation_surjective (Q : AdmissibleFlatSources R) :
    Function.Surjective (flatSourcePresentation Q) := by
  intro x
  have hx : x.val ∈ (Finsupp.linearCombination ℂ (fun v => (Q.flat v).val 0)).range := by
    rw [Finsupp.range_linearCombination]
    exact x.property
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, Subtype.ext hc⟩

theorem flatSource_span_descent (Q : AdmissibleFlatSources R)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (b : R.A.UnitQuotient → V)
    (hrel : ∀ c : R.A.UnitQuotient →₀ ℂ,
      (∀ g, ∑ v ∈ c.support, c v * (Q.flat v).val 0 g = 0) →
        ∑ v ∈ c.support, c v • b v = 0) :
    ∃ L : flatScalarStage Q →ₗ[ℂ] V,
      ∀ v, L ⟨(Q.flat v).val 0, Submodule.subset_span ⟨v, rfl⟩⟩ = b v := by
  let B := Finsupp.linearCombination ℂ b
  have hker : ∀ c, flatSourcePresentation Q c = 0 → B c = 0 := by
    intro c hc
    have hh : ∀ g, ∑ v ∈ c.support, c v * (Q.flat v).val 0 g = 0 := by
      intro g
      have h := congrArg (fun x : flatScalarStage Q => x.val g) hc
      simpa [flatSourcePresentation, Finsupp.linearCombination_apply, Finsupp.sum] using h
    simpa [B, Finsupp.linearCombination_apply, Finsupp.sum] using hrel c hh
  obtain ⟨L, hL⟩ := KPLiteralResidueDescent.factor_through_surjection
    (flatSourcePresentation Q) (flatSourcePresentation_surjective Q) B hker
  refine ⟨L, fun v => ?_⟩
  have h := hL (Finsupp.single v 1)
  have he : flatSourcePresentation Q (Finsupp.single v 1) =
      ⟨(Q.flat v).val 0, Submodule.subset_span ⟨v, rfl⟩⟩ := by
    apply Subtype.ext
    simp [flatSourcePresentation, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [he] at h
  simpa [B, Finsupp.linearCombination_apply, Finsupp.sum] using h

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FiniteTensors.VectorAndFiberEquivalences
section






noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open NumberField MomentSources KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def sourceLevel (s : RestrictedTensorSimple.Level (FaithfulSource.RepairedInducing.bad R P C)) :
    RestrictedTensorSimple.Level (LiteralSource.bad R.A P C) :=
  ⟨s.val, by
    rw [← show FaithfulSource.RepairedInducing.bad R P C = LiteralSource.bad R.A P C from
      PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.badSet_eq_fullBad
        F R.A.zeta12 R.A.primitive_zeta12 P C]
    exact s.property⟩

theorem coreEquiv_stage
    (s : RestrictedTensorSimple.Level (FaithfulSource.RepairedInducing.bad R P C))
    (x : RestrictedTensorSimple.Stage (FaithfulSource.RepairedInducing.Plus R N P C) s.val) :
    coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s x) =
      RestrictedTensorSimple.stageInclusion (LiteralSource.Plus R.A P C)
        (LiteralSource.plusReference R.A P C) (LiteralSource.bad R.A P C)
        (sourceLevel R P C s) x := by
  exact RestrictedTensorSimple.equalBadEquiv_stage
    (LiteralSource.Plus R.A P C) (LiteralSource.plusReference R.A P C)
    (FaithfulSource.RepairedInducing.bad R P C) (LiteralSource.bad R.A P C)
    (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.badSet_eq_fullBad
      F R.A.zeta12 R.A.primitive_zeta12 P C) s x

theorem comparison_stage_pure
    (s : RestrictedTensorSimple.Level (FaithfulSource.RepairedInducing.bad R P C))
    (y : ∀ j : s.val, FaithfulSource.RepairedInducing.Fiber R P C j.val) :
    FaithfulSource.RepairedInducing.comparisonSmooth R P C
      (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ y)) =
      LiteralSource.comparison R.A P C
        (RestrictedTensorSimple.stageInclusion _ _ _ (sourceLevel R P C s)
          (PiTensorProduct.tprod ℂ y)) := by
  simp only [FaithfulSource.RepairedInducing.comparisonSmooth,
    LiteralSource.comparison, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [FaithfulSource.RepairedInducing.finiteCoreEquiv_stage_pure,
    KPGlobalResidualConstruction.ScalarAbsorption.absorb_stage,
    KPGlobalResidualConstruction.ScalarAbsorption.stageEquiv_pure]
  simp only [map_smul]
  rfl

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.FlatSections.FiniteTensorEvaluation
section






noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding
open NumberField MomentSources KPGlobalTorusFiniteStages FaithfulSource.RepairedInducing
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem comparison_stage
    (s : RestrictedTensorSimple.Level (bad R P C))
    (y : RestrictedTensorSimple.Stage (Fiber R P C) s.val) :
    comparisonSmooth R P C (RestrictedTensorSimple.stageInclusion _ _ _ s y) =
      LiteralSource.comparison R.A P C
        (RestrictedTensorSimple.stageInclusion _ _ _ (sourceLevel R P C s) y) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    simp only [map_smul, comparison_stage_pure]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency true in
theorem scalar_stage_raw
    (s : RestrictedTensorSimple.Level (bad R P C))
    (x : RestrictedTensorSimple.Stage (Plus R N P C) s.val) (g : Raw R)
    (htail : ∀ p, p ∉ s.val → localValue R N P C p (g p)
      (plusReference R N P C p) = reference R P C p) :
    scalarSourceEvaluator R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) =
      LiteralSource.rawCoreInsertion R.A P C
        (coreEquiv R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)) g := by
  change (comparisonSmooth R P C (rawCoreVector R N P C g
    (RestrictedTensorSimple.stageInclusion _ _ _ s x))).val.val 1 = _
  rw [rawCoreVector_stage R N P C s g htail, coreEquiv_stage]
  have ht : ∀ p, p ∉ (sourceLevel R P C s).val →
      LiteralSource.localValue R.A P C p (g p) (LiteralSource.plusReference R.A P C p) =
        LiteralSource.reference R.A P C p := by
    intro p hp
    rw [← reference_eq R N P C p, ← localValue_eq R N P C p]
    exact htail p hp
  refine Eq.trans ?_ (LiteralSource.rawCoreInsertion_stage R.A P C
    (sourceLevel R P C s) x g ht).symm
  unfold stageVector LiteralSource.rawStageValue
  simp only [LinearMap.comp_apply, LiteralSource.rationalEvaluation]
  rw [comparison_stage]
  have hm : (fun p : s.val => localValue R N P C p (g p)) =
      (fun p : s.val => LiteralSource.localValueMap R.A P C p.val (g p.val)) := by
    funext p
    rcases p with ⟨p, hp⟩
    cases p <;> rfl
  exact congrArg (fun y : RestrictedTensorSimple.Stage (Fiber R P C) s.val =>
    (LiteralSource.comparison R.A P C
      (RestrictedTensorSimple.stageInclusion _ _ _ (sourceLevel R P C s) y)).val.val 1)
    (congrArg (fun m => PiTensorProduct.map m x) hm)

end DedekindZetaZeroFree.FourierContinuation.CurrentRepairedLocalBinding

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.SourceResidueLinearMap
section








noncomputable section
open scoped Classical Topology BigOperators
open Filter
namespace DedekindZetaZeroFree.SharedSource
open MomentSources EisensteinSmoothGerms
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

theorem flat_companion_relation (c : R.A.UnitQuotient →₀ ℂ)
    (hc : ∀ g, ∑ v ∈ c.support, c v * (Q.flat v).val 0 g = 0)
    (s : ℂ) (g : Group R) :
    ∑ v ∈ c.support, c v * (Q.flat v).val s g = 0 := by
  have hmul (v : R.A.UnitQuotient) :=
    KPLiteralChamber.JointProfile.literal_flat_multiplier_formula
      F R.A.zeta12 R.A.primitive_zeta12 Q.K Q.iwasawa (Q.flat v) s g
  calc
    _ = Complex.exp (s * (Real.log
        (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F R.A.zeta12
          R.A.primitive_zeta12
          (KPLiteralChamber.literalIwasawa F R.A.zeta12 R.A.primitive_zeta12
            Q.K Q.iwasawa) g : NNReal) : ℝ)) : ℂ)) *
        (∑ v ∈ c.support, c v * (Q.flat v).val 0 g) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [hmul v]
      ring
    _ = 0 := by rw [hc g, mul_zero]

theorem chamber_companion_relation (c : R.A.UnitQuotient →₀ ℂ)
    (hc : ∀ g, ∑ v ∈ c.support, c v * (Q.flat v).val 0 g = 0)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : Group R) :
    ∑ v ∈ c.support, c v *
      KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s g = 0 := by
  unfold KPLiteralRaw.eisenstein
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum]
  · simp_rw [flat_companion_relation c hc s]
    simp
  · intro v hv
    exact (KPLiteralExceptionalResidue.chamberConvergence F R.A.zeta12 R.A.primitive_zeta12
      Q.K Q.iwasawa (Q.flat v) s hs g).mul_left (c v)

theorem scalar_continuation_companion_relation {C : ScalarContinuation R Q}
    (c : R.A.UnitQuotient →₀ ℂ)
    (hc : ∀ g, ∑ v ∈ c.support, c v * (Q.flat v).val 0 g = 0)
    (g : Group R) (z : ℂ) (hz : z ∈ KPContinuation.spectralDomain) :
    (fun s => ∑ v ∈ c.support, c v * C.E v s g) =ᶠ[𝓝[≠] z] (fun _ => 0) := by
  let A : ℂ → ℂ := fun s => ∑ v ∈ c.support, c v * C.E v s g
  have hA : MeromorphicOn A KPContinuation.spectralDomain := by
    have h := MeromorphicOn.sum (s := c.support) (f := fun v s => c v * C.E v s g)
      (fun v _ s hs => (MeromorphicAt.const _ _).mul (C.meromorphic v g s hs))
    convert h using 1
    ext s
    simp only [A, Finset.sum_apply]
  apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
    hA (MeromorphicOn.const 0)
    KPContinuation.spectralDomain_isConnected.isPreconnected
    (isOpen_lt continuous_const Complex.continuous_re)
    KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_ hz
  intro s hs
  change (∑ v ∈ c.support, c v * C.E v s g) = 0
  simp_rw [C.chamber _ s hs]
  exact chamber_companion_relation c hc s hs g

theorem scalar_residue_companion_relation {C : ScalarContinuation R Q}
    (H : ∀ v, ScalarGerm C v) (c : R.A.UnitQuotient →₀ ℂ)
    (hc : ∀ g, ∑ v ∈ c.support, c v * (Q.flat v).val 0 g = 0)
    (g : Group R) : ∑ v ∈ c.support, c v * (H v).cleared 0 g = 0 := by
  let A : ℂ → ℂ := fun s => ∑ v ∈ c.support, c v * C.E v s g
  have he : A =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 0) :=
    scalar_continuation_companion_relation c hc g 0
      (by norm_num [KPContinuation.spectralDomain])
  letI := Q.finite_companions
  obtain ⟨r, hr, hb⟩ := finite_positive_lower_bound (fun v => (H v).radius)
    (fun v => (H v).radius_pos)
  have hN : (fun s => ∑ v ∈ c.support, c v * (H v).cleared s g) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun _ => 0) := by
    filter_upwards [he, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with s hs hsr hs0
    have hclear (v : R.A.UnitQuotient) : (H v).cleared s g = s * C.E v s g :=
      congrFun ((H v).clears s (Metric.ball_subset_ball (hb v) hsr) hs0) g
    simp_rw [hclear]
    calc
      _ = s * A s := by
        dsimp [A]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        ring
      _ = 0 := by rw [hs, mul_zero]
  have hcont : ContinuousAt (fun s => ∑ v ∈ c.support, c v * (H v).cleared s g) 0 := by
    have hh : ∀ I : Finset R.A.UnitQuotient,
        ContinuousAt (fun s => ∑ v ∈ I, c v * (H v).cleared s g) 0 := by
      intro I
      induction I using Finset.induction_on with
      | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)
      | @insert v I hv ih =>
        simp only [Finset.sum_insert hv]
        exact (continuousAt_const.mul ((H v).analytic g 0
          (Metric.mem_ball_self (H v).radius_pos)).continuousAt).add ih
    exact hh c.support
  exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hN.symm)

theorem finite_source_residue_map {C : ScalarContinuation R Q}
    (H : ∀ v, ScalarGerm C v) :
    ∃ L : flatScalarStage Q →ₗ[ℂ] Functions R,
      ∀ v, L ⟨(Q.flat v).val 0, Submodule.subset_span ⟨v, rfl⟩⟩ =
        ((H v).cleared 0 : Functions R) := by
  apply flatSource_span_descent Q (fun v => ((H v).cleared 0 : Functions R))
  intro c hc
  funext g
  simpa using scalar_residue_companion_relation H c hc g

def finiteSourceResidue {C : ScalarContinuation R Q} (H : ∀ v, ScalarGerm C v) :
    flatScalarStage Q →ₗ[ℂ] Functions R := Classical.choose (finite_source_residue_map H)

theorem finiteSourceResidue_companion {C : ScalarContinuation R Q}
    (H : ∀ v, ScalarGerm C v) (v : R.A.UnitQuotient) :
    finiteSourceResidue H ⟨(Q.flat v).val 0, Submodule.subset_span ⟨v, rfl⟩⟩ =
      ((H v).cleared 0 : Functions R) :=
  Classical.choose_spec (finite_source_residue_map H) v

theorem finiteSourceResidue_combination {C : ScalarContinuation R Q}
    (H : ∀ v, ScalarGerm C v) (c : R.A.UnitQuotient →₀ ℂ) :
    finiteSourceResidue H
      (∑ v ∈ c.support, c v •
        (⟨(Q.flat v).val 0, Submodule.subset_span ⟨v, rfl⟩⟩ : flatScalarStage Q)) =
      ∑ v ∈ c.support, c v • ((H v).cleared 0 : Functions R) := by
  simp only [map_sum, map_smul, finiteSourceResidue_companion]

theorem finiteSourceResidue_range {C : ScalarContinuation R Q}
    (H : ∀ v, ScalarGerm C v) :
    (finiteSourceResidue H).range =
      Submodule.span ℂ (Set.range (fun v => ((H v).cleared 0 : Functions R))) := by
  let A := Finsupp.linearCombination ℂ (fun v => (Q.flat v).val 0)
  let B := Finsupp.linearCombination ℂ (fun v => ((H v).cleared 0 : Functions R))
  have hrange : A.range = flatScalarStage Q := by rw [Finsupp.range_linearCombination]; rfl
  have hcomb (c : R.A.UnitQuotient →₀ ℂ) :
      finiteSourceResidue H ⟨A c, hrange ▸ LinearMap.mem_range_self A c⟩ = B c := by
    have he : (⟨A c, hrange ▸ LinearMap.mem_range_self A c⟩ : flatScalarStage Q) =
        ∑ v ∈ c.support, c v •
          (⟨(Q.flat v).val 0, Submodule.subset_span ⟨v, rfl⟩⟩ : flatScalarStage Q) := by
      apply Subtype.ext
      simp [A, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [he, finiteSourceResidue_combination]
    simp [B, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [← Finsupp.range_linearCombination (R := ℂ) (v := fun v => ((H v).cleared 0 : Functions R))]
  change (finiteSourceResidue H).range = B.range
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x.val ∈ A.range := hrange.symm ▸ x.property
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, ?_⟩
    have he : (⟨A c, hrange ▸ LinearMap.mem_range_self A c⟩ : flatScalarStage Q) = x :=
      Subtype.ext hc
    rw [← he, hcomb]
  · rintro ⟨c, rfl⟩
    exact ⟨⟨A c, hrange ▸ LinearMap.mem_range_self A c⟩, hcomb c⟩

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.FiniteWordLocalNumerator
section






noncomputable section
open scoped Classical NumberField Topology BigOperators
open Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

include C R P H in

theorem finite_word_local_numerator
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (Q : ℂ → ℂ) (A : ℂ → G F ζ hζ → ℂ),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g,
        A s g = Q s * eisenstein F ζ hζ K f s g) ∧
      ∀ c ∈ KPContinuation.spectralDomain,
        ∃ (r : ℝ) (N : ℂ → G F ζ hζ → ℂ),
          0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          (∀ g, AnalyticOnNhd ℂ (fun s => N s g) (Metric.ball c r)) ∧
          ∀ s ∈ Metric.ball c r, s ≠ c → ∀ g, N s g = (s-c) * A s g := by
  obtain ⟨n, U, m, v, w, Q, B, hQ, hQ0, hdisk, hB, hrec, hch⟩ :=
    literal_finite_word_chamber F ζ hζ K hK f
  have hp (i : Fin n) (j : Fin (m i)) :=
    spherical_word_local_continuation F ζ hζ C R P H (U i) (v i j) (w i j)
  choose A hAc hAl using hp
  let S : ℂ → G F ζ hζ → ℂ := fun s g => ∑ i, ∑ j, B i j s * A i j s g
  refine ⟨Q, S, hQ, hQ0, ?_, ?_⟩
  · intro s hs g
    dsimp [S]
    simp_rw [hAc _ _ s hs]
    exact (hch s hs g).symm
  · intro c hc
    choose r N hr hb hNa he using (fun i j => hAl i j c hc)
    have hall : ∀ᶠ s in 𝓝 c,
        s ∈ KPContinuation.spectralDomain ∧ ∀ i j, s ∈ Metric.ball c (r i j) := by
      apply Filter.Eventually.and (KPContinuation.spectralDomain_isOpen.mem_nhds hc)
      apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr i j))
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hall
    let T : ℂ → G F ζ hζ → ℂ := fun s g => ∑ i, ∑ j, B i j s * N i j s g
    refine ⟨ρ, T, hρ, fun s hs => (hρsub hs).1, ?_, ?_⟩
    · intro g s hs
      apply Finset.univ.analyticAt_fun_sum
      intro i _
      apply Finset.univ.analyticAt_fun_sum
      intro j _
      exact (hB i j s (hρsub hs).1).mul (hNa i j g s ((hρsub hs).2 i j))
    · intro s hs hne g
      dsimp [T, S]
      simp_rw [he _ _ s ((hρsub hs).2 _ _) hne g, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.FiniteWordResolventPoleSets
section








noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource
open MomentSources ThetaExpansion ResidueContinuity.ScalarSourcePoleGeometry
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_pole_set
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R}
    (B : JointRootAlignedSources R N) (v : R.A.UnitQuotient) (D : SelectedScalarBranch R B v) :
    Nonempty (SelectedPoleSet D) := by
  let ζ := R.A.zeta12
  let hζ := R.A.primitive_zeta12
  letI : T2Space (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨C, _⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨Haar, _, _, P, ⟨H⟩⟩ :=
    kp_ms_fixed_haar_disintegration F ζ hζ
      (Measure.haar : Measure (KPLiteralRaw.G F ζ hζ)) inferInstance
  obtain ⟨Q, A, hQ, hQ0, hch, hlocal⟩ :=
    finite_word_local_numerator F ζ hζ C Haar P H
      B.sources.K B.sources.iwasawa (B.sources.flat v)
  have hc : ∀ c ∈ KPContinuation.spectralDomain,
      ∃ (r : ℝ) (m : ℕ) (w : ℂ → Functions R),
        0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
        (∀ g, AnalyticOnNhd ℂ (fun s => w s g) (Metric.ball c r)) ∧
        ∀ s ∈ Metric.ball c r, s ≠ c → ∀ g, w s g = (s-c)^m * A s g := by
    intro c hc
    obtain ⟨r, w, hr, hb, ha, he⟩ := hlocal c hc
    exact ⟨r, 1, w, hr, hb, ha, fun s hs hn g => by simpa using he s hs hn g⟩
  let Z : Set ℂ := {s | s ∈ KPContinuation.spectralDomain ∧
    ∃ g, ¬ AnalyticAt ℂ (fun z => A z g) s}
  have hm := KPScalarContinuation.meromorphicOn_of_local_clearing A KPContinuation.spectralDomain hc
  have hi := KPScalarContinuation.scalar_singularities_isolated_of_local_clearing
    A KPContinuation.spectralDomain hc
  apply selectedPoleSet_of_weighted_comparison D Z (fun _ hs => hs.1) hi Q A
    hQ (by rw [hQ0]; exact one_ne_zero) hm hch
  intro s hs hn g
  by_contra ha
  exact hn ⟨hs, g, ha⟩

end DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.FixedLevelPoleSets
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_scalar_pole_set_exists
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R} (B : JointRootAlignedSources R N)
    (v : R.A.UnitQuotient) (D : SelectedScalarBranch R B v) :
    Nonempty (SelectedPoleSet D) := by
  exact EisensteinSmoothGerms.ScalarSource.selected_pole_set R B v D

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RegularBranchCovariance
section






noncomputable section
open scoped Topology
open Filter
namespace DedekindZetaZeroFree.ResidueContinuity
open MomentSources ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
variable {v : R.A.UnitQuotient}

theorem regular_ball (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain \ P.poles) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball s r ⊆ KPContinuation.spectralDomain \ P.poles := by
  obtain ⟨r, hr, hdom, hiso⟩ := P.isolated s hs.1
  refine ⟨r, hr, fun z hz => ⟨hdom hz, ?_⟩⟩
  intro hp
  exact hs.2 ((hiso z hz hp) ▸ hp)

theorem regular_isOpen (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D) :
    IsOpen (KPContinuation.spectralDomain \ P.poles) := by
  rw [Metric.isOpen_iff]
  intro s hs
  exact regular_ball D P s hs

theorem regular_joint_iff (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D) :
    ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ) ↔
    ∀ s ∈ KPContinuation.spectralDomain \ P.poles, ∀ g : Group R,
      ContinuousAt (fun p : ℂ × Group R => D.E p.1 p.2) (s, g) := by
  constructor
  · intro h s hs g
    exact h.continuousAt (((regular_isOpen D P).prod isOpen_univ).mem_nhds
      ⟨hs, Set.mem_univ g⟩)
  · intro h p hp
    exact (h p.1 hp.1 p.2).continuousWithinAt

end DedekindZetaZeroFree.ResidueContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RegularBranchCauchyReconstruction
section







noncomputable section
open scoped Topology
namespace DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity
open MomentSources ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
variable {B : JointRootAlignedSources R N} {v : R.A.UnitQuotient}

theorem selected_regular_joint_at_of_circle
    (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (s : ℂ) (t : ℝ) (ht : 0 < t)
    (hclosed : Metric.closedBall s t ⊆ KPContinuation.spectralDomain \ P.poles)
    (hc : Continuous (fun p : Metric.sphere s t × Group R => D.E p.1 p.2))
    (g : Group R) : ContinuousAt (fun p : ℂ × Group R => D.E p.1 p.2) (s, g) := by
  have hf : ∀ x, DifferentiableOn ℂ (fun z => D.E z x) (Metric.closedBall s t) := by
    intro x z hz
    exact (P.regular z (hclosed hz).1 (hclosed hz).2 x).differentiableAt.differentiableWithinAt
  have hj := joint_continuousOn_ball_of_continuous_circle (fun z g => D.E z g) s t ht hf hc
  exact hj.continuousAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
    ⟨Metric.mem_ball_self ht, Set.mem_univ g⟩)

theorem selected_regular_joint_at_of_punctured
    (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (s : ℂ) (r : ℝ) (hr : 0 < r)
    (hball : Metric.ball s r ⊆ KPContinuation.spectralDomain \ P.poles)
    (hj : ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((Metric.ball s r \ {s}) ×ˢ Set.univ))
    (g : Group R) : ContinuousAt (fun p : ℂ × Group R => D.E p.1 p.2) (s, g) := by
  have ht : 0 < r / 2 := by positivity
  have htr : r / 2 < r := by linarith
  have hc : Continuous (fun p : Metric.sphere s (r / 2) × Group R => D.E p.1 p.2) := by
    apply hj.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    intro p
    refine ⟨⟨Metric.closedBall_subset_ball htr
      (Metric.sphere_subset_closedBall p.1.property), ?_⟩, Set.mem_univ p.2⟩
    intro he
    have heq : (p.1 : ℂ) = s := Set.mem_singleton_iff.mp he
    have hs := p.1.property
    rw [heq] at hs
    exact ht.ne' (by simpa using hs.symm)
  exact selected_regular_joint_at_of_circle D P s (r / 2) ht
    ((Metric.closedBall_subset_ball htr).trans hball) hc g

theorem selected_regular_joint_of_punctured
    (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (hlocal : ∀ s ∈ KPContinuation.spectralDomain \ P.poles,
      ∃ r : ℝ, 0 < r ∧ Metric.ball s r ⊆ KPContinuation.spectralDomain \ P.poles ∧
        ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
          ((Metric.ball s r \ {s}) ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ) := by
  apply (regular_joint_iff D P).mpr
  intro s hs g
  obtain ⟨r, hr, hb, hj⟩ := hlocal s hs
  exact selected_regular_joint_at_of_punctured D P s r hr hb hj g

end DedekindZetaZeroFree.ResidueContinuity.ScalarSourceJointContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RationalComparison
section







noncomputable section
open scoped Classical NumberField TensorProduct BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages
open KPGlobalResidualConstruction
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem comparison_pure_rational
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : s.val, Fiber R.A P C j.val)
    (t : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12) :
    (comparison R.A P C (RestrictedTensorSimple.stageInclusion
      (Fiber R.A P C) (reference R.A P C) (bad R.A P C) s
      (PiTensorProduct.tprod ℂ x))).val.val t =
    (∏ a : s.val.toLeft, x ⟨.inl a.val, Finset.mem_toLeft.mp a.property⟩) *
      ActualCofactor.rationalStageEval F R.A.zeta12 R.A.primitive_zeta12 P C
        (ScalarAbsorption.rightLevel C.exceptional s).val
        (ScalarAbsorption.rightLevel C.exceptional s).property t
        (fun q => x ⟨.inr q.val, Finset.mem_toRight.mp q.property⟩) := by
  unfold comparison
  simp only [LinearMap.comp_apply]
  rw [ScalarAbsorption.absorb_stage, ScalarAbsorption.stageEquiv_pure]
  simp only [map_smul]
  rw [finiteTensorMap_stage]
  rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Cofactors.FlatFiberVector
section







noncomputable section
open scoped Classical NumberField TensorProduct BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages KPLiteralRaw KPAdelicCoverRestrictedProduct
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def coreFlatFiber (x : Core) (z : ℂ) (g : Raw R.A) :=
  Complex.exp (z * (ThetaExpansion.iwasawaLogHeight R
    (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) : ℂ)) •
    PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P
      (rawCoreFiber R.A P C g x)

theorem coreFlatFiber_stage
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : s.val, Plus R.A P C j.val) (g : Raw R.A)
    (htail : ∀ v, v ∉ s.val → localValue R.A P C v (g v)
      (plusReference R.A P C v) = reference R.A P C v)
    (z : ℂ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    (coreFlatFiber R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ x)) z g).val.val t =
    Complex.exp (z * (ThetaExpansion.iwasawaLogHeight R
      (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) : ℂ)) *
    (comparison R.A P C (RestrictedTensorSimple.stageInclusion
      (Fiber R.A P C) (reference R.A P C) (bad R.A P C) s
      (PiTensorProduct.tprod ℂ (fun j => localValue R.A P C j.val (g j.val) (x j))))).val.val t := by
  unfold coreFlatFiber
  rw [rawCoreFiber_stage R.A P C s _ g htail]
  simp only [rawStageFiber, LinearMap.comp_apply, PiTensorProduct.map_tprod]
  rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residues.HeightStages
section







noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

theorem current_height_stage (s : RestrictedTensorSimple.Level (bad R.A P C))
    (g : Raw R.A)
    (htail : ∀ p, p ∉ s.val → FaithfulSource.RepairedInducing.localLog R P C g p = 0) :
    ThetaExpansion.iwasawaLogHeight R
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) =
      ∑ j : s.val, FaithfulSource.RepairedInducing.localLog R P C g j := by
  let s' : RestrictedTensorSimple.Level (FaithfulSource.RepairedInducing.bad R P C) :=
    ⟨s.val, by
      change PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.badSet F R.A.zeta12
        R.A.primitive_zeta12 P C ⊆ s.val
      rw [PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.badSet_eq_fullBad]
      exact s.property⟩
  exact FaithfulSource.RepairedInducing.height_eq_stage_localLog R P C s' g htail

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GreenIdentity.CutoffIntegralConvergence
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory Filter
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes renaming continuous_core_integrable → continuous_core_integrable
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

 theorem admissible_mono {Y T : ℝ}
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) (hYT : Y ≤ T) :
    KPMsFixedHaarDisintegration.AdmissibleCutoff A T := by
  refine ⟨lt_of_lt_of_le hY.1 hYT, hY.2.trans ?_⟩
  exact div_le_div_of_nonneg_right (Real.log_le_log hY.1 hYT) (by positivity)

 theorem modulus_gt_of_not_core
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (x : X F ζ hζ) (hx : x ∉ quotientCore A P Y) :
    Y < D.modulus (P.projection U x) := by
  have he : P.projection U x ∈ KPMsFixedHaarDisintegration.cuspEnds A Y := by
    simp only [quotientCore, Set.mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨j,hj⟩ := hx
    exact Set.mem_iUnion.mpr ⟨j,hj⟩
  rw [← D.chart_range Y hY] at he
  obtain ⟨⟨c,r⟩,hr⟩ := he
  rw [← hr, D.chart_modulus Y hY c r]
  exact r.property

 theorem cutoff_measurable
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y ε : ℝ) : Measurable (coreCutoff A R P D Y ε) := by
  let : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  exact Measurable.ite (FiniteSlabCoreShell.isClosed_quotientCore A P Y).measurableSet
    measurable_const (measurable_const.max (measurable_const.min
      ((measurable_const.sub (D.measurable_modulus.comp (P.continuous U).measurable)).div_const ε)))

 theorem cutoff_bound
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y ε : ℝ) (x : X F ζ hζ) : |coreCutoff A R P D Y ε x| ≤ 1 := by
  unfold coreCutoff
  split_ifs with hx
  · norm_num
  · rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (min_le_left _ _)

private theorem cutoff_support
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (x : X F ζ hζ) (hx : x ∉ quotientCore A P (Y+1)) :
    coreCutoff A R P D Y ε x = 0 := by
  have hxY : x ∉ quotientCore A P Y := fun h => hx
    (FiniteSlabCoreShell.quotientCore_mono A P hY.1 (by linarith) h)
  have hm := modulus_gt_of_not_core A R P D (Y+1) (admissible_mono A hY (by linarith)) x hx
  simp only [coreCutoff, ite_eq_right hxY]
  have hq : (Y+ε-D.modulus (P.projection U x))/ε ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  exact max_eq_left (le_trans (min_le_right _ _) hq)

private theorem cutoff_pointwise
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (x : X F ζ hζ) :
    Tendsto (fun ε => coreCutoff A R P D Y ε x) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((quotientCore A P Y).indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : x ∈ quotientCore A P Y
  · simp only [coreCutoff, ite_eq_left hx, Set.indicator_of_mem hx]
    exact tendsto_const_nhds
  · rw [Set.indicator_of_notMem hx]
    have hm := modulus_gt_of_not_core A R P D Y hY x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show 0 < D.modulus (P.projection U x)-Y by linarith)).filter_mono
        nhdsWithin_le_nhds] with ε hε hsmall
    simp only [coreCutoff, ite_eq_right hx]
    have hq : (Y+ε-D.modulus (P.projection U x))/ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    exact (max_eq_left (le_trans (min_le_right _ _) hq)).symm

theorem cutoffIntegral_tendsto
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (f : X F ζ hζ → ℂ) (hf : Continuous f) :
    Filter.Tendsto (fun ε : ℝ => cutoffIntegral A R P D Y ε f)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x in quotientCore A P Y, f x ∂ R.quotientHaar)) := by
  let : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  have had := admissible_mono A hY (show Y ≤ Y+1 by linarith)
  have hfi : IntegrableOn f (quotientCore A P (Y+1)) R.quotientHaar :=
    continuous_core_integrable A R P (Y+1) had f hf
  have hm := (FiniteSlabCoreShell.isClosed_quotientCore A P (Y+1)).measurableSet
  have hs := (FiniteSlabCoreShell.isClosed_quotientCore A P Y).measurableSet
  have hsub : quotientCore A P Y ⊆ quotientCore A P (Y+1) :=
    FiniteSlabCoreShell.quotientCore_mono A P hY.1 (by linarith)
  have he : (fun ε : ℝ => ∫ x, (coreCutoff A R P D Y ε x : ℂ) * f x
      ∂(R.quotientHaar.restrict (quotientCore A P (Y+1))))
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (fun ε => cutoffIntegral A R P D Y ε f) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε₁
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp only [cutoff_support A R P D Y hY ε hε hε₁.le x hx,
        Complex.ofReal_zero, zero_mul]
  have hi : (∫ x, (quotientCore A P Y).indicator f x
      ∂(R.quotientHaar.restrict (quotientCore A P (Y+1)))) =
      ∫ x in quotientCore A P Y, f x ∂ R.quotientHaar := by
    rw [integral_indicator hs, Measure.restrict_restrict_of_subset hsub]
  apply Tendsto.congr' he
  rw [← hi]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
  · exact Eventually.of_forall fun ε =>
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (cutoff_measurable A R P D Y ε).aestronglyMeasurable).mul hfi.aestronglyMeasurable
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using cutoff_bound A R P D Y ε x)
  · exact hfi.norm
  · exact Eventually.of_forall fun x => by
      have ht := (Complex.continuous_ofReal.tendsto _).comp
        (cutoff_pointwise A R P D Y hY x)
      have ht' := ht.mul_const (f x)
      have hi' : Complex.ofReal ((quotientCore A P Y).indicator (fun _ => (1 : ℝ)) x) * f x =
          (quotientCore A P Y).indicator f x := by
        by_cases hx : x ∈ quotientCore A P Y <;> simp [hx]
      rw [hi'] at ht'
      exact ht'

end DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspCutoffs.GlobalRegularity
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Topology BigOperators
open MeasureTheory
open _root_.DedekindZetaZeroFree.KPBoundedCuspFrames renaming rationalHom → rationalHom
open _root_.DedekindZetaZeroFree.KPBoundedCuspFrames renaming rationalHom_out → rationalHom_out
open _root_.DedekindZetaZeroFree.KPBoundedCuspFrames renaming rationalHom_product → rationalHom_product
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes renaming normalRadial_finite_right → normalRadial_finite_right
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming finite_projection → finite_projection
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames renaming insertion_commutes → insertion_commutes
open _root_.DedekindZetaZeroFree.KPFiniteCuspAtlas renaming central_comm → central_comm
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming archRational_action → archRational_action
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming projective_action_mul → projective_action_mul
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
set_option synthInstance.maxHeartbeats 100000
open MeasureTheory Filter
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation renaming admissible_mono → admissible_mono
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation renaming modulus_gt_of_not_core → modulus_gt_of_not_core
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation renaming cutoff_bound → cutoff_bound
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology BigOperators NNReal
open MeasureTheory Filter
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming bottomRowJet → bottomRowJet
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming normalRadialJet_eq_bottomRowJet → normalRadialJet_eq_bottomRowJet
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}

private theorem global_private_native_bottom_row_jet_bound (c d : ℂ) (r : ℝ) (hr : 0 ≤ r) (i : Fin 6)
    (h : 0 < Complex.normSq c + Complex.normSq d) :
    |bottomRowJet c d r i| ≤ 4 * r := by
  have hc := Complex.normSq_nonneg c
  have hd := Complex.normSq_nonneg d
  have hn : (c * star d).re ^ 2 + (c * star d).im ^ 2 = Complex.normSq c * Complex.normSq d := by
    simpa only [pow_two, ← Complex.normSq_apply, Complex.star_def, Complex.normSq_conj]
      using Complex.normSq_mul c (star d)
  have hre : |(c * star d).re| ≤ Complex.normSq c + Complex.normSq d := by
    nlinarith [sq_abs ((c * star d).re), sq_nonneg ((c * star d).im),
      sq_nonneg (Complex.normSq c - Complex.normSq d), abs_nonneg ((c * star d).re)]
  have him : |(c * star d).im| ≤ Complex.normSq c + Complex.normSq d := by
    nlinarith [sq_abs ((c * star d).im), sq_nonneg ((c * star d).re),
      sq_nonneg (Complex.normSq c - Complex.normSq d), abs_nonneg ((c * star d).im)]
  have hdiff : |Complex.normSq c - Complex.normSq d| ≤ Complex.normSq c + Complex.normSq d := by
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  fin_cases i <;> simp only [bottomRowJet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceFinMk, abs_zero, abs_div, abs_mul,
    abs_of_pos h, abs_of_nonneg hr, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num), abs_neg] <;>
    try (apply (div_le_iff₀ h).mpr; nlinarith)
  positivity

private theorem global_private_native_normalRadialJet_abs_le {F : Type} [Field F] [NumberField F]
    {ζ : F} {hζ : IsPrimitiveRoot ζ 12} (c g : Cover F ζ hζ)
    (w : NumberField.InfinitePlace F) (i : Fin 6) :
    |NormalCoefficient.normalRadialJet c w i g| ≤
      4 * NormalCoefficient.normalRadial c g := by
  rw [normalRadialJet_eq_bottomRowJet]
  apply global_private_native_bottom_row_jet_bound
  · exact (Real.exp_pos _).le
  · have h := KPArch.actionDenominator_pos
      (KPSmoothLocalQuotientCharts.archProjection F ζ hζ (c⁻¹ * g) w).out (0,0)
    simpa [KPArch.actionDenominator, KPArch.height, Complex.sq_norm, add_comm] using h
private theorem global_private_native_normalRadial_flow_hasDerivAt {F : Type} [Field F] [NumberField F]
    {ζ : F} {hζ : IsPrimitiveRoot ζ 12} (c g : Cover F ζ hζ)
    (w : NumberField.InfinitePlace F) (i : Fin 6) (t : ℝ) :
    HasDerivAt (fun s => NormalCoefficient.normalRadial c
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F (w,i) s)))
      (NormalCoefficient.normalRadialJet c w i
        (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F (w,i) t))) t := by
  let a : ℝ → Cover F ζ hζ := fun s =>
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F (w,i) s)
  have ha (s t : ℝ) : a (s + t) = a s * a t := by
    dsimp [a]
    rw [(KPSmoothActualFlowData.flow_properties F (w,i)).2.1,
      (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  have hd := NormalCoefficient.normalRadial_hasDerivAt c (g * a t) w i
  have he : (fun s => NormalCoefficient.normalRadial c ((g * a t) * a s)) =
      (fun s => NormalCoefficient.normalRadial c (g * a (t+s))) := by
    funext s
    rw [ha, mul_assoc]
  change HasDerivAt (fun s => NormalCoefficient.normalRadial c ((g * a t) * a s)) _ 0 at hd
  rw [he] at hd
  have hd' := (show HasDerivAt (fun s => NormalCoefficient.normalRadial c (g * a (t+s)))
    (NormalCoefficient.normalRadialJet c w i (g * a t)) (t-t) by simpa using hd).comp_sub_const t t
  simpa only [sub_self, add_sub_cancel, Function.comp_def, a] using hd'

private theorem global_private_native_log_radial_flow_lipschitz {F : Type} [Field F] [NumberField F]
    {ζ : F} {hζ : IsPrimitiveRoot ζ 12} (c g : Cover F ζ hζ)
    (w : NumberField.InfinitePlace F) (i : Fin 6) :
    LipschitzWith 4 (fun t => Real.log (NormalCoefficient.normalRadial c
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F (w,i) t)))) := by
  let r : ℝ → ℝ := fun t => NormalCoefficient.normalRadial c
    (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F (w,i) t))
  have hr (t : ℝ) : 0 < r t := Real.exp_pos _
  have hd (t : ℝ) := (global_private_native_normalRadial_flow_hasDerivAt c g w i t).log (hr t).ne'
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  change |NormalCoefficient.normalRadialJet c w i
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F (w,i) t)) / r t| ≤ 4
  rw [abs_div, abs_of_pos (hr t)]
  apply (div_le_iff₀ (hr t)).mpr
  exact global_private_native_normalRadialJet_abs_le c _ w i

private theorem global_private_clipped_exp_lipschitz (R : ℝ) (hR : 0 < R) :
    LipschitzWith ⟨R, hR.le⟩ (fun x : ℝ => min R (Real.exp x)) := by
  have hb (x y : ℝ) (hxy : x ≤ y) :
      |min R (Real.exp y) - min R (Real.exp x)| ≤ R * |y-x| := by
    have hexy : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
    have hmine : min R (Real.exp x) ≤ min R (Real.exp y) := min_le_min_left _ hexy
    rw [abs_of_nonneg (sub_nonneg.mpr hmine), abs_of_nonneg (sub_nonneg.mpr hxy)]
    by_cases hx : R ≤ Real.exp x
    · rw [min_eq_left hx, min_eq_left (hx.trans hexy), sub_self]
      positivity
    · have hxR : x ≤ Real.log R := (Real.le_log_iff_exp_le hR).mpr (le_of_not_ge hx)
      let z := min y (Real.log R)
      have hxz : x ≤ z := le_min hxy hxR
      have hzR : z ≤ Real.log R := min_le_right _ _
      have hzy : z ≤ y := min_le_left _ _
      have hd (t : ℝ) (_ : t ∈ Set.Icc x z) : DifferentiableAt ℝ Real.exp t := Real.differentiable_exp t
      have hdB (t : ℝ) (ht : t ∈ Set.Icc x z) : ‖deriv Real.exp t‖ ≤ R := by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (Real.exp_le_exp.mpr (ht.2.trans hzR)).trans (Real.exp_log hR).le
      have h := (convex_Icc x z).norm_image_sub_le_of_norm_deriv_le hd hdB (Set.left_mem_Icc.mpr hxz) (Set.right_mem_Icc.mpr hxz)
      have hez : Real.exp z = min R (Real.exp y) := by
        dsimp [z]
        by_cases hy : y ≤ Real.log R
        · rw [min_eq_left hy, min_eq_right ((Real.exp_le_exp.mpr hy).trans (Real.exp_log hR).le)]
        · rw [min_eq_right (le_of_not_ge hy), Real.exp_log hR,
            min_eq_left ((Real.exp_log hR).ge.trans (Real.exp_le_exp.mpr (le_of_not_ge hy)))]
      rw [min_eq_right (le_of_not_ge hx)]
      have h' : min R (Real.exp y) - Real.exp x ≤ R * (z-x) := by
        have h' : Real.exp z - Real.exp x ≤ R * (z-x) := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxz)),
            abs_of_nonneg (sub_nonneg.mpr hxz)] using h
        simpa only [hez] using h'
      exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hR.le)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |min R (Real.exp x) - min R (Real.exp y)| ≤ R * |x-y|
  rcases le_total x y with hxy | hyx
  · simpa only [abs_sub_comm] using hb x y hxy
  · exact hb y x hyx

private theorem global_private_clipped_taper_exp_lipschitz (Y ε : ℝ) (hε : 0 < ε) (hR : 0 < Y+ε) :
    LipschitzWith (⟨|ε⁻¹|, abs_nonneg _⟩ * ⟨Y+ε, hR.le⟩)
      (fun t : ℝ => max 0 (min 1 ((Y+ε-Real.exp t)/ε))) := by
  have hc := global_private_clipped_exp_lipschitz (Y+ε) hR
  have hp : LipschitzWith ⟨|ε⁻¹|, abs_nonneg _⟩
      (fun r : ℝ => max 0 (min 1 ((Y+ε-r)/ε))) := by
    apply LipschitzWith.const_max
    apply LipschitzWith.const_min
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |(Y + ε - x)/ε - (Y + ε - y)/ε| ≤ |ε⁻¹| * |x-y|
    have he : (Y+ε-x)/ε - (Y+ε-y)/ε = (y-x)*ε⁻¹ := by ring
    rw [he, abs_mul, abs_sub_comm]
    exact le_of_eq (mul_comm _ _)
  have hh := hp.comp hc
  have heq : ((fun r : ℝ => max 0 (min 1 ((Y+ε-r)/ε))) ∘
      (fun x : ℝ => min (Y+ε) (Real.exp x))) =
      (fun x : ℝ => max 0 (min 1 ((Y+ε-Real.exp x)/ε))) := by
    funext x
    simp only [Function.comp_apply]
    by_cases h : Y+ε ≤ Real.exp x
    · rw [min_eq_left h]
      simp only [sub_self, zero_div, min_eq_right (by norm_num : (0:ℝ) ≤ 1), max_self]
      have h2 : (Y+ε-Real.exp x)/ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      rw [min_eq_right (h2.trans (by norm_num)), max_eq_left h2]
    · rw [min_eq_right (le_of_not_ge h)]
  rwa [heq] at hh

private theorem global_private_native_taper_flow_lipschitz (c g : Cover F ζ hζ)
    (Y ε : ℝ) (hε : 0 < ε) (hR : 0 < Y+ε)
    (w : NumberField.InfinitePlace F) (i : Fin 6) :
    LipschitzWith ((⟨|ε⁻¹|, abs_nonneg _⟩ * ⟨Y+ε, hR.le⟩) * 4)
      (fun t : ℝ => max 0 (min 1 ((Y+ε-NormalCoefficient.normalRadial c
        (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPSmoothActualFlowData.flow F (w,i) t)))/ε))) := by
  have h := (global_private_clipped_taper_exp_lipschitz Y ε hε hR).comp
    (global_private_native_log_radial_flow_lipschitz c g w i)
  have hr (a : Cover F ζ hζ) : 0 < NormalCoefficient.normalRadial c a := Real.exp_pos _
  simpa only [Function.comp_def, Real.exp_log (hr _)] using h

private theorem global_cutoff_upper_admissible
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (Y ε : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) (hε : 0 < ε) :
    KPMsFixedHaarDisintegration.AdmissibleCutoff A (Y + ε) := by
  refine ⟨by linarith [hY.1], hY.2.trans ?_⟩
  unfold KPMsFixedHaarDisintegration.logHeight
  exact div_le_div_of_nonneg_right (Real.log_le_log hY.1 (by linarith)) (by positivity)

private theorem global_cutoff_zero_off_upper_core
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y ε : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) (hε : 0 < ε)
    (x : X F ζ hζ) (hx : x ∉ quotientCore A P (Y + ε)) :
    CutoffApproximation.coreCutoff A R P D Y ε x = 0 := by
  have hYe := global_cutoff_upper_admissible A Y ε hY hε
  have hxe : P.projection U x ∈ KPMsFixedHaarDisintegration.cuspEnds A (Y + ε) := by
    simpa only [quotientCore, Set.mem_ofPred_eq, not_forall, not_not,
      KPMsFixedHaarDisintegration.cuspEnds, Set.mem_iUnion, endSet] using hx
  obtain ⟨⟨z,r⟩,hr⟩ := (D.chart_range (Y + ε) hYe).symm ▸ hxe
  have hm : Y + ε < D.modulus (P.projection U x) := by
    rw [← hr, D.chart_modulus]
    exact r.property
  have hn : x ∉ quotientCore A P Y := by
    intro hc
    apply hx
    exact FiniteSlabCoreShell.quotientCore_mono A P hY.1 (by linarith) hc
  simp only [CutoffApproximation.coreCutoff, ite_eq_right hn]
  have hd : (Y + ε - D.modulus (P.projection U x)) / ε ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  rw [min_eq_right (hd.trans (by norm_num)), max_eq_left hd]

section SwitchingGeometry
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (D : KPMsFixedHaarDisintegration.Disintegration A R P)

private theorem modulus_on_literal_lift (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (j : Cusps A) (p : KPCuspCharts.Cross F) (r : ℝ) (hr : Y < r) :
    D.modulus (Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
      ((KPCuspSiegel.action F ((A.cuspAtlas j.1).representative j.2) (KPCuspCharts.toArch F
        (p, KPMsFixedHaarDisintegration.logHeight (F := F) r))), A.representative j.1)) = r := by
  let rr : Set.Ioi Y := ⟨r,hr⟩
  let b := KPMsFixedHaarDisintegration.sectionShape F hF D.radial.slot
    ⟨r, lt_trans hY.1 hr⟩
  let q : KPCuspCharts.Cross F := (p.1, p.2 - b)
  have hq : (q.1, q.2 + b) = p := by
    dsimp [q]
    simp
  have he := D.chart_formula Y hY j q rr
  change D.chart Y hY (⟨j, Quotient.mk _ q⟩,rr) =
    Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
      ((KPCuspSiegel.action F ((A.cuspAtlas j.1).representative j.2) (KPCuspCharts.toArch F
        ((q.1, q.2 + b), KPMsFixedHaarDisintegration.logHeight (F := F) r))),
          A.representative j.1) at he
  rw [hq] at he
  rw [← he]
  exact D.chart_modulus Y hY _ rr

private theorem cusp_product_projection (j : Cusps A)
    (a : KPSmoothActualFlowData.GInfinity F) (η : rootsOfUnity 3 F)
    (u : U.toOpenSubgroup) :
    P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val)) =
    Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
      (KPCuspSiegel.action F ((A.cuspAtlas j.1).representative j.2)
        (KPMsFixedHaarDisintegration.archBasepoint F a), A.representative j.1) := by
  let σ := (A.cuspAtlas j.1).representative j.2
  let σa : KPSmoothActualFlowData.GInfinity F := fun w =>
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map w.embedding σ.out)
  have hσ : cuspRepresentative A j = (rationalHom (ζ := ζ) (hζ := hζ) σ).val :=
    (rationalHom_out σ).symm
  have he : cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
      (KPBoundedCuspFrames.actualFiniteRepresentative A j).val =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (σa * a) * (A.representative j.1).val := by
    rw [hσ, rationalHom_product,
      (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    dsimp [KPBoundedCuspFrames.actualFiniteRepresentative]
    have hi := (insertion_commutes
      (F := F) (ζ := ζ) (hζ := hζ) a
      (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ σ)).symm
    change (_ * _) * _ * (_⁻¹ * _) = _
    rw [mul_assoc _ (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ σ).val
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a), hi.eq]
    dsimp [σa, σ]
    group
  rw [he]
  let c : KPFiniteCuspAtlas.FiniteCover F ζ hζ := A.representative j.1 *
    KPCuspGenuineMonodromy.central F ζ hζ η * u.val
  have hprod : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (σa * a) *
      (A.representative j.1).val * KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (σa * a) * c.val := by
    simp only [c, Subgroup.coe_mul, mul_assoc]
    rfl
  rw [hprod, P.formula]
  have ha : KPMsFixedHaarDisintegration.archBasepoint F (σa * a) =
      KPCuspSiegel.action F σ (KPMsFixedHaarDisintegration.archBasepoint F a) := by
    funext i
    change KPArch.action (σa (KPCusp.complexPlace F i) * a (KPCusp.complexPlace F i)).out (0,0) = _
    rw [projective_action_mul]
    exact congrFun (archRational_action F σ (KPMsFixedHaarDisintegration.archBasepoint F a)) i
  rw [ha]
  apply Quotient.sound
  refine ⟨1, η⁻¹, u⁻¹, by simp [σ], ?_⟩
  dsimp [c]
  simp only [map_one, one_mul, map_inv]
  rw [← central_comm F ζ hζ η (A.representative j.1)]
  group

private theorem cusp_product_radius (j : Cusps A)
    (a : KPSmoothActualFlowData.GInfinity F) (η : rootsOfUnity 3 F)
    (u : U.toOpenSubgroup) :
    NormalCoefficient.normalRadial (cuspRepresentative A j)
      (cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val) =
    Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) *
      KPCuspLogShape.meanHeight _ (KPMsFixedHaarDisintegration.archBasepoint F a)) := by
  rw [normalRadial_finite_right _ _ u.val]
  have hz : KPSmoothLocalQuotientCharts.centreMap F ζ hζ η =
      (KPCuspGenuineMonodromy.central F ζ hζ η).val := rfl
  rw [hz, normalRadial_finite_right, normalRadial_finite_right]
  unfold NormalCoefficient.normalRadial
  rw [inv_mul_cancel_left]
  have hi : KPSmoothLocalQuotientCharts.archProjection F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) = a :=
    PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion F ζ hζ a
  rw [hi]
  rfl

private theorem cusp_product_cutoff (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (ε : ℝ) (hε : 0 < ε) (j : Cusps A)
    (a : KPSmoothActualFlowData.GInfinity F) (η : rootsOfUnity 3 F)
    (u : U.toOpenSubgroup)
    (hr : Y < NormalCoefficient.normalRadial (cuspRepresentative A j)
      (cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val)) :
    CutoffApproximation.coreCutoff A R P D Y ε (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val)) =
    max 0 (min 1 ((Y + ε - NormalCoefficient.normalRadial (cuspRepresentative A j)
      (cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val)) / ε)) := by
  let z := (KPCuspCharts.toArchHomeomorph F (KPCuspCharts.positive_dimension F hF)).symm
    (KPMsFixedHaarDisintegration.archBasepoint F a)
  have hz : KPCuspCharts.toArch F z = KPMsFixedHaarDisintegration.archBasepoint F a :=
    (KPCuspCharts.toArchHomeomorph F (KPCuspCharts.positive_dimension F hF)).apply_symm_apply _
  let r := Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * z.2)
  have he : NormalCoefficient.normalRadial (cuspRepresentative A j)
      (cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val) = r := by
    rw [cusp_product_radius, ← hz, KPCuspCharts.toArch_meanHeight F
      (KPCuspCharts.positive_dimension F hF)]
  have hYr : Y < r := he ▸ hr
  have ht : KPMsFixedHaarDisintegration.logHeight (F := F) r = z.2 := by
    unfold KPMsFixedHaarDisintegration.logHeight r
    rw [Real.log_exp]
    have hd : 0 < (KPCuspLogShape.dimension F : ℝ) := by
      exact_mod_cast KPCuspCharts.positive_dimension F hF
    field_simp
  have hp := cusp_product_projection A P j a η u
  rw [← hz] at hp
  change P.projection U _ = Quotient.mk _
    (KPCuspSiegel.action F ((A.cuspAtlas j.1).representative j.2)
      (KPCuspCharts.toArch F (z.1,z.2)), A.representative j.1) at hp
  rw [← ht] at hp
  have hm : D.modulus (P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val))) = r := by
    rw [hp]
    exact modulus_on_literal_lift A R P D Y hY j z.1 r hYr
  have hn : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (KPBoundedCuspFrames.actualFiniteRepresentative A j).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val) ∉ quotientCore A P Y := by
    simp only [quotientCore, Set.mem_ofPred_eq, not_forall, not_not]
    refine ⟨j, ?_⟩
    rw [hp]
    refine ⟨KPCuspSiegel.projection F _ _, ⟨_, ⟨KPCuspCharts.toArch F
      (z.1, KPMsFixedHaarDisintegration.logHeight (F := F) r), ?_, rfl⟩, rfl⟩, rfl⟩
    change KPMsFixedHaarDisintegration.logHeight (F := F) Y <
      KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F _)
    rw [KPCuspCharts.toArch_meanHeight F (KPCuspCharts.positive_dimension F hF), ht]
    have hd : 0 < (2 * (KPCuspLogShape.dimension F : ℝ)) := by
      have := KPCuspCharts.positive_dimension F hF
      positivity
    rw [← ht]
    exact div_lt_div_of_pos_right (Real.log_lt_log hY.1 hYr) hd
  rw [CutoffApproximation.coreCutoff, ite_eq_right hn, hm, he]
end SwitchingGeometry

private theorem global_cutoff_modulus_continuousOn_ends
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) :
    ContinuousOn D.modulus (KPMsFixedHaarDisintegration.cuspEnds A Y) := by
  rw [← D.chart_range Y hY, ← Set.image_univ]
  apply (D.chart_embedding Y hY).isInducing.continuousOn_image_iff.mpr
  have he : D.modulus ∘ D.chart Y hY = fun p => p.2.val := by
    funext p
    exact D.chart_modulus Y hY p.1 p.2
  rw [he]
  exact (continuous_subtype_val.comp continuous_snd).continuousOn
private theorem global_cutoff_continuousAt_off_core
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P) (Y ε : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (x : X F ζ hζ) (hx : x ∉ quotientCore A P Y) :
    ContinuousAt (CutoffApproximation.coreCutoff A R P D Y ε) x := by
  have hopen := (FiniteSlabCoreShell.isClosed_quotientCore A P Y).isOpen_compl
  have hmem : x ∈ (quotientCore A P Y)ᶜ := hx
  have he : ∀ᶠ y in 𝓝 x, CutoffApproximation.coreCutoff A R P D Y ε y =
      max 0 (min 1 ((Y + ε - D.modulus (P.projection U y)) / ε)) := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact ite_eq_right hy
  have hχ : ContinuousAt (fun y : X F ζ hζ =>
      max 0 (min 1 ((Y + ε - D.modulus (P.projection U y)) / ε))) x := by
    have hm : ContinuousAt (fun y => D.modulus (P.projection U y)) x := by
      apply ((global_cutoff_modulus_continuousOn_ends A R P D Y hY).comp (P.continuous U).continuousOn ?_).continuousAt (hopen.mem_nhds hmem)
      intro y hy
      simpa only [quotientCore, Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_not,
        KPMsFixedHaarDisintegration.cuspEnds, Set.mem_iUnion, endSet] using hy
    exact continuousAt_const.max (continuousAt_const.min
      ((continuousAt_const.sub hm).div_const ε))
  exact hχ.congr (Filter.EventuallyEq.symm he)

private theorem global_end_closure_subset_lower
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (j : Cusps A) (B Y : ℝ)
    (hB : KPMsFixedHaarDisintegration.AdmissibleCutoff A B) (hBY : B < Y) :
    closure (endSet A j Y) ⊆ endSet A j B := by
  let τ := KPMsFixedHaarDisintegration.logHeight (F := F) B
  let T := KPMsFixedHaarDisintegration.logHeight (F := F) Y
  have hτ : A.threshold ≤ τ := hB.2
  have hT : τ < T := by
    apply (div_lt_div_iff_of_pos_right ?_).mpr
    · exact Real.log_lt_log hB.1 hBY
    · exact mul_pos (by norm_num) (by exact_mod_cast KPCuspCharts.positive_dimension F hF)
  let L := fun (a : Cusps A) (z : KPCuspCharts.Coordinates F) =>
    Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
      (((A.cuspAtlas a.1).representative a.2 • KPCuspCharts.toArch F z), A.representative a.1)
  let t := fun (a : Cusps A) (x : KPMsFixedHaarDisintegration.Spherical F ζ hζ U) =>
    if h : ∃ z : KPCuspCharts.Coordinates F, τ < z.2 ∧ L a z = x
    then (Classical.choose h).2 else 0
  obtain ⟨hrange, hcoord, -, -, -, -⟩ :=
    KPActualCollarBuffer.actual_height_descent F ζ hζ hF U A τ hτ
  have hrangeT := (KPActualCollarBuffer.actual_height_descent F ζ hζ hF U A T
    (hτ.trans hT.le)).1
  have hm : endSet A j Y ⊆ endSet A j B := by
    apply Set.image_mono
    apply Set.image_mono
    apply Set.image_mono
    exact fun z hz => lt_of_lt_of_le hT hz.le
  intro x hx
  by_contra hxb
  have hfront : x ∈ frontier (endSet A j B) := by
    exact ⟨closure_mono hm hx, fun hi => hxb (interior_subset hi)⟩
  obtain ⟨V, hV, hxV, hbound⟩ :=
    (KPActualCollarBuffer.actual_boundary_zero_buffer F ζ hζ hF U A τ T hτ hT).1 j x hfront
  obtain ⟨y, hyV, hyY⟩ := (mem_closure_iff.mp hx V hV hxV)
  obtain ⟨z, hz, hzy⟩ := (show y ∈ L j '' {z : KPCuspCharts.Coordinates F | T < z.2} from
    (hrangeT j).symm ▸ hyY)
  have htz : t j y = z.2 := by
    rw [← hzy]
    exact hcoord j z (lt_trans hT hz)
  have hb : t j y < T := hbound y hyV (hm hyY)
  rw [htz] at hb
  exact (not_lt_of_ge hb.le) hz
private theorem global_core_upper_mem_nhds
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (Y T : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) (hYT : Y < T)
    (x : X F ζ hζ) (hx : x ∈ quotientCore A P Y) :
    quotientCore A P T ∈ 𝓝 x := by
  let C := ⋃ j : Cusps A, (P.projection U) ⁻¹' closure (endSet A j T)
  have hc : IsClosed C := isClosed_iUnion_of_finite (fun j => isClosed_closure.preimage (P.continuous U))
  have hxc : x ∈ Cᶜ := by
    simp only [C, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, not_exists]
    intro j hj
    exact hx j (global_end_closure_subset_lower A j Y T hY hYT hj)
  apply mem_of_superset (hc.isOpen_compl.mem_nhds hxc)
  intro y hy j hj
  apply hy
  exact Set.mem_iUnion.mpr ⟨j, subset_closure hj⟩
private theorem global_cutoff_modulus_le_on_upper_core
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P) (Y T : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) (hYT : Y ≤ T)
    (x : X F ζ hζ) (hx : x ∈ quotientCore A P T) (hxY : x ∉ quotientCore A P Y) :
    D.modulus (P.projection U x) ≤ T := by
  have he : P.projection U x ∈ KPMsFixedHaarDisintegration.cuspEnds A Y := by
    simpa only [quotientCore, Set.mem_ofPred_eq, not_forall, not_not,
      KPMsFixedHaarDisintegration.cuspEnds, Set.mem_iUnion, endSet] using hxY
  obtain ⟨⟨⟨j,q⟩,r⟩,hr⟩ := (D.chart_range Y hY).symm ▸ he
  rw [← hr, D.chart_modulus]
  by_contra hn
  have hTr : T < r.val := lt_of_not_ge hn
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  have hT : 0 < T := hY.1.trans_le hYT
  have hlog : KPMsFixedHaarDisintegration.logHeight (F := F) T <
      KPMsFixedHaarDisintegration.logHeight (F := F) r.val := by
    apply (div_lt_div_iff_of_pos_right ?_).mpr
    · exact Real.log_lt_log hT hTr
    · exact mul_pos (by norm_num) (by exact_mod_cast KPCuspCharts.positive_dimension F hF)
  apply hx j
  rw [← hr, D.chart_formula]
  apply Set.mem_image_of_mem
  apply Set.mem_image_of_mem
  apply Set.mem_image_of_mem
  change KPMsFixedHaarDisintegration.logHeight (F := F) T <
    KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F _)
  rwa [KPCuspCharts.toArch_meanHeight F (KPCuspCharts.positive_dimension F hF)]
private theorem global_cutoff_continuousAt_on_core
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P) (Y ε : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) (hε : 0 < ε)
    (x : X F ζ hζ) (hx : x ∈ quotientCore A P Y) :
    ContinuousAt (CutoffApproximation.coreCutoff A R P D Y ε) x := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hδ : 0 < η * ε / 2 := by positivity
  filter_upwards [global_core_upper_mem_nhds A P Y (Y + η * ε / 2) hY (by linarith) x hx] with y hy
  have hb : CutoffApproximation.coreCutoff A R P D Y ε y ≤ 1 := by
    unfold CutoffApproximation.coreCutoff
    split_ifs
    · rfl
    · exact max_le (by norm_num) (min_le_left _ _)
  have hl : 1 - η / 2 ≤ CutoffApproximation.coreCutoff A R P D Y ε y := by
    by_cases hyY : y ∈ quotientCore A P Y
    · rw [CutoffApproximation.coreCutoff, ite_eq_left hyY]
      linarith
    · have hm := global_cutoff_modulus_le_on_upper_core A R P D Y (Y + η * ε / 2) hY (by linarith) y hy hyY
      rw [CutoffApproximation.coreCutoff, ite_eq_right hyY]
      apply le_trans _ (le_max_right _ _)
      apply le_min (by linarith)
      apply (le_div_iff₀ hε).mpr
      nlinarith
  have hxχ : CutoffApproximation.coreCutoff A R P D Y ε x = 1 := ite_eq_left hx
  rw [hxχ, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hb)]
  linarith

section NativeSwitching
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (D : KPMsFixedHaarDisintegration.Disintegration A R P)

private theorem of_upper_supporting_branches {α : Type*} [PseudoMetricSpace α]
    {κ : ℝ≥0} (f : α → ℝ) (hbound : ∀ x, f x ≤ 1)
    (hsupport : ∀ x, f x < 1 → ∃ g : α → ℝ,
      LipschitzWith κ g ∧ g x = f x ∧ ∀ y, f y ≤ g y) :
    LipschitzWith κ f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  by_cases hxy : f x ≤ f y
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    by_cases hx : f x < 1
    · obtain ⟨g, hg, he, hb⟩ := hsupport x hx
      have h := hg.dist_le_mul y x
      rw [Real.dist_eq] at h
      calc
        f y - f x ≤ g y - g x := by rw [he]; exact sub_le_sub_right (hb y) _
        _ ≤ |g y - g x| := le_abs_self _
        _ ≤ κ * dist x y := by simpa only [dist_comm] using h
    · have hxe : f x = 1 := le_antisymm (hbound x) (le_of_not_gt hx)
      have hye : f y = 1 := le_antisymm (hbound y) (hxe ▸ hxy)
      simp only [hxe, hye, sub_self]
      positivity
  · have hyx := lt_of_not_ge hxy
    rw [abs_of_nonneg (sub_nonneg.mpr hyx.le)]
    have hy : f y < 1 := lt_of_lt_of_le hyx (hbound x)
    obtain ⟨g, hg, he, hb⟩ := hsupport y hy
    have h := hg.dist_le_mul x y
    rw [Real.dist_eq] at h
    calc
      f x - f y ≤ g x - g y := by rw [he]; exact sub_le_sub_right (hb x) _
      _ ≤ |g x - g y| := le_abs_self _
      _ ≤ κ * dist x y := h

private theorem native_flow_upper_branches (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (ε : ℝ) (hε : 0 < ε)
    (w : NumberField.InfinitePlace F) (i : Fin 6) (x : X F ζ hζ) :
    LipschitzWith (Real.nnabs (4 * (Y + ε) / ε))
      (fun t => CutoffApproximation.coreCutoff A R P D Y ε
        (KPSmoothActualFlowData.rightTranslate F ζ hζ
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
            (KPSmoothActualFlowData.flow F (w,i) t)) x)) := by
  let q := fun t : ℝ => KPSmoothActualFlowData.rightTranslate F ζ hζ
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F (w,i) t))
  let χ := CutoffApproximation.coreCutoff A R P D Y ε
  have hb (y : X F ζ hζ) : χ y ≤ 1 := by
    unfold χ CutoffApproximation.coreCutoff
    split_ifs
    · rfl
    · exact max_le (by norm_num) (min_le_left _ _)
  apply of_upper_supporting_branches _ (fun t => hb (q t x))
  intro t ht
  have hx : q t x ∉ quotientCore A P Y := by
    intro hx
    have he : χ (q t x) = 1 := by simp [χ, CutoffApproximation.coreCutoff, hx]
    exact (ne_of_lt ht) he
  have hj : ∃ j : Cusps A, q t x ∈ ActualFrames.cuspEnd A P j Y := by
    change ¬ ∀ j : Cusps A, P.projection U (q t x) ∉ endSet A j Y at hx
    simpa only [not_forall, not_not, ActualFrames.cuspEnd, Set.mem_preimage] using hx
  obtain ⟨j,hj⟩ := hj
  obtain ⟨g, hg⟩ := ActualFrames.cuspLift_exists A P j Y (q t x) hj
  obtain ⟨p,k,r,η,u,hYr,hr,he⟩ :=
    ActualFrames.admissibleFrame_eq_actualCuspLift A Y hY j (q t x) g hg.2
  let a := balancedArch (ζ := ζ) (hζ := hζ) p k r
  let d := KPBoundedCuspFrames.actualFiniteRepresentative A j
  change g = cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
    d.val * KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val at he
  let α := fun s : ℝ => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (KPSmoothActualFlowData.flow F (w,i) s)
  have hzero : α 0 = 1 := by
    dsimp [α]
    rw [(KPSmoothActualFlowData.flow_properties F (w,i)).1,
      (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1]
  have hq (s : ℝ) : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (g * α (s-t)) = q s x := by
    change KPSmoothActualFlowData.rightTranslate F ζ hζ (α (s-t))
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) = q s x
    rw [hg.1]
    change KPSmoothQuotientTranslationFlow.rightTranslation
      (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (α (s-t))
      (KPSmoothQuotientTranslationFlow.rightTranslation
        (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (α t) x) =
      KPSmoothQuotientTranslationFlow.rightTranslation
        (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (α s) x
    change (KPSmoothQuotientTranslationFlow.rightTranslation
      (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (α (s-t)) ∘
      KPSmoothQuotientTranslationFlow.rightTranslation
        (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (α t)) x = _
    rw [← congrFun (KPSmoothQuotientTranslationFlow.rightTranslation_mul
      (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (α t) (α (s-t))) x]
    have ha : α t * α (s-t) = α s := by
      dsimp [α]
      rw [← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1,
        ← (KPSmoothActualFlowData.flow_properties F (w,i)).2.1]
      congr 2
      ring
    rw [ha]
  have hprod (s : ℝ) : g * α (s-t) = cuspRepresentative A j *
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (a * KPSmoothActualFlowData.flow F (w,i) (s-t)) * d.val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val := by
    rw [he]
    dsimp [KPBoundedCuspFrames.actualCuspLift, a, d]
    rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    have h1 := insertion_commutes (F := F) (ζ := ζ) (hζ := hζ)
      (KPSmoothActualFlowData.flow F (w,i) (s-t)) u.val
    have h2 := insertion_commutes (F := F) (ζ := ζ) (hζ := hζ)
      (KPSmoothActualFlowData.flow F (w,i) (s-t)) (KPCuspGenuineMonodromy.central F ζ hζ η)
    have h3 := insertion_commutes (F := F) (ζ := ζ) (hζ := hζ)
      (KPSmoothActualFlowData.flow F (w,i) (s-t)) d
    change _ * d.val * (KPCuspGenuineMonodromy.central F ζ hζ η).val *
      u.val.val * α (s-t) = _
    rw [mul_assoc _ u.val.val, ← h1.eq, ← mul_assoc,
      mul_assoc _ (KPCuspGenuineMonodromy.central F ζ hζ η).val, ← h2.eq, ← mul_assoc,
      mul_assoc _ d.val, ← h3.eq, ← mul_assoc]
    simp only [d, mul_assoc]
    rfl
  let b := fun s : ℝ => max 0 (min 1 ((Y + ε -
    NormalCoefficient.normalRadial (cuspRepresentative A j) (g * α (s-t))) / ε))
  have hl : LipschitzWith (Real.nnabs (4 * (Y + ε) / ε)) b := by
    have hn := global_private_native_taper_flow_lipschitz (cuspRepresentative A j) g Y ε hε
      (by linarith [hY.1]) w i
    have heK : (⟨|ε⁻¹|, abs_nonneg _⟩ * ⟨Y+ε, (by linarith [hY.1])⟩ * 4 : ℝ≥0) =
        Real.nnabs (4 * (Y + ε) / ε) := by
      apply NNReal.eq
      change |ε⁻¹| * (Y+ε) * 4 = |4*(Y+ε)/ε|
      have hpos : 0 < 4 * (Y+ε) / ε := div_pos (mul_pos (by norm_num) (by linarith [hY.1])) hε
      rw [abs_of_pos (inv_pos.mpr hε), abs_of_pos hpos]
      ring
    rw [heK] at hn
    apply LipschitzWith.of_dist_le_mul
    intro s v
    have hh := hn.dist_le_mul (s-t) (v-t)
    have heD : dist (s-t) (v-t) = dist s v := by
      simp only [Real.dist_eq]
      congr 1
      ring
    rw [heD] at hh
    exact hh
  refine ⟨b,hl,?_,?_⟩
  · have hgR : NormalCoefficient.normalRadial (cuspRepresentative A j) g = r := by
      rw [he]
      rw [normalRadial_finite_right _ _ u.val]
      change NormalCoefficient.normalRadial (cuspRepresentative A j)
        (cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          d.val * (KPCuspGenuineMonodromy.central F ζ hζ η).val) = r
      rw [normalRadial_finite_right, normalRadial_finite_right]
      have hf := NormalCoefficient.normalRadial_cuspLift A j p k r hr
      simpa [cuspLift, normalRadial_finite_right, a] using hf
    have hc := cusp_product_cutoff A R P D Y hY ε hε j a η u
      (by rw [← he]; exact hgR ▸ hYr)
    dsimp [b]
    rw [sub_self, hzero, mul_one, ← hg.1]
    change χ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (cuspRepresentative A j * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        d.val * KPSmoothLocalQuotientCharts.centreMap F ζ hζ η * u.val.val)) = _ at hc
    rw [← he] at hc
    exact hc.symm
  · intro s
    by_cases hs : Y < NormalCoefficient.normalRadial (cuspRepresentative A j) (g * α (s-t))
    · have hc := cusp_product_cutoff A R P D Y hY ε hε j
        (a * KPSmoothActualFlowData.flow F (w,i) (s-t)) η u
        (by rwa [← hprod])
      rw [← hprod, hq] at hc
      exact le_of_eq hc
    · have hs' := le_of_not_gt hs
      have heB : b s = 1 := by
        dsimp [b]
        rw [min_eq_left ((le_div_iff₀ hε).mpr (by linarith)), max_eq_right (by norm_num)]
      rw [heB]
      exact hb _
end NativeSwitching

theorem global_coreCutoff_native_regular
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (ε : ℝ) (hε : 0 < ε) :
    Continuous (fun x : X F ζ hζ => (CutoffApproximation.coreCutoff A R P D Y ε x : ℂ)) ∧
    HasCompactSupport (fun x : X F ζ hζ => (CutoffApproximation.coreCutoff A R P D Y ε x : ℂ)) ∧
    ∀ (w : NumberField.InfinitePlace F) (i : Fin 6) (x : X F ζ hζ),
      LipschitzWith (Real.nnabs (4 * (Y + ε) / ε))
        (fun t : ℝ => (CutoffApproximation.coreCutoff A R P D Y ε
          (KPSmoothActualFlowData.rightTranslate F ζ hζ
            (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
              (KPSmoothActualFlowData.flow F (w,i) t)) x) : ℂ)) := by
  have hs : HasCompactSupport (fun x : X F ζ hζ => (CutoffApproximation.coreCutoff A R P D Y ε x : ℂ)) := by
    obtain ⟨hc,_,_⟩ := TruncatedL2Geometry.quotientCore_compact_measurable_finite A R P
      (Y+ε) (global_cutoff_upper_admissible A Y ε hY hε)
    apply HasCompactSupport.intro' hc (FiniteSlabCoreShell.isClosed_quotientCore A P (Y+ε))
    intro x hx
    rw [global_cutoff_zero_off_upper_core A R P D Y ε hY hε x hx]
    exact Complex.ofReal_zero
  refine ⟨?_, hs, ?_⟩
  · apply Complex.continuous_ofReal.comp
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ quotientCore A P Y
    · exact global_cutoff_continuousAt_on_core A R P D Y ε hY hε x hx
    · exact global_cutoff_continuousAt_off_core A R P D Y ε hY x hx
  · intro w i x
    have h := native_flow_upper_branches A R P D Y hY ε hε w i x
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa only [Complex.isometry_ofReal.dist_eq] using h.dist_le_mul s t

end DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.LipschitzCutoffExhaustion
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open scoped Classical NumberField Topology ENNReal
open MeasureTheory Filter
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.NativeCutoffExhaustion
open KPMsGreenFlux
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation renaming admissible_mono → admissible_mono
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation renaming modulus_gt_of_not_core → modulus_gt_of_not_core
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation renaming cutoff_bound → cutoff_bound
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (D : KPMsFixedHaarDisintegration.Disintegration A R P)

 def cutoff (Y : ℝ) (n : ℕ) (x : X F ζ hζ) : ℂ :=
  (ActualSharpStokes.CutoffApproximation.coreCutoff A R P D (Y + n) (Y + n) x : ℂ)

 theorem cutoff_regular (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (n : ℕ) :
    Continuous (cutoff A R P D Y n) ∧ HasCompactSupport (cutoff A R P D Y n) ∧
      (∀ x, ‖cutoff A R P D Y n x‖ ≤ 1) ∧
      ∀ (w : NumberField.InfinitePlace F) (i : Fin 6) (x : X F ζ hζ),
        LipschitzWith 8 (fun t : ℝ => cutoff A R P D Y n
          (KPSmoothActualFlowData.rightTranslate F ζ hζ
            (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
              (KPSmoothActualFlowData.flow F (w,i) t)) x)) := by
  have hYn : 0 < Y + (n : ℝ) := add_pos_of_pos_of_nonneg hY.1 (Nat.cast_nonneg _)
  obtain ⟨hc, hs, hl⟩ := ActualSharpStokes.WeakCutoffSources.global_coreCutoff_native_regular
    A R P D (Y+n) (admissible_mono A hY (le_add_of_nonneg_right (Nat.cast_nonneg _))) (Y+n) hYn
  refine ⟨hc, hs, ?_, ?_⟩
  · intro x
    simpa only [cutoff, Complex.norm_real, Real.norm_eq_abs] using
      cutoff_bound A R P D (Y+n) (Y+n) x
  · intro w i x
    have he : Real.nnabs (4 * (Y + (n : ℝ) + (Y + (n : ℝ))) / (Y + (n : ℝ))) = 8 := by
      apply Subtype.ext
      change |4 * (Y + (n : ℝ) + (Y + (n : ℝ))) / (Y + (n : ℝ))| = 8
      rw [show 4 * (Y + (n : ℝ) + (Y + (n : ℝ))) / (Y + (n : ℝ)) = 8 by
        field_simp; ring]
      norm_num
    simpa only [cutoff, he] using hl w i x

private theorem cutoff_eventually_one (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) (x : X F ζ hζ) :
    ∀ᶠ n : ℕ in atTop, cutoff A R P D Y n x = 1 := by
  have ht : Tendsto (fun n : ℕ => Y + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ Y tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (D.modulus (P.projection U x)))] with n hn
  have hx : x ∈ quotientCore A P (Y + (n : ℝ)) := by
    by_contra hxn
    have hm := modulus_gt_of_not_core A R P D (Y+n)
      (admissible_mono A hY (le_add_of_nonneg_right (Nat.cast_nonneg _))) x hxn
    exact (not_lt_of_ge hn) hm
  simp only [cutoff, ActualSharpStokes.CutoffApproximation.coreCutoff, ite_eq_left hx, Complex.ofReal_one]

 theorem cutoff_tendsto_one (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) (x : X F ζ hζ) :
    Tendsto (fun n : ℕ => cutoff A R P D Y n x) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [cutoff_eventually_one A R P D Y hY x] with n hn
    exact hn.symm)
end DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.NativeCutoffExhaustion

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspCutoffs.WeakIntegrationByParts
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory Filter
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation renaming cutoff_measurable → cutoff_measurable
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation renaming cutoff_bound → cutoff_bound
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation renaming modulus_gt_of_not_core → modulus_gt_of_not_core
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.CutoffApproximation renaming admissible_mono → admissible_mono
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes renaming continuous_core_integrable → continuous_core_integrable
open scoped NumberField Topology BigOperators
open MeasureTheory Filter
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming bottomRowJet → bottomRowJet
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming normalRadialJet_eq_bottomRowJet → normalRadialJet_eq_bottomRowJet
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources
namespace WeakFlowCalculus
open MeasureTheory.Measure Filter

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

end WeakFlowCalculus

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

private theorem compact_weighted_flow_bound
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (q : ℝ → X → X) (hq : Continuous (Function.uncurry q))
    (hz : ∀ x, q 0 x = x) (ha : ∀ s t x, q (s+t) x = q t (q s x))
    (χ J dJ : X → ℂ) (hχ : Continuous χ) (hJ : Continuous J) (hdJ : Continuous dJ)
    (hs : HasCompactSupport χ)
    (hderivJ : ∀ x t, HasDerivAt (fun s => J (q s x)) (dJ (q t x)) t)
    (L : ℝ≥0) (hLip : ∀ x, LipschitzOnWith L (fun t => χ (q t x)) (Set.Icc (-1 : ℝ) 1)) :
    ∃ B : X → ℝ, Integrable B μ ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x,
        ‖t⁻¹ • (χ (q t x) * J (q t x) - χ x * J x)‖ ≤ B x := by
  let K := (fun p : ℝ × X => q (-p.1) p.2) '' (Set.Icc (-1 : ℝ) 1 ×ˢ tsupport χ)
  have hK : IsCompact K := (isCompact_Icc.prod hs).image
    (hq.comp (continuous_fst.neg.prodMk continuous_snd))
  let K' := Function.uncurry q '' (Set.Icc (0 : ℝ) 1 ×ˢ K)
  have hK' : IsCompact K' := (isCompact_Icc.prod hK).image hq
  obtain ⟨Mχ, hMχ⟩ := hs.exists_bound_of_continuousOn hχ.continuousOn
  obtain ⟨MJ, hMJ⟩ := hK.exists_bound_of_continuousOn hJ.continuousOn
  obtain ⟨MD, hMD⟩ := hK'.exists_bound_of_continuousOn hdJ.continuousOn
  let C := max 0 Mχ * max 0 MD + (L : ℝ) * max 0 MJ
  let B := K.indicator (fun _ => C)
  have hB : Integrable B μ :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine ⟨B, hB, ?_⟩
  intro t ht ht1 x
  have htmem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
  change _ ≤ K.indicator (fun _ => C) x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    have hct : ‖χ (q t x)‖ ≤ max 0 Mχ := by
      by_cases hc : q t x ∈ tsupport χ
      · exact (hMχ _ hc).trans (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hc, norm_zero]
        exact le_max_left _ _
    have hcx : ‖χ (q t x) - χ x‖ ≤ (L : ℝ) * t := by
      have h := (hLip x).norm_sub_le htmem
        (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
      simpa only [hz, sub_zero, Real.norm_eq_abs, abs_of_pos ht] using h
    have hd : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖dJ (q s x)‖ ≤ max 0 MD := by
      intro s hs'
      have hqs : q s x ∈ K' := ⟨(s,x), ⟨Set.Ico_subset_Icc_self hs', hx⟩, rfl⟩
      exact (hMD _ hqs).trans (le_max_right _ _)
    have hj : ‖J (q t x) - J x‖ ≤ max 0 MD * t := by
      have h := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun s _ => (hderivJ x s).hasDerivWithinAt) hd t ⟨ht.le,ht1⟩
      simpa only [hz, sub_zero, mul_one] using h
    have he : χ (q t x) * J (q t x) - χ x * J x =
        χ (q t x) * (J (q t x) - J x) + (χ (q t x) - χ x) * J x := by ring
    have hN : ‖χ (q t x) * J (q t x) - χ x * J x‖ ≤ C * t := by
      rw [he]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      have hJx : ‖J x‖ ≤ max 0 MJ := (hMJ x hx).trans (le_max_right _ _)
      have h1 := mul_le_mul hct hj (norm_nonneg _) (le_max_left _ _)
      have h2 := mul_le_mul hcx hJx (norm_nonneg _) (by positivity)
      dsimp [C]
      nlinarith
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left hN (by positivity)).trans_eq (by field_simp)
  · rw [Set.indicator_of_notMem hx]
    have hχx : χ x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxs
      exact hx ⟨(0,x), ⟨by norm_num, hxs⟩, by simp [hz]⟩
    have hχt : χ (q t x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hts
      apply hx
      refine ⟨(t,q t x), ⟨htmem, hts⟩, ?_⟩
      change q (-t) (q t x) = x
      rw [← ha, add_neg_cancel, hz]
    simp [hχx, hχt]

private theorem weak_flow_integral_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : ℝ → X → X) (hq : ∀ t, MeasurePreserving (q t) μ μ)
    (hz : ∀ x, q 0 x = x)
    (f d : X → ℂ) (hf : Integrable f μ)
    (hderiv : ∀ᵐ x ∂μ, HasDerivAt (fun t => f (q t x)) (d x) 0)
    (B : X → ℝ) (hB : Integrable B μ)
    (hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ,
      ‖t⁻¹ • (f (q t x) - f x)‖ ≤ B x) :
    (∫ x, d x ∂μ) = 0 := by
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable
      (fun x => t⁻¹ • (f (q t x) - f x)) μ := by
    intro t
    have hqi : Integrable (fun x => f (q t x)) μ :=
      (hq t).integrable_comp_of_integrable hf
    exact (hqi.sub hf).aestronglyMeasurable.const_smul (t⁻¹ : ℝ)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun t : ℝ => t⁻¹ • (f (q t x) - f x))
      (𝓝[>] 0) (𝓝 (d x)) := by
    filter_upwards [hderiv] with x hx
    simpa only [zero_add, hz] using hx.tendsto_slope_zero_right
  have ht := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall hmeas) hbound hB hlim
  have heq (t : ℝ) :
      (∫ x, t⁻¹ • (f (q t x) - f x) ∂μ) = 0 := by
    have hqi : Integrable (fun x => f (q t x)) μ :=
      (hq t).integrable_comp_of_integrable hf
    have hm := hq t
    have hv := integral_map hm.measurable.aemeasurable
      (show AEStronglyMeasurable f (Measure.map (q t) μ) by
        rw [hm.map_eq]; exact hf.aestronglyMeasurable)
    rw [hm.map_eq] at hv
    rw [integral_smul, integral_sub hqi hf, ← hv, sub_self, smul_zero]
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall heq)) tendsto_const_nhds

private theorem weak_ibp_of_integrated_product_derivative
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (χ J dχ dJ : X → ℂ)
    (hf : Integrable (fun x => dχ x * J x + χ x * dJ x) μ)
    (hJ : Integrable (fun x => χ x * dJ x) μ)
    (hzero : (∫ x, dχ x * J x + χ x * dJ x ∂μ) = 0) :
    Integrable (fun x => dχ x * J x) μ ∧
      (∫ x, χ x * dJ x ∂μ) = -(∫ x, dχ x * J x ∂μ) := by
  have hχ : Integrable (fun x => dχ x * J x) μ := by
    convert hf.sub hJ using 1
    ext x
    simp
  refine ⟨hχ, ?_⟩
  rw [integral_add hχ hJ] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

 theorem compact_flow_weak_ibp
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (q : ℝ → X → X) (hq : Continuous (Function.uncurry q))
    (hμ : ∀ t, MeasurePreserving (q t) μ μ)
    (hz : ∀ x, q 0 x = x) (ha : ∀ s t x, q (s+t) x = q t (q s x))
    (χ J dχ dJ : X → ℂ) (hχ : Continuous χ) (hJ : Continuous J) (hdJ : Continuous dJ)
    (hs : HasCompactSupport χ)
    (hderivχ : ∀ᵐ x ∂μ, HasDerivAt (fun t => χ (q t x)) (dχ x) 0)
    (hderivJ : ∀ x t, HasDerivAt (fun s => J (q s x)) (dJ (q t x)) t)
    (L : ℝ≥0) (hLip : ∀ x, LipschitzOnWith L (fun t => χ (q t x)) (Set.Icc (-1 : ℝ) 1)) :
    Integrable (fun x => dχ x * J x) μ ∧
      (∫ x, χ x * dJ x ∂μ) = -(∫ x, dχ x * J x ∂μ) := by
  let f := fun x => χ x * J x
  let d := fun x => dχ x * J x + χ x * dJ x
  have hf : Integrable f μ :=
    (hχ.mul hJ).integrable_of_hasCompactSupport (hs.mul_right)
  have hderiv : ∀ᵐ x ∂μ, HasDerivAt (fun t => f (q t x)) (d x) 0 := by
    filter_upwards [hderivχ] with x hx
    simpa only [d, f, hz, Pi.mul_def] using hx.mul (hderivJ x 0)
  obtain ⟨B,hB,hbound⟩ := compact_weighted_flow_bound μ q hq hz ha
    χ J dJ hχ hJ hdJ hs hderivJ L hLip
  have hbf : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ,
      ‖t⁻¹ • (f (q t x) - f x)‖ ≤ B x := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
    exact Eventually.of_forall (hbound t ht ht1.le)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun t : ℝ => t⁻¹ • (f (q t x) - f x))
      (𝓝[>] 0) (𝓝 (d x)) := by
    filter_upwards [hderiv] with x hx
    simpa only [zero_add, hz] using hx.tendsto_slope_zero_right
  have hdmeas : AEStronglyMeasurable d μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) _ hlim
    intro t
    exact (((hμ t).integrable_comp_of_integrable hf).sub hf).aestronglyMeasurable.const_smul
      (t⁻¹ : ℝ)
  have hdint : Integrable d μ := by
    apply hB.mono' hdmeas
    filter_upwards [hlim] with x hx
    apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hx)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht1
    exact hbound t ht ht1.le x
  have hzint := weak_flow_integral_zero μ q hμ hz f d hf hderiv B hB hbf
  exact weak_ibp_of_integrated_product_derivative μ χ J dχ dJ hdint
    ((hχ.mul hdJ).integrable_of_hasCompactSupport hs.mul_right) hzint

 theorem flow_ae_differentiable
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [SFinite μ]
    (q : ℝ → X → X) (hq : Continuous (Function.uncurry q))
    (hμ : ∀ t, MeasurePreserving (q t) μ μ)
    (_hz : ∀ x, q 0 x = x) (ha : ∀ s t x, q (s+t) x = q t (q s x))
    (f : X → ℂ) (hf : Continuous f)
    (L : ℝ≥0) (hLip : ∀ x, LipschitzOnWith L (fun t => f (q t x)) (Set.Icc (-1 : ℝ) 1)) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t => f (q t x)) 0 := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have hν : ν Set.univ ≠ 0 := by
    simp [ν, Real.volume_Ioo]
  have hdall : ∀ x, ∀ᵐ t ∂ν, DifferentiableAt ℝ (fun s => f (q s x)) t := by
    intro x
    have hdiff := ((hLip x).mono Set.Ioo_subset_Icc_self).ae_differentiableWithinAt_real
      measurableSet_Ioo
    filter_upwards [hdiff, ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact ht.differentiableAt (isOpen_Ioo.mem_nhds htm)
  have hcont : Continuous (Function.uncurry (fun x t => f (q t x))) := by
    exact hf.comp (hq.comp continuous_swap)
  have hmeas : MeasurableSet {p : X × ℝ | DifferentiableAt ℝ (fun s => f (q s p.1)) p.2} :=
    measurableSet_of_differentiableAt_with_param ℝ hcont
  have hswap : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun s => f (q s x)) t :=
    (Measure.ae_ae_comm hmeas).1 (Eventually.of_forall hdall)
  have hν0 : ν ≠ 0 := fun h => hν (by rw [h]; simp)
  let : (ae ν).NeBot := ae_neBot.mpr hν0
  obtain ⟨t, ht⟩ := hswap.exists
  have hp : MeasurableSet {x : X | DifferentiableAt ℝ (fun s => f (q s x)) 0} := by
    exact hmeas.preimage (measurable_id.prodMk measurable_const)
  have htrans : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun s => f (q s (q t x))) 0 := by
    filter_upwards [ht] with x hx
    have hh := (show DifferentiableAt ℝ (fun s => f (q s x)) ((0 : ℝ) + t) by simpa using hx).comp 0
      ((differentiableAt_id (x := (0 : ℝ))).add_const t)
    convert hh using 1
    funext s
    simp only [Function.comp_def]
    rw [add_comm, ha]
    rfl
  have hm := hμ t
  have he := ae_map_iff (μ := μ) hm.measurable.aemeasurable hp
  rw [hm.map_eq] at he
  exact he.mpr htrans

 def nativeFlow (w : NumberField.InfinitePlace F) (i : Fin 6)
    (t : ℝ) (x : X F ζ hζ) : X F ζ hζ :=
  KPSmoothActualFlowData.rightTranslate F ζ hζ
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (KPSmoothActualFlowData.flow F (w,i) t)) x

 theorem nativeFlow_zero (w : NumberField.InfinitePlace F) (i : Fin 6)
    (x : X F ζ hζ) : nativeFlow w i 0 x = x := by
  unfold nativeFlow
  rw [(KPSmoothActualFlowData.flow_properties F (w,i)).1,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1]
  exact congrFun (KPSmoothQuotientTranslationFlow.rightTranslation_one
    (KPSmoothActualFlowData.rationalSubgroup F ζ hζ)) x

 theorem nativeFlow_add (w : NumberField.InfinitePlace F) (i : Fin 6)
    (s t : ℝ) (x : X F ζ hζ) : nativeFlow w i (s+t) x = nativeFlow w i t (nativeFlow w i s x) := by
  unfold nativeFlow
  rw [(KPSmoothActualFlowData.flow_properties F (w,i)).2.1,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  exact congrFun (KPSmoothQuotientTranslationFlow.rightTranslation_mul
    (KPSmoothActualFlowData.rationalSubgroup F ζ hζ) _ _) x

section ActualCutoffSupport
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

end ActualCutoffSupport

end DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EnergyEstimates.WeakDiagonalEnergy
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.NativeWeakEnergy
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources renaming compact_flow_weak_ibp → compact_flow_weak_ibp
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources renaming flow_ae_differentiable → flow_ae_differentiable
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.Caccioppoli renaming cutoff_young → cutoff_young
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.Caccioppoli renaming finite_energy_of_cutoff_bound → finite_energy_of_cutoff_bound
variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [SFinite μ]

private theorem weak_cutoff_derivative
    (q : ℝ → X → X) (hq : Continuous (Function.uncurry q))
    (hμ : ∀ t, MeasurePreserving (q t) μ μ)
    (hz : ∀ x, q 0 x = x) (ha : ∀ s t x, q (s+t) x = q t (q s x))
    (χ : X → ℝ) (hχ : Continuous χ) (L : ℝ≥0)
    (hLip : ∀ x, LipschitzWith L (fun t => (χ (q t x) : ℂ))) :
    (∀ᵐ x ∂μ, HasDerivAt (fun t => χ (q t x))
      (deriv (fun t => (χ (q t x) : ℂ)) 0).re 0) ∧
    ∀ x, |(deriv (fun t => (χ (q t x) : ℂ)) 0).re| ≤ L := by
  constructor
  · have hd := flow_ae_differentiable μ q hq hμ hz ha
      (fun x => (χ x : ℂ)) (Complex.continuous_ofReal.comp hχ) L
      (fun x => (hLip x).lipschitzOnWith)
    filter_upwards [hd] with x hx
    convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hx.hasDerivAt using 1
    · funext t; rfl
    · rfl
  · intro x
    exact (Complex.abs_re_le_norm _).trans (norm_deriv_le_of_lipschitz (hLip x))

private theorem squared_cutoff_lipschitz
    (q : ℝ → X → X) (χ : X → ℝ) (L : ℝ≥0)
    (hχb : ∀ x, |χ x| ≤ 1)
    (hLip : ∀ x, LipschitzWith L (fun t => (χ (q t x) : ℂ))) (x : X) :
    LipschitzWith (2 * L) (fun t => ((χ (q t x) ^ 2 : ℝ) : ℂ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have hl := (hLip x).dist_le_mul s t
  have hs := hχb (q s x)
  have ht := hχb (q t x)
  simp only [dist_eq_norm, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_sub] at hl ⊢
  rw [show χ (q s x) ^ 2 - χ (q t x) ^ 2 =
    (χ (q s x) - χ (q t x)) * (χ (q s x) + χ (q t x)) by ring, abs_mul]
  have hb : |χ (q s x) + χ (q t x)| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  norm_num only [NNReal.coe_mul, NNReal.coe_ofNat]
  nlinarith [abs_nonneg (χ (q s x) - χ (q t x))]

private theorem weak_real_cutoff_identity
    (q : ℝ → X → X) (hq : Continuous (Function.uncurry q))
    (hμ : ∀ t, MeasurePreserving (q t) μ μ)
    (hz : ∀ x, q 0 x = x) (ha : ∀ s t x, q (s+t) x = q t (q s x))
    (χ dχ : X → ℝ) (u du ddu : X → ℂ)
    (hχ : Continuous χ) (hu : Continuous u)
    (hdu : Continuous du) (hddu : Continuous ddu) (hs : HasCompactSupport χ)
    (hχd : ∀ᵐ x ∂μ, HasDerivAt (fun t => χ (q t x)) (dχ x) 0)
    (hud : ∀ x t, HasDerivAt (fun s => u (q s x)) (du (q t x)) t)
    (hdud : ∀ x t, HasDerivAt (fun s => du (q s x)) (ddu (q t x)) t)
    (L : ℝ≥0) (hχb : ∀ x, |χ x| ≤ 1)
    (hLip : ∀ x, LipschitzWith L (fun t => (χ (q t x) : ℂ))) :
    Integrable (fun x => 2 * χ x * dχ x * (star (u x) * du x).re) μ ∧
    (∫ x, χ x ^ 2 * ‖du x‖ ^ 2 ∂μ) =
      -(∫ x, χ x ^ 2 * (star (u x) * ddu x).re ∂μ) -
        ∫ x, 2 * χ x * dχ x * (star (u x) * du x).re ∂μ := by
  let C : X → ℂ := fun x => ((χ x ^ 2 : ℝ) : ℂ)
  let J : X → ℂ := fun x => star (u x) * du x
  let dC : X → ℂ := fun x => ((2 * χ x * dχ x : ℝ) : ℂ)
  let dJ : X → ℂ := fun x => ((‖du x‖ ^ 2 : ℝ) : ℂ) + star (u x) * ddu x
  have hCs : HasCompactSupport C := by
    exact (show HasCompactSupport (fun x => χ x ^ 2) by
        have hm : HasCompactSupport (fun x => χ x * χ x) := hs.mul_right
        simpa only [pow_two] using hm).comp_left (show Complex.ofReal 0 = 0 by rfl)
  have hCd : ∀ᵐ x ∂μ, HasDerivAt (fun t => C (q t x)) (dC x) 0 := by
    filter_upwards [hχd] with x hx
    convert (hx.pow 2).ofReal_comp using 1 <;> simp [dC, hz]
  have hJd : ∀ x t, HasDerivAt (fun s => J (q s x)) (dJ (q t x)) t := by
    intro x t
    have hh := ((hud x t).star).mul (hdud x t)
    convert hh using 1
    dsimp [dJ]
    congr 1
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm]
  obtain ⟨hiC, he⟩ := compact_flow_weak_ibp μ q hq hμ hz ha C J dC dJ
    (Complex.continuous_ofReal.comp (hχ.pow 2)) (hu.star.mul hdu)
    ((Complex.continuous_ofReal.comp (hdu.norm.pow 2)).add (hu.star.mul hddu)) hCs hCd hJd (2*L)
    (fun x => (squared_cutoff_lipschitz q χ L hχb hLip x).lipschitzOnWith)
  have hiE : Integrable (fun x => χ x ^ 2 * ‖du x‖ ^ 2) μ :=
    ((hχ.pow 2).mul (hdu.norm.pow 2)).integrable_of_hasCompactSupport
      ((show HasCompactSupport (fun x => χ x ^ 2) by
        have hm : HasCompactSupport (fun x => χ x * χ x) := hs.mul_right
        simpa only [pow_two] using hm).mul_right)
  have hiS : Integrable (fun x => χ x ^ 2 * (star (u x) * ddu x).re) μ :=
    ((hχ.pow 2).mul (Complex.continuous_re.comp (hu.star.mul hddu))).integrable_of_hasCompactSupport
      ((show HasCompactSupport (fun x => χ x ^ 2) by
        have hm : HasCompactSupport (fun x => χ x * χ x) := hs.mul_right
        simpa only [pow_two] using hm).mul_right)
  have hiCross : Integrable (fun x => 2 * χ x * dχ x * (star (u x) * du x).re) μ := by
    simpa [dC, J, Complex.mul_re] using hiC.re
  refine ⟨hiCross, ?_⟩
  have hiCDJ : Integrable (fun x => C x * dJ x) μ :=
    ((Complex.continuous_ofReal.comp (hχ.pow 2)).mul
      ((Complex.continuous_ofReal.comp (hdu.norm.pow 2)).add (hu.star.mul hddu))).integrable_of_hasCompactSupport hCs.mul_right
  apply_fun Complex.re at he
  have hRe1 := integral_re hiCDJ
  have hRe2 := integral_re hiC
  change (∫ x, (C x * dJ x).re ∂μ) = (∫ x, C x * dJ x ∂μ).re at hRe1
  change (∫ x, (dC x * J x).re ∂μ) = (∫ x, dC x * J x ∂μ).re at hRe2
  rw [← hRe1, Complex.neg_re, ← hRe2] at he
  have hre : (fun x => (C x * dJ x).re) = fun x =>
      χ x ^ 2 * ‖du x‖ ^ 2 + χ x ^ 2 * (star (u x) * ddu x).re := by
    funext x
    simp only [C, dJ, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_add]
  rw [hre, integral_add hiE hiS] at he
  have hrCross : (fun x => (dC x * J x).re) = fun x =>
      2 * χ x * dχ x * (star (u x) * du x).re := by
    funext x
    simp [dC, J, Complex.mul_re]
  rw [hrCross] at he
  linarith

private theorem weak_diagonal_cutoff_estimate
    {ι : Type*} [Fintype ι]
    (q : ι → ℝ → X → X)
    (hq : ∀ i, Continuous (Function.uncurry (q i)))
    (hμ : ∀ i t, MeasurePreserving (q i t) μ μ)
    (hz : ∀ i x, q i 0 x = x)
    (ha : ∀ i s t x, q i (s+t) x = q i t (q i s x))
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (χ : X → ℝ) (dχ : ι → X → ℝ)
    (u : X → ℂ) (du ddu : ι → X → ℂ)
    (hχ : Continuous χ) (hu : Continuous u)
    (hdu : ∀ i, Continuous (du i)) (hddu : ∀ i, Continuous (ddu i))
    (hχc : HasCompactSupport χ)
    (hχd : ∀ i, ∀ᵐ x ∂μ, HasDerivAt (fun t => χ (q i t x)) (dχ i x) 0)
    (hud : ∀ i x t, HasDerivAt (fun s => u (q i s x)) (du i (q i t x)) t)
    (hdud : ∀ i x t, HasDerivAt (fun s => du i (q i s x)) (ddu i (q i t x)) t)
    (L : ℝ≥0) (hχb : ∀ x, |χ x| ≤ 1)
    (hLip : ∀ i x, LipschitzWith L (fun t => (χ (q i t x) : ℂ)))
    (hu2 : MemLp u 2 μ)
    (A : ℝ) (hA : ∀ x, (∑ i, c i * dχ i x ^ 2) ≤ A) :
    (∫ x, χ x ^ 2 * (∑ i, c i * ‖du i x‖ ^ 2) ∂μ) ≤
      2 * (∫ x, χ x ^ 2 * ‖u x‖ * ‖∑ i, (c i : ℂ) * ddu i x‖ ∂μ) +
      4 * A * (∫ x, ‖u x‖ ^ 2 ∂μ) := by
  have hχsq : HasCompactSupport (fun x => χ x ^ 2) := by
    simpa only [pow_two] using (show HasCompactSupport (fun x => χ x * χ x) from hχc.mul_right)
  have hiE (i : ι) : Integrable (fun x => χ x ^ 2 * ‖du i x‖ ^ 2) μ :=
    ((hχ.pow 2).mul ((hdu i).norm.pow 2)).integrable_of_hasCompactSupport hχsq.mul_right
  have hiS (i : ι) : Integrable (fun x => χ x ^ 2 * (star (u x) * ddu i x).re) μ :=
    ((hχ.pow 2).mul (Complex.continuous_re.comp (hu.star.mul (hddu i)))).integrable_of_hasCompactSupport hχsq.mul_right
  have hiC (i : ι) : Integrable (fun x => 2 * χ x * dχ i x * (star (u x) * du i x).re) μ :=
    (weak_real_cutoff_identity (q i) (hq i) (hμ i) (hz i) (ha i)
      χ (dχ i) u (du i) (ddu i) hχ hu (hdu i) (hddu i) hχc
      (hχd i) (hud i) (hdud i) L hχb (hLip i)).1
  let E := ∫ x, χ x ^ 2 * (∑ i, c i * ‖du i x‖ ^ 2) ∂μ
  let S := ∫ x, χ x ^ 2 * (star (u x) * (∑ i, (c i : ℂ) * ddu i x)).re ∂μ
  let C := ∫ x, ∑ i, c i * (2 * χ x * dχ i x * (star (u x) * du i x).re) ∂μ
  let D := A * ∫ x, ‖u x‖ ^ 2 ∂μ
  let V := ∫ x, χ x ^ 2 * ‖u x‖ * ‖∑ i, (c i : ℂ) * ddu i x‖ ∂μ
  have he : E = -S - C := by
    have hid (i : ι) := (weak_real_cutoff_identity (q i) (hq i) (hμ i) (hz i) (ha i)
      χ (dχ i) u (du i) (ddu i) hχ hu (hdu i) (hddu i) hχc
      (hχd i) (hud i) (hdud i) L hχb (hLip i)).2
    have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ => congrArg (fun r : ℝ => c i * r) (hid i))
    dsimp only [E, S, C]
    have heq : (fun x => χ x ^ 2 * (∑ i, c i * ‖du i x‖ ^ 2)) =
        fun x => ∑ i, c i * (χ x ^ 2 * ‖du i x‖ ^ 2) := by
      funext x
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hseq : (fun x => χ x ^ 2 * (star (u x) * (∑ i, (c i : ℂ) * ddu i x)).re) =
        fun x => ∑ i, c i * (χ x ^ 2 * (star (u x) * ddu i x).re) := by
      funext x
      simp only [Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm (star (u x)), Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [heq, hseq]
    rw [integral_finsetSum _ (fun i _ => (hiE i).const_mul (c i)),
      integral_finsetSum _ (fun i _ => (hiS i).const_mul (c i)),
      integral_finsetSum _ (fun i _ => (hiC i).const_mul (c i))]
    simp_rw [integral_const_mul]
    simpa only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] using hh
  have hiCsum : Integrable (fun x => ∑ i, c i * (2 * χ x * dχ i x * (star (u x) * du i x).re)) μ :=
    integrable_finsetSum _ (fun i _ => (hiC i).const_mul (c i))
  have hiEsum : Integrable (fun x => χ x ^ 2 * ∑ i, c i * ‖du i x‖ ^ 2) μ := by
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ (fun i _ => by
      convert (hiE i).const_mul (c i) using 1 <;> funext x <;> ring)
  have hb : |C| ≤ E / 2 + 2 * D := by
    calc
      |C| ≤ ∫ x, |∑ i, c i * (2 * χ x * dχ i x * (star (u x) * du i x).re)| ∂μ :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x, χ x ^ 2 * (∑ i, c i * ‖du i x‖ ^ 2) / 2 +
          2 * (A * ‖u x‖ ^ 2) ∂μ := by
        apply integral_mono hiCsum.abs ((hiEsum.div_const 2).add ((hu2.norm.integrable_sq.const_mul A).const_mul 2))
        intro x
        calc
          _ ≤ ∑ i, |c i * (2 * χ x * dχ i x * (star (u x) * du i x).re)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, c i * (χ x ^ 2 * ‖du i x‖ ^ 2 / 2 + 2 * dχ i x ^ 2 * ‖u x‖ ^ 2) := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul, abs_of_nonneg (hc i)]
            exact mul_le_mul_of_nonneg_left (cutoff_young _ _ _ _) (hc i)
          _ = χ x ^ 2 * (∑ i, c i * ‖du i x‖ ^ 2) / 2 +
              2 * ((∑ i, c i * dχ i x ^ 2) * ‖u x‖ ^ 2) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
              Finset.sum_div]
            congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
          _ ≤ _ := by
            have hh := mul_le_mul_of_nonneg_right (hA x) (sq_nonneg ‖u x‖)
            simp only [Pi.add_apply]
            linarith
      _ = E / 2 + 2 * D := by rw [integral_add (hiEsum.div_const 2) ((hu2.norm.integrable_sq.const_mul A).const_mul 2),
        integral_div, integral_const_mul, integral_const_mul]
  have hs : -S ≤ V := by
    have hiV : Integrable (fun x => χ x ^ 2 * ‖u x‖ * ‖∑ i, (c i : ℂ) * ddu i x‖) μ :=
      (((hχ.pow 2).mul hu.norm).mul (continuous_finsetSum _ (fun i _ =>
        continuous_const.mul (hddu i))).norm).integrable_of_hasCompactSupport hχsq.mul_right.mul_right
    have hiSS : Integrable (fun x => χ x ^ 2 * (star (u x) * (∑ i, (c i : ℂ) * ddu i x)).re) μ :=
      ((hχ.pow 2).mul (Complex.continuous_re.comp (hu.star.mul (continuous_finsetSum _ (fun i _ =>
        continuous_const.mul (hddu i)))))).integrable_of_hasCompactSupport hχsq.mul_right
    rw [show -S = ∫ x, -(χ x ^ 2 * (star (u x) * (∑ i, (c i : ℂ) * ddu i x)).re) ∂μ by
      rw [integral_neg]]
    apply integral_mono hiSS.neg hiV
    intro x
    have hh := (neg_le_abs ((star (u x) * (∑ i, (c i : ℂ) * ddu i x)).re)).trans
      (Complex.abs_re_le_norm _)
    rw [norm_mul, norm_star] at hh
    change -(χ x ^ 2 * _) ≤ χ x ^ 2 * ‖u x‖ * _
    have hx := mul_le_mul_of_nonneg_left hh (sq_nonneg (χ x))
    nlinarith only [hx]
  dsimp only [E, V, D] at *
  linarith [neg_le_abs C]

 theorem weak_diagonal_energy_finite
    {ι : Type*} [Fintype ι]
    (q : ι → ℝ → X → X)
    (hq : ∀ i, Continuous (Function.uncurry (q i)))
    (hμ : ∀ i t, MeasurePreserving (q i t) μ μ)
    (hz : ∀ i x, q i 0 x = x)
    (ha : ∀ i s t x, q i (s+t) x = q i t (q i s x))
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (u v : X → ℂ) (du ddu : ι → X → ℂ)
    (hu : Continuous u) (hdu : ∀ i, Continuous (du i))
    (hddu : ∀ i, Continuous (ddu i))
    (hud : ∀ i x t, HasDerivAt (fun s => u (q i s x)) (du i (q i t x)) t)
    (hdud : ∀ i x t, HasDerivAt (fun s => du i (q i s x)) (ddu i (q i t x)) t)
    (hEq : ∀ x, (∑ i, (c i : ℂ) * ddu i x) = v x)
    (hu2 : MemLp u 2 μ) (hv2 : MemLp v 2 μ)
    (χ : ℕ → X → ℝ) (hχ : ∀ n, Continuous (χ n))
    (hχc : ∀ n, HasCompactSupport (χ n))
    (hχb : ∀ n x, |χ n x| ≤ 1)
    (hχlim : ∀ x, Filter.Tendsto (fun n => χ n x) Filter.atTop (𝓝 1))
    (L : ℝ≥0) (hLip : ∀ n i x, LipschitzWith L (fun t => (χ n (q i t x) : ℂ))) :
    (∫⁻ x, ENNReal.ofReal (∑ i, c i * ‖du i x‖ ^ 2) ∂μ) < ⊤ := by
  let dχ : ℕ → ι → X → ℝ := fun n i x =>
    (deriv (fun t => (χ n (q i t x) : ℂ)) 0).re
  let A : ℝ := ∑ i, c i * (L : ℝ) ^ 2
  have hD (n : ℕ) (i : ι) := weak_cutoff_derivative (q i) (hq i) (hμ i)
    (hz i) (ha i) (χ n) (hχ n) L (hLip n i)
  have hA (n : ℕ) (x : X) : (∑ i, c i * dχ n i x ^ 2) ≤ A := by
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hc i)
    have hh := (hD n i).2 x
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) L.coe_nonneg).mpr hh
  have hE : Continuous (fun x => ∑ i, c i * ‖du i x‖ ^ 2) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul ((hdu i).norm.pow 2))
  have hp : Integrable (fun x => ‖u x‖ * ‖v x‖) μ := hu2.norm.integrable_mul hv2.norm
  have hpχ (n : ℕ) : Integrable (fun x => χ n x ^ 2 * ‖u x‖ * ‖v x‖) μ := by
    apply hp.mono' (((hχ n).pow 2).aestronglyMeasurable.mul hu2.norm.aestronglyMeasurable
      |>.mul hv2.norm.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro x
    have hb : χ n x ^ 2 ≤ 1 := by nlinarith [sq_abs (χ n x), hχb n x, abs_nonneg (χ n x)]
    change ‖χ n x ^ 2 * ‖u x‖ * ‖v x‖‖ ≤ ‖u x‖ * ‖v x‖
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg (u x)) (norm_nonneg (v x)))]
  apply finite_energy_of_cutoff_bound _ hE.measurable
    (fun x => Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (sq_nonneg _)))
    χ (fun n => (hχ n).measurable) hχlim
    (fun n => ((hχ n).pow 2 |>.mul hE).integrable_of_hasCompactSupport (by
      have hs : HasCompactSupport (fun x => χ n x ^ 2) := by
        simpa only [pow_two] using
          (show HasCompactSupport (fun x => χ n x * χ n x) from (hχc n).mul_right)
      exact hs.mul_right))
    (2 * (∫ x, ‖u x‖ * ‖v x‖ ∂μ) + 4 * A * (∫ x, ‖u x‖ ^ 2 ∂μ))
  intro n
  have hh := weak_diagonal_cutoff_estimate q hq hμ hz ha c hc (χ n) (dχ n) u du ddu
    (hχ n) hu hdu hddu (hχc n) (fun i => (hD n i).1) hud hdud L (hχb n) (hLip n) hu2 A (hA n)
  simp_rw [hEq] at hh
  have hb : (∫ x, χ n x ^ 2 * ‖u x‖ * ‖v x‖ ∂μ) ≤ (∫ x, ‖u x‖ * ‖v x‖ ∂μ) := by
    apply integral_mono (hpχ n) hp
    intro x
    have hb : χ n x ^ 2 ≤ 1 := by nlinarith [sq_abs (χ n x), hχb n x, abs_nonneg (χ n x)]
    nlinarith [mul_le_mul_of_nonneg_right hb (mul_nonneg (norm_nonneg (u x)) (norm_nonneg (v x)))]
  linarith

end DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.NativeWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Conormal.CompactCartanCancellation
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators Matrix.Norms.Operator
open MeasureTheory
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.IntrinsicFrameSpectral renaming smooth_intrinsic_scalar → smooth_intrinsic_scalar
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes renaming intrinsic_level → intrinsic_level
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes renaming normalRadial_finite_right → normalRadial_finite_right
namespace DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

noncomputable local instance : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

set_option maxHeartbeats 1000000
open KPSmoothActualFlowData
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.ConormalFirstJet renaming lift → lift
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.ConormalFirstJet renaming rightDerivative_eq_fderiv → rightDerivative_eq_fderiv
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.ConormalFirstJet renaming exponential_direction_hasDerivAt → exponential_direction_hasDerivAt

 def directionJet (a : LieCoordinates F) (f : Cover F ζ hζ → ℂ) (g : Cover F ζ hζ) : ℂ :=
  ∑ w : NumberField.InfinitePlace F, ∑ i : Fin 6, (a (w,i) : ℂ) * rightDerivative F ζ hζ w i f g

private theorem direction_sum (a : LieCoordinates F) :
    a = ∑ w : NumberField.InfinitePlace F, ∑ i : Fin 6, a (w,i) • Pi.single (w,i) 1 := by
  funext b
  rcases b with ⟨w,i⟩
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq, ite_and]

private theorem direction_hasDerivAt_zero (f : Cover F ζ hζ → ℂ) (hf : Smooth F ζ hζ f)
    (g : Cover F ζ hζ) (a : LieCoordinates F) :
    HasDerivAt (fun t : ℝ => f (g * archimedeanInsertion F ζ hζ (exponential F (t • a))))
      (directionJet a f g) 0 := by
  have hj : fderiv ℝ (lift f g) 0 a = directionJet a f g := by
    conv_lhs => rw [direction_sum a]
    simp only [map_sum, map_smul, rightDerivative_eq_fderiv f hf, Complex.real_smul, directionJet]
  simpa only [lift, hj] using exponential_direction_hasDerivAt f hf g a

 theorem direction_hasDerivAt (f : Cover F ζ hζ → ℂ) (hf : Smooth F ζ hζ f)
    (g : Cover F ζ hζ) (a : LieCoordinates F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (g * archimedeanInsertion F ζ hζ (exponential F (s • a))))
      (directionJet a f (g * archimedeanInsertion F ζ hζ (exponential F (t • a)))) t := by
  let y := g * archimedeanInsertion F ζ hζ (exponential F (t • a))
  have hd : HasDerivAt (fun s : ℝ => f (y * archimedeanInsertion F ζ hζ (exponential F (s • a))))
      (directionJet a f y) (t-t) := by
    rw [sub_self]
    exact direction_hasDerivAt_zero f hf y a
  convert hd.comp_sub_const t t using 1
  funext s
  dsimp [y]
  have he (s t : ℝ) : exponential F ((s+t) • a) = exponential F (s • a) * exponential F (t • a) :=
    PGLComplex.productExponential_add_ray _ a s t
  rw [mul_assoc, ← (archimedean_insertion_properties F ζ hζ).2.1, ← he, add_sub_cancel]

 def compactCoefficients : Fin 3 → Fin 6 → ℝ
  | 0 => ![0,1,0,0,0,0]
  | 1 => ![0,0,1,0,-1,0]
  | 2 => ![0,0,0,1,0,1]

 def compactDirection (w : NumberField.InfinitePlace F) (j : Fin 3) : LieCoordinates F :=
  fun b => if b.1 = w then compactCoefficients j b.2 else 0

private theorem compact_direction_matrix_skew (j : Fin 3) :
    star (sl2Matrix (compactCoefficients j)) = -sl2Matrix (compactCoefficients j) := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [compactCoefficients, sl2Matrix]

open _root_.DedekindZetaZeroFree.KPMsGreenFlux.NormalCoefficient renaming matrix_path_components → matrix_path_components

private theorem compact_exp_components (M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp ((u : ℂ) • M)) i j)
      ((NormedSpace.exp ((t : ℂ) • M) * M) i j) t := by
  letI : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hd : HasDerivAt (fun u : ℝ => (NormedSpace.exp ((t : ℂ) • M) * NormedSpace.exp ((u : ℂ) • M)) i j)
      ((NormedSpace.exp ((t : ℂ) • M) * M) i j) (t-t) := by
    simpa only [sub_self] using matrix_path_components (NormedSpace.exp ((t : ℂ) • M)) M i j
  have hd' := hd.comp_sub_const t t
  convert hd' using 1
  funext u
  have he : (u : ℂ) • M = (t : ℂ) • M + ((u-t : ℝ) : ℂ) • M := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [he, NormedSpace.exp_add_of_commute ((Commute.refl M).smul_left (t : ℂ) |>.smul_right ((u-t : ℝ) : ℂ))]

private theorem exp_trace_zero_det (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M 0 0 + M 1 1 = 0) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • M)).det = 1 := by
  let m := fun u : ℝ => NormedSpace.exp ((u : ℂ) • M)
  have hd (u : ℝ) : HasDerivAt (fun u => (m u).det) 0 u := by
    convert ((compact_exp_components M u 0 0).mul (compact_exp_components M u 1 1)).sub
      ((compact_exp_components M u 0 1).mul (compact_exp_components M u 1 0)) using 1
    · funext u; simp [m, Matrix.det_fin_two]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -((m u 0 0 * m u 1 1 - m u 0 1 * m u 1 0)) * hM
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
  simpa [m] using hc

 theorem compact_direction_exp_specialUnitary (j : Fin 3) (t : ℝ) :
    (matrixExponential ((t : ℂ) • sl2Matrix (compactCoefficients j))).val ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  letI : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    exact Unitary.mem_iff.mp (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      (𝔸 := Matrix (Fin 2) (Fin 2) ℂ) (x := (t : ℂ) • sl2Matrix (compactCoefficients j)) (by
        rw [skewAdjoint.mem_iff]
        simp [compact_direction_matrix_skew])) |>.2
  · exact exp_trace_zero_det _ (by simp [sl2Matrix]) t

 def compactDirectionCurve (w : NumberField.InfinitePlace F) (j : Fin 3) (t : ℝ) : K F := fun v =>
  if v = w then
    ⟨Matrix.ProjGenLinGroup.mk (matrixExponential ((t : ℂ) • sl2Matrix (compactCoefficients j))), by
      let s : KPCplxCharacterHaar.ComplexSU2 := ⟨_, compact_direction_exp_specialUnitary j t⟩
      refine ⟨s, ?_⟩
      change Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding s) = _
      apply congrArg Matrix.ProjGenLinGroup.mk
      apply Units.ext
      rfl⟩
  else 1

private theorem compact_direction_curve_coe (w : NumberField.InfinitePlace F) (j : Fin 3) (t : ℝ) :
    (fun v => (compactDirectionCurve (F := F) w j t v).val) =
      exponential F (t • compactDirection w j) := by
  ext v
  by_cases hv : v = w
  · subst v
    simp [compactDirectionCurve, exponential, compactDirection, sl2Matrix,
      Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Complex.ofReal_mul]
    congr 2
    ext i k
    fin_cases i <;> fin_cases k <;> simp <;> ring
  · simp only [compactDirectionCurve, hv, if_false, Subgroup.coe_one, exponential,
      compactDirection, Pi.smul_apply, smul_eq_mul, mul_zero, sl2Matrix]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, neg_zero]
    have hz : (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by ext i k; fin_cases i <;> fin_cases k <;> rfl
    rw [hz]
    have he : matrixExponential (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      apply Units.ext
      exact NormedSpace.exp_zero
    rw [he, map_one]

 theorem compact_direction_curve_insertion (w : NumberField.InfinitePlace F) (j : Fin 3) (t : ℝ) :
    compactInsertion F ζ hζ (compactDirectionCurve w j t) =
      archimedeanInsertion F ζ hζ (exponential F (t • compactDirection w j)) := by
  rw [← compact_direction_curve_coe]
  rfl

end DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactDerivatives.TensorIdentity
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.ResidualCompactTensor
open KPMsClearedTruncationL2
open KPSmoothActualFlowData (LieCoordinates exponential flow flow_properties archimedean_insertion_properties)

open KPMsGreenFlux (rightDerivative compactInsertion)
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes renaming compactCoefficients → compactCoefficients
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes renaming compactDirection → compactDirection
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes renaming compactDirectionCurve → compactDirectionCurve
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes renaming directionJet → directionJet
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes renaming direction_hasDerivAt → direction_hasDerivAt
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes renaming compact_direction_curve_insertion → compact_direction_curve_insertion
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalWordRegularity renaming word_mem_smoothSpace → word_mem_smoothSpace
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.FullSixCoercivity renaming compactTensor → compactTensor
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : Level F ζ hζ}

 theorem compact_directionJet (v : G F ζ hζ → ℂ)
    (w : NumberField.InfinitePlace F) (c : Fin 3) (g : G F ζ hζ) :
    directionJet (compactDirection w c) v g =
      ![rightDerivative F ζ hζ w 1 v g,
        rightDerivative F ζ hζ w 2 v g - rightDerivative F ζ hζ w 4 v g,
        rightDerivative F ζ hζ w 3 v g + rightDerivative F ζ hζ w 5 v g] c := by
  unfold directionJet compactDirection
  simp only [apply_ite, Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  fin_cases c <;> simp [compactCoefficients, Fin.sum_univ_succ, sub_eq_add_neg]

 theorem compact_curve_zero (w : NumberField.InfinitePlace F) (c : Fin 3)
    (g : G F ζ hζ) :
    g * compactInsertion F ζ hζ (compactDirectionCurve w c 0) = g := by
  rw [compact_direction_curve_insertion]
  have hz : exponential F (0 : LieCoordinates F) = 1 := by
    convert (flow_properties F (w,0)).1 using 1
    unfold flow
    congr 1
    funext b
    simp
  simp only [zero_smul, hz, (archimedean_insertion_properties F ζ hζ).1, mul_one]

private theorem word_compact_hasDerivAt
    (u : smoothSpace F ζ hζ U) (word : List (KPSmoothActualFlowData.B F))
    (w : NumberField.InfinitePlace F) (c : Fin 3) (g : G F ζ hζ) (t : ℝ) :
    let v := word.foldr (fun b f => rightDerivative F ζ hζ b.1 b.2 f)
      (fun a => u.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a))
    HasDerivAt (fun s : ℝ => v (g * compactInsertion F ζ hζ (compactDirectionCurve w c s)))
      (![rightDerivative F ζ hζ w 1 v,
         fun a => rightDerivative F ζ hζ w 2 v a - rightDerivative F ζ hζ w 4 v a,
         fun a => rightDerivative F ζ hζ w 3 v a + rightDerivative F ζ hζ w 5 v a] c
        (g * compactInsertion F ζ hζ (compactDirectionCurve w c t))) t := by
  dsimp only
  have hword := word_mem_smoothSpace u word
  have hs := KPMsSameContinuationGreen.SmoothDescent.smooth_pullback _ hword.1
  have he : (fun a => KPSmoothActualFlowData.wordDerivative F ζ hζ word u.val
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)) =
      word.foldr (fun b f => rightDerivative F ζ hζ b.1 b.2 f)
        (fun a => u.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)) := by
    exact (KPMsGreenFlux.IntrinsicAveraging.pullback_word u.val word).symm
  rw [he] at hs
  have hd := direction_hasDerivAt _ hs g (compactDirection w c) t
  simp only [← compact_direction_curve_insertion, compact_directionJet] at hd
  fin_cases c <;> exact hd

private theorem compact_second_binding
    (u : smoothSpace F ζ hζ U) (w : NumberField.InfinitePlace F) (c : Fin 3) (g : G F ζ hζ) :
    let v := fun a => u.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)
    deriv (fun t => deriv (fun r => v (g *
      compactInsertion F ζ hζ (compactDirectionCurve w c t) *
      compactInsertion F ζ hζ (compactDirectionCurve w c r))) 0) 0 =
      ![rightDerivative F ζ hζ w 1 (rightDerivative F ζ hζ w 1 v) g,
        rightDerivative F ζ hζ w 2 (rightDerivative F ζ hζ w 2 v) g -
          rightDerivative F ζ hζ w 4 (rightDerivative F ζ hζ w 2 v) g -
          rightDerivative F ζ hζ w 2 (rightDerivative F ζ hζ w 4 v) g +
          rightDerivative F ζ hζ w 4 (rightDerivative F ζ hζ w 4 v) g,
        rightDerivative F ζ hζ w 3 (rightDerivative F ζ hζ w 3 v) g +
          rightDerivative F ζ hζ w 5 (rightDerivative F ζ hζ w 3 v) g +
          rightDerivative F ζ hζ w 3 (rightDerivative F ζ hζ w 5 v) g +
          rightDerivative F ζ hζ w 5 (rightDerivative F ζ hζ w 5 v) g] c := by
  dsimp only
  have hinner (t : ℝ) := (word_compact_hasDerivAt u [] w c
    (g * compactInsertion F ζ hζ (compactDirectionCurve w c t)) 0).deriv
  simp only [List.foldr_nil, compact_curve_zero] at hinner
  simp_rw [hinner]
  have h1 := word_compact_hasDerivAt u [(w,1)] w c g 0
  have h2 := word_compact_hasDerivAt u [(w,2)] w c g 0
  have h3 := word_compact_hasDerivAt u [(w,3)] w c g 0
  have h4 := word_compact_hasDerivAt u [(w,4)] w c g 0
  have h5 := word_compact_hasDerivAt u [(w,5)] w c g 0
  simp only [List.foldr_cons, List.foldr_nil, compact_curve_zero] at h1 h2 h3 h4 h5
  fin_cases c
  · exact h1.deriv
  · have hd := (h2.sub h4).deriv
    dsimp at hd ⊢
    convert hd using 1 <;> try ring
  · have hd := (h3.add h5).deriv
    dsimp at hd ⊢
    convert hd using 1 <;> try ring

theorem compactTensor_binding
    (u : smoothSpace F ζ hζ U) (w : NumberField.InfinitePlace F) (x : X F ζ hζ) :
    compactTensor (fun i j => KPSmoothActualFlowData.wordDerivative F ζ hζ [(w,i),(w,j)] u.val x) =
      -∑ c : Fin 3, deriv (fun t => deriv (fun r => u.val
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (x.out *
          compactInsertion F ζ hζ (compactDirectionCurve w c t) *
          compactInsertion F ζ hζ (compactDirectionCurve w c r)))) 0) 0 := by
  have hp (i j : Fin 6) : rightDerivative F ζ hζ w i (rightDerivative F ζ hζ w j
      (fun a => u.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a))) x.out =
      KPSmoothActualFlowData.wordDerivative F ζ hζ [(w,i),(w,j)] u.val x := by
    change KPSmoothActualFlowData.wordDerivative F ζ hζ [(w,i),(w,j)] u.val
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x.out) = _
    have hq : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x.out = x := Quotient.out_eq x
    rw [hq]
  simp_rw [compact_second_binding u w _ x.out, hp]
  simp only [compactTensor, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, add_zero]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring
end DedekindZetaZeroFree.FourierContinuation.ResidualCompactTensor

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.ScalarRealization
section









noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open scoped Classical NumberField Topology ContDiff
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry
open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra KPContSectorSmoothFramesSupport
open _root_.DedekindZetaZeroFree.KPContActualSphericalRightFieldIdentification renaming exponential_base_smooth → exponential_base_smooth
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (V : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
def reindex (a : KPSmoothActualFlowData.LieCoordinates F) :
    KPSmoothLocalQuotientCharts.Coordinates F :=
  fun b => a (KPMsClearedTruncationL2.NativeWordBridge.basisEquiv F b)
theorem reindex_smooth : ContDiff ℝ (⊤ : ℕ∞) (reindex F) := by
  apply contDiff_pi.mpr
  intro b
  change ContDiff ℝ (⊤ : ℕ∞) (fun a : KPSmoothActualFlowData.LieCoordinates F =>
    a (KPMsClearedTruncationL2.NativeWordBridge.basisEquiv F b))
  fun_prop

theorem exponential_reindex (a : KPSmoothActualFlowData.LieCoordinates F) :
    KPSmoothLocalQuotientCharts.matrixExp F (reindex F a) =
      KPSmoothActualFlowData.exponential F a := by
  funext v
  have hm : KPSmoothLocalQuotientCharts.lieMatrix F (reindex F a) v =
      KPSmoothActualFlowData.sl2Matrix (fun j => a (v,j)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPSmoothLocalQuotientCharts.lieMatrix, KPSmoothActualFlowData.sl2Matrix,
      reindex, KPMsClearedTruncationL2.NativeWordBridge.basisEquiv,
      finProdFinEquiv, Complex.mk_eq_add_mul_I, mul_comm]
  simp only [KPSmoothLocalQuotientCharts.matrixExp, KPSmoothActualFlowData.exponential,
    KPSmoothActualFlowData.matrixExponential, hm]

def originalScalar (Z : smoothSections F ζ hζ V R P H) :
    KPSmoothActualFlowData.X F ζ hζ → ℂ :=
  ((smoothS F ζ hζ V R P H).symm Z).val.val ∘
    KPContSectorQuotientRelationsComparison.piTilde F ζ hζ V

theorem originalScalar_continuous (Z : smoothSections F ζ hζ V R P H) :
    Continuous (originalScalar F ζ hζ V R P H Z) := by
  have hc := (KPContSectorLineL2Isometry.continuous_iff F ζ hζ V R P H Z.val).mp
    (fun i => (Z.property i).continuous)
  rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm] at hc
  exact hc.comp (KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ V)

theorem originalScalar_smooth (Z : smoothSections F ζ hζ V R P H) :
    KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ
      (originalScalar F ζ hζ V R P H Z) := by
  refine ⟨originalScalar_continuous F ζ hζ V R P H Z, ?_⟩
  intro x
  induction x using Quotient.inductionOn with
  | h g =>
    obtain ⟨e, he⟩ := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_product_splitting F ζ hζ
    obtain ⟨⟨a,c⟩,rfl⟩ := e.surjective g
    have hex (b : KPSmoothActualFlowData.GInfinity F) :
        e (b,1) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ b := by
      rw [he]
      simp
    have hprod (y : KPSmoothActualFlowData.LieCoordinates F) :
        e (a,c) * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPSmoothActualFlowData.exponential F y) =
        e (a * KPSmoothActualFlowData.exponential F y,c) := by
      rw [← hex, ← map_mul]
      congr 1
      simp
    have heval (y : KPSmoothActualFlowData.LieCoordinates F) :
        originalScalar F ζ hζ V R P H Z
          (KPSmoothActualFlowData.rightTranslate F ζ hζ
            (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
              (KPSmoothActualFlowData.exponential F y))
            (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (e (a,c)))) =
        (J F ζ hζ V ((smoothS F ζ hζ V R P H).symm Z).val).val
          (KPMsFixedHaarDisintegration.archBasepoint F
            (a * KPSmoothActualFlowData.exponential F y),c) := by
      change ((smoothS F ζ hζ V R P H).symm Z).val.val
        (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ V
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
            (e (a,c) * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
              (KPSmoothActualFlowData.exponential F y)))) = _
      rw [hprod, he]
      exact group_lift_formula F ζ hζ V _ _ _
    have hs := (exponential_base_smooth a).comp (reindex_smooth F)
    simp only [Function.comp_def, exponential_reindex] at hs
    convert (((smoothS F ζ hζ V R P H).symm Z).property c).comp hs using 1
    funext y
    exact heval y

theorem originalScalar_lift (Z : smoothSections F ζ hζ V R P H)
    (g : KPSmoothActualFlowData.G F ζ hζ) :
    originalScalar F ζ hζ V R P H Z
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
    KPContActualCommonDiskRightHolomorphy.lift F ζ hζ V R P H Z.val g := by
  simp only [originalScalar, Function.comp_apply, KPContActualCommonDiskRightHolomorphy.lift,
    KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
  rfl

theorem originalScalar_mem_smoothSpace (Z : smoothSections F ζ hζ V R P H) :
    originalScalar F ζ hζ V R P H Z ∈ KPMsClearedTruncationL2.smoothSpace F ζ hζ
      (KPGlobalResidualConstruction.ActualSectionLift.nativeLevel F ζ hζ V) := by
  refine ⟨originalScalar_smooth F ζ hζ V R P H Z, ?_, ?_⟩
  · intro g u
    rw [originalScalar_lift, originalScalar_lift]
    exact KPGlobalResidualConstruction.ActualSectionLift.lift_native_level
      F ζ hζ V R P H Z.val g u.val u.property
  · intro g ε
    rw [originalScalar_lift, originalScalar_lift]
    have hc : g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε =
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g :=
      Subgroup.mem_center_iff.mp
        (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩) g
    rw [hc]
    exact KPGlobalResidualConstruction.ActualSectionLift.lift_genuine F ζ hζ V R P H Z.val ε g

open _root_.DedekindZetaZeroFree.KPContSectorArchSphericalFibers renaming mem_KInfinity_iff_stab → mem_KInfinity_iff_stab
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabFullAngularHaar renaming compactSubgroup_eq_origin_stabilizer → compactSubgroup_eq_origin_stabilizer
open ResidualCompactTensor
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.FullSixCoercivity renaming compactTensor → compactTensor

theorem originalScalar_compact (Z : smoothSections F ζ hζ V R P H)
    (g : KPSmoothActualFlowData.G F ζ hζ) (k : KPMsGreenFlux.K F) :
    originalScalar F ζ hζ V R P H Z (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (g * KPMsGreenFlux.compactInsertion F ζ hζ k)) =
    originalScalar F ζ hζ V R P H Z (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  let a : KPContSectorArchSphericalFibers.KInfinity F := ⟨fun w => (k w).val, by
    apply (mem_KInfinity_iff_stab F _).mpr
    intro i
    rw [← compactSubgroup_eq_origin_stabilizer]
    exact (k (KPCusp.complexPlace F i)).property⟩
  apply congrArg (((smoothS F ζ hζ V R P H).symm Z).val.val)
  unfold KPContSectorQuotientRelationsComparison.piTilde
  apply congrArg (KPContSectorQuotientRelationsComparison.e F ζ hζ V)
  rw [KPContSectorCoveredQuotientVocabulary.coveredActualMap_mk,
    KPContSectorCoveredQuotientVocabulary.coveredActualMap_mk]
  apply Eq.symm
  apply DoubleCoset.eq.mpr
  refine ⟨1, Subgroup.one_mem _, KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a.val,
    ?_, by simp [a, KPMsGreenFlux.compactInsertion]⟩
  apply Subgroup.subset_closure
  exact Set.mem_union_left _ ⟨a.val, a.property, rfl⟩

end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.SectionMetricAndEigenfunctions
section








noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSectionMetric
open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra KPContSectorSmoothFramesSupport
open ResidualSphericalGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem component_slice (Z : smoothSections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (b : KPSmoothActualFlowData.GInfinity F) :
    originalScalar F ζ hζ U R P H Z
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ b *
          ((H.atlas U).representative i).val)) =
      (Z.val i).val (KPMsFixedHaarDisintegration.archBasepoint F b) := by
  change ((smoothS F ζ hζ U R P H).symm Z).val.val _ = _
  rw [group_lift_formula]
  have hs := S_apply F ζ hζ U R P H ((smoothS F ζ hζ U R P H).symm Z).val i
    (KPMsFixedHaarDisintegration.archBasepoint F b)
  change (S F ζ hζ U R P H ((smoothS F ζ hζ U R P H).symm Z).val i).val _ = _ at hs
  have hz : S F ζ hζ U R P H ((smoothS F ζ hζ U R P H).symm Z).val = Z.val :=
    congrArg Subtype.val ((smoothS F ζ hζ U R P H).apply_symm_apply Z)
  rw [hz] at hs
  exact hs.symm
theorem section_eigen_of_native (Z : smoothSections F ζ hζ U R P H) (a : ℂ)
    (heigen : ∀ g, KPMsGreenFlux.casimir F ζ hζ
      (originalScalar F ζ hζ U R P H Z ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) g =
      a * originalScalar F ζ hζ U R P H Z (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) :
    KPContActualSectorCutoffGraphLimit.localLaplacian Z = a • Z.val := by
  obtain ⟨e,he⟩ := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_product_splitting F ζ hζ
  funext i
  apply Subtype.ext
  funext x
  let b := KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x
  have hb : KPMsFixedHaarDisintegration.archBasepoint F b = x :=
    KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection F ζ hζ x
  have hslice (d : KPSmoothActualFlowData.GInfinity F) :
      (originalScalar F ζ hζ U R P H Z ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
        (e (d,(H.atlas U).representative i)) =
      (Z.val i).val (KPMsFixedHaarDisintegration.archBasepoint F d) := by
    rw [he]
    exact component_slice F ζ hζ U R P H Z i d
  have hm := ResidualSphericalMetric.original_slice_casimir F ζ hζ
    (originalScalar F ζ hζ U R P H Z ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
    e he ((H.atlas U).representative i) (Z.val i).val (Z.property i) hslice b
  rw [hb, KPContArchLaplacianCoordinateBridge.bridge F (Z.val i).val (Z.property i) x] at hm
  have hv := heigen (e (b,(H.atlas U).representative i))
  rw [hm] at hv
  have hs := hslice b
  rw [hb] at hs
  simp only [Function.comp_apply] at hs
  rw [hs] at hv
  exact hv
end DedekindZetaZeroFree.FourierContinuation.ResidualSectionMetric

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Pairings.HilbertRepresentation
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry KPContSectorSmoothFramesSupport
open KPContSectorLineL2Isometry KPContSectorFixedPushforwardSupport
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (V : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem represented_original_memLp
    (Z : smoothSections F ζ hζ V R P H)
    (z : KPContSectorClosedLpSubspace.H F ζ hζ R V)
    (hz : KPContActualSmoothLineGluing.Represents F ζ hζ V R P H Z.val z) :
    MemLp (originalScalar F ζ hζ V R P H Z) 2 R.quotientHaar := by
  obtain ⟨hm, _⟩ := hz
  rw [scalarRepresentative_eq_symm] at hm
  have hp : MeasurePreserving (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ V)
      R.quotientHaar (coveredMeasure F ζ hζ R V) :=
    ⟨(KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ V).measurable,rfl⟩
  exact hm.comp_measurePreserving hp

theorem original_pairing_eq_inner
    (Z T : smoothSections F ζ hζ V R P H)
    (z t : KPContSectorClosedLpSubspace.H F ζ hζ R V)
    (hz : KPContActualSmoothLineGluing.Represents F ζ hζ V R P H Z.val z)
    (ht : KPContActualSmoothLineGluing.Represents F ζ hζ V R P H T.val t) :
    (∫ x, star (originalScalar F ζ hζ V R P H Z x) *
      originalScalar F ζ hζ V R P H T x ∂ R.quotientHaar) = inner ℂ z t := by
  obtain ⟨hZ, heZ⟩ := hz
  obtain ⟨hT, heT⟩ := ht
  let s := (scalarRepresentative F ζ hζ V R P H Z.val).val
  let u := (scalarRepresentative F ζ hζ V R P H T.val).val
  have hi : inner ℂ z t = ∫ x, star (s x) * u x ∂ coveredMeasure F ζ hζ R V := by
    change inner ℂ (z : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R V)
      (t : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R V) = _
    rw [← heZ, ← heT]
    apply integral_congr_ae
    filter_upwards [hZ.coeFn_toLp, hT.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply']
    rfl
  rw [hi]
  have hs : s = ((smoothS F ζ hζ V R P H).symm Z).val.val := by
    dsimp [s]
    rw [scalarRepresentative_eq_symm]
    rfl
  have hu : u = ((smoothS F ζ hζ V R P H).symm T).val.val := by
    dsimp [u]
    rw [scalarRepresentative_eq_symm]
    rfl
  have hj := (hZ.star.integrable_mul hT).aestronglyMeasurable
  have hm := integral_map
    (KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ V).aemeasurable hj
  simpa only [coveredMeasure, s, u, hs, hu, originalScalar, Function.comp_def, Pi.mul_apply, Pi.star_apply] using hm.symm

theorem original_pairing_zero_of_reverse_inner_zero
    (Z T : smoothSections F ζ hζ V R P H)
    (z t : KPContSectorClosedLpSubspace.H F ζ hζ R V)
    (hz : KPContActualSmoothLineGluing.Represents F ζ hζ V R P H Z.val z)
    (ht : KPContActualSmoothLineGluing.Represents F ζ hζ V R P H T.val t)
    (hi : inner ℂ t z = 0) :
    (∫ x, star (originalScalar F ζ hζ V R P H Z x) *
      originalScalar F ζ hζ V R P H T x ∂ R.quotientHaar) = 0 := by
  rw [original_pairing_eq_inner F ζ hζ V R P H Z T z t hz ht]
  change inner ℂ (z : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R V)
    (t : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R V) = 0
  change inner ℂ (t : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R V)
    (z : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R V) = 0 at hi
  exact inner_eq_zero_symm.mp hi

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.CompactUnipotentInvariance
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry
open KPContSectorCoveredQuotientVocabulary KPContSectorSmoothFramesSupport
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (V : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem originalScalar_KU_fixed (Z : smoothSections F ζ hζ V R P H)
    (k : K_U F ζ hζ V) (x : KPSmoothActualFlowData.X F ζ hζ) :
    originalScalar F ζ hζ V R P H Z
      (KPSmoothActualFlowData.rightTranslate F ζ hζ k.val x) =
      originalScalar F ζ hζ V R P H Z x := by
  induction x using Quotient.inductionOn with
  | h g =>
    change ((smoothS F ζ hζ V R P H).symm Z).val.val
      (KPContSectorQuotientRelationsComparison.e F ζ hζ V
        (DoubleCoset.mk (Gamma F ζ hζ) (K_U F ζ hζ V) (g*k.val))) =
      ((smoothS F ζ hζ V R P H).symm Z).val.val
        (KPContSectorQuotientRelationsComparison.e F ζ hζ V
          (DoubleCoset.mk (Gamma F ζ hζ) (K_U F ζ hζ V) g))
    rw [DoubleCoset.mk_mul_mem k g]

end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.L2Norms
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalThreeL2
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry KPContActualSectorCutoffGraphLimit
open ResidualSphericalGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem original_l2_norm_finite (Z : smoothSections F ζ hζ U R P H)
    (h2 : MemLp (originalScalar F ζ hζ U R P H Z) 2 R.quotientHaar) :
    normIntegral F ζ hζ U R P H Z.val < ⊤ := by
  have hc : Continuous (scalarRepresentative F ζ hζ U R P H Z.val).val :=
    (continuous_iff F ζ hζ U R P H Z.val).mp (fun i => (Z.property i).continuous)
  apply (finite_integral_iff F ζ hζ U R P H Z.val
    (fun i => (Z.property i).continuous.measurable)).mpr
  apply (memLp_map_measure_iff hc.aestronglyMeasurable
    (KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ U).measurable.aemeasurable).mpr
  exact h2

theorem threeL2_of_native (Z : smoothSections F ζ hζ U R P H) (a : ℂ)
    (h2 : MemLp (originalScalar F ζ hζ U R P H Z) 2 R.quotientHaar)
    (hg : KPContActualCotangentMeasurableFamilies.squareFinite (R := R) (P := P) (gradient Z))
    (heigen : ∀ g, KPMsGreenFlux.casimir F ζ hζ
      (originalScalar F ζ hζ U R P H Z ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) g =
      a * originalScalar F ζ hζ U R P H Z (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) :
    ThreeL2 Z := by
  have h0 := original_l2_norm_finite F ζ hζ U R P H Z h2
  refine ⟨h0, hg, ?_⟩
  rw [ResidualSectionMetric.section_eigen_of_native F ζ hζ U R P H Z a heigen]
  have hs := (BorelL2Sections F ζ hζ U R P H).smul_mem a
    (show Z.val ∈ BorelL2Sections F ζ hζ U R P H from
      ⟨fun i => (Z.property i).continuous.measurable, h0⟩)
  exact hs.2
end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalThreeL2

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.WeakEnergyCutoffExhaustion
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
open KPMsClearedTruncationL2
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.NativeWeakEnergy renaming weak_diagonal_energy_finite → weak_diagonal_energy_finite
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.NativeCutoffExhaustion renaming cutoff → cutoff
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.NativeCutoffExhaustion renaming cutoff_regular → cutoff_regular
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.NativeCutoffExhaustion renaming cutoff_tendsto_one → cutoff_tendsto_one
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources renaming nativeFlow → nativeFlow
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources renaming nativeFlow_zero → nativeFlow_zero
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources renaming nativeFlow_add → nativeFlow_add
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
 abbrev cutoffEnergyWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ
 abbrev FD := KPSmoothActualFlowData.flowDerivative F ζ hζ

 theorem word_flow_hasDerivAt (f : X F ζ hζ → ℂ)
    (hf : KPSmoothActualFlowData.SmoothAutomorphic F ζ hζ f)
    (word : List (KPSmoothActualFlowData.B F)) (b : KPSmoothActualFlowData.B F)
    (x : X F ζ hζ) (t : ℝ) :
    HasDerivAt (fun s => cutoffEnergyWordDerivative word f (KPSmoothActualFlowData.rightTranslate F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F b s)) x))
      (cutoffEnergyWordDerivative (b :: word) f (KPSmoothActualFlowData.rightTranslate F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (KPSmoothActualFlowData.flow F b t)) x)) t := by
  let q : ℝ → X F ζ hζ → X F ζ hζ := fun s y =>
    KPSmoothActualFlowData.rightTranslate F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F b s)) y
  have hadd (s t : ℝ) (y : X F ζ hζ) : q (s+t) y = q t (q s y) := by
    dsimp [q]
    rw [(KPSmoothActualFlowData.flow_properties F b).2.1,
      (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
    exact congrFun (KPSmoothQuotientTranslationFlow.rightTranslation_mul
      (KPSmoothActualFlowData.rationalSubgroup F ζ hζ) _ _) y
  have hsm (y : X F ζ hζ) : ContDiff ℝ (⊤ : ℕ∞) (fun s => cutoffEnergyWordDerivative word f (q s y)) := by
    have hc : ContDiff ℝ (⊤ : ℕ∞)
        (fun s : ℝ => fun c : KPSmoothActualFlowData.B F => if c = b then s else 0) := by
      apply contDiff_pi.mpr
      intro c
      split_ifs <;> fun_prop
    exact (ActualWordLinearity.word_orbit_contDiff F ζ hζ f hf word y).comp hc
  exact KPSmoothQuotientTranslationFlow.scalar_orbit_derivative q hadd (cutoffEnergyWordDerivative word f) hsm x t

theorem original_diagonal_energy_finite
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    {U₀ : Level F ζ hζ} (f : smoothSpace F ζ hζ U₀)
    (c : KPSmoothActualFlowData.B F → ℝ) (hc : ∀ b, 0 ≤ c b)
    (hf2 : MemLp f.val 2 R.quotientHaar)
    (hv2 : MemLp (fun x => ∑ b, (c b : ℂ) * cutoffEnergyWordDerivative [b,b] f.val x) 2 R.quotientHaar) :
    (∫⁻ x, ENNReal.ofReal (∑ b, c b * ‖FD b f.val x‖ ^ 2) ∂ R.quotientHaar) < ⊤ := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  let Γ := KPSmoothActualFlowData.rationalSubgroup F ζ hζ
  have hopen : IsOpenQuotientMap (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hΓ : IsClosed (Γ : Set (G F ζ hζ)) :=
    (ActualQuotient.actual_rational_closed_discrete F ζ hζ).1
  letI : T2Space (X F ζ hζ) :=
    (t2Space_iff_of_isOpenQuotientMap hopen).mpr (by
      convert hΓ.preimage (continuous_snd.mul continuous_fst.inv) using 1
      ext p
      exact Quotient.eq.trans (QuotientGroup.rightRel_apply (s := Γ)))
  letI : IsFiniteMeasureOnCompacts R.quotientHaar := ⟨fun K hK =>
    lt_top_iff_ne_top.mpr
      (KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry.quotientHaar_compact_ne_top R K hK)⟩
  letI : SecondCountableTopology (G F ζ hζ) := ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : ContinuousConstSMul Γ (G F ζ hζ) := ⟨fun γ => continuous_const.mul continuous_id⟩
  letI : SecondCountableTopology (X F ζ hζ) := ContinuousConstSMul.secondCountableTopology
  letI : SigmaCompactSpace (X F ζ hζ) := by
    letI : SigmaCompactSpace (G F ζ hζ) := sigmaCompactSpace_of_locallyCompact_secondCountable
    rw [← isSigmaCompact_univ_iff]
    have hh := isSigmaCompact_range (continuous_quot_mk :
      Continuous (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ))
    change IsSigmaCompact (Set.range (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)) at hh
    rw [show Set.range (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) = Set.univ from
      Set.range_eq_univ.mpr Quotient.mk_surjective] at hh
    exact hh
  letI : SigmaFinite R.quotientHaar := SigmaFinite.of_isFiniteMeasureOnCompacts _
  let q : KPSmoothActualFlowData.B F → ℝ → X F ζ hζ → X F ζ hζ := fun b => nativeFlow b.1 b.2
  have hq (b : KPSmoothActualFlowData.B F) : Continuous (Function.uncurry (q b)) :=
    (KPSmoothQuotientTranslationFlow.continuous_rightTranslation Γ).comp
      (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
        (KPSmoothActualFlowData.flow_properties F b).2.2).comp continuous_fst |>.prodMk continuous_snd)
  let χ : ℕ → X F ζ hζ → ℝ := fun n x => (cutoff A R P D Y n x).re
  have hχeq (n : ℕ) (x : X F ζ hζ) : (χ n x : ℂ) = cutoff A R P D Y n x := by
    rfl
  have hχ (n : ℕ) : Continuous (χ n) := Complex.continuous_re.comp (cutoff_regular A R P D Y hY n).1
  have hχc (n : ℕ) : HasCompactSupport (χ n) :=
    (cutoff_regular A R P D Y hY n).2.1.comp_left (show Complex.re 0 = 0 by rfl)
  have hχb (n : ℕ) (x : X F ζ hζ) : |χ n x| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((cutoff_regular A R P D Y hY n).2.2.1 x)
  have hχlim (x : X F ζ hζ) : Filter.Tendsto (fun n => χ n x) Filter.atTop (𝓝 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp (cutoff_tendsto_one A R P D Y hY x) using 1
    funext n; rfl
  have hLip (n : ℕ) (b : KPSmoothActualFlowData.B F) (x : X F ζ hζ) :
      LipschitzWith 8 (fun t => (χ n (q b t x) : ℂ)) := by
    simp_rw [hχeq]
    exact (cutoff_regular A R P D Y hY n).2.2.2 b.1 b.2 x
  have hw (w : List (KPSmoothActualFlowData.B F)) : Continuous (cutoffEnergyWordDerivative w f.val) :=
    (smoothDerivatives F ζ hζ U₀ w f).continuous
  exact weak_diagonal_energy_finite q hq
    (fun b t => KPMsGreenFlux.ActualSharpStokes.quotient_flow_measurePreserving R b.1 b.2 t)
    (fun b => nativeFlow_zero b.1 b.2) (fun b => nativeFlow_add b.1 b.2)
    c hc f.val (fun x => ∑ b, (c b : ℂ) * cutoffEnergyWordDerivative [b,b] f.val x)
    (fun b => FD b f.val) (fun b => cutoffEnergyWordDerivative [b,b] f.val)
    f.property.1.1 (fun b => hw [b]) (fun b => hw [b,b])
    (fun b x t => word_flow_hasDerivAt f.val f.property.1 [] b x t)
    (fun b x t => word_flow_hasDerivAt f.val f.property.1 [b] b x t)
    (fun x => rfl) hf2 hv2 χ hχ hχc hχb hχlim 8 hLip
end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.EnergyEstimates.FirstDerivativeL2
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
open KPMsClearedTruncationL2
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem first_derivative_memLp_of_energy
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    {U : Level F ζ hζ} (f : smoothSpace F ζ hζ U)
    (c : KPSmoothActualFlowData.B F → ℝ) (hc : ∀ b, 0 < c b)
    (hJ : (∫⁻ x, ENNReal.ofReal (∑ b, c b *
      ‖KPSmoothActualFlowData.flowDerivative F ζ hζ b f.val x‖ ^ 2)
      ∂ R.quotientHaar) < ⊤) (b : KPSmoothActualFlowData.B F) :
    MemLp (KPSmoothActualFlowData.flowDerivative F ζ hζ b f.val) 2 R.quotientHaar := by
  letI : BorelSpace (KPSmoothActualFlowData.X F ζ hζ) := ⟨rfl⟩
  have hd : Continuous (KPSmoothActualFlowData.flowDerivative F ζ hζ b f.val) :=
    (smoothDerivatives F ζ hζ U [b] f).continuous
  apply (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mpr
  refine ⟨(hd.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  have hp (x : X F ζ hζ) : ‖KPSmoothActualFlowData.flowDerivative F ζ hζ b f.val x‖ ^ 2 ≤
      (c b)⁻¹ * ∑ d, c d * ‖KPSmoothActualFlowData.flowDerivative F ζ hζ d f.val x‖ ^ 2 := by
    have hs := Finset.single_le_sum
      (fun d (_ : d ∈ Finset.univ) => mul_nonneg (hc d).le (sq_nonneg
        ‖KPSmoothActualFlowData.flowDerivative F ζ hζ d f.val x‖))
      (Finset.mem_univ b)
    have hh : ‖KPSmoothActualFlowData.flowDerivative F ζ hζ b f.val x‖ ^ 2 ≤
        (∑ d, c d * ‖KPSmoothActualFlowData.flowDerivative F ζ hζ d f.val x‖ ^ 2) / c b :=
      (le_div_iff₀ (hc b)).mpr (by simpa [mul_comm] using hs)
    simpa [div_eq_mul_inv, mul_comm] using hh
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((c b)⁻¹ * ∑ d, c d *
        ‖KPSmoothActualFlowData.flowDerivative F ζ hζ d f.val x‖ ^ 2) ∂ R.quotientHaar :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hp x)
    _ = ENNReal.ofReal (c b)⁻¹ * (∫⁻ x, ENNReal.ofReal (∑ d, c d *
        ‖KPSmoothActualFlowData.flowDerivative F ζ hζ d f.val x‖ ^ 2) ∂ R.quotientHaar) := by
      simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hc b).le)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ

theorem original_first_derivative_memLp
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    {U₀ : Level F ζ hζ} (f : smoothSpace F ζ hζ U₀)
    (c : KPSmoothActualFlowData.B F → ℝ) (hc : ∀ b, 0 < c b)
    (hf2 : MemLp f.val 2 R.quotientHaar)
    (hv2 : MemLp (fun x => ∑ b, (c b : ℂ) *
      KPSmoothActualFlowData.wordDerivative F ζ hζ [b,b] f.val x) 2 R.quotientHaar)
    (b : KPSmoothActualFlowData.B F) :
    MemLp (KPSmoothActualFlowData.flowDerivative F ζ hζ b f.val) 2 R.quotientHaar := by
  exact first_derivative_memLp_of_energy R f c hc
    (original_diagonal_energy_finite A R P D Y hY f c (fun b => (hc b).le) hf2 hv2) b

end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Haar.CompactTranslation
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology NNReal
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualCompactHaar

 theorem compact_hom_one {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    (χ : K →* ℝ≥0) (hχ : Continuous χ) (hpos : ∀ k, 0 < χ k) : ∀ k, χ k = 1 := by
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set K)).exists_bound_of_continuousOn
    (NNReal.continuous_coe.comp hχ).continuousOn
  have hb (k : K) : (χ k : ℝ) ≤ C := by
    exact (le_abs_self _).trans (by simpa only [Function.comp_apply, Real.norm_eq_abs] using hC k (Set.mem_univ k))
  have hle (k : K) : χ k ≤ 1 := by
    by_contra hh
    have hhR : (1 : ℝ) < χ k := by exact_mod_cast lt_of_not_ge hh
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hhR
    have h := hb (k ^ n)
    rw [map_pow, NNReal.coe_pow] at h
    exact (not_lt_of_ge h) hn
  intro k
  apply le_antisymm (hle k)
  have h := hle k⁻¹
  have he : χ k * χ k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hp := hpos k
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
 def compactHom : KPMsGreenFlux.K F →* KPSmoothLocalQuotientCharts.ActualCover F ζ hζ where
  toFun := KPMsGreenFlux.compactInsertion F ζ hζ
  map_one' := by
    change KPSmoothActualFlowData.archimedeanInsertion F ζ hζ 1 = 1
    exact (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1
  map_mul' k l := by
    change KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (fun w => ((k*l) w).val) = _
    exact (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1 _ _

private theorem compact_modular_one (k : KPMsGreenFlux.K F) :
    letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
    letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
    letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
    Measure.modularCharacter (KPMsGreenFlux.compactInsertion F ζ hζ k) = 1 := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI : ∀ w : NumberField.InfinitePlace F, CompactSpace KPCplxPrincipalSeriesCharts.compactSubgroup :=
    fun _ => isCompact_iff_compactSpace.mp KPCplxPrincipalSeriesCharts.compactSubgroup_isCompact
  letI : CompactSpace (KPMsGreenFlux.K F) := inferInstance
  have hc : Continuous (compactHom (F := F) (ζ := ζ) (hζ := hζ)) :=
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
      (continuous_pi fun w => continuous_subtype_val.comp (continuous_apply w))
  exact compact_hom_one ((Measure.modularCharacter).comp compactHom)
    (KPSpatialSmoothing.ArchKernel.CompactHaar.continuous_modularCharacter.comp hc)
    (fun k => Measure.modularCharacterFun_pos _) k

set_option synthInstance.maxHeartbeats 120000 in
theorem quotient_compact_measurePreserving
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (k : KPMsGreenFlux.K F) :
    MeasurePreserving (KPSmoothActualFlowData.rightTranslate F ζ hζ
      (KPMsGreenFlux.compactInsertion F ζ hζ k)) R.quotientHaar R.quotientHaar := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := ActualQuotient.actual_cover_secondCountable F ζ hζ
  have hq_meas : Measurable (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    continuous_quotient_mk'.measurable
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (KubotaRankTwo.GL2 F) := Units.val_injective.countable
  letI : Countable (KPRationalAdelicSplitting.RationalPGL2 F) :=
    (Quotient.mk'_surjective (s := QuotientGroup.leftRel
      (KPRationalAdelicSplitting.rationalScalars F))).countable
  letI : Countable (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) :=
    Set.Countable.to_subtype (Set.countable_range (KPSmoothLocalQuotientCharts.rationalSplit F ζ hζ))
  letI : IsTopologicalGroup (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : BorelSpace (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) := ⟨rfl⟩
  letI := R.adelic_isHaar
  let c := KPMsGreenFlux.compactInsertion F ζ hζ k
  have hmulc_meas : Measurable (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) :=
    (continuous_id.mul continuous_const).measurable
  have hmp : MeasurePreserving (fun g : KPMsGreenFlux.Cover F ζ hζ => g * c)
      R.adelicHaar R.adelicHaar := by
    refine ⟨hmulc_meas, ?_⟩
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
    change (Measure.modularCharacter c : ℝ≥0) • R.adelicHaar = _
    rw [compact_modular_one, one_smul]
  have hmp_inv : MeasurePreserving (fun g : KPMsGreenFlux.Cover F ζ hζ => g * c⁻¹)
      R.adelicHaar R.adelicHaar := by
    have he : c⁻¹ = KPMsGreenFlux.compactInsertion F ζ hζ k⁻¹ :=
      (map_inv (compactHom (F := F) (ζ := ζ) (hζ := hζ)) k).symm
    refine ⟨(continuous_id.mul continuous_const).measurable, ?_⟩
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
    change (Measure.modularCharacter c⁻¹ : ℝ≥0) • R.adelicHaar = _
    rw [he, compact_modular_one, one_smul]
  have hD' : IsFundamentalDomain (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)
      ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain) R.adelicHaar := by
    refine IsFundamentalDomain.image_of_equiv (ν := R.adelicHaar) (μ := R.adelicHaar)
      R.domain_fundamental (Equiv.mulRight c) ?_ (Equiv.refl _) ?_
    · exact hmp_inv.quasiMeasurePreserving
    · intro g x
      show ((g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x) * c =
        (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * (x * c)
      rw [mul_assoc]
  have hmap_mulc :
      Measure.map (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c)
        (R.adelicHaar.restrict R.domain) =
      R.adelicHaar.restrict
        ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain) := by
    let e : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ ≃ᵐ
        KPSmoothLocalQuotientCharts.ActualCover F ζ hζ :=
      (Homeomorph.mulRight c).toMeasurableEquiv
    have he : ⇑e = (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) := rfl
    have hmap_e : Measure.map (⇑e) R.adelicHaar = R.adelicHaar := by
      rw [he]; exact hmp.map_eq
    have hpre : ⇑e ⁻¹'
        ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)
        = R.domain := by
      rw [he]
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have : y = x := mul_right_cancel hyx
        rwa [← this]
      · intro hx
        exact ⟨x, hx, rfl⟩
    have h := MeasurableEquiv.restrict_map e R.adelicHaar
      ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)
    rw [hmap_e, hpre] at h
    rw [h, he]
  have hcont : Continuous (KPSmoothActualFlowData.rightTranslate F ζ hζ c) :=
    (continuous_id.mul continuous_const).quotient_map' _
  have ht_meas : Measurable (KPSmoothActualFlowData.rightTranslate F ζ hζ c) := hcont.borel_measurable
  have hdom_eq : Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
        (R.adelicHaar.restrict
          ((fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) '' R.domain)) =
      Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
        (R.adelicHaar.restrict R.domain) := by
    ext A hA
    have hA₀ : MeasurableSet (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ⁻¹' A) := hq_meas hA
    rw [Measure.map_apply hq_meas hA, Measure.map_apply hq_meas hA,
      Measure.restrict_apply hA₀, Measure.restrict_apply hA₀]
    refine IsFundamentalDomain.measure_set_eq hD' R.domain_fundamental hA₀ (fun γ => ?_)
    ext x
    simp only [Set.mem_preimage]
    have hsmul : (γ • x : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) =
        (γ : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x := rfl
    rw [hsmul]
    have h : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        ((γ : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * x) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simpa using (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).inv_mem γ.property
    rw [h]
  have hcomp : KPSmoothActualFlowData.rightTranslate F ζ hζ c ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ∘
        (fun g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ => g * c) := by
    funext g
    rfl
  refine ⟨ht_meas, ?_⟩
  rw [← R.quotient_normalization]
  rw [Measure.map_map ht_meas hq_meas, hcomp,
    ← Measure.map_map hq_meas hmulc_meas, hmap_mulc, hdom_eq]

end DedekindZetaZeroFree.FourierContinuation.ResidualCompactHaar

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactDerivatives.SecondDerivativeL2
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open scoped Classical NumberField Topology ENNReal BigOperators
open MeasureTheory

namespace DedekindZetaZeroFree.FourierContinuation.ResidualCompactSecondL2
open KPMsClearedTruncationL2

open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.CompactOrbitL2 renaming span_memLp → span_memLp

private theorem compact_second_memLp
    {X K : Type*} [MeasurableSpace X] [Group K]
    (μ : Measure X) (a : K → X → X)
    (ha : ∀ k, MeasurePreserving (a k) μ μ)
    (hadd : ∀ k l x, a l (a k x) = a (k*l) x)
    (f : X → ℂ) (hf : MemLp f 2 μ)
    [FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun k => f ∘ a k)))]
    (k l : ℝ → K)
    (hd : ∀ t x, DifferentiableAt ℝ (fun r => f (a (l r) (a (k t) x))) 0)
    (hdd : ∀ x, DifferentiableAt ℝ (fun t => deriv (fun r => f (a (l r) (a (k t) x))) 0) 0) :
    MemLp (fun x => deriv (fun t => deriv (fun r => f (a (l r) (a (k t) x))) 0) 0) 2 μ := by
  let o : K → X → ℂ := fun b => f ∘ a b
  let V := Submodule.span ℂ (Set.range o)
  have ho (b : K) : MemLp (o b) 2 μ := hf.comp_measurePreserving (ha b)
  have hfirst (t : ℝ) : (fun x => deriv (fun r => f (a (l r) (a (k t) x))) 0) ∈ V := by
    let v : ℝ → X → ℂ := fun r x => f (a (l r) (a (k t) x))
    have hv (r : ℝ) : v r ∈ V := by
      have he : v r = o (k t * l r) := by funext x; exact congrArg f (hadd _ _ x)
      rw [he]
      exact Submodule.subset_span (Set.mem_range_self _)
    have ht : Filter.Tendsto (fun r : ℝ => fun x =>
        (r : ℂ)⁻¹ * (v r x - v 0 x)) (𝓝[≠] 0)
        (𝓝 (fun x => deriv (fun r => v r x) 0)) := by
      apply tendsto_pi_nhds.mpr
      intro x
      simpa only [zero_add, Complex.real_smul, Complex.ofReal_inv] using
        (hd t x).hasDerivAt.tendsto_slope_zero
    exact V.closed_of_finiteDimensional.mem_of_tendsto ht
      (Filter.Eventually.of_forall fun r => V.smul_mem _ (V.sub_mem (hv r) (hv 0)))
  apply span_memLp μ o ho
  have ht : Filter.Tendsto (fun t : ℝ => fun x => (t : ℂ)⁻¹ *
      (deriv (fun r => f (a (l r) (a (k t) x))) 0 -
       deriv (fun r => f (a (l r) (a (k 0) x))) 0)) (𝓝[≠] 0)
      (𝓝 (fun x => deriv (fun t => deriv (fun r => f (a (l r) (a (k t) x))) 0) 0)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    simpa only [zero_add, Complex.real_smul, Complex.ofReal_inv] using
      (hdd x).hasDerivAt.tendsto_slope_zero
  exact V.closed_of_finiteDimensional.mem_of_tendsto ht
    (Filter.Eventually.of_forall fun t => V.smul_mem _ (V.sub_mem (hfirst t) (hfirst 0)))
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {U : Level F ζ hζ}

 abbrev WD := KPSmoothActualFlowData.wordDerivative F ζ hζ

open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes renaming direction_hasDerivAt → direction_hasDerivAt

open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes renaming compactDirection → compactDirection
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes renaming compactDirectionCurve → compactDirectionCurve
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FramedConormal.NativeShellStokes renaming compact_direction_curve_insertion → compact_direction_curve_insertion
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualCompactTensor renaming compact_directionJet → compact_directionJet
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualCompactTensor renaming compact_curve_zero → compact_curve_zero
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalWordRegularity renaming word_mem_smoothSpace → word_mem_smoothSpace
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualCompactHaar renaming quotient_compact_measurePreserving → quotient_compact_measurePreserving

 def compactAction (k : KPMsGreenFlux.K F) : X F ζ hζ → X F ζ hζ :=
  KPSmoothActualFlowData.rightTranslate F ζ hζ (KPMsGreenFlux.compactInsertion F ζ hζ k)

private theorem compactAction_mul (k l : KPMsGreenFlux.K F) (x : X F ζ hζ) :
    compactAction l (compactAction k x) = compactAction (k*l) x := by
  induction x using Quotient.inductionOn with
  | h g =>
    change KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (g * KPMsGreenFlux.compactInsertion F ζ hζ k * KPMsGreenFlux.compactInsertion F ζ hζ l) = _
    congr 1
    rw [mul_assoc]
    exact congrArg (fun a => g*a)
      ((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1 _ _).symm

private theorem smooth_word_compact_hasDerivAt
    (u : smoothSpace F ζ hζ U) (word : List (KPSmoothActualFlowData.B F))
    (w : NumberField.InfinitePlace F) (c : Fin 3) (x : X F ζ hζ) (t : ℝ) :
    HasDerivAt (fun r => WD word u.val (compactAction (compactDirectionCurve w c r) x))
      (![WD ((w,1)::word) u.val,
        fun a => WD ((w,2)::word) u.val a - WD ((w,4)::word) u.val a,
        fun a => WD ((w,3)::word) u.val a + WD ((w,5)::word) u.val a] c
        (compactAction (compactDirectionCurve w c t) x)) t := by
  let v : smoothSpace F ζ hζ U := ⟨WD word u.val,
    word_mem_smoothSpace u word⟩
  have hv := KPMsSameContinuationGreen.SmoothDescent.smooth_pullback v.val v.property.1
  induction x using Quotient.inductionOn with
  | h g =>
    have hh := direction_hasDerivAt
      (fun a => v.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)) hv
      g (compactDirection w c) t
    simp only [← compact_direction_curve_insertion, compact_directionJet] at hh
    fin_cases c <;> exact hh

private theorem smooth_compact_second_differentiable
    (u : smoothSpace F ζ hζ U) (w : NumberField.InfinitePlace F) (c : Fin 3)
    (x : X F ζ hζ) :
    DifferentiableAt ℝ (fun t => deriv (fun r => u.val
      (compactAction (compactDirectionCurve w c r)
        (compactAction (compactDirectionCurve w c t) x))) 0) 0 := by
  have hz (y : X F ζ hζ) : compactAction (compactDirectionCurve w c 0) y = y := by
    induction y using Quotient.inductionOn with
    | h g => exact congrArg (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) (compact_curve_zero w c g)
  have hi (t : ℝ) := (smooth_word_compact_hasDerivAt u [] w c
    (compactAction (compactDirectionCurve w c t) x) 0).deriv
  simp only [KPSmoothActualFlowData.wordDerivative, hz] at hi
  simp_rw [hi]
  have h1 := (smooth_word_compact_hasDerivAt u [(w,1)] w c x 0).differentiableAt
  have h2 := (smooth_word_compact_hasDerivAt u [(w,2)] w c x 0).differentiableAt
  have h3 := (smooth_word_compact_hasDerivAt u [(w,3)] w c x 0).differentiableAt
  have h4 := (smooth_word_compact_hasDerivAt u [(w,4)] w c x 0).differentiableAt
  have h5 := (smooth_word_compact_hasDerivAt u [(w,5)] w c x 0).differentiableAt
  fin_cases c
  · exact h1
  · exact h2.sub h4
  · exact h3.add h5

private theorem smooth_compact_curve_second_memLp
    (u : smoothSpace F ζ hζ U) (hu : MemLp u.val 2 R.quotientHaar)
    [FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range (fun k : KPMsGreenFlux.K F => u.val ∘ compactAction k)))]
    (w : NumberField.InfinitePlace F) (c : Fin 3) :
    MemLp (fun x => deriv (fun t => deriv (fun r => u.val
      (compactAction (compactDirectionCurve w c r)
        (compactAction (compactDirectionCurve w c t) x))) 0) 0) 2 R.quotientHaar := by
  exact compact_second_memLp R.quotientHaar compactAction
    (quotient_compact_measurePreserving R) compactAction_mul u.val hu
    (compactDirectionCurve w c) (compactDirectionCurve w c)
    (fun t x => (smooth_word_compact_hasDerivAt u [] w c
      (compactAction (compactDirectionCurve w c t) x) 0).differentiableAt)
    (smooth_compact_second_differentiable u w c)

open DedekindZetaZeroFree.FourierContinuation.ResidualCompactTensor (compactTensor_binding)
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.FullSixCoercivity renaming compactTensor → compactTensor

def compactForcing (u : X F ζ hζ → ℂ) : X F ζ hζ → ℂ :=
  fun x => (∑ w : NumberField.InfinitePlace F,
    compactTensor (fun i j => WD [(w,i),(w,j)] u x)) / 2

theorem smooth_compactForcing_memLp_of_finiteOrbit
    (u : smoothSpace F ζ hζ U) (hu : MemLp u.val 2 R.quotientHaar)
    [FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range (fun k : KPMsGreenFlux.K F => u.val ∘ compactAction k)))] :
    MemLp (compactForcing u.val) 2 R.quotientHaar := by
  have ht (w : NumberField.InfinitePlace F) :
      MemLp (fun x => compactTensor (fun i j => WD [(w,i),(w,j)] u.val x)) 2 R.quotientHaar := by
    have hh := (memLp_finsetSum Finset.univ (fun c _ =>
      smooth_compact_curve_second_memLp u hu w c)).neg
    have he : (fun x : X F ζ hζ => compactTensor (fun i j => WD [(w,i),(w,j)] u.val x)) =
        (fun x => -(∑ c : Fin 3, deriv (fun t => deriv (fun r => u.val
          (compactAction (compactDirectionCurve w c r)
            (compactAction (compactDirectionCurve w c t) x))) 0) 0)) := by
      funext x
      rw [compactTensor_binding]
      have hq (c : Fin 3) (t r : ℝ) : compactAction (compactDirectionCurve w c r)
          (compactAction (compactDirectionCurve w c t) x) =
          KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (x.out *
            KPMsGreenFlux.compactInsertion F ζ hζ (compactDirectionCurve w c t) *
            KPMsGreenFlux.compactInsertion F ζ hζ (compactDirectionCurve w c r)) := by
        have hx : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x.out = x := Quotient.out_eq x
        conv_lhs => rw [← hx]
        rfl
      congr 1
      apply Finset.sum_congr rfl
      intro c hc
      congr 2
      funext t
      congr 2
      funext r
      exact congrArg u.val (hq c t r).symm
    exact MemLp.ae_eq (Filter.Eventually.of_forall (fun x => (congrFun he x).symm)) hh
  have hs : MemLp (fun x => ∑ w : NumberField.InfinitePlace F,
      compactTensor (fun i j => WD [(w,i),(w,j)] u.val x)) 2 R.quotientHaar :=
    memLp_finsetSum Finset.univ (fun w _ => ht w)
  change MemLp (fun x : X F ζ hζ =>
    (∑ w, compactTensor (fun i j => WD [(w,i),(w,j)] u.val x)) / (2 : ℂ)) 2 R.quotientHaar
  exact MemLp.ae_eq
    (Filter.Eventually.of_forall (fun x => (div_eq_mul_inv _ _).symm)) (hs.mul_const (2 : ℂ)⁻¹)

end DedekindZetaZeroFree.FourierContinuation.ResidualCompactSecondL2

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Eigenfunctions.DiagonalEnergy
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Classical NumberField BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
open KPMsClearedTruncationL2
open ResidualCompactSecondL2
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.NativeBoundaryH1.FullSixCoercivity renaming compactTensor → compactTensor
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualCompactSecondL2 renaming compactAction → compactAction
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
 abbrev diagonalEnergyWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

def nativeDiagonalWeight (b : KPSmoothActualFlowData.B F) : ℝ :=
  if b.2.val < 2 then 1/4 else 1/2

theorem nativeDiagonalWeight_pos (b : KPSmoothActualFlowData.B F) :
    0 < nativeDiagonalWeight b := by unfold nativeDiagonalWeight; split_ifs <;> norm_num

theorem original_diagonal_identity (u : X F ζ hζ → ℂ) (x : X F ζ hζ) :
    (∑ b : KPSmoothActualFlowData.B F, (nativeDiagonalWeight b : ℂ) * diagonalEnergyWordDerivative [b,b] u x) =
      -(KPMsGreenFlux.casimir F ζ hζ
        (fun g => u (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) x.out +
        compactForcing u x) := by
  have hp (w : NumberField.InfinitePlace F) (i j : Fin 6) :
      KPMsGreenFlux.rightDerivative F ζ hζ w i
        (KPMsGreenFlux.rightDerivative F ζ hζ w j
          (fun a => u (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a))) x.out =
      diagonalEnergyWordDerivative [(w,i),(w,j)] u x := by
    change diagonalEnergyWordDerivative [(w,i),(w,j)] u (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x.out) = _
    rw [show KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x.out = x from Quotient.out_eq x]
  rw [Fintype.sum_prod_type, KPMsGreenFlux.casimir]
  simp_rw [hp]
  unfold compactForcing
  rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  simp [nativeDiagonalWeight, compactTensor, Fin.sum_univ_succ]
  ring

theorem eigen_first_derivative_memLp
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    {U₀ : Level F ζ hζ} (f : smoothSpace F ζ hζ U₀)
    (eig : ℂ) (he : ∀ g, KPMsGreenFlux.casimir F ζ hζ
      (fun a => f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)) g =
      eig * f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))
    (hf : MemLp f.val 2 R.quotientHaar)
    [FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range (fun k : KPMsGreenFlux.K F => f.val ∘ compactAction k)))]
    (b : KPSmoothActualFlowData.B F) :
    MemLp (KPSmoothActualFlowData.flowDerivative F ζ hζ b f.val) 2 R.quotientHaar := by
  apply original_first_derivative_memLp A R P D Y hY f nativeDiagonalWeight nativeDiagonalWeight_pos hf
  have hc := smooth_compactForcing_memLp_of_finiteOrbit f hf
  have hm : MemLp (fun x => -(eig * f.val x + compactForcing f.val x)) 2 R.quotientHaar :=
    ((hf.const_mul eig).add hc).neg
  refine MemLp.ae_eq ?_ hm
  filter_upwards [] with x
  rw [original_diagonal_identity, he]
  rw [show KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x.out = x from Quotient.out_eq x]

end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.ResidualRepresentations.FiniteCompactOrbit
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualCompactSecondL2 renaming compactAction → compactAction
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem original_compact_orbit_finite
    (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hk : KPMsGreenFlux.KFinite F ζ hζ
      (fun g => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range (fun k : KPMsGreenFlux.K F => f ∘ compactAction k))) := by
  let V := Submodule.span ℂ
    (Set.range (fun k : KPMsGreenFlux.K F => f ∘ compactAction k))
  let W := Submodule.span ℂ
    (Set.range (fun k : KPMsGreenFlux.K F => fun g =>
      f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (g * KPMsGreenFlux.compactInsertion F ζ hζ k))))
  letI : FiniteDimensional ℂ W := hk
  let pull : (KPSmoothActualFlowData.X F ζ hζ → ℂ) →ₗ[ℂ]
      (KPSmoothActualFlowData.G F ζ hζ → ℂ) :=
    { toFun := fun u g => u (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmem (u : KPSmoothActualFlowData.X F ζ hζ → ℂ) (hu : u ∈ V) : pull u ∈ W := by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,rfl⟩ := hx
      exact Submodule.subset_span (Set.mem_range_self k)
    | zero => exact W.zero_mem
    | add x y hx hy ihx ihy => exact W.add_mem ihx ihy
    | smul a x hx ih => exact W.smul_mem a ih
  let L : V →ₗ[ℂ] W := (pull.domRestrict V).codRestrict W (fun u => hmem u.val u.property)
  apply FiniteDimensional.of_injective L
  intro u v huv
  apply Subtype.ext
  funext x
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective x
  exact congrFun (congrArg Subtype.val huv) g

end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.DifferentialWords.EigenfunctionIntegrability
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
open KPMsClearedTruncationL2
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualCompactSecondL2 renaming compactAction → compactAction
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalWordRegularity renaming word_mem_smoothSpace → word_mem_smoothSpace
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
 abbrev integrableEigenfunctionWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

theorem eigen_all_word_memLp
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaarDisintegration.Disintegration A R P)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    {U₀ : Level F ζ hζ} (f : smoothSpace F ζ hζ U₀)
    (eig : ℂ) (he : ∀ w g, KPMsGreenFlux.casimir F ζ hζ
      (fun a => integrableEigenfunctionWordDerivative w f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)) g =
      eig * integrableEigenfunctionWordDerivative w f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))
    (hf : MemLp f.val 2 R.quotientHaar)
    (hk : ∀ w, FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range (fun k : KPMsGreenFlux.K F => (integrableEigenfunctionWordDerivative w f.val) ∘ compactAction k)))) :
    ∀ w, MemLp (integrableEigenfunctionWordDerivative w f.val) 2 R.quotientHaar := by
  intro w
  induction w with
  | nil => exact hf
  | cons b w ih =>
    let fw : smoothSpace F ζ hζ U₀ := ⟨integrableEigenfunctionWordDerivative w f.val, word_mem_smoothSpace f w⟩
    letI := hk w
    exact eigen_first_derivative_memLp A R P D Y hY fw eig (he w) ih b

end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end
