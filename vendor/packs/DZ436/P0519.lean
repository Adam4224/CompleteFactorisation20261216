-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0534
public import DZ436.P0512
public import DZ436.P0336
public import DZ436.P0503
public import DZ436.P0395
public import DZ436.P0394
public import DZ436.P0488
public import DZ436.P0323
public import DZ436.P0244
public import DZ436.P0443
public import DZ436.P0481
public import DZ436.P0300
public import DZ436.P0489
public import DZ436.P0417

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspGrowth.CompactCrossExponentialBound
section







noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

theorem actualCuspSheet_exponential_bound
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ KPContActualChamberNormalSeries.V)
    (B : Set (KPCuspCharts.Cross F)) (hB : IsCompact B) :
    ∃ C₀ M : ℝ, 0 ≤ C₀ ∧ 0 ≤ M ∧
      ∀ a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U,
        ∀ s ∈ K, ∀ xb ∈ B, ∀ ε : rootsOfUnity 3 F, ∀ t : ℝ, 0 ≤ t →
          ‖KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s
            t xb.1 xb.2 ε‖ ≤ C₀ * Real.exp (M * t) := by
  let D : Set (KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ) :=
    Set.range (fun aε : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U ×
      rootsOfUnity 3 F =>
      KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ C R P H U aε.1 aε.2)
  have hD : IsCompact D := (Set.finite_range _).isCompact
  obtain ⟨C₀, M, hC₀, hM, hbound⟩ :=
    actualSeries_exponential_bound F ζ hζ U ι f hf K hK hKV B hB D hD
  refine ⟨C₀, M, hC₀, hM, ?_⟩
  intro a s hs xb hxb ε t ht
  simp only [KPContActualChamberCasimirJets.cuspSheet,
    KPContActualChamberCasimirJets.jet, iteratedDerivWithin_zero,
    KPContFlatCuspIncomingEvaluation.cuspGroup]
  rw [(KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s (hKV hs)).1]
  exact hbound s hs xb hxb _ ⟨(a, ε), rfl⟩ t ht

end DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspGrowth.KernelTorusPeriodicity
section






noncomputable section
open scoped Classical NumberField
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth
open KPContFlatCuspIncomingEvaluation
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (a : Cusps F ζ hζ C R P H U) (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)

private theorem scalar_cusp_frame
    (e : KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ
      (atlasLevel F ζ hζ C R P H U))
    (z : KPArch.Space (KPCuspLogShape.dimension F)) (ε : rootsOfUnity 3 F) :
    (KPContSectorScalarLineAlgebra.J F ζ hζ (atlasLevel F ζ hζ C R P H U) e).val
      (z, finiteRepresentative F ζ hζ C R P H U a ε) =
    (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      (KPContSectorScalarLineAlgebra.S F ζ hζ (atlasLevel F ζ hζ C R P H U)
        R P H e a.1).val ((sigma F ζ hζ C R P H U a) • z) := by
  let j := KPContSectorScalarLineAlgebra.J F ζ hζ (atlasLevel F ζ hζ C R P H U) e
  have hr := j.property.1 z (finiteRepresentative F ζ hζ C R P H U a ε)
    (sigma F ζ hζ C R P H U a)
  have hc : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
      (sigma F ζ hζ C R P H U a) * finiteRepresentative F ζ hζ C R P H U a ε =
      KPCuspGenuineMonodromy.central F ζ hζ ε * (atlas F ζ hζ C R P H U).representative a.1 := by
    have hcomm : ∀ c : KPCuspGenuineMonodromy.FiniteCover F ζ hζ,
        c * KPCuspGenuineMonodromy.central F ζ hζ ε =
          KPCuspGenuineMonodromy.central F ζ hζ ε * c := by
      intro c
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp
        (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
          (show (KPCuspGenuineMonodromy.central F ζ hζ ε :
            KPCuspGenuineMonodromy.Cover F ζ hζ) ∈
            (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ).range from ⟨ε, rfl⟩)) c
    rw [finiteRepresentative, ← mul_assoc, ← mul_assoc, hcomm]
    simp only [map_inv, mul_assoc, mul_inv_cancel_left]
  rw [hc, j.property.2.1] at hr
  rw [KPContSectorScalarLineAlgebra.S_apply]
  exact hr.symm

include hι hf hs in
private theorem sheet_frame
    (e : KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ
      (atlasLevel F ζ hζ C R P H U))
    (he : ∀ g, e.val (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ
      (atlasLevel F ζ hζ C R P H U) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) =
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s g)
    (t : ℝ) (p : KPCuspCharts.Cross F) (ε : rootsOfUnity 3 F) :
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t p.1 p.2 ε =
    (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      (KPContSectorScalarLineAlgebra.S F ζ hζ (atlasLevel F ζ hζ C R P H U)
        R P H e a.1).val ((sigma F ζ hζ C R P H U a) • KPCuspCharts.toArch F (p,t)) := by
  simp only [KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet,
    iteratedDerivWithin_zero, cuspGroup]
  rw [(KPContActualChamberNormalSeries.covariance F ζ hζ U ι f hι hf s hs).1, ← he]
  rw [localGroup, KPContSectorScalarLineAlgebra.group_lift_formula,
    KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection]
  exact scalar_cusp_frame F ζ hζ C R P H U a e _ ε

include hι hf hs

theorem actualCuspSheet_crossAction
    (h : stabilizer F ζ hζ C R P H U a) (t : ℝ)
    (p : KPCuspCharts.Cross F) (ε : rootsOfUnity 3 F) :
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t
      ((geometry F ζ hζ C R P H U a).crossAction h p).1
      ((geometry F ζ hζ C R P H U a).crossAction h p).2 ε =
    (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a h) : ℂ) *
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t p.1 p.2 ε := by
  obtain ⟨e, he, _, _⟩ := KPContActualChamberNormalSeries.descent_series F ζ hζ C R P H U ι f hι hf
  rw [sheet_frame F ζ hζ C R P H U ι hι f hf a s hs (e s) (he s hs),
    sheet_frame F ζ hζ C R P H U ι hι f hf a s hs (e s) (he s hs)]
  obtain ⟨A, hA, hc⟩ := (parabolic F ζ hζ C R P H U a).upper h h.property
  have hact : (h : KPCuspArithmetic.PGL2 F) • KPCuspCharts.toArch F (p,t) =
      KPCuspCharts.toArch F ((geometry F ζ hζ C R P H U a).crossAction h p,t) := by
    change KPCuspSiegel.action F _ _ = _
    rw [(geometry F ζ hζ C R P H U a).actual_action h A hA hc,
      (geometry F ζ hζ C R P H U a).crossAction_formula h A hA hc]
    rfl
  rw [← hact]
  let γ := KPCuspGenuineMonodromy.cuspInclusion F (component F ζ hζ C R P H U a)
    (((atlas F ζ hζ C R P H U).cuspAtlas a.1).cusp a.2) (sigma F ζ hζ C R P H U a) h
  have heq : (sigma F ζ hζ C R P H U a) • ((h : KPCuspArithmetic.PGL2 F) •
      KPCuspCharts.toArch F (p,t)) = (γ : KPCuspArithmetic.PGL2 F) •
      ((sigma F ζ hζ C R P H U a) • KPCuspCharts.toArch F (p,t)) := by
    simp only [γ, KPCuspGenuineMonodromy.cuspInclusion_formula, mul_smul, inv_smul_smul]
  rw [heq, KPContSectorScalarLineAlgebra.S_equivariance]
  change _ = (KPCuspGenuineMonodromy.chi F ζ hζ
    (((atlas F ζ hζ C R P H U).line a.1).rho γ) : ℂ) * _
  change (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
    ((KPCuspGenuineMonodromy.chi F ζ hζ (((atlas F ζ hζ C R P H U).line a.1).rho γ) : ℂ) * _) = _
  ring

theorem actualCuspSheet_norm_crossAction
    (h : stabilizer F ζ hζ C R P H U a) (t : ℝ)
    (p : KPCuspCharts.Cross F) (ε : rootsOfUnity 3 F) :
    ‖KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t
      ((geometry F ζ hζ C R P H U a).crossAction h p).1
      ((geometry F ζ hζ C R P H U a).crossAction h p).2 ε‖ =
    ‖KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t p.1 p.2 ε‖ := by
  rw [actualCuspSheet_crossAction F ζ hζ C R P H U ι hι f hf a s hs,
    norm_mul, KPContSectorCoveredQuotientVocabulary.chi_norm, one_mul]

theorem actualCuspSheet_translation
    (l : (parabolic F ζ hζ C R P H U a).L) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t
      (x + KPCuspCharts.embedding F l.val) b ε =
    (KPCuspGenuineMonodromy.chi F ζ hζ (rho F ζ hζ C R P H U a
      ((parabolic F ζ hζ C R P H U a).inclusion (Multiplicative.ofAdd l))) : ℂ) *
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t x b ε := by
  let D := parabolic F ζ hζ C R P H U a
  let G := geometry F ζ hζ C R P H U a
  let h := D.inclusion (Multiplicative.ofAdd l)
  obtain ⟨A, hA, hc⟩ := D.upper h.val h.property
  have ha := G.actual_action h A hA hc ((x,b),0)
  rw [G.unipotent_action l ((x,b),0)] at ha
  have hp := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).injective ha
  have he : G.crossAction h (x,b) = (x + KPCuspCharts.embedding F l.val,b) := by
    rw [G.crossAction_formula h A hA hc]
    exact (congrArg Prod.fst hp).symm
  have hh := actualCuspSheet_crossAction F ζ hζ C R P H U ι hι f hf a s hs h t (x,b) ε
  change G.crossAction h (x,b) = _ at he
  change KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t
    (G.crossAction h (x,b)).1 (G.crossAction h (x,b)).2 ε = _ at hh
  rw [he] at hh
  exact hh

theorem actualCuspSheet_kernel_representative
    (t : ℝ) (x y : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F)
    (hxy : (QuotientAddGroup.mk x : KernelTorus F ζ hζ C R P H U a) = QuotientAddGroup.mk y) :
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t x b ε =
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t y b ε := by
  have hx : -x + y ∈ KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice (stabilizer F ζ hζ C R P H U a)
        (parabolic F ζ hζ C R P H U a) (rho F ζ hζ C R P H U a)) := by
    simpa [sub_eq_add_neg, add_comm] using (QuotientAddGroup.eq_iff_sub_mem).mp hxy.symm
  obtain ⟨l, hl, he⟩ := hx
  have hy : y = x + KPCuspCharts.embedding F l := by rw [he]; abel
  rw [hy, actualCuspSheet_translation F ζ hζ C R P H U ι hι f hf a s hs
    ⟨l, hl.1⟩, hl.2 hl.1, map_one, Units.val_one, one_mul]

end DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspGrowth.UniformExponentialBound
section







noncomputable section
open scoped Classical NumberField
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

theorem actualCuspSheet_global_exponential_bound
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι) (f : ℂ → S)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ KPContActualChamberNormalSeries.V) :
    ∃ C₀ M : ℝ, 0 ≤ C₀ ∧ 0 ≤ M ∧
      ∀ a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U,
        ∀ s ∈ K, ∀ xb : KPCuspCharts.Cross F, ∀ ε : rootsOfUnity 3 F, ∀ t : ℝ, 0 ≤ t →
          ‖KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s
            t xb.1 xb.2 ε‖ ≤ C₀ * Real.exp (M * t) := by
  have hF := (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).1
  have hrep : ∀ a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U,
      ∃ B : Set (KPCuspCharts.Cross F), IsCompact B ∧ ∀ p : KPCuspCharts.Cross F,
        ∃ γ : KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a,
          (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a).crossAction γ p ∈ B := by
    intro a
    exact compact_cross_representatives F hF _
      (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a)
      (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a)
  choose B hB hcover using hrep
  have hcompact : IsCompact (⋃ a, B a) := isCompact_iUnion hB
  obtain ⟨C₀, M, hC₀, hM, hbound⟩ := actualCuspSheet_exponential_bound
    F ζ hζ C R P H U ι hι f hf K hK hKV (⋃ a, B a) hcompact
  refine ⟨C₀, M, hC₀, hM, ?_⟩
  intro a s hs xb ε t ht
  obtain ⟨γ, hγ⟩ := hcover a xb
  have hh := hbound a s hs _ (Set.mem_iUnion.mpr ⟨a, hγ⟩) ε t ht
  rw [actualCuspSheet_norm_crossAction F ζ hζ C R P H U ι hι f hf a s (hKV hs)] at hh
  exact hh

end DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.HaarLocalizers.LineRestriction
section






noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualFixedHaarCoreLocalizers

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

abbrev X_U := KPFiniteCuspAtlas.rawXU F ζ hζ U
abbrev H_U := KPContSectorClosedLpSubspace.H F ζ hζ R U
abbrev muU := KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U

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

variable (K : Set (X_U F ζ hζ U))

private theorem componentNorm_nonneg (s : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (b : KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))) :
    0 ≤ componentNorm F ζ hζ U R P H s i b := by
  refine Quotient.inductionOn b (fun x => ?_)
  simp only [componentNorm, Quotient.lift_mk]
  exact norm_nonneg _

 theorem sectionNorm_nonneg (s : Sections F ζ hζ U R P H)
    (b : X_U F ζ hζ U) : 0 ≤ sectionNorm F ζ hζ U R P H s b := by
  simp only [sectionNorm]
  exact componentNorm_nonneg F ζ hζ U R P H s _ _

private theorem componentNorm_add_le (s t : Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (b : KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))) :
    componentNorm F ζ hζ U R P H (s + t) i b ≤
      componentNorm F ζ hζ U R P H s i b + componentNorm F ζ hζ U R P H t i b := by
  refine Quotient.inductionOn b (fun x => ?_)
  simp only [componentNorm, Quotient.lift_mk]
  rw [show ((s + t) i).val x = (s i).val x + (t i).val x from rfl]
  exact norm_add_le _ _

 theorem sectionNorm_add_le (s t : Sections F ζ hζ U R P H) :
    sectionNorm F ζ hζ U R P H (s + t) ≤
      sectionNorm F ζ hζ U R P H s + sectionNorm F ζ hζ U R P H t := by
  intro b
  simp only [sectionNorm]
  exact componentNorm_add_le F ζ hζ U R P H s t _ _

 theorem sectionNorm_smul (c : ℂ) (s : Sections F ζ hζ U R P H) :
    sectionNorm F ζ hζ U R P H (c • s) =
      fun b => ‖c‖ * sectionNorm F ζ hζ U R P H s b := by
  funext b
  simp only [sectionNorm]
  refine Quotient.inductionOn ((H.atlas U).components.symm b).2 (fun x => ?_)
  simp only [componentNorm, Quotient.lift_mk]
  rw [show ((c • s) ((H.atlas U).components.symm b).1).val x =
    c * (s ((H.atlas U).components.symm b).1).val x from rfl]
  exact norm_mul _ _

 theorem sectionNorm_zero_of_squaredNorm_ae
    {ν : Measure (X_U F ζ hζ U)} {s : Sections F ζ hζ U R P H}
    (h : squaredNorm F ζ hζ U R P H s =ᵐ[ν] 0) :
    sectionNorm F ζ hζ U R P H s =ᵐ[ν] 0 := by
  filter_upwards [h] with b hb
  simp only [Pi.zero_apply] at hb
  have hb' : sectionNorm F ζ hζ U R P H s b ^ 2 ≤ 0 := by
    rw [squaredNorm, ENNReal.ofReal_eq_zero] at hb
    exact hb
  have hzero : sectionNorm F ζ hζ U R P H s b ^ 2 = 0 :=
    le_antisymm hb' (sq_nonneg _)
  exact sq_eq_zero_iff.mp hzero

private theorem sectionNorm_zero :
    sectionNorm F ζ hζ U R P H (0 : Sections F ζ hζ U R P H) = 0 := by
  funext b
  simp only [sectionNorm]
  refine Quotient.inductionOn ((H.atlas U).components.symm b).2 (fun x => ?_)
  simp only [componentNorm, Quotient.lift_mk]
  simp

 theorem squaredNorm_zero :
    squaredNorm F ζ hζ U R P H (0 : Sections F ζ hζ U R P H) = 0 := by
  funext b
  simp only [squaredNorm, sectionNorm_zero]
  simp

def nullOnK : Submodule ℂ (BorelL2Sections F ζ hζ U R P H) where
  carrier := {s | squaredNorm F ζ hζ U R P H s.val =ᵐ[
    (muU F ζ hζ U R P).restrict K] 0}
  zero_mem' := by
    change squaredNorm F ζ hζ U R P H (0 : BorelL2Sections F ζ hζ U R P H).val =ᵐ[
      (muU F ζ hζ U R P).restrict K] 0
    rw [show (0 : BorelL2Sections F ζ hζ U R P H).val =
      (0 : Sections F ζ hζ U R P H) from rfl, squaredNorm_zero]
  add_mem' := by
    intro s t hs ht
    change squaredNorm F ζ hζ U R P H (s + t).val =ᵐ[
      (muU F ζ hζ U R P).restrict K] 0
    rw [show (s + t).val = s.val + t.val from rfl]
    have hs' : squaredNorm F ζ hζ U R P H s.val =ᵐ[
        (muU F ζ hζ U R P).restrict K] 0 := hs
    have ht' : squaredNorm F ζ hζ U R P H t.val =ᵐ[
        (muU F ζ hζ U R P).restrict K] 0 := ht
    filter_upwards [sectionNorm_zero_of_squaredNorm_ae F ζ hζ U R P H hs',
      sectionNorm_zero_of_squaredNorm_ae F ζ hζ U R P H ht'] with b hbs hbt
    simp only [Pi.zero_apply] at hbs hbt
    have h1 : sectionNorm F ζ hζ U R P H (s.val + t.val) b ≤
        sectionNorm F ζ hζ U R P H s.val b + sectionNorm F ζ hζ U R P H t.val b :=
      sectionNorm_add_le F ζ hζ U R P H s.val t.val b
    rw [hbs, hbt, add_zero] at h1
    have h2 : 0 ≤ sectionNorm F ζ hζ U R P H (s.val + t.val) b :=
      sectionNorm_nonneg F ζ hζ U R P H (s.val + t.val) b
    have h3 : sectionNorm F ζ hζ U R P H (s.val + t.val) b = 0 := le_antisymm h1 h2
    simp [squaredNorm, h3]
  smul_mem' := by
    intro c s hs
    change squaredNorm F ζ hζ U R P H (c • s).val =ᵐ[
      (muU F ζ hζ U R P).restrict K] 0
    rw [show (c • s).val = c • s.val from rfl]
    have hs' : squaredNorm F ζ hζ U R P H s.val =ᵐ[
        (muU F ζ hζ U R P).restrict K] 0 := hs
    filter_upwards [sectionNorm_zero_of_squaredNorm_ae F ζ hζ U R P H hs'] with b hb
    simp only [Pi.zero_apply] at hb
    have hsm := congrFun (sectionNorm_smul F ζ hζ U R P H c s.val) b
    simp [squaredNorm, hsm, hb]

theorem nullOnK_zero_mem :
    (0 : BorelL2Sections F ζ hζ U R P H) ∈ nullOnK F ζ hζ U R P H K := by
  change squaredNorm F ζ hζ U R P H (0 : BorelL2Sections F ζ hζ U R P H).val =ᵐ[
    (muU F ζ hζ U R P).restrict K] 0
  rw [show (0 : BorelL2Sections F ζ hζ U R P H).val =
    (0 : Sections F ζ hζ U R P H) from rfl, squaredNorm_zero]

theorem nullOnK_add_mem {s t : BorelL2Sections F ζ hζ U R P H}
    (hs : s ∈ nullOnK F ζ hζ U R P H K) (ht : t ∈ nullOnK F ζ hζ U R P H K) :
    s + t ∈ nullOnK F ζ hζ U R P H K := by
  change squaredNorm F ζ hζ U R P H (s + t).val =ᵐ[
    (muU F ζ hζ U R P).restrict K] 0
  rw [show (s + t).val = s.val + t.val from rfl]
  have hs' : squaredNorm F ζ hζ U R P H s.val =ᵐ[
      (muU F ζ hζ U R P).restrict K] 0 := hs
  have ht' : squaredNorm F ζ hζ U R P H t.val =ᵐ[
      (muU F ζ hζ U R P).restrict K] 0 := ht
  filter_upwards [sectionNorm_zero_of_squaredNorm_ae F ζ hζ U R P H hs',
    sectionNorm_zero_of_squaredNorm_ae F ζ hζ U R P H ht'] with b hbs hbt
  simp only [Pi.zero_apply] at hbs hbt
  have h1 : sectionNorm F ζ hζ U R P H (s.val + t.val) b ≤
      sectionNorm F ζ hζ U R P H s.val b + sectionNorm F ζ hζ U R P H t.val b :=
    sectionNorm_add_le F ζ hζ U R P H s.val t.val b
  rw [hbs, hbt, add_zero] at h1
  have h2 : 0 ≤ sectionNorm F ζ hζ U R P H (s.val + t.val) b :=
    sectionNorm_nonneg F ζ hζ U R P H (s.val + t.val) b
  have h3 : sectionNorm F ζ hζ U R P H (s.val + t.val) b = 0 := le_antisymm h1 h2
  simp [squaredNorm, h3]

theorem nullOnK_smul_mem (c : ℂ) {s : BorelL2Sections F ζ hζ U R P H}
    (hs : s ∈ nullOnK F ζ hζ U R P H K) :
    c • s ∈ nullOnK F ζ hζ U R P H K := by
  change squaredNorm F ζ hζ U R P H (c • s).val =ᵐ[
    (muU F ζ hζ U R P).restrict K] 0
  rw [show (c • s).val = c • s.val from rfl]
  have hs' : squaredNorm F ζ hζ U R P H s.val =ᵐ[
      (muU F ζ hζ U R P).restrict K] 0 := hs
  filter_upwards [sectionNorm_zero_of_squaredNorm_ae F ζ hζ U R P H hs'] with b hb
  simp only [Pi.zero_apply] at hb
  have hsm := congrFun (sectionNorm_smul F ζ hζ U R P H c s.val) b
  simp [squaredNorm, hsm, hb]

local instance : HasQuotient (BorelL2Sections F ζ hζ U R P H)
    (Submodule ℂ (BorelL2Sections F ζ hζ U R P H)) :=
  @Submodule.hasQuotient ℂ (BorelL2Sections F ζ hζ U R P H)
    inferInstance inferInstance inferInstance

abbrev H_K := (BorelL2Sections F ζ hζ U R P H) ⧸ nullOnK F ζ hζ U R P H K

def mkK : BorelL2Sections F ζ hζ U R P H →ₗ[ℂ] H_K F ζ hζ U R P H K :=
  @Submodule.mkQ ℂ (BorelL2Sections F ζ hζ U R P H)
    inferInstance inferInstance inferInstance (nullOnK F ζ hζ U R P H K)

 def maskCoeff (s : BorelL2Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) :
    KPFiniteCuspAtlas.SymmetricSpace F → ℂ :=
  fun x => K.indicator (fun _ => (s.val i).val x)
    ((H.atlas U).components ⟨i, Quotient.mk _ x⟩)

 theorem maskCoeff_scalarFiber (s : BorelL2Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    maskCoeff F ζ hζ U R P H K s i x ∈
      KPCuspGenuineMonodromy.scalarFiber F ζ hζ U := by
  by_cases hx : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ K
  · rw [maskCoeff, Set.indicator_of_mem hx]; exact (s.val i).property.1 x
  · rw [maskCoeff, Set.indicator_of_notMem hx]
    exact (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).zero_mem

 theorem maskCoeff_equivariant (s : BorelL2Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
    (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    maskCoeff F ζ hζ U R P H K s i ((γ : KPCuspArithmetic.PGL2 F) • x) =
      (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho γ) : ℂ) *
        maskCoeff F ζ hζ U R P H K s i x := by
  have hq : (H.atlas U).components ⟨i, Quotient.mk _
        ((γ : KPCuspArithmetic.PGL2 F) • x)⟩ =
      (H.atlas U).components ⟨i, Quotient.mk _ x⟩ := by
    have hq2 : (Quotient.mk _ ((γ : KPCuspArithmetic.PGL2 F) • x) :
        KPCuspSiegel.OrbitQuotient F (KPCuspGenuineMonodromy.Component F ζ hζ U
          ((H.atlas U).representative i))) = Quotient.mk _ x :=
      (Quotient.sound (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨γ⁻¹, inv_smul_smul γ x⟩))).symm
    rw [hq2]
  rw [maskCoeff, maskCoeff, hq]
  by_cases hx : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ K
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, (s.val i).property.2 γ x]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    simp

private theorem measurable_maskCoeff (hK : MeasurableSet K)
    (s : BorelL2Sections F ζ hζ U R P H) (i : Fin (H.atlas U).componentCount) :
    Measurable (maskCoeff F ζ hζ U R P H K s i) := by
  have hcont : Continuous (fun x : KPFiniteCuspAtlas.SymmetricSpace F =>
      (H.atlas U).components ⟨i, Quotient.mk _ x⟩) :=
    (H.atlas U).components.continuous.comp
      (continuous_sigmaMk.comp (KPCuspSiegel.continuous_projection F _))
  have hset : MeasurableSet {x : KPFiniteCuspAtlas.SymmetricSpace F |
      (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ K} := hK.preimage hcont.measurable
  have hfun : maskCoeff F ζ hζ U R P H K s i = fun x =>
      if (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ K then (s.val i).val x else 0 := by
    funext x
    by_cases hx : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ K
    · rw [maskCoeff, Set.indicator_of_mem hx, if_pos hx]
    · rw [maskCoeff, Set.indicator_of_notMem hx, if_neg hx]
  rw [hfun]
  exact Measurable.ite hset (s.property.1 i) measurable_const

 def maskSections (hK : MeasurableSet K) (s : BorelL2Sections F ζ hζ U R P H) :
    Sections F ζ hζ U R P H :=
  fun i => ⟨maskCoeff F ζ hζ U R P H K s i,
    ⟨maskCoeff_scalarFiber F ζ hζ U R P H K s i,
      maskCoeff_equivariant F ζ hζ U R P H K s i⟩⟩

private theorem sectionNorm_maskSections_le (hK : MeasurableSet K)
    (s : BorelL2Sections F ζ hζ U R P H) (b : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    sectionNorm F ζ hζ U R P H (maskSections F ζ hζ U R P H K hK s) b ≤
      sectionNorm F ζ hζ U R P H s.val b := by
  rw [show b = (H.atlas U).components ((H.atlas U).components.symm b) from
    (Homeomorph.apply_symm_apply (H.atlas U).components b).symm]
  obtain ⟨i, q⟩ := (H.atlas U).components.symm b
  simp only [sectionNorm]
  rw [Homeomorph.symm_apply_apply]
  refine Quotient.inductionOn q (fun x => ?_)
  simp only [componentNorm, Quotient.lift_mk]
  by_cases hx : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ K
  · rw [show (maskSections F ζ hζ U R P H K hK s i).val x = (s.val i).val x from by
      simp only [maskSections, maskCoeff]
      rw [Set.indicator_of_mem hx]]
  · rw [show (maskSections F ζ hζ U R P H K hK s i).val x = 0 from by
      simp only [maskSections, maskCoeff]
      rw [Set.indicator_of_notMem hx]]
    simp

private theorem normIntegral_maskSections_lt_top (hK : MeasurableSet K)
    (s : BorelL2Sections F ζ hζ U R P H) :
    normIntegral F ζ hζ U R P H (maskSections F ζ hζ U R P H K hK s) < ⊤ := by
  refine lt_of_le_of_lt ?_ s.property.2
  simp only [normIntegral, squaredNorm]
  refine lintegral_mono (fun b => ENNReal.ofReal_le_ofReal ?_)
  exact pow_le_pow_left₀
    (sectionNorm_nonneg F ζ hζ U R P H (maskSections F ζ hζ U R P H K hK s) b)
    (sectionNorm_maskSections_le F ζ hζ U R P H K hK s b) 2

 theorem maskSections_mem (hK : MeasurableSet K)
    (s : BorelL2Sections F ζ hζ U R P H) :
    maskSections F ζ hζ U R P H K hK s ∈ BorelL2Sections F ζ hζ U R P H :=
  ⟨fun i => measurable_maskCoeff F ζ hζ U R P H K hK s i,
    normIntegral_maskSections_lt_top F ζ hζ U R P H K hK s⟩

 theorem maskSections_add (hK : MeasurableSet K)
    (s t : BorelL2Sections F ζ hζ U R P H) :
    maskSections F ζ hζ U R P H K hK (s + t) =
      maskSections F ζ hζ U R P H K hK s + maskSections F ζ hζ U R P H K hK t := by
  funext i
  apply Subtype.ext
  funext x
  simp only [Submodule.coe_add, Pi.add_apply, maskSections, maskCoeff]
  by_cases hx : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ K
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
      Set.indicator_of_notMem hx]
    simp

 theorem maskSections_smul (hK : MeasurableSet K) (c : ℂ)
    (s : BorelL2Sections F ζ hζ U R P H) :
    maskSections F ζ hζ U R P H K hK (c • s) =
      c • maskSections F ζ hζ U R P H K hK s := by
  funext i
  apply Subtype.ext
  funext x
  simp only [Submodule.coe_smul, Pi.smul_apply, maskSections, maskCoeff, smul_eq_mul]
  by_cases hx : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ K
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    simp

def mask (hK : MeasurableSet K) :
    BorelL2Sections F ζ hζ U R P H →ₗ[ℂ] BorelL2Sections F ζ hζ U R P H where
  toFun s := ⟨maskSections F ζ hζ U R P H K hK s,
    maskSections_mem F ζ hζ U R P H K hK s⟩
  map_add' := by
    intro s t
    exact Subtype.ext (maskSections_add F ζ hζ U R P H K hK s t)
  map_smul' := by
    intro c s
    exact Subtype.ext (maskSections_smul F ζ hζ U R P H K hK c s)

theorem mask_val_apply (hK : MeasurableSet K) (s : BorelL2Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    ((mask F ζ hζ U R P H K hK s).val i).val x =
      K.indicator (fun _ => (s.val i).val x)
        ((H.atlas U).components ⟨i, Quotient.mk _ x⟩) := rfl

theorem sectionNorm_mask_components (hK : MeasurableSet K)
    (s : BorelL2Sections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    sectionNorm F ζ hζ U R P H (mask F ζ hζ U R P H K hK s).val
        ((H.atlas U).components ⟨i, Quotient.mk _ x⟩) =
      K.indicator (sectionNorm F ζ hζ U R P H s.val)
        ((H.atlas U).components ⟨i, Quotient.mk _ x⟩) := by
  rw [sectionNorm_component F ζ hζ U R P H (mask F ζ hζ U R P H K hK s).val i x]
  by_cases h : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ K
  · rw [Set.indicator_of_mem h, mask_val_apply, Set.indicator_of_mem h,
      sectionNorm_component F ζ hζ U R P H s.val i x]
  · rw [Set.indicator_of_notMem h, mask_val_apply, Set.indicator_of_notMem h]
    simp

theorem squaredNorm_mask (hK : MeasurableSet K) (s : BorelL2Sections F ζ hζ U R P H) :
    squaredNorm F ζ hζ U R P H (mask F ζ hζ U R P H K hK s).val =
      K.indicator (squaredNorm F ζ hζ U R P H s.val) := by
  funext b
  rw [show b = (H.atlas U).components ((H.atlas U).components.symm b) from
    (Homeomorph.apply_symm_apply (H.atlas U).components b).symm]
  obtain ⟨i, q⟩ := (H.atlas U).components.symm b
  refine Quotient.inductionOn q (fun x => ?_)
  simp only [squaredNorm]
  rw [sectionNorm_mask_components]
  by_cases h : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈ K
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp

 theorem mask_mem_nullSections (hK : MeasurableSet K)
    {s : BorelL2Sections F ζ hζ U R P H} (hs : s ∈ nullOnK F ζ hζ U R P H K) :
    mask F ζ hζ U R P H K hK s ∈ nullSections F ζ hζ U R P H := by
  change squaredNorm F ζ hζ U R P H (mask F ζ hζ U R P H K hK s).val =ᵐ[
    muU F ζ hζ U R P] 0
  rw [squaredNorm_mask F ζ hζ U R P H K hK s]
  have hs' : squaredNorm F ζ hζ U R P H s.val =ᵐ[
      (muU F ζ hζ U R P).restrict K] 0 := hs
  have hmem : ∀ᵐ b ∂(muU F ζ hζ U R P), b ∈ K →
      squaredNorm F ζ hζ U R P H s.val b = 0 := by
    rw [← ae_restrict_iff' hK]
    filter_upwards [hs'] with b hb
    simpa only [Pi.zero_apply] using hb
  filter_upwards [hmem] with b hb
  by_cases hx : b ∈ K
  · rw [Set.indicator_of_mem hx]; exact hb hx
  · rw [Set.indicator_of_notMem hx]; rfl

 def zeroExtensionLinearMap (hK : MeasurableSet K) :
    BorelL2Sections F ζ hζ U R P H →ₗ[ℂ] L2Line F ζ hζ U R P H :=
  (mk F ζ hζ U R P H).comp (mask F ζ hζ U R P H K hK)

def zeroExtension (hK : MeasurableSet K) :
    H_K F ζ hζ U R P H K →ₗ[ℂ] L2Line F ζ hζ U R P H :=
  @Submodule.liftQ ℂ (BorelL2Sections F ζ hζ U R P H)
    inferInstance inferInstance inferInstance (nullOnK F ζ hζ U R P H K)
    ℂ (L2Line F ζ hζ U R P H) inferInstance inferInstance inferInstance (RingHom.id ℂ)
    (zeroExtensionLinearMap F ζ hζ U R P H K hK) (by
      intro s hs
      rw [LinearMap.mem_ker]
      change (mk F ζ hζ U R P H) ((mask F ζ hζ U R P H K hK) s) = 0
      rw [show (0 : L2Line F ζ hζ U R P H) = mk F ζ hζ U R P H 0 from
        (map_zero (mk F ζ hζ U R P H)).symm]
      rw [mk_eq_mk_iff]
      rw [show ((mask F ζ hζ U R P H K hK) s).val -
          (0 : BorelL2Sections F ζ hζ U R P H).val =
          ((mask F ζ hζ U R P H K hK) s).val from sub_zero _]
      exact mask_mem_nullSections F ζ hζ U R P H K hK hs)

private theorem zeroExtension_mkK (hK : MeasurableSet K) (s : BorelL2Sections F ζ hζ U R P H) :
    zeroExtension F ζ hζ U R P H K hK (mkK F ζ hζ U R P H K s) =
      mk F ζ hζ U R P H (mask F ζ hζ U R P H K hK s) := by
  simp only [zeroExtension, zeroExtensionLinearMap, LinearMap.comp_apply,
    Submodule.liftQ_apply, mkK, Submodule.mkQ_apply]

 theorem nullSections_le_nullOnK :
    nullSections F ζ hζ U R P H ≤ nullOnK F ζ hζ U R P H K := by
  intro s hs
  change squaredNorm F ζ hζ U R P H s.val =ᵐ[(muU F ζ hζ U R P).restrict K] 0
  exact ae_restrict_of_ae hs

 def lineRestrictionLin :
    L2Line F ζ hζ U R P H →ₗ[ℂ] H_K F ζ hζ U R P H K :=
  @Submodule.mapQ ℂ (BorelL2Sections F ζ hζ U R P H)
    inferInstance inferInstance inferInstance (nullSections F ζ hζ U R P H)
    ℂ (BorelL2Sections F ζ hζ U R P H) inferInstance inferInstance inferInstance (RingHom.id ℂ)
    (nullOnK F ζ hζ U R P H K) (LinearMap.id) (by
      intro s hs
      rw [Submodule.mem_comap]
      exact nullSections_le_nullOnK F ζ hζ U R P H K hs)

private theorem lineRestrictionLin_mk (s : BorelL2Sections F ζ hζ U R P H) :
    lineRestrictionLin F ζ hζ U R P H K (mk F ζ hζ U R P H s) =
      mkK F ζ hζ U R P H K s := by
  rw [lineRestrictionLin, show (mk F ζ hζ U R P H) s = Submodule.Quotient.mk s from
    Submodule.mkQ_apply _ s, Submodule.mapQ_apply, LinearMap.id_apply]
  rfl

theorem zeroExtension_injective (hK : MeasurableSet K) :
    Function.Injective (zeroExtension F ζ hζ U R P H K hK) := by
  intro u v huv
  obtain ⟨s, hs⟩ := Quotient.exists_rep u
  obtain ⟨t, ht⟩ := Quotient.exists_rep v
  change mkK F ζ hζ U R P H K s = u at hs
  change mkK F ζ hζ U R P H K t = v at ht
  rw [← hs, ← ht] at huv ⊢
  rw [zeroExtension_mkK, zeroExtension_mkK] at huv
  have h2 : squaredNorm F ζ hζ U R P H
      ((mask F ζ hζ U R P H K hK (s - t)).val) =ᵐ[muU F ζ hζ U R P] 0 := by
    have h0 := (mk_eq_mk_iff F ζ hζ U R P H (mask F ζ hζ U R P H K hK s)
      (mask F ζ hζ U R P H K hK t)).mp huv
    have hsub : (mask F ζ hζ U R P H K hK s - mask F ζ hζ U R P H K hK t :
        BorelL2Sections F ζ hζ U R P H) = mask F ζ hζ U R P H K hK (s - t) :=
      (map_sub (mask F ζ hζ U R P H K hK) s t).symm
    rw [← Submodule.coe_sub, hsub] at h0
    exact h0
  have h3 : K.indicator (squaredNorm F ζ hζ U R P H (s - t).val) =ᵐ[muU F ζ hζ U R P] 0 := by
    rw [← squaredNorm_mask F ζ hζ U R P H K hK (s - t)]
    exact h2
  have h4 : squaredNorm F ζ hζ U R P H (s - t).val =ᵐ[(muU F ζ hζ U R P).restrict K] 0 := by
    change ∀ᵐ b ∂(muU F ζ hζ U R P).restrict K,
      squaredNorm F ζ hζ U R P H (s - t).val b = 0
    rw [ae_restrict_iff' hK]
    filter_upwards [h3] with b hb
    intro hbK
    rwa [Set.indicator_of_mem hbK] at hb
  change Submodule.Quotient.mk s = Submodule.Quotient.mk t
  rw [Submodule.Quotient.eq]
  exact h4

 def hullK : Set (X_U F ζ hζ U) := toMeasurable (muU F ζ hζ U R P) K

 theorem measurableSet_hullK : MeasurableSet (hullK F ζ hζ U R P K) :=
  measurableSet_toMeasurable _ _

private theorem restrict_hullK :
    (muU F ζ hζ U R P).restrict (hullK F ζ hζ U R P K) =
      (muU F ζ hζ U R P).restrict K := by
  haveI : SigmaFinite (muU F ζ hζ U R P) :=
    KPContSectorFixedMeasureLocalFiniteness.sphericalMeasure_sigmaFinite F ζ hζ R P U
  haveI : SFinite (muU F ζ hζ U R P) := inferInstance
  exact Measure.restrict_toMeasurable_of_sFinite K

 theorem nullOnK_hullK :
    nullOnK F ζ hζ U R P H K = nullOnK F ζ hζ U R P H (hullK F ζ hζ U R P K) := by
  refine Submodule.ext fun s => ?_
  change (squaredNorm F ζ hζ U R P H s.val =ᵐ[(muU F ζ hζ U R P).restrict K] 0) ↔
    (squaredNorm F ζ hζ U R P H s.val =ᵐ[
      (muU F ζ hζ U R P).restrict (hullK F ζ hζ U R P K)] 0)
  rw [restrict_hullK]

 def extToHull :
    H_K F ζ hζ U R P H K ≃ₗ[ℂ] H_K F ζ hζ U R P H (hullK F ζ hζ U R P K) :=
  @Submodule.quotEquivOfEq ℂ (BorelL2Sections F ζ hζ U R P H)
    inferInstance inferInstance inferInstance
    (nullOnK F ζ hζ U R P H K)
    (nullOnK F ζ hζ U R P H (hullK F ζ hζ U R P K)) (nullOnK_hullK F ζ hζ U R P H K)

 def normMap : H_K F ζ hζ U R P H K →ₗ[ℂ] L2Line F ζ hζ U R P H :=
  (zeroExtension F ζ hζ U R P H (hullK F ζ hζ U R P K)
      (measurableSet_hullK F ζ hζ U R P K)).comp
    (extToHull F ζ hζ U R P H K).toLinearMap

 theorem normMap_injective : Function.Injective (normMap F ζ hζ U R P H K) :=
  (zeroExtension_injective F ζ hζ U R P H (hullK F ζ hζ U R P K)
    (measurableSet_hullK F ζ hζ U R P K)).comp (extToHull F ζ hζ U R P H K).injective

instance instNormedAddCommGroupHK :
    NormedAddCommGroup (H_K F ζ hζ U R P H K) :=
  NormedAddCommGroup.induced _ _ (normMap F ζ hζ U R P H K).toAddMonoidHom
    (normMap_injective F ζ hζ U R P H K)

instance instNormedSpaceHK : NormedSpace ℂ (H_K F ζ hζ U R P H K) :=
  NormedSpace.induced ℂ _ _ (normMap F ζ hζ U R P H K)

instance instInnerProductSpaceHK : InnerProductSpace ℂ (H_K F ζ hζ U R P H K) :=
  InnerProductSpace.induced (normMap F ζ hζ U R P H K)

 abbrev instTopologicalSpaceHKLocal : TopologicalSpace (H_K F ζ hζ U R P H K) :=
  (inferInstance : NormedAddCommGroup (H_K F ζ hζ U R P H K)).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

attribute [local instance 5000] instTopologicalSpaceHKLocal

 abbrev instAddCommMonoidHKLocal : AddCommMonoid (H_K F ζ hζ U R P H K) :=
  (inferInstance : NormedAddCommGroup (H_K F ζ hζ U R P H K)).toSeminormedAddCommGroup.toAddCommMonoid

attribute [local instance 5000] instAddCommMonoidHKLocal

section RestrictedNorm
variable (hK : MeasurableSet K)

theorem norm_mkK_sq (s : BorelL2Sections F ζ hζ U R P H) :
    ‖mkK F ζ hζ U R P H K s‖ ^ 2 =
      (∫⁻ b in K, squaredNorm F ζ hζ U R P H s.val b ∂muU F ζ hζ U R P).toReal := by
  have hnorm : ‖mkK F ζ hζ U R P H K s‖ =
      ‖mk F ζ hζ U R P H (mask F ζ hζ U R P H (hullK F ζ hζ U R P K)
        (measurableSet_hullK F ζ hζ U R P K) s)‖ := by
    change ‖normMap F ζ hζ U R P H K (mkK F ζ hζ U R P H K s)‖ = _
    rw [normMap, LinearMap.comp_apply]
    change ‖zeroExtension F ζ hζ U R P H (hullK F ζ hζ U R P K)
        (measurableSet_hullK F ζ hζ U R P K)
        ((extToHull F ζ hζ U R P H K) (mkK F ζ hζ U R P H K s))‖ = _
    rw [show (extToHull F ζ hζ U R P H K) (mkK F ζ hζ U R P H K s) =
        mkK F ζ hζ U R P H (hullK F ζ hζ U R P K) s from by
      rw [extToHull, show (mkK F ζ hζ U R P H K) s = Submodule.Quotient.mk s from
        Submodule.mkQ_apply _ s, Submodule.quotEquivOfEq_mk]
      rfl]
    rw [zeroExtension_mkK]
  rw [hnorm, norm_sq]
  congr 1
  rw [normIntegral, squaredNorm_mask,
    lintegral_indicator (measurableSet_hullK F ζ hζ U R P K), restrict_hullK]

theorem zeroExtension_norm (u : H_K F ζ hζ U R P H K) :
    ‖zeroExtension F ζ hζ U R P H K hK u‖ = ‖u‖ := by
  obtain ⟨s, hs⟩ := Quotient.exists_rep u
  change mkK F ζ hζ U R P H K s = u at hs
  rw [← hs]
  have hZ : ‖zeroExtension F ζ hζ U R P H K hK (mkK F ζ hζ U R P H K s)‖ =
      ‖mk F ζ hζ U R P H (mask F ζ hζ U R P H K hK s)‖ := by
    rw [zeroExtension_mkK]
  have h2 : ‖mk F ζ hζ U R P H (mask F ζ hζ U R P H K hK s)‖ ^ 2 =
      ‖mkK F ζ hζ U R P H K s‖ ^ 2 := by
    rw [norm_sq, norm_mkK_sq]
    congr 1
    rw [normIntegral, squaredNorm_mask, lintegral_indicator hK]
  rw [hZ]
  calc ‖mk F ζ hζ U R P H (mask F ζ hζ U R P H K hK s)‖
      = Real.sqrt (‖mk F ζ hζ U R P H (mask F ζ hζ U R P H K hK s)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (‖mkK F ζ hζ U R P H K s‖ ^ 2) := by rw [h2]
    _ = ‖mkK F ζ hζ U R P H K s‖ := Real.sqrt_sq (norm_nonneg _)

theorem mkK_eq_iff (s t : BorelL2Sections F ζ hζ U R P H) :
    mkK F ζ hζ U R P H K s = mkK F ζ hζ U R P H K t ↔
      squaredNorm F ζ hζ U R P H (s.val - t.val) =ᵐ[
        (muU F ζ hζ U R P).restrict K] 0 := by
  change Submodule.Quotient.mk s = Submodule.Quotient.mk t ↔ _
  rw [Submodule.Quotient.eq]
  rfl

private theorem mkK_mask (hK : MeasurableSet K) (s : BorelL2Sections F ζ hζ U R P H) :
    mkK F ζ hζ U R P H K (mask F ζ hζ U R P H K hK s) = mkK F ζ hζ U R P H K s := by
  rw [mkK_eq_iff]
  change ∀ᵐ b ∂(muU F ζ hζ U R P).restrict K,
    squaredNorm F ζ hζ U R P H ((mask F ζ hζ U R P H K hK s).val - s.val) b = 0
  rw [ae_restrict_iff' hK]
  refine Filter.Eventually.of_forall fun b => ?_
  rw [show b = (H.atlas U).components ((H.atlas U).components.symm b) from
    (Homeomorph.apply_symm_apply (H.atlas U).components b).symm]
  obtain ⟨i, q⟩ := (H.atlas U).components.symm b
  refine Quotient.inductionOn q (fun x => ?_)
  intro hb
  simp only [squaredNorm, sectionNorm]
  rw [Homeomorph.symm_apply_apply]
  simp only [componentNorm, Quotient.lift_mk]
  rw [show (((mask F ζ hζ U R P H K hK s).val - s.val) i).val x =
      ((mask F ζ hζ U R P H K hK s).val i).val x - (s.val i).val x from rfl,
    mask_val_apply, Set.indicator_of_mem hb]
  simp

 theorem lineRestrictionLin_norm_le (u : L2Line F ζ hζ U R P H) :
    ‖lineRestrictionLin F ζ hζ U R P H K u‖ ≤ ‖u‖ := by
  obtain ⟨s, hs⟩ := Quotient.exists_rep u
  change mk F ζ hζ U R P H s = u at hs
  rw [← hs, lineRestrictionLin_mk]
  have h2 : ‖mkK F ζ hζ U R P H K s‖ ^ 2 ≤ ‖mk F ζ hζ U R P H s‖ ^ 2 := by
    rw [norm_mkK_sq, norm_sq]
    refine ENNReal.toReal_mono (ne_of_lt s.property.2) ?_
    rw [normIntegral]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  calc ‖mkK F ζ hζ U R P H K s‖
      = Real.sqrt (‖mkK F ζ hζ U R P H K s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖mk F ζ hζ U R P H s‖ ^ 2) := Real.sqrt_le_sqrt h2
    _ = ‖mk F ζ hζ U R P H s‖ := Real.sqrt_sq (norm_nonneg _)

def lineRestriction (hK : MeasurableSet K) : L2Line F ζ hζ U R P H →L[ℂ] H_K F ζ hζ U R P H K :=
  (lineRestrictionLin F ζ hζ U R P H K).mkContinuous 1 fun u => by
    rw [one_mul]
    exact lineRestrictionLin_norm_le F ζ hζ U R P H K u

theorem lineRestriction_mk (s : BorelL2Sections F ζ hζ U R P H) :
    lineRestriction F ζ hζ U R P H K hK (mk F ζ hζ U R P H s) =
      mkK F ζ hζ U R P H K s := by
  rw [lineRestriction, LinearMap.mkContinuous_apply]
  exact lineRestrictionLin_mk F ζ hζ U R P H K s

def res_K : H_U F ζ hζ U R →L[ℂ] H_K F ζ hζ U R P H K where
  toFun u := lineRestriction F ζ hζ U R P H K hK
    (sectorLineIsometry F ζ hζ U R P H u)
  map_add' := by
    intro u v
    rw [map_add, map_add]
  map_smul' := by
    intro c u
    simp only [map_smul, RingHom.id_apply]
  cont := by
    have hcont : Continuous fun u : H_U F ζ hζ U R =>
        lineRestriction F ζ hζ U R P H K hK
          (sectorLineIsometry F ζ hζ U R P H u) :=
      (lineRestriction F ζ hζ U R P H K hK).cont.comp
        (sectorLineIsometry F ζ hζ U R P H).continuous
    exact hcont

theorem norm_res_K_le (u : H_U F ζ hζ U R) :
    ‖res_K F ζ hζ U R P H K hK u‖ ≤ ‖u‖ := by
  obtain ⟨s, hs⟩ := @Submodule.Quotient.mk_surjective ℂ
    (BorelL2Sections F ζ hζ U R P H) inferInstance inferInstance inferInstance
    (nullSections F ζ hζ U R P H) (sectorLineIsometry F ζ hζ U R P H u)
  change mk F ζ hζ U R P H s = sectorLineIsometry F ζ hζ U R P H u at hs
  change ‖lineRestriction F ζ hζ U R P H K hK
    (sectorLineIsometry F ζ hζ U R P H u)‖ ≤ ‖u‖
  rw [← hs, lineRestriction_mk, ← (sectorLineIsometry F ζ hζ U R P H).norm_map u, ← hs]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_mkK_sq, norm_sq]
  exact ENNReal.toReal_mono (ne_of_lt s.property.2)
    (lintegral_mono' Measure.restrict_le_self le_rfl)

private theorem mkK_mask_hullK (hK : MeasurableSet K) (s : BorelL2Sections F ζ hζ U R P H) :
    mkK F ζ hζ U R P H K (mask F ζ hζ U R P H (hullK F ζ hζ U R P K)
      (measurableSet_hullK F ζ hζ U R P K) s) = mkK F ζ hζ U R P H K s := by
  rw [mkK_eq_iff]
  change ∀ᵐ b ∂(muU F ζ hζ U R P).restrict K,
    squaredNorm F ζ hζ U R P H ((mask F ζ hζ U R P H (hullK F ζ hζ U R P K)
      (measurableSet_hullK F ζ hζ U R P K) s).val - s.val) b = 0
  rw [ae_restrict_iff' hK]
  refine Filter.Eventually.of_forall fun b => ?_
  rw [show b = (H.atlas U).components ((H.atlas U).components.symm b) from
    (Homeomorph.apply_symm_apply (H.atlas U).components b).symm]
  obtain ⟨i, q⟩ := (H.atlas U).components.symm b
  refine Quotient.inductionOn q (fun x => ?_)
  intro hb
  simp only [squaredNorm, sectionNorm]
  rw [Homeomorph.symm_apply_apply]
  simp only [componentNorm, Quotient.lift_mk]
  rw [show (((mask F ζ hζ U R P H (hullK F ζ hζ U R P K)
        (measurableSet_hullK F ζ hζ U R P K) s).val - s.val) i).val x =
      ((mask F ζ hζ U R P H (hullK F ζ hζ U R P K)
        (measurableSet_hullK F ζ hζ U R P K) s).val i).val x - (s.val i).val x from rfl,
    mask_val_apply,
    Set.indicator_of_mem (show (H.atlas U).components ⟨i, Quotient.mk _ x⟩ ∈
      hullK F ζ hζ U R P K from subset_toMeasurable (muU F ζ hζ U R P) K hb)]
  simp

 theorem normMap_norm (x : H_K F ζ hζ U R P H K) :
    ‖normMap F ζ hζ U R P H K x‖ = ‖x‖ := rfl

private theorem normMap_isometry : Isometry (normMap F ζ hζ U R P H K) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [dist_eq_norm, ← map_sub, normMap_norm]

 def normMapCLM : H_K F ζ hζ U R P H K →L[ℂ] L2Line F ζ hζ U R P H :=
  (normMap F ζ hζ U R P H K).mkContinuous 1 fun x => by
    rw [one_mul]
    exact le_of_eq (normMap_norm F ζ hζ U R P H K x)

private theorem normMapCLM_apply (x : H_K F ζ hζ U R P H K) :
    normMapCLM F ζ hζ U R P H K x = normMap F ζ hζ U R P H K x := rfl

private theorem lineRestriction_normMap (hK : MeasurableSet K)
    (x : H_K F ζ hζ U R P H K) :
    lineRestriction F ζ hζ U R P H K hK (normMapCLM F ζ hζ U R P H K x) = x := by
  obtain ⟨s, hs⟩ := Quotient.exists_rep x
  change mkK F ζ hζ U R P H K s = x at hs
  rw [← hs, normMapCLM_apply]
  show lineRestriction F ζ hζ U R P H K hK
    (zeroExtension F ζ hζ U R P H (hullK F ζ hζ U R P K)
      (measurableSet_hullK F ζ hζ U R P K)
      ((extToHull F ζ hζ U R P H K) (mkK F ζ hζ U R P H K s))) = mkK F ζ hζ U R P H K s
  rw [show (extToHull F ζ hζ U R P H K) (mkK F ζ hζ U R P H K s) =
      mkK F ζ hζ U R P H (hullK F ζ hζ U R P K) s from by
      rw [extToHull, show (mkK F ζ hζ U R P H K) s = Submodule.Quotient.mk s from
        Submodule.mkQ_apply _ s, Submodule.quotEquivOfEq_mk]
      rfl,
    zeroExtension_mkK, lineRestriction_mk]
  exact mkK_mask_hullK F ζ hζ U R P H K hK s

theorem restricted_complete : CompleteSpace (H_K F ζ hζ U R P H K) := by
  have hh : MeasurableSet (hullK F ζ hζ U R P K) := measurableSet_hullK F ζ hζ U R P K
  let Z : H_K F ζ hζ U R P H (hullK F ζ hζ U R P K) →L[ℂ] L2Line F ζ hζ U R P H :=
    (zeroExtension F ζ hζ U R P H (hullK F ζ hζ U R P K) hh).mkContinuous 1 fun y => by
      rw [one_mul]
      exact le_of_eq (zeroExtension_norm F ζ hζ U R P H (hullK F ζ hζ U R P K) hh y)
  let L : L2Line F ζ hζ U R P H →L[ℂ] H_K F ζ hζ U R P H (hullK F ζ hζ U R P K) :=
    lineRestriction F ζ hζ U R P H (hullK F ζ hζ U R P K) hh
  have hLZ : ∀ y, L (Z y) = y := by
    intro y
    obtain ⟨s, hs⟩ := Quotient.exists_rep y
    change mkK F ζ hζ U R P H (hullK F ζ hζ U R P K) s = y at hs
    rw [← hs]
    show lineRestriction F ζ hζ U R P H (hullK F ζ hζ U R P K) hh
      (zeroExtension F ζ hζ U R P H (hullK F ζ hζ U R P K) hh
        (mkK F ζ hζ U R P H (hullK F ζ hζ U R P K) s)) =
      mkK F ζ hζ U R P H (hullK F ζ hζ U R P K) s
    rw [zeroExtension_mkK, lineRestriction_mk, mkK_mask]
  let Q : L2Line F ζ hζ U R P H →L[ℂ] L2Line F ζ hζ U R P H := Z.comp L
  have hQ : ∀ x, Q (Q x) = Q x := by
    intro x
    show Z (L (Z (L x))) = Z (L x)
    rw [hLZ]
  have hrange : Set.range Q = {x : L2Line F ζ hζ U R P H | (1 - Q) x = 0} := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      show (1 - Q) (Q y) = 0
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hQ, sub_self]
    · intro hx
      change (1 - Q) x = 0 at hx
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at hx
      exact ⟨x, (sub_eq_zero.mp hx).symm⟩
  have hclosedZ : IsClosed (Set.range Z) := by
    have hrangeZ : Set.range Z = Set.range Q := by
      ext x; constructor
      · rintro ⟨y, rfl⟩
        exact ⟨Z y, by show Z (L (Z y)) = Z y; rw [hLZ]⟩
      · rintro ⟨y, rfl⟩
        exact ⟨L y, rfl⟩
    rw [hrangeZ, hrange]
    exact ContinuousLinearMap.isClosed_ker (1 - Q)
  have hclosed : IsClosed (Set.range (normMap F ζ hζ U R P H K)) := by
    have hrangeN : Set.range (normMap F ζ hζ U R P H K) = Set.range Z := by
      ext x; constructor
      · rintro ⟨y, rfl⟩
        exact ⟨(extToHull F ζ hζ U R P H K) y, by
          show Z ((extToHull F ζ hζ U R P H K) y) = normMap F ζ hζ U R P H K y
          rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨(extToHull F ζ hζ U R P H K).symm y, by
          show normMap F ζ hζ U R P H K ((extToHull F ζ hζ U R P H K).symm y) = Z y
          rw [show normMap F ζ hζ U R P H K ((extToHull F ζ hζ U R P H K).symm y) =
            Z ((extToHull F ζ hζ U R P H K) ((extToHull F ζ hζ U R P H K).symm y)) from rfl,
            LinearEquiv.apply_symm_apply]⟩
    rw [hrangeN]
    exact hclosedZ
  rw [completeSpace_iff_isComplete_range (normMap_isometry F ζ hζ U R P H K).isUniformInducing]
  exact hclosed.isComplete

end RestrictedNorm

abbrev Chart := KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U)

def actualWeight (C : Chart F ζ hζ U R P H) (x : KPCoreChartLocalizers.E C.n) : ℝ :=
  ((H.disintegration U).componentWeight C.component).toReal * C.weight x

variable (hK : IsCompact K)

structure Localizers (hK : IsCompact K) where
  count : ℕ
  empty_case : K = ∅ → count = 0
  chart : Fin count → Chart F ζ hζ U R P H
  open_image : ∀ i, IsOpen ((chart i).O F ζ hζ H.totallyComplex U)
  quotient_chart : ∀ i, Quotient ((chart i).relation F ζ hζ H.totallyComplex U) ≃ₜ
    ((chart i).O F ζ hζ H.totallyComplex U)
  quotient_chart_formula : ∀ i (x : Metric.ball (0 : KPCoreChartLocalizers.E (chart i).n)
      (chart i).radius),
    (quotient_chart i (Quotient.mk _ x)).val =
      (chart i).toBase F ζ hζ H.totallyComplex U x.val
  orbit_relation : ∀ i (x y : Metric.ball (0 : KPCoreChartLocalizers.E (chart i).n)
      (chart i).radius),
    ((chart i).relation F ζ hζ H.totallyComplex U).r x y ↔
      ∃ g : (chart i).G F ζ hζ H.totallyComplex U, (chart i).orthogonal g x.val = y.val

  line_orbit_relation : ∀ i
      (x y : Metric.ball (0 : KPCoreChartLocalizers.E (chart i).n) (chart i).radius)
      (a b : KPCuspGenuineMonodromy.scalarFiber F ζ hζ U),
    ((chart i).lineRelation F ζ hζ H.totallyComplex U).r (x,a) (y,b) ↔
      ∃ g : (chart i).G F ζ hζ H.totallyComplex U,
        (chart i).orthogonal g x.val = y.val ∧
        (b : ℂ) = ((chart i).rho F ζ hζ H.totallyComplex U g : ℂ) * (a : ℂ)
  line_chart_surjective : ∀ i
      (l : KPCoreChartLocalizers.Line F ζ hζ H.totallyComplex U (H.atlas U)),
    KPCoreChartLocalizers.lineBase F ζ hζ H.totallyComplex U (H.atlas U) l ∈
      (chart i).O F ζ hζ H.totallyComplex U →
      ∃ (x : Metric.ball (0 : KPCoreChartLocalizers.E (chart i).n) (chart i).radius)
        (a : KPCuspGenuineMonodromy.scalarFiber F ζ hζ U),
        (chart i).toLine F ζ hζ H.totallyComplex U x.val a = l
  invariant_ball : ∀ i (g : (chart i).G F ζ hζ H.totallyComplex U),
    (chart i).orthogonal g '' Metric.ball 0 (chart i).radius = Metric.ball 0 (chart i).radius
  unitary_character : ∀ i (g : (chart i).G F ζ hζ H.totallyComplex U),
    ‖((chart i).rho F ζ hζ H.totallyComplex U g : ℂ)‖ = 1

  chart_measure : ∀ i, Measure.map ((chart i).toBase F ζ hζ H.totallyComplex U)
    ((Fintype.card ((chart i).G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
      (volume.restrict (Metric.ball 0 (chart i).radius)).withDensity
        (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H (chart i) x))) =
    (muU F ζ hζ U R P).restrict ((chart i).O F ζ hζ H.totallyComplex U)
  lower : Fin count → ℝ
  upper : Fin count → ℝ
  positive_lower : ∀ i, 0 < lower i

  density_bounds : ∀ i x, x ∈ closure (Metric.ball (0 : KPCoreChartLocalizers.E
      (chart i).n) (chart i).radius) →
    lower i ≤ actualWeight F ζ hζ U R P H (chart i) x ∧
      actualWeight F ζ hζ U R P H (chart i) x ≤ upper i
  phi : Fin count → X_U F ζ hζ U → ℝ
  nonnegative_phi : ∀ i x, 0 ≤ phi i x
  compact_phi : ∀ i, HasCompactSupport (phi i)
  support_phi : ∀ i, tsupport (phi i) ⊆ (chart i).O F ζ hζ H.totallyComplex U
  smooth_phi : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z =>
    phi i (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative j)
      (KPCuspSiegel.projection F _ z)))
  neighborhood : Set (X_U F ζ hζ U)
  open_neighborhood : IsOpen neighborhood
  covers_compact : K ⊆ neighborhood
  partition : ∀ x ∈ neighborhood, ∑ i, phi i x = 1
  cutoff : ∀ i, KPCoreChartLocalizers.E (chart i).n → ℝ
  cutoff_formula : ∀ i, cutoff i = (Metric.ball 0 (chart i).radius).indicator
    (fun x => phi i ((chart i).toBase F ζ hζ H.totallyComplex U x))
  smooth_cutoff : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (cutoff i)
  compact_cutoff : ∀ i, HasCompactSupport (cutoff i)
  support_cutoff : ∀ i, tsupport (cutoff i) ⊆ Metric.ball 0 (chart i).radius
  invariant_cutoff : ∀ i (g : (chart i).G F ζ hζ H.totallyComplex U) x,
    cutoff i ((chart i).orthogonal g x) = cutoff i x
  derivativeBound : Fin count → ℕ → ℝ
  nonnegative_derivativeBound : ∀ i k, 0 ≤ derivativeBound i k
  derivative_bounds : ∀ i k x, x ∈ tsupport (cutoff i) →
    ‖iteratedFDeriv ℝ k (cutoff i) x‖ ≤ derivativeBound i k
  ellipticity : Fin count → ℝ
  metricUpper : Fin count → ℝ
  positive_ellipticity : ∀ i, 0 < ellipticity i

  metric_bounds : ∀ i x, x ∈ tsupport (cutoff i) → ∀ ξ : KPCoreChartLocalizers.E (chart i).n,
    ellipticity i * ‖ξ‖ ^ 2 ≤
      ∑ j, ∑ k, (chart i).energyMatrix F ζ hζ H.totallyComplex U x j k * ξ j * ξ k ∧
    (∑ j, ∑ k, (chart i).energyMatrix F ζ hζ H.totallyComplex U x j k * ξ j * ξ k) ≤
      metricUpper i * ‖ξ‖ ^ 2
  T : ∀ i, H_U F ζ hζ U R →L[ℂ]
    Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube (chart i).n (chart i).a))

  T_formula : ∀ i (u : H_U F ζ hζ U R) (s : BorelL2Sections F ζ hζ U R P H),
    sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s →
    T i u =ᵐ[volume.restrict (KPCoreChartLocalizers.cube (chart i).n (chart i).a)]
      (fun x => (cutoff i x : ℂ) * (s.val (chart i).component).val ((chart i).coordinates x))
  Rmap : ∀ i, Lp ℂ 2
    (volume.restrict (KPCoreChartLocalizers.cube (chart i).n (chart i).a)) →L[ℂ]
      H_K F ζ hζ U R P H K

  R_formula : ∀ i f, ∃ t : BorelL2Sections F ζ hζ U R P H,
    Rmap i f = mkK F ζ hζ U R P H K t ∧
    (∀ᵐ x ∂volume.restrict (Metric.ball 0 (chart i).radius),
      (chart i).toBase F ζ hζ H.totallyComplex U x ∈ K →
      (t.val (chart i).component).val ((chart i).coordinates x) =
        ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
          ((chart i).average F ζ hζ H.totallyComplex U f x) : ℂ)) ∧
    (∀ᵐ b ∂(muU F ζ hζ U R P).restrict K,
      b ∉ (chart i).O F ζ hζ H.totallyComplex U → squaredNorm F ζ hζ U R P H t.val b = 0)
  reconstruction : res_K F ζ hζ U R P H K hK.measurableSet =
    ∑ i, (Rmap i).comp (T i)
  smooth_test_image : ∀ i (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H),
    ∃ g : KPCoreChartLocalizers.E (chart i).n → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ interior (KPCoreChartLocalizers.cube (chart i).n (chart i).a) ∧
      T i (KPContActualSectorTestEmbeddings.iota f) =ᵐ[
        volume.restrict (KPCoreChartLocalizers.cube (chart i).n (chart i).a)] g

end DedekindZetaZeroFree.KPContActualFixedHaarCoreLocalizers

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.HaarLocalizers.NormalBallMeasure
section






noncomputable section
open scoped Classical NumberField ENNReal Pointwise
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPFixedHaarLocalizersBodies

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem actual_chart_measure
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U)) :
    Measure.map (C.toBase F ζ hζ H.totallyComplex U)
      ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 C.radius)).withDensity
          (fun x => ENNReal.ofReal
            (((H.disintegration U).componentWeight C.component).toReal * C.weight x))) =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
        (C.O F ζ hζ H.totallyComplex U) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by
    change Countable (Fin 2 → Fin 2 → F); infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) :=
    Function.Surjective.countable Matrix.ProjGenLinGroup.mk_surjective
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative C.component)
  let μ := KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  let π := KPCuspSiegel.projection F Γ
  let j := KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component)
  let S := C.coordinates '' Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius
  let T := MulAction.stabilizer Γ C.center
  letI : Fintype T := C.finite_stabilizer
  letI : MeasurableConstSMul Γ (KPFiniteCuspAtlas.SymmetricSpace F) :=
    ⟨fun g => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val).measurable⟩
  letI : SMulInvariantMeasure Γ (KPFiniteCuspAtlas.SymmetricSpace F) μ := by
    constructor; intro g s hs
    have hp := KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val
    change (KPArch.hyperbolicVolume _) ((fun z => g.val • z) ⁻¹' s) = _
    rw [← Measure.map_apply hp.measurable hs, hp.map_eq]
  have hball : Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius ⊆ C.extendedDomain :=
    subset_closure.trans C.closed_ball_in_extension
  have hS : IsOpen S := by
    have hi : IsOpen ((Subtype.val : C.extendedDomain → KPCoreChartLocalizers.E C.n) ⁻¹'
        Metric.ball 0 C.radius) := Metric.isOpen_ball.preimage continuous_subtype_val
    have hh := (KPCoreChartLocalizers.Chart.coordinates_open_embedding F ζ hζ H.totallyComplex U C).isOpenMap _ hi
    have heq : (Set.restrict C.extendedDomain C.coordinates) ''
        ((Subtype.val : C.extendedDomain → KPCoreChartLocalizers.E C.n) ⁻¹' Metric.ball 0 C.radius) = S := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩; exact ⟨x.val,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hball hx⟩,hx,rfl⟩
    rwa [heq] at hh
  have hinv (g : T) : (g.val : Γ) • S = S := by
    change (fun z => g.val.val • z) '' S = S
    have heq : (fun z => g.val.val • z) '' S =
        C.coordinates '' (C.orthogonal g '' Metric.ball 0 C.radius) := by
      ext z
      constructor
      · rintro ⟨_, ⟨x,hx,rfl⟩,rfl⟩
        exact ⟨C.orthogonal g x, ⟨x,hx,rfl⟩, C.equivariance g x (hball hx)⟩
      · rintro ⟨_, ⟨x,hx,rfl⟩,rfl⟩
        exact ⟨C.coordinates x, ⟨x,hx,rfl⟩, (C.equivariance g x (hball hx)).symm⟩
    rw [heq]
    congr 1
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
    · intro hx
      refine ⟨(C.orthogonal g).symm x, ?_, (C.orthogonal g).apply_symm_apply x⟩
      simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  have hsep (g : Γ) (z : KPFiniteCuspAtlas.SymmetricSpace F) (hz : z ∈ S)
      (hgz : g • z ∈ S) : g ∈ T := by
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨y,hy,heq⟩ := hgz
    exact C.separated g x y (hball hx) (hball hy) heq.symm
  have hlocal := CoreChartLocalizers.CutoffConstruction.finite_isotropy_quotient_measure
    μ T ((H.atlas U).cuspAtlas C.component).fundamentalDomain S
    ((H.atlas U).cuspAtlas C.component).measurable_fundamentalDomain hS.measurableSet
    ((H.atlas U).cuspAtlas C.component).isFundamentalDomain hinv hsep
  have hj : Topology.IsOpenEmbedding j := by
    have he : j = (H.atlas U).components ∘ Sigma.mk C.component := by
      funext z; exact ((H.atlas U).components_formula C.component z).symm
    rw [he]
    exact (H.atlas U).components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
  letI : OpensMeasurableSpace (KPCuspSiegel.OrbitQuotient F Γ) := ⟨by
    exact MeasurableSpace.generateFrom_le (fun s hs =>
      measurableSet_quotient.mpr ((hs.preimage (show Continuous π from continuous_quotient_mk')).measurableSet))⟩
  letI : BorelSpace (KPFiniteCuspAtlas.rawXU F ζ hζ U) := ⟨rfl⟩
  have hjm : Measurable j := hj.continuous.measurable
  have hπm : Measurable π := measurable_quotient_mk''
  let ν := (volume.restrict (Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius)).withDensity
    (fun x => ENNReal.ofReal (C.weight x))
  have hcoord : AEMeasurable C.coordinates ν :=
    ((C.smooth_coordinates.continuousOn.mono hball).aemeasurable Metric.isOpen_ball.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hb : C.toBase F ζ hζ H.totallyComplex U = j ∘ π ∘ C.coordinates := rfl
  have hbm : AEMeasurable (C.toBase F ζ hζ H.totallyComplex U) ν := by
    rw [hb]
    exact (hjm.comp hπm).comp_aemeasurable hcoord
  change Measure.map π ((Fintype.card T : ℝ≥0∞)⁻¹ • μ.restrict S) =
    (KPFiniteCuspAtlas.quotientVolume F Γ
      ((H.atlas U).cuspAtlas C.component).fundamentalDomain).restrict (π '' S) at hlocal
  have hm : Measure.map (C.toBase F ζ hζ H.totallyComplex U)
      ((Fintype.card T : ℝ≥0∞)⁻¹ • ν) =
      Measure.map j ((KPFiniteCuspAtlas.quotientVolume F Γ
        ((H.atlas U).cuspAtlas C.component).fundamentalDomain).restrict (π '' S)) := by
    rw [Measure.map_smul _ hbm, hb, ← Function.comp_assoc,
      ← AEMeasurable.map_map_of_aemeasurable (hjm.comp hπm).aemeasurable hcoord,
      C.coordinate_volume,
      ← Measure.map_map hjm hπm,
      ← Measure.map_smul _ hjm.aemeasurable,
      ← Measure.map_smul _ hπm.aemeasurable, hlocal]
  have hO : C.O F ζ hζ H.totallyComplex U = j '' (π '' S) := by
    simp only [KPCoreChartLocalizers.Chart.O, hb, S, Set.image_image, Function.comp_assoc]
    rfl
  have hpre : j ⁻¹' C.O F ζ hζ H.totallyComplex U = π '' S := by
    rw [hO, Set.preimage_image_eq _ hj.injective]
  have ho := C.open_image F ζ hζ H.totallyComplex U
  have hsub : C.O F ζ hζ H.totallyComplex U ⊆ Set.range j := by
    rw [hO]; exact Set.image_subset_range _ _
  have hweight : (fun x => ENNReal.ofReal
      (((H.disintegration U).componentWeight C.component).toReal * C.weight x)) =
      (H.disintegration U).componentWeight C.component • (fun x => ENNReal.ofReal (C.weight x)) := by
    funext x
    rw [ENNReal.ofReal_mul (ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal (ne_of_lt ((H.disintegration U).finite_componentWeight C.component))]
    rfl
  rw [hweight, withDensity_smul' _ _ (ne_of_lt ((H.disintegration U).finite_componentWeight C.component)),
    smul_comm]
  rw [Measure.map_smul _ (hbm.smul_measure _), hm]
  rw [← hpre, ← Measure.restrict_map hjm ho.measurableSet, ← Measure.restrict_smul,
    ← (H.disintegration U).component_measure C.component,
    Measure.restrict_restrict_of_subset hsub]

end DedekindZetaZeroFree.KPFixedHaarLocalizersBodies

namespace DedekindZetaZeroFree.KPFixedHaarNormalBallMaps

open KPContActualFixedHaarCoreLocalizers

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem actual_chart_measure (C : Chart F ζ hζ U R P H) :
    Measure.map (C.toBase F ζ hζ H.totallyComplex U)
      ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 C.radius)).withDensity
          (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x))) =
      (muU F ζ hζ U R P).restrict (C.O F ζ hζ H.totallyComplex U) := by
  simpa only [actualWeight, muU] using
    KPFixedHaarLocalizersBodies.actual_chart_measure F ζ hζ U R P H C

end DedekindZetaZeroFree.KPFixedHaarNormalBallMaps

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.HaarLocalizers.NormalBallPullback
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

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

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

private theorem sectionNorm_nonnegative (s : Sections F ζ hζ U R P H) (b : X_U F ζ hζ U) :
    0 ≤ sectionNorm F ζ hζ U R P H s b := by
  let p := (H.atlas U).components.symm b
  obtain ⟨x, hx⟩ := Quotient.mk_surjective p.2
  have he : (H.atlas U).components ⟨p.1, Quotient.mk _ x⟩ = b := by
    rw [hx]; exact (H.atlas U).components.apply_symm_apply b
  rw [← he, sectionNorm_component]
  exact norm_nonneg _

private theorem sectionNorm_memLp (s : BorelL2Sections F ζ hζ U R P H) :
    MemLp (sectionNorm F ζ hζ U R P H s.val) 2 (muU F ζ hζ U R P) ∧
    (eLpNorm (sectionNorm F ζ hζ U R P H s.val) 2 (muU F ζ hζ U R P)).toReal =
      ‖mk F ζ hζ U R P H s‖ := by
  have hm : Measurable (sectionNorm F ζ hζ U R P H s.val) := by
    have he : sectionNorm F ζ hζ U R P H s.val = fun b =>
        Real.sqrt ((squaredNorm F ζ hζ U R P H s.val b).toReal) := by
      funext b
      rw [squaredNorm, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq
        (sectionNorm_nonnegative F ζ hζ U R P H s.val b)]
    rw [he]
    exact (squaredNorm_measurable F ζ hζ U R P H s.val s.property.1).ennreal_toReal.sqrt
  have hq := (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable
  have he : (sectionNorm F ζ hζ U R P H s.val) ∘
      KPContSectorCoveredQuotientVocabulary.q F ζ hζ U =
      fun v => ‖(scalarRepresentative F ζ hζ U R P H s.val).val v‖ := by
    funext v
    have hh := sectionNorm_pullback F ζ hζ U R P H
      (scalarRepresentative F ζ hζ U R P H s.val) v
    rw [scalarRepresentative_eq_symm, (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply] at hh
    exact hh
  have hmmap : AEStronglyMeasurable (sectionNorm F ζ hζ U R P H s.val)
      (Measure.map (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U)
        (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U)) := hm.aestronglyMeasurable
  rw [KPContSectorFixedPushforwardSupport.map_q_coveredMeasure F ζ hζ R P U] at hmmap
  have hi := (representative_memLp F ζ hζ U R P H s).norm
  have hp : MemLp (sectionNorm F ζ hζ U R P H s.val) 2 (muU F ζ hζ U R P) := by
    change MemLp _ 2 (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U)
    rw [← KPContSectorFixedPushforwardSupport.map_q_coveredMeasure F ζ hζ R P U]
    apply (memLp_map_measure_iff hm.aestronglyMeasurable hq.aemeasurable).mpr
    rw [he]
    exact hi
  refine ⟨hp, ?_⟩
  have hh := eLpNorm_map_measure (p := 2)
    (μ := KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) hm.aestronglyMeasurable hq.aemeasurable
  rw [KPContSectorFixedPushforwardSupport.map_q_coveredMeasure F ζ hζ R P U, he,
    eLpNorm_norm _ (representative_memLp F ζ hζ U R P H s).aestronglyMeasurable] at hh
  change (eLpNorm _ 2 (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U)).toReal = _
  rw [hh]
  change _ = ‖(representative_memLp F ζ hζ U R P H s).toLp _‖
  rw [Lp.norm_def, eLpNorm_congr_ae (representative_memLp F ζ hζ U R P H s).coeFn_toLp]

private theorem actual_lower (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U)) :
    0 < ((H.disintegration U).componentWeight C.component).toReal * C.lower ∧
    ∀ x ∈ closure (Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius),
      ((H.disintegration U).componentWeight C.component).toReal * C.lower ≤ actualWeight F ζ hζ U R P H C x := by
  have hw := ENNReal.toReal_pos (ne_of_gt ((H.disintegration U).positive_componentWeight C.component))
    (ne_of_lt ((H.disintegration U).finite_componentWeight C.component))
  refine ⟨mul_pos hw C.positive_lower, ?_⟩
  intro x hx
  exact mul_le_mul_of_nonneg_left (C.finite_bounds x hx).1 hw.le

private theorem chart_volume_le (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U)) :
    volume.restrict (Metric.ball 0 C.radius) ≤
      ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞) *
        (ENNReal.ofReal (((H.disintegration U).componentWeight C.component).toReal * C.lower))⁻¹) •
      ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 C.radius)).withDensity
          (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x))) := by
  have hl := ne_of_gt (ENNReal.ofReal_pos.mpr (actual_lower F ζ hζ U R P H C).1)
  have hh : ENNReal.ofReal (((H.disintegration U).componentWeight C.component).toReal * C.lower) •
      volume.restrict (Metric.ball 0 C.radius) ≤
      (volume.restrict (Metric.ball 0 C.radius)).withDensity
        (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x)) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal ((actual_lower F ζ hζ U R P H C).2 x (subset_closure hx))
  have hh' := smul_le_smul_left
    ((ENNReal.ofReal (((H.disintegration U).componentWeight C.component).toReal * C.lower))⁻¹) hh
  rw [smul_smul, ENNReal.inv_mul_cancel hl ENNReal.ofReal_ne_top, one_smul] at hh'
  rw [smul_smul, mul_right_comm, ENNReal.mul_inv_cancel
    (by simp : (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞) ≠ 0) (by simp), one_mul]
  exact hh'

private theorem chart_base_measurable (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U)) :
    AEMeasurable (C.toBase F ζ hζ H.totallyComplex U) (volume.restrict (Metric.ball 0 C.radius)) := by
  letI : BorelSpace (X_U F ζ hζ U) := ⟨rfl⟩
  have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative C.component)) := by
    have hh := (H.atlas U).components.continuous.comp (continuous_sigmaMk (i := C.component))
    simpa only [Function.comp_def, (H.atlas U).components_formula] using hh
  have hp : Continuous (KPCuspSiegel.projection F
    (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative C.component))) := continuous_quotient_mk'
  exact ((hc.comp hp).comp_continuousOn (C.smooth_coordinates.continuousOn.mono
    (subset_closure.trans C.closed_ball_in_extension))).aemeasurable Metric.isOpen_ball.measurableSet

private theorem coefficient_norm (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (s : Sections F ζ hζ U R P H) (x : KPCoreChartLocalizers.E C.n) :
    sectionNorm F ζ hζ U R P H s (C.toBase F ζ hζ H.totallyComplex U x) =
      ‖(s C.component).val (C.coordinates x)‖ := by
  rw [KPCoreChartLocalizers.Chart.toBase, ← (H.atlas U).components_formula]
  exact sectionNorm_component F ζ hζ U R P H s C.component (C.coordinates x)

section Pullback
variable (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
variable (hchart : Measure.map (C.toBase F ζ hζ H.totallyComplex U)
    ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
      (volume.restrict (Metric.ball 0 C.radius)).withDensity
        (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x))) =
  (muU F ζ hζ U R P).restrict (C.O F ζ hζ H.totallyComplex U))

 def chartConstant : ℝ≥0∞ :=
  (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞) *
    (ENNReal.ofReal (((H.disintegration U).componentWeight C.component).toReal * C.lower))⁻¹

private theorem chartConstant_finite : chartConstant F ζ hζ U R P H C ≠ ⊤ :=
  ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr
    (ne_of_gt (ENNReal.ofReal_pos.mpr (actual_lower F ζ hζ U R P H C).1)))

 def chartMeasure : Measure (KPCoreChartLocalizers.E C.n) :=
  (Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
    (volume.restrict (Metric.ball 0 C.radius)).withDensity
      (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x))

 def chartCoefficient (s : BorelL2Sections F ζ hζ U R P H)
    (x : KPCoreChartLocalizers.E C.n) : ℂ := (s.val C.component).val (C.coordinates x)

private theorem chartCoefficient_measurable (s : BorelL2Sections F ζ hζ U R P H) :
    AEStronglyMeasurable (chartCoefficient F ζ hζ U R P H C s)
      (volume.restrict (Metric.ball 0 C.radius)) := by
  have hc : AEMeasurable C.coordinates (volume.restrict (Metric.ball 0 C.radius)) :=
    (C.smooth_coordinates.continuousOn.mono
      (subset_closure.trans C.closed_ball_in_extension)).aemeasurable Metric.isOpen_ball.measurableSet
  exact ((s.property.1 C.component).comp_aemeasurable hc).aestronglyMeasurable

include hchart in
private theorem chartCoefficient_memLp_bound (s : BorelL2Sections F ζ hζ U R P H) :
    MemLp (chartCoefficient F ζ hζ U R P H C s) 2 (volume.restrict (Metric.ball 0 C.radius)) ∧
    eLpNorm (chartCoefficient F ζ hζ U R P H C s) 2 (volume.restrict (Metric.ball 0 C.radius)) ≤
      (chartConstant F ζ hζ U R P H C) ^ (1/2 : ℝ) *
        eLpNorm (sectionNorm F ζ hζ U R P H s.val) 2 (muU F ζ hζ U R P) := by
  let ν := chartMeasure F ζ hζ U R P H C
  have hb : AEMeasurable (C.toBase F ζ hζ H.totallyComplex U) ν :=
    ((chart_base_measurable F ζ hζ U R P H C).mono_ac
      (withDensity_absolutelyContinuous _ _)).smul_measure _
  have hp := (sectionNorm_memLp F ζ hζ U R P H s).1
  have hmap : MemLp (sectionNorm F ζ hζ U R P H s.val) 2
      (Measure.map (C.toBase F ζ hζ H.totallyComplex U) ν) := by
    rw [show Measure.map (C.toBase F ζ hζ H.totallyComplex U) ν = _ from hchart]
    exact hp.restrict _
  have hr := hmap.comp_of_map hb
  have hc := chartCoefficient_measurable F ζ hζ U R P H C s
  have hnorm : ∀ᵐ x ∂ν,
      ‖(sectionNorm F ζ hζ U R P H s.val ∘ C.toBase F ζ hζ H.totallyComplex U) x‖ =
      ‖chartCoefficient F ζ hζ U R P H C s x‖ := by
    filter_upwards [] with x
    dsimp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (sectionNorm_nonnegative F ζ hζ U R P H s.val _)]
    exact coefficient_norm F ζ hζ U R P H C s.val x
  have hν : MemLp (chartCoefficient F ζ hζ U R P H C s) 2 ν :=
    hr.congr_norm ((hc.mono_ac (withDensity_absolutelyContinuous _ _)).smul_measure _) hnorm
  refine ⟨hν.of_measure_le_smul (chartConstant_finite F ζ hζ U R P H C)
    (chart_volume_le F ζ hζ U R P H C), ?_⟩
  have he := eLpNorm_le_of_measure_le_smul
    (f := chartCoefficient F ζ hζ U R P H C s) (p := 2) (chart_volume_le F ζ hζ U R P H C)
  have hnormeq := eLpNorm_congr_norm_ae (p := 2) hr.aestronglyMeasurable hν.aestronglyMeasurable hnorm
  have hmapnorm := eLpNorm_map_measure (p := 2) hmap.aestronglyMeasurable hb
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.smul_def, smul_eq_mul] at he
  change eLpNorm _ 2 (volume.restrict (Metric.ball 0 C.radius)) ≤
    (chartConstant F ζ hζ U R P H C) ^ (1/2 : ℝ) * eLpNorm _ 2 ν at he
  rw [← hnormeq, ← hmapnorm, show Measure.map (C.toBase F ζ hζ H.totallyComplex U) ν = _ from hchart] at he
  exact he.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

variable (η : KPCoreChartLocalizers.E C.n → ℝ)
variable (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηs : tsupport η ⊆ Metric.ball 0 C.radius)
variable (M : ℝ) (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M)

 def cutoffCoefficient (s : BorelL2Sections F ζ hζ U R P H) : KPCoreChartLocalizers.E C.n → ℂ :=
  fun x => (η x : ℂ) * chartCoefficient F ζ hζ U R P H C s x

include hchart hη hηs hηM in
 theorem cutoffCoefficient_memLp_bound (s : BorelL2Sections F ζ hζ U R P H) :
    MemLp (cutoffCoefficient F ζ hζ U R P H C η s) 2
      (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)) ∧
    eLpNorm (cutoffCoefficient F ζ hζ U R P H C η s) 2
      (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)) ≤
      (ENNReal.ofReal M * (chartConstant F ζ hζ U R P H C) ^ (1/2 : ℝ)) *
        eLpNorm (sectionNorm F ζ hζ U R P H s.val) 2 (muU F ζ hζ U R P) := by
  have hb : Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius ⊆ KPCoreChartLocalizers.cube C.n C.a :=
    subset_closure.trans (C.closed_ball_in_cube.trans interior_subset)
  have hh := chartCoefficient_memLp_bound F ζ hζ U R P H C hchart s
  have hm : AEStronglyMeasurable (cutoffCoefficient F ζ hζ U R P H C η s)
      (volume.restrict (Metric.ball 0 C.radius)) :=
    ((Complex.ofRealCLM.continuous.comp hη.continuous).measurable.aestronglyMeasurable).mul hh.1.aestronglyMeasurable
  have hn : ∀ᵐ x ∂volume.restrict (Metric.ball 0 C.radius),
      ‖cutoffCoefficient F ζ hζ U R P H C η s x‖ ≤ M * ‖chartCoefficient F ζ hζ U R P H C s x‖ := by
    filter_upwards [] with x
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hηM x) (norm_nonneg _))
  have hl := hh.1.of_le_mul hm hn
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hn 2
  have hind : (Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius).indicator
      (cutoffCoefficient F ζ hζ U R P H C η s) = cutoffCoefficient F ζ hζ U R P H C η s := by
    funext x
    by_cases hx : x ∈ Metric.ball 0 C.radius
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      simp [cutoffCoefficient, image_eq_zero_of_notMem_tsupport (fun he => hx (hηs he))]
  constructor
  · rw [← hind]
    apply (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet).mpr
    rw [Measure.restrict_restrict_of_subset hb]
    exact hl
  · rw [← hind, eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hb]
    exact he.trans ((mul_le_mul_right hh.2 (ENNReal.ofReal M)).trans_eq (mul_assoc _ _ _).symm)

include hchart hη hηs hηM in
 def cutoffLinear : BorelL2Sections F ζ hζ U R P H →ₗ[ℂ]
    Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)) where
  toFun s := (cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM s).1.toLp _
  map_add' s t := by
    apply Lp.ext
    filter_upwards [(cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM (s+t)).1.coeFn_toLp,
      (cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM s).1.coeFn_toLp,
      (cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM t).1.coeFn_toLp,
      Lp.coeFn_add ((cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM s).1.toLp _)
        ((cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM t).1.toLp _)] with x hst hs ht ha
    dsimp only [Pi.add_apply] at ha
    rw [hst, ha, hs, ht]
    simp [cutoffCoefficient, chartCoefficient, mul_add]
  map_smul' c s := by
    apply Lp.ext
    filter_upwards [(cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM (c • s)).1.coeFn_toLp,
      (cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM s).1.coeFn_toLp,
      Lp.coeFn_smul c ((cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM s).1.toLp _)] with x hcs hs hc
    dsimp only [Pi.smul_apply, smul_eq_mul] at hc
    simp only [RingHom.id_apply]
    rw [hcs, hc, hs]
    simp [cutoffCoefficient, chartCoefficient, mul_left_comm, mul_comm, mul_assoc]

include hchart hη hηs hηM hM in
private theorem cutoffLinear_bound (s : BorelL2Sections F ζ hζ U R P H) :
    ‖cutoffLinear F ζ hζ U R P H C hchart η hη hηs M hηM s‖ ≤
      (M * Real.sqrt ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ) /
        (((H.disintegration U).componentWeight C.component).toReal * C.lower))) * ‖mk F ζ hζ U R P H s‖ := by
  have hh := cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM s
  have hc : ENNReal.ofReal M * (chartConstant F ζ hζ U R P H C) ^ (1/2 : ℝ) *
      eLpNorm (sectionNorm F ζ hζ U R P H s.val) 2 (muU F ζ hζ U R P) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (chartConstant_finite F ζ hζ U R P H C)))
      (sectionNorm_memLp F ζ hζ U R P H s).1.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hc hh.2
  change ‖hh.1.toLp _‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae hh.1.coeFn_toLp]
  refine hreal.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM,
    ← ENNReal.toReal_rpow, (sectionNorm_memLp F ζ hζ U R P H s).2]
  congr 2
  rw [Real.sqrt_eq_rpow]
  congr 1
  simp only [chartConstant, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (actual_lower F ζ hζ U R P H C).1.le, div_eq_mul_inv]
end Pullback

theorem chartPullback_exists
    (C : KPCoreChartLocalizers.Chart F ζ hζ H.totallyComplex U (H.atlas U))
    (η : KPCoreChartLocalizers.E C.n → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball 0 C.radius)
    (hηinv : ∀ (g : C.G F ζ hζ H.totallyComplex U) x, η (C.orthogonal g x) = η x)
    (M : ℝ) (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M)
    (hchart : Measure.map (C.toBase F ζ hζ H.totallyComplex U)
        ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
          (volume.restrict (Metric.ball 0 C.radius)).withDensity
            (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x))) =
      (muU F ζ hζ U R P).restrict (C.O F ζ hζ H.totallyComplex U)) :
    ∃ T : H_U F ζ hζ U R →L[ℂ]
        Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)),
      ‖T‖ ≤ M * Real.sqrt ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ) /
        (((H.disintegration U).componentWeight C.component).toReal * C.lower)) ∧
      ∀ (u : H_U F ζ hζ U R) (s : BorelL2Sections F ζ hζ U R P H),
        sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s →
        T u =ᵐ[volume.restrict (KPCoreChartLocalizers.cube C.n C.a)]
          fun x => (η x : ℂ) * (s.val C.component).val (C.coordinates x) := by
  let B := M * Real.sqrt ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ) /
    (((H.disintegration U).componentWeight C.component).toReal * C.lower))
  have hB : 0 ≤ B := mul_nonneg hM (Real.sqrt_nonneg _)
  let L := cutoffLinear F ζ hζ U R P H C hchart η hη hηs M hηM
  have hL : ∀ s : BorelL2Sections F ζ hζ U R P H,
      ‖L s‖ ≤ B * ‖mk F ζ hζ U R P H s‖ :=
    cutoffLinear_bound F ζ hζ U R P H C hchart η hη hηs M hM hηM
  have hker : nullSections F ζ hζ U R P H ≤ L.ker := by
    intro s hs
    apply LinearMap.mem_ker.mpr
    apply norm_eq_zero.mp
    have hz : mk F ζ hζ U R P H s = 0 := by
      exact (Submodule.Quotient.mk_eq_zero _).mpr hs
    have hh := hL s
    rw [hz, norm_zero, mul_zero] at hh
    exact le_antisymm hh (norm_nonneg _)
  let Q : L2Line F ζ hζ U R P H →ₗ[ℂ]
      Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)) :=
    @Submodule.liftQ ℂ (BorelL2Sections F ζ hζ U R P H)
      inferInstance inferInstance inferInstance (nullSections F ζ hζ U R P H)
      ℂ _ inferInstance inferInstance inferInstance (RingHom.id ℂ) L hker
  have hQmk (s : BorelL2Sections F ζ hζ U R P H) :
      Q (mk F ζ hζ U R P H s) = L s := by
    exact Submodule.liftQ_apply _ _ s
  have hQ : ∀ v : L2Line F ζ hζ U R P H, ‖Q v‖ ≤ B * ‖v‖ := by
    intro v
    obtain ⟨s, hs⟩ := Quotient.exists_rep v
    change mk F ζ hζ U R P H s = v at hs
    rw [← hs, hQmk]
    exact hL s
  let Tlin := Q.comp (sectorLineIsometry F ζ hζ U R P H).toLinearMap
  have hT : ∀ u : H_U F ζ hζ U R, ‖Tlin u‖ ≤ B * ‖u‖ := by
    intro u
    exact (hQ ((sectorLineIsometry F ζ hζ U R P H) u)).trans_eq
      (congrArg (B * ·) ((sectorLineIsometry F ζ hζ U R P H).norm_map u))
  let T := Tlin.mkContinuous B hT
  refine ⟨T, Tlin.mkContinuous_norm_le hB hT, ?_⟩
  · intro u s hs
    have he : T u = L s := by
      change Q ((sectorLineIsometry F ζ hζ U R P H) u) = L s
      rw [hs, hQmk]
    rw [he]
    exact (cutoffCoefficient_memLp_bound F ζ hζ U R P H C hchart η hη hηs M hηM s).1.coeFn_toLp

end DedekindZetaZeroFree.KPFixedHaarNormalBallMaps

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.CompactPeriod.JointContinuity
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.CompactPeriod
open MomentSources KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : AdmissibleFlatSources R}

theorem cleared_chart_joint_continuousOn (T : Realization R Q) (v : R.A.UnitQuotient)
    (g : Group R) (C : Set (ArchCoordinates F)) (hC : IsCompact C)
    (hCd : C ⊆ archDomain F) (r : ℝ) (hr : 0 < r) (hrR : r < T.radius) :
    ContinuousOn (fun p : ℂ × ArchCoordinates F =>
      T.cleared v p.1 (g * archChart F R.A.zeta12 R.A.primitive_zeta12 p.2))
      (Metric.closedBall (0 : ℂ) r ×ˢ C) := by
  let P : ℕ → ℂ × ArchCoordinates F → ℂ := fun M p =>
    ∑ n ∈ Finset.range M, p.1 ^ n * T.coefficients v n
      (g * archChart F R.A.zeta12 R.A.primitive_zeta12 p.2)
  have ht : TendstoUniformlyOn P (fun p : ℂ × ArchCoordinates F =>
      T.cleared v p.1 (g * archChart F R.A.zeta12 R.A.primitive_zeta12 p.2)) atTop
      (Metric.closedBall (0 : ℂ) r ×ˢ C) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := T.compact_smooth_taylor v g 0 C hC hCd r hr hrR ε hε
    filter_upwards [eventually_ge_atTop N] with M hM p hp
    rw [dist_eq_norm]
    simpa only [norm_iteratedFDeriv_zero, P] using
      hN M hM p.1 (by simpa using hp.1) p.2 hp.2
  have hP (M : ℕ) : ContinuousOn (P M) (Metric.closedBall (0 : ℂ) r ×ˢ C) := by
    apply continuousOn_finsetSum
    intro n hn
    have hc := (T.coefficients_smooth v n).2.1 g
    exact (continuous_fst.pow n).continuousOn.mul
      (hc.continuousOn.mono hCd |>.comp continuous_snd.continuousOn
        (fun p (hp : p ∈ Metric.closedBall (0 : ℂ) r ×ˢ C) => hp.2))
  exact ht.continuousOn (Eventually.of_forall hP).frequently

theorem cleared_joint_continuous (T : Realization R Q) (v : R.A.UnitQuotient) :
    Continuous (fun p : Metric.ball (0 : ℂ) T.radius × Group R => T.cleared v p.1.val p.2) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  obtain ⟨V, hVo, hbV, hVD, _, _, _, hthick, _⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product
      F R.A.zeta12 R.A.primitive_zeta12
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨r, hsr, hrR⟩ := exists_between (show ‖p.1.val‖ < T.radius by simpa only [Metric.mem_ball, dist_zero_right] using p.1.property)
  have hr : 0 < r := (norm_nonneg _).trans_lt hsr
  obtain ⟨δ, hδ, hδV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hVo.mem_nhds hbV)
  have hCd : Metric.closedBall (archBase F) δ ⊆ archDomain F := hδV.trans hVD
  have hc := cleared_chart_joint_continuousOn T v p.2 _ (isCompact_closedBall _ _) hCd r hr hrR
  have hcp : (p.1.val, archBase F) ∈ Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (archBase F) δ :=
    ⟨by simpa using hsr.le, Metric.mem_closedBall_self hδ.le⟩
  have hcn : Metric.closedBall (0 : ℂ) r ×ˢ Metric.closedBall (archBase F) δ ∈
      𝓝 (p.1.val, archBase F) := by
    rw [nhds_prod_eq]
    have hsN : Metric.closedBall (0 : ℂ) r ∈ 𝓝 p.1.val :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_zero_right] using hsr))
        Metric.ball_subset_closedBall
    exact prod_mem_prod hsN (Metric.closedBall_mem_nhds _ hδ)
  have hcAt := (hc _ hcp).continuousAt hcn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ q : ℂ × ArchCoordinates F in 𝓝 (p.1.val, archBase F),
      dist (T.cleared v q.1 (p.2 * archChart F R.A.zeta12 R.A.primitive_zeta12 q.2))
        (T.cleared v p.1.val p.2) < ε := by
    simpa only [KPInterface.ResidueConstruction.Raw.archChart_base, mul_one] using
      (Metric.tendsto_nhds.mp hcAt ε hε)
  change {q : ℂ × ArchCoordinates F | dist
    (T.cleared v q.1 (p.2 * archChart F R.A.zeta12 R.A.primitive_zeta12 q.2))
    (T.cleared v p.1.val p.2) < ε} ∈ 𝓝 (p.1.val, archBase F) at he
  rw [nhds_prod_eq, Filter.mem_prod_iff] at he
  obtain ⟨A, hA, B, hB, hAB⟩ := he
  obtain ⟨W, hWB, hWo, hbW⟩ := mem_nhds_iff.mp (inter_mem hB (hVo.mem_nhds hbV))
  have hWb : W ⊆ B := hWB.trans Set.inter_subset_left
  have hWV : W ⊆ V := hWB.trans Set.inter_subset_right
  have hgN := hthick W hWo hbW hWV Q.level
  have hsN : ∀ᶠ q : Metric.ball (0 : ℂ) T.radius × Group R in 𝓝 p, q.1.val ∈ A :=
    ((continuous_subtype_val.comp continuous_fst).continuousAt).preimage_mem_nhds hA
  have hgN' : ∀ᶠ q : Metric.ball (0 : ℂ) T.radius × Group R in 𝓝 p,
      p.2⁻¹ * q.2 ∈ {g | ∃ y ∈ W, ∃ u ∈ KPGlobalTorusFunctionData.globalLevel
        F R.A.zeta12 R.A.primitive_zeta12 Q.level,
        g = archChart F R.A.zeta12 R.A.primitive_zeta12 y * u} := by
    exact (show Continuous (fun q : Metric.ball (0 : ℂ) T.radius × Group R => p.2⁻¹ * q.2)
      from continuous_const.mul continuous_snd).continuousAt.preimage_mem_nhds
        (by simpa using hgN)
  filter_upwards [hsN, hgN'] with q hqA hqG
  obtain ⟨y, hy, u, hu, heq⟩ := hqG
  have hq : q.2 = (p.2 * archChart F R.A.zeta12 R.A.primitive_zeta12 y) * u := by
    calc
      q.2 = p.2 * (p.2⁻¹ * q.2) := by simp
      _ = _ := by rw [heq, mul_assoc]
  rw [hq, T.common_cleared_level v q.1.val q.1.property _ u hu]
  exact hAB (show (q.1.val, y) ∈ A ×ˢ B from ⟨hqA, hWb hy⟩)

theorem cleared_quotient_joint_continuous (T : Realization R Q) (v : R.A.UnitQuotient)
    (g : Group R) :
    Continuous (fun p : Metric.ball (0 : ℂ) T.radius × KPAdditiveQuotient F =>
      T.cleared v p.1.val
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out p.2) * g)) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  apply ((IsOpenQuotientMap.id (X := Metric.ball (0 : ℂ) T.radius)).prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk
      (N := AdeleRing.principalSubgroup (𝓞 F) F))).continuous_comp_iff.mp
  have hc : Continuous (fun p : Metric.ball (0 : ℂ) T.radius × KPAdeles F =>
      T.cleared v p.1.val (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 p.2 * g)) :=
    (cleared_joint_continuous T v).comp
    (continuous_fst.prodMk
      (((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
        F R.A.zeta12 R.A.primitive_zeta12).comp
        (continuous_snd : Continuous (Prod.snd : Metric.ball (0 : ℂ) T.radius × KPAdeles F → KPAdeles F))).mul continuous_const))
  simpa only [Function.comp_def, Prod.map, id_eq, cleared_integrand_mk T v _ (Subtype.property _),
    Pi.mul_apply] using hc

theorem upper_cleared_continuousOn (T : Realization R Q) (v : R.A.UnitQuotient) (g : Group R) :
    ContinuousOn (fun s => upper R Q.dq (T.cleared v s) g) (Metric.ball (0 : ℂ) T.radius) := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun s : Metric.ball (0 : ℂ) T.radius => ∫ q : KPAdditiveQuotient F,
    T.cleared v s.val
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) ∂Q.dq)
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
  · exact (cleared_quotient_joint_continuous T v g).continuousOn
  · intro p x hp hx
    exact False.elim (hx (Set.mem_univ x))

theorem upper_cleared_continuousAt_zero (T : Realization R Q) (v : R.A.UnitQuotient) (g : Group R) :
    ContinuousAt (fun s => upper R Q.dq (T.cleared v s) g) 0 :=
  (upper_cleared_continuousOn T v g 0 (Metric.mem_ball_self T.radius_pos)).continuousAt
    (Metric.ball_mem_nhds (0 : ℂ) T.radius_pos)

end DedekindZetaZeroFree.CompactPeriodAnalyticity.CompactPeriod

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.LocalTensorActions
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField IsDedekindDomain
open DedekindZetaZeroFree.KPCplxPrincipalSeriesCharts
open DedekindZetaZeroFree.KPCplxActualImage
open DedekindZetaZeroFree.KPCplxIntertwinerEigenvalues

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem pi_zero (s : ℝ) (g : KPCplxCharacterHaar.ComplexPGL2) :
    KPCplxPrincipalSeriesCharts.pi s g
      (0 : KPCplxPrincipalSeriesCharts.PrincipalSeries s) = 0 := by
  induction g using Quotient.inductionOn with
  | _ g =>
    change KPCplxPrincipalSeriesCharts.rightTranslate s g
      (0 : KPCplxPrincipalSeriesCharts.PrincipalSeries s) = 0
    apply Subtype.ext
    rfl

theorem pi_add (s : ℝ) (g : KPCplxCharacterHaar.ComplexPGL2)
    (f h : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    KPCplxPrincipalSeriesCharts.pi s g (f + h) =
      KPCplxPrincipalSeriesCharts.pi s g f +
        KPCplxPrincipalSeriesCharts.pi s g h := by
  induction g using Quotient.inductionOn with
  | _ g =>
    change KPCplxPrincipalSeriesCharts.rightTranslate s g (f + h) =
      KPCplxPrincipalSeriesCharts.rightTranslate s g f +
        KPCplxPrincipalSeriesCharts.rightTranslate s g h
    apply Subtype.ext
    rfl

theorem pi_smul (s : ℝ) (g : KPCplxCharacterHaar.ComplexPGL2)
    (c : ℂ) (f : KPCplxPrincipalSeriesCharts.PrincipalSeries s) :
    KPCplxPrincipalSeriesCharts.pi s g (c • f) =
      c • KPCplxPrincipalSeriesCharts.pi s g f := by
  induction g using Quotient.inductionOn with
  | _ g =>
    change KPCplxPrincipalSeriesCharts.rightTranslate s g (c • f) =
      c • KPCplxPrincipalSeriesCharts.rightTranslate s g f
    apply Subtype.ext
    rfl

theorem complexCore_compact_mem (k : KPCplxCharacterHaar.ComplexSU2)
    (x : KPCplxPrincipalSeriesCharts.PrincipalSeries
      KPCplxPrincipalSeriesCharts.negativeParameter)
    (hx : x ∈ complexCore) :
    KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.negativeParameter
      (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k)) x ∈
        complexCore := by
  have hmem : x ∈ ⨆ ℓ : ℕ,
      KPCplxIntertwinerEigenvalues.harmonicKType
        KPCplxPrincipalSeriesCharts.negativeParameter ℓ := by
    have h := hx
    rw [show complexCore = KPCplxActualImage.imageSubmodule (1 : ℂˣ) ⊓
        ⨆ ℓ : ℕ, KPCplxIntertwinerEigenvalues.harmonicKType
          KPCplxPrincipalSeriesCharts.negativeParameter ℓ from rfl,
      KPCplxActualImage.imageSubmodule_eq_top, top_inf_eq] at h
    exact h
  rw [show complexCore = KPCplxActualImage.imageSubmodule (1 : ℂˣ) ⊓
      ⨆ ℓ : ℕ, KPCplxIntertwinerEigenvalues.harmonicKType
        KPCplxPrincipalSeriesCharts.negativeParameter ℓ from rfl,
    KPCplxActualImage.imageSubmodule_eq_top, top_inf_eq]
  let g := Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k)
  have hg : g ∈ KPCplxPrincipalSeriesCharts.compactSubgroup := ⟨k, rfl⟩
  refine Submodule.iSup_induction (fun ℓ : ℕ =>
      KPCplxIntertwinerEigenvalues.harmonicKType
        KPCplxPrincipalSeriesCharts.negativeParameter ℓ) hmem
    (motive := fun y => KPCplxPrincipalSeriesCharts.pi
      KPCplxPrincipalSeriesCharts.negativeParameter g y ∈ ⨆ ℓ : ℕ,
        KPCplxIntertwinerEigenvalues.harmonicKType
          KPCplxPrincipalSeriesCharts.negativeParameter ℓ) (fun ℓ y hy => ?_) ?_ ?_
  · exact Submodule.mem_iSup_of_mem ℓ
      ((KPCplxIntertwinerEigenvalues.harmonicKType_multiplicity_one
        KPCplxPrincipalSeriesCharts.negativeParameter ℓ).1 ⟨g, hg⟩ y hy)
  · rw [pi_zero]
    exact Submodule.zero_mem _
  · intro y z hy hz
    rw [pi_add]
    exact Submodule.add_mem _ hy hz

def complexCoreCompactAction (k : KPCplxCharacterHaar.ComplexSU2)
    (x : complexCore) : complexCore :=
  ⟨KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.negativeParameter
    (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k)) x.val,
    complexCore_compact_mem k x.val x.property⟩

@[simp] theorem complexCoreCompactAction_coe (k : KPCplxCharacterHaar.ComplexSU2)
    (x : complexCore) :
    (complexCoreCompactAction k x).val =
      KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.negativeParameter
        (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k)) x.val := rfl

def complexCoreCompactLinearMap (k : KPCplxCharacterHaar.ComplexSU2) :
    complexCore →ₗ[ℂ] complexCore where
  toFun := fun x => complexCoreCompactAction k x
  map_add' := by
    intro x y
    apply Subtype.ext
    simp only [complexCoreCompactAction_coe, Submodule.coe_add]
    rw [pi_add]
  map_smul' := by
    intro c x
    apply Subtype.ext
    simp only [complexCoreCompactAction_coe, SetLike.val_smul]
    rw [pi_smul]
    rfl

def complexCoreSU2Action : Representation ℂ KPCplxCharacterHaar.ComplexSU2 complexCore where
  toFun k := complexCoreCompactLinearMap k
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.negativeParameter
      (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding 1)) x.val = x.val
    rw [KPCplxCharacterHaar.complexSU2Embedding.map_one,
      Matrix.ProjGenLinGroup.mk_one, pi_one]
  map_mul' := by
    intro k l
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.negativeParameter
        (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (k * l))) x.val
      = KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.negativeParameter
        (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding k))
        (KPCplxPrincipalSeriesCharts.pi KPCplxPrincipalSeriesCharts.negativeParameter
          (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding l)) x.val)
    rw [KPCplxCharacterHaar.complexSU2Embedding.map_mul, map_mul, pi_mul]

end DedekindZetaZeroFree.KPGlobalResidualConstruction

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.FactorizationAndMellinNormalizationData
section
















noncomputable section
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.MomentSources
open scoped NumberField Classical Topology ENNReal
open NumberField MeasureTheory ValuativeRel
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

structure TraceHaarTransport where
  signedUniformizer : SignedUniformizerTransport R
  finiteHaar : ∀ p : KPFinitePlace F, Measure (p.adicCompletion F)
  finiteHaar_add : ∀ p, (finiteHaar p).IsAddHaarMeasure
  finite_mass : ∀ p, finiteHaar p {x | ‖x‖ ≤ 1} = ENNReal.ofReal (PoissonS.integerVolume F p)
  complexHaar : Measure ℂ
  complex_mass : complexHaar = (2 : ℝ≥0∞) • KPCplxCharacterHaar.euclideanArea
  finiteMultHaar : ∀ p : R.A.Sf, Measure (p.val.adicCompletion F)ˣ
  finiteMultHaar_isHaar : ∀ p, (finiteMultHaar p).IsHaarMeasure
  angularHaar : InfinitePlace F → Measure Circle
  angularHaar_isHaar : ∀ w, (angularHaar w).IsHaarMeasure
  groupHaar : Measure R.A.G
  groupHaar_isHaar : groupHaar.IsHaarMeasure
  polar_transport : groupHaar = ThetaPositiveSheetMellin.productHaar R.A finiteMultHaar angularHaar
  disintegration : ∀ v₀ : InfinitePlace F, letI := groupHaar_isHaar;
    letI : MeasurableSpace R.A.G1 := borel _;
    letI : MeasurableSpace R.A.G := borel _;
    Measure.map (ThetaProfileHaarSheets.normSplit R.A v₀)
      (ThetaProfileHaarSheets.positiveHaar.prod R.probe.domain.measure) = groupHaar
  section_independent : ∀ (x : ThetaProfileHaarSheets.PositiveAxis) (z : R.A.G1) (f : R.A.G → ℂ),
    letI : MeasurableSpace R.A.G1 := borel _;
    Integrable (fun y : R.A.G1 => f (y.val * R.A.radialSection x.val x.property)) R.probe.domain.measure →
    (MeasureTheory.integral R.probe.domain.measure (fun y : R.A.G1 =>
      f (y.val * z.val * R.A.radialSection x.val x.property))) =
    MeasureTheory.integral R.probe.domain.measure (fun y : R.A.G1 => f (y.val * R.A.radialSection x.val x.property))

structure SourceFactorization (Q : AdmissibleFlatSources R) (T : Realization R Q) where
  finiteData : ∀ q, LocalImageData R q
  references : ∀ p, actualLocal R finiteData p
  bad : Finset (KPHilbert.Place F)
  bad_exact : ∀ p, p ∈ bad ↔ (∃ w : InfinitePlace F, p = Sum.inl w) ∨
    (∃ q : KPFinitePlace F, p = Sum.inr q ∧ q ∈ R.A.Sf)
  ell : ∀ p, actualLocal R finiteData p →ₗ[ℂ] ℂ
  reference_value : ∀ p ∉ bad, ell p (references p) = 1
  scalarSlot : R.A.Sf
  coreMap : RestrictedTensorSimple.Core (actualLocal R finiteData) references bad →ₗ[ℂ] Functions R
  selected : R.A.UnitQuotient → RestrictedTensorSimple.Core (actualLocal R finiteData) references bad
  selected_eq : ∀ v, coreMap (selected v) = T.theta v

  selected_frozen_stage : ∀ v, ∃ (s : RestrictedTensorSimple.Level bad)
    (x : ∀ p : s.val, actualLocal R finiteData p), s.val = bad ∧
      selected v = RestrictedTensorSimple.stageInclusion _ references bad s (PiTensorProduct.tprod ℂ x)
  core_injective : Function.Injective coreMap
  core_same_residue : ∀ x, coreMap x ∈ sameResidueModule T
  finite_intertwining : ∀ q (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (s : RestrictedTensorSimple.Level bad) (hq : Sum.inr q ∈ s.val)
    (x : ∀ p : s.val, actualLocal R finiteData p) g,
    coreMap (RestrictedTensorSimple.stageInclusion _ references bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
          q (finiteData q).inducing (finiteData q).inducing.polarization
          (finiteData q).haar (finiteData q).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q, hq⟩))))) g =
    coreMap (RestrictedTensorSimple.stageInclusion _ references bad s (PiTensorProduct.tprod ℂ x))
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a))

  complex_intertwining : ∀ (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (s : RestrictedTensorSimple.Level bad) (hw : Sum.inl w ∈ s.val)
    (x : ∀ p : s.val, actualLocal R finiteData p) g,
    coreMap (RestrictedTensorSimple.stageInclusion _ references bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w, hw⟩
        (KPGlobalResidualConstruction.complexCoreSU2Action k (x ⟨Sum.inl w, hw⟩))))) g =
    coreMap (RestrictedTensorSimple.stageInclusion _ references bad s (PiTensorProduct.tprod ℂ x))
      (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k)
  product_integrable : ∀ (s : RestrictedTensorSimple.Level bad) (x : ∀ p : s.val, actualLocal R finiteData p),
    Integrable (fun q => coreMap (RestrictedTensorSimple.stageInclusion _ references bad s
      (PiTensorProduct.tprod ℂ x))
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q)) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq
  product_exact : ∀ (s : RestrictedTensorSimple.Level bad) (x : ∀ p : s.val, actualLocal R finiteData p),
    fourier R Q.dq (coreMap (RestrictedTensorSimple.stageInclusion _ references bad s
      (PiTensorProduct.tprod ℂ x))) 1 = ∏ p : s.val, ell p (x p)
  spherical_reference : ∀ (q : KPFinitePlace F), q ∉ R.A.Sf →
    references (Sum.inr q) ≠ 0 ∧ ∀ k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q),
      k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) →
      KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q (finiteData q).inducing (finiteData q).inducing.polarization (finiteData q).haar (finiteData q).haar_integer
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) k)
        (references (Sum.inr q)) = references (Sum.inr q)
  detected_tensor : ∃ (s : RestrictedTensorSimple.Level bad) (x : ∀ p : s.val, actualLocal R finiteData p),
    s.val = bad ∧ fourier R Q.dq (coreMap (RestrictedTensorSimple.stageInclusion _ references bad s (PiTensorProduct.tprod ℂ x))) 1 ≠ 0
  period_integrable : ∀ v g, Integrable (fun q => T.theta v
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
      star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq
  detected : ∃ v, fourier R Q.dq (T.theta v) 1 ≠ 0

def SourceFactorization.exteriorValue {Q : AdmissibleFlatSources R} {T : Realization R Q}
    (D : SourceFactorization R Q T) (p : ThetaBranch.ExteriorPrime R.A) (x : Fˣ) : ℂ :=
  D.ell (Sum.inr p.val)
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12 p.val
      (D.finiteData p.val).inducing (D.finiteData p.val).inducing.polarization
      (D.finiteData p.val).haar (D.finiteData p.val).haar_integer
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
        (KPRationalAdelicSplitting.ACoordinates F R.A.zeta12 R.A.primitive_zeta12
          (KPRationalAdelicSplitting.localIdele F (Sum.inr p.val)
            (Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom x)) (Sum.inr p.val)))
      (D.references (Sum.inr p.val)))

structure ExteriorCoefficients (Q : AdmissibleFlatSources R) (T : Realization R Q)
    (D : SourceFactorization R Q T) : Prop where
  rational_exact : ∀ p x, D.exteriorValue R p x =
    ThetaBranch.sphericalFactor R.A R.probe.allowed R.σ (Characters.psi R) p x
  crt_product : ∀ (c : ExteriorSquarefreeIdeal R.A.cS) (n : R.A.Exterior)
    (P : Finset (ThetaBranch.ExteriorPrime R.A)),
    c.val.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal c.val.val →
    n.val = ∏ p ∈ P, p.val.asIdeal ^ idealPrimeExponent p.val.asIdeal n.val →
    let b := ∏ p ∈ P, R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) ^
      (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val)
    (∏ p ∈ P, D.exteriorValue R p b) = R.probe.coefficients.gammaTwo c /
      ((Real.sqrt (R.A.exteriorNorm c.val) : ℂ) * (R.A.exteriorNorm n : ℂ))
  local_exact : ∀ (p : ThetaBranch.ExteriorPrime R.A) (e : ℤ)
    (u : (p.val.adicCompletion F)ˣ) (t : 𝓞 F),
    ‖(u : p.val.adicCompletion F) - algebraMap (𝓞 F) (p.val.adicCompletion F) t‖ < 1 →
    valuation (p.val.adicCompletion F) (u : p.val.adicCompletion F) = 1 →
    D.ell (Sum.inr p.val)
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12 p.val
        (D.finiteData p.val).inducing (D.finiteData p.val).inducing.polarization
        (D.finiteData p.val).haar (D.finiteData p.val).haar_integer
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val)
          (KPRationalAdelicSplitting.ACoordinates F R.A.zeta12 R.A.primitive_zeta12
            (KPRationalAdelicSplitting.localIdele F (Sum.inr p.val)
              ((Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom
                (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p))) ^ e * u)) (Sum.inr p.val)))
        (D.references (Sum.inr p.val))) =
      sexticSphericalCoefficient (ThetaBranch.residueCharacter R.A R.σ p) (Characters.psi R p) e *
        ThetaBranch.residueCharacter R.A R.σ p (Ideal.Quotient.mk p.val.asIdeal t) ^ (2 * e)

def ForwardIdentity (Q : AdmissibleFlatSources R) (T : Realization R Q) (P : Packet R Q) : Prop :=
  ∀ v y, fourier R Q.dq (T.theta v) (diagonal R y) = P.forwardProfile v y

structure ResidualConstantTerm (Q : AdmissibleFlatSources R) (T : Realization R Q) : Prop where
  integrable : ∀ v g, Integrable (fun q => T.theta v
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) Q.dq
  radial : ∀ v (w : InfinitePlace F) (z : w.Completionˣ) (g : Group R),
    upper R Q.dq (T.theta v)
      (KPRationalAdelicSplitting.pglA F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z) * g) =
      (Real.rpow (‖(z : w.Completion)‖ ^ 2) (1 / 3) : ℂ) * upper R Q.dq (T.theta v) g

structure MellinGaussian (N : TraceHaarTransport R) (Q : AdmissibleFlatSources R) (P : Packet R Q) : Prop where

  C₀_exact : P.C₀ =
    (∏ p : R.A.Sf, (N.finiteMultHaar p (P.cutoff p : Set (p.val.adicCompletion F)ˣ)).toReal) *
    (∏ w : InfinitePlace F, (N.angularHaar w Set.univ).toReal) *
    ∏ w : InfinitePlace F, (2 / P.scale w ^ 2)
  positive_sheet_integrable : ∀ x : ThetaProfileHaarSheets.PositiveAxis,
    letI : MeasurableSpace R.A.G1 := borel _;
    Integrable (fun z : R.A.G1 =>
      let y := z.val * R.A.radialSection x.val x.property
      (if ∀ p : R.A.Sf, y.2 p ∈ P.cutoff p then 1 else 0) *
        ∏ w : InfinitePlace F, ‖(y.1 w : w.Completion)‖ ^ 2 *
          KThird (P.scale w * Real.sqrt (‖(y.1 w : w.Completion)‖ ^ 2))) R.probe.domain.measure
  C₀_pos : 0 < P.C₀
  mellin_integrable : ∀ s : ℂ, -(5 / 6 : ℝ) < s.re → Integrable
    (fun x : ThetaProfileHaarSheets.PositiveAxis => (P.positiveSheet x : ℂ) * (x.val : ℂ) ^ s)
    ThetaProfileHaarSheets.positiveHaar
  mellin : ∀ s : ℂ, -(5 / 6 : ℝ) < s.re →
    (∫ x : ThetaProfileHaarSheets.PositiveAxis, (P.positiveSheet x : ℂ) * (x.val : ℂ) ^ s
      ∂ThetaProfileHaarSheets.positiveHaar) = (P.C₀ : ℂ) * (P.A₀ : ℂ) ^ s *
        (Complex.Gamma (s + 5 / 6) * Complex.Gamma (s + 7 / 6)) ^ Fintype.card (InfinitePlace F)
  smoothing_integrable : ∀ x : ThetaProfileHaarSheets.PositiveAxis, Integrable
    (fun t : ThetaProfileHaarSheets.PositiveAxis => P.kernel t.val *
      (P.positiveSheet ⟨x.val * t.val, mul_pos x.property t.property⟩ : ℂ)) ThetaProfileHaarSheets.positiveHaar
  smoothing : ∀ x : ThetaProfileHaarSheets.PositiveAxis,
    (∫ t : ThetaProfileHaarSheets.PositiveAxis, P.kernel t.val *
      (P.positiveSheet ⟨x.val * t.val, mul_pos x.property t.property⟩ : ℂ)
      ∂ThetaProfileHaarSheets.positiveHaar) = (thetaReflectionGaussian x.val : ℂ)
end DedekindZetaZeroFree.MomentSources

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.CompactWeyl
section






noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPGlobalResidualConstruction

def compactWeyl : ComplexSU2 :=
  ⟨!![0, Complex.I; Complex.I, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]
    · simp [Matrix.det_fin_two]⟩

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.PrincipalSeries.HarmonicTypeExtraction
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open scoped Classical BigOperators Topology
open DedekindZetaZeroFree KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCAlgebraic

 theorem harmonic_sum_kFinite (s : ℝ) (f : PrincipalSeries s)
    (hf : f ∈ ⨆ ℓ : ℕ, harmonicKType s ℓ) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))) := by
  classical
  obtain ⟨I, hI⟩ := Submodule.exists_finset_of_mem_iSup (fun ℓ => harmonicKType s ℓ) hf
  let S := I.sup (fun ℓ => harmonicKType s ℓ)
  have hS : IsKInvariant s S := by
    intro k v hv
    change v ∈ I.sup (fun ℓ => harmonicKType s ℓ) at hv
    change KPCplxPrincipalSeriesCharts.pi s k v ∈ I.sup (fun ℓ => harmonicKType s ℓ)
    clear hI S hf f
    induction I using Finset.induction_on generalizing v with
    | empty =>
      simp only [Finset.sup_empty, Submodule.mem_bot] at hv ⊢
      rw [hv, KPGlobalResidualConstruction.pi_zero]
    | @insert a I ha ih =>
      rw [Finset.sup_insert] at hv ⊢
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
      rw [KPGlobalResidualConstruction.pi_add]
      exact Submodule.mem_sup.mpr ⟨_, (harmonicKType_multiplicity_one s a).1 k u hu,
        _, ih w hw, rfl⟩
  have hfS : f ∈ S := by simpa only [S, Finset.sup_eq_iSup] using hI
  have hle : Submodule.span ℂ (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hS k f hfS
  letI (ℓ : ℕ) : FiniteDimensional ℂ (harmonicKType s ℓ) :=
    KPCplxHarmonicIntertwinerSpectrum.harmonicKType_finite s ℓ
  letI : FiniteDimensional ℂ S := inferInstanceAs
    (FiniteDimensional ℂ ↥(I.sup (fun ℓ => harmonicKType s ℓ)))
  exact Submodule.finiteDimensional_of_le hle

 theorem nonzero_harmonic_in_invariant (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s)) (hU : IsKInvariant s U)
    (f : PrincipalSeries s) (hfU : f ∈ U)
    (hf : f ∈ ⨆ ℓ : ℕ, harmonicKType s ℓ) (hne : f ≠ 0) :
    ∃ ℓ v, v ∈ U ∧ v ∈ harmonicKType s ℓ ∧ v ≠ 0 := by
  let W := Submodule.span ℂ (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))
  letI : FiniteDimensional ℂ W := harmonic_sum_kFinite s f hf
  letI : T2Space (PrincipalSeries s) := principalSeries_t2 s
  letI : ContinuousSMul ℂ (PrincipalSeries s) :=
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩).continuousSMul
  have hclosed : IsClosed (W : Set (PrincipalSeries s)) := W.closed_of_finiteDimensional
  have hWU : W ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hU k f hfU
  obtain ⟨μ, hhaar, hprob⟩ := KPCplxHarmonicExtraction.exists_su2_probability_haar
  obtain ⟨a, hint, havg, htype, hlim⟩ :=
    KPCplxHarmonicExtraction.character_average_harmonic_expansion s μ hhaar hprob f
  have haW (ℓ : ℕ) : a ℓ ∈ W := by
    have h := KPCplxHarmonicExtraction.character_average_mem_orbit_closure
      s μ hhaar hprob ℓ f (a ℓ) (hint ℓ) (havg ℓ)
    rwa [hclosed.closure_eq] at h
  have hex : ∃ ℓ, a ℓ ≠ 0 := by
    by_contra h
    push Not at h
    have hz : (fun N : ℕ => ∑ ℓ ∈ Finset.range N, a ℓ) = fun _ => 0 := by
      funext N
      simp [h]
    rw [hz] at hlim
    exact hne (tendsto_nhds_unique hlim tendsto_const_nhds)
  obtain ⟨ℓ, hℓ⟩ := hex
  exact ⟨ℓ, a ℓ, hWU (haW ℓ), htype ℓ, hℓ⟩

def coreHarmonic (ℓ : ℕ) : Submodule ℂ complexCore :=
  (harmonicKType negativeParameter ℓ).comap complexCore.subtype

 theorem harmonic_le_core (ℓ : ℕ) : harmonicKType negativeParameter ℓ ≤ complexCore := by
  intro f hf
  exact ⟨by rw [KPCplxActualImage.imageSubmodule_eq_top]; trivial,
    Submodule.mem_iSup_of_mem ℓ hf⟩

 theorem coreHarmonic_finrank (ℓ : ℕ) :
    Module.finrank ℂ (coreHarmonic ℓ) = 2 * ℓ + 1 := by
  have e := Submodule.comapSubtypeEquivOfLe (harmonic_le_core ℓ)
  exact e.finrank_eq.trans (harmonicKType_multiplicity_one negativeParameter ℓ).2.1

 theorem coreHarmonic_zero_fixed (f : complexCore) (hf : f ∈ coreHarmonic 0)
    (k : KPCplxCharacterHaar.ComplexSU2) : complexCoreCompactLinearMap k f = f := by
  apply Subtype.ext
  exact KPCplxHarmonicIntertwinerSpectrum.harmonicKType_zero_fixed negativeParameter
    f.val hf ⟨_, ⟨k, rfl⟩⟩

 theorem coreHarmonic_zero_of_fixed (f : complexCore)
    (hf : ∀ k : KPCplxCharacterHaar.ComplexSU2, complexCoreCompactLinearMap k f = f) :
    f ∈ coreHarmonic 0 := by
  change f.val ∈ harmonicKType negativeParameter 0
  rw [show harmonicKType negativeParameter 0 = ℂ ∙ sphericalSection negativeParameter from
    KPCplxHarmonicIntertwinerSpectrum.harmonicKType_zero_eq_span negativeParameter]
  have hfixed (k : compactSubgroup) : KPCplxPrincipalSeriesCharts.pi negativeParameter k f.val = f.val := by
    obtain ⟨l, hl⟩ := k.property
    rw [← hl]
    exact congrArg Subtype.val (hf l)
  rw [sphericalSection_spans_fixed negativeParameter f.val hfixed]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

 theorem commutant_preserves_lowest (T : Module.End ℂ complexCore)
    (hT : ∀ k f, T (complexCoreCompactLinearMap k f) = complexCoreCompactLinearMap k (T f))
    (f : complexCore) (hf : f ∈ coreHarmonic 0) : T f ∈ coreHarmonic 0 := by
  apply coreHarmonic_zero_of_fixed
  intro k
  rw [← hT, coreHarmonic_zero_fixed f hf k]

 theorem commutant_scalar_on_lowest (T : Module.End ℂ complexCore)
    (hT : ∀ k f, T (complexCoreCompactLinearMap k f) = complexCoreCompactLinearMap k (T f)) :
    ∃ c : ℂ, ∀ f ∈ coreHarmonic 0, T f = c • f := by
  have hdim : Module.finrank ℂ (coreHarmonic 0) = 1 := by
    simpa using coreHarmonic_finrank 0
  haveI : Nontrivial (coreHarmonic 0) := Module.nontrivial_of_finrank_pos (by rw [hdim]; exact Nat.zero_lt_one)
  letI : AddCommGroup ↥(coreHarmonic 0) := Submodule.addCommGroup (R := ℂ) (M := ↥complexCore) (coreHarmonic 0)
  obtain ⟨v, hv⟩ := exists_ne (0 : coreHarmonic 0)
  let Tv : coreHarmonic 0 := ⟨T v.val, commutant_preserves_lowest T hT v.val v.property⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (K := ℂ) (V := ↥(coreHarmonic 0)) hdim hv Tv
  have hcv : T v.val = c • v.val := (congrArg Subtype.val hc).symm
  refine ⟨c, ?_⟩
  intro f hf
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one (K := ℂ) (V := ↥(coreHarmonic 0)) hdim hv (⟨f, hf⟩ : coreHarmonic 0)
  have haf : a • v.val = f := congrArg Subtype.val ha
  rw [← haf, map_smul, hcv, smul_smul, smul_smul, mul_comm a c]

 theorem nonzero_core_harmonic_in_invariant
    (U : Submodule ℂ complexCore)
    (hU : ∀ k f, f ∈ U → complexCoreCompactLinearMap k f ∈ U)
    (f : complexCore) (hfU : f ∈ U) (hne : f ≠ 0) :
    ∃ ℓ v, v ∈ U ∧ v ∈ coreHarmonic ℓ ∧ v ≠ 0 := by
  let W := U.map complexCore.subtype
  have hW : IsKInvariant negativeParameter W := by
    intro k v hv
    obtain ⟨l, hl⟩ := k.property
    obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨complexCoreCompactLinearMap l x, hU l x hx,
      by change KPCplxPrincipalSeriesCharts.pi negativeParameter
           (Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding l)) x.val =
           KPCplxPrincipalSeriesCharts.pi negativeParameter k x.val
         change Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding l) =
           (k : KPCplxCharacterHaar.ComplexPGL2) at hl
         rw [hl]⟩
  obtain ⟨ℓ, v, hvW, hvtype, hvne⟩ := nonzero_harmonic_in_invariant negativeParameter W hW
    f.val ⟨f, hfU, rfl⟩ f.property.2 (by intro h; exact hne (Subtype.ext h))
  obtain ⟨x, hx, rfl⟩ := hvW
  exact ⟨ℓ, x, hx, hvtype, by intro h; exact hvne (congrArg Subtype.val h)⟩

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCAlgebraic
noncomputable section
open scoped Classical Topology
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCExtraction
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

private theorem pi_add' (s : ℝ) (k : ComplexPGL2) (f h : PrincipalSeries s) :
    KPCplxPrincipalSeriesCharts.pi s k (f+h) = KPCplxPrincipalSeriesCharts.pi s k f + KPCplxPrincipalSeriesCharts.pi s k h := by
  induction k using Quotient.inductionOn with
  | h k => rfl

private theorem pi_smul' (s : ℝ) (k : ComplexPGL2) (c : ℂ) (f : PrincipalSeries s) :
    KPCplxPrincipalSeriesCharts.pi s k (c • f) = c • KPCplxPrincipalSeriesCharts.pi s k f := by
  induction k using Quotient.inductionOn with
  | h k => rfl

theorem finite_band_of_mem (s : ℝ) (f : PrincipalSeries s)
    (hf : f ∈ ⨆ n : ℕ, harmonicKType s n) :
    ∃ I : Finset ℕ, f ∈ I.sup (harmonicKType s) := by
  refine Submodule.iSup_induction (harmonicKType s)
    (motive := fun f => ∃ I : Finset ℕ, f ∈ I.sup (harmonicKType s)) hf ?_ ?_ ?_
  · intro i f hf
    exact ⟨{i}, by simpa using hf⟩
  · exact ⟨∅, by simp⟩
  · intro f h hf hh
    obtain ⟨I, hI⟩ := hf
    obtain ⟨J, hJ⟩ := hh
    refine ⟨I ∪ J, ?_⟩
    rw [Finset.sup_union]
    exact (I.sup (harmonicKType s) ⊔ J.sup (harmonicKType s)).add_mem
      (Submodule.mem_sup_left hI) (Submodule.mem_sup_right hJ)

private theorem finite_band_invariant (s : ℝ) (I : Finset ℕ) :
    IsKInvariant s (I.sup (harmonicKType s)) := by
  induction I using Finset.induction_on with
  | empty =>
    intro k f hf
    have hf0 : f = 0 := by simpa using hf
    subst f
    simpa using (pi_smul' s k 0 (sphericalSection s))
  | @insert n I hn ih =>
    rw [Finset.sup_insert]
    intro k f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
    rw [pi_add']
    exact (harmonicKType s n ⊔ I.sup (harmonicKType s)).add_mem
      (Submodule.mem_sup_left ((harmonicKType_multiplicity_one s n).1 k a ha))
      (Submodule.mem_sup_right (ih k b hb))

theorem finite_compact_orbit (s : ℝ) (f : PrincipalSeries s)
    (hf : f ∈ ⨆ n : ℕ, harmonicKType s n) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))) := by
  obtain ⟨I, hI⟩ := finite_band_of_mem s f hf
  letI (n : ℕ) : FiniteDimensional ℂ (harmonicKType s n) :=
    KPCplxHarmonicIntertwinerSpectrum.harmonicKType_finite s n
  apply Submodule.finiteDimensional_of_le (S₂ := I.sup (harmonicKType s))
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact finite_band_invariant s I k f hI

theorem harmonic_type_of_nonzero (s : ℝ)
    (U : Submodule ℂ (PrincipalSeries s)) (hU : IsKInvariant s U)
    (f : PrincipalSeries s) (hfU : f ∈ U)
    (hf : f ∈ ⨆ n : ℕ, harmonicKType s n) (hf0 : f ≠ 0) :
    ∃ n : ℕ, harmonicKType s n ≤ U := by
  let O := Submodule.span ℂ (Set.range (fun k : compactSubgroup => KPCplxPrincipalSeriesCharts.pi s k f))
  letI : FiniteDimensional ℂ O := finite_compact_orbit s f hf
  letI : T2Space (PrincipalSeries s) := principalSeries_t2 s
  letI : ContinuousSMul ℂ (PrincipalSeries s) :=
    (show WithSeminorms (chartSeminorm s) from ⟨rfl⟩).continuousSMul
  have hclosed : IsClosed (O : Set (PrincipalSeries s)) := O.closed_of_finiteDimensional
  have hOU : O ≤ U := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    exact hU k f hfU)
  obtain ⟨μ, hhaar, hprob⟩ := KPCplxHarmonicExtraction.exists_su2_probability_haar
  obtain ⟨a, hint, havg, htype, hlim⟩ :=
    KPCplxHarmonicExtraction.character_average_harmonic_expansion s μ hhaar hprob f
  have haU (n : ℕ) : a n ∈ U := by
    have hn := KPCplxHarmonicExtraction.character_average_mem_orbit_closure
      s μ hhaar hprob n f (a n) (hint n) (havg n)
    rw [hclosed.closure_eq] at hn
    exact hOU hn
  have hnonzero : ∃ n, a n ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hzero : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, a n)
        Filter.atTop (𝓝 (0 : PrincipalSeries s)) := by
      simpa only [hn, Finset.sum_const_zero] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : PrincipalSeries s))
          Filter.atTop (𝓝 (0 : PrincipalSeries s)))
    exact hf0 (tendsto_nhds_unique hlim hzero)
  obtain ⟨n, hn⟩ := hnonzero
  exact ⟨n, KPCplxHarmonicPropagation.harmonic_le_of_nonzero_vector
    s U hU n (a n) (haU n) (htype n) hn⟩

end DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeComplexHCExtraction

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.SignedDigitExpansion
section







noncomputable section
namespace DedekindZetaZeroFree.MomentSources
open scoped NumberField Classical Topology ENNReal
open NumberField MeasureTheory
open ThetaProfileHaarSheets ThetaSheetExactUnfolding
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def digitWeight (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) : ℂ :=
  ∏ p : ThetaDigitAverage.rowPrimes R.A m.val m.property,
    let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
    sexticFourierMask (ThetaBranch.residueCharacter R.A R.σ ⟨p.val, hp⟩)
      (Characters.psi R ⟨p.val, hp⟩) (ThetaDigitAverage.rowExponent R.A m.val p.val) (d p)

def digitParameter (m : ThetaReflectionData.Row R.A)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) : KPAdeles F :=
  ∑ p : ThetaDigitAverage.rowPrimes R.A m.val m.property,
    let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
    KPRationalAdelicSplitting.localAdele F (Sum.inr p.val)
      (-algebraMap (𝓞 F) (p.val.adicCompletion F)
        ((ThetaDigitAverage.residueLifts (ThetaDigitAverage.rowPrimes R.A m.val m.property)).lift p (d p)) /
        algebraMap F (p.val.adicCompletion F)
          (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A ⟨p.val, hp⟩) : F))

def signedArgument (m : ThetaReflectionData.Row R.A) (positive : Bool) (y : R.A.G)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) : Group R :=
  (if positive then 1 else KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12) *
    diagonal R y * KPRationalAdelicSplitting.pglN F R.A.zeta12 R.A.primitive_zeta12 (digitParameter R m d)

def signedDigits (Q : AdmissibleFlatSources R) (T : Realization R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (positive : Bool) (y : R.A.G) : ℂ :=
  ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
    digitWeight R m d * T.theta v (signedArgument R m positive y d)
def upperDigits (Q : AdmissibleFlatSources R) (T : Realization R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (positive : Bool) (y : R.A.G) : ℂ :=
  ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
    digitWeight R m d * upper R Q.dq (T.theta v) (signedArgument R m positive y d)

def weightedDigits (Q : AdmissibleFlatSources R) (T : Realization R Q) (P : Packet R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (positive : Bool) (y : R.A.G) : ℂ :=
  (if QuotientGroup.mk' R.A.sixthPowers y ∈ R.probe.correction.B then 1 else 0) *
    (P.branch v y)⁻¹ * signedDigits R Q T v m positive y
def weightedUpper (Q : AdmissibleFlatSources R) (T : Realization R Q) (P : Packet R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (positive : Bool) (y : R.A.G) : ℂ :=
  (if QuotientGroup.mk' R.A.sixthPowers y ∈ R.probe.correction.B then 1 else 0) *
    (P.branch v y)⁻¹ * upperDigits R Q T v m positive y

def quotientUpper (Q : AdmissibleFlatSources R) (T : Realization R Q) (P : Packet R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (positive : Bool)
    (l : PositiveAxis) (z : SheetQuotient R.A l) : ℂ :=
  weightedUpper R Q T P v m positive (Quotient.out z).val
def quotientTheta (Q : AdmissibleFlatSources R) (T : Realization R Q) (P : Packet R Q)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (positive : Bool)
    (l : PositiveAxis) (z : SheetQuotient R.A l) : ℂ :=
  weightedDigits R Q T P v m positive (Quotient.out z).val

def upperAverage (N : TraceHaarTransport R) (Q : AdmissibleFlatSources R)
    (T : Realization R Q) (P : Packet R Q) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (positive : Bool) (l : PositiveAxis) : ℂ := by
  letI := N.groupHaar_isHaar
  exact ∫ z, quotientUpper R Q T P v m positive l z
    ∂sheetQuotientHaar R.A P.v₀ N.groupHaar l

def mainTerm (N : TraceHaarTransport R) (Q : AdmissibleFlatSources R)
    (T : Realization R Q) (P : Packet R Q) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (positive : Bool) (Z : ℝ) : ℂ :=
  if hZ : 0 < Z then ∫ t : PositiveAxis, P.kernel t.val *
    upperAverage R N Q T P v m positive ⟨t.val / Z, div_pos t.property hZ⟩ ∂positiveHaar else 0

def thetaAverage (N : TraceHaarTransport R) (Q : AdmissibleFlatSources R)
    (T : Realization R Q) (P : Packet R Q) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (positive : Bool) (l : PositiveAxis) : ℂ := by
  letI := N.groupHaar_isHaar
  exact ∫ z, quotientTheta R Q T P v m positive l z
    ∂sheetQuotientHaar R.A P.v₀ N.groupHaar l

def smoothedTheta (N : TraceHaarTransport R) (Q : AdmissibleFlatSources R)
    (T : Realization R Q) (P : Packet R Q) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (positive : Bool) (Z : ℝ) : ℂ :=
  if hZ : 0 < Z then ∫ t : PositiveAxis, P.kernel t.val *
    thetaAverage R N Q T P v m positive ⟨t.val / Z, div_pos t.property hZ⟩ ∂positiveHaar else 0

structure DigitsDescent (N : TraceHaarTransport R) (Q : AdmissibleFlatSources R)
    (T : Realization R Q) (P : Packet R Q) : Prop where

  mask_frequency : ∀ (m : ThetaReflectionData.Row R.A) (a : Fˣ),
    (∀ p ∈ ThetaDigitAverage.rowPrimes R.A m.val m.property, p.valuation F (a : F) ≤ 1) →
    (∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
      digitWeight R m d * (adelicTraceCharacter F
        (algebraMap F (KPAdeles F) (a : F) * digitParameter R m d) : ℂ)) =
      ∏ p : ThetaDigitAverage.rowPrimes R.A m.val m.property,
        let hp := ((ThetaDigitAverage.rowPrimes_finite R.A m.val m.property).mem_toFinset.mp p.property).1
        sexticUnitPower (ThetaBranch.residueCharacter R.A R.σ ⟨p.val, hp⟩)
          (ThetaDigitAverage.rowExponent R.A m.val p.val) (ThetaBranch.unitResidue p.val a)
  theta_descent : ∀ v m b (γ : R.A.Gamma) y,
    signedDigits R Q T v m b (γ.val * y) = signedDigits R Q T v m b y
  upper_descent : ∀ v m b (γ : R.A.Gamma) y,
    upperDigits R Q T v m b (γ.val * y) = upperDigits R Q T v m b y
  weighted_theta_descent : ∀ v m b (γ : R.A.Gamma) y,
    weightedDigits R Q T P v m b (γ.val * y) = weightedDigits R Q T P v m b y
  weighted_upper_descent : ∀ v m b (γ : R.A.Gamma) y,
    weightedUpper R Q T P v m b (γ.val * y) = weightedUpper R Q T P v m b y
  weyl : ∀ v m y, signedDigits R Q T v m true y = signedDigits R Q T v m false y
  theta_integrable : ∀ v m b l, letI := N.groupHaar_isHaar;
    Integrable (quotientTheta R Q T P v m b l) (sheetQuotientHaar R.A P.v₀ N.groupHaar l)
  upper_integrable : ∀ v m b l, letI := N.groupHaar_isHaar;
    Integrable (quotientUpper R Q T P v m b l) (sheetQuotientHaar R.A P.v₀ N.groupHaar l)
  smoothing_integrable : ∀ v m b Z (hZ : 0 < Z), Integrable
    (fun t : PositiveAxis => P.kernel t.val * upperAverage R N Q T P v m b
      ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar

theorem DigitsDescent.quotientTheta_projection {N : TraceHaarTransport R}
    {Q : AdmissibleFlatSources R} {T : Realization R Q} {P : Packet R Q}
    (D : DigitsDescent R N Q T P) (v : R.A.UnitQuotient)
    (m : ThetaReflectionData.Row R.A) (b : Bool) (l : PositiveAxis) (y : Sheet R.A l) :
    quotientTheta R Q T P v m b l (sheetProjection R.A l y) =
      weightedDigits R Q T P v m b y.val := by
  unfold quotientTheta
  have h := Quotient.exact (Quotient.out_eq (sheetProjection R.A l y))
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  have hv := congrArg Subtype.val hγ
  change γ.val.val * y.val = (Quotient.out (sheetProjection R.A l y)).val at hv
  rw [← hv]
  exact D.weighted_theta_descent v m b ⟨γ.val.val, γ.property⟩ _

structure SameResidueProfiles (Q : AdmissibleFlatSources R) (T : Realization R Q)
    (P : Packet R Q) : Prop where
  smooth : ∀ v κ, ContDiff ℝ 2 (logProfile (T.H P v κ))
  bounds : ∀ B : ℝ, 0 < B → ∀ j : ℕ, j ≤ 2 → ∃ K : ℝ, 0 ≤ K ∧ ∀ v κ x, 0 < x →
    ‖iteratedDeriv j (logProfile (T.H P v κ)) (Real.log x)‖ ≤
      K * min (Real.rpow x (1 / 8)) (Real.rpow x (-B))
  finite_classes : Finite R.A.V
  absolute_sheet_jets : ∀ v κ (j : ℕ), j ≤ 2 → ∀ x : ℝ, 0 < x →
    letI : MeasurableSpace R.A.G1 := borel _;
    Integrable (fun y : R.A.G1 => iteratedDeriv j (fun t : ℝ =>
      T.sheetIntegrand P v κ (y.val * R.A.radialSection (Real.exp t) (Real.exp_pos t)))
        (Real.log x)) R.probe.domain.measure
  absolute_sheet_bounds : ∀ B : ℝ, 0 < B → ∀ j : ℕ, j ≤ 2 →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v κ x (hx : 0 < x),
      letI : MeasurableSpace R.A.G1 := borel _;
      (∫ y : R.A.G1, ‖iteratedDeriv j (fun t : ℝ =>
        T.sheetIntegrand P v κ (y.val * R.A.radialSection (Real.exp t) (Real.exp_pos t)))
          (Real.log x)‖ ∂(R.probe.domain.measure)) ≤
        K * min (Real.rpow x (1 / 8)) (Real.rpow x (-B))
  absolute_smoothing_jets : ∀ v κ (j : ℕ), j ≤ 2 → ∀ x : ℝ, 0 < x →
    Integrable (fun t : PositiveAxis => P.kernel t.val * iteratedDeriv j
      (fun z : ℝ => T.sheet P v κ ⟨Real.exp z / t.val, div_pos (Real.exp_pos z) t.property⟩)
      (Real.log x)) positiveHaar

def frequencyIntegrand (Q : AdmissibleFlatSources R) (T : Realization R Q)
    (v : R.A.UnitQuotient) (ξ : ThetaReflectionData.Frequency R.A)
    (g : Group R) (q : KPAdditiveQuotient F) : ℂ :=
  T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
    star (adelicTraceCharacter F
      (algebraMap F (KPAdeles F) ((Quotient.out ξ : Fˣ) : F) * Quotient.out q) : ℂ)

def frequencyValue (Q : AdmissibleFlatSources R) (T : Realization R Q)
    (v : R.A.UnitQuotient) (ξ : ThetaReflectionData.Frequency R.A) (g : Group R) : ℂ :=
  ∫ q, frequencyIntegrand R Q T v ξ g q ∂Q.dq

def orbitFrequencyIntegrand (Q : AdmissibleFlatSources R) (T : Realization R Q)
    (v : R.A.UnitQuotient) (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A)
    (g : Group R) (q : KPAdditiveQuotient F) : ℂ :=
  T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
    star (adelicTraceCharacter F (algebraMap F (KPAdeles F)
      (((Quotient.out i.1 : Fˣ) * i.2.val : Fˣ) : F) * Quotient.out q) : ℂ)
def orbitFrequencyValue (Q : AdmissibleFlatSources R) (T : Realization R Q)
    (v : R.A.UnitQuotient) (i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A)
    (g : Group R) : ℂ := ∫ q, orbitFrequencyIntegrand R Q T v i g q ∂Q.dq

structure ReverseAbsolute (N : TraceHaarTransport R) (Q : AdmissibleFlatSources R)
    (T : Realization R Q) (P : Packet R Q) : Prop where
  period_integrable : ∀ v ξ g, Integrable (frequencyIntegrand R Q T v ξ g) Q.dq
  orbit_period_integrable : ∀ v i g, Integrable (orbitFrequencyIntegrand R Q T v i g) Q.dq
  orbit_pregrouping : ∀ v (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z),
    letI := N.groupHaar_isHaar;
    Summable (fun i : ThetaReflectionData.Frequency R.A × ThetaReflectionData.rationalGamma R.A =>
      ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
        ∫ t : PositiveAxis, ∫ z : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
          ‖P.kernel t.val * digitWeight R m d *
            orbitFrequencyValue R Q T v i (signedArgument R m b z.val d)‖
          ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar ⟨t.val / Z, div_pos t.property hZ⟩
          ∂positiveHaar)
  pregrouping : ∀ v (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z),
    letI := N.groupHaar_isHaar;
    Summable (fun ξ : ThetaReflectionData.Frequency R.A =>
      ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
        ∫ t : PositiveAxis, ∫ z : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
          ‖P.kernel t.val * digitWeight R m d *
            frequencyValue R Q T v ξ (signedArgument R m b z.val d)‖
          ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar ⟨t.val / Z, div_pos t.property hZ⟩
          ∂positiveHaar)
  orbit_smoothing_integrable : ∀ v (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z),
    ∀ i d, letI := N.groupHaar_isHaar;
    Integrable (fun t : PositiveAxis =>
      ∫ z : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
        ‖P.kernel t.val * digitWeight R m d * orbitFrequencyValue R Q T v i
          (signedArgument R m b z.val d)‖
        ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar
  orbit_sheet_integrable : ∀ v (m : ThetaReflectionData.Row R.A) b i d (l : PositiveAxis),
    letI := N.groupHaar_isHaar;
    Integrable (fun z : Sheet R.A l => ‖digitWeight R m d *
      orbitFrequencyValue R Q T v i (signedArgument R m b z.val d)‖)
      (pregroupingSheetHaar R.A P.v₀ N.groupHaar l)
  smoothing_integrable : ∀ v (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ) (hZ : 0 < Z),
    ∀ ξ d, letI := N.groupHaar_isHaar;
    Integrable (fun t : PositiveAxis =>
      ∫ z : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
        ‖P.kernel t.val * digitWeight R m d * frequencyValue R Q T v ξ
          (signedArgument R m b z.val d)‖
        ∂pregroupingSheetHaar R.A P.v₀ N.groupHaar ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar
  joint_integrable : ∀ v (m : ThetaReflectionData.Row R.A) (b : Bool) (Z : ℝ), 0 < Z →
    ∀ (ξ : ThetaReflectionData.Frequency R.A)
      (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)),
    letI := N.groupHaar_isHaar;
    ∀ l : PositiveAxis, Integrable
      (fun z : Sheet R.A l => ‖digitWeight R m d *
        frequencyValue R Q T v ξ (signedArgument R m b z.val d)‖)
      (pregroupingSheetHaar R.A P.v₀ N.groupHaar l)

  orbit_product_integrable : ∀ v (m : ThetaReflectionData.Row R.A) b Z (hZ : 0 < Z) i d,
    letI := N.groupHaar_isHaar;
    Integrable (fun p : PositiveAxis × R.A.G1 =>
      P.kernel p.1.val * digitWeight R m d * orbitFrequencyValue R Q T v i
        (signedArgument R m b (sheetTranslation R.A P.v₀
          ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val d))
      (positiveHaar.prod ((kernelHaar R.A P.v₀ N.groupHaar).restrict (pregroupingDomain R.A).carrier))
  product_integrable : ∀ v (m : ThetaReflectionData.Row R.A) b Z (hZ : 0 < Z) ξ d,
    letI := N.groupHaar_isHaar;
    Integrable (fun p : PositiveAxis × R.A.G1 =>
      P.kernel p.1.val * digitWeight R m d * frequencyValue R Q T v ξ
        (signedArgument R m b (sheetTranslation R.A P.v₀
          ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val d))
      (positiveHaar.prod ((kernelHaar R.A P.v₀ N.groupHaar).restrict (pregroupingDomain R.A).carrier))

def BothUpperZero (N : TraceHaarTransport R) (Q : AdmissibleFlatSources R)
    (T : Realization R Q) (P : Packet R Q) : Prop :=
  ∀ v m b l, upperAverage R N Q T P v m b l = 0

structure SignedUnfolding (N : TraceHaarTransport R) (Q : AdmissibleFlatSources R)
    (T : Realization R Q) (P : Packet R Q) where
  Ur : Finset R.A.Rˣ
  units : ActualRowTransfer.UnitRepresentatives R.A Ur
  row_class : R.A.Rˣ → R.A.UnitQuotient
  forward_smoothing_integrable : ∀ u ∈ Ur, ∀ h d : R.A.Exterior,
    Powerful h.val → Squarefree d.val → h.val ⊔ d.val = ⊤ → ∀ Z (hZ : 0 < Z),
    Integrable (fun t : PositiveAxis => P.kernel t.val *
      thetaAverage R N Q T P (row_class u) (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d)
        true ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar
  reverse_smoothing_integrable : ∀ u ∈ Ur, ∀ h d : R.A.Exterior,
    Powerful h.val → Squarefree d.val → h.val ⊔ d.val = ⊤ → ∀ Z (hZ : 0 < Z),
    Integrable (fun t : PositiveAxis => P.kernel t.val *
      thetaAverage R N Q T P (row_class u) (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d)
        false ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar
  forward_unfolding : ∀ u ∈ Ur, ∀ h d : R.A.Exterior,
    Powerful h.val → Squarefree d.val → h.val ⊔ d.val = ⊤ → ∀ Z, 0 < Z →
    ThetaReflectionData.forwardB R.A R.probe.coefficients
      (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) Z =
    smoothedTheta R N Q T P (row_class u) (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) true Z -
      mainTerm R N Q T P (row_class u) (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) true Z
  reverse_unfolding : ∀ u ∈ Ur, ∀ h d : R.A.Exterior,
    Powerful h.val → Squarefree d.val → h.val ⊔ d.val = ⊤ → ∀ Z, 0 < Z →
    RMSeparatedExpansion.expansion R.A R.probe.allowed R.probe.unitReps R.σ
      (Characters.psi R) (Characters.L R (row_class u)) (T.H P (row_class u)) h d Z =
    smoothedTheta R N Q T P (row_class u) (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) false Z -
      mainTerm R N Q T P (row_class u) (ActualRowTransfer.dyadicRow R.A R.probe.coefficients u h d) false Z

structure CertifiedPacket where
  aligned : RootAligned R
  transport : TraceHaarTransport R
  sources : AdmissibleFlatSources R
  realization : Realization R sources
  factorization : SourceFactorization R sources realization
  localHaarTransport : ∀ q, transport.finiteHaar q =
    ENNReal.ofReal (PoissonS.integerVolume F q) • (factorization.finiteData q).haar
  exterior : ExteriorCoefficients R sources realization factorization
  packet : Packet R sources
  forward : ForwardIdentity R sources realization packet
  constantTerm : ResidualConstantTerm R sources realization
  mellin : MellinGaussian R transport sources packet
  descent : DigitsDescent R transport sources realization packet
  profiles : SameResidueProfiles R sources realization packet
  absolute : ReverseAbsolute R transport sources realization packet
  upperZero : BothUpperZero R transport sources realization packet
  unfolding : SignedUnfolding R transport sources realization packet

end DedekindZetaZeroFree.MomentSources

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.IntegrabilityAndResidueLimits
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : AdmissibleFlatSources R}

theorem theta_orbit_continuous (T : Realization R Q) (v : R.A.UnitQuotient)
    (g : Group R) :
    Continuous (fun q : KPAdditiveQuotient F => T.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) :=
  CompactPeriodAnalyticity.CompactPeriod.cleared_integrand_continuous T v 0
    (Metric.mem_ball_self T.radius_pos) g

theorem trace_weight_continuous :
    Continuous (fun q : KPAdditiveQuotient F =>
      star (adelicTraceQuotientCharacter F q : ℂ)) :=
  continuous_star.comp (continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F))

theorem theta_period_integrable (T : Realization R Q) (v : R.A.UnitQuotient)
    (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => T.theta v
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  exact ((theta_orbit_continuous T v g).mul trace_weight_continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem sameResidue_orbit_continuous (T : Realization R Q) {f : Functions R}
    (hf : f ∈ sameResidueModule T) (g : Group R) :
    Continuous (fun q : KPAdditiveQuotient F => f
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover
      F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  apply (QuotientAddGroup.isOpenQuotientMap_mk
    (N := AdeleRing.principalSubgroup (𝓞 F) F)).continuous_comp_iff.mp
  convert hf.2.1.comp
    ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
      F R.A.zeta12 R.A.primitive_zeta12).mul (continuous_const (y := g))) using 1
  funext a
  obtain ⟨r, he⟩ := QuotientAddGroup.mk_out_eq_add
    (AdeleRing.principalSubgroup (𝓞 F) F) a
  obtain ⟨t, ht⟩ := r.property
  change f (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
    (Quotient.out (QuotientAddGroup.mk a : KPAdditiveQuotient F)) * g) = _
  rw [he, ← ht, add_comm, KPGlobalTorusFunctionData.N_add, mul_assoc,
    ← KPLiteralExceptionalResidue.rationalLift_unipotent, hf.2.2.1]
  rfl

theorem sameResidue_period_integrable (T : Realization R Q) {f : Functions R}
    (hf : f ∈ sameResidueModule T) (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => f
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  exact ((sameResidue_orbit_continuous T hf g).mul trace_weight_continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end DedekindZetaZeroFree.FourierContinuation

end

section

noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : AdmissibleFlatSources R}

def translateSpan (T : Realization R Q) : Submodule ℂ (Functions R) :=
  Submodule.span ℂ {f : Functions R | ∃ v a,
    f = KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a (T.theta v)}

theorem translateSpan_orbit_continuous (T : Realization R Q) {f : Functions R}
    (hf : f ∈ translateSpan T) (g : Group R) :
    Continuous (fun q : KPAdditiveQuotient F => f
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, a, rfl⟩ := hf
    change Continuous (fun q : KPAdditiveQuotient F => T.theta v
      ((KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) * a))
    simpa only [mul_assoc] using theta_orbit_continuous T v (g * a)
  | zero => exact continuous_const
  | add f h _ _ hf hh => exact hf.add hh
  | smul c f _ hf => exact continuous_const.smul hf

theorem translateSpan_period_integrable (T : Realization R Q) {f : Functions R}
    (hf : f ∈ translateSpan T) (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => f
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  exact ((translateSpan_orbit_continuous T hf g).mul trace_weight_continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def orbit (T : Realization R Q) (g : Group R) :
    translateSpan T →ₗ[ℂ] C(KPAdditiveQuotient F, ℂ) where
  toFun f := ⟨fun q => f.val
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g),
    translateSpan_orbit_continuous T f.property g⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def period (T : Realization R Q) (g : Group R) : translateSpan T →ₗ[ℂ] ℂ where
  toFun f := MomentSources.fourier R Q.dq f.val g
  map_add' f h := by
    unfold MomentSources.fourier
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (translateSpan_period_integrable T f.property g)
      (translateSpan_period_integrable T h.property g)
  map_smul' c f := by
    unfold MomentSources.fourier
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact integral_const_mul c _

theorem cleared_period_integrable (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => T.cleared v s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  exact ((CompactPeriodAnalyticity.CompactPeriod.cleared_integrand_continuous T v s hs g).mul
    trace_weight_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem fourier_cleared_continuousOn (T : Realization R Q) (v : R.A.UnitQuotient)
    (g : Group R) :
    ContinuousOn (fun s => MomentSources.fourier R Q.dq (T.cleared v s) g)
      (Metric.ball (0 : ℂ) T.radius) := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun s : Metric.ball (0 : ℂ) T.radius => ∫ q : KPAdditiveQuotient F,
    T.cleared v s.val
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ) ∂Q.dq)
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
  · exact ((CompactPeriodAnalyticity.CompactPeriod.cleared_quotient_joint_continuous T v g).mul
      (trace_weight_continuous.comp continuous_snd)).continuousOn
  · intro p q hp hq
    exact False.elim (hq (Set.mem_univ q))

theorem fourier_cleared_tendsto_zero (T : Realization R Q) (v : R.A.UnitQuotient)
    (g : Group R) :
    Filter.Tendsto (fun s => MomentSources.fourier R Q.dq (T.cleared v s) g) (nhds (0 : ℂ))
      (nhds (MomentSources.fourier R Q.dq (T.theta v) g)) :=
  ((fourier_cleared_continuousOn T v g 0 (Metric.mem_ball_self T.radius_pos)).continuousAt
    (Metric.ball_mem_nhds (0 : ℂ) T.radius_pos))

def sameResidueOrbit (T : Realization R Q) (g : Group R) :
    sameResidueModule T →ₗ[ℂ] C(KPAdditiveQuotient F, ℂ) where
  toFun f := ⟨fun q => f.val
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g),
    sameResidue_orbit_continuous T f.property g⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

end DedekindZetaZeroFree.FourierContinuation

end
end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.SignedTraceUniformizer
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.TraceHaarTransport
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

 theorem divided_negative_trace (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) (t : 𝓞 F) :
    MomentSources.Characters.psi R p (Ideal.Quotient.mk p.val.asIdeal t) =
      (ResidueTrace.localTraceCharacter p.val
        (algebraMap F (p.val.adicCompletion F)
          (-((t : F) / (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)))) : ℂ) := by
  let I := ThetaBranch.primeIdeal R.A p
  let a := R.probe.allowed.generator I
  obtain ⟨b, hb⟩ := R.probe.allowed.generates I
  have hh := R.A.residueTraceCharacter_prime_local R.traceBad R.probe.allowed.B I p.val rfl
    b hb.1 a hb.2 (R.probe.allowed.allowed I) (algebraMap (𝓞 F) R.A.R t)
  rw [R.A.residueTraceCharacter_apply] at hh
  rw [MomentSources.Characters.psi_apply R, PrincipalMellinSource.additiveCharacter_eq_fieldTrace]
  apply congrArg (fun z : Circle => (z : ℂ))
  have ht : ((algebraMap (𝓞 F) R.A.R t) : F) = (t : F) :=
    IsScalarTower.algebraMap_apply (𝓞 F) R.A.R F t
  rw [ht, ← hb.2] at hh
  exact hh

 theorem generator_norm (R : PrincipalMellin.ActualRecipe S η)
    (p : ThetaBranch.ExteriorPrime R.A) :
    ‖algebraMap F (p.val.adicCompletion F)
      (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)‖ =
      (R.A.exteriorNorm (ThetaBranch.primeIdeal R.A p))⁻¹ := by
  obtain ⟨r, hr, he⟩ := R.probe.allowed.generates (ThetaBranch.primeIdeal R.A p)
  have hv := SIntegerLocalization.generator_completion_valuation R.A.Sf
    (ThetaBranch.primeIdeal R.A p).val (ThetaBranch.primeIdeal R.A p).property.1
    r hr.1 hr.2 _ he p.val p.property
  have hi : idealPrimeExponent p.val.asIdeal (ThetaBranch.primeIdeal R.A p).val = 1 := by
    simp [ThetaBranch.primeIdeal, idealPrimeExponent,
      UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible]
  rw [hi] at hv
  rw [FinitePlace.norm_def, hv]
  simp [SArithmeticData.exteriorNorm, ThetaBranch.primeIdeal,
    WithZeroMulInt.toNNReal_neg_apply, idealNorm]

 def signedUniformizer (R : PrincipalMellin.ActualRecipe S η) :
    MomentSources.SignedUniformizerTransport R where
  uniformizer p := -(Units.map (algebraMap F (p.val.adicCompletion F)).toMonoidHom
    (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)))
  uniformizer_norm p := by simpa using generator_norm R p
  witnessPsi := MomentSources.Characters.psi R
  witnessPsi_trace p t := by
    rw [divided_negative_trace R p t]
    congr 1
    have he := IsScalarTower.algebraMap_apply (𝓞 F) F (p.val.adicCompletion F) t
    simp only [map_neg, map_div₀, div_neg, Units.val_neg, Units.coe_map]
    rw [← he]
    rfl
  delta _ := 1
  delta_actual p t ht := by
    have hm : t - 1 ∈ p.val.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_one, ht]; simp)
    have hz : algebraMap F (p.val.adicCompletion F)
        (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F) ≠ 0 :=
      (map_ne_zero (algebraMap F (p.val.adicCompletion F))).mpr
        (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p)).ne_zero
    change ‖algebraMap (𝓞 F) (p.val.adicCompletion F) t +
      -(algebraMap F (p.val.adicCompletion F)
        (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)) /
      algebraMap F (p.val.adicCompletion F)
        (R.probe.allowed.generator (ThetaBranch.primeIdeal R.A p) : F)‖ < 1
    rw [neg_div, div_self hz, ← sub_eq_add_neg, ← map_one (algebraMap (𝓞 F) _), ← map_sub]
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F (p.val.adicCompletion F),
      Valued.toNormedField.norm_lt_one_iff]
    change Valued.v (((t - 1 : 𝓞 F) : F) : p.val.adicCompletion F) < 1
    rw [HeightOneSpectrum.adicCompletion.valued_coe]
    exact (p.val.valuation_lt_one_iff_mem (K := F) (t - 1)).mpr hm
  signed_shift _ := by ext x; simp [AddChar.mulShift_apply]
end DedekindZetaZeroFree.TraceHaarTransport

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.BalancedSectionDisintegration
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical ENNReal
open NumberField MeasureTheory IsDedekindDomain
namespace DedekindZetaZeroFree.TraceHaarTransport
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _
local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩
local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _

local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf)ˣ := by
  constructor
  change (borel (SLocalProduct F A.Sf)).comap Units.val = borel _
  rw [← borel_comap, ← (ProbeSheet.units_val_isEmbedding A).isInducing.eq_induced]

def balancedSplit (A : SArithmeticData F)
    (p : ThetaProfileHaarSheets.PositiveAxis × A.G1) : A.G :=
  p.2.val * A.radialSection p.1.val p.1.property

theorem continuous_balancedSplit (A : SArithmeticData F) : Continuous (balancedSplit A) := by
  exact (continuous_subtype_val.comp continuous_snd).mul
    (A.continuous_radialSection.comp continuous_fst)

def sectionRatio (A : SArithmeticData F) (v : InfinitePlace F)
    (x : ThetaProfileHaarSheets.PositiveAxis) : A.G1 :=
  ⟨ThetaProfileHaarSheets.normSection A v x / A.radialSection x.val x.property, by
    change A.norm _ = 1
    rw [ProbeSheet.norm_div, ThetaProfileHaarSheets.norm_normSection,
      A.norm_radialSection, div_self x.property.ne']⟩

theorem split_ratio (A : SArithmeticData F) (v : InfinitePlace F)
    (x : ThetaProfileHaarSheets.PositiveAxis) (z : A.G1) :
    ThetaProfileHaarSheets.normSplit A v (x,z) = balancedSplit A (x,z * sectionRatio A v x) := by
  change _ * z.val = (z.val * (_ / _)) * _
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem map_balancedSplit (A : SArithmeticData F) (v : InfinitePlace F)
    (dt : Measure A.G1) [dt.IsHaarMeasure] :
    Measure.map (balancedSplit A) (ThetaProfileHaarSheets.positiveHaar.prod dt) =
      Measure.map (ThetaProfileHaarSheets.normSplit A v)
        (ThetaProfileHaarSheets.positiveHaar.prod dt) := by
  letI := ProbeSheet.secondCountable_G1 A
  letI := ProbeSheet.locallyCompact_G1 A
  ext s hs
  rw [Measure.map_apply (continuous_balancedSplit A).measurable hs,
    Measure.map_apply (f := ThetaProfileHaarSheets.normSplit A v)
      (ThetaProfileHaarSheets.normSplit A v).toHomeomorph.measurable hs]
  have hn : Measurable (fun p => ThetaProfileHaarSheets.normSplit A v p) :=
    (ThetaProfileHaarSheets.normSplit A v).toHomeomorph.measurable
  rw [← lintegral_indicator_one (hs.preimage (continuous_balancedSplit A).measurable),
    ← lintegral_indicator_one (hs.preimage hn)]
  change (∫⁻ p, (balancedSplit A ⁻¹' s).indicator
      (fun _ => (1 : ℝ≥0∞)) p ∂ThetaProfileHaarSheets.positiveHaar.prod dt) =
    (∫⁻ p, ((fun p => ThetaProfileHaarSheets.normSplit A v p) ⁻¹' s).indicator
      (fun _ => (1 : ℝ≥0∞)) p ∂ThetaProfileHaarSheets.positiveHaar.prod dt)
  have h1 : Measurable ((balancedSplit A ⁻¹' s).indicator
      (fun _ : ThetaProfileHaarSheets.PositiveAxis × A.G1 => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hs.preimage (continuous_balancedSplit A).measurable)
  have h2 : Measurable (((fun p => ThetaProfileHaarSheets.normSplit A v p) ⁻¹' s).indicator
      (fun _ : ThetaProfileHaarSheets.PositiveAxis × A.G1 => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hs.preimage hn)
  rw [lintegral_prod (μ := ThetaProfileHaarSheets.positiveHaar) (ν := dt) _ h1.aemeasurable,
    lintegral_prod (μ := ThetaProfileHaarSheets.positiveHaar) (ν := dt) _ h2.aemeasurable]
  apply lintegral_congr
  intro x
  simpa only [Set.indicator_apply, Set.mem_preimage, split_ratio] using
    (lintegral_mul_right_eq_self (μ := dt)
      (fun z => s.indicator (fun _ => (1 : ℝ≥0∞)) (balancedSplit A (x,z)))
      (sectionRatio A v x)).symm

 theorem positiveHaar_map_radial :
    Measure.map (Subtype.val : ThetaProfileHaarSheets.PositiveAxis → ℝ)
      ThetaProfileHaarSheets.positiveHaar = ProbeSheet.radialMeasure := by
  rw [ThetaProfileHaarSheets.positiveHaar_map_val, ProbeSheet.radialMeasure,
    restrict_withDensity measurableSet_Ioi]
  simp only [one_div]

theorem balanced_probe_map (R : PrincipalMellin.ActualRecipe S η) :
    Measure.map (ProbeSheet.localUnits R.A)
      (Measure.map (balancedSplit R.A)
        (ThetaProfileHaarSheets.positiveHaar.prod R.probe.domain.measure)) =
      R.probe.multiplicativeMeasure := by
  letI := ProbeSheet.secondCountable_G1 R.A
  letI := ProbeSheet.locallyCompact_G1 R.A
  letI : R.probe.domain.measure.IsHaarMeasure := R.probe.domain.haar
  have hm : Measure.map (Prod.map (Subtype.val : ThetaProfileHaarSheets.PositiveAxis → ℝ) id)
      (ThetaProfileHaarSheets.positiveHaar.prod R.probe.domain.measure) =
      ProbeSheet.radialMeasure.prod R.probe.domain.measure := by
    rw [← Measure.map_prod_map _ _ continuous_subtype_val.measurable measurable_id,
      positiveHaar_map_radial, Measure.map_id]
  rw [R.normalization.disintegration, ← hm,
    Measure.map_map (ProbeSheet.measurable_sheetPoint R.A) (by fun_prop),
    Measure.map_map (ProbeSheet.continuous_localUnits R.A).measurable
      (continuous_balancedSplit R.A).measurable]
  congr 1
  funext p
  simp [balancedSplit, ProbeSheet.sheetPoint, ProbeSheet.ell, p.1.property, map_mul]

 theorem section_integral (R : PrincipalMellin.ActualRecipe S η)
    (x : ThetaProfileHaarSheets.PositiveAxis) (z : R.A.G1) (f : R.A.G → ℂ)
    (hf : Integrable (fun y : R.A.G1 => f (y.val * R.A.radialSection x.val x.property))
      R.probe.domain.measure) :
    (MeasureTheory.integral R.probe.domain.measure
      (fun y : R.A.G1 => f (y.val * z.val * R.A.radialSection x.val x.property))) =
    MeasureTheory.integral R.probe.domain.measure
      (fun y : R.A.G1 => f (y.val * R.A.radialSection x.val x.property)) := by
  letI := ProbeSheet.secondCountable_G1 R.A
  letI := ProbeSheet.locallyCompact_G1 R.A
  letI : R.probe.domain.measure.IsHaarMeasure := R.probe.domain.haar
  have _hi := hf.comp_mul_right (μ := R.probe.domain.measure) z
  exact integral_mul_right_eq_self (μ := R.probe.domain.measure)
    (fun y : R.A.G1 => f (y.val * R.A.radialSection x.val x.property)) z

 theorem finite_trace_mass (p : KPFinitePlace F) :
    localNormalizedHaar F p {x | ‖x‖ ≤ 1} = ENNReal.ofReal (PoissonS.integerVolume F p) := by
  have h := (ProbeFourierPoissonFoundation.productHaar_normalization F {p}).2.1 ⟨p, by simp⟩
  exact h

theorem probe_polar_factors (R : PrincipalMellin.ActualRecipe S η) :
    ∃ (μ : ∀ p : R.A.Sf, Measure (p.val.adicCompletion F)ˣ)
      (ν : InfinitePlace F → Measure Circle),
      (∀ p, (μ p).IsHaarMeasure) ∧ (∀ w, (ν w).IsHaarMeasure) ∧
      ∀ v : InfinitePlace F,
        Measure.map (ThetaProfileHaarSheets.normSplit R.A v)
          (ThetaProfileHaarSheets.positiveHaar.prod R.probe.domain.measure) =
          ThetaPositiveSheetMellin.productHaar R.A μ ν := by
  letI : R.probe.multiplicativeMeasure.IsHaarMeasure := R.probe.multiplicativeHaar
  letI : R.probe.domain.measure.IsHaarMeasure := R.probe.domain.haar
  obtain ⟨μ, ν, hμ, hν, he⟩ :=
    ProbeHaarFactorization.exists_productHaar_localUnits_eq R.A R.probe.multiplicativeMeasure
  refine ⟨μ, ν, hμ, hν, ?_⟩
  intro v
  rw [← map_balancedSplit R.A v]
  apply (ProbeSheet.localUnitsContinuous R.A).toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective
  exact (balanced_probe_map R).trans he.symm

end DedekindZetaZeroFree.TraceHaarTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.PureTensorDetection
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : AdmissibleFlatSources R}

section Core
variable (T : Realization R Q) (M : ∀ q, LocalImageData R q)
variable (e : ∀ p, actualLocal R M p) (bad : Finset (KPHilbert.Place F))
variable (A : RestrictedTensorSimple.Core (actualLocal R M) e bad →ₗ[ℂ] Functions R)
variable (hA : ∀ x, A x ∈ translateSpan T)

def coreIntoSpan : RestrictedTensorSimple.Core (actualLocal R M) e bad →ₗ[ℂ] translateSpan T :=
  A.codRestrict (translateSpan T) hA

def corePeriod (g : Group R) :
    RestrictedTensorSimple.Core (actualLocal R M) e bad →ₗ[ℂ] ℂ :=
  (period T g).comp (coreIntoSpan T M e bad A hA)

@[simp] theorem corePeriod_apply (g : Group R)
    (x : RestrictedTensorSimple.Core (actualLocal R M) e bad) :
    corePeriod T M e bad A hA g x = MomentSources.fourier R Q.dq (A x) g := rfl

end Core

theorem exists_detected_pure {J : Type*} [Fintype J] {V : J → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (L : PiTensorProduct ℂ V →ₗ[ℂ] ℂ) (z : PiTensorProduct ℂ V)
    (hz : L z ≠ 0) : ∃ x : ∀ j, V j, L (PiTensorProduct.tprod ℂ x) ≠ 0 := by
  by_contra hn
  have hzero : ∀ x : ∀ j, V j, L (PiTensorProduct.tprod ℂ x) = 0 := by
    simpa only [not_exists, not_not] using hn
  have hall : ∀ w : PiTensorProduct ℂ V, L w = 0 := by
    intro w
    induction w using PiTensorProduct.induction_on with
    | smul_tprod c x => simp only [map_smul, hzero x, smul_zero]
    | add z w hz hw => simp only [map_add, hz, hw, add_zero]
  exact hz (hall z)

end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ResidueSphericality
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : AdmissibleFlatSources R}

theorem cleared_eq_of_chamber_eq (T : Realization R Q) (v : R.A.UnitQuotient)
    (a b : Group R)
    (hab : ∀ s : ℂ, (1 / 3 : ℝ) < s.re → T.E v s a = T.E v s b)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) :
    T.cleared v s a = T.cleared v s b := by
  have hopen : IsOpen {z : ℂ | (1 : ℝ) / 3 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1 : ℂ) ∈ {z : ℂ | (1 : ℝ) / 3 < z.re} := by norm_num
  have htop : meromorphicOrderAt (fun z => T.E v z a - T.E v z b) 1 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h1)] with z hz
    exact sub_eq_zero.mpr (hab z hz)
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) T.radius := Metric.mem_ball_self T.radius_pos
  have htop0 := ((T.meromorphic v a).sub (T.meromorphic v b)).meromorphicOrderAt_eq_top_of_isPreconnected
    KPContinuation.spectralDomain_isConnected.isPreconnected
    (KPContinuation.convergenceHalfPlane_subset_spectralDomain h1) (T.disc_domain hz) htop
  have hcleared : (fun z => T.cleared v z a) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => T.cleared v z b) := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop0,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) T.radius_pos), self_mem_nhdsWithin]
      with z he hz hz0
    have ha := congrFun (T.clears v z hz hz0) a
    have hb := congrFun (T.clears v z hz hz0) b
    simp only [Pi.smul_apply, smul_eq_mul] at ha hb
    change T.E v z a - T.E v z b = 0 at he
    rw [ha, hb, sub_eq_zero.mp he]
  have ha := T.analytic v a
  have hb := T.analytic v b
  have he := ((ha 0 hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hb 0 hz).continuousAt).mp hcleared
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball (0 : ℂ) T.radius).isPreconnected
    hz he hs

theorem cleared_exterior_spherical (T : Realization R Q) (v : R.A.UnitQuotient)
    (p : KPFinitePlace F) (hp : p ∉ R.A.Sf)
    (k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (hk : k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (g : Group R) :
    T.cleared v s (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        T.cleared v s g := by
  apply cleared_eq_of_chamber_eq T v _ g _ s hs
  intro z hz
  rw [T.chamber v z hz, T.chamber v z hz]
  unfold KPLiteralRaw.eisenstein
  apply tsum_congr
  intro c
  rw [← mul_assoc]
  exact Q.exterior_spherical v z p hp k hk _

theorem theta_exterior_spherical (T : Realization R Q) (v : R.A.UnitQuotient)
    (p : KPFinitePlace F) (hp : p ∉ R.A.Sf)
    (k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (hk : k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p))
    (g : Group R) :
    T.theta v (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) k)) =
        T.theta v g :=
  cleared_exterior_spherical T v p hp k hk 0 (Metric.mem_ball_self T.radius_pos) g

end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FourierPeriodExtraction
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : AdmissibleFlatSources R}

theorem continued_period_integrable (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (hne : s ≠ 0) (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => T.E v s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  have hi := (cleared_period_integrable T v s hs g).const_mul s⁻¹
  rw [T.clears v s hs hne] at hi
  simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] using hi

theorem fourier_clearing (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (hne : s ≠ 0) (g : Group R) :
    fourier R Q.dq (T.cleared v s) g = s * fourier R Q.dq (T.E v s) g := by
  have _hi := continued_period_integrable T v s hs hne g
  rw [T.clears v s hs hne]
  unfold MomentSources.fourier
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul s _

theorem fourier_residue_tendsto (T : Realization R Q) (v : R.A.UnitQuotient) (g : Group R) :
    Tendsto (fun s : ℂ => s * fourier R Q.dq (T.E v s) g) (nhdsWithin 0 {0}ᶜ)
      (nhds (fourier R Q.dq (T.theta v) g)) := by
  have he : (fun s : ℂ => s * fourier R Q.dq (T.E v s) g) =ᶠ[nhdsWithin 0 {0}ᶜ]
      (fun s => fourier R Q.dq (T.cleared v s) g) := by
    have hb : ∀ᶠ s : ℂ in nhdsWithin 0 {0}ᶜ, s ∈ Metric.ball (0 : ℂ) T.radius :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) T.radius_pos)
    have hn : ∀ᶠ s : ℂ in nhdsWithin 0 {0}ᶜ, s ∈ ({0}ᶜ : Set ℂ) := self_mem_nhdsWithin
    filter_upwards [hb, hn] with s hs hn
    exact (fourier_clearing T v s hs (by simpa using hn) g).symm
  exact ((fourier_cleared_tendsto_zero T v g).mono_left nhdsWithin_le_nhds).congr' he.symm

end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.RootTranslationCovariance
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
variable {Q : AdmissibleFlatSources R}

theorem fourier_left_root (μ : Measure (KPAdditiveQuotient F)) [μ.IsAddHaarMeasure]
    (θ : Functions R)
    (hθ : ∀ (t : F) (g : Group R), θ
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (algebraMap F (KPAdeles F) t) * g) = θ g)
    (a : KPAdeles F) (g : Group R)
    (_hi : Integrable (fun q => θ
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (Quotient.out q) * g) * star (adelicTraceQuotientCharacter F q : ℂ)) μ) :
    fourier R μ θ (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 a * g) =
      (adelicTraceQuotientCharacter F (QuotientAddGroup.mk a) : ℂ) * fourier R μ θ g := by
  let f : KPAdditiveQuotient F → ℂ := fun q => θ
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)
  have hrep (b : KPAdeles F) : f (QuotientAddGroup.mk b) = θ
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 b * g) := by
    have hout : (QuotientAddGroup.mk (Quotient.out
        (QuotientAddGroup.mk b : KPAdditiveQuotient F)) : KPAdditiveQuotient F) =
        QuotientAddGroup.mk b := Quotient.out_eq _
    obtain ⟨t, ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hout
    have hb : Quotient.out (QuotientAddGroup.mk b : KPAdditiveQuotient F) =
        algebraMap F (KPAdeles F) t + b := by rw [ht]; abel
    dsimp [f]
    rw [hb, KPGlobalTorusFunctionData.N_add, mul_assoc, hθ]
  let b : KPAdditiveQuotient F := QuotientAddGroup.mk a
  have hshift (q : KPAdditiveQuotient F) : θ
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 a * g)) = f (q + b) := by
    have hq : q + b = (QuotientAddGroup.mk (Quotient.out q + a) : KPAdditiveQuotient F) := by
      rw [QuotientAddGroup.mk_add]
      exact congrArg (fun z : KPAdditiveQuotient F => z + b) (Quotient.out_eq q).symm
    rw [hq, hrep, KPGlobalTorusFunctionData.N_add, mul_assoc]
  let χ := adelicTraceQuotientCharacter F
  have hχ (q : KPAdditiveQuotient F) : star (χ q : ℂ) =
      (χ b : ℂ) * star (χ (q + b) : ℂ) := by
    rw [AddChar.map_add_eq_mul, Circle.coe_mul, star_mul]
    have hcancel : (χ b : ℂ) * star (χ b : ℂ) = 1 := by
      change (χ b : ℂ) * (starRingEnd ℂ) (χ b : ℂ) = 1
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    calc
      star (χ q : ℂ) = 1 * star (χ q : ℂ) := (one_mul _).symm
      _ = _ := by rw [← hcancel]; ring
  change (∫ q : KPAdditiveQuotient F, θ
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 a * g)) *
      star (χ q : ℂ) ∂μ) = (χ b : ℂ) * ∫ q, f q * star (χ q : ℂ) ∂μ
  calc
    _ = ∫ q : KPAdditiveQuotient F, (χ b : ℂ) *
        (f (q + b) * star (χ (q + b) : ℂ)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with q
      rw [hshift q, hχ q]
      ring
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun z : ℂ => (χ b : ℂ) * z)
        (integral_add_right_eq_self (μ := μ)
          (fun q : KPAdditiveQuotient F => f q * star (χ q : ℂ)) b)

theorem finite_root_injection (q : KPFinitePlace F) (t : q.adicCompletion F) :
    KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
        (Sum.inr q) (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t)) =
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t) := by
  exact (congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12
    R.A.primitive_zeta12) (KPRationalAdelicSplitting.N_local F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr q) t)).symm

end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ExteriorLineDetection
section







noncomputable section
open scoped Classical TensorProduct
namespace DedekindZetaZeroFree.KPFrozenDetection
open RestrictedTensorSimple
open KPWildActualExteriorFactorization.FiniteComparison

universe u v
variable {J : Type u} (V : J → Type v)
variable [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
variable (e : ∀ j, V j) (bad : Finset J)

def stagePeriod (L : Core V e bad →ₗ[ℂ] ℂ) (s : Level bad) :
    MultilinearMap (RingHom.id ℂ) (fun j : s.val => V j) ℂ :=
  (L.comp (stageInclusion V e bad s)).compMultilinearMap (PiTensorProduct.tprod ℂ)

@[simp] theorem stagePeriod_apply (L : Core V e bad →ₗ[ℂ] ℂ)
    (s : Level bad) (x : ∀ j : s.val, V j) :
    stagePeriod V e bad L s x = L (stageInclusion V e bad s (PiTensorProduct.tprod ℂ x)) := rfl

theorem detected_initial_of_exterior_comparison
    (L : Core V e bad →ₗ[ℂ] ℂ)
    (ell : ∀ j, V j →ₗ[ℂ] ℂ)
    (hnorm : ∀ j ∉ bad, ell j (e j) = 1)
    (hslot : ∀ (s : Level bad) (j : s.val), (j : J) ∉ bad →
      ∀ (x : ∀ i : s.val, V i) (a : V j),
      stagePeriod V e bad L s (Function.update x j a) =
        stagePeriod V e bad L s (Function.update x j (e j)) * ell j a)
    (z : Core V e bad) (hz : L z ≠ 0) :
    ∃ x : ∀ j : bad, V j,
      L (stageInclusion V e bad ⟨bad, le_rfl⟩ (PiTensorProduct.tprod ℂ x)) ≠ 0 := by
  letI : Nonempty (Level bad) := ⟨⟨bad, le_rfl⟩⟩
  obtain ⟨s, w, rfl⟩ := Module.DirectLimit.exists_of z
  obtain ⟨y, hy⟩ := FourierContinuation.exists_detected_pure
    (L.comp (stageInclusion V e bad s)) w hz
  let x : ∀ j : bad, V j := fun j => y ⟨j, s.property j.property⟩
  let base : ∀ j : s.val, V j := fun j =>
    if h : (j : J) ∈ bad then x ⟨j, h⟩ else e j
  let E : Finset s.val := Finset.univ.filter (fun j => (j : J) ∉ bad)
  have hn : ∀ j ∈ E, ell j (base j) = 1 := by
    intro j hj
    have hj' : (j : J) ∉ bad := (Finset.mem_filter.mp hj).2
    simp only [base, dif_neg hj']
    exact hnorm j hj'
  have hc : ∀ j ∈ E, ∀ t : ∀ i : s.val, V i, ∀ a : V j,
      stagePeriod V e bad L s (Function.update t j a) =
        stagePeriod V e bad L s (Function.update t j (base j)) * ell j a := by
    intro j hj t a
    have hj' : (j : J) ∉ bad := (Finset.mem_filter.mp hj).2
    simpa only [base, dif_neg hj'] using hslot s j hj' t a
  have hp := replace_eq_product_of_slot_comparison
    (stagePeriod V e bad L s) E base y (fun j => ell j) hn hc
  have hpiece : E.piecewise y base = y := by
    funext j
    by_cases hj : (j : J) ∈ bad
    · have hjE : j ∉ E := by simp [E, hj]
      rw [Finset.piecewise_eq_of_notMem _ _ _ hjE]
      simp only [base, dif_pos hj, x]
    · have hjE : j ∈ E := by simp [E, hj]
      exact Finset.piecewise_eq_of_mem _ _ _ hjE
  rw [hpiece] at hp
  have hb : stagePeriod V e bad L s base ≠ 0 := by
    intro hb
    rw [hb, zero_mul] at hp
    exact hy hp
  have hinc : stageInclusion V e bad s (PiTensorProduct.tprod ℂ base) =
      stageInclusion V e bad ⟨bad, le_rfl⟩ (PiTensorProduct.tprod ℂ x) := by
    rw [← insert_pure V e bad s.val s.property x]
    change stageInclusion V e bad s
      (transition V e bad ⟨bad, le_rfl⟩ s s.property (PiTensorProduct.tprod ℂ x)) = _
    exact Module.DirectLimit.of_f
  refine ⟨x, ?_⟩
  simpa only [stagePeriod_apply, hinc] using hb

end DedekindZetaZeroFree.KPFrozenDetection

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.SelectedWeylPeriod
section






noncomputable section
namespace DedekindZetaZeroFree.SheetRescaling
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPGlobalResidualConstruction
open NumberField
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (w : InfinitePlace F)

theorem complex_section_scalar_quotient
    (g : KPLocalCover.LocalGL2 F (Sum.inl w))
    (u : (KPHilbert.Completion F (Sum.inl w))ˣ) :
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
        (g * Matrix.GeneralLinearGroup.scalar (Fin 2) u)) =
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w) g) := by
  have hm : KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
      (g * Matrix.GeneralLinearGroup.scalar (Fin 2) u) =
      KPLocalCover.sectionMap F ζ hζ (Sum.inl w) g *
        KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) u := by
    change KPLocalCover.CubicGL2Raw.mk _ _ = KPLocalCover.CubicGL2Raw.mk _ _
    simp [KPLocalChartTopology.complex_sigmaTwo_eq_one, KPScalarSplitCentral.scalarHom, KPScalarSplitCentral.scalarLift, KPLocalCover.sectionMap]
  rw [hm, map_mul]
  have hu : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inl w)
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inl w) u) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩
  rw [hu, mul_one]

theorem complexCompactLift_weyl :
    complexCompactLift F ζ hζ w compactWeyl =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl w)
          (KPRationalAdelicSplitting.WCoordinates F ζ hζ (Sum.inl w))) := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)
  let g := Matrix.GeneralLinearGroup.map e.symm.toRingHom (complexSU2Embedding compactWeyl)
  let u := Units.map e.symm.toRingHom.toMonoidHom
    (Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero))
  have hg : g * Matrix.GeneralLinearGroup.scalar (Fin 2) u =
      KPStandardLocalRootLifts.weylSwap (KPHilbert.Completion F (Sum.inl w)) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [g, u, complexSU2Embedding, compactWeyl, KPStandardLocalRootLifts.weylSwap,
        Matrix.mul_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, ← map_mul]
  obtain ⟨j, _, _, hj⟩ := KPAdelicCoverRestrictedProduct.local_pgl_injection F ζ hζ (Sum.inl w)
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl w)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inl w) g)) = _
  rw [← hj, ← hj]
  apply congrArg j
  rw [← complex_section_scalar_quotient ζ hζ w g u, hg]
  rfl

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspKernelTorus.ProbabilityMeasure
section






noncomputable section
open scoped Classical NumberField BigOperators ContDiff ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualChamberOutgoingAdapter

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

local notation "Cusps" => KPContFlatCuspIncomingEvaluation.Cusps
local notation "geometry" => KPContFlatCuspIncomingEvaluation.geometry
local notation "KernelTorus" => KPContFlatCuspIncomingEvaluation.KernelTorus

variable (a : Cusps F ζ hζ C R P H U)

theorem kernelTorus_borelSpace : BorelSpace (KernelTorus F ζ hζ C R P H U a) := by
  obtain ⟨hd, -⟩ := (geometry F ζ hζ C R P H U a).lattice
  let N : AddSubgroup (KPCuspCharts.Horizontal F) :=
    KPCuspCharts.translationLattice F
      (KPCuspGenuineMonodromy.kernelLattice
        (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a)
        (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a)
        (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a))
  have hle : N ≤ KPCuspCharts.translationLattice F
      (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a).L :=
    AddSubgroup.map_mono
      (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).kernel_le
  letI : DiscreteTopology (N : Set (KPCuspCharts.Horizontal F)) :=
    DiscreteTopology.of_subset hd hle
  haveI : IsClosed (N : Set (KPCuspCharts.Horizontal F)) :=
    AddSubgroup.isClosed_of_discreteTopology
  haveI : N.Normal := AddSubgroup.normal_of_isAddCommutative N
  haveI : T3Space (KPCuspCharts.Horizontal F ⧸ N) := QuotientAddGroup.instT3Space N
  exact AddCosetSpace.borelSpace

def fiberMeasure : Measure (KernelTorus F ζ hζ C R P H U a) := by
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := kernelTorus_borelSpace F ζ hζ C R P H U a
  let μ : Measure (KernelTorus F ζ hζ C R P H U a) := Measure.addHaar
  exact (μ Set.univ)⁻¹ • μ

theorem fiber_probability : IsProbabilityMeasure (fiberMeasure F ζ hζ C R P H U a) := by
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := kernelTorus_borelSpace F ζ hζ C R P H U a
  unfold fiberMeasure
  exact MeasureTheory.isProbabilityMeasureSMul

end DedekindZetaZeroFree.KPContActualChamberOutgoingAdapter

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspKernelTorus.ProbabilityHaarTransport
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U)

theorem actual_fiberMeasure_isAddHaarMeasure :
    (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a).IsAddHaarMeasure := by
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
  unfold KPContActualChamberOutgoingAdapter.fiberMeasure
  dsimp only
  apply Measure.IsAddHaarMeasure.smul
  · exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  · apply ENNReal.inv_ne_top.mpr
    exact (isOpen_univ.measure_pos (μ := Measure.addHaar) Set.univ_nonempty).ne'

theorem finiteLevelLattice_le_horizontal_of_rational_kernel
    (K : AddSubgroup (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
    (L : AddSubgroup F)
    (hr : ∀ r : F, algebraMap F (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) r ∈ K → r ∈ L) :
    (finiteLevelLattice K).toAddSubgroup ≤
      (KPCuspCharts.translationLattice F L).comap (mixedToHorizontal F) := by
  intro x hx
  obtain ⟨r, hrK, rfl⟩ := (mem_finiteLevelLattice_iff K x).mp hx
  change mixedToHorizontal F (mixedEmbedding F r) ∈ KPCuspCharts.translationLattice F L
  rw [mixedToHorizontal_embedding]
  exact AddSubgroup.mem_map.mpr ⟨r, hr r hrK, rfl⟩

theorem actual_kernelTorus_probabilityHaar_transport
    (K : AddSubgroup (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
    (hc : IsCompact (K : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))
    (ho : IsOpen (K : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))
    (h : (finiteLevelLattice K).toAddSubgroup ≤
      (KPCuspCharts.translationLattice F
        (KPCuspGenuineMonodromy.kernelLattice
          (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a)
          (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a)
          (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a))).comap (mixedToHorizontal F))
    (ν : Measure (mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup))
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    Measure.map (mixedHorizontalQuotientMap F K _ h) ν =
      KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a := by
  letI := finiteLevelLattice_discrete K hc ho
  letI : DiscreteTopology (finiteLevelLattice K).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (finiteLevelLattice K))
  letI : IsClosed ((finiteLevelLattice K).toAddSubgroup : Set (mixedEmbedding.mixedSpace F)) :=
    AddSubgroup.isClosed_of_discrete
  letI : BorelSpace (mixedEmbedding.mixedSpace F ⧸ (finiteLevelLattice K).toAddSubgroup) :=
    AddCosetSpace.borelSpace
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
  letI := actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  exact mixedHorizontalQuotientMap_probabilityHaar F K _ h ν _

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.KernelTorus.ContinuityAndIntegrability
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth
open KPContFlatCuspIncomingEvaluation
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (hι : Function.Injective ι) (f : ℂ → S)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (a : Cusps F ζ hζ C R P H U) (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)
include hι hf hs

theorem actualCuspSheet_kernel_continuous
    (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    Continuous (fun z : KernelTorus F ζ hζ C R P H U a =>
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b ε) := by
  let u : KPCuspCharts.Horizontal F → ℂ := fun x =>
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t x b ε
  have hu : Continuous u := by
    have hh := (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf s hs).1
    have harch : Continuous (fun x : KPCuspCharts.Horizontal F => KPCuspCharts.toArch F ((x,b),t)) :=
      (KPCuspCharts.toArch_contDiff F).continuous.comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have hsec := (KPContSectorArchSphericalFibers.section_continuous F ζ hζ).comp harch
    have hins := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp hsec
    simpa only [u, KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet,
      iteratedDerivWithin_zero, cuspGroup, localGroup, Function.comp_def, Pi.mul_apply] using
      hh.comp (continuous_const.mul (hins.mul continuous_const))
  have hrel : ∀ x y, (QuotientAddGroup.leftRel
      (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice
        (stabilizer F ζ hζ C R P H U a) (parabolic F ζ hζ C R P H U a)
        (rho F ζ hζ C R P H U a)))).r x y → u x = u y := by
    intro x y h
    exact actualCuspSheet_kernel_representative F ζ hζ C R P H U ι hι f hf a s hs
      t x y b ε (Quotient.sound h)
  have heq : (fun z : KernelTorus F ζ hζ C R P H U a => u (Quotient.out z)) =
      Quotient.lift u hrel := by
    funext z
    conv_rhs => rw [← Quotient.out_eq z]
    rfl
  rw [show (fun z : KernelTorus F ζ hζ C R P H U a =>
    KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b ε) =
    (fun z : KernelTorus F ζ hζ C R P H U a => u (Quotient.out z)) from rfl, heq]
  exact hu.quotient_lift hrel

theorem actualCuspSheet_kernel_integrable
    (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    Integrable (fun z : KernelTorus F ζ hζ C R P H U a =>
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out z) b ε)
      (KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a) := by
  letI := (monodromy F ζ hζ C R P H U a).compact
  letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  exact (actualCuspSheet_kernel_continuous F ζ hζ C R P H U ι hι f hf a s hs t b ε).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.KernelTorus.PoincareInequality
section







section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal Pointwise
open MeasureTheory.Measure

namespace DedekindZetaZeroFree.PeriodicLiftHaar

variable {F : Type} [Field F] [NumberField F]

private theorem compact_of_finite_haar
    {G : Type*} [AddGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [IsTopologicalAddGroup G] [WeaklyLocallyCompactSpace G]
    [MeasurableConstVAdd G G] (μ : Measure G) [μ.IsAddLeftInvariant]
    [μ.IsOpenPosMeasure] [IsFiniteMeasure μ] : CompactSpace G := by
  classical
  by_contra H
  rw [not_compactSpace_iff] at H
  obtain ⟨K, K1, hK, Kclosed⟩ : ∃ K ∈ nhds (0 : G), IsCompact K ∧ IsClosed K :=
    exists_mem_nhds_isCompact_isClosed 0
  have K_pos : 0 < μ K := measure_pos_of_mem_nhds μ K1
  have A : ∀ L : Set G, IsCompact L → ∃ g : G, Disjoint L (g +ᵥ K) := fun L hL =>
    exists_disjoint_vadd_of_isCompact hL hK
  choose! g hg using A
  let L : ℕ → Set G := fun n => (fun T : Set G => T ∪ (g T +ᵥ K))^[n] K
  have Lcompact : ∀ n, IsCompact (L n) := fun n => by
    induction n with
    | zero => exact hK
    | succ n IH =>
      simp only [L, Function.iterate_succ_apply']
      exact IH.union (hK.vadd (g (L n)))
  have Lclosed : ∀ n, IsClosed (L n) := fun n => by
    induction n with
    | zero => exact Kclosed
    | succ n IH =>
      simp only [L, Function.iterate_succ_apply']
      exact IH.union (Kclosed.vadd (g (L n)))
  have M : ∀ n, μ (L n) = (n + 1 : ℕ) * μ K := fun n => by
    induction n with
    | zero => simp [L]
    | succ n IH =>
      calc
        μ (L (n + 1)) = μ (L n) + μ (g (L n) +ᵥ K) := by
          simp only [L, Function.iterate_succ_apply']
          exact measure_union' (hg _ (Lcompact _)) (Lclosed _).measurableSet
        _ = (n + 1 + 1 : ℕ) * μ K := by
          simp only [IH, measure_vadd, add_mul, Nat.cast_add, Nat.cast_one, one_mul]
  have N : Filter.Tendsto (fun n => μ (L n)) Filter.atTop (nhds (∞ * μ K)) := by
    simp_rw [M]
    apply ENNReal.Tendsto.mul_const _ (Or.inl ENNReal.top_ne_zero)
    exact ENNReal.tendsto_nat_nhds_top.comp (Filter.tendsto_add_atTop_nat _)
  simp only [ENNReal.top_mul', K_pos.ne', ite_false] at N
  have ht : μ Set.univ = ∞ := top_le_iff.1 <|
    le_of_tendsto' N fun n => measure_mono (Set.subset_univ _)
  exact (measure_ne_top μ Set.univ) ht

private theorem derivative_mk
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : AddSubgroup H) (f : H ⧸ K → ℂ) (w y : H) :
    fderiv ℝ (fun x : H => f (QuotientAddGroup.mk x))
      (Quotient.out (QuotientAddGroup.mk y : H ⧸ K)) w =
      fderiv ℝ (fun x : H => f (QuotientAddGroup.mk x)) y w := by
  let x : H := Quotient.out (QuotientAddGroup.mk y : H ⧸ K)
  have hx : (QuotientAddGroup.mk x : H ⧸ K) = QuotientAddGroup.mk y := Quotient.out_eq _
  have hd : (QuotientAddGroup.mk (y - x) : H ⧸ K) = 0 := by
    rw [QuotientAddGroup.mk_sub, hx, sub_self]
  have hshift : (fun z : H => f (QuotientAddGroup.mk (z + (y - x)))) =
      (fun z => f (QuotientAddGroup.mk z)) := by
    funext z
    rw [QuotientAddGroup.mk_add, hd, add_zero]
  have hh := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun z : H => f (QuotientAddGroup.mk z)) (x := x) (y - x)
  rw [hshift, show x + (y - x) = y by abel] at hh
  exact congrArg (fun L => L w) hh

 def exponent (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F)) :
    KPCuspCharts.Horizontal F →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp ((innerSL ℝ ξ).comp
    (KPCuspFrequencyGap.coordinates _).symm.toLinearMap.toContinuousLinearMap)).smulRight
      ((2 * Real.pi : ℂ) * Complex.I)

private theorem exponent_apply
    (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F))
    (y : KPCuspCharts.Horizontal F) :
    exponent ξ y = (2 * Real.pi * inner ℝ ξ
      ((KPCuspFrequencyGap.coordinates _).symm y) : ℝ) * Complex.I := by
  change ((inner ℝ ξ ((KPCuspFrequencyGap.coordinates _).symm y) : ℝ) : ℂ) *
    ((2 * Real.pi : ℂ) * Complex.I) = _
  push_cast
  ring

private theorem mode_lift (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (ξ : KPCuspFrequencyGap.Frequency S D ρ) :
    (fun y : KPCuspCharts.Horizontal F =>
      KPCuspFrequencyGap.torusMode S D ρ ξ (QuotientAddGroup.mk y)) =
    (fun y => Complex.exp (exponent (ξ : KPCuspFrequencyGap.Euclidean _) y)) := by
  funext y
  rw [exponent_apply]
  rfl

theorem coefficient_fderiv
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y)))
    (ξ : KPCuspFrequencyGap.Frequency S D ρ) (w : KPCuspCharts.Horizontal F) :
    KPMeanZeroWeightedEnergy.GapCoercivity.Fourier.coefficient S D ρ μ
      (fun z => fderiv ℝ (fun y : KPCuspCharts.Horizontal F =>
        f (QuotientAddGroup.mk y)) (Quotient.out z) w) ξ =
      ((2 * Real.pi : ℂ) * Complex.I *
        (inner ℝ (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F))
          ((KPCuspFrequencyGap.coordinates _).symm w) : ℝ)) *
        KPMeanZeroWeightedEnergy.GapCoercivity.Fourier.coefficient S D ρ μ f ξ := by
  letI := hμ
  letI := hprob
  letI : OpensMeasurableSpace (KPCuspGenuineMonodromy.KernelTorus S D ρ) :=
    (opensMeasurableSpace_iff_forall_measurableSet).mpr (fun U hU =>
      (QuotientAddGroup.continuous_mk).isOpen_preimage U hU |>.measurableSet)
  let K := KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ)
  let Q := KPCuspGenuineMonodromy.KernelTorus S D ρ
  let m := KPCuspFrequencyGap.torusMode S D ρ ξ
  let L := exponent (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F))
  let c : ℂ := (2 * Real.pi : ℂ) * Complex.I *
    (inner ℝ (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F))
      ((KPCuspFrequencyGap.coordinates _).symm w) : ℝ)
  let df := fun z : Q => fderiv ℝ (fun y : KPCuspCharts.Horizontal F =>
    f (QuotientAddGroup.mk y)) (Quotient.out z) w
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun y : KPCuspCharts.Horizontal F => m (QuotientAddGroup.mk y)) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y : KPCuspCharts.Horizontal F =>
      KPCuspFrequencyGap.torusMode S D ρ ξ (QuotientAddGroup.mk y))
    rw [mode_lift]
    exact L.contDiff.cexp
  have hd : ∀ y : KPCuspCharts.Horizontal F,
      fderiv ℝ (fun x : KPCuspCharts.Horizontal F => m (QuotientAddGroup.mk x)) y =
        m (QuotientAddGroup.mk y) • L := by
    intro y
    change fderiv ℝ (fun x : KPCuspCharts.Horizontal F =>
      KPCuspFrequencyGap.torusMode S D ρ ξ (QuotientAddGroup.mk x)) y = _
    rw [mode_lift]
    have hmy : m (QuotientAddGroup.mk y) = Complex.exp (L y) :=
      congrFun (mode_lift S D ρ ξ) y
    rw [hmy]
    exact (L.hasFDerivAt.cexp).fderiv
  have hLc : L w = c := by
    dsimp [L, c]
    rw [exponent_apply]
    push_cast
    ring
  have hsc : star c = -c := by
    dsimp [c]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hms : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspCharts.Horizontal F => star (m (QuotientAddGroup.mk y))) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hm
  have hp := integral_fderiv_eq_zero K μ hμ hprob
    (fun z : Q => star (m z) * f z) (hms.mul hf) w
  have hder : ∀ z : Q,
      fderiv ℝ (fun y : KPCuspCharts.Horizontal F =>
        star (m (QuotientAddGroup.mk y)) * f (QuotientAddGroup.mk y)) (Quotient.out z) w =
        star (m z) * df z - c * (star (m z) * f z) := by
    intro z
    change (fderiv ℝ ((fun y : KPCuspCharts.Horizontal F => star (m (QuotientAddGroup.mk y))) *
      (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y))) (Quotient.out z)) w = _
    rw [fderiv_mul (hms.differentiable (by simp)).differentiableAt
      (hf.differentiable (by simp)).differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      fderiv_star, ContinuousLinearMap.comp_apply, starL'_apply, hd,
      ContinuousLinearMap.smul_apply, smul_eq_mul, star_mul, hLc, hsc]
    simp only [Quotient.out_eq]
    change star (m z) * df z + f z * star (m z * c) = _
    rw [star_mul, hsc]
    ring
  have heq : (fun z : Q => fderiv ℝ (fun y : KPCuspCharts.Horizontal F =>
      star (m (QuotientAddGroup.mk y)) * f (QuotientAddGroup.mk y)) (Quotient.out z) w) =
      (fun z : Q => star (m z) * df z - c * (star (m z) * f z)) := funext hder
  rw [heq] at hp
  letI : MeasurableConstVAdd Q Q := ⟨fun a => by
    induction a using Quotient.inductionOn with
    | h x =>
      apply measurable_from_quotient.mpr
      change Measurable (fun y : KPCuspCharts.Horizontal F =>
        (QuotientAddGroup.mk x : Q) + QuotientAddGroup.mk y)
      simp only [← QuotientAddGroup.mk_add]
      exact QuotientAddGroup.measurable_coe.comp (measurable_const.add measurable_id)⟩
  have hc : CompactSpace Q := compact_of_finite_haar μ
  letI := hc
  have hcf : Continuous f :=
    (QuotientAddGroup.isQuotientMap_mk K).continuous_iff.mpr hf.continuous
  have hcm : Continuous m :=
    (QuotientAddGroup.isQuotientMap_mk K).continuous_iff.mpr hm.continuous
  have hcdf : Continuous df := by
    apply (QuotientAddGroup.isQuotientMap_mk K).continuous_iff.mpr
    change Continuous (fun y : KPCuspCharts.Horizontal F =>
      fderiv ℝ (fun x : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk x))
        (Quotient.out (QuotientAddGroup.mk y : Q)) w)
    have he : (fun y : KPCuspCharts.Horizontal F =>
        fderiv ℝ (fun x : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk x))
          (Quotient.out (QuotientAddGroup.mk y : Q)) w) =
        (fun y : KPCuspCharts.Horizontal F =>
          fderiv ℝ (fun x : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk x)) y w) :=
      funext (derivative_mk K f w)
    rw [he]
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi1 : Integrable (fun z : Q => star (m z) * df z) μ := by
    have hh := (hcm.star.mul hcdf).continuousOn.integrableOn_compact'
      (μ := μ) isCompact_univ MeasurableSet.univ
    rw [IntegrableOn, Measure.restrict_univ] at hh
    convert hh using 1
  have hi2 : Integrable (fun z : Q => c * (star (m z) * f z)) μ := by
    have hh := (continuous_const (y := c) |>.mul (hcm.star.mul hcf)).continuousOn.integrableOn_compact'
      (μ := μ) isCompact_univ MeasurableSet.univ
    rw [IntegrableOn, Measure.restrict_univ] at hh
    convert hh using 1
  rw [integral_sub hi1 hi2, integral_const_mul] at hp
  exact sub_eq_zero.mp hp

end DedekindZetaZeroFree.PeriodicLiftHaar

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.Fourier

variable {F : Type} [Field F] [NumberField F]

def horizontalDeriv
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (w : KPCuspCharts.Horizontal F)
    (z : KPCuspGenuineMonodromy.KernelTorus S D ρ) : ℂ :=
  fderiv ℝ (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y))
    (Quotient.out z) w

private theorem horizontalDeriv_mk
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (w y : KPCuspCharts.Horizontal F) :
    horizontalDeriv S D ρ f w (QuotientAddGroup.mk y) =
      fderiv ℝ (fun z : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk z)) y w := by
  let x : KPCuspCharts.Horizontal F := Quotient.out
    (QuotientAddGroup.mk y : KPCuspGenuineMonodromy.KernelTorus S D ρ)
  have hx : (QuotientAddGroup.mk x : KPCuspGenuineMonodromy.KernelTorus S D ρ) =
      QuotientAddGroup.mk y := Quotient.out_eq _
  have hd : (QuotientAddGroup.mk (y - x) : KPCuspGenuineMonodromy.KernelTorus S D ρ) = 0 := by
    rw [QuotientAddGroup.mk_sub, hx, sub_self]
  have hshift : (fun z : KPCuspCharts.Horizontal F =>
      f (QuotientAddGroup.mk (z + (y - x)))) =
      (fun z => f (QuotientAddGroup.mk z)) := by
    funext z
    rw [QuotientAddGroup.mk_add, hd, add_zero]
  have hh := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun z : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk z))
    (x := x) (y - x)
  rw [hshift, show x + (y - x) = y by abel] at hh
  exact congrArg (fun L => L w) hh

private theorem continuous_horizontalDeriv
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y)))
    (w : KPCuspCharts.Horizontal F) : Continuous (horizontalDeriv S D ρ f w) := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ))).continuous_iff.mpr
  change Continuous (fun y : KPCuspCharts.Horizontal F =>
    horizontalDeriv S D ρ f w (QuotientAddGroup.mk y))
  simp_rw [horizontalDeriv_mk]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem pairing_single
    (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F))
    (i : Fin (KPCuspLogShape.dimension F)) (v : ℂ) :
    inner ℝ ξ ((KPCuspFrequencyGap.coordinates _).symm (Pi.single i v)) =
      (star (KPCuspFrequencyGap.coordinates _ ξ i) * v).re := by
  simp_rw [PiLp.inner_apply (𝕜 := ℝ)]
  have hs : ∀ j, ((KPCuspFrequencyGap.coordinates (KPCuspLogShape.dimension F)).symm
      (Pi.single i v)).ofLp j = (Pi.single i v : KPCuspCharts.Horizontal F) j := by
    intro j; rfl
  simp only [hs, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [if_true]
    rw [real_inner_eq_re_inner ℂ]
    simp only [RCLike.inner_apply]
    rw [mul_comm]
    rfl
  · intro j hj hji
    simp [hji]
  · simp

theorem coefficient_horizontalDeriv
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y)))
    (ξ : KPCuspFrequencyGap.Frequency S D ρ) (w : KPCuspCharts.Horizontal F) :
    coefficient S D ρ μ (horizontalDeriv S D ρ f w) ξ =
      ((2 * Real.pi : ℂ) * Complex.I *
        (inner ℝ (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F))
          ((KPCuspFrequencyGap.coordinates _).symm w) : ℝ)) *
        coefficient S D ρ μ f ξ := by
  exact PeriodicLiftHaar.coefficient_fderiv S D ρ μ hμ hprob f hf ξ w

private theorem coefficient_energy_eq
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (b : KPCuspCharts.Shape F) (t : ℝ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y)))
    (ξ : KPCuspFrequencyGap.Frequency S D ρ) :
    (∑ i, Real.exp (2 * (t + (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)) *
      (‖coefficient S D ρ μ (horizontalDeriv S D ρ f (Pi.single i 1)) ξ‖ ^ 2 +
        ‖coefficient S D ρ μ (horizontalDeriv S D ρ f (Pi.single i Complex.I)) ξ‖ ^ 2)) =
      ‖coefficient S D ρ μ f ξ‖ ^ 2 * KPCuspFrequencyGap.horizontalEnergy t b ξ := by
  simp_rw [coefficient_horizontalDeriv S D ρ μ hμ hprob f hf, pairing_single]
  simp only [norm_mul, Complex.mul_re, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, sub_neg_eq_add,
    zero_add, Complex.conj_re, Complex.conj_im, neg_neg, Complex.norm_I,
    Complex.norm_real, one_mul, mul_one]
  unfold KPCuspFrequencyGap.horizontalEnergy KPCuspFrequencyGap.shapeEnergy
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Real.exp (2 * (t + (b : Fin _ → ℝ) i)) =
    Real.exp (2 * t) * Real.exp (2 * (b : Fin _ → ℝ) i) by rw [mul_add, Real.exp_add]]
  simp only [mul_pow]
  simp_rw [Complex.sq_norm]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.star_def,
    Complex.conj_re, Complex.conj_im, neg_neg, neg_sq, Complex.normSq_apply]
  norm_num
  ring

theorem kernel_torus_energy_parseval
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (hlattice : ∃ hd : DiscreteTopology
      (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ),
      letI := hd; IsZLattice ℝ (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ))
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (b : KPCuspCharts.Shape F) (t : ℝ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y))) :
    Summable (fun ξ => ‖coefficient S D ρ μ f ξ‖ ^ 2 *
      KPCuspFrequencyGap.horizontalEnergy t b ξ) ∧
    (∫ z : KPCuspGenuineMonodromy.KernelTorus S D ρ,
      (∑ i, Real.exp (2 * (t + (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)) *
        (‖fderiv ℝ (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y))
            (Quotient.out z) (Pi.single i 1)‖ ^ 2 +
          ‖fderiv ℝ (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y))
            (Quotient.out z) (Pi.single i Complex.I)‖ ^ 2)) ∂μ) =
      ∑' ξ, ‖coefficient S D ρ μ f ξ‖ ^ 2 *
        KPCuspFrequencyGap.horizontalEnergy t b ξ := by
  letI := hprob
  obtain ⟨e, n, hn⟩ := FullRealLatticeTorus.exists_coordinates_and_characters
    (KPCuspFrequencyGap.coordinates (KPCuspLogShape.dimension F))
    (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ))
    hlattice
  letI : CompactSpace (KPCuspGenuineMonodromy.KernelTorus S D ρ) :=
    e.toHomeomorph.symm.compactSpace
  letI : T2Space (KPCuspGenuineMonodromy.KernelTorus S D ρ) :=
    e.toHomeomorph.symm.t2Space
  letI : BorelSpace (KPCuspGenuineMonodromy.KernelTorus S D ρ) :=
    AddCosetSpace.borelSpace
  let a : Fin (KPCuspLogShape.dimension F) → ℝ :=
    fun i => Real.exp (2 * (t + (b : Fin _ → ℝ) i))
  let g : Fin (KPCuspLogShape.dimension F) →
      KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ :=
    fun i => horizontalDeriv S D ρ f (Pi.single i 1)
  let k : Fin (KPCuspLogShape.dimension F) →
      KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ :=
    fun i => horizontalDeriv S D ρ f (Pi.single i Complex.I)
  have hg i : Continuous (g i) := continuous_horizontalDeriv S D ρ f hf _
  have hk i : Continuous (k i) := continuous_horizontalDeriv S D ρ f hf _
  have hgi i : Integrable (fun z => ‖g i z‖ ^ 2) μ :=
    ((hg i).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hki i : Integrable (fun z => ‖k i z‖ ^ 2) μ :=
    ((hk i).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pg i := kernel_torus_parseval S D ρ hlattice μ hμ hprob (g i) (hg i)
  have pk i := kernel_torus_parseval S D ρ hlattice μ hμ hprob (k i) (hk i)
  let q : Fin (KPCuspLogShape.dimension F) → KPCuspFrequencyGap.Frequency S D ρ → ℝ :=
    fun i ξ => a i *
      (‖coefficient S D ρ μ (g i) ξ‖ ^ 2 + ‖coefficient S D ρ μ (k i) ξ‖ ^ 2)
  have hq i : Summable (q i) := ((pg i).1.add (pk i).1).mul_left (a i)
  have hqe ξ : (∑ i, q i ξ) = ‖coefficient S D ρ μ f ξ‖ ^ 2 *
      KPCuspFrequencyGap.horizontalEnergy t b ξ :=
    coefficient_energy_eq S D ρ μ hμ hprob b t f hf ξ
  constructor
  · have hs := summable_sum (s := Finset.univ) (fun i _ => hq i)
    simpa only [hqe] using hs
  · change (∫ z, ∑ i, a i * (‖g i z‖ ^ 2 + ‖k i z‖ ^ 2) ∂μ) = _
    rw [integral_finsetSum Finset.univ
      (f := fun i z => a i * (‖g i z‖ ^ 2 + ‖k i z‖ ^ 2))
      (fun i _ => ((hgi i).add (hki i)).const_mul (a i))]
    simp_rw [integral_const_mul]
    have hpi i : (∫ z, ‖g i z‖ ^ 2 + ‖k i z‖ ^ 2 ∂μ) =
        ∑' ξ, (‖coefficient S D ρ μ (g i) ξ‖ ^ 2 + ‖coefficient S D ρ μ (k i) ξ‖ ^ 2) := by
      rw [integral_add (hgi i) (hki i), (pg i).2, (pk i).2,
        (Summable.tsum_add (pg i).1 (pk i).1)]
    simp_rw [hpi, ← tsum_mul_left]
    change (∑ i, ∑' ξ, q i ξ) = _
    rw [← Summable.tsum_finsetSum (fun i _ => hq i)]
    simp_rw [hqe]

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.Fourier

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity

variable {F : Type} [Field F] [NumberField F]

def torusHorizontalSq
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (b : KPCuspCharts.Shape F) (t : ℝ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (z : KPCuspGenuineMonodromy.KernelTorus S D ρ) : ℝ :=
  let lift : KPCuspCharts.Horizontal F → ℂ := fun y => f (QuotientAddGroup.mk y)
  ∑ i, Real.exp (2 * (t + (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)) *
    (‖fderiv ℝ lift (Quotient.out z) (Pi.single i 1)‖ ^ 2 +
      ‖fderiv ℝ lift (Quotient.out z) (Pi.single i Complex.I)‖ ^ 2)

theorem lift_fderiv_eq
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (x y : KPCuspCharts.Horizontal F)
    (hxy : (QuotientAddGroup.mk x : KPCuspGenuineMonodromy.KernelTorus S D ρ) =
      QuotientAddGroup.mk y) :
    fderiv ℝ (fun z => f (QuotientAddGroup.mk z)) x =
      fderiv ℝ (fun z => f (QuotientAddGroup.mk z)) y := by
  let L := KPCuspCharts.translationLattice F
    (KPCuspGenuineMonodromy.kernelLattice S D ρ)
  have hd : (QuotientAddGroup.mk (y - x) : KPCuspGenuineMonodromy.KernelTorus S D ρ) = 0 := by
    rw [QuotientAddGroup.mk_sub, ← hxy, sub_self]
  have hshift : (fun z : KPCuspCharts.Horizontal F =>
      f (QuotientAddGroup.mk (z + (y - x)))) =
      (fun z => f (QuotientAddGroup.mk z)) := by
    funext z
    rw [QuotientAddGroup.mk_add, hd, add_zero]
  have hh := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun z : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk z))
    (x := x) (y - x)
  rw [hshift, show x + (y - x) = y by abel] at hh
  exact hh

theorem torusHorizontalSq_mk
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (b : KPCuspCharts.Shape F) (t : ℝ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (y : KPCuspCharts.Horizontal F) :
    torusHorizontalSq S D ρ b t f (QuotientAddGroup.mk y) =
      ∑ i, Real.exp (2 * (t + (b : Fin (KPCuspLogShape.dimension F) → ℝ) i)) *
        (‖fderiv ℝ (fun z => f (QuotientAddGroup.mk z)) y (Pi.single i 1)‖ ^ 2 +
          ‖fderiv ℝ (fun z => f (QuotientAddGroup.mk z)) y
            (Pi.single i Complex.I)‖ ^ 2) := by
  unfold torusHorizontalSq
  dsimp only
  rw [lift_fderiv_eq S D ρ f _ y (Quotient.out_eq _)]

theorem torusHorizontalSq_nonneg
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (b : KPCuspCharts.Shape F) (t : ℝ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (z : KPCuspGenuineMonodromy.KernelTorus S D ρ) :
    0 ≤ torusHorizontalSq S D ρ b t f z := by
  unfold torusHorizontalSq
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_nonneg _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem continuous_torusHorizontalSq
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (b : KPCuspCharts.Shape F) (t : ℝ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y))) :
    Continuous (torusHorizontalSq S D ρ b t f) := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ))).continuous_iff.mpr
  change Continuous (fun y : KPCuspCharts.Horizontal F =>
    torusHorizontalSq S D ρ b t f (QuotientAddGroup.mk y))
  simp_rw [torusHorizontalSq_mk]
  apply continuous_finsetSum
  intro i hi
  exact continuous_const.mul
    ((((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).add
      (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2))

theorem kernel_torus_poincare_nonpos
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (b : KPCuspCharts.Shape F) (t c : ℝ) (hc : c ≤ 0)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ) :
    c * (∫ z, ‖f z‖ ^ 2 ∂μ) ≤
      (∫ z, torusHorizontalSq S D ρ b t f z ∂μ) := by
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc
    (integral_nonneg fun z => sq_nonneg _))
    (integral_nonneg (torusHorizontalSq_nonneg S D ρ b t f))

theorem compactSpace_kernelTorus (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (hlattice : ∃ hd : DiscreteTopology
      (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ),
      letI := hd; IsZLattice ℝ (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ)) :
    CompactSpace (KPCuspGenuineMonodromy.KernelTorus S D ρ) := by
  obtain ⟨hd, hL⟩ := hlattice
  letI := hd
  letI := hL
  let q : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F) →
      KPCuspGenuineMonodromy.KernelTorus S D ρ :=
    fun y => QuotientAddGroup.mk (KPCuspFrequencyGap.coordinates _ y)
  have hq : Continuous q := QuotientAddGroup.continuous_mk.comp
    (KPCuspFrequencyGap.coordinates _).toContinuousLinearEquiv.continuous
  have hp : ∀ z w, w ∈ KPCuspFrequencyGap.kernelEuclideanLattice S D ρ → q (z + w) = q z := by
    intro z w hw
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
    change QuotientAddGroup.mk (KPCuspFrequencyGap.coordinates _
      (z + (KPCuspFrequencyGap.coordinates _).symm u)) = _
    rw [map_add, LinearEquiv.apply_symm_apply, QuotientAddGroup.mk_add]
    rw [(QuotientAddGroup.eq_zero_iff u).mpr hu, add_zero]
  have hc := IsZLattice.isCompact_range_of_periodic
    (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ) q hq hp
  have hs : Function.Surjective q :=
    QuotientAddGroup.mk_surjective.comp (KPCuspFrequencyGap.coordinates _).surjective
  exact isCompact_univ_iff.mp (by simpa [hs.range_eq] using hc)

theorem continuous_of_smooth_lift
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y))) :
    Continuous f :=
  (QuotientAddGroup.isQuotientMap_mk
    (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ))).continuous_iff.mpr
    hf.continuous

theorem opensMeasurableSpace_kernelTorus
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F) :
    OpensMeasurableSpace (KPCuspGenuineMonodromy.KernelTorus S D ρ) := by
  constructor
  apply MeasurableSpace.generateFrom_le
  intro u hu
  change MeasurableSet (QuotientAddGroup.mk ⁻¹' u : Set (KPCuspCharts.Horizontal F))
  exact (QuotientAddGroup.continuous_mk.isOpen_preimage u hu).measurableSet

theorem integrable_of_smooth_lift
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (hlattice : ∃ hd : DiscreteTopology
      (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ),
      letI := hd; IsZLattice ℝ (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ))
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    [IsFiniteMeasure μ] (b : KPCuspCharts.Shape F) (t : ℝ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y))) :
    Integrable f μ ∧ Integrable (fun z => ‖f z‖ ^ 2) μ ∧
      Integrable (torusHorizontalSq S D ρ b t f) μ := by
  letI := compactSpace_kernelTorus S D ρ hlattice
  letI := opensMeasurableSpace_kernelTorus S D ρ
  have hfc := continuous_of_smooth_lift S D ρ f hf
  exact ⟨hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f),
    (hfc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (continuous_torusHorizontalSq S D ρ b t f hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩

 theorem torusMode_mk
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (ξ : KPCuspFrequencyGap.Frequency S D ρ) (y : KPCuspCharts.Horizontal F) :
    KPCuspFrequencyGap.torusMode S D ρ ξ (QuotientAddGroup.mk y) =
      KPCuspFrequencyGap.fourierCharacter (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F)) y := rfl

theorem torusMode_zero
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (z : KPCuspGenuineMonodromy.KernelTorus S D ρ) :
    KPCuspFrequencyGap.torusMode S D ρ 0 z = 1 := by
  induction z using Quotient.inductionOn with
  | h y => simp [torusMode_mk, KPCuspFrequencyGap.fourierCharacter]

theorem kernel_torus_poincare_of_parseval
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (b : KPCuspCharts.Shape F) (t c : ℝ)
    (hgap : ∀ ξ : KPCuspFrequencyGap.Frequency S D ρ,
      (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F)) ≠ 0 →
        c ≤ KPCuspFrequencyGap.horizontalEnergy t b ξ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (a : KPCuspFrequencyGap.Frequency S D ρ → ℂ)
    (ha0 : a 0 = 0)
    (ha : Summable (fun ξ => ‖a ξ‖ ^ 2))
    (haE : Summable (fun ξ => ‖a ξ‖ ^ 2 * KPCuspFrequencyGap.horizontalEnergy t b ξ))
    (hparseval : (∫ z, ‖f z‖ ^ 2 ∂μ) = ∑' ξ, ‖a ξ‖ ^ 2)
    (henergy : (∫ z, torusHorizontalSq S D ρ b t f z ∂μ) =
      ∑' ξ, ‖a ξ‖ ^ 2 * KPCuspFrequencyGap.horizontalEnergy t b ξ) :
    c * (∫ z, ‖f z‖ ^ 2 ∂μ) ≤
      (∫ z, torusHorizontalSq S D ρ b t f z ∂μ) := by
  rw [hparseval, henergy, ← tsum_mul_left]
  refine (ha.mul_left c).tsum_le_tsum (fun ξ => ?_) haE
  by_cases hξ : (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F)) = 0
  · have hξ0 : ξ = 0 := Subtype.ext hξ
    simp [hξ0, ha0]
  · rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hgap ξ hξ) (sq_nonneg _)

theorem kernel_torus_poincare
    (S : Subgroup (KPCuspArithmetic.PGL2 F))
    (D : KPCuspCharts.ParabolicData F S) (ρ : S →* rootsOfUnity 3 F)
    (hlattice : ∃ hd : DiscreteTopology
      (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ),
      letI := hd; IsZLattice ℝ (KPCuspFrequencyGap.kernelEuclideanLattice S D ρ))
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (b : KPCuspCharts.Shape F) (t c : ℝ)
    (hgap : ∀ ξ : KPCuspFrequencyGap.Frequency S D ρ,
      (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F)) ≠ 0 →
        c ≤ KPCuspFrequencyGap.horizontalEnergy t b ξ)
    (f : KPCuspGenuineMonodromy.KernelTorus S D ρ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : KPCuspCharts.Horizontal F => f (QuotientAddGroup.mk y)))
    (hzero : (∫ z, f z ∂μ) = 0) :
    c * (∫ z, ‖f z‖ ^ 2 ∂μ) ≤
      (∫ z, torusHorizontalSq S D ρ b t f z ∂μ) := by
  by_cases hc : c ≤ 0
  · exact kernel_torus_poincare_nonpos S D ρ μ b t c hc f
  · obtain ⟨ha, hparseval⟩ := Fourier.kernel_torus_parseval S D ρ hlattice μ hμ hprob
      f (continuous_of_smooth_lift S D ρ f hf)
    obtain ⟨haE, henergy⟩ := Fourier.kernel_torus_energy_parseval
      S D ρ hlattice μ hμ hprob b t f hf
    have ha0 : Fourier.coefficient S D ρ μ f 0 = 0 := by
      simpa [Fourier.coefficient, torusMode_zero] using hzero
    exact kernel_torus_poincare_of_parseval S D ρ μ b t c hgap f
      (Fourier.coefficient S D ρ μ f) ha0 ha haE hparseval henergy

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity

end

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.MeanZeroCoercivity
section









section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

variable {F : Type} [Field F] [NumberField F]
private theorem rotation (L : ℂ →L[ℝ] ℂ) (u : ℂ) :
    ‖L u‖ ^ 2 + ‖L (u * Complex.I)‖ ^ 2 =
      ‖u‖ ^ 2 * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) := by
  have h (z : ℂ) : L z = z.re • L 1 + z.im • L Complex.I := by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  rw [h u, h (u * Complex.I)]
  simp only [Complex.mul_I_re, Complex.mul_I_im]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im]
  ring

variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}
private theorem lift_eq (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (v : Representative ζ hζ S ρ V T) (b : KPCuspCharts.Shape F) (t : Set.Ioi T) :
    (fun y : KPCuspCharts.Horizontal F => v.torusSlice G H b t (QuotientAddGroup.mk y)) =
      (fun y => v.scalar ((y,b),t.val)) := by
  funext y
  have h := H.realization_formula (H.realization.symm (v.horizontalSlice G b t)) y
  simp only [LinearEquiv.apply_symm_apply] at h
  exact h.symm
private theorem smooth_cross (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (t : Set.Ioi T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : KPCuspCharts.Cross F => v.scalar (x,t.val)) := by
  apply v.smooth.comp_contDiff
  · have hh : ContDiff ℝ (⊤ : ℕ∞) (KPCuspCharts.toArch F) :=
      (KPCuspCharts.toArch_contDiff F).of_le (by simp)
    exact hh.comp (contDiff_id.prodMk contDiff_const)
  · intro x
    change T < KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F (x,t.val))
    rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact t.property
private theorem slice_deriv (f : KPCuspCharts.Cross F → ℂ)
    (hf : Differentiable ℝ f) (y : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) :
    fderiv ℝ (fun z => f (z,b)) y =
      (fderiv ℝ f (y,b)).comp (ContinuousLinearMap.inl ℝ _ _) := by
  exact ((hf (y,b)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const b y))).fderiv
private theorem continuous_energy (f : KPCuspCharts.Cross F → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    Continuous (fun x : KPCuspCharts.Cross F =>
      ∑ i, Real.exp (2 * (t + (x.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i)) *
        (‖fderiv ℝ (fun z => f (z,x.2)) x.1 (Pi.single i 1)‖ ^ 2 +
         ‖fderiv ℝ (fun z => f (z,x.2)) x.1 (Pi.single i Complex.I)‖ ^ 2)) := by
  simp_rw [slice_deriv f (hf.differentiable (by simp))]
  apply continuous_finsetSum
  intro i hi
  apply Continuous.mul
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.add
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))))
  · exact (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).add
      (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2)

 def diagonal (a : KPCuspCharts.Horizontal F) :
    KPCuspCharts.Horizontal F →L[ℝ] KPCuspCharts.Horizontal F :=
  ContinuousLinearMap.pi (fun i => a i • ContinuousLinearMap.proj i)
private theorem diagonal_single (a : KPCuspCharts.Horizontal F)
    (i : Fin (KPCuspLogShape.dimension F)) (z : ℂ) :
    diagonal a (Pi.single i z) = Pi.single i (a i * z) := by
  ext j
  by_cases h : j = i
  · subst j; simp [diagonal]
  · simp [diagonal, Pi.single_eq_of_ne h]
private theorem transformed_deriv
    (f g : KPCuspCharts.Horizontal F → ℂ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (a b y : KPCuspCharts.Horizontal F) (c : ℂ)
    (he : ∀ z, g (diagonal a z + b) = c * f z) :
    (fderiv ℝ g (diagonal a y + b)).comp (diagonal a) = c • fderiv ℝ f y := by
  have hd := (hg _).hasFDerivAt.comp y
    ((diagonal a).hasFDerivAt.add_const b)
  have hc := (hf y).hasFDerivAt.const_mul c
  have hh : (fun z => g (diagonal a z + b)) = (fun z => c * f z) := funext he
  change HasFDerivAt (fun z => g (diagonal a z + b)) _ y at hd
  rw [hh] at hd
  exact hd.unique hc
private theorem derivative_rotation
    (f g : KPCuspCharts.Horizontal F → ℂ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (a b y : KPCuspCharts.Horizontal F) (c : ℂ)
    (hc : ‖c‖ = 1) (he : ∀ z, g (diagonal a z + b) = c * f z)
    (i : Fin (KPCuspLogShape.dimension F)) :
    ‖a i‖ ^ 2 *
      (‖fderiv ℝ g (diagonal a y + b) (Pi.single i 1)‖ ^ 2 +
       ‖fderiv ℝ g (diagonal a y + b) (Pi.single i Complex.I)‖ ^ 2) =
      ‖fderiv ℝ f y (Pi.single i 1)‖ ^ 2 +
       ‖fderiv ℝ f y (Pi.single i Complex.I)‖ ^ 2 := by
  let L := (fderiv ℝ g (diagonal a y + b)).comp (ContinuousLinearMap.single ℝ (fun _ => ℂ) i)
  have hh := rotation L (a i)
  have hd := transformed_deriv f g hf hg a b y c he
  have hz (z : ℂ) : fderiv ℝ g (diagonal a y + b) (Pi.single i (a i * z)) =
      c * fderiv ℝ f y (Pi.single i z) := by
    have h := congrArg (fun A : KPCuspCharts.Horizontal F →L[ℝ] ℂ => A (Pi.single i z)) hd
    simpa only [ContinuousLinearMap.comp_apply, diagonal_single,
      ContinuousLinearMap.smul_apply, smul_eq_mul] using h
  dsimp [L] at hh
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply] at hh
  have hz1 := hz 1
  simp only [mul_one] at hz1
  rw [hz1, hz Complex.I, norm_mul, norm_mul, hc, one_mul, one_mul] at hh
  exact hh.symm

private theorem chi_norm (s : S) :
    ‖(KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨3, by decide, ?_⟩
  have hp : (ρ s) ^ 3 = 1 := by
    apply Subtype.ext
    exact (mem_rootsOfUnity 3 _).mp (ρ s).property
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun u => (KPCuspGenuineMonodromy.chi F ζ hζ u : ℂ)) hp
private theorem invariant_energy
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (t : Set.Ioi T) (s : S)
    (x : KPCuspCharts.Cross F) :
    let en := fun x : KPCuspCharts.Cross F =>
      ∑ i, Real.exp (2 * (t.val + (x.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i)) *
        (‖fderiv ℝ (fun z => v.scalar ((z,x.2),t.val)) x.1 (Pi.single i 1)‖ ^ 2 +
         ‖fderiv ℝ (fun z => v.scalar ((z,x.2),t.val)) x.1 (Pi.single i Complex.I)‖ ^ 2)
    en (G.crossAction s x) = en x := by
  obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
  rw [G.crossAction_formula s A hA hc]
  let a := KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F)
  let b := KPCuspCharts.embedding F (A 0 1 / A 1 1)
  let l := KPCuspLogShape.logarithm F hF D.E D.integralUnits (Additive.ofMul (D.ratio s))
  let c : ℂ := KPCuspGenuineMonodromy.chi F ζ hζ (ρ s)
  let f := fun z => v.scalar ((z,x.2),t.val)
  let g := fun z => v.scalar ((z,x.2 + l),t.val)
  have hf : Differentiable ℝ f :=
    ((smooth_cross G v t).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hg : Differentiable ℝ g :=
    ((smooth_cross G v t).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have he : ∀ z, g (diagonal a z + b) = c * f z := by
    intro z
    have hh : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
        (KPCuspCharts.toArch F ((z,x.2),t.val)) := by
      rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
      exact t.property
    have hh := v.equivariant s (KPCuspCharts.toArch F ((z,x.2),t.val)) hh
    rw [G.actual_action s A hA hc] at hh
    exact hh
  change (∑ i, Real.exp (2 * (t.val + ((x.2 + l : KPCuspCharts.Shape F) :
      Fin (KPCuspLogShape.dimension F) → ℝ) i)) *
      (‖fderiv ℝ g (diagonal a x.1 + b) (Pi.single i 1)‖ ^ 2 +
       ‖fderiv ℝ g (diagonal a x.1 + b) (Pi.single i Complex.I)‖ ^ 2)) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hn : ‖a i‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    exact (map_ne_zero (KPCusp.complexPlace F i).embedding).mpr (Units.ne_zero _)
  have hl : (l : Fin (KPCuspLogShape.dimension F) → ℝ) i = Real.log ‖a i‖ := by
    simp [l, a, KPCuspLogShape.logarithm, KPCuspLogShape.logRatio,
      KPCuspCharts.embedding, NumberField.InfinitePlace.norm_embedding_eq]
  have hw : Real.exp (2 * (t.val + ((x.2 + l : KPCuspCharts.Shape F) :
      Fin (KPCuspLogShape.dimension F) → ℝ) i)) =
      Real.exp (2 * (t.val + (x.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i)) * ‖a i‖ ^ 2 := by
    change Real.exp (2 * (t.val + ((x.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i +
      (l : Fin (KPCuspLogShape.dimension F) → ℝ) i))) = _
    rw [hl, show 2 * (t.val + ((x.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i +
      Real.log ‖a i‖)) = 2 * (t.val + (x.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i) +
      (Real.log ‖a i‖ + Real.log ‖a i‖) by ring,
      Real.exp_add, Real.exp_add, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hn.symm), sq]
  rw [hw, mul_assoc, derivative_rotation f g hf hg a b x.1 c (chi_norm s) he i]

theorem horizontal_energy_continuous_invariant
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    {V : Submodule ℂ ℂ} {T : ℝ}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (v : Representative ζ hζ S ρ V T) (t : Set.Ioi T) :
    let energy : KPCuspCharts.Cross F → ℝ := fun x =>
      torusHorizontalSq S D ρ x.2 t.val (v.torusSlice G H x.2 t)
        (QuotientAddGroup.mk x.1)
    Continuous energy ∧ ∀ (s : S) (x : KPCuspCharts.Cross F),
      energy (G.crossAction s x) = energy x := by
  dsimp only
  have heq (x : KPCuspCharts.Cross F) :
      torusHorizontalSq S D ρ x.2 t.val (v.torusSlice G H x.2 t)
          (QuotientAddGroup.mk x.1) =
      ∑ i, Real.exp (2 * (t.val + (x.2 : Fin (KPCuspLogShape.dimension F) → ℝ) i)) *
        (‖fderiv ℝ (fun z => v.scalar ((z,x.2),t.val)) x.1 (Pi.single i 1)‖ ^ 2 +
         ‖fderiv ℝ (fun z => v.scalar ((z,x.2),t.val)) x.1 (Pi.single i Complex.I)‖ ^ 2) := by
    rw [torusHorizontalSq_mk, lift_eq]
  simp_rw [heq]
  exact ⟨continuous_energy _ (smooth_cross G v t) t.val, invariant_energy G v t⟩

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
  {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
  {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
  {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}

def mulHom (s : S) : KPCuspCharts.Horizontal F →+ KPCuspCharts.Horizontal F where
  toFun y := fun i => KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i * y i
  map_zero' := by funext i; simp
  map_add' y z := by funext i; simp [mul_add]

private theorem kernel_borel (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V) :
    BorelSpace (KPCuspGenuineMonodromy.KernelTorus S D ρ) := by
  obtain ⟨hd, hf⟩ := G.lattice
  letI := hd
  have hle : KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ) ≤
      KPCuspCharts.translationLattice F D.L := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, H.kernel_le hx, rfl⟩
  letI : DiscreteTopology (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ)) :=
    DiscreteTopology.of_subset hd hle
  letI : IsClosed (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice S D ρ) : Set (KPCuspCharts.Horizontal F)) :=
    AddSubgroup.isClosed_of_discreteTopology
  exact AddCosetSpace.borelSpace
private theorem monodromy_preserving (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ) (s : S) :
    MeasurePreserving (H.monodromy s) μ μ := by
  letI := kernel_borel G H
  letI := H.compact
  letI := hμ
  letI := hprob
  let M := H.monodromy s
  let e : KPCuspGenuineMonodromy.KernelTorus S D ρ ≃ₜ
      KPCuspGenuineMonodromy.KernelTorus S D ρ :=
    M.trans (Homeomorph.addRight (- M 0))
  have hadd : ∀ x y, e (x + y) = e x + e y := by
    intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
        change M (QuotientAddGroup.mk x + QuotientAddGroup.mk y) + - M 0 =
          (M (QuotientAddGroup.mk x) + - M 0) + (M (QuotientAddGroup.mk y) + - M 0)
        simp only [← sub_eq_add_neg]
        rw [← QuotientAddGroup.mk_add]
        have hz : (0 : KPCuspGenuineMonodromy.KernelTorus S D ρ) = QuotientAddGroup.mk (0 : KPCuspCharts.Horizontal F) := rfl
        simp only [M, hz, H.monodromy_formula s A _ hA hc]
        simp only [Pi.zero_apply, mul_zero, zero_add]
        rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub,
          ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
        congr 1
        ext i
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
  let a : KPCuspGenuineMonodromy.KernelTorus S D ρ ≃ₜ+
      KPCuspGenuineMonodromy.KernelTorus S D ρ :=
    ⟨{ e.toEquiv with map_add' := hadd }, e.continuous, e.symm.continuous⟩
  letI : (μ.map a).IsAddHaarMeasure := a.isAddHaarMeasure_map μ
  letI : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff a.continuous.measurable.aemeasurable).mpr hprob
  have ha : MeasurePreserving a μ μ :=
    ⟨a.continuous.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  have hp := (measurePreserving_add_right μ (M 0)).comp ha
  convert hp using 1
  ext z
  change M z = (M z + - M 0) + M 0
  abel
private theorem slice_mk {T : ℝ} (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (v : Representative ζ hζ S ρ V T) (b : KPCuspCharts.Shape F)
    (t : Set.Ioi T) (y : KPCuspCharts.Horizontal F) :
    v.torusSlice G H b t (QuotientAddGroup.mk y) = v.scalar ((y,b),t.val) := by
  have h := H.realization_formula (H.realization.symm (v.horizontalSlice G b t)) y
  simp only [LinearEquiv.apply_symm_apply] at h
  exact h.symm

private theorem scalar_norm_action {T : ℝ} (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (t : Set.Ioi T)
    (s : S) (x : KPCuspCharts.Cross F) :
    ‖v.scalar (G.crossAction s x, t.val)‖ = ‖v.scalar (x, t.val)‖ := by
  obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
  rw [G.crossAction_formula s A hA hc]
  have hh : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (KPCuspCharts.toArch F (x, t.val)) := by
    rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact t.property
  have he := v.equivariant s (KPCuspCharts.toArch F (x, t.val)) hh
  rw [G.actual_action s A hA hc] at he
  change v.scalar (KPCuspCharts.crossAffine F hF D.E D.integralUnits
      (D.ratio s) (A 0 1 / A 1 1) x, t.val) =
    (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * v.scalar (x, t.val) at he
  have hu : ‖(KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ)‖ = 1 := by
    apply IsOfFinOrder.norm_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨3, by decide, ?_⟩
    have hp : (ρ s) ^ 3 = 1 := by
      apply Subtype.ext
      exact (mem_rootsOfUnity 3 _).mp (ρ s).property
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u => (KPCuspGenuineMonodromy.chi F ζ hζ u : ℂ)) hp
  rw [he, norm_mul, hu, one_mul]

theorem slice_coercivity_transport
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    {V : Submodule ℂ ℂ} {T : ℝ}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (B : Set (KPCuspCharts.Shape F))
    (hcover : ∀ b : KPCuspCharts.Shape F, ∃ b' ∈ B,
      (QuotientAddGroup.mk b : KPCuspCharts.Base F hF D.E D.integralUnits) =
        QuotientAddGroup.mk b')
    (v : Representative ζ hζ S ρ V T) (c : ℝ)
    (hslice : ∀ b ∈ B, ∀ t : Set.Ioi T,
      (c * Real.exp (2 * t.val)) *
          (∫ z, ‖v.torusSlice G H b t z‖ ^ 2 ∂μ) ≤
        (∫ z, torusHorizontalSq S D ρ b t.val (v.torusSlice G H b t) z ∂μ)) :
    ∀ (b : KPCuspCharts.Shape F) (t : Set.Ioi T),
      (c * Real.exp (2 * t.val)) *
          (∫ z, ‖v.torusSlice G H b t z‖ ^ 2 ∂μ) ≤
        (∫ z, torusHorizontalSq S D ρ b t.val (v.torusSlice G H b t) z ∂μ) := by
  intro b t
  obtain ⟨b', hb', hbb'⟩ := hcover b
  have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hbb'
  change b - b' ∈ (KPCuspLogShape.logarithm F hF D.E D.integralUnits).range at hmem
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨s, hs⟩ := D.surjective u.toMul
  have hshape : b' + KPCuspLogShape.logarithm F hF D.E D.integralUnits
      (Additive.ofMul (D.ratio s)) = b := by
    rw [hs]
    change b' + KPCuspLogShape.logarithm F hF D.E D.integralUnits u = b
    rw [hu]
    abel
  have hcross (y : KPCuspCharts.Horizontal F) :
      (QuotientAddGroup.mk (G.crossAction s (y,b')).1,
        (G.crossAction s (y,b')).2) = (H.monodromy s (QuotientAddGroup.mk y), b) := by
    obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
    rw [G.crossAction_formula s A hA hc]
    simp only [KPCuspCharts.crossAffine, KPCuspCharts.affine, hshape, H.monodromy_formula s A _ hA hc]
  have hm : ∀ z, ‖v.torusSlice G H b t (H.monodromy s z)‖ ^ 2 =
      ‖v.torusSlice G H b' t z‖ ^ 2 := by
    intro z
    induction z using Quotient.inductionOn with
    | h y =>
      have h := congrArg (fun p => ‖v.torusSlice G H p.2 t p.1‖ ^ 2) (hcross y)
      rw [← h]
      simp only [slice_mk]
      rw [scalar_norm_action G v t s (y,b')]
  have he : ∀ z, torusHorizontalSq S D ρ b t.val (v.torusSlice G H b t) (H.monodromy s z) =
      torusHorizontalSq S D ρ b' t.val (v.torusSlice G H b' t) z := by
    intro z
    induction z using Quotient.inductionOn with
    | h y =>
      have h := congrArg (fun p => torusHorizontalSq S D ρ p.2 t.val
        (v.torusSlice G H p.2 t) p.1) (hcross y)
      rw [← h]
      exact (horizontal_energy_continuous_invariant G H v t).2 s (y,b')
  letI := kernel_borel G H
  have hp := monodromy_preserving G H μ hμ hprob s
  have im := hp.integral_comp (H.monodromy s).toMeasurableEquiv.measurableEmbedding
    (fun z => ‖v.torusSlice G H b t z‖ ^ 2)
  have ie := hp.integral_comp (H.monodromy s).toMeasurableEquiv.measurableEmbedding
    (fun z => torusHorizontalSq S D ρ b t.val (v.torusSlice G H b t) z)
  simp_rw [hm] at im
  simp_rw [he] at ie
  rw [← im, ← ie]
  exact hslice b' hb' t

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

theorem gradientSq_cross_section_integrable
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    {V : Submodule ℂ ℂ} {T : ℝ}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (t : Set.Ioi T) :
    Integrable (fun x : KPCuspCharts.Cross F => v.gradientSq (x, t.val))
      ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := by
  have hgeom := KPCompactGreenRadialIntegrability.gradientSq_continuousOn_and_invariant G v
  have hcont : Continuous (fun x : KPCuspCharts.Cross F => v.gradientSq (x, t.val)) :=
    hgeom.1.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => t.property)
  have hinv : ∀ x y : KPCuspCharts.Cross F, KPCuspCharts.crossRelation F S x y →
      v.gradientSq (x, t.val) = v.gradientSq (y, t.val) := by
    intro x y hxy
    exact hgeom.2 ⟨(x, t.val), t.property⟩ ⟨(y, t.val), t.property⟩
      ((KPCuspCharts.highRelation_product F hF S D T _ _).mpr ⟨hxy, rfl⟩)
  let energy : KPCuspCharts.CrossQuotient F S → ℝ :=
    Quotient.lift (fun x => v.gradientSq (x, t.val)) hinv
  have hecont : Continuous energy := hcont.quotient_lift hinv
  letI := G.compact_cross
  letI : IsFiniteMeasure G.sectionMeasure := G.finite_sectionMeasure
  have hmap : IsFiniteMeasure (Measure.map (Quotient.mk (KPCuspCharts.crossRelation F S))
      ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain)) := by
    rw [← G.sectionMeasure_formula]
    infer_instance
  letI := hmap
  letI : IsFiniteMeasure ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) :=
    Measure.isFiniteMeasure_of_map
      (f := Quotient.mk (KPCuspCharts.crossRelation F S))
      measurable_quotient_mk''.aemeasurable
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hecont.continuousOn
  refine ⟨hcont.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C) ?_⟩
  exact Filter.Eventually.of_forall fun x =>
    hC (Quotient.mk (KPCuspCharts.crossRelation F S) x) (Set.mem_univ _)

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
  {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
  {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
  {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}

theorem gradientSq_nonneg (v : Representative ζ hζ S ρ V T)
    (p : KPCuspCharts.Coordinates F) : 0 ≤ v.gradientSq p := by
  unfold Representative.gradientSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _

theorem cross_section_coercivity_zero (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (t : Set.Ioi T) :
    ((0 : ℝ) * Real.exp (2 * t.val)) *
      (∫ x : KPCuspCharts.Cross F, ‖v.scalar (x, t.val)‖ ^ 2
        ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain) ≤
      (∫ x : KPCuspCharts.Cross F, v.gradientSq (x, t.val)
        ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := by
  simp only [zero_mul]
  exact integral_nonneg fun x => gradientSq_nonneg v (x, t.val)

theorem scalar_norm_crossAffine
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (t : Set.Ioi T)
    (s : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : Matrix.ProjGenLinGroup.mk A = (s : KPCuspArithmetic.PGL2 F))
    (hc : A 1 0 = 0) (x : KPCuspCharts.Cross F) :
    ‖v.scalar (KPCuspCharts.crossAffine F hF D.E D.integralUnits
      (D.ratio s) (A 0 1 / A 1 1) x, t.val)‖ = ‖v.scalar (x, t.val)‖ := by
  have hh : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (KPCuspCharts.toArch F (x, t.val)) := by
    rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact t.property
  have he := v.equivariant s (KPCuspCharts.toArch F (x, t.val)) hh
  rw [G.actual_action s A hA hc] at he
  change v.scalar (KPCuspCharts.crossAffine F hF D.E D.integralUnits
      (D.ratio s) (A 0 1 / A 1 1) x, t.val) =
    (KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ) * v.scalar (x, t.val) at he
  have hu : ‖(KPCuspGenuineMonodromy.chi F ζ hζ (ρ s) : ℂ)‖ = 1 := by
    apply IsOfFinOrder.norm_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨3, by decide, ?_⟩
    have hp : (ρ s) ^ 3 = 1 := by
      apply Subtype.ext
      exact (mem_rootsOfUnity 3 _).mp (ρ s).property
    simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u => (KPCuspGenuineMonodromy.chi F ζ hζ u : ℂ)) hp
  rw [he, norm_mul, hu, one_mul]

theorem scalar_norm_crossAction
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (t : Set.Ioi T)
    (s : S) (x : KPCuspCharts.Cross F) :
    ‖v.scalar (G.crossAction s x, t.val)‖ = ‖v.scalar (x, t.val)‖ := by
  obtain ⟨A, hA, hc⟩ := D.upper s.val s.property
  rw [G.crossAction_formula s A hA hc]
  exact scalar_norm_crossAffine G v t s A hA hc x

theorem scalar_slice_continuous
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (t : Set.Ioi T) :
    Continuous (fun x : KPCuspCharts.Cross F => v.scalar (x, t.val)) := by
  have hx : Continuous (fun x : KPCuspCharts.Cross F => KPCuspCharts.toArch F (x, t.val)) :=
    (KPCuspCharts.toArch_contDiff F).continuous.comp (continuous_id.prodMk continuous_const)
  exact v.smooth.continuousOn.comp_continuous hx (fun x => by
    change T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (KPCuspCharts.toArch F (x, t.val))
    rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact t.property)

 def horizontalRealLinear (d : ℕ) : (Fin d → ℂ) →L[ℝ] HyperbolicChart.Space d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d × Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j =>
      if j.2 = 0 then Complex.reCLM.comp (ContinuousLinearMap.proj j.1)
      else if j.2 = 1 then Complex.imCLM.comp (ContinuousLinearMap.proj j.1)
      else 0))
private theorem horizontalRealLinear_apply (d : ℕ) (y : Fin d → ℂ) (j : Fin d × Fin 3) :
    horizontalRealLinear d y j = if j.2 = 0 then (y j.1).re else
      if j.2 = 1 then (y j.1).im else 0 := by
  change (if j.2 = 0 then Complex.reCLM.comp (ContinuousLinearMap.proj j.1)
      else if j.2 = 1 then Complex.imCLM.comp (ContinuousLinearMap.proj j.1)
      else (0 : (Fin d → ℂ) →L[ℝ] ℝ)) y = _
  split_ifs <;> rfl

private theorem horizontalRealLinear_single_one (d : ℕ) (i : Fin d) :
    horizontalRealLinear d (Pi.single i 1) = HyperbolicChart.coordinateVector d i 0 := by
  ext ⟨j, k⟩
  simp only [horizontalRealLinear_apply, HyperbolicChart.coordinateVector,
    PiLp.toLp_apply]
  by_cases hi : j = i
  · subst i
    fin_cases k <;> simp
  · fin_cases k <;> simp [Pi.single_eq_of_ne hi, hi, Prod.ext_iff]
private theorem horizontalRealLinear_single_I (d : ℕ) (i : Fin d) :
    horizontalRealLinear d (Pi.single i Complex.I) = HyperbolicChart.coordinateVector d i 1 := by
  ext ⟨j, k⟩
  simp only [horizontalRealLinear_apply, HyperbolicChart.coordinateVector,
    PiLp.toLp_apply]
  by_cases hi : j = i
  · subst i
    fin_cases k <;> simp
  · fin_cases k <;> simp [Pi.single_eq_of_ne hi, hi, Prod.ext_iff]

private theorem smooth_arch (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff.prodMk
       (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff
private theorem arch_real (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]
private theorem representative_differentiableAt (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (x : KPCuspCharts.Cross F) (t : Set.Ioi T) :
    DifferentiableAt ℝ (v.val ∘ arch (KPCuspLogShape.dimension F))
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (x, t.val))) := by
  have hh : Continuous (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)) := by
    unfold KPCuspLogShape.meanHeight
    exact (continuous_finsetSum _ (fun i _ => (continuous_apply i).snd)).div_const _
  have ho : IsOpen {z : KPArch.Space (KPCuspLogShape.dimension F) |
      T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} :=
    isOpen_lt continuous_const hh
  have hp : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F (x, t.val)))) := by
    rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact t.property
  exact ((v.smooth.contDiffAt (ho.mem_nhds hp)).comp _
    (smooth_arch _).contDiffAt).differentiableAt (by simp)

private theorem horizontal_real_deriv (b : KPCuspCharts.Shape F) (t : ℝ)
    (y : KPCuspCharts.Horizontal F) :
    HasFDerivAt (fun z : KPCuspCharts.Horizontal F => real (KPCuspLogShape.dimension F)
      (KPCuspCharts.toArch F ((z,b),t))) (horizontalRealLinear (KPCuspLogShape.dimension F)) y := by
  have he : (fun z : KPCuspCharts.Horizontal F => real (KPCuspLogShape.dimension F)
      (KPCuspCharts.toArch F ((z,b),t))) =
      fun z => horizontalRealLinear (KPCuspLogShape.dimension F) z +
        real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((0,b),t)) := by
    funext z
    ext ⟨i,k⟩
    fin_cases k <;> simp [real, KPCuspCharts.toArch, horizontalRealLinear_apply]
  rw [he]
  exact (horizontalRealLinear _).hasFDerivAt.add_const _

private theorem scalar_slice_fderiv (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (b : KPCuspCharts.Shape F)
    (t : Set.Ioi T) (y : KPCuspCharts.Horizontal F) :
    fderiv ℝ (fun z : KPCuspCharts.Horizontal F => v.scalar ((z,b),t.val)) y =
      (fderiv ℝ (v.val ∘ arch (KPCuspLogShape.dimension F))
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((y,b),t.val)))).comp
          (horizontalRealLinear (KPCuspLogShape.dimension F)) := by
  have he : (fun z : KPCuspCharts.Horizontal F => v.scalar ((z,b),t.val)) =
      (v.val ∘ arch (KPCuspLogShape.dimension F)) ∘
        (fun z => real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((z,b),t.val))) := by
    funext z
    simp [Function.comp_def, arch_real, Representative.scalar]
  rw [he]
  exact ((representative_differentiableAt G v (y,b) t).hasFDerivAt.comp y
    (horizontal_real_deriv b t.val y)).fderiv

theorem torusSlice_mk (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (v : Representative ζ hζ S ρ V T) (b : KPCuspCharts.Shape F)
    (t : Set.Ioi T) (y : KPCuspCharts.Horizontal F) :
    v.torusSlice G H b t (QuotientAddGroup.mk y) = v.scalar ((y,b),t.val) := by
  have h := H.realization_formula (H.realization.symm (v.horizontalSlice G b t)) y
  simp only [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem torusHorizontalSq_le_gradientSq (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (v : Representative ζ hζ S ρ V T) (b : KPCuspCharts.Shape F)
    (t : Set.Ioi T) (y : KPCuspCharts.Horizontal F) :
    torusHorizontalSq S D ρ b t.val (v.torusSlice G H b t) (QuotientAddGroup.mk y) ≤
      v.gradientSq ((y,b),t.val) := by
  rw [torusHorizontalSq_mk]
  have he : (fun z : KPCuspCharts.Horizontal F =>
      v.torusSlice G H b t (QuotientAddGroup.mk z)) =
      (fun z => v.scalar ((z,b),t.val)) := funext (torusSlice_mk G H v b t)
  rw [he, scalar_slice_fderiv G v b t y]
  simp only [ContinuousLinearMap.comp_apply, horizontalRealLinear_single_one,
    horizontalRealLinear_single_I]
  unfold Representative.gradientSq
  dsimp only
  apply Finset.sum_le_sum
  intro i hi
  simp only [Fin.sum_univ_three, HyperbolicChart.differential,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_def,
    Fin.succ_zero_eq_one, HyperbolicChart.coordinateDerivative, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  simp only [real, KPCuspCharts.toArch, PiLp.toLp_apply,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [← Real.exp_nat_mul]
  simp only [Function.comp_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Nat.cast_ofNat,
    Fin.succ_zero_eq_one]
  nlinarith [sq_nonneg (‖fderiv ℝ (v.val ∘ arch (KPCuspLogShape.dimension F))
      (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F ((y,b),t.val)))
      (HyperbolicChart.coordinateVector (KPCuspLogShape.dimension F) i 2)‖)]

theorem cross_section_coercivity
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    {V : Submodule ℂ ℂ} {T : ℝ}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus S D ρ))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (B : Set (KPCuspCharts.Shape F)) (hB : IsCompact B)
    (hcover : ∀ b : KPCuspCharts.Shape F, ∃ b' ∈ B,
      (QuotientAddGroup.mk b : KPCuspCharts.Base F hF D.E D.integralUnits) =
        QuotientAddGroup.mk b')
    (v : Representative ζ hζ S ρ V T) (c : ℝ) (hc : 0 ≤ c)
    (hslice : ∀ b ∈ B, ∀ t : Set.Ioi T,
      (c * Real.exp (2 * t.val)) *
          (∫ z, ‖v.torusSlice G H b t z‖ ^ 2 ∂μ) ≤
        (∫ z, torusHorizontalSq S D ρ b t.val (v.torusSlice G H b t) z ∂μ)) :
    ∀ t : Set.Ioi T,
      (c * Real.exp (2 * t.val)) *
          (∫ x : KPCuspCharts.Cross F, ‖v.scalar (x, t.val)‖ ^ 2
            ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain) ≤
        (∫ x : KPCuspCharts.Cross F, v.gradientSq (x, t.val)
          ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain) := by
  intro t
  by_cases hzero : c = 0
  · subst c
    exact cross_section_coercivity_zero G v t
  let mass : KPCuspGenuineMonodromy.KernelTorus S D ρ → KPCuspCharts.Shape F → ℝ :=
    fun z b => ‖v.torusSlice G H b t z‖ ^ 2
  let energy : KPCuspGenuineMonodromy.KernelTorus S D ρ → KPCuspCharts.Shape F → ℝ :=
    fun z b => torusHorizontalSq S D ρ b t.val (v.torusSlice G H b t) z
  have hm_cont : Continuous (fun x : KPCuspCharts.Cross F =>
      mass (QuotientAddGroup.mk x.1) x.2) := by
    simp only [mass, torusSlice_mk, Prod.eta]
    exact (scalar_slice_continuous G v t).norm.pow 2
  have hm_inv : ∀ (s : S) (x : KPCuspCharts.Cross F),
      mass (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        mass (QuotientAddGroup.mk x.1) x.2 := by
    intro s x
    simp only [mass, torusSlice_mk]
    exact congrArg (fun r : ℝ => r ^ 2) (scalar_norm_crossAction G v t s x)
  have he_data := CrossSection.horizontal_energy_continuous_invariant G H v t
  change Continuous (fun x : KPCuspCharts.Cross F =>
      energy (QuotientAddGroup.mk x.1) x.2) ∧
    (∀ (s : S) (x : KPCuspCharts.Cross F),
      energy (QuotientAddGroup.mk (G.crossAction s x).1) (G.crossAction s x).2 =
        energy (QuotientAddGroup.mk x.1) x.2) at he_data
  have hfiber := CrossSection.slice_coercivity_transport G H μ hμ hprob B
    hcover v c hslice
  have hcomp := CrossSection.invariant_fiber_integral_comparison G μ hμ hprob
    mass energy hm_cont he_data.1 hm_inv he_data.2 (c * Real.exp (2 * t.val))
      (fun b => hfiber b t)
  have hg := CrossSection.gradientSq_cross_section_integrable G v t
  have hle : ∀ x : KPCuspCharts.Cross F,
      energy (QuotientAddGroup.mk x.1) x.2 ≤ v.gradientSq (x, t.val) := by
    intro x
    exact torusHorizontalSq_le_gradientSq G H v x.2 t x.1
  have he_nonneg : ∀ x : KPCuspCharts.Cross F,
      0 ≤ energy (QuotientAddGroup.mk x.1) x.2 := by
    intro x
    exact torusHorizontalSq_nonneg S D ρ x.2 t.val (v.torusSlice G H x.2 t) _
  have he_int : Integrable (fun x : KPCuspCharts.Cross F =>
      energy (QuotientAddGroup.mk x.1) x.2)
        ((volume.prod G.shapeMeasure).restrict G.fundamentalDomain) :=
    hg.mono_nonneg he_data.1.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall he_nonneg) (Filter.Eventually.of_forall hle)
  have hdom := integral_mono he_int hg hle
  simp only [mass, torusSlice_mk] at hcomp
  exact hcomp.trans hdom

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity

theorem smooth_periodic_slice
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    {V : Submodule ℂ ℂ} {T : ℝ}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (H : KPCuspGenuineMonodromy.CuspOutput (ζ := ζ) (hζ := hζ) S D ρ V)
    (v : Representative ζ hζ S ρ V T)
    (b : KPCuspCharts.Shape F) (t : Set.Ioi T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : KPCuspCharts.Horizontal F =>
      v.torusSlice G H b t (QuotientAddGroup.mk y)) := by

  have hpt : ∀ y, v.torusSlice G H b t (QuotientAddGroup.mk y) =
      v.val (KPCuspCharts.toArch F ((y, b), t.val)) := by
    intro y
    have h := H.realization_formula (H.realization.symm (v.horizontalSlice G b t)) y
    simp only [LinearEquiv.apply_symm_apply] at h
    show (H.realization.symm (v.horizontalSlice G b t)).val (QuotientAddGroup.mk y) =
      v.val (KPCuspCharts.toArch F ((y, b), t.val))
    rw [← h]
    rfl
  rw [show (fun y : KPCuspCharts.Horizontal F =>
        v.torusSlice G H b t (QuotientAddGroup.mk y)) =
      (v.val ∘ fun y : KPCuspCharts.Horizontal F =>
        KPCuspCharts.toArch F ((y, b), t.val)) from funext hpt]

  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y : KPCuspCharts.Horizontal F =>
      KPCuspCharts.toArch F ((y, b), t.val)) := by
    rw [contDiff_pi]
    intro i
    simp only [KPCuspCharts.toArch]
    fun_prop

  have hs : ∀ y : KPCuspCharts.Horizontal F,
      KPCuspCharts.toArch F ((y, b), t.val) ∈
        {x | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x} := by
    intro y
    simp only [Set.mem_setOf_eq]
    rw [KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact t.property
  exact v.smooth.comp_contDiff hf hs

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity

theorem integrate_cross_section_coercivity
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)}
    {D : KPCuspCharts.ParabolicData F S} {ρ : S →* rootsOfUnity 3 F}
    {V : Submodule ℂ ℂ} {T : ℝ}
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (c : ℝ) (hc : 0 ≤ c)
    (hcross : ∀ t : Set.Ioi T,
      (c * Real.exp (2 * t.val)) *
          (∫ x : KPCuspCharts.Cross F, ‖v.scalar (x, t.val)‖ ^ 2
            ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain) ≤
        (∫ x : KPCuspCharts.Cross F, v.gradientSq (x, t.val)
          ∂(volume.prod G.shapeMeasure).restrict G.fundamentalDomain))
    (η : ℝ → ℝ) (hη : CompactRadialTest T η) :
    c * (∫ p, Real.exp (2 * p.2) * η p.2 ^ 2 * ‖v.scalar p‖ ^ 2
      ∂chartMeasure G) ≤
      (∫ p, η p.2 ^ 2 * v.gradientSq p ∂chartMeasure G) := by
  let μ := (volume.prod G.shapeMeasure).restrict G.fundamentalDomain
  let ν := KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)
  letI := G.haar_shapeMeasure
  letI : SigmaFinite ν := by
    dsimp [ν, KPCuspCharts.radialMeasure]
    infer_instance
  have hm : chartMeasure G = μ.prod ν := by
    dsimp [chartMeasure, μ]
    rw [← show ν.restrict Set.univ = ν from Measure.restrict_univ,
      Measure.prod_restrict]
    congr 1
    ext p
    simp
  have hi := KPCompactGreen.compact_radial_densities_integrable G v η hη
  have hl : Integrable (fun p : KPCuspCharts.Coordinates F =>
      Real.exp (2 * p.2) * η p.2 ^ 2 * ‖v.scalar p‖ ^ 2) (μ.prod ν) := by
    simpa only [hm] using hi.2.2.1
  have hr : Integrable (fun p : KPCuspCharts.Coordinates F =>
      η p.2 ^ 2 * v.gradientSq p) (μ.prod ν) := by
    simpa only [hm] using hi.1
  rw [hm, integral_prod_symm _ hl, integral_prod_symm _ hr,
    ← integral_const_mul]
  apply integral_mono_ae (hl.integral_prod_right.const_mul c) hr.integral_prod_right
  filter_upwards with t
  simp only [integral_const_mul]
  by_cases ht : T < t
  · have hh := mul_le_mul_of_nonneg_left (hcross ⟨t, ht⟩) (sq_nonneg (η t))
    dsimp only at hh
    convert hh using 1 <;> ring
  · have hz : η t = 0 := by
      by_contra hs
      exact ht (hη.2.2 (subset_tsupport η hs))
    simp [hz]

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy.GapCoercivity

end

end

section

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPMeanZeroWeightedEnergy

theorem mean_zero_gap_specialization
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)}
    {g : KPFiniteCuspAtlas.FiniteCover F ζ hζ}
    {line : KPCuspGenuineMonodromy.LineOutput F ζ hζ U g}
    (A : KPFiniteCuspAtlas.ComponentAtlas F ζ hζ hF U g line)
    (a : Fin A.cuspCount)
    (μ : Measure (KPCuspGenuineMonodromy.KernelTorus _ (A.parabolic a)
      (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
        (KPCuspGenuineMonodromy.Component F ζ hζ U g)
        (A.cusp a) (A.representative a)))))
    (hμ : μ.IsAddHaarMeasure) (hprob : IsProbabilityMeasure μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T : ℝ}
      (v : Representative ζ hζ _
        (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
          (KPCuspGenuineMonodromy.Component F ζ hζ U g)
          (A.cusp a) (A.representative a)))
        (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) T),
      (∀ b t, (∫ y, v.torusSlice (A.geometry a) (A.monodromy a) b t y ∂μ) = 0) →
      ∀ (η : ℝ → ℝ), CompactRadialTest T η →
        c * (∫ p, Real.exp (2 * p.2) * η p.2 ^ 2 * ‖v.scalar p‖ ^ 2
          ∂chartMeasure (A.geometry a)) ≤
        (∫ p, η p.2 ^ 2 * v.gradientSq p ∂chartMeasure (A.geometry a)) := by
  refine ⟨4 * Real.pi ^ 2 * A.frequencyGap, by
    have := A.positive_frequencyGap
    positivity, ?_⟩
  intro T v hv η hη
  have hmode : ∀ b ∈ A.boundedShapes a,
      ∀ ξ : KPCuspFrequencyGap.Frequency _ (A.parabolic a)
        (line.rho.comp (KPCuspGenuineMonodromy.cuspInclusion F
          (KPCuspGenuineMonodromy.Component F ζ hζ U g)
          (A.cusp a) (A.representative a))),
      (ξ : KPCuspFrequencyGap.Euclidean (KPCuspLogShape.dimension F)) ≠ 0 →
        ∀ t : ℝ, 4 * Real.pi ^ 2 * A.frequencyGap * Real.exp (2 * t) ≤
          KPCuspFrequencyGap.horizontalEnergy t b ξ := by
    intro b hb ξ hξ t
    have hgap := A.shortest_frequency a b hb ξ hξ
    dsimp [KPCuspFrequencyGap.horizontalEnergy]
    calc
      _ = (4 * Real.pi ^ 2 * Real.exp (2 * t)) * A.frequencyGap := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)
  have hc : 0 ≤ 4 * Real.pi ^ 2 * A.frequencyGap := by
    have := A.positive_frequencyGap
    positivity
  have hslice : ∀ b ∈ A.boundedShapes a, ∀ t : Set.Ioi T,
      (4 * Real.pi ^ 2 * A.frequencyGap * Real.exp (2 * t.val)) *
          (∫ z, ‖v.torusSlice (A.geometry a) (A.monodromy a) b t z‖ ^ 2 ∂μ) ≤
        (∫ z, GapCoercivity.torusHorizontalSq _ (A.parabolic a) _ b t.val
          (v.torusSlice (A.geometry a) (A.monodromy a) b t) z ∂μ) := by
    intro b hb t
    exact GapCoercivity.kernel_torus_poincare _ (A.parabolic a) _
      ⟨(A.frequencies a).kernel_discrete, (A.frequencies a).kernel_full⟩
      μ hμ hprob b t.val
      (4 * Real.pi ^ 2 * A.frequencyGap * Real.exp (2 * t.val))
      (fun ξ hξ => hmode b hb ξ hξ t.val)
      (v.torusSlice (A.geometry a) (A.monodromy a) b t)
      (GapCoercivity.smooth_periodic_slice (A.geometry a) (A.monodromy a) v b t)
      (hv b t)
  have hcross := GapCoercivity.cross_section_coercivity
    (A.geometry a) (A.monodromy a) μ hμ hprob
    (A.boundedShapes a) (A.compact_boundedShapes a) (A.shapes_cover a)
    v (4 * Real.pi ^ 2 * A.frequencyGap) hc hslice
  exact GapCoercivity.integrate_cross_section_coercivity
    (A.geometry a) v (4 * Real.pi ^ 2 * A.frequencyGap) hc hcross η hη

end DedekindZetaZeroFree.KPMeanZeroWeightedEnergy

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.RootIntegrals.QuotientKernelDetection
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (M : ∀ q, LocalImageData R q)

abbrev RootPoint (_R : PrincipalMellin.ActualRecipe S η) : KPHilbert.Place F → Type
  | Sum.inl _ => ℂ
  | Sum.inr q => q.adicCompletion F

instance rootPointMeasurable (p : KPHilbert.Place F) : MeasurableSpace (RootPoint R p) := by
  cases p <;> infer_instance

def rootMeasure : ∀ p, Measure (RootPoint R p)
  | Sum.inl _ => KPCplxCharacterHaar.characterHaar (1 : ℂˣ)
  | Sum.inr q => (M q).haar

instance rootMeasureSigmaFinite (p : KPHilbert.Place F) : SigmaFinite (rootMeasure R M p) := by
  cases p with
  | inl w =>
    letI := KPCplxCharacterHaar.characterHaar_isAddHaarMeasure (1 : ℂˣ)
    exact inferInstanceAs (SigmaFinite (KPCplxCharacterHaar.characterHaar (1 : ℂˣ)))
  | inr q => exact inferInstanceAs (SigmaFinite (M q).haar)

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.Cusps.AngularShellLaw
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology NNReal ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsActualAngularShellSource
open KPMsActualAngularSource
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (S : SourceRecipe F ζ hζ R P H) (U : Level F ζ hζ)

theorem fullToLevel_continuous (D : Iwasawa F ζ hζ) (V : Level F ζ hζ) :
    Continuous (fullToLevel F ζ hζ D V) :=
  continuous_quotient_mk'.quotient_lift _

theorem fullToLevel_measurable (D : Iwasawa F ζ hζ) (V : Level F ζ hζ) :
    Measurable (fullToLevel F ζ hζ D V) := by
  letI : BorelSpace (FullOmega F ζ hζ D) := ⟨rfl⟩
  letI : BorelSpace (Omega F ζ hζ D V) := ⟨rfl⟩
  exact (fullToLevel_continuous D V).measurable

end DedekindZetaZeroFree.KPMsActualAngularShellSource

end

end
