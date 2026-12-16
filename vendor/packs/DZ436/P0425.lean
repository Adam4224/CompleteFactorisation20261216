-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0415
public import DZ436.P0321
public import DZ436.P0407
public import DZ436.P0323
public import DZ436.P0247
public import DZ436.P0294
public import DZ436.P0242
public import DZ436.P0417
public import DZ436.P0422
public import DZ436.P0416

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Quotients.HaarLocalFiniteness
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology Set

namespace DedekindZetaZeroFree.KPContSectorFixedMeasureLocalFiniteness

open KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport
open KPContSectorQuotientRelationsComparison

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private lemma measure_saturation_inter_domain_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ]
    (μ : Measure G) [μ.IsMulLeftInvariant]
    (D : Set G) (hD : IsFundamentalDomain Γ D μ) (C : Set G) :
    μ ((Quotient.mk (QuotientGroup.rightRel Γ)) ⁻¹'
      ((Quotient.mk (QuotientGroup.rightRel Γ)) '' C) ∩ D) ≤ μ C := by
  classical
  rw [hD.measure_eq_tsum C]
  apply le_trans (measure_mono ?_) (measure_iUnion_le _)
  intro x hx
  obtain ⟨y, hy, he⟩ := hx.1
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact he)
  exact Set.mem_iUnion.mpr ⟨g⁻¹, ⟨⟨y, hy, by
    simpa using (congrArg (fun z => g⁻¹ • z) hg).symm⟩, hx.2⟩⟩

theorem quotientHaar_finiteOnCompacts
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) :
    IsFiniteMeasureOnCompacts R.quotientHaar := by
  letI := R.adelic_isHaar
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  letI : Countable (KubotaRankTwo.GL2 F) := Units.val_injective.countable
  letI : Countable (KPRationalAdelicSplitting.RationalPGL2 F) :=
    (Quotient.mk'_surjective (s := QuotientGroup.leftRel
      (KPRationalAdelicSplitting.rationalScalars F))).countable
  letI : Countable (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) :=
    Set.Countable.to_subtype (Set.countable_range
      (KPSmoothLocalQuotientCharts.rationalSplit F ζ hζ))
  have hp : IsOpenQuotientMap (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hpm : Measurable (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) := hp.continuous.measurable
  letI : IsLocallyFiniteMeasure R.quotientHaar := ⟨fun x => by
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨V, hVo, hgV, hVc⟩ := exists_isOpen_mem_isCompact_closure g
    have hopen := hp.isOpenMap V hVo
    refine ⟨KPSmoothLocalQuotientCharts.quotientMap F ζ hζ '' V,
      hopen.mem_nhds (Set.mem_image_of_mem _ hgV), ?_⟩
    rw [← R.quotient_normalization, Measure.map_apply hpm hopen.measurableSet,
      Measure.restrict_apply (hpm hopen.measurableSet)]
    exact (measure_saturation_inter_domain_le _ _ _ R.domain_fundamental V).trans_lt
      ((measure_mono subset_closure).trans_lt hVc.measure_lt_top)⟩
  infer_instance

private theorem K_U_compact (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    IsCompact (K_U F ζ hζ U : Set (ActualCover F ζ hζ)) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  obtain ⟨e, he⟩ := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_product_splitting F ζ hζ
  let L := (KPContSectorArchSphericalFibers.KInfinity F).prod U.toOpenSubgroup.toSubgroup
  let M := L.map e.toMonoidHom
  have hcompact : IsCompact (M : Set (ActualCover F ζ hζ)) :=
    ((KPContSectorArchSphericalFibers.KInfinity_compact F ζ hζ).prod U.isCompact).image e.continuous
  have hcontain : ((KPSmoothActualFlowData.archimedeanInsertion F ζ hζ) ''
      (KPContSectorArchSphericalFibers.KInfinity F : Set (KPSmoothActualFlowData.GInfinity F)) ∪
      (fun c : FiniteCover F ζ hζ => (c : ActualCover F ζ hζ)) ''
        (U.toOpenSubgroup : Set (FiniteCover F ζ hζ))) ⊆ M := by
    rintro x (⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩)
    · refine ⟨(a, 1), ⟨ha, Subgroup.one_mem _⟩, ?_⟩
      change e (a, 1) = _
      rw [he]; simp
    · refine ⟨(1, c), ⟨Subgroup.one_mem _, hc⟩, ?_⟩
      change e (1, c) = _
      rw [he, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, one_mul]
  have hle : K_U F ζ hζ U ≤ M := (Subgroup.closure_le M).mpr hcontain
  have heq : K_U F ζ hζ U = M := by
    apply le_antisymm hle
    rintro x ⟨⟨a, c⟩, ⟨ha, hc⟩, rfl⟩
    change e (a, c) ∈ K_U F ζ hζ U
    rw [he]
    exact (K_U F ζ hζ U).mul_mem
      (Subgroup.subset_closure (Or.inl ⟨a, ha, rfl⟩))
      (Subgroup.subset_closure (Or.inr ⟨c, hc, rfl⟩))
  rw [heq]
  exact hcompact

private theorem piTilde_compact_preimage (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (hKU : IsCompact (K_U F ζ hζ U : Set (ActualCover F ζ hζ)))
    (K : Set (CoveredSpherical F ζ hζ U)) (hK : IsCompact K) :
    IsCompact ((piTilde F ζ hζ U) ⁻¹' K) := by
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  let p := piTilde F ζ hζ U ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
  have hp : IsOpenMap p := (piTilde_isOpenMap F ζ hζ U).comp
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  have hps : Function.Surjective p := (piTilde_surjective F ζ hζ U).comp Quotient.mk_surjective
  choose V hVo hgV hVc using fun g : ActualCover F ζ hζ => exists_isOpen_mem_isCompact_closure g
  have hcover : K ⊆ ⋃ g : ActualCover F ζ hζ, p '' V g := by
    intro x hx
    obtain ⟨g, rfl⟩ := hps x
    exact mem_iUnion.mpr ⟨g, mem_image_of_mem p (hgV g)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun g => p '' V g)
    (fun g => hp _ (hVo g)) hcover
  let C := ⋃ g ∈ s, closure (V g)
  have hC : IsCompact C := s.finite_toSet.isCompact_biUnion (fun g hg => hVc g)
  have hsub : K ⊆ p '' C := by
    intro x hx
    obtain ⟨g, hg, y, hy, rfl⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_image_of_mem p (mem_iUnion₂.mpr ⟨g, hg, subset_closure hy⟩)
  apply (hC.mul hKU).image continuous_quot_mk |>.of_isClosed_subset
    (hK.isClosed.preimage (piTilde_continuous F ζ hζ U))
  intro x hx
  obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨c, hc, he⟩ := hsub hx
  have he' : coveredActualMap F ζ hζ U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ c) =
      coveredActualMap F ζ hζ U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) :=
    (e F ζ hζ U).injective he
  change DoubleCoset.mk _ _ c = DoubleCoset.mk _ _ g at he'
  obtain ⟨a, ha, b, hb, hg⟩ := DoubleCoset.rel_iff.mp (Quotient.exact he')
  refine ⟨c * b, ⟨c, hc, b, hb, rfl⟩, ?_⟩
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simpa [hg, mul_assoc] using ha

theorem coveredMeasure_finiteOnCompacts
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    IsFiniteMeasureOnCompacts (coveredMeasure F ζ hζ R U) := by
  letI := quotientHaar_finiteOnCompacts F ζ hζ R
  refine ⟨fun K hK => ?_⟩
  rw [coveredMeasure, Measure.map_apply (piTilde_continuous F ζ hζ U).measurable
    hK.measurableSet]
  exact (piTilde_compact_preimage F ζ hζ U (K_U_compact F ζ hζ U) K hK).measure_lt_top

theorem sphericalMeasure_finiteOnCompacts
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    IsFiniteMeasureOnCompacts
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) := by
  letI := coveredMeasure_finiteOnCompacts F ζ hζ R U
  rw [← map_q_coveredMeasure F ζ hζ R P U]
  refine ⟨fun K hK => ?_⟩
  rw [Measure.map_apply
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable
    hK.measurableSet]
  exact (KPContSectorSmoothFramesSupport.q_closed_and_proper F ζ hζ U).2 K hK |>.measure_lt_top

theorem coveredMeasure_regular
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    (coveredMeasure F ζ hζ R U).Regular := by
  letI := coveredMeasure_finiteOnCompacts F ζ hζ R U
  letI := KPContSectorQuotientRelationsComparison.instPolishSpaceCoveredSpherical F ζ hζ U
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable (CoveredSpherical F ζ hζ U)
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

theorem sphericalMeasure_regular
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).Regular := by
  letI := sphericalMeasure_finiteOnCompacts F ζ hζ R P U
  letI := KPContSectorQuotientRelationsComparison.instPolishSpaceRawXU F ζ hζ U
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable
    (KPMsFixedHaarDisintegration.Spherical F ζ hζ U)
  exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

theorem coveredMeasure_sigmaFinite
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    SigmaFinite (coveredMeasure F ζ hζ R U) := by
  letI := coveredMeasure_finiteOnCompacts F ζ hζ R U
  letI := KPContSectorQuotientRelationsComparison.instPolishSpaceCoveredSpherical F ζ hζ U
  infer_instance

theorem sphericalMeasure_sigmaFinite
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    SigmaFinite (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) := by
  letI := sphericalMeasure_finiteOnCompacts F ζ hζ R P U
  letI := KPContSectorQuotientRelationsComparison.instPolishSpaceRawXU F ζ hζ U
  infer_instance

theorem compactSupport_memLp
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (f : CoveredSpherical F ζ hζ U → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    MemLp f 2 (coveredMeasure F ζ hζ R U) := by
  letI := coveredMeasure_finiteOnCompacts F ζ hζ R U
  exact hf.memLp_of_hasCompactSupport hfc

def sectionSquaredNormIntegral
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (f : CoveredSpherical F ζ hζ U → ℂ) : ℝ≥0∞ :=
  ∑ i : Fin (H.atlas U).componentCount,
    (H.disintegration U).componentWeight i *
      ∫⁻ x in ((H.atlas U).cuspAtlas i).fundamentalDomain,
        ENNReal.ofReal (‖f (Quotient.mk (coveredRelation F ζ hζ U)
          (x, (H.atlas U).representative i))‖ ^ 2)
        ∂(KPArch.hyperbolicVolume (KPCuspLogShape.dimension F))

theorem compactSupport_sectionSquaredNormIntegral_lt_top
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (f : CoveredSpherical F ζ hζ U → ℂ)
    (hfg : ∀ (ε : rootsOfUnity 3 F) v,
      f (z F ζ hζ U ε v) = (chi F ζ hζ ε : ℂ) * f v)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    sectionSquaredNormIntegral F ζ hζ R P H U f < ⊤ := by
  let g : KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ U := ⟨f, hfg⟩
  have N := kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H g hf.measurable
  have hLp := compactSupport_memLp F ζ hζ R U f hf hfc
  have hfinite : (∫⁻ v, ENNReal.ofReal (‖f v‖ ^ 2)
      ∂coveredMeasure F ζ hζ R U) < ⊤ := by
    have ht := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hLp.eLpNorm_lt_top
    simpa [ENNReal.ofReal_pow, ofReal_norm, ENNReal.rpow_two] using ht
  have heq : sectionSquaredNormIntegral F ζ hζ R P H U f =
      ∫⁻ b, KPContSectorFixedLineNormIntegrals.lineNorm F ζ hζ U R P H g b
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by
    have hc := N.component_integral Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Measure.restrict_univ] at hc
    rw [hc]
    unfold sectionSquaredNormIntegral
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    have hm : Measurable (KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))) :=
      measurable_quotient_mk''
    rw [KPFiniteCuspAtlas.quotientVolume, lintegral_map (N.component_borel i) hm]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (‖f (Quotient.mk _ (x, _))‖ ^ 2) =
      ENNReal.ofReal (‖(KPContSectorScalarLineAlgebra.S F ζ hζ U R P H g i).val x‖ ^ 2)
    rw [KPContSectorScalarLineAlgebra.S_apply]
  rw [heq]
  have hp := N.restricted_pushforward Set.univ MeasurableSet.univ
  simp only [Set.preimage_univ, Measure.restrict_univ] at hp
  rw [← hp]
  exact hfinite

structure LevelLocalFiniteness
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) : Prop where
  quotient_finite : IsFiniteMeasureOnCompacts R.quotientHaar
  covered_finite : IsFiniteMeasureOnCompacts (coveredMeasure F ζ hζ R U)
  spherical_finite : IsFiniteMeasureOnCompacts
    (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U)
  covered_regular : (coveredMeasure F ζ hζ R U).Regular
  spherical_regular :
    (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).Regular
  covered_sigmaFinite : SigmaFinite (coveredMeasure F ζ hζ R U)
  spherical_sigmaFinite :
    SigmaFinite (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U)
  compactSupport_memLp : ∀ f : CoveredSpherical F ζ hζ U → ℂ,
    Continuous f → HasCompactSupport f → MemLp f 2 (coveredMeasure F ζ hζ R U)
  compactSupport_sectionIntegral : ∀ f : CoveredSpherical F ζ hζ U → ℂ,
    (∀ (ε : rootsOfUnity 3 F) v,
      f (z F ζ hζ U ε v) = (chi F ζ hζ ε : ℂ) * f v) →
    Continuous f → HasCompactSupport f →
      sectionSquaredNormIntegral F ζ hζ R P H U f < ⊤

theorem levelLocalFiniteness
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    LevelLocalFiniteness F ζ hζ R P H U := by
  exact ⟨quotientHaar_finiteOnCompacts F ζ hζ R,
    coveredMeasure_finiteOnCompacts F ζ hζ R U,
    sphericalMeasure_finiteOnCompacts F ζ hζ R P U,
    coveredMeasure_regular F ζ hζ R U,
    sphericalMeasure_regular F ζ hζ R P U,
    coveredMeasure_sigmaFinite F ζ hζ R U,
    sphericalMeasure_sigmaFinite F ζ hζ R P U,
    compactSupport_memLp F ζ hζ R U,
    compactSupport_sectionSquaredNormIntegral_lt_top F ζ hζ R P H U⟩

end DedekindZetaZeroFree.KPContSectorFixedMeasureLocalFiniteness

namespace DedekindZetaZeroFree

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Haar.SphericalSectorRealization
section







noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualFixedSectorRealization

open KPContSectorCoveredQuotientVocabulary KPContSectorQuotientRelationsComparison
open KPContSectorFixedPushforwardSupport KPContSectorScalarLineAlgebra
open KPContSectorSmoothFramesSupport KPMsFixedHaarDisintegration

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

structure LevelRealization : Prop where

  actual_projection : piTilde F ζ hζ U = e F ζ hζ U ∘ coveredActualMap F ζ hζ U
  quotient_projection : IsQuotientMap (piTilde F ζ hζ U)
  covered_pushforward : coveredMeasure F ζ hζ R U =
    Measure.map (piTilde F ζ hζ U) R.quotientHaar

  support : LevelSupport F ζ hζ R P U

  local_finiteness : KPContSectorFixedMeasureLocalFiniteness.LevelLocalFiniteness
    F ζ hζ R P H U
  central_measure_preserving : ∀ ε : rootsOfUnity 3 F,
    MeasurePreserving (z F ζ hζ U ε) (coveredMeasure F ζ hζ R U)
      (coveredMeasure F ζ hζ R U)
  sector_closed : IsClosed (KPContSectorClosedLpSubspace.H F ζ hζ R U :
    Set (KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U))
  sector_complete : CompleteSpace (KPContSectorClosedLpSubspace.H F ζ hζ R U)

  sector_membership : ∀ u : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U,
    u ∈ KPContSectorClosedLpSubspace.H F ζ hζ R U ↔
      ∀ ε : rootsOfUnity 3 F,
        (u : CoveredSpherical F ζ hζ U → ℂ) ∘ z F ζ hζ U ε =ᵐ[
          coveredMeasure F ζ hζ R U]
            (chi F ζ hζ ε : ℂ) • (u : CoveredSpherical F ζ hζ U → ℂ)

  line_l2 : KPContSectorLineL2Isometry.RealizationIdentities F ζ hζ U R P H

  sector_line_norm : ∀ u : KPContSectorClosedLpSubspace.H F ζ hζ R U,
    ∃ s : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H,
      KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H u =
        KPContSectorLineL2Isometry.mk F ζ hζ U R P H s ∧
      ‖u‖ ^ 2 = (KPContSectorLineL2Isometry.normIntegral F ζ hζ U R P H s.val).toReal

  norm_integrals : ∀ f : GenuineCoveredScalars F ζ hζ U, Measurable f.val →
    KPContSectorFixedLineNormIntegrals.NormIdentities F ζ hζ U R P H f

  orbit_stabilizer : ∀ v : CoveredSpherical F ζ hζ U,
    Nat.card (MulAction.orbit (rootsOfUnity 3 F) v) *
      Nat.card (MulAction.stabilizer (rootsOfUnity 3 F) v) = 3
  fiber_repetitions : ∀ v w : CoveredSpherical F ζ hζ U,
    q F ζ hζ U w = q F ζ hζ U v →
      Nat.card {ε : rootsOfUnity 3 F // z F ζ hζ U ε v = w} =
        Nat.card (MulAction.stabilizer (rootsOfUnity 3 F) v)

  finite_fiber_average : ∀ (ψ : CoveredSpherical F ζ hζ U → ℝ≥0∞) v,
    KPContSectorFiniteOrbitIntegral.centralAverage F ζ hζ U ψ v =
      KPContSectorFiniteOrbitIntegral.distinctOrbitAverage F ζ hζ U ψ v
  scalar_descent : ∀ (f : GenuineCoveredScalars F ζ hζ U)
      (x : SymmetricSpace F) (c : FiniteCover F ζ hζ),
    (J F ζ hζ U f).val (x,c) =
      f.val (Quotient.mk (coveredRelation F ζ hζ U) (x,c))

  group_lift : ∀ (f : GenuineCoveredScalars F ζ hζ U)
      (a : KPSmoothActualFlowData.GInfinity F) (c : FiniteCover F ζ hζ),
    f.val (piTilde F ζ hζ U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (c : ActualCover F ζ hζ)))) =
          (J F ζ hζ U f).val (archBasepoint F a,c)

  smooth_realization : ∀ f : smoothCovered F ζ hζ U,
    (smoothS F ζ hζ U R P H f).val = S F ζ hζ U R P H f.val
  smooth_iff : ∀ f : GenuineCoveredScalars F ζ hζ U,
    IsSmoothCovered F ζ hζ U f ↔
      IsSmoothSections F ζ hζ U R P H (S F ζ hζ U R P H f)
  smooth_actual_charts : ∀ s : Sections F ζ hζ U R P H,
    IsSmoothSections F ζ hζ U R P H s ↔
      IsSmoothOrbifoldCuspSections F ζ hζ U R P H s

  phase_formula : ∀ (f : GenuineCoveredScalars F ζ hζ U)
      (i : Fin (H.atlas U).componentCount) (ε : rootsOfUnity 3 F)
      (x : SymmetricSpace F),
    f.val (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ U R P H
      ⟨i, Quotient.mk _ (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U ε,x)⟩) =
        (chi F ζ hζ ε : ℂ) * (S F ζ hζ U R P H f i).val x
  chart_exists : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F),
    Nonempty (KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x)
  chart_isotropy_finite : ∀ (i : Fin (H.atlas U).componentCount)
      (x : SymmetricSpace F)
      (_O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x),
    Finite (MulAction.stabilizer
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) x)

  frame_unitary : ∀ (x : SymmetricSpace F) (v : Coefficient F ζ hζ U),
    ‖liftFrame F ζ hζ U x v‖ = ‖v‖
  frame_equivariant : ∀ (i : Fin (H.atlas U).componentCount)
      (γ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
      (x : SymmetricSpace F) (v : Coefficient F ζ hζ U),
    liftFrame F ζ hζ U ((γ : KPCuspArithmetic.PGL2 F) • x)
      (phaseTransport F ζ hζ U (((H.atlas U).line i).rho γ) v) =
        phaseTransport F ζ hζ U (((H.atlas U).line i).rho γ)
          (liftFrame F ζ hζ U x v)

  chart_restriction : ∀ (f : GenuineCoveredScalars F ζ hζ U)
      (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
      (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x)
      (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U) (y : O.neighborhood),
    f.val (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H i x O
      (Quotient.mk _ (m,y))).val =
        (phaseCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f) i m y.val : ℂ)
  cusp_restriction : ∀ (f : GenuineCoveredScalars F ζ hζ U)
      (i : Fin (H.atlas U).componentCount)
      (j : Fin ((H.atlas U).cuspAtlas i).cuspCount) (p : KPCuspCharts.Cross F) (t : ℝ),
    (cuspCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f) i j (p,t) : ℂ) =
      (J F ζ hζ U f).val
        (((H.atlas U).cuspAtlas i).representative j • KPCuspCharts.toArch F (p,t),
          (H.atlas U).representative i)

  cusp_transition : ∀ (s : Sections F ζ hζ U R P H)
      (i : Fin (H.atlas U).componentCount)
      (j : Fin ((H.atlas U).cuspAtlas i).cuspCount)
      (g : KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
        (((H.atlas U).cuspAtlas i).cusp j) (((H.atlas U).cuspAtlas i).representative j))
      (p : KPCuspCharts.Cross F) (t : ℝ),
    let γ := KPCuspGenuineMonodromy.cuspInclusion F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
      (((H.atlas U).cuspAtlas i).cusp j) (((H.atlas U).cuspAtlas i).representative j) g
    cuspCoefficient F ζ hζ U R P H s i j
      ((((H.atlas U).cuspAtlas i).geometry j).crossAction g p,t) =
        phaseTransport F ζ hζ U (((H.atlas U).line i).rho γ)
          (cuspCoefficient F ζ hζ U R P H s i j (p,t)) ∧
    ‖cuspCoefficient F ζ hζ U R P H s i j
      ((((H.atlas U).cuspAtlas i).geometry j).crossAction g p,t)‖ =
        ‖cuspCoefficient F ζ hζ U R P H s i j (p,t)‖

  cusp_atlas_overlap : ∀ (s : Sections F ζ hζ U R P H)
      (i : Fin (H.atlas U).componentCount)
      (j : Fin ((H.atlas U).cuspAtlas i).cuspCount),
    let D := ((H.atlas U).cuspAtlas i).parabolic j
    let G := ((H.atlas U).cuspAtlas i).geometry j
    ∀ (a b : Fin G.atlas.chartCount)
      (u : G.atlas.shapeLift a) (v : G.atlas.shapeLift b),
      (QuotientAddGroup.mk u.val : KPCuspCharts.Base F H.totallyComplex
        D.E D.integralUnits) = QuotientAddGroup.mk v.val →
      ∃ g : KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i))
        (((H.atlas U).cuspAtlas i).cusp j) (((H.atlas U).cuspAtlas i).representative j),
        v.val = u.val + KPCuspLogShape.logarithm F H.totallyComplex D.E
          D.integralUnits (Additive.ofMul (D.ratio g)) ∧
        (∀ z : KPCuspCharts.Torus F D.L,
          G.atlas.lift (z,u.val) = G.atlas.lift (G.torusAction (D.ratio g) z,v.val)) ∧
        (∀ (p : KPCuspCharts.Cross F) (t : ℝ),
          ‖cuspCoefficient F ζ hζ U R P H s i j (G.crossAction g p,t)‖ =
            ‖cuspCoefficient F ζ hζ U R P H s i j (p,t)‖)
  support_image : ∀ f : GenuineCoveredScalars F ζ hζ U,
    tsupport (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f)) =
      q F ζ hζ U '' tsupport f.val
  compact_support : ∀ f : GenuineCoveredScalars F ζ hζ U,
    HasCompactSupport f.val ↔
      HasCompactSupport (sectionNorm F ζ hζ U R P H (S F ζ hζ U R P H f))

end DedekindZetaZeroFree.KPContActualFixedSectorRealization

namespace DedekindZetaZeroFree

open KPContSectorCoveredQuotientVocabulary KPContSectorQuotientRelationsComparison
open KPContSectorFixedPushforwardSupport KPContSectorScalarLineAlgebra
open KPContSectorSmoothFramesSupport KPMsFixedHaarDisintegration

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Cotangent.OverlapMetricAndPhase
section







noncomputable section
open scoped Classical NumberField ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContCotangentActualOverlap

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

abbrev d := Module.finrank ℚ F / 2
abbrev M := HyperbolicChart.Space (d F)

def placeEquiv : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F) := by
  apply finCongr
  exact (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1.symm

inductive ChartKind (i : Fin (H.atlas U).componentCount) where
  | orbifold (x : KPCuspGenuineMonodromy.SymmetricSpace F)
      (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x)
  | cusp (j : Fin ((H.atlas U).cuspAtlas i).cuspCount)
      (a : Fin (((H.atlas U).cuspAtlas i).geometry j).atlas.chartCount)

variable {F ζ hζ U R P H}

def ChartKind.representative {i} (a : ChartKind F ζ hζ U R P H i) :
    KPCuspArithmetic.PGL2 F :=
  match a with
  | .orbifold _ _ => 1
  | .cusp j _ => ((H.atlas U).cuspAtlas i).representative j

def ChartKind.archDomain {i} (a : ChartKind F ζ hζ U R P H i) :
    Set (KPCuspGenuineMonodromy.SymmetricSpace F) :=
  match a with
  | .orbifold _ O => O.neighborhood
  | .cusp j k => KPCuspCharts.toArch F ''
      {p : KPCuspCharts.Coordinates F |
        p.1.2 ∈ (((H.atlas U).cuspAtlas i).geometry j).atlas.shapeLift k ∧
        ((H.atlas U).cuspAtlas i).threshold < p.2}

def labeledA (places : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F))
    (x : M F) : KPCuspGenuineMonodromy.SymmetricSpace F :=
  fun k => CotangentLogCoframe.A (d F) x (places.symm k)

def labeledAInv (places : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F))
    (x : KPCuspGenuineMonodromy.SymmetricSpace F) : M F :=
  (CotangentLogCoframe.A (d F)).symm (fun k => x (places k))

structure LiftedChart (i : Fin (H.atlas U).componentCount) where
  kind : ChartKind F ζ hζ U R P H i
  places : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F)
  splitting : M F → rootsOfUnity 3 F
  splitting_locallyConstant : IsLocallyConstant
    (fun x : {x : M F | labeledA places x ∈ kind.archDomain} => splitting x.val)

def LiftedChart.omega {i} (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i) : Set (M F) :=
  labeledA a.places ⁻¹' a.kind.archDomain

def coordinateMap {i} (a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i)) :
    M F → M F :=
  fun x => labeledAInv b.places
    ((b.kind.representative⁻¹ * (γ : KPCuspArithmetic.PGL2 F) *
      a.kind.representative) • labeledA a.places x)

structure Arrow {i} (a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i) where
  gamma : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i)
  root : rootsOfUnity 3 F
  levelLift : U.toOpenSubgroup
  finite_comparison : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ gamma *
      (H.atlas U).representative i =
    KPCuspGenuineMonodromy.central F ζ hζ root⁻¹ *
      (H.atlas U).representative i * levelLift.val
  domain : Set (M F)
  isOpen_domain : IsOpen domain
  source : domain ⊆ a.omega
  target : Set.MapsTo (coordinateMap a b gamma) domain b.omega

def Arrow.psi {i} {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i} (e : Arrow a b) : M F → M F :=
  coordinateMap a b e.gamma

def Arrow.phase {i} {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i} (e : Arrow a b) (x : M F) : ℂ :=
  (KPCuspGenuineMonodromy.chi F ζ hζ
    (b.splitting (e.psi x) * e.root * (a.splitting x)⁻¹) : ℂ)

def LiftedChart.coefficient {i} (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i)
    (s : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H) (x : M F) : ℂ :=
  (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ) *
    (s i).val (a.kind.representative • labeledA a.places x)

def Pσ (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : KPArch.Space n) : KPArch.Space n :=
  fun k => x (σ k)

private theorem labeledAInv_labeledA
    (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F)) (x : M F) :
    labeledAInv p (labeledA p x) = x := by
  simp [labeledAInv, labeledA]

private theorem labeledA_labeledAInv
    (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F))
    (x : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA p (labeledAInv p x) = x := by
  funext k
  simp [labeledAInv, labeledA]

private theorem continuous_labeledA
    (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F)) : Continuous (labeledA p) := by
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous

 theorem coordinateMap_one {i} (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i) : coordinateMap a a 1 = id := by
  funext x
  simp [coordinateMap, labeledAInv_labeledA]

theorem LiftedChart.isOpen_omega {i} (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i) : IsOpen a.omega := by
  apply IsOpen.preimage (continuous_labeledA a.places)
  cases a.kind with
  | orbifold x O => exact O.isOpen
  | cusp j k =>
    change IsOpen (KPCuspCharts.toArch F '' _)
    apply (KPCuspCharts.toArchHomeomorph F
      (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.2).isOpenMap
    exact (((H.atlas U).cuspAtlas i).geometry j).atlas.open_shapeLift k
      |>.preimage (continuous_snd.comp continuous_fst) |>.inter
        (isOpen_lt continuous_const continuous_snd)

def identity {i} (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i) : Arrow a a where
  gamma := 1
  root := 1
  levelLift := 1
  finite_comparison := by simp
  domain := a.omega
  isOpen_domain := a.isOpen_omega
  source := Set.Subset.refl _
  target := by simpa [coordinateMap_one] using (Set.mapsTo_id a.omega)

 theorem continuous_coordinateMap {i}
    (a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) i)
    (γ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i)) :
    Continuous (coordinateMap a b γ) := by
  apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
  apply continuous_pi_iff.mpr
  intro k
  exact (continuous_apply (b.places k)).comp
    ((KPCuspSiegel.continuous_action F _).comp (continuous_labeledA a.places))

 theorem coordinateMap_mul {i}
    (a b c : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) i)
    (θ ψ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i)) :
    coordinateMap a c (θ * ψ) = coordinateMap b c θ ∘ coordinateMap a b ψ := by
  funext x
  simp only [Function.comp_apply, coordinateMap, labeledA_labeledAInv, Subgroup.coe_mul]
  congr 1
  rw [← mul_smul]
  congr 1
  group

 theorem central_commute (ε : rootsOfUnity 3 F)
    (c : KPCuspGenuineMonodromy.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) c).symm

def comp {i} {a b c : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i}
    (θ : Arrow b c) (ψ : Arrow a b) : Arrow a c where
  gamma := θ.gamma * ψ.gamma
  root := θ.root * ψ.root
  levelLift := θ.levelLift * ψ.levelLift
  finite_comparison := by
    rw [Subgroup.coe_mul, map_mul, mul_assoc, ψ.finite_comparison]
    rw [← mul_assoc, ← mul_assoc, ← central_commute]
    simp only [mul_assoc]
    rw [← mul_assoc
      ((KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ) ↑θ.gamma), θ.finite_comparison]
    simp [mul_inv_rev, map_mul, mul_assoc]
  domain := ψ.domain ∩ ψ.psi ⁻¹' θ.domain
  isOpen_domain := ψ.isOpen_domain.inter
    (θ.isOpen_domain.preimage (continuous_coordinateMap a b ψ.gamma))
  source := fun _ hx => ψ.source hx.1
  target := by
    intro x hx
    rw [coordinateMap_mul a b c θ.gamma ψ.gamma]
    exact θ.target hx.2

theorem actual_local_formula {i} {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i} (e : Arrow a b) :
    ∃ g : Fin (d F) → Matrix.GeneralLinearGroup (Fin 2) ℂ,
      (∀ k, Matrix.ProjGenLinGroup.mk (g k) =
        Matrix.ProjGenLinGroup.map (KPCusp.complexPlace F (a.places k)).embedding
          (b.kind.representative⁻¹ * (e.gamma : KPCuspArithmetic.PGL2 F) *
            a.kind.representative)) ∧
      Set.EqOn e.psi
        (fun x => (CotangentLogCoframe.A (d F)).symm
          (Pσ (d F) (b.places.trans a.places.symm)
            (KPArch.productAction (d F) g (CotangentLogCoframe.A (d F) x))))
        e.domain := by
  obtain ⟨B, hB⟩ := Matrix.ProjGenLinGroup.mk_surjective
    (b.kind.representative⁻¹ * (e.gamma : KPCuspArithmetic.PGL2 F) * a.kind.representative)
  refine ⟨fun k => Matrix.GeneralLinearGroup.map
    (KPCusp.complexPlace F (a.places k)).embedding B, ?_, ?_⟩
  · intro k
    rw [← hB]
    rfl
  · intro x _
    simp only [Arrow.psi, coordinateMap, labeledAInv]
    rw [← hB]
    change (CotangentLogCoframe.A (d F)).symm
      (fun k => KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk B)
        (labeledA a.places x) (b.places k)) = _
    rw [KPCuspSiegel.action_mk]
    congr 1
    funext k
    simp [KPCuspSiegel.glAction, KPArch.productAction, Pσ, labeledA]

 def permCLM (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    KPArch.Space n →L[ℝ] KPArch.Space n :=
  ContinuousLinearMap.pi (fun k => ContinuousLinearMap.proj (σ k))

private theorem metric_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (x v : KPArch.Space n) :
    KPArch.metric n (Pσ n σ x) (Pσ n σ v) = KPArch.metric n x v := by
  exact Equiv.sum_comp σ (fun k =>
    (KPArch.height (x k))⁻¹ ^ 2 * ‖(v k).1‖ ^ 2 + (v k).2 ^ 2)

 def formula (n : ℕ) (g : Fin n → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (σ : Equiv.Perm (Fin n)) (x : HyperbolicChart.Space n) :=
  (CotangentLogCoframe.A n).symm (permCLM n σ (KPArch.productAction n g (CotangentLogCoframe.A n x)))

private theorem formula_smooth (n : ℕ) (g : Fin n → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (σ : Equiv.Perm (Fin n)) : ContDiff ℝ (⊤ : ℕ∞) (formula n g σ) := by
  exact (CotangentLogCoframe.A n).symm.contDiff.comp
    ((permCLM n σ).contDiff.comp (((KPArch.productAction_contDiff n g).of_le
      (show (⊤ : ℕ∞) ≤ (⊤ : ℕ∞ω) from le_top)).comp
      (CotangentLogCoframe.A n).contDiff))

private theorem formula_quadratic (n : ℕ)
    (g : Fin n → Matrix.GeneralLinearGroup (Fin 2) ℂ) (σ : Equiv.Perm (Fin n))
    (x v : HyperbolicChart.Space n) :
    HyperbolicChart.metric n (formula n g σ x)
      (fderiv ℝ (formula n g σ) x v) (fderiv ℝ (formula n g σ) x v) =
      HyperbolicChart.metric n x v v := by
  have hder := (CotangentLogCoframe.A n).symm.hasFDerivAt.comp x
    ((permCLM n σ).hasFDerivAt.comp x
      (((KPArch.productAction_contDiff n g).differentiable (by simp)
        (CotangentLogCoframe.A n x)).hasFDerivAt.comp x
          (CotangentLogCoframe.A n).hasFDerivAt))
  change HasFDerivAt (formula n g σ) _ x at hder
  rw [← CotangentLogCoframe.metric_A, hder.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    formula, ContinuousLinearEquiv.apply_symm_apply]
  change KPArch.metric n (Pσ n σ _) (Pσ n σ _) = _
  rw [metric_perm]
  exact (KPArch.metric_invariant n g (CotangentLogCoframe.A n x)
    (CotangentLogCoframe.A n v)).trans (CotangentLogCoframe.metric_A n x v)

private theorem metric_polarization (n : ℕ) (x u w : HyperbolicChart.Space n) :
    HyperbolicChart.metric n x (u+w) (u+w) =
      HyperbolicChart.metric n x u u + 2 * HyperbolicChart.metric n x u w +
        HyperbolicChart.metric n x w w := by
  simp only [← CotangentLogCoframe.inner_C, map_add, inner_add_left, inner_add_right,
    real_inner_comm (CotangentLogCoframe.C n x w) (CotangentLogCoframe.C n x u)]
  ring

theorem smooth_metric {i} {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i} (e : Arrow a b) :
    ContDiffOn ℝ (⊤ : ℕ∞) e.psi e.domain ∧
    ∀ x ∈ e.domain, ∀ u w : M F,
      HyperbolicChart.metric (d F) (e.psi x)
          (fderiv ℝ e.psi x u) (fderiv ℝ e.psi x w) =
        HyperbolicChart.metric (d F) x u w := by
  obtain ⟨g, _, heq⟩ := actual_local_formula e
  change Set.EqOn e.psi (formula (d F) g (b.places.trans a.places.symm)) e.domain at heq
  have hs := formula_smooth (d F) g (b.places.trans a.places.symm)
  refine ⟨hs.contDiffOn.congr heq, ?_⟩
  intro x hx u w
  have he := heq.eventuallyEq_of_mem (e.isOpen_domain.mem_nhds hx)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [heq hx, hd]
  have hq := formula_quadratic (d F) g (b.places.trans a.places.symm) x
  have hp := hq (u+w)
  rw [map_add, metric_polarization, metric_polarization, hq u, hq w] at hp
  linarith

private theorem phase_locallyConstant {i} {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i} (e : Arrow a b) :
    IsLocallyConstant (fun x : e.domain => e.phase x.val) := by
  have ha := a.splitting_locallyConstant.comp_continuous
    (show Continuous (fun x : e.domain => (⟨x.val, e.source x.property⟩ : a.omega)) from
      continuous_subtype_val.subtype_mk _)
  have hb := b.splitting_locallyConstant.comp_continuous
    (show Continuous (fun x : e.domain => (⟨e.psi x.val, e.target x.property⟩ : b.omega)) from
      ((continuous_coordinateMap a b e.gamma).comp continuous_subtype_val).subtype_mk _)
  exact ((hb.mul (IsLocallyConstant.const e.root)).mul (ha.comp Inv.inv)).comp
    (fun z => (KPCuspGenuineMonodromy.chi F ζ hζ z : ℂ))

private theorem phase_smooth {i} {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i} (e : Arrow a b) :
    ContDiffOn ℝ (⊤ : ℕ∞) e.phase e.domain := by
  rw [e.isOpen_domain.contDiffOn_iff]
  intro x hx
  have h := (phase_locallyConstant e).eventually_eq (⟨x, hx⟩ : e.domain)
  have hm := map_nhds_subtype_val (⟨x, hx⟩ : e.domain)
  rw [e.isOpen_domain.nhdsWithin_eq hx] at hm
  have he : ∀ᶠ y in 𝓝 x, e.phase y = e.phase x := by
    rw [← hm]
    exact h
  exact contDiffAt_const.congr_of_eventuallyEq he

private theorem phase_norm {i} {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i} (e : Arrow a b) (x : M F) :
    ‖e.phase x‖ = 1 := by
  exact (KPCuspGenuineMonodromy.unitary_chart_cocycle F ζ hζ U
    ((H.atlas U).representative i) ((H.atlas U).line i).rho
    (fun _ => 1) (IsLocallyConstant.const 1)).1 _

set_option maxHeartbeats 1000000 in
private theorem root_ambiguity {i} {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i} (e : Arrow a b)
    (v : KPCuspGenuineMonodromy.scalarFiber F ζ hζ U) :
    (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho e.gamma) : ℂ) * v.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ e.root : ℂ) * v.val := by
  let ρ := ((H.atlas U).line i).rho
  obtain ⟨u, hu⟩ := ((H.atlas U).line i).finite_comparison e.gamma
  have he := e.finite_comparison.symm.trans hu
  rw [central_commute, central_commute] at he
  have hc : KPCuspGenuineMonodromy.central F ζ hζ e.root⁻¹ * e.levelLift.val =
      KPCuspGenuineMonodromy.central F ζ hζ (ρ e.gamma)⁻¹ * u.val := by
    apply mul_left_cancel (a := (H.atlas U).representative i)
    simpa [mul_assoc] using he
  have hh : KPCuspGenuineMonodromy.central F ζ hζ (ρ e.gamma * e.root⁻¹) =
      u.val * e.levelLift.val⁻¹ := by
    have hd := congrArg (fun z : KPCuspGenuineMonodromy.FiniteCover F ζ hζ =>
      KPCuspGenuineMonodromy.central F ζ hζ (ρ e.gamma) * z * e.levelLift.val⁻¹) hc
    simpa [map_mul, map_inv, mul_assoc] using hd
  have hm : KPCuspGenuineMonodromy.central F ζ hζ (ρ e.gamma * e.root⁻¹) ∈ U.toOpenSubgroup := by
    rw [hh]
    exact U.toOpenSubgroup.mul_mem u.property (U.toOpenSubgroup.inv_mem e.levelLift.property)
  have hv := v.property (ρ e.gamma * e.root⁻¹) hm
  have hd := congrArg (fun z : ℂ => (KPCuspGenuineMonodromy.chi F ζ hζ e.root : ℂ) * z) hv
  change (KPCuspGenuineMonodromy.chi F ζ hζ (ρ e.gamma) : ℂ) * v.val =
    (KPCuspGenuineMonodromy.chi F ζ hζ e.root : ℂ) * v.val
  simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at hd
  rw [mul_comm (KPCuspGenuineMonodromy.chi F ζ hζ (ρ e.gamma) : ℂ),
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul] at hd
  exact hd

theorem unitary_phase {i} {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i} (e : Arrow a b) :
    IsLocallyConstant (fun x : e.domain => e.phase x.val) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) e.phase e.domain ∧
    (∀ x ∈ e.domain, ‖e.phase x‖ = 1) ∧
    (∀ (s : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H)
      (x : M F), x ∈ e.domain →
      b.coefficient s (e.psi x) = e.phase x * a.coefficient s x) := by
  refine ⟨phase_locallyConstant e, phase_smooth e, fun x _ => phase_norm e x, ?_⟩
  intro s x _
  have ht : b.kind.representative • labeledA b.places (e.psi x) =
      (e.gamma : KPCuspArithmetic.PGL2 F) •
        (a.kind.representative • labeledA a.places x) := by
    simp only [Arrow.psi, coordinateMap, labeledA_labeledAInv, ← mul_smul]
    congr 1
    group
  have ha := root_ambiguity e
    ⟨(s i).val (a.kind.representative • labeledA a.places x),
      (s i).property.1 _⟩
  simp only [LiftedChart.coefficient, ht, (s i).property.2 e.gamma, ha, Arrow.phase,
    map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [mul_assoc, mul_assoc, ← mul_assoc
    (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ)⁻¹,
    inv_mul_cancel₀ (Units.ne_zero _), one_mul]

end DedekindZetaZeroFree.KPContCotangentActualOverlap

namespace DedekindZetaZeroFree

open KPContCotangentActualOverlap

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.LineSections.CompactL2ZeroExtension
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCompactSectorL2Map

open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)

structure CompactDomain where
  compact : TopologicalSpace.Compacts (CoveredSpherical F ζ hζ U)
  measurable : MeasurableSet (compact : Set (CoveredSpherical F ζ hζ U))
  finite_measure : coveredMeasure F ζ hζ R U compact < ⊤
  central_invariant : ∀ (ε : rootsOfUnity 3 F) (x : CoveredSpherical F ζ hζ U),
    x ∈ compact ↔ z F ζ hζ U ε x ∈ compact

variable (L : CompactDomain F ζ hζ U R)

def E_L : Submodule ℂ C(L.compact, ℂ) where
  carrier := {g | ∀ (ε : rootsOfUnity 3 F) (x : L.compact),
    g ⟨z F ζ hζ U ε x.val, (L.central_invariant ε x.val).mp x.property⟩ =
      (chi F ζ hζ ε : ℂ) * g x}
  zero_mem' := by intro ε x; simp
  add_mem' := by
    intro f g hf hg ε x
    simp only [ContinuousMap.add_apply, hf ε x, hg ε x]
    ring
  smul_mem' := by
    intro c f hf ε x
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hf ε x]
    ring

def zeroExtension (g : E_L F ζ hζ U R L) : CoveredSpherical F ζ hζ U → ℂ :=
  fun x => if hx : x ∈ L.compact then g.val ⟨x, hx⟩ else 0

 theorem extension_measurable (g : E_L F ζ hζ U R L) :
    Measurable (zeroExtension F ζ hζ U R L g) := by
  exact Measurable.dite g.val.continuous.measurable measurable_const L.measurable

private theorem extension_bound (g : E_L F ζ hζ U R L) (x : CoveredSpherical F ζ hζ U) :
    ‖zeroExtension F ζ hζ U R L g x‖ ≤
      ‖(L.compact : Set (CoveredSpherical F ζ hζ U)).indicator (fun _ => (‖g‖ : ℝ)) x‖ := by
  by_cases hx : x ∈ L.compact
  · simp only [zeroExtension, dif_pos hx, Set.indicator_of_mem hx, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg g)]
    exact g.val.norm_coe_le_norm ⟨x, hx⟩
  · simp only [zeroExtension, dif_neg hx, Set.indicator_of_notMem hx, norm_zero, le_refl]

 theorem extension_memLp (g : E_L F ζ hζ U R L) :
    MemLp (zeroExtension F ζ hζ U R L g) 2 (coveredMeasure F ζ hζ R U) := by
  exact (memLp_indicator_const 2 L.measurable.nullMeasurableSet (‖g‖ : ℝ)
    (Or.inr L.finite_measure.ne)).of_le
    (extension_measurable F ζ hζ U R L g).aestronglyMeasurable
    (Filter.Eventually.of_forall (extension_bound F ζ hζ U R L g))

 theorem extension_genuine (g : E_L F ζ hζ U R L)
    (ε : rootsOfUnity 3 F) (x : CoveredSpherical F ζ hζ U) :
    zeroExtension F ζ hζ U R L g (z F ζ hζ U ε x) =
      (chi F ζ hζ ε : ℂ) * zeroExtension F ζ hζ U R L g x := by
  by_cases hx : x ∈ L.compact
  · have hz := (L.central_invariant ε x).mp hx
    simpa only [zeroExtension, dif_pos hx, dif_pos hz] using g.property ε ⟨x, hx⟩
  · have hz : z F ζ hζ U ε x ∉ L.compact :=
      fun h => hx ((L.central_invariant ε x).mpr h)
    simp only [zeroExtension, dif_neg hx, dif_neg hz, mul_zero]

private theorem extension_norm (g : E_L F ζ hζ U R L) :
    ‖(extension_memLp F ζ hζ U R L g).toLp (zeroExtension F ζ hζ U R L g)‖ ≤
      Real.sqrt ((coveredMeasure F ζ hζ R U).real L.compact) * ‖g‖ := by
  let c : Lp ℝ 2 (coveredMeasure F ζ hζ R U) :=
    indicatorConstLp 2 L.measurable L.finite_measure.ne ‖g‖
  have h : ‖(extension_memLp F ζ hζ U R L g).toLp
      (zeroExtension F ζ hζ U R L g)‖ ≤ ‖c‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(extension_memLp F ζ hζ U R L g).coeFn_toLp,
      indicatorConstLp_coeFn (E := ℝ) (p := 2) (hs := L.measurable)
        (hμs := L.finite_measure.ne) (c := ‖g‖)]
      with x hx hc
    rw [hx, hc]
    exact extension_bound F ζ hζ U R L g x
  refine h.trans_eq ?_
  change ‖indicatorConstLp 2 L.measurable L.finite_measure.ne (‖g‖ : ℝ)‖ = _
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg g), ENNReal.toReal_ofNat]
  rw [Real.sqrt_eq_rpow, mul_comm]

 def extensionBorel : E_L F ζ hζ U R L →ₗ[ℂ]
    KPContSectorLineL2Isometry.BorelL2Scalars F ζ hζ U R where
  toFun g := ⟨⟨zeroExtension F ζ hζ U R L g, extension_genuine F ζ hζ U R L g⟩,
    extension_measurable F ζ hζ U R L g, extension_memLp F ζ hζ U R L g⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ L.compact
    · simp only [zeroExtension, dif_pos hx, Submodule.coe_add, Pi.add_apply,
        ContinuousMap.add_apply]
    · simp only [zeroExtension, dif_neg hx, Submodule.coe_add, Pi.add_apply, add_zero]
  map_smul' c g := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ L.compact
    · simp only [zeroExtension, dif_pos hx, Submodule.coe_smul, Pi.smul_apply,
        ContinuousMap.smul_apply, RingHom.id_apply]
    · simp only [zeroExtension, dif_neg hx, Submodule.coe_smul, Pi.smul_apply, smul_zero]

end DedekindZetaZeroFree.KPContActualCompactSectorL2Map

namespace DedekindZetaZeroFree

open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContSectorScalarLineAlgebra KPContSectorSmoothFramesSupport
open KPContActualCompactSectorL2Map

theorem kp_cont_actual_compact_sector_l2_map
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (_realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (L : CompactDomain F ζ hζ U R) :
    ∃ J_L : E_L F ζ hζ U R L →L[ℂ] KPContSectorClosedLpSubspace.H F ζ hζ R U,
      ‖J_L‖ ≤ Real.sqrt ((coveredMeasure F ζ hζ R U).real L.compact) ∧
      ∀ g : E_L F ζ hζ U R L,
        Measurable (zeroExtension F ζ hζ U R L g) ∧
        MemLp (zeroExtension F ζ hζ U R L g) 2 (coveredMeasure F ζ hζ R U) ∧
        (((J_L g : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) :
          CoveredSpherical F ζ hζ U → ℂ) =ᵐ[coveredMeasure F ζ hζ R U]
            zeroExtension F ζ hζ U R L g) ∧
        ‖J_L g‖ ≤ Real.sqrt ((coveredMeasure F ζ hζ R U).real L.compact) * ‖g‖ ∧
        ∃ f : KPContSectorLineL2Isometry.BorelL2Scalars F ζ hζ U R,
          f.val.val = zeroExtension F ζ hζ U R L g ∧
          (J_L g : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) =
            f.property.2.toLp f.val.val ∧
          KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H (J_L g) =
            KPContSectorLineL2Isometry.mk F ζ hζ U R P H
              (KPContSectorLineL2Isometry.borelS F ζ hζ U R P H f) ∧
          KPContSectorFixedLineNormIntegrals.NormIdentities F ζ hζ U R P H f.val ∧
          (∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F),
            (liftFrame F ζ hζ U x
              (liftCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f.val) i x) : ℂ) =
            zeroExtension F ζ hζ U R L g (Quotient.mk (coveredRelation F ζ hζ U)
              (x, (H.atlas U).representative i))) ∧
          (∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
              (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ U R P H i x)
              (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ U)
              (y : O.neighborhood),
            (phaseCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f.val) i m y.val : ℂ) =
            zeroExtension F ζ hζ U R L g
              (KPContSectorPhaseComponentCharts.coveredChart F ζ hζ U R P H i x O
                (Quotient.mk _ (m,y))).val) ∧
          (∀ (i : Fin (H.atlas U).componentCount)
              (j : Fin ((H.atlas U).cuspAtlas i).cuspCount) (p : KPCuspCharts.Coordinates F),
            (cuspCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f.val) i j p : ℂ) =
            zeroExtension F ζ hζ U R L g (Quotient.mk (coveredRelation F ζ hζ U)
              (cuspPoint F ζ hζ U R P H i j p, (H.atlas U).representative i))) := by
  let A : E_L F ζ hζ U R L →ₗ[ℂ] KPContSectorClosedLpSubspace.H F ζ hζ R U :=
    (KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ U R P H).comp
      (extensionBorel F ζ hζ U R L)
  have hA (g : E_L F ζ hζ U R L) :
      (A g : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) =
        (extension_memLp F ζ hζ U R L g).toLp (zeroExtension F ζ hζ U R L g) :=
    KPContSectorLineL2Isometry.scalarEmbedding_coe F ζ hζ U R P H _
  have hb (g : E_L F ζ hζ U R L) :
      ‖A g‖ ≤ Real.sqrt ((coveredMeasure F ζ hζ R U).real L.compact) * ‖g‖ := by
    change ‖(A g : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U)‖ ≤ _
    rw [hA]
    exact extension_norm F ζ hζ U R L g
  let J := A.mkContinuous (Real.sqrt ((coveredMeasure F ζ hζ R U).real L.compact)) hb
  refine ⟨J, LinearMap.mkContinuous_norm_le A (Real.sqrt_nonneg _) hb, ?_⟩
  intro g
  refine ⟨extension_measurable F ζ hζ U R L g, extension_memLp F ζ hζ U R L g,
    ?_, hb g, extensionBorel F ζ hζ U R L g, rfl, hA g, ?_, ?_, ?_, ?_, ?_⟩
  · change ((A g : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) :
      CoveredSpherical F ζ hζ U → ℂ) =ᵐ[coveredMeasure F ζ hζ R U] _
    rw [hA]
    exact (extension_memLp F ζ hζ U R L g).coeFn_toLp
  · exact KPContSectorLineL2Isometry.sectorLineIsometry_representative
      F ζ hζ U R P H (J g) (extensionBorel F ζ hζ U R L g) (hA g).symm
  · exact _realization.norm_integrals _ (extension_measurable F ζ hζ U R L g)
  · intro i x
    change (S F ζ hζ U R P H (extensionBorel F ζ hζ U R L g).val i).val x = _
    exact S_apply F ζ hζ U R P H _ i x
  · intro i x O m y
    exact (_realization.chart_restriction (extensionBorel F ζ hζ U R L g).val i x O m y).symm
  · intro i j p
    change (S F ζ hζ U R P H (extensionBorel F ζ hζ U R L g).val i).val
      (cuspPoint F ζ hζ U R P H i j p) = _
    exact S_apply F ζ hζ U R P H _ i _

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.Cotangent.OverlapCocycleIdentities
section






noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContCotangentActualGroupoidIdentities

open KPContCotangentActualOverlap

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {i : Fin (H.atlas U).componentCount}
variable {a b c : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
  (U := U) (R := R) (P := P) (H := H) i}

private theorem left_inverse (places) (x : KPContCotangentActualOverlap.M F) :
    labeledAInv places (labeledA places x) = x := by
  simp [labeledAInv, labeledA]

private theorem right_inverse (places) (x : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA places (labeledAInv places x) = x := by
  funext k
  simp [labeledA, labeledAInv]

private theorem coordinateMap_one (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i) : coordinateMap a a 1 = id := by
  funext x
  simp [coordinateMap, left_inverse]

private theorem coordinateMap_mul
    (θ ψ : KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative i)) :
    coordinateMap a c (θ * ψ) = coordinateMap b c θ ∘ coordinateMap a b ψ := by
  funext x
  simp only [Function.comp_apply, coordinateMap, right_inverse, Subgroup.coe_mul]
  congr 1
  rw [smul_smul]
  congr 1
  group

theorem identity_psi (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i) : (identity a).psi = id :=
  coordinateMap_one a

theorem comp_psi (θ : Arrow b c) (ψ : Arrow a b) :
    (comp θ ψ).psi = θ.psi ∘ ψ.psi := coordinateMap_mul θ.gamma ψ.gamma

theorem identity_phase (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) i) (x : KPContCotangentActualOverlap.M F) :
    (identity a).phase x = 1 := by
  simp only [Arrow.phase, identity_psi, id_eq]
  change (KPCuspGenuineMonodromy.chi F ζ hζ
    (a.splitting x * 1 * (a.splitting x)⁻¹) : ℂ) = 1
  simp

theorem comp_phase (θ : Arrow b c) (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) :
    (comp θ ψ).phase x = θ.phase (ψ.psi x) * ψ.phase x := by
  simp only [Arrow.phase, comp_psi, Function.comp_apply]
  change (KPCuspGenuineMonodromy.chi F ζ hζ
    (c.splitting (θ.psi (ψ.psi x)) * (θ.root * ψ.root) * (a.splitting x)⁻¹) : ℂ) = _
  rw [← Units.val_mul, ← map_mul]
  congr 2
  group

end DedekindZetaZeroFree.KPContCotangentActualGroupoidIdentities

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.ParityEvaluationHilbertDefect
section










set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
open scoped NumberField Classical WithZero
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.OddEvaluation
noncomputable section
variable {F : Type} [Field F] [NumberField F]
attribute [local instance] residueFintype
private theorem raw_presentation (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π)
    (x : (v.adicCompletion F)ˣ) :
    ∃ (n : ℤ) (u : (v.adicCompletionIntegers F)ˣ),
      x = localUnit v u * uniformizer v π hπ ^ n := by
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ x.ne_zero
  refine ⟨n,u, Units.ext ?_⟩
  simpa [Algebra.smul_def, Units.smul_def] using hu
private theorem conductor_exists (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) :
    ∃ c : ℤ, conductor v π hπ c := by
  have hn : ∃ x : v.adicCompletion F, ResidueTrace.localTraceCharacter v x ≠ 1 := by
    letI := (ResidueTrace.baseEmbedding v).toAlgebra
    letI := ResidueTrace.localTrace_finite v
    obtain ⟨x, hx⟩ := Algebra.trace_surjective ℚ_[ResidueTrace.rationalPrimeBelow v]
      (v.adicCompletion F)
      (((ResidueTrace.rationalPrimeBelow v).1 : ℚ)⁻¹ : ℚ_[ResidueTrace.rationalPrimeBelow v])
    refine ⟨x, ?_⟩
    change rationalPadicCharacter (ResidueTrace.rationalPrimeBelow v)
      (Algebra.trace ℚ_[ResidueTrace.rationalPrimeBelow v] (v.adicCompletion F) x) ≠ 1
    rw [hx]
    exact rationalPadicCharacter_inv_prime_ne_one _
  obtain ⟨a, ha, hc⟩ := TateFiniteShell.exists_conductorZero_rescaling F v
    (ResidueTrace.localTraceCharacter v) (ResidueTrace.continuous_localTraceCharacter v) hn
  obtain ⟨c, u, hu⟩ := raw_presentation v π hπ (Units.mk0 a ha)
  have hva : a = (localUnit v u : v.adicCompletion F) *
      ((uniformizer v π hπ ^ c : (v.adicCompletion F)ˣ) : v.adicCompletion F) :=
    congrArg Units.val hu
  have htriv : ∀ x : v.adicCompletionIntegers F,
      ResidueTrace.localTraceCharacter v
        (((uniformizer v π hπ ^ c : (v.adicCompletion F)ˣ) : v.adicCompletion F) * x) = 1 := by
    intro x
    have hh := (hc 1).mpr (by change Valued.v (1 : v.adicCompletion F) ≤ 1; simp)
    have hmem : (((u⁻¹ : (v.adicCompletionIntegers F)ˣ) * x : v.adicCompletionIntegers F) : v.adicCompletion F) ∈
        finiteCompletionBall F v 0 := by
      change Valued.v (((u⁻¹ : (v.adicCompletionIntegers F)ˣ) * x : v.adicCompletionIntegers F) : v.adicCompletion F) ≤ 1
      exact (((u⁻¹ : (v.adicCompletionIntegers F)ˣ) * x : v.adicCompletionIntegers F)).property
    have he := hh _ hmem
    change ResidueTrace.localTraceCharacter v (a * _) = 1 at he
    rw [hva] at he
    convert he using 2
    change ↑(uniformizer v π hπ ^ c) * ↑x =
      (↑↑u : v.adicCompletion F) * ↑(uniformizer v π hπ ^ c) * (((↑↑u⁻¹ : v.adicCompletion F) * ↑x) * 1)
    have huinv : (↑↑u : v.adicCompletion F) * (↑↑u⁻¹ : v.adicCompletion F) = 1 :=
      congrArg (fun z : v.adicCompletionIntegers F => (z : v.adicCompletion F)) (by simp : (u : v.adicCompletionIntegers F) * ↑u⁻¹ = 1)
    linear_combination -(↑(uniformizer v π hπ ^ c) * ↑x) * (huinv)
  refine ⟨c,htriv,?_⟩
  have hpi : (π : v.adicCompletion F) ≠ 0 := by intro h; exact hπ.ne_zero (Subtype.ext h)
  have hlt : Valued.v (π : v.adicCompletion F) < 1 :=
    (Valuation.integer.integers (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).valuation_irreducible_lt_one hπ
  have hinv : (π : v.adicCompletion F)⁻¹ ∉ finiteCompletionBall F v 0 := by
    change ¬ Valued.v (π : v.adicCompletion F)⁻¹ ≤ 1
    rw [map_inv₀, inv_le_one₀ (by exact lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).mpr hpi)))]
    exact not_le.mpr hlt
  have hh := mt (hc (π : v.adicCompletion F)⁻¹).mp hinv
  push Not at hh
  obtain ⟨x, hx, he⟩ := hh
  let y : v.adicCompletionIntegers F := ⟨x, hx⟩
  refine ⟨u * y, ?_⟩
  simpa [TateFiniteShell.rescaledCharacter, AddChar.mulShift_apply, hva, zpow_sub,
    mul_assoc, mul_left_comm, mul_comm, y, uniformizer] using he

local instance (v : HeightOneSpectrum (𝓞 F)) : ValuativeRel (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F v
local instance (v : HeightOneSpectrum (𝓞 F)) : IsNonarchimedeanLocalField (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F v
 theorem ints_eq (v : HeightOneSpectrum (𝓞 F)) :
    (ValuativeRel.valuation (v.adicCompletion F)).integer = (v.adicCompletionIntegers F).toSubring := by
  letI : (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰).Compatible := Valuation.Compatible.ofValuation _
  ext x
  change ValuativeRel.valuation (v.adicCompletion F) x ≤ 1 ↔ Valued.v x ≤ 1
  exact (ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion F)) (Valued.v)).le_one_iff_le_one
 def intEquiv (v : HeightOneSpectrum (𝓞 F)) :
    (ValuativeRel.valuation (v.adicCompletion F)).integer ≃+* v.adicCompletionIntegers F :=
  RingEquiv.subringCongr (ints_eq v)
private theorem tame_two (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (Residue v) ≠ 2) :
    ValuativeRel.valuation (v.adicCompletion F) (2 : v.adicCompletion F) = 1 := by
  have hu : IsUnit (2 : v.adicCompletionIntegers F) := by
    apply isUnit_of_map_unit (IsLocalRing.residue (v.adicCompletionIntegers F))
    rw [map_ofNat]
    exact isUnit_iff_ne_zero.mpr (CharP.cast_ne_zero_of_ne_of_prime (Residue v) Nat.prime_two hodd)
  have hu' : IsUnit (2 : (ValuativeRel.valuation (v.adicCompletion F)).integer) := by
    simpa only [map_ofNat] using hu.map (intEquiv v).symm.toRingHom
  exact (Valuation.integer.integers (ValuativeRel.valuation (v.adicCompletion F))).isUnit_iff_valuation_eq_one.mp hu'
private theorem tame_symbol_one_iff (v : HeightOneSpectrum (𝓞 F))
    (hodd : ringChar (Residue v) ≠ 2)
    (hm : (primitiveRoots 2 (v.adicCompletion F)).Nonempty)
    (u : (v.adicCompletionIntegers F)ˣ) :
    LocalClassFieldTheory.Kummer.localTamePowerResidueSymbol (v.adicCompletion F) 2
      (tame_two v hodd) hm (Units.map (intEquiv v).symm.toRingHom.toMonoidHom u) = 1 ↔
      IsSquare (IsLocalRing.residue _ (u : v.adicCompletionIntegers F)) := by
  let u' := Units.map (intEquiv v).symm.toRingHom.toMonoidHom u
  letI : Fintype (IsLocalRing.ResidueField (ValuativeRel.valuation (v.adicCompletion F)).integer) := Fintype.ofFinite _
  rw [← (LocalClassFieldTheory.Kummer.localNthRootsReductionEquiv (v.adicCompletion F) 2 (tame_two v hodd) hm).map_eq_one_iff,
    LocalClassFieldTheory.Kummer.localNthRootsReductionEquiv_localTamePowerResidueSymbol (v.adicCompletion F) 2 (tame_two v hodd) hm,
    ]
  erw [AlgebraicNumberTheory.PowerResidueSymbols.finiteFieldPowerResidueSymbol_eq_one_iff]
  have he : ∀ (a : IsLocalRing.ResidueField (ValuativeRel.valuation (v.adicCompletion F)).integer),
      IsSquare a ↔ IsSquare ((IsLocalRing.ResidueField.mapEquiv (intEquiv v)) a) := by
    intro a
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨(IsLocalRing.ResidueField.mapEquiv (intEquiv v)) b, by simp⟩
    · rintro ⟨b, hb⟩
      refine ⟨(IsLocalRing.ResidueField.mapEquiv (intEquiv v)).symm b, ?_⟩
      apply (IsLocalRing.ResidueField.mapEquiv (intEquiv v)).injective
      simpa using hb
  letI : IsLocalHom (intEquiv v).toRingHom := IsLocalHom.of_surjective _ (intEquiv v).surjective
  have hred : (IsLocalRing.ResidueField.mapEquiv (intEquiv v))
      (↑(LocalFieldTheory.residueUnitsConcreteEquiv (v.adicCompletion F) (LocalFieldTheory.integerUnitsToResidueUnits (v.adicCompletion F) u')) :
        IsLocalRing.ResidueField (ValuativeRel.valuation (v.adicCompletion F)).integer) =
      IsLocalRing.residue _ (u : v.adicCompletionIntegers F) := by
    change IsLocalRing.ResidueField.map (intEquiv v).toRingHom
      (IsLocalRing.residue _ ((intEquiv v).symm (u : v.adicCompletionIntegers F))) = _
    rw [IsLocalRing.ResidueField.map_residue]
    simp
  rw [← hred, ← he]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨(b : _), by simpa [pow_two, u'] using congrArg Units.val hb.symm⟩
  · rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := by
      intro hz
      simp [hz] at hb
      exact (LocalFieldTheory.integerUnitsToResidueUnits (v.adicCompletion F) u').ne_zero hb
    refine ⟨Units.mk0 b hb0, Units.ext ?_⟩
    simpa [pow_two, u'] using hb.symm

 def signHom (K : Type*) [Field K] : rootsOfUnity 2 K →* ℂ where
  toFun z := if z = 1 then 1 else -1
  map_one' := by simp
  map_mul' z w := by
    by_cases hz : z = 1
    · simp [hz]
    by_cases hw : w = 1
    · simp [hw]
    have root_neg (t : rootsOfUnity 2 K) (ht : t ≠ 1) : ((t : Kˣ) : K) = -1 := by
      have hp : (((t : Kˣ) : K)) ^ 2 = 1 := congrArg Units.val t.property
      rcases sq_eq_one_iff.mp hp with hp | hp
      · exact False.elim (ht (Subtype.ext (Units.ext hp)))
      · exact hp
    have hzw : z*w=1 := Subtype.ext (Units.ext (by
      change (((z : Kˣ) : K) * ((w : Kˣ) : K)) = 1
      rw [root_neg z hz, root_neg w hw]; simp))
    simp [hz,hw,hzw]
private theorem sign_equiv {K L : Type*} [Field K] [Field L]
    (e : rootsOfUnity 2 K ≃* rootsOfUnity 2 L) (z : rootsOfUnity 2 K) :
    signHom L (e z) = signHom K z := by
  simp only [signHom, MonoidHom.coe_mk, OneHom.coe_mk, e.map_eq_one_iff]
private theorem sign_tame (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (Residue v) ≠ 2)
    (hm : (primitiveRoots 2 (v.adicCompletion F)).Nonempty)
    (u : (v.adicCompletionIntegers F)ˣ) :
    signHom (v.adicCompletion F)
      (KummerTheory.nthRootsSubgroupEquivRootsOfUnity (v.adicCompletion F) 2
        (LocalClassFieldTheory.Kummer.localTamePowerResidueSymbol (v.adicCompletion F) 2
          (tame_two v hodd) hm (Units.map (intEquiv v).symm.toRingHom.toMonoidHom u))) =
    quadratic v (IsLocalRing.residue _ (u : v.adicCompletionIntegers F)) := by
  letI := residueFintype v
  have hn : IsLocalRing.residue _ (u : v.adicCompletionIntegers F) ≠ 0 :=
    (u.isUnit.map (IsLocalRing.residue _)).ne_zero
  have hs := tame_symbol_one_iff v hodd hm u
  have hq := quadraticChar_dichotomy hn
  have hqi := quadraticChar_one_iff_isSquare hn
  simp only [signHom, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.map_eq_one_iff]
  split_ifs with h
  · have h := (KummerTheory.nthRootsSubgroupEquivRootsOfUnity (v.adicCompletion F) 2).map_eq_one_iff.mp h
    have h := hs.mp h
    simp [quadratic, hqi.mpr h]
  · have hnq : quadraticChar (Residue v) (IsLocalRing.residue _ (u : v.adicCompletionIntegers F)) = -1 :=
      hq.resolve_left (fun hq => h ((KummerTheory.nthRootsSubgroupEquivRootsOfUnity (v.adicCompletion F) 2).map_eq_one_iff.mpr (hs.mpr (hqi.mp hq))))
    simp [quadratic, hnq]
private theorem sign_actual_unit (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (Residue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π)
    (u : (v.adicCompletionIntegers F)ˣ) :
    signHom F (A.actualLocalSymbol v 2 (Or.inl rfl) (localUnit v u) (uniformizer v π hπ)) =
      quadratic v (IsLocalRing.residue _ (u : v.adicCompletionIntegers F)) := by
  let K := v.adicCompletion F
  letI := residueFintype v
  have hm : (primitiveRoots 2 K).Nonempty :=
    ⟨_, (mem_primitiveRoots (by decide)).mpr (A.finite_primitive_root v 2 (Or.inl rfl))⟩
  have hh := A.actualLocalHilbert_local_value v 2 (Or.inl rfl)
    (ClassFieldTheory.powerClass K 2 (localUnit v u))
    (ClassFieldTheory.powerClass K 2 (uniformizer v π hπ))
  change A.finiteRootsEquiv v 2 (Or.inl rfl) (A.actualLocalSymbol v 2 (Or.inl rfl) _ _) = _ at hh
  change _ = (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 2
    (A.actualHilbert_roots 2 (Or.inl rfl)) v _ _)⁻¹ at hh
  rw [RepresentationTheory.KPHilbertNormalization.LocalComparison.finite_family_eq_local F v 2 _ hm,
    ] at hh
  erw [ClassFieldTheory.localHilbertPairing_powerClass] at hh
  let u' := Units.map (intEquiv v).symm.toRingHom.toMonoidHom u
  have hu : LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u' = localUnit v u := Units.ext rfl
  have hval : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul (uniformizer v π hπ)) = -1 := by
    have hi : Irreducible ((intEquiv v).symm π) := (MulEquiv.irreducible_iff (intEquiv v).symm.toMulEquiv).mpr hπ
    exact LocalFieldTheory.v_integerRingIrreducibleFieldUnit K
      ((intEquiv v).symm π) hi (uniformizer v π hπ) rfl
  rw [← hu] at hh
  unfold ClassFieldTheory.localHilbertSymbol at hh
  erw [LocalClassFieldTheory.Kummer.localHilbertSymbol_tame_formula K 2 (tame_two v hodd) hm u', hval] at hh
  simp only [neg_neg, zpow_one] at hh
  have hh' := congrArg (signHom K) hh
  erw [sign_equiv, map_inv] at hh'
  have ht := sign_tame v hodd hm u
  change _ = (signHom (v.adicCompletion F) _)⁻¹ at hh'
  erw [ht] at hh'
  have hq : quadratic v (IsLocalRing.residue _ (u : v.adicCompletionIntegers F)) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one ((u.isUnit.map (IsLocalRing.residue _)).ne_zero)
  rw [inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hq)] at hh'
  simpa only [hu] using hh'

private theorem actual_integral_integral (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (Residue v) ≠ 2)
    (u w : (v.adicCompletionIntegers F)ˣ) :
    A.actualLocalSymbol v 2 (Or.inl rfl) (localUnit v u) (localUnit v w) = 1 := by
  let K := v.adicCompletion F
  have hm : (primitiveRoots 2 K).Nonempty :=
    ⟨_, (mem_primitiveRoots (by decide)).mpr (A.finite_primitive_root v 2 (Or.inl rfl))⟩
  apply (A.finiteRootsEquiv v 2 (Or.inl rfl)).injective
  erw [map_one]
  have hh := A.actualLocalHilbert_local_value v 2 (Or.inl rfl)
    (ClassFieldTheory.powerClass K 2 (localUnit v u))
    (ClassFieldTheory.powerClass K 2 (localUnit v w))
  change A.finiteRootsEquiv v 2 (Or.inl rfl) (A.actualLocalSymbol v 2 (Or.inl rfl) _ _) = _ at hh
  change _ = (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 2
    (A.actualHilbert_roots 2 (Or.inl rfl)) v _ _)⁻¹ at hh
  rw [RepresentationTheory.KPHilbertNormalization.LocalComparison.finite_family_eq_local F v 2 _ hm] at hh
  erw [ClassFieldTheory.localHilbertPairing_powerClass] at hh
  let u' := Units.map (intEquiv v).symm.toRingHom.toMonoidHom u
  let w' := Units.map (intEquiv v).symm.toRingHom.toMonoidHom w
  have hu : LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u' = localUnit v u := Units.ext rfl
  have hw : LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K w' = localUnit v w := Units.ext rfl
  rw [← hu, ← hw] at hh
  unfold ClassFieldTheory.localHilbertSymbol at hh
  erw [LocalClassFieldTheory.Kummer.localHilbertSymbol_integerUnit_integerUnit_eq_one K 2 (tame_two v hodd) hm u' w', map_one, inv_one] at hh
  exact hh
private theorem actual_alternating (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    A.actualLocalSymbol v 2 (Or.inl rfl) a a = 1 := by
  let K := v.adicCompletion F
  have hm : (primitiveRoots 2 K).Nonempty :=
    ⟨_, (mem_primitiveRoots (by decide)).mpr (A.finite_primitive_root v 2 (Or.inl rfl))⟩
  obtain ⟨r, hr⟩ := A.finite_neg_one_isPower v 2 (Or.inl rfl)
  have hr0 : r ≠ 0 := by intro hz; simp [hz] at hr
  let ru : Kˣ := Units.mk0 r hr0
  have hru : ru ^ (2 : ℕ) = -1 := Units.ext (by simpa [ru] using hr)
  have hneg : ClassFieldTheory.powerClass K 2 (-1) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨ru, hru⟩
  have hclass : ClassFieldTheory.powerClass K 2 (-a) = ClassFieldTheory.powerClass K 2 a := by
    rw [show -a = (-1)*a by simp]
    change QuotientGroup.mk' _ ((-1)*a) = _
    rw [map_mul]
    change ClassFieldTheory.powerClass K 2 (-1) * _ = _
    rw [hneg]
    exact one_mul _
  apply (A.finiteRootsEquiv v 2 (Or.inl rfl)).injective
  erw [map_one]
  have hh := A.actualLocalHilbert_local_value v 2 (Or.inl rfl)
    (ClassFieldTheory.powerClass K 2 a) (ClassFieldTheory.powerClass K 2 a)
  change A.finiteRootsEquiv v 2 (Or.inl rfl) (A.actualLocalSymbol v 2 (Or.inl rfl) _ _) = _ at hh
  change _ = (ClassFieldTheory.finitePlaceAdicHilbertPairingFamily F 2
    (A.actualHilbert_roots 2 (Or.inl rfl)) v _ _)⁻¹ at hh
  rw [RepresentationTheory.KPHilbertNormalization.LocalComparison.finite_family_eq_local F v 2 _ hm] at hh
  nth_rw 2 [← hclass] at hh
  erw [ClassFieldTheory.localHilbertPairing_powerClass] at hh
  unfold ClassFieldTheory.localHilbertSymbol at hh
  erw [LocalClassFieldTheory.Kummer.localHilbertSymbol_neg_self, map_one, inv_one] at hh
  exact hh
 def signedPair (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletion F)ˣ →* (v.adicCompletion F)ˣ →* ℂ :=
  (MonoidHom.compHom (signHom F)).comp
    ((A.actualLocalHilbert v 2 (Or.inl rfl)).comp (ClassFieldTheory.powerClass _ 2)) |>.flip |>.comp
      (ClassFieldTheory.powerClass _ 2) |>.flip

private theorem signedPair_apply (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (a b : (v.adicCompletion F)ˣ) :
    signedPair A v a b = signHom F (A.actualLocalSymbol v 2 (Or.inl rfl) a b) := rfl
private theorem sign_sq (K : Type*) [Field K] (z : rootsOfUnity 2 K) : signHom K z ^ 2 = 1 := by
  simp only [signHom, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs <;> norm_num
private theorem even_zpow (x : ℂ) (hx : x^2=1) (n : ℤ) :
    x ^ n = if Even n then 1 else x := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  by_cases hn : Even n
  · obtain ⟨k, hk⟩ := hn
    rw [if_pos (by exact ⟨k,hk⟩), hk, ← two_mul, zpow_mul, zpow_ofNat, hx, one_zpow]
  · rw [if_neg hn]
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hn
    rw [hk, zpow_add₀ hx0, zpow_mul, zpow_ofNat, hx, one_zpow, zpow_one, one_mul]
private theorem signed_formula (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (hodd : ringChar (Residue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π)
    (u w : (v.adicCompletionIntegers F)ˣ) (n m : ℤ) :
    signHom F (A.actualLocalSymbol v 2 (Or.inl rfl)
      (localUnit v u * uniformizer v π hπ ^ n)
      (localUnit v w * uniformizer v π hπ ^ m)) =
      (if Even m then 1 else quadratic v (IsLocalRing.residue _ (u : v.adicCompletionIntegers F))) *
      (if Even n then 1 else quadratic v (IsLocalRing.residue _ (w : v.adicCompletionIntegers F))) := by
  let B := signedPair A v
  change B _ _ = _
  simp only [map_mul, MonoidHom.mul_apply, map_zpow, MonoidHom.zpow_apply]
  have huu : B (localUnit v u) (localUnit v w) = 1 := by
    rw [signedPair_apply,actual_integral_integral A v hodd]
    exact map_one _
  have hpp : B (uniformizer v π hπ) (uniformizer v π hπ) = 1 := by
    rw [signedPair_apply,actual_alternating]
    exact map_one _
  have hup : B (localUnit v u) (uniformizer v π hπ) = quadratic v (IsLocalRing.residue _ (u : v.adicCompletionIntegers F)) :=
    sign_actual_unit A v hodd π hπ u
  have hpw : B (uniformizer v π hπ) (localUnit v w) = quadratic v (IsLocalRing.residue _ (w : v.adicCompletionIntegers F)) := by
    rw [signedPair_apply]
    have hh := A.actualLocalHilbert_skew v 2 (Or.inl rfl)
      (ClassFieldTheory.powerClass _ 2 (uniformizer v π hπ)) (ClassFieldTheory.powerClass _ 2 (localUnit v w))
    change A.actualLocalSymbol v 2 (Or.inl rfl) _ _ = (A.actualLocalSymbol v 2 (Or.inl rfl) _ _)⁻¹ at hh
    rw [hh]
    erw [map_inv,sign_actual_unit A v hodd π hπ w]
    have hh := sign_sq F (A.actualLocalSymbol v 2 (Or.inl rfl) (localUnit v w) (uniformizer v π hπ))
    rw [sign_actual_unit A v hodd π hπ w] at hh
    exact inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hh)
  have hz (y : (v.adicCompletion F)ˣ) : B (uniformizer v π hπ ^ n) y = B (uniformizer v π hπ) y ^ n :=
    by
      change B.flip y (uniformizer v π hπ ^ n) = (B.flip y (uniformizer v π hπ)) ^ n
      exact map_zpow (B.flip y) _ _
  rw [hz,hz]
  rw [huu,hpp,hup,hpw,one_zpow,one_mul,mul_one]
  have hqu := sign_sq F (A.actualLocalSymbol v 2 (Or.inl rfl) (localUnit v u) (uniformizer v π hπ))
  have hqw := sign_sq F (A.actualLocalSymbol v 2 (Or.inl rfl) (localUnit v w) (uniformizer v π hπ))
  rw [sign_actual_unit A v hodd π hπ u] at hqu
  rw [sign_actual_unit A v hodd π hπ w] at hqw
  rw [even_zpow _ hqu,even_zpow _ hqw]
  exact mul_comm _ _

private theorem parity_identity (r s e : ℂ) (hr : r^2=1) (hs : s^2=1) (he : e^2=1)
    (n m c : ℤ) :
    ((if Even (n-c) then 1 else r*e) / (if Even (-c) then 1 else e)) *
    ((if Even (m-c) then 1 else s*e) / (if Even (-c) then 1 else e)) =
    ((if Even m then 1 else r) * (if Even n then 1 else s)) *
    ((if Even (n+m-c) then 1 else (r*s)*e) / (if Even (-c) then 1 else e)) := by
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have hh : ∀ i : ℤ, Even i ↔ i % 2 = 0 := fun _ => Int.even_iff
  simp only [hh]
  split_ifs <;> try omega
  all_goals field_simp
  all_goals simp_all [pow_two]
  all_goals linear_combination (r*s)*he + e*(r*s)*hr + e*r*hs
attribute [local instance] residueFintype

theorem hilbert_defect_of_parity_evaluation (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (Residue v) ≠ 2)
    (hg : ∀ (π : v.adicCompletionIntegers F) (hπ : Irreducible π)
      (c : ℤ), conductor v π hπ c →
      ∀ (u : (v.adicCompletionIntegers F)ˣ) (n : ℤ),
        A.finiteGamma v (localUnit v u * uniformizer v π hπ ^ n) =
          if Even (n-c) then 1 else
            quadratic v (IsLocalRing.residue _ (u : v.adicCompletionIntegers F)) *
              epsilon v π hπ c)
    (he : ∀ (π : v.adicCompletionIntegers F) (hπ : Irreducible π)
      (c : ℤ), conductor v π hπ c → epsilon v π hπ c ^ 2 = 1)
    (a b : (v.adicCompletion F)ˣ) :
    A.finiteWeilPhase v a * A.finiteWeilPhase v b =
      (if A.actualLocalSymbol v 2 (Or.inl rfl) a b = 1 then (1 : ℂ) else -1) *
        A.finiteWeilPhase v (a*b) := by
  letI := residueFintype v
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  obtain ⟨c,hc⟩ := conductor_exists v π hπ
  obtain ⟨n,u,ha⟩ := raw_presentation v π hπ a
  obtain ⟨m,w,hb⟩ := raw_presentation v π hπ b
  rw [ha,hb]
  have hab : (localUnit v u * uniformizer v π hπ ^ n) *
      (localUnit v w * uniformizer v π hπ ^ m) =
      localUnit v (u*w) * uniformizer v π hπ ^ (n+m) := by
    rw [map_mul,zpow_add]
    ac_rfl
  change _ = signHom F (A.actualLocalSymbol v 2 (Or.inl rfl) _ _) * _
  rw [signed_formula A v hodd π hπ u w n m,hab]
  have hone : (1 : (v.adicCompletion F)ˣ) = localUnit v 1 * uniformizer v π hπ ^ (0:ℤ) := by simp
  unfold SArithmeticData.finiteWeilPhase
  rw [hg π hπ c hc u n,hg π hπ c hc w m,hg π hπ c hc (u*w) (n+m),hone,
      hg π hπ c hc 1 0]
  simp only [Int.zero_sub, Units.val_one, map_one, quadratic, map_mul, Units.val_mul,
    Int.cast_mul, Int.cast_one, one_mul]
  have hu : (quadraticChar (Residue v) (IsLocalRing.residue _ (u : v.adicCompletionIntegers F)) : ℂ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one ((u.isUnit.map (IsLocalRing.residue _)).ne_zero)
  have hw : (quadraticChar (Residue v) (IsLocalRing.residue _ (w : v.adicCompletionIntegers F)) : ℂ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one ((w.isUnit.map (IsLocalRing.residue _)).ne_zero)
  exact parity_identity _ _ _ hu hw (he π hπ c hc) n m c

end
end DedekindZetaZeroFree.OddEvaluation

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.GlobalTensorQuadraticIdentity
section







section

noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.QuadraticRawProduct.TensorKernelSteps

variable {F : Type} [Field F] [NumberField F]

private theorem kernel_integrable (T : Finset (HeightOneSpectrum (𝓞 F)))
    (f : PoissonS.Space F T → ℂ)
    (hf : Integrable f (PoissonS.productMeasure F T (fun v => localNormalizedHaar F v.val)))
    (y : PoissonS.Space F T) :
    Integrable (fun x => f x *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
      ∏ v : T, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ))
      (PoissonS.productMeasure F T (fun v => localNormalizedHaar F v.val)) := by
  have hc : Continuous (fun x : PoissonS.Space F T =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
      ∏ v : T, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ)) := by
    apply Continuous.mul
    · unfold PoissonArch.tracePairing
      fun_prop
    · apply continuous_finsetProd
      intro v hv
      exact continuous_subtype_val.comp ((continuous_localFiniteCharacter F v.val).comp
        ((continuous_apply v).comp continuous_snd |>.neg.mul continuous_const))
  have hn (x : PoissonS.Space F T) :
      ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
        ∏ v : T, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ)‖ = 1 := by
    rw [norm_mul]
    rw [show (-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ) =
        ((-2 * Real.pi * PoissonArch.tracePairing F x.1 y.1 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
    exact Finset.prod_eq_one fun v _ => Circle.norm_coe _
  simpa only [mul_assoc] using hf.mul_bdd hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => (hn x).le))

 theorem fourier_add_testSpace (T : Finset (HeightOneSpectrum (𝓞 F)))
    (f g : testSpace F T) :
    fourier F T ((f : PoissonS.Space F T → ℂ) + (g : PoissonS.Space F T → ℂ)) =
      fourier F T (f : PoissonS.Space F T → ℂ) +
        fourier F T (g : PoissonS.Space F T → ℂ) := by
  funext y
  simp only [fourier, PoissonS.fourierIntegral, Pi.add_apply, add_mul]
  exact integral_add
    (kernel_integrable T (f : PoissonS.Space F T → ℂ)
      (testSpace_integrable T (f : PoissonS.Space F T → ℂ) f.2) y)
    (kernel_integrable T (g : PoissonS.Space F T → ℂ)
      (testSpace_integrable T (g : PoissonS.Space F T → ℂ) g.2) y)

 def chirpLinearMap (T : Finset (HeightOneSpectrum (𝓞 F))) (b : F) :
    (PoissonS.Space F T → ℂ) →ₗ[ℂ] (PoissonS.Space F T → ℂ) where
  toFun f := chirp F T b f
  map_add' f g := by
    funext x
    simp only [chirp, Pi.add_apply, mul_add]
  map_smul' a f := by
    funext x
    simp only [chirp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

 def dilationLinearMap (T : Finset (HeightOneSpectrum (𝓞 F))) (c : F) :
    (PoissonS.Space F T → ℂ) →ₗ[ℂ] (PoissonS.Space F T → ℂ) where
  toFun f := dilation F T c f
  map_add' f g := by
    funext x
    simp only [dilation, Pi.add_apply]
  map_smul' a f := by
    funext x
    simp only [dilation, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

 def fourT (A : SArithmeticData F) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    testSpace F T →ₗ[ℂ] testSpace F T where
  toFun f := ⟨fourier F T (f : PoissonS.Space F T → ℂ),
    (testSpace_stability A T 0 (f : PoissonS.Space F T → ℂ) f.2).1⟩
  map_add' f g := by
    apply Subtype.ext
    show fourier F T ((f : PoissonS.Space F T → ℂ) + (g : PoissonS.Space F T → ℂ)) =
      fourier F T (f : PoissonS.Space F T → ℂ) + fourier F T (g : PoissonS.Space F T → ℂ)
    exact fourier_add_testSpace T f g
  map_smul' a f := by
    apply Subtype.ext
    show fourier F T (a • (f : PoissonS.Space F T → ℂ)) =
      a • fourier F T (f : PoissonS.Space F T → ℂ)
    exact fourier_smul T a (f : PoissonS.Space F T → ℂ)

 def fourTest (A : SArithmeticData F) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    testSpace F T →ₗ[ℂ] (PoissonS.Space F T → ℂ) where
  toFun f := fourier F T (f : PoissonS.Space F T → ℂ)
  map_add' f g := fourier_add_testSpace T f g
  map_smul' a f := fourier_smul T a (f : PoissonS.Space F T → ℂ)

 def chirpT (A : SArithmeticData F) (T : Finset (HeightOneSpectrum (𝓞 F))) (b : F) :
    testSpace F T →ₗ[ℂ] testSpace F T where
  toFun f := ⟨chirp F T b (f : PoissonS.Space F T → ℂ),
    (testSpace_stability A T b (f : PoissonS.Space F T → ℂ) f.2).2⟩
  map_add' f g := by
    apply Subtype.ext
    show chirp F T b ((f : PoissonS.Space F T → ℂ) + (g : PoissonS.Space F T → ℂ)) =
      chirp F T b (f : PoissonS.Space F T → ℂ) + chirp F T b (g : PoissonS.Space F T → ℂ)
    exact (chirpLinearMap T b).map_add _ _
  map_smul' a f := by
    apply Subtype.ext
    show chirp F T b (a • (f : PoissonS.Space F T → ℂ)) =
      a • chirp F T b (f : PoissonS.Space F T → ℂ)
    exact (chirpLinearMap T b).map_smul a _

theorem quadratic_compositions_linear (A : SArithmeticData F)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (b c d : F) (k : ℂ) :
    ∃ L R : testSpace F T →ₗ[ℂ] (PoissonS.Space F T → ℂ),
      (∀ f : testSpace F T,
        L f = fourier F T (chirp F T b (fourier F T (f : PoissonS.Space F T → ℂ)))) ∧
      (∀ f : testSpace F T,
        R f = fun y => k * chirp F T c
          (dilation F T d
            (fourier F T (chirp F T c (f : PoissonS.Space F T → ℂ)))) y) := by
  refine ⟨(fourTest A T).comp ((chirpT A T b).comp (fourT A T)),
    (k • ((chirpLinearMap T c).comp ((dilationLinearMap T d).comp (fourTest A T)))).comp
      (chirpT A T c), ?_, ?_⟩
  · intro f
    simp only [LinearMap.comp_apply]
    rfl
  · intro f
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, chirpLinearMap, dilationLinearMap, fourTest, chirpT,
      LinearMap.coe_mk, AddHom.coe_mk]

end DedekindZetaZeroFree.QuadraticRawProduct.TensorKernelSteps

end

end

section

noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.QuadraticRawProduct.TensorKernelSteps

variable (F : Type) [Field F] [NumberField F]

private theorem recombination_phase_eq_traceCharacter
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) (x y : PoissonS.Space F S) :
    PoissonS.tracePhase F S (fun v => localFiniteCharacter F v.val) x y =
      (sLocalTraceCharacter F S
        ((PoissonS.localProductToSpace F S).symm x *
          (PoissonS.localProductToSpace F S).symm y) : ℂ) := by
  have harch (u v : InfiniteAdeleRing F) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F (PoissonArch.infiniteAdeleToSpace F u)
          (PoissonArch.infiniteAdeleToSpace F v) : ℂ)) =
        ∏ w : InfinitePlace F, (archTraceCharacter w (u w * v w) : ℂ) := by
    have htrace : PoissonArch.tracePairing F (PoissonArch.infiniteAdeleToSpace F u)
        (PoissonArch.infiniteAdeleToSpace F v) =
        ∑ w : InfinitePlace F, archTrace w (u w * v w) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace F => w.IsReal)]
      unfold PoissonArch.tracePairing
      rw [PoissonArch.infiniteAdeleToSpace_coordinates,
        PoissonArch.infiniteAdeleToSpace_coordinates]
      dsimp only
      congr 1
      · apply Finset.sum_congr rfl
        intro w hw
        rw [archTrace_of_isReal w.val w.property, map_mul]
        rfl
      · rw [Finset.mul_sum]
        apply Fintype.sum_equiv
          (Equiv.subtypeEquivRight fun w : InfinitePlace F =>
            InfinitePlace.not_isReal_iff_isComplex).symm
        intro w
        change 2 * _ = archTrace w.val (u w.val * v w.val)
        rw [archTrace_of_isComplex w.val w.property, map_mul]
        rfl
    rw [htrace, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro w hw
    change _ = (Circle.exp (2 * Real.pi * archTrace w (u w * v w)) : ℂ)
    rw [Circle.coe_exp]
    push_cast
    ring_nf
  let u := (PoissonS.localProductToSpace F S).symm x
  let v := (PoissonS.localProductToSpace F S).symm y
  have hx : PoissonArch.infiniteAdeleToSpace F u.1 = x.1 :=
    congrArg Prod.fst ((PoissonS.localProductToSpace F S).apply_symm_apply x)
  have hy : PoissonArch.infiniteAdeleToSpace F v.1 = y.1 :=
    congrArg Prod.fst ((PoissonS.localProductToSpace F S).apply_symm_apply y)
  have hx2 : u.2 = x.2 := rfl
  have hy2 : v.2 = y.2 := rfl
  rw [sLocalTraceCharacter_apply]
  simp only [Circle.coe_mul, map_prod, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  unfold PoissonS.tracePhase
  rw [← hx, ← hy, harch]
  change _ = Circle.coeHom (∏ w : InfinitePlace F, archTraceCharacter w (u.1 w * v.1 w)) *
    Circle.coeHom (∏ w : S, localFiniteCharacter F w.val (u.2 w * v.2 w))
  rw [map_prod, map_prod]
  rfl

variable {F}

private theorem recombination_fieldMul_coordinates (T : Finset (HeightOneSpectrum (𝓞 F)))
    (b : F) (x : PoissonS.Space F T) :
    (PoissonS.localProductToSpace F T
      (sLocalDiagonal F T b * (PoissonS.localProductToSpace F T).symm x)).1 =
      PoissonArch.fieldMul F b x.1 := by
  apply (NumberField.mixedEmbedding.euclidean.toMixed F).injective
  rw [PoissonArch.fieldMul, ContinuousLinearEquiv.apply_symm_apply]
  change NumberField.mixedEmbedding.euclidean.toMixed F
    (PoissonArch.infiniteAdeleToSpace F (algebraMap F (InfiniteAdeleRing F) b *
      (PoissonArch.infiniteAdeleToSpace F).symm x.1)) = _
  rw [PoissonArch.infiniteAdeleToSpace_coordinates, map_mul,
    ← NumberField.InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  have hx := PoissonArch.infiniteAdeleToSpace_coordinates F
    ((PoissonArch.infiniteAdeleToSpace F).symm x.1)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hx
  rw [← hx]

local instance recombinationCompletionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance recombinationCompletionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private theorem recombination_fourier_tensor (A : SArithmeticData F)
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hHaar : ∀ v, A.finiteTraceHaar v = localNormalizedHaar F v)
    (hCharacter : ∀ v, ResidueTrace.localTraceCharacter v = localFiniteCharacter F v)
    (fArch : PoissonArch.Space F → ℂ)
    (φ : (v : T) → v.val.adicCompletion F → ℂ) :
    fourier F T (fun z => fArch z.1 * ∏ v : T, φ v (z.2 v)) =
      fun y => PoissonArch.traceFourier F fArch y.1 *
        ∏ v : T, A.finiteTraceFourier v.val (φ v) (y.2 v) := by
  haveI : MeasureTheory.SFinite (PoissonArch.traceMeasure F) := by
    unfold PoissonArch.traceMeasure
    infer_instance
  funext y
  unfold fourier PoissonS.fourierIntegral PoissonS.productMeasure
  have hfun : (fun x : PoissonS.Space F T =>
      (fArch x.1 * ∏ v : T, φ v (x.2 v)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
        ∏ v : T, (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ)) =
      fun x => (fArch x.1 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (PoissonArch.tracePairing F x.1 y.1 : ℂ))) *
        ∏ v : T, φ v (x.2 v) * (localFiniteCharacter F v.val (-x.2 v * y.2 v) : ℂ) := by
    funext x
    rw [Finset.prod_mul_distrib]
    ring
  rw [hfun]
  have hi := MeasureTheory.integral_prod_mul
    (μ := PoissonArch.traceMeasure F)
    (ν := MeasureTheory.Measure.pi (fun v : T => localNormalizedHaar F v.val))
    (fun z => fArch z * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (PoissonArch.tracePairing F z y.1 : ℂ)))
    (fun z : PoissonFinite.Space F T => ∏ v : T,
      φ v (z v) * (localFiniteCharacter F v.val (-z v * y.2 v) : ℂ))
  have hj := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun v : T => localNormalizedHaar F v.val)
    (fun (v : T) z => φ v z * (localFiniteCharacter F v.val (-z * y.2 v) : ℂ))
  exact hi.trans (congrArg (fun c => PoissonArch.traceFourier F fArch y.1 * c)
    (by simpa only [SArithmeticData.finiteTraceFourier, hHaar, hCharacter] using hj))

private theorem recombination_chirp_tensor (A : SArithmeticData F)
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hCharacter : ∀ v, ResidueTrace.localTraceCharacter v = localFiniteCharacter F v)
    (b : F) (fArch : PoissonArch.Space F → ℂ)
    (φ : (v : T) → v.val.adicCompletion F → ℂ) :
    chirp F T b (fun z => fArch z.1 * ∏ v : T, φ v (z.2 v)) =
      fun z => archChirp F b fArch z.1 * ∏ v : T,
        A.finiteQuadraticMultiplier v.val (algebraMap F (v.val.adicCompletion F) b)
          (φ v) (z.2 v) := by
  funext x
  have hphase := recombination_phase_eq_traceCharacter F T
    (PoissonS.localProductToSpace F T
      (sLocalDiagonal F T b * (PoissonS.localProductToSpace F T).symm x)) x
  rw [AddEquiv.symm_apply_apply] at hphase
  have heq : (sLocalDiagonal F T b * (PoissonS.localProductToSpace F T).symm x) *
      (PoissonS.localProductToSpace F T).symm x =
      sLocalDiagonal F T b * ((PoissonS.localProductToSpace F T).symm x) ^ 2 := by ring
  rw [heq] at hphase
  unfold chirp
  rw [← hphase]
  simp only [PoissonS.tracePhase, recombination_fieldMul_coordinates, archChirp,
    SArithmeticData.finiteQuadraticMultiplier, hCharacter, Finset.prod_mul_distrib]
  have hfin (v : T) :
      (PoissonS.localProductToSpace F T
        (sLocalDiagonal F T b * (PoissonS.localProductToSpace F T).symm x)).2 v * x.2 v =
      algebraMap F (v.val.adicCompletion F) b * (x.2 v) ^ 2 := by
    change (algebraMap F (v.val.adicCompletion F) b * x.2 v) * x.2 v = _
    ring
  simp_rw [hfin]
  ring

private theorem recombination_dilation_tensor (A : SArithmeticData F)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (c : F)
    (fArch : PoissonArch.Space F → ℂ)
    (φ : (v : T) → v.val.adicCompletion F → ℂ) :
    dilation F T c (fun z => fArch z.1 * ∏ v : T, φ v (z.2 v)) =
      fun z => archDilation F c fArch z.1 * ∏ v : T,
        A.finiteDilation v.val (algebraMap F (v.val.adicCompletion F) c) (φ v) (z.2 v) := by
  funext x
  simp only [dilation, recombination_fieldMul_coordinates, archDilation,
    SArithmeticData.finiteDilation]
  rfl

theorem quadratic_operator_on_tensor (A : SArithmeticData F)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (a : Fˣ)
    (fArch : SchwartzMap (PoissonArch.Space F) ℂ)
    (φ : (v : T) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v))
    (hHaar : ∀ v : HeightOneSpectrum (𝓞 F),
      A.finiteTraceHaar v = localNormalizedHaar F v)
    (hCharacter : ∀ v : HeightOneSpectrum (𝓞 F),
      ResidueTrace.localTraceCharacter v = localFiniteCharacter F v)
    (harch : PoissonArch.traceFourier F
        (archChirp F (a : F) (PoissonArch.traceFourier F fArch)) =
      fun y => ((Real.sqrt (∏ w : InfinitePlace F,
          w (2 * (a : F)) ^ w.mult))⁻¹ : ℂ) *
        archChirp F (-1 / (4 * (a : F)))
          (archDilation F (1 / (2 * (a : F)))
            (PoissonArch.traceFourier F
              (archChirp F (-1 / (4 * (a : F))) fArch))) y)
    (hfinite : let aLocal : (v : T) → (v.val.adicCompletion F)ˣ := fun v =>
        Units.map (algebraMap F (v.val.adicCompletion F)).toMonoidHom a
      ∀ y : PoissonFinite.Space F T,
      (∏ v : T, A.finiteTraceFourier v.val
        (A.finiteQuadraticMultiplier v.val (aLocal v : v.val.adicCompletion F)
          (A.finiteTraceFourier v.val (φ v))) (y v)) =
        (∏ v : T, A.finiteGamma v.val (aLocal v)) *
          ((Real.sqrt (∏ v : T,
            ‖(2 : v.val.adicCompletion F) * (aLocal v : v.val.adicCompletion F)‖))⁻¹ : ℂ) *
          (∏ v : T, A.finiteQuadraticMultiplier v.val
            (-1 / (4 * (aLocal v : v.val.adicCompletion F)))
            (A.finiteDilation v.val (1 / (2 * (aLocal v : v.val.adicCompletion F)))
              (A.finiteTraceFourier v.val
                (A.finiteQuadraticMultiplier v.val
                  (-1 / (4 * (aLocal v : v.val.adicCompletion F))) (φ v)))) (y v)))
    (hmodule : ((Real.sqrt (PoissonS.productModule F T (2 * (a : F))))⁻¹ : ℂ) =
        ((Real.sqrt (∏ w : InfinitePlace F, w (2 * (a : F)) ^ w.mult))⁻¹ : ℂ) *
          ∏ v : T, ((Real.sqrt
            ‖algebraMap F (v.val.adicCompletion F) (2 * (a : F))‖)⁻¹ : ℂ)) :
    fourier F T (chirp F T (a : F)
        (fourier F T (PoissonS.tensorFunction F T fArch φ))) =
      fun y =>
        ((∏ v ∈ T, A.finiteGamma v
          (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)) *
          ((Real.sqrt (PoissonS.productModule F T (2 * (a : F))))⁻¹ : ℂ)) *
        chirp F T (-1 / (4 * (a : F)))
          (dilation F T (1 / (2 * (a : F)))
            (fourier F T (chirp F T (-1 / (4 * (a : F)))
              (PoissonS.tensorFunction F T fArch φ)))) y := by
  unfold PoissonS.tensorFunction
  rw [recombination_fourier_tensor A T hHaar hCharacter,
    recombination_chirp_tensor A T hCharacter,
    recombination_fourier_tensor A T hHaar hCharacter,
    recombination_chirp_tensor A T hCharacter,
    recombination_fourier_tensor A T hHaar hCharacter,
    recombination_dilation_tensor A T,
    recombination_chirp_tensor A T hCharacter]
  funext y
  rw [harch]
  have hf := hfinite y.2
  dsimp only at hf
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at hf
  simp only [map_div₀, map_neg, map_one, map_mul, map_ofNat] at *
  rw [hf, hmodule]
  have hg : (∏ v ∈ T, A.finiteGamma v
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)) =
      ∏ v : T, A.finiteGamma v.val
        (Units.map (algebraMap F (v.val.adicCompletion F)).toMonoidHom a) := by
    exact (Finset.prod_attach T _).symm
  rw [hg]
  rw [Real.sqrt_prod Finset.univ (fun v _ => norm_nonneg _)]
  simp only [Complex.ofReal_prod, Finset.prod_inv_distrib,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  ac_rfl

end DedekindZetaZeroFree.QuadraticRawProduct.TensorKernelSteps

end

end

section

noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.QuadraticRawProduct

variable {F : Type} [Field F] [NumberField F]

theorem tensor_finiteTraceHaar_eq (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) :
    A.finiteTraceHaar v = localNormalizedHaar F v := by
  apply FiniteOscillatoryStabilization.finiteTraceHaar_eq_localNormalizedHaar_of_integerVolume
  rw [PoissonS.integerVolume,
    FiniteOscillatoryStabilization.globalDifferentExponent_eq_localDifferentExponent F v,
    zpow_natCast, localHalfDifferentFactor_eq_inv_sqrt F v,
    localDifferentNorm, Nat.cast_pow, one_div]

private theorem tensor_primeBelow_eq_adapter (v : HeightOneSpectrum (𝓞 F)) :
    ResidueTrace.rationalPrimeBelow v = PlaceTraceAdapter.prime F v := by
  apply Subtype.ext
  change ringChar (𝓞 F ⧸ v.asIdeal) = _
  apply CharP.ringChar_of_prime_eq_zero (PlaceTraceAdapter.prime F v).2
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have h : ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ) ∈
      (PlaceTraceAdapter.rationalPlace F v).asIdeal := by
    have hgen := Rat.HeightOneSpectrum.natGenerator_dvd_iff
      (PlaceTraceAdapter.rationalPlace F v) (n := (PlaceTraceAdapter.prime F v).1)
    have hh := hgen.mp (dvd_refl _)
    rw [Ideal.mem_map_iff_of_surjective _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).surjective] at hh
    obtain ⟨x, hx, he⟩ := hh
    have he' : x = ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ) :=
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective (by simpa using he)
    exact he' ▸ hx
  have h' : (algebraMap (𝓞 ℚ) (𝓞 F) ((PlaceTraceAdapter.prime F v).1 : 𝓞 ℚ)) ∈ v.asIdeal := h
  simpa using h'

theorem tensor_finiteCharacter_eq (v : HeightOneSpectrum (𝓞 F)) :
    ResidueTrace.localTraceCharacter v = localFiniteCharacter F v := by
  letI (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
  have hp := tensor_primeBelow_eq_adapter v
  have hgeneral (p : Nat.Primes) (m : ℚ_[p] →+* v.adicCompletion F)
      (hmc : Continuous m)
      (hmq : ∀ q : ℚ, m (q : ℚ_[p]) =
        algebraMap F (v.adicCompletion F) (algebraMap ℚ F q))
      (hp : p = PlaceTraceAdapter.prime F v) :
      (letI := m.toAlgebra
       (rationalPadicCharacter p).compAddMonoidHom
        (Algebra.trace ℚ_[p] (v.adicCompletion F)).toAddMonoidHom) = localFiniteCharacter F v := by
    subst p
    have hmap : m = PlaceTraceAdapter.padicMap F v := by
      apply DFunLike.coe_injective
      apply (Padic.denseRange_ratCast (PlaceTraceAdapter.prime F v)).equalizer hmc
      · letI : Algebra ℚ ((PlaceTraceAdapter.rationalPlace F v).adicCompletion ℚ) :=
          HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
        exact (finitePlaceAdicCompletionMap_continuous ℚ F _ _).comp
          (Rat.HeightOneSpectrum.adicCompletion.padicEquiv (PlaceTraceAdapter.rationalPlace F v)).symm.continuous
      · funext q
        exact (hmq q).trans (by simp [PlaceTraceAdapter.padicMap, map_ratCast])
    subst m
    rfl
  exact hgeneral _ _ (ResidueTrace.baseEmbedding_spec v).1
    (ResidueTrace.baseEmbedding_spec v).2 hp

theorem tensor_finite_quadratic_operator (A : SArithmeticData F)
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (a : (v : T) → (v.val.adicCompletion F)ˣ)
    (φ : (v : T) → v.val.adicCompletion F → ℂ)
    (hφ : ∀ v, IsLocallyConstant (φ v) ∧ HasCompactSupport (φ v))
    (y : PoissonFinite.Space F T) :
    (∏ v : T, A.finiteTraceFourier v.val
      (A.finiteQuadraticMultiplier v.val (a v : v.val.adicCompletion F)
        (A.finiteTraceFourier v.val (φ v))) (y v)) =
      (∏ v : T, A.finiteGamma v.val (a v)) *
        ((Real.sqrt (∏ v : T,
          ‖(2 : v.val.adicCompletion F) * (a v : v.val.adicCompletion F)‖))⁻¹ : ℂ) *
        (∏ v : T, A.finiteQuadraticMultiplier v.val
          (-1 / (4 * (a v : v.val.adicCompletion F)))
          (A.finiteDilation v.val (1 / (2 * (a v : v.val.adicCompletion F)))
            (A.finiteTraceFourier v.val
              (A.finiteQuadraticMultiplier v.val
                (-1 / (4 * (a v : v.val.adicCompletion F))) (φ v)))) (y v)) := by
  have hlocal (v : T) := congrFun
    (A.finiteTraceFourier_quadratic_operator v.val (a v) (φ v) (hφ v)) (y v)
  simp_rw [hlocal, Finset.prod_mul_distrib]
  congr 1
  rw [Real.sqrt_prod Finset.univ (fun v _ => norm_nonneg _)]
  simp only [Complex.ofReal_prod, Complex.ofReal_inv, Finset.prod_inv_distrib]

theorem quadratic_module_factorization
    (T : Finset (HeightOneSpectrum (𝓞 F))) (b : F) :
    ((Real.sqrt (PoissonS.productModule F T b))⁻¹ : ℂ) =
      ((Real.sqrt (∏ w : InfinitePlace F, w b ^ w.mult))⁻¹ : ℂ) *
        ∏ v : T, ((Real.sqrt ‖algebraMap F (v.val.adicCompletion F) b‖)⁻¹ : ℂ) := by
  have hfinite : (∏ v ∈ T, FinitePlace.mk v b) =
      ∏ v : T, ‖algebraMap F (v.val.adicCompletion F) b‖ := by
    rw [← Finset.prod_attach]
    apply Finset.prod_congr rfl
    intro v _
    rfl
  unfold PoissonS.productModule
  rw [hfinite, Real.sqrt_mul (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w b) _)]
  rw [Complex.ofReal_mul, mul_inv_rev, mul_comm]
  congr 1
  rw [Real.sqrt_prod _ (fun v _ => norm_nonneg _), Finset.prod_inv_distrib,
    ← Complex.ofReal_prod]

theorem tensor_quadratic_operator (A : SArithmeticData F)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (a : Fˣ)
    (f : PoissonS.Space F T → ℂ) (hf : f ∈ testSpace F T) :
    fourier F T (chirp F T (a : F) (fourier F T f)) =
      fun y =>
        ((∏ v ∈ T, A.finiteGamma v
          (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)) *
          ((Real.sqrt (PoissonS.productModule F T (2 * (a : F))))⁻¹ : ℂ)) *
        chirp F T (-1 / (4 * (a : F)))
          (dilation F T (1 / (2 * (a : F)))
            (fourier F T (chirp F T (-1 / (4 * (a : F))) f))) y := by
  let k : ℂ := (∏ v ∈ T, A.finiteGamma v
    (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)) *
    ((Real.sqrt (PoissonS.productModule F T (2 * (a : F))))⁻¹ : ℂ)
  obtain ⟨L, R, hL, hR⟩ := TensorKernelSteps.quadratic_compositions_linear A T
    (a : F) (-1 / (4 * (a : F))) (1 / (2 * (a : F))) k
  have heq : ∀ g (hg : g ∈ testSpace F T), L ⟨g, hg⟩ = R ⟨g, hg⟩ := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨fArch, φ, hl, hs, rfl⟩ := hg
      rw [hL, hR]
      exact TensorKernelSteps.quadratic_operator_on_tensor A T a fArch φ hl hs
        (tensor_finiteTraceHaar_eq A) tensor_finiteCharacter_eq
        (TensorKernelSteps.archimedean_quadratic_operator A a fArch)
        (fun y => tensor_finite_quadratic_operator A T
          (fun v => Units.map (algebraMap F (v.val.adicCompletion F)).toMonoidHom a)
          φ (fun v => ⟨hl v, hs v⟩) y)
        (quadratic_module_factorization T (2 * (a : F)))
    | zero =>
      change L 0 = R 0
      simp only [map_zero]
    | add g h hg hh ihg ihh =>
      change L (⟨g, hg⟩ + ⟨h, hh⟩) = R (⟨g, hg⟩ + ⟨h, hh⟩)
      rw [map_add, map_add, ihg, ihh]
    | smul c g hg ih =>
      change L (c • ⟨g, hg⟩) = R (c • ⟨g, hg⟩)
      rw [map_smul, map_smul, ih]
  exact (hL ⟨f, hf⟩).symm.trans ((heq f hf).trans (hR ⟨f, hf⟩))

end DedekindZetaZeroFree.QuadraticRawProduct

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.OddLocalEvaluationAndHilbertDefect
section







section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory
noncomputable section
namespace DedekindZetaZeroFree.OddEvaluation
variable {F : Type} [Field F] [NumberField F]
private theorem unit_norm (v : HeightOneSpectrum (𝓞 F)) (u : (v.adicCompletionIntegers F)ˣ) :
    ‖(localUnit v u : v.adicCompletion F)‖ = 1 := by
  have h1 := norm_le_one_of_mem_adicCompletionIntegers v u.val.property
  have h2 := norm_le_one_of_mem_adicCompletionIntegers v (u⁻¹).val.property
  change ‖(localUnit v u : v.adicCompletion F)‖ ≤ 1 at h1
  change ‖(localUnit v (u⁻¹) : v.adicCompletion F)‖ ≤ 1 at h2
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h2
  exact le_antisymm h1 ((inv_le_one₀ (norm_pos_iff.mpr (localUnit v u).ne_zero)).mp h2)
private theorem two_norm (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (Residue v) ≠ 2) :
    ‖(2 : v.adicCompletion F)‖ = 1 := by
  have hu : IsUnit (2 : v.adicCompletionIntegers F) := by
    by_contra h
    have hm : (2 : v.adicCompletionIntegers F) ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalRing.mem_maximalIdeal _).mpr h
    have hz : IsLocalRing.residue (v.adicCompletionIntegers F) 2 = 0 :=
      (IsLocalRing.residue_eq_zero_iff 2).mpr hm
    have hz' : (2 : Residue v) = 0 := by
      rw [← map_ofNat (IsLocalRing.residue (v.adicCompletionIntegers F)) 2]
      exact hz
    exact Ring.two_ne_zero hodd hz'
  obtain ⟨u, hu⟩ := hu
  have he : (localUnit v u : v.adicCompletion F) = 2 := by
    exact congrArg Subtype.val hu
  rw [← he]
  exact unit_norm v u
private theorem scaled_annihilator (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) (z : v.adicCompletion F) :
    (∀ h : v.adicCompletionIntegers F,
      ResidueTrace.localTraceCharacter v ((uniformizer v π hπ ^ c : (v.adicCompletion F)ˣ) * z * (h : v.adicCompletion F)) = 1) ↔
      z ∈ v.adicCompletionIntegers F := by
  constructor
  · intro hz
    by_contra hzo
    have hn : 1 < ‖z‖ := lt_of_not_ge (fun h => hzo (mem_adicCompletionIntegers_of_norm_le_one v h))
    have hzne : z ≠ 0 := by intro h; simp [h] at hn; linarith
    let zi : v.adicCompletionIntegers F := ⟨z⁻¹, mem_adicCompletionIntegers_of_norm_le_one v (by
      rw [norm_inv]; exact (inv_le_one₀ (by positivity)).mpr hn.le)⟩
    have hzi : ¬ IsUnit zi := by
      rintro ⟨u, hu⟩
      have huN := unit_norm v u
      have he : (localUnit v u : v.adicCompletion F) = z⁻¹ := congrArg Subtype.val hu
      rw [he, norm_inv] at huN
      have hn' : ‖z‖ = 1 := by exact (inv_eq_one.mp huN)
      linarith
    have hmem : zi ∈ IsLocalRing.maximalIdeal _ := (IsLocalRing.mem_maximalIdeal _).mpr hzi
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
      Ideal.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have ht' : (π : v.adicCompletion F) * (t : v.adicCompletion F) = z⁻¹ :=
      (congrArg Subtype.val ht).symm
    obtain ⟨w, hw⟩ := hc.2
    have hh := hz (t*w)
    apply hw
    have hp : (π : v.adicCompletion F) ≠ 0 := (uniformizer v π hπ).ne_zero
    have he : ((uniformizer v π hπ ^ c : (v.adicCompletion F)ˣ) : v.adicCompletion F) * z * ↑(t*w) =
        ((uniformizer v π hπ ^ (c-1) : (v.adicCompletion F)ˣ) : v.adicCompletion F) * ↑w := by
      simp only [Units.val_zpow_eq_zpow_val]
      have htw : ((t*w : v.adicCompletionIntegers F) : v.adicCompletion F) = (t : v.adicCompletion F) * (w : v.adicCompletion F) := rfl
      rw [htw]
      change (π : v.adicCompletion F) ^ c * z * ((t : v.adicCompletion F) * ↑w) = (π : v.adicCompletion F) ^ (c-1) * ↑w
      rw [zpow_sub₀ hp, zpow_one]
      have hzt : z * (t : v.adicCompletion F) = (π : v.adicCompletion F)⁻¹ := by
        apply (mul_left_cancel₀ hp)
        calc
          ↑π * (z * ↑t) = z * (↑π * ↑t) := by ring
          _ = 1 := by rw [ht', mul_inv_cancel₀ hzne]
          _ = ↑π * (↑π)⁻¹ := (mul_inv_cancel₀ hp).symm
      rw [mul_assoc, ← mul_assoc z, hzt]
      simp [div_eq_mul_inv, mul_assoc]
    rwa [he] at hh
  · intro hz h
    simpa only [mul_assoc] using hc.1 ⟨z * (h : v.adicCompletion F), (v.adicCompletionIntegers F).mul_mem _ _ hz h.property⟩
open SArithmeticData in

theorem gamma_conductor_class (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (Residue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) (u : (v.adicCompletionIntegers F)ˣ) :
    A.finiteGamma v (localUnit v u * uniformizer v π hπ ^ c) = 1 := by
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  letI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  let O := (v.adicCompletionIntegers F).toSubring.toAddSubgroup
  let a := localUnit v u * uniformizer v π hπ ^ c
  have htwo := two_norm v hodd
  have hu := unit_norm v u
  have hq : ∀ h ∈ O, ResidueTrace.localTraceCharacter v ((a : v.adicCompletion F) * h ^ 2) = 1 := by
    intro h hh
    have hm : (localUnit v u : v.adicCompletion F) * h^2 ∈ v.adicCompletionIntegers F :=
      (v.adicCompletionIntegers F).mul_mem _ _ u.val.property ((v.adicCompletionIntegers F).pow_mem hh 2)
    convert hc.1 ⟨_, hm⟩ using 1
    change ResidueTrace.localTraceCharacter v ((↑(localUnit v u) * ↑(uniformizer v π hπ ^ c)) * h ^ 2) = _
    congr 1
    ring
  have hL : finiteStationarySubgroup v a O = O := by
    ext z
    change (∀ h ∈ O, ResidueTrace.localTraceCharacter v (h * (2 * (a : v.adicCompletion F) * z)) = 1) ↔ z ∈ O
    have he : (∀ h ∈ O, ResidueTrace.localTraceCharacter v (h * (2 * (a : v.adicCompletion F) * z)) = 1) ↔
        2 * (localUnit v u : v.adicCompletion F) * z ∈ v.adicCompletionIntegers F := by
      rw [← scaled_annihilator v π hπ c hc (2 * (localUnit v u : v.adicCompletion F) * z)]
      constructor
      · intro H h
        convert H h h.property using 1
        change ResidueTrace.localTraceCharacter v (↑(uniformizer v π hπ ^ c) * (2 * ↑(localUnit v u) * z) * ↑h) =
          ResidueTrace.localTraceCharacter v (↑h * (2 * (↑(localUnit v u) * ↑(uniformizer v π hπ ^ c)) * z))
        congr 1
        ring
      · intro H h hh
        convert H ⟨h, hh⟩ using 1
        change ResidueTrace.localTraceCharacter v (h * (2 * (↑(localUnit v u) * ↑(uniformizer v π hπ ^ c)) * z)) =
          ResidueTrace.localTraceCharacter v (↑(uniformizer v π hπ ^ c) * (2 * ↑(localUnit v u) * z) * h)
        congr 1
        ring
    rw [he]
    constructor
    · intro hz
      apply mem_adicCompletionIntegers_of_norm_le_one v
      simpa only [norm_mul, htwo, hu, one_mul] using norm_le_one_of_mem_adicCompletionIntegers v hz
    · intro hz
      apply mem_adicCompletionIntegers_of_norm_le_one v
      simpa only [norm_mul, htwo, hu, one_mul] using norm_le_one_of_mem_adicCompletionIntegers v hz
  have hH : FiniteQuadraticAdmissible v a O := by
    refine ⟨⟨1, ?_⟩, hq, ?_⟩
    · ext x
      simp [AddSubgroup.mem_map, O]
    · rw [hL]
  have hQ : Subsingleton (finiteStationaryQuotient v a O) := by
    apply QuotientAddGroup.subsingleton_iff.mpr
    ext x
    simp only [AddSubgroup.mem_comap, AddSubgroup.mem_top, iff_true]
    exact (show finiteStationarySubgroup v a O ≤ O from le_of_eq hL) x.property
  letI := hQ
  have hp : finiteStationaryPhase v a O 0 = 1 := by
    have he := finiteStationaryPhase_mk v a O hH 0
    have hzero : (QuotientAddGroup.mk' (O.comap (finiteStationarySubgroup v a O).subtype)) 0 = (0 : finiteStationaryQuotient v a O) := Subsingleton.elim _ _
    rw [hzero] at he
    simpa using he
  have hG : A.finiteStationaryGauss v a O =
      (((A.finiteTraceHaar v) (O : Set (v.adicCompletion F))).toReal : ℂ) := by
    unfold finiteStationaryGauss
    rw [finsum_eq_single _ 0 (fun x hx => False.elim (hx (Subsingleton.elim _ _))), hp]
    simp
  have hv := A.finiteOscillatoryValue_eq_gauss v a O hH
  rw [hG, finiteOscillatoryValue] at hv
  have hs : (Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖ : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply (Real.sqrt_pos.mpr (norm_pos_iff.mpr _)).ne'
    exact mul_ne_zero (by exact_mod_cast (show (2 : F) ≠ 0 from two_ne_zero)) a.ne_zero
  have he := (div_eq_iff hs).mp hv
  have hn := A.norm_finiteGamma v a
  rw [he, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  rw [he, ← Complex.ofReal_mul, hn]
  rfl
end DedekindZetaZeroFree.OddEvaluation

end

end

section
noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.OddEvaluation
variable {F : Type} [Field F] [NumberField F]
private theorem square_sum_eq_gauss {k : Type*} [Field k] [Fintype k]
    (hodd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) :
    (∑ x : k, ψ (x^2)) = gaussSum ((quadraticChar k).ringHomComp (Int.castRingHom ℂ)) ψ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun x : k => x^2) (fun x => ψ (x^2))]
  have count (y : k) : (Finset.univ.filter (fun x : k => x^2 = y)).card =
      (quadraticChar k y : ℂ) + 1 := by
    exact_mod_cast (by simpa only [Set.toFinset_setOf] using quadraticChar_card_sqrts hodd y)
  have inner (y : k) :
      (∑ x ∈ Finset.univ with x^2 = y, ψ (x^2)) =
        ((quadraticChar k y : ℂ) + 1) * ψ y := by
    trans (∑ _x ∈ Finset.univ with _x^2 = y, ψ y)
    · apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    · rw [Finset.sum_const, nsmul_eq_mul, count]
  simp_rw [inner, add_mul, one_mul]
  rw [Finset.sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hψ, add_zero]
  rfl

 private theorem square_sum_unit_dependence {k : Type*} [Field k] [Fintype k]
    (hodd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (u : kˣ) :
    (∑ x : k, ψ ((u : k) * x^2)) =
      (quadraticChar k (u : k) : ℂ) * ∑ x : k, ψ (x^2) := by
  let χ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
  have hshift : ψ.mulShift (u : k) ≠ 1 := by
    intro he
    apply hψ
    ext x
    have hx := congrArg (fun f : AddChar k ℂ => f ((u⁻¹ : kˣ) * x)) he
    simpa [AddChar.mulShift_apply, mul_assoc] using hx
  have hs := gaussSum_mulShift χ ψ u
  have hχ : χ (u : k) * χ (u : k) = 1 := by
    change (quadraticChar k (u : k) : ℂ) * (quadraticChar k (u : k) : ℂ) = 1
    exact_mod_cast (by simpa only [pow_two] using quadraticChar_sq_one u.ne_zero)
  have he : gaussSum χ (ψ.mulShift (u : k)) = χ (u : k) * gaussSum χ ψ := by
    rw [← hs, ← mul_assoc, hχ, one_mul]
  rw [← square_sum_eq_gauss hodd ψ hψ] at he
  simpa [χ, AddChar.mulShift_apply] using (square_sum_eq_gauss hodd (ψ.mulShift (u : k)) hshift).trans he

 private theorem positive_normalization_from_norm {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r)
    (z : ℂ) (hz : ‖z‖ = Real.sqrt q) (hphase : ‖(r : ℂ) * z‖ = 1) :
    r = (Real.sqrt q)⁻¹ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hz] at hphase
  simpa only [one_div] using (eq_div_iff (Real.sqrt_pos.mpr hq).ne').mpr hphase

 private theorem square_sum_norm {k : Type*} [Field k] [Fintype k]
    (hodd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) :
    ‖∑ x : k, ψ (x^2)‖ = Real.sqrt (Fintype.card k) := by
  let χ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
      (quadraticChar_ne_one hodd)
  have hs := gaussSum_sq hχ ((quadraticChar_isQuadratic _).comp _) (AddChar.IsPrimitive.of_ne_one hψ)
  have hneg : ‖χ (-1)‖ = 1 := by
    have hh : χ (-1) ^ 2 = 1 := by
      change (quadraticChar k (-1) : ℂ) ^ 2 = 1
      exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1:k) ≠ 0))
    have hn := congrArg norm hh
    simp only [norm_pow, norm_one] at hn
    nlinarith [norm_nonneg (χ (-1))]
  rw [← square_sum_eq_gauss hodd ψ hψ] at hs
  have hn := congrArg norm hs
  simp only [norm_pow, norm_mul, hneg, one_mul, Complex.norm_natCast] at hn
  have hq : 0 ≤ (Fintype.card k : ℝ) := by positivity
  have hsqrt := Real.sq_sqrt hq
  nlinarith [norm_nonneg (∑ x : k, ψ (x^2)), Real.sqrt_nonneg (Fintype.card k)]

 abbrev psi0 (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ) :=
  (ResidueTrace.localTraceCharacter v).compAddMonoidHom
    (AddMonoidHom.mulLeft (((uniformizer v π hπ)^c : (v.adicCompletion F)ˣ) : v.adicCompletion F))
private theorem theta_on_lift (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) (x : v.adicCompletionIntegers F) :
    theta v π hπ c (IsLocalRing.residue _ x) =
      psi0 v π hπ c ((x : v.adicCompletion F) / (π : v.adicCompletion F)) := by
  set y : v.adicCompletionIntegers F := Classical.choose
    (IsLocalRing.residue_surjective (IsLocalRing.residue _ x)) with hy
  have hres : IsLocalRing.residue (v.adicCompletionIntegers F) y =
      IsLocalRing.residue (v.adicCompletionIntegers F) x := by
    rw [hy]
    exact Classical.choose_spec (IsLocalRing.residue_surjective (IsLocalRing.residue _ x))
  have hmem : y - x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    rw [map_sub, hres, sub_self]
  have hspan : IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ hmem)
  have hpi : (π : v.adicCompletion F) ≠ 0 := by
    intro h
    exact hπ.ne_zero (Subtype.ext h)
  have hK : (z : v.adicCompletion F) * (π : v.adicCompletion F) =
      (y : v.adicCompletion F) - (x : v.adicCompletion F) := by
    have h := congrArg (fun w : v.adicCompletionIntegers F => (w : v.adicCompletion F)) hz
    push_cast at h
    exact h
  have hdiv : (y : v.adicCompletion F) / (π : v.adicCompletion F) =
      (x : v.adicCompletion F) / (π : v.adicCompletion F) +
        (z : v.adicCompletion F) := by
    rw [div_eq_iff hpi, add_mul, div_mul_cancel₀ _ hpi, hK]
    ring
  change psi0 v π hπ c ((y : v.adicCompletion F) / (π : v.adicCompletion F)) = _
  rw [hdiv, AddChar.map_add_eq_mul, show psi0 v π hπ c (z : v.adicCompletion F) = 1 from hc.1 z, mul_one]

private theorem theta_additive_nontrivial (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) :
    theta v π hπ c 0 = 1 ∧
      (∀ x y, theta v π hπ c (x+y) = theta v π hπ c x * theta v π hπ c y) ∧
      ∃ x, theta v π hπ c x ≠ 1 := by
  let r := IsLocalRing.residue (v.adicCompletionIntegers F)
  let lift (x : Residue v) : v.adicCompletionIntegers F := Classical.choose
    (IsLocalRing.residue_surjective x)
  have hlift (x : Residue v) : r (lift x) = x := Classical.choose_spec
    (IsLocalRing.residue_surjective x)
  have key : ∀ a : v.adicCompletionIntegers F,
      psi0 v π hπ c ((a : v.adicCompletion F) / (π : v.adicCompletion F)) =
        theta v π hπ c (r a) := fun a => (theta_on_lift v π hπ c hc a).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_zero r, ← key 0]
    simp
  · intro x y
    rw [← hlift x, ← hlift y, ← map_add, ← key, Subring.coe_add, add_div, AddChar.map_add_eq_mul, key, key]
  · obtain ⟨x, hx⟩ := hc.2
    refine ⟨r x, ?_⟩
    rw [← key]
    intro h
    apply hx
    change ResidueTrace.localTraceCharacter v
      ((((uniformizer v π hπ)^c : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        ((x : v.adicCompletion F) / (π : v.adicCompletion F))) = 1 at h
    have hpi : (π : v.adicCompletion F) ≠ 0 := by
      intro h; exact hπ.ne_zero (Subtype.ext h)
    have he : (((uniformizer v π hπ)^c : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        ((x : v.adicCompletion F) / (π : v.adicCompletion F)) =
        (((uniformizer v π hπ)^(c-1) : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        (x : v.adicCompletion F) := by
      simp only [Units.val_zpow_eq_zpow_val]
      change (π : v.adicCompletion F)^c * ((x : v.adicCompletion F) / (π : v.adicCompletion F)) =
        (π : v.adicCompletion F)^(c-1) * (x : v.adicCompletion F)
      rw [zpow_sub₀ hpi, zpow_one]
      ring
    rwa [he] at h
set_option maxHeartbeats 1000000 in

private theorem psi0_selfDual (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) (y : v.adicCompletion F) :
    (∀ x : v.adicCompletionIntegers F,
      psi0 v π hπ c (y * x) = 1) ↔
        y ∈ v.adicCompletionIntegers F := by
  constructor
  · intro hy
    by_contra hn
    have hy0 : y ≠ 0 := by intro h; apply hn; simp [h]
    have hi : y⁻¹ ∈ v.adicCompletionIntegers F :=
      ((v.adicCompletionIntegers F).mem_or_inv_mem y).resolve_left hn
    let yi : v.adicCompletionIntegers F := ⟨y⁻¹, hi⟩
    have hni : ¬ IsUnit yi := by
      intro hu
      obtain ⟨u, hu⟩ := hu
      have he : ((u⁻¹).val : v.adicCompletion F) = y := by
        have hm : ((u⁻¹).val : v.adicCompletion F) * y⁻¹ = 1 := by
          rw [← show (u.val : v.adicCompletion F) = y⁻¹ from congrArg Subtype.val hu]
          exact congrArg Subtype.val u.inv_val
        simpa using (eq_div_iff (inv_ne_zero hy0)).mpr hm
      exact hn (he ▸ (u⁻¹).val.property)
    have hm : yi ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) :=
      (IsLocalRing.mem_maximalIdeal yi).mpr hni
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ] at hm
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hm
    have hzK : (z : v.adicCompletion F) * (π : v.adicCompletion F) = y⁻¹ :=
      congrArg Subtype.val hz
    obtain ⟨x, hx⟩ := hc.2
    have hpi : (π : v.adicCompletion F) ≠ 0 := by
      intro h; exact hπ.ne_zero (Subtype.ext h)
    have harg : y * ((x * z : v.adicCompletionIntegers F) : v.adicCompletion F) =
        (x : v.adicCompletion F) / (π : v.adicCompletion F) := by
      apply (eq_div_iff hpi).mpr
      change y * ((x : v.adicCompletion F) * (z : v.adicCompletion F)) * _ = _
      calc
        _ = (x : v.adicCompletion F) * (y * ((z : v.adicCompletion F) * (π : v.adicCompletion F))) := by ring
        _ = (x : v.adicCompletion F) := by rw [hzK, mul_inv_cancel₀ hy0, mul_one]
    have ht := hy (x*z)
    rw [harg] at ht
    apply hx
    change ResidueTrace.localTraceCharacter v
      ((((uniformizer v π hπ)^c : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        ((x : v.adicCompletion F) / (π : v.adicCompletion F))) = 1 at ht
    have he : (((uniformizer v π hπ)^c : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        ((x : v.adicCompletion F) / (π : v.adicCompletion F)) =
        (((uniformizer v π hπ)^(c-1) : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
          (x : v.adicCompletion F) := by
      simp only [Units.val_zpow_eq_zpow_val]
      change (π : v.adicCompletion F)^c * ((x : v.adicCompletion F) / (π : v.adicCompletion F)) =
        (π : v.adicCompletion F)^(c-1) * (x : v.adicCompletion F)
      rw [zpow_sub₀ hpi, zpow_one]
      ring
    rw [he] at ht
    exact ht
  · intro hy x
    have hh := hc.1 (⟨y, hy⟩ * x)
    change psi0 v π hπ c (y * (x : v.adicCompletion F)) = 1 at hh
    exact hh

 abbrev piLattice (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) :=
  (v.adicCompletionIntegers F).toSubring.toAddSubgroup.map
    (AddMonoidHom.mulLeft (π : v.adicCompletion F))

 theorem stationary_piLattice (v : HeightOneSpectrum (𝓞 F))
    (hodd : ringChar (Residue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) (u : (v.adicCompletionIntegers F)ˣ) :
    SArithmeticData.finiteStationarySubgroup v
      (localUnit v u * uniformizer v π hπ ^ (c-1)) (piLattice v π) =
        (v.adicCompletionIntegers F).toSubring.toAddSubgroup := by
  have hpi : (π : v.adicCompletion F) ≠ 0 := by
    intro h; exact hπ.ne_zero (Subtype.ext h)
  have h2 : IsUnit (2 : v.adicCompletionIntegers F) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_ofNat]
    exact Ring.two_ne_zero hodd
  obtain ⟨d, hd⟩ := h2.mul u.isUnit
  have hdu : (d : v.adicCompletion F) = 2 * (u : v.adicCompletion F) :=
    congrArg Subtype.val hd
  have hunit (y : v.adicCompletion F) :
      (d : v.adicCompletion F) * y ∈ v.adicCompletionIntegers F ↔
        y ∈ v.adicCompletionIntegers F := by
    constructor
    · intro h
      have hh := (v.adicCompletionIntegers F).toSubring.mul_mem (x := ((d⁻¹).val : v.adicCompletion F))
        (d⁻¹).val.property h
      change y ∈ (v.adicCompletionIntegers F).toSubring
      simpa only [← mul_assoc, show ((d⁻¹).val : v.adicCompletion F) * (d : v.adicCompletion F) = 1 from
        congrArg Subtype.val d.inv_val, one_mul] using hh
    · exact (v.adicCompletionIntegers F).toSubring.mul_mem d.val.property
  ext y
  change (∀ x ∈ piLattice v π, ResidueTrace.localTraceCharacter v
      (x * (2 * ((localUnit v u * uniformizer v π hπ ^ (c-1) : (v.adicCompletion F)ˣ) : v.adicCompletion F) * y)) = 1) ↔ _
  have he (t : v.adicCompletionIntegers F) :
      ResidueTrace.localTraceCharacter v
        (((π : v.adicCompletion F) * (t : v.adicCompletion F)) *
          (2 * ((localUnit v u * uniformizer v π hπ ^ (c-1) : (v.adicCompletion F)ˣ) : v.adicCompletion F) * y)) =
      psi0 v π hπ c (((d : v.adicCompletion F) * y) * (t : v.adicCompletion F)) := by
    change ResidueTrace.localTraceCharacter v _ = ResidueTrace.localTraceCharacter v _
    congr 1
    change _ = (((uniformizer v π hπ)^c : (v.adicCompletion F)ˣ) : v.adicCompletion F) * _
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
    change (π : v.adicCompletion F) * (t : v.adicCompletion F) *
      (2 * ((u : v.adicCompletion F) * (π : v.adicCompletion F)^(c-1)) * y) =
      (π : v.adicCompletion F)^c * (((d : v.adicCompletion F) * y) * (t : v.adicCompletion F))
    rw [hdu, zpow_sub₀ hpi, zpow_one]
    field_simp
    <;> ring
  change _ ↔ y ∈ v.adicCompletionIntegers F
  rw [← hunit, ← psi0_selfDual v π hπ c hc]
  constructor
  · intro h t
    rw [← he t]
    exact h _ (AddSubgroup.mem_map.mpr ⟨t, t.property, rfl⟩)
  · intro h x hx
    obtain ⟨t, ht, rfl⟩ := AddSubgroup.mem_map.mp hx
    exact (he ⟨t, ht⟩).trans (h ⟨t, ht⟩)

set_option maxHeartbeats 1000000 in
private theorem piLattice_admissible (v : HeightOneSpectrum (𝓞 F))
    (hodd : ringChar (Residue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) (u : (v.adicCompletionIntegers F)ˣ) :
    SArithmeticData.FiniteQuadraticAdmissible v
      (localUnit v u * uniformizer v π hπ ^ (c-1)) (piLattice v π) := by
  refine ⟨⟨uniformizer v π hπ, rfl⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := AddSubgroup.mem_map.mp hx
    have hpi : (π : v.adicCompletion F) ≠ 0 := by
      intro h; exact hπ.ne_zero (Subtype.ext h)
    have he : ((localUnit v u * uniformizer v π hπ ^ (c-1) : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        ((π : v.adicCompletion F) * t)^2 =
      (((uniformizer v π hπ)^c : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        ((u : v.adicCompletion F) * (π : v.adicCompletion F) * t^2) := by
      simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
      change (u : v.adicCompletion F) * (π : v.adicCompletion F)^(c-1) * ((π : v.adicCompletion F) * t)^2 =
        (π : v.adicCompletion F)^c * ((u : v.adicCompletion F) * (π : v.adicCompletion F) * t^2)
      rw [zpow_sub₀ hpi, zpow_one]
      field_simp
      <;> ring
    change ResidueTrace.localTraceCharacter v (_ * ((π : v.adicCompletion F) * t)^2) = 1
    rw [he]
    have hh := hc.1 ((u : v.adicCompletionIntegers F) * π * (⟨t, ht⟩ : v.adicCompletionIntegers F)^2)
    convert hh using 1
  · rw [stationary_piLattice v hodd π hπ c hc u]
    rintro x hx
    obtain ⟨t, ht, rfl⟩ := AddSubgroup.mem_map.mp hx
    exact (v.adicCompletionIntegers F).toSubring.mul_mem π.property ht

 theorem piLattice_residue_kernel (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π)
    (x : v.adicCompletionIntegers F) :
    (x : v.adicCompletion F) ∈ piLattice v π ↔ IsLocalRing.residue _ x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨t, ht, he⟩ := AddSubgroup.mem_map.mp hx
    exact ⟨⟨t, ht⟩, Subtype.ext he.symm⟩
  · rintro ⟨t, ht⟩
    exact AddSubgroup.mem_map.mpr ⟨t, t.property, (congrArg Subtype.val ht).symm⟩

 noncomputable def stationary_residue_equiv (v : HeightOneSpectrum (𝓞 F))
    (hodd : ringChar (Residue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) (u : (v.adicCompletionIntegers F)ˣ) :
    SArithmeticData.finiteStationaryQuotient v
      (localUnit v u * uniformizer v π hπ ^ (c-1)) (piLattice v π) ≃+ Residue v := by
  let a := localUnit v u * uniformizer v π hπ ^ (c-1)
  let L := SArithmeticData.finiteStationarySubgroup v a (piLattice v π)
  have hL : L = (v.adicCompletionIntegers F).toSubring.toAddSubgroup :=
    stationary_piLattice v hodd π hπ c hc u
  let f : L →+ Residue v :=
    { toFun := fun x => IsLocalRing.residue _ ⟨x, (show (x : v.adicCompletion F) ∈ (v.adicCompletionIntegers F).toSubring.toAddSubgroup from hL ▸ x.property)⟩
      map_zero' := by exact map_zero (IsLocalRing.residue _)
      map_add' := by
        intro x y
        convert map_add (IsLocalRing.residue (v.adicCompletionIntegers F)) _ _ using 1
        congr 1 }
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective z
    refine ⟨⟨x, hL.symm ▸ x.property⟩, ?_⟩
    exact hx
  have hk : (piLattice v π).comap L.subtype = f.ker := by
    ext x
    change (x : v.adicCompletion F) ∈ piLattice v π ↔ f x = 0
    exact piLattice_residue_kernel v π hπ ⟨x, (show (x : v.adicCompletion F) ∈ (v.adicCompletionIntegers F).toSubring.toAddSubgroup from hL ▸ x.property)⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

private theorem stationary_residue_equiv_mk (v : HeightOneSpectrum (𝓞 F))
    (hodd : ringChar (Residue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) (u : (v.adicCompletionIntegers F)ˣ)
    (x : SArithmeticData.finiteStationarySubgroup v
      (localUnit v u * uniformizer v π hπ ^ (c-1)) (piLattice v π)) :
    stationary_residue_equiv v hodd π hπ c hc u (QuotientAddGroup.mk x) =
      IsLocalRing.residue _ ⟨x, (show (x : v.adicCompletion F) ∈
        (v.adicCompletionIntegers F).toSubring.toAddSubgroup from
          stationary_piLattice v hodd π hπ c hc u ▸ x.property)⟩ := by
  unfold stationary_residue_equiv
  rw [AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

private theorem stationary_phase_residue (v : HeightOneSpectrum (𝓞 F))
    (hodd : ringChar (Residue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) (u : (v.adicCompletionIntegers F)ˣ)
    (x : SArithmeticData.finiteStationaryQuotient v
      (localUnit v u * uniformizer v π hπ ^ (c-1)) (piLattice v π)) :
    SArithmeticData.finiteStationaryPhase v
      (localUnit v u * uniformizer v π hπ ^ (c-1)) (piLattice v π) x =
      theta v π hπ c (IsLocalRing.residue _ (u : v.adicCompletionIntegers F) *
        (stationary_residue_equiv v hodd π hπ c hc u x)^2) := by
  induction x using Quotient.inductionOn with
  | h x =>
    change SArithmeticData.finiteStationaryPhase v _ _ (QuotientAddGroup.mk' _ x) = _
    rw [SArithmeticData.finiteStationaryPhase_mk v _ _ (piLattice_admissible v hodd π hπ c hc u),
      stationary_residue_equiv_mk]
    let xi : v.adicCompletionIntegers F := ⟨x, (show (x : v.adicCompletion F) ∈
      (v.adicCompletionIntegers F).toSubring.toAddSubgroup from
        stationary_piLattice v hodd π hπ c hc u ▸ x.property)⟩
    rw [← map_pow, ← map_mul, theta_on_lift v π hπ c hc]
    change ResidueTrace.localTraceCharacter v _ = ResidueTrace.localTraceCharacter v _
    congr 1
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
    change (u : v.adicCompletion F) * (π : v.adicCompletion F)^(c-1) * (x : v.adicCompletion F)^2 =
      (π : v.adicCompletion F)^c * (((u : v.adicCompletion F) * (x : v.adicCompletion F)^2) / (π : v.adicCompletion F))
    have hpi : (π : v.adicCompletion F) ≠ 0 := by
      intro h; exact hπ.ne_zero (Subtype.ext h)
    rw [zpow_sub₀ hpi, zpow_one]
    ring

attribute [local instance] residueFintype
open MeasureTheory
set_option maxHeartbeats 1000000 in

theorem gamma_preconductor_class (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (Residue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : conductor v π hπ c) (u : (v.adicCompletionIntegers F)ˣ) :
    A.finiteGamma v (localUnit v u * uniformizer v π hπ ^ (c-1)) =
      quadratic v (IsLocalRing.residue _ (u : v.adicCompletionIntegers F)) *
        epsilon v π hπ c := by
  let a := localUnit v u * uniformizer v π hπ ^ (c-1)
  let H := piLattice v π
  letI : MeasurableSpace (v.adicCompletion F) := borel _
  letI : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
  letI : Finite (SArithmeticData.finiteStationaryQuotient v a H) :=
    SArithmeticData.finiteStationaryQuotient_finite v a H (piLattice_admissible v hodd π hπ c hc u)
  letI : Fintype (SArithmeticData.finiteStationaryQuotient v a H) := Fintype.ofFinite _
  obtain ⟨h0, hadd, z, hz⟩ := theta_additive_nontrivial v π hπ c hc
  let θ : AddChar (Residue v) Circle := ⟨theta v π hπ c, h0, hadd⟩
  let ψ : AddChar (Residue v) ℂ := Circle.coeHom.compAddChar θ
  have hψ : ψ ≠ 1 := by
    intro h
    apply hz
    apply Circle.coe_injective
    exact congrArg (fun f : AddChar (Residue v) ℂ => f z) h
  let ur : (Residue v)ˣ := Units.map (IsLocalRing.residue (v.adicCompletionIntegers F)).toMonoidHom u
  have hsum : (∑ᶠ x : SArithmeticData.finiteStationaryQuotient v a H,
      (SArithmeticData.finiteStationaryPhase v a H x : ℂ)) =
        (quadratic v (ur : Residue v)) * ∑ x : Residue v, ψ (x^2) := by
    rw [finsum_eq_sum_of_fintype]
    calc
      _ = ∑ x : Residue v, ψ ((ur : Residue v) * x^2) :=
        Fintype.sum_equiv (stationary_residue_equiv v hodd π hπ c hc u).toEquiv _ _
          (fun x => congrArg (fun t : Circle => (t : ℂ)) (stationary_phase_residue v hodd π hπ c hc u x))
      _ = _ := square_sum_unit_dependence hodd ψ hψ ur
  let r := Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖ *
    (A.finiteTraceHaar v (H : Set (v.adicCompletion F))).toReal
  have hr : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hgamma : A.finiteGamma v a = (r : ℂ) *
      ((quadratic v (ur : Residue v)) * ∑ x : Residue v, ψ (x^2)) := by
    have he := A.finiteOscillatoryValue_eq_gauss v a H (piLattice_admissible v hodd π hπ c hc u)
    unfold SArithmeticData.finiteOscillatoryValue SArithmeticData.finiteStationaryGauss at he
    rw [hsum] at he
    have hs : (Real.sqrt ‖(2 : v.adicCompletion F) * (a : v.adicCompletion F)‖ : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      apply (Real.sqrt_pos.mpr (norm_pos_iff.mpr ?_)).ne'
      exact mul_ne_zero (by exact_mod_cast (show (2:F) ≠ 0 from two_ne_zero)) a.ne_zero
    rw [div_eq_iff hs] at he
    rw [he]
    simp only [r, Complex.ofReal_mul]
    ring
  have hχnorm : ‖quadratic v (ur : Residue v)‖ = 1 := by
    have hs : (quadratic v (ur : Residue v))^2 = 1 := by
      exact_mod_cast quadraticChar_sq_one ur.ne_zero
    have hn := congrArg norm hs
    simp only [norm_pow, norm_one] at hn
    nlinarith [norm_nonneg (quadratic v (ur : Residue v))]
  have hrval : r = (Real.sqrt (Fintype.card (Residue v)))⁻¹ := by
    apply positive_normalization_from_norm (by exact_mod_cast Fintype.card_pos) hr
      ((quadratic v (ur : Residue v)) * ∑ x : Residue v, ψ (x^2))
    · rw [norm_mul, hχnorm, one_mul, square_sum_norm hodd ψ hψ]
    · rw [← hgamma, A.norm_finiteGamma]
  rw [hgamma, hrval]
  change _ = (quadratic v (ur : Residue v)) * ((∑ x : Residue v, ψ (x^2)) / _)
  simp only [Complex.ofReal_inv, div_eq_mul_inv]
  ring

end DedekindZetaZeroFree.OddEvaluation

end

end

section

noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData

variable {F : Type} [Field F] [NumberField F]

abbrev OddLocalResidue (v : HeightOneSpectrum (𝓞 F)) :=
  IsLocalRing.ResidueField (v.adicCompletionIntegers F)

theorem oddLocalResidue_finite (v : HeightOneSpectrum (𝓞 F)) :
    Finite (OddLocalResidue v) := by
  exact exteriorLocalResidue_finite v

noncomputable instance oddLocalResidueFintype (v : HeightOneSpectrum (𝓞 F)) :
    Fintype (OddLocalResidue v) := by
  letI := oddLocalResidue_finite v
  exact Fintype.ofFinite _

def oddLocalReduction (v : HeightOneSpectrum (𝓞 F)) :
    v.adicCompletionIntegers F →+* OddLocalResidue v :=
  IsLocalRing.residue _

def oddLocalResidueLift (v : HeightOneSpectrum (𝓞 F))
    (x : OddLocalResidue v) : v.adicCompletionIntegers F :=
  Classical.choose (IsLocalRing.residue_surjective x)

def oddLocalUnit (v : HeightOneSpectrum (𝓞 F)) :
    (v.adicCompletionIntegers F)ˣ →* (v.adicCompletion F)ˣ :=
  Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom

def oddUniformizerUnit (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) :
    (v.adicCompletion F)ˣ :=
  Units.mk0 (π : v.adicCompletion F) (by
    intro h
    apply hπ.ne_zero
    exact Subtype.ext h)

def OddTraceConductor (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ) : Prop :=
  (∀ x : v.adicCompletionIntegers F,
    ResidueTrace.localTraceCharacter v
      (((oddUniformizerUnit v π hπ)^c : (v.adicCompletion F)ˣ) *
        (x : v.adicCompletion F)) = 1) ∧
  ∃ x : v.adicCompletionIntegers F,
    ResidueTrace.localTraceCharacter v
      (((oddUniformizerUnit v π hπ)^(c-1) : (v.adicCompletion F)ˣ) *
        (x : v.adicCompletion F)) ≠ 1

def oddConductorZeroCharacter (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ) :
    AddChar (v.adicCompletion F) Circle :=
  (ResidueTrace.localTraceCharacter v).compAddMonoidHom
    (AddMonoidHom.mulLeft (((oddUniformizerUnit v π hπ)^c :
      (v.adicCompletion F)ˣ) : v.adicCompletion F))

def oddResidueTheta (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (x : OddLocalResidue v) : Circle :=
  oddConductorZeroCharacter v π hπ c
    ((oddLocalResidueLift v x : v.adicCompletion F) / (π : v.adicCompletion F))

def oddResidueQuadraticChar (v : HeightOneSpectrum (𝓞 F))
    (x : OddLocalResidue v) : ℂ := (quadraticChar (OddLocalResidue v) x : ℂ)

def oddResidueEpsilon (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ) : ℂ :=
  (∑ x : OddLocalResidue v, (oddResidueTheta v π hπ c (x^2) : ℂ)) /
    (Real.sqrt (Fintype.card (OddLocalResidue v)) : ℂ)

def finiteQuadraticHilbertCoefficient (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a b : (v.adicCompletion F)ˣ) : ℂ :=
  if A.actualLocalSymbol v 2 (Or.inl rfl) a b = 1 then 1 else -1

private theorem oddLocalReduction_lift (v : HeightOneSpectrum (𝓞 F))
    (x : OddLocalResidue v) :
    oddLocalReduction v (oddLocalResidueLift v x) = x :=
  Classical.choose_spec (IsLocalRing.residue_surjective x)

private theorem oddConductorZeroCharacter_integral (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : OddTraceConductor v π hπ c) (z : v.adicCompletionIntegers F) :
    oddConductorZeroCharacter v π hπ c (z : v.adicCompletion F) = 1 :=
  hc.1 z

theorem oddResidueTheta_on_lift (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : OddTraceConductor v π hπ c) (x : v.adicCompletionIntegers F) :
    oddResidueTheta v π hπ c (oddLocalReduction v x) =
      oddConductorZeroCharacter v π hπ c
        ((x : v.adicCompletion F) / (π : v.adicCompletion F)) := by
  set y : v.adicCompletionIntegers F := oddLocalResidueLift v (oddLocalReduction v x) with hy
  have hres : IsLocalRing.residue (v.adicCompletionIntegers F) y =
      IsLocalRing.residue (v.adicCompletionIntegers F) x := by
    rw [hy]
    exact Classical.choose_spec (IsLocalRing.residue_surjective (oddLocalReduction v x))
  have hmem : y - x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    rw [map_sub, hres, sub_self]
  have hspan : IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ hmem)
  have hpi : (π : v.adicCompletion F) ≠ 0 := by
    intro h
    exact hπ.ne_zero (Subtype.ext h)
  have hK : (z : v.adicCompletion F) * (π : v.adicCompletion F) =
      (y : v.adicCompletion F) - (x : v.adicCompletion F) := by
    have h := congrArg (fun w : v.adicCompletionIntegers F => (w : v.adicCompletion F)) hz
    push_cast at h
    exact h
  have hdiv : (y : v.adicCompletion F) / (π : v.adicCompletion F) =
      (x : v.adicCompletion F) / (π : v.adicCompletion F) +
        (z : v.adicCompletion F) := by
    rw [div_eq_iff hpi]
    rw [add_mul, div_mul_cancel₀ _ hpi]
    rw [hK]
    ring
  change oddConductorZeroCharacter v π hπ c
      ((y : v.adicCompletion F) / (π : v.adicCompletion F)) =
    oddConductorZeroCharacter v π hπ c
      ((x : v.adicCompletion F) / (π : v.adicCompletion F))
  rw [hdiv, AddChar.map_add_eq_mul, oddConductorZeroCharacter_integral v π hπ c hc z, mul_one]

theorem oddResidueTheta_additive_nontrivial (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : OddTraceConductor v π hπ c) :
    oddResidueTheta v π hπ c 0 = 1 ∧
    (∀ x y, oddResidueTheta v π hπ c (x+y) =
      oddResidueTheta v π hπ c x * oddResidueTheta v π hπ c y) ∧
    ∃ x, oddResidueTheta v π hπ c x ≠ 1 := by
  have key : ∀ a : v.adicCompletionIntegers F,
      oddConductorZeroCharacter v π hπ c ((a : v.adicCompletion F) / (π : v.adicCompletion F)) =
        oddResidueTheta v π hπ c (oddLocalReduction v a) :=
    fun a => (oddResidueTheta_on_lift v π hπ c hc a).symm
  have hpi : (π : v.adicCompletion F) ≠ 0 := by
    intro h
    exact hπ.ne_zero (Subtype.ext h)
  have hupow : ∀ n : ℤ,
      (((oddUniformizerUnit v π hπ)^n : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        (π : v.adicCompletion F)^n := by
    intro n
    rw [Units.val_zpow_eq_zpow_val]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_zero (oddLocalReduction v), ← key 0]
    simp
  · intro x y
    have hx : oddLocalReduction v (oddLocalResidueLift v x) = x :=
      oddLocalReduction_lift v x
    have hy : oddLocalReduction v (oddLocalResidueLift v y) = y :=
      oddLocalReduction_lift v y
    have hxy : oddLocalReduction v
        (oddLocalResidueLift v x + oddLocalResidueLift v y) = x + y := by
      rw [map_add, hx, hy]
    have h1 : oddResidueTheta v π hπ c (x + y) =
        oddConductorZeroCharacter v π hπ c
          ((oddLocalResidueLift v x : v.adicCompletion F) / (π : v.adicCompletion F) +
           (oddLocalResidueLift v y : v.adicCompletion F) / (π : v.adicCompletion F)) := by
      rw [← hxy, oddResidueTheta_on_lift v π hπ c hc]
      push_cast
      rw [add_div]
    have e1 : oddConductorZeroCharacter v π hπ c
        ((oddLocalResidueLift v x : v.adicCompletion F) / (π : v.adicCompletion F)) =
        oddResidueTheta v π hπ c x := by
      rw [← oddResidueTheta_on_lift v π hπ c hc (oddLocalResidueLift v x), hx]
    have e2 : oddConductorZeroCharacter v π hπ c
        ((oddLocalResidueLift v y : v.adicCompletion F) / (π : v.adicCompletion F)) =
        oddResidueTheta v π hπ c y := by
      rw [← oddResidueTheta_on_lift v π hπ c hc (oddLocalResidueLift v y), hy]
    rw [h1, AddChar.map_add_eq_mul, e1, e2]
  · obtain ⟨x', hx'⟩ := hc.2
    refine ⟨oddLocalReduction v x', ?_⟩
    rw [← key x']
    intro hcon
    change ResidueTrace.localTraceCharacter v
      ((((oddUniformizerUnit v π hπ)^c : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        ((x' : v.adicCompletion F) / (π : v.adicCompletion F))) = 1 at hcon
    have harg : ((oddUniformizerUnit v π hπ ^ c : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
        ((x' : v.adicCompletion F) / (π : v.adicCompletion F)) =
        ((oddUniformizerUnit v π hπ ^ (c-1) : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
          (x' : v.adicCompletion F) := by
      rw [hupow c, hupow (c-1), ← mul_div_assoc, div_eq_iff hpi, mul_assoc,
        mul_comm (x' : v.adicCompletion F) (π : v.adicCompletion F), ← mul_assoc,
        ← zpow_add_one₀ hpi (c-1), sub_add_cancel]
    rw [harg] at hcon
    exact hx' hcon

theorem finiteGamma_odd_parity_reduction (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (u : (v.adicCompletionIntegers F)ˣ) (n : ℤ)
    (heven : A.finiteGamma v (oddLocalUnit v u * oddUniformizerUnit v π hπ ^ c) = 1)
    (hodd : A.finiteGamma v (oddLocalUnit v u * oddUniformizerUnit v π hπ ^ (c-1)) =
      oddResidueQuadraticChar v (oddLocalReduction v (u : v.adicCompletionIntegers F)) *
        oddResidueEpsilon v π hπ c) :
    A.finiteGamma v (oddLocalUnit v u * oddUniformizerUnit v π hπ ^ n) =
      if Even (n-c) then 1 else
        oddResidueQuadraticChar v (oddLocalReduction v (u : v.adicCompletionIntegers F)) *
          oddResidueEpsilon v π hπ c := by
  have scale (r k : ℤ) :
      A.finiteGamma v (oddLocalUnit v u * oddUniformizerUnit v π hπ ^ (r+2*k)) =
        A.finiteGamma v (oddLocalUnit v u * oddUniformizerUnit v π hπ ^ r) := by
    have heq : oddLocalUnit v u * oddUniformizerUnit v π hπ ^ (r+2*k) =
        (oddLocalUnit v u * oddUniformizerUnit v π hπ ^ r) *
          (oddUniformizerUnit v π hπ ^ k)^2 := by
      rw [zpow_add, mul_assoc, ← zpow_natCast, ← zpow_mul]
      congr 3
      omega
    rw [heq, A.finiteGamma_mul_sq]
  by_cases hn : Even (n-c)
  · rw [if_pos hn]
    obtain ⟨k, hk⟩ := hn
    have heq : n = c + 2*k := by omega
    rw [heq, scale, heven]
  · rw [if_neg hn]
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hn
    have heq : n = (c-1) + 2*(k+1) := by omega
    rw [heq, scale, hodd]

theorem finiteGamma_odd_evaluation (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (OddLocalResidue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : OddTraceConductor v π hπ c)
    (u : (v.adicCompletionIntegers F)ˣ) (n : ℤ) :
    A.finiteGamma v (oddLocalUnit v u * oddUniformizerUnit v π hπ ^ n) =
      if Even (n-c) then 1 else
        oddResidueQuadraticChar v (oddLocalReduction v (u : v.adicCompletionIntegers F)) *
          oddResidueEpsilon v π hπ c := by
  apply A.finiteGamma_odd_parity_reduction v π hπ c u n
  · exact OddEvaluation.gamma_conductor_class A v hodd π hπ c hc u
  · exact OddEvaluation.gamma_preconductor_class A v hodd π hπ c hc u

private theorem square_sum_eq_gauss {k : Type*} [Field k] [Fintype k]
    (hodd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) :
    (∑ x : k, ψ (x^2)) = gaussSum ((quadraticChar k).ringHomComp (Int.castRingHom ℂ)) ψ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun x : k => x^2) (fun x => ψ (x^2))]
  have count (y : k) : (Finset.univ.filter (fun x : k => x^2 = y)).card =
      (quadraticChar k y : ℂ) + 1 := by
    exact_mod_cast (by simpa only [Set.toFinset_setOf] using quadraticChar_card_sqrts hodd y)
  have inner (y : k) :
      (∑ x ∈ Finset.univ with x^2 = y, ψ (x^2)) =
        ((quadraticChar k y : ℂ) + 1) * ψ y := by
    trans (∑ _x ∈ Finset.univ with _x^2 = y, ψ y)
    · apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    · rw [Finset.sum_const, nsmul_eq_mul, count]
  simp_rw [inner, add_mul, one_mul]
  rw [Finset.sum_add_distrib, AddChar.sum_eq_zero_of_ne_one hψ, add_zero]
  rfl

private theorem residue_neg_one (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) : quadraticChar (OddLocalResidue v) (-1) = 1 := by
  let z : v.adicCompletion F := algebraMap F (v.adicCompletion F) (A.zeta12 ^ 3)
  have hz : z ^ 2 = -1 := weil_finite_minus_one_square F A v
  have hn : ‖z‖ ≤ 1 := by
    have h : ‖z‖ ^ 2 = 1 := by simpa only [norm_pow, norm_neg, norm_one] using congrArg (fun t : v.adicCompletion F => ‖t‖) hz
    nlinarith [norm_nonneg z]
  let zi : v.adicCompletionIntegers F := ⟨z, mem_adicCompletionIntegers_of_norm_le_one v hn⟩
  have hzi : zi ^ 2 = -1 := Subtype.ext hz
  have hres : oddLocalReduction v zi ^ 2 = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg (oddLocalReduction v) hzi
  exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    ⟨oddLocalReduction v zi, by simpa only [pow_two] using hres.symm⟩

theorem oddResidueEpsilon_sq (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (OddLocalResidue v) ≠ 2)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) (c : ℤ)
    (hc : OddTraceConductor v π hπ c) :
    oddResidueEpsilon v π hπ c ^ 2 = 1 := by
  obtain ⟨h0, hadd, x, hx⟩ := oddResidueTheta_additive_nontrivial v π hπ c hc
  let θ : AddChar (OddLocalResidue v) Circle := ⟨oddResidueTheta v π hπ c, h0, hadd⟩
  let ψ : AddChar (OddLocalResidue v) ℂ := Circle.coeHom.compAddChar θ
  have hψ : ψ ≠ 1 := by
    intro h
    apply hx
    apply Subtype.ext
    have e := congrArg (fun f : AddChar (OddLocalResidue v) ℂ => f x) h
    exact e
  let χ := (quadraticChar (OddLocalResidue v)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
      (quadraticChar_ne_one hodd)
  have hs := gaussSum_sq hχ ((quadraticChar_isQuadratic _).comp _) (AddChar.IsPrimitive.of_ne_one hψ)
  have hneg : χ (-1) = 1 := by
    change (quadraticChar (OddLocalResidue v) (-1) : ℂ) = 1
    rw [residue_neg_one A v, Int.cast_one]
  rw [hneg, one_mul] at hs
  have hsum := square_sum_eq_gauss hodd ψ hψ
  change ((∑ x : OddLocalResidue v, ψ (x^2)) /
    (Real.sqrt (Fintype.card (OddLocalResidue v)) : ℂ)) ^ 2 = 1
  rw [hsum, div_pow, hs]
  have hcard : 0 < (Fintype.card (OddLocalResidue v) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsqrt : (Real.sqrt (Fintype.card (OddLocalResidue v)) : ℂ) ^ 2 =
      (Fintype.card (OddLocalResidue v) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hcard.le
  rw [hsqrt, div_self]
  exact_mod_cast Fintype.card_ne_zero

theorem finiteWeilPhase_odd_hilbert_defect (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hodd : ringChar (OddLocalResidue v) ≠ 2)
    (a b : (v.adicCompletion F)ˣ) :
    A.finiteWeilPhase v a * A.finiteWeilPhase v b =
      A.finiteQuadraticHilbertCoefficient v a b * A.finiteWeilPhase v (a*b) := by
  apply OddEvaluation.hilbert_defect_of_parity_evaluation A v hodd
  · intro π hπ c hc u n
    exact A.finiteGamma_odd_evaluation v hodd π hπ c hc u n
  · intro π hπ c hc
    exact A.oddResidueEpsilon_sq v hodd π hπ c hc

end DedekindZetaZeroFree.SArithmeticData

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.GlobalPhaseProductAndThetaSymmetries
section










section

noncomputable section
open scoped NumberField Classical Valued
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.QuadraticRawProduct

variable {F : Type} [Field F] [NumberField F]

private theorem localProductToSpace_sLocalDiagonal
    (T : Finset (HeightOneSpectrum (𝓞 F))) (r : F) :
    PoissonS.localProductToSpace F T (sLocalDiagonal F T r) =
      PoissonS.diagonalHom F T r := by
  apply Prod.ext
  · show PoissonArch.infiniteAdeleToSpace F (sLocalDiagonal F T r).1 =
      (NumberField.mixedEmbedding.euclidean.toMixed F).symm
        (NumberField.mixedEmbedding F r)
    have h1 : (sLocalDiagonal F T r).1 =
        algebraMap F (NumberField.InfiniteAdeleRing F) r := by
      funext v
      simp only [sLocalDiagonal_infinite]
      rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
        Algebra.algebraMap_self_apply]
      exact (NumberField.InfiniteAdeleRing.algebraMap_apply F r v).symm
    rw [h1]
    apply (NumberField.mixedEmbedding.euclidean.toMixed F).injective
    rw [PoissonArch.infiniteAdeleToSpace_coordinates,
      ContinuousLinearEquiv.apply_symm_apply,
      NumberField.InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  · show (sLocalDiagonal F T r).2 = PoissonFinite.diagonal F T r
    funext v
    rw [sLocalDiagonal_finite]
    rfl

private theorem symm_localProductToSpace_diagonal
    (T : Finset (HeightOneSpectrum (𝓞 F))) (r : F) :
    (PoissonS.localProductToSpace F T).symm (PoissonS.diagonalHom F T r) =
      sLocalDiagonal F T r := by
  calc (PoissonS.localProductToSpace F T).symm (PoissonS.diagonalHom F T r)
      = (PoissonS.localProductToSpace F T).symm
          (PoissonS.localProductToSpace F T (sLocalDiagonal F T r)) := by
        rw [localProductToSpace_sLocalDiagonal]
    _ = sLocalDiagonal F T r := (PoissonS.localProductToSpace F T).symm_apply_apply _

private theorem valued_algebraMap_adicCompletion
    (v : HeightOneSpectrum (𝓞 F)) (t : F) :
    Valued.v (algebraMap F (v.adicCompletion F) t) = v.valuation F t := by
  rw [show algebraMap F (v.adicCompletion F) t = (t : v.adicCompletion F) from rfl]
  exact IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe F v t

private theorem mem_sIntegerRing_of_val (T : Finset (HeightOneSpectrum (𝓞 F))) {t : F}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T → v.valuation F t ≤ 1) :
    t ∈ sIntegerRing F T := by
  rw [mem_sIntegerRing_iff]
  intro v hv
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
    valued_algebraMap_adicCompletion]
  exact h v hv

private theorem chirp_diagonal_eq_one
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hT : PoissonS.ContainsDifferent F T)
    (b : F) (hb : b ∈ sIntegerRing F T) (m : sIntegerRing F T) :
    sLocalTraceCharacter F T
      (sLocalDiagonal F T b * (sLocalDiagonal F T (m : F)) ^ 2) = 1 := by
  rw [← map_pow, ← map_mul]
  exact sLocalTraceCharacter_sIntegerDiagonal_eq_one F T hT
    ⟨b * (m : F) ^ 2, mul_mem hb (pow_mem m.2 2)⟩

private theorem chirp_theta_eq
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hT : PoissonS.ContainsDifferent F T)
    (b : F) (hb : b ∈ sIntegerRing F T) (f : PoissonS.Space F T → ℂ) :
    theta F T (chirp F T b f) = theta F T f := by
  show (∑' m : sIntegerRing F T,
      chirp F T b f (PoissonS.diagonalHom F T (m : F))) =
    ∑' m : sIntegerRing F T, f (PoissonS.diagonalHom F T (m : F))
  apply tsum_congr
  intro m
  show (sLocalTraceCharacter F T
      (sLocalDiagonal F T b *
        ((PoissonS.localProductToSpace F T).symm
          (PoissonS.diagonalHom F T (m : F))) ^ 2) : ℂ) *
      f (PoissonS.diagonalHom F T (m : F)) =
    f (PoissonS.diagonalHom F T (m : F))
  rw [symm_localProductToSpace_diagonal, chirp_diagonal_eq_one T hT b hb m,
    Circle.coe_one, one_mul]

theorem theta_auxiliary_symmetries
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : PoissonS.ContainsDifferent F T) (a : Fˣ)
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T → v.valuation F (a : F) = 1)
    (h2a : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T →
      v.valuation F (2 * (a : F)) = 1) :
    (∀ f : PoissonS.Space F T → ℂ,
      theta F T (chirp F T (a : F) f) = theta F T f) ∧
    (∀ f : PoissonS.Space F T → ℂ,
      theta F T (chirp F T (-1 / (4 * (a : F))) f) = theta F T f) ∧
    (∀ f : PoissonS.Space F T → ℂ,
      theta F T (dilation F T (1 / (2 * (a : F))) f) = theta F T f) := by
  have ha_mem : (a : F) ∈ sIntegerRing F T :=
    mem_sIntegerRing_of_val T (fun v hv => (ha v hv).le)
  have h2a_ne : 2 * (a : F) ≠ 0 := mul_ne_zero (by norm_num) a.ne_zero
  have h2a_mem : (2 * (a : F)) ∈ sIntegerRing F T :=
    mem_sIntegerRing_of_val T (fun v hv => (h2a v hv).le)
  have h2a_inv_mem : (2 * (a : F))⁻¹ ∈ sIntegerRing F T := by
    refine mem_sIntegerRing_of_val T (fun v hv => ?_)
    rw [map_inv₀, h2a v hv, inv_one]

  let u : (sIntegerRing F T)ˣ :=
    ⟨⟨2 * (a : F), h2a_mem⟩, ⟨(2 * (a : F))⁻¹, h2a_inv_mem⟩,
      Subtype.ext (mul_inv_cancel₀ h2a_ne),
      Subtype.ext (inv_mul_cancel₀ h2a_ne)⟩
  have hu : ((u : sIntegerRing F T) : F) = 2 * (a : F) := rfl
  have hu_inv_val : ((↑u⁻¹ : sIntegerRing F T) : F) = (2 * (a : F))⁻¹ := by
    have h := congrArg (fun z : sIntegerRing F T => (z : F)) u.val_inv
    simp only [Subring.coe_mul, Subring.coe_one, hu] at h
    exact eq_inv_of_mul_eq_one_right h
  have hb2 : (-1 / (4 * (a : F))) ∈ sIntegerRing F T := by
    have hb_eq : -1 / (4 * (a : F)) =
        -((a : F) * ((↑u⁻¹ : sIntegerRing F T) : F) ^ 2) := by
      rw [hu_inv_val]
      field_simp
      ring
    rw [hb_eq]
    exact neg_mem (mul_mem ha_mem (pow_mem (↑u⁻¹ : sIntegerRing F T).2 2))
  refine ⟨fun f => chirp_theta_eq T hT (a : F) ha_mem f,
    fun f => chirp_theta_eq T hT (-1 / (4 * (a : F))) hb2 f, ?_⟩
  intro f
  have hc : 1 / (2 * (a : F)) = ((↑u⁻¹ : sIntegerRing F T) : F) := by
    rw [hu_inv_val, one_div]
  have hpt : ∀ m : sIntegerRing F T,
      dilation F T (1 / (2 * (a : F))) f (PoissonS.diagonalHom F T (m : F)) =
        f (PoissonS.diagonalHom F T
          (((↑u⁻¹ : sIntegerRing F T) * m : sIntegerRing F T) : F)) := by
    intro m
    show f (PoissonS.localProductToSpace F T (sLocalDiagonal F T (1 / (2 * (a : F))) *
      (PoissonS.localProductToSpace F T).symm (PoissonS.diagonalHom F T (m : F)))) = _
    rw [symm_localProductToSpace_diagonal, hc, ← map_mul,
      localProductToSpace_sLocalDiagonal]
    simp only [Subring.coe_mul]
  show (∑' m : sIntegerRing F T,
      dilation F T (1 / (2 * (a : F))) f (PoissonS.diagonalHom F T (m : F))) =
    ∑' m : sIntegerRing F T, f (PoissonS.diagonalHom F T (m : F))
  simp_rw [hpt]
  exact (u⁻¹).mulLeft.tsum_eq
    (fun m : sIntegerRing F T => f (PoissonS.diagonalHom F T (m : F)))

end DedekindZetaZeroFree.QuadraticRawProduct

end

end

section

noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.QuadraticRawProduct

variable {F : Type} [Field F] [NumberField F]

theorem exists_nonzero_theta (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ f : PoissonS.Space F T → ℂ, f ∈ testSpace F T ∧ theta F T f ≠ 0 := by
  obtain ⟨g, -, hgc, hgd, hgn, hg0⟩ :=
    exists_contDiff_tsupport_subset (E := PoissonArch.Space F)
      (x := 0) (n := (⊤ : ℕ∞)) Filter.univ_mem
  let gArch : SchwartzMap (PoissonArch.Space F) ℂ :=
    (hgc.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hgd)
  let φ : (v : T) → v.val.adicCompletion F → ℂ :=
    fun _ z => if ‖z‖ ≤ 1 then 1 else 0
  have hφ (v : T) : IsLocallyConstant (φ v) ∧ HasCompactSupport (φ v) := by
    simpa [φ] using PoissonS.ScaleShift.local_ball_test F v.val 0 0
  let f := PoissonS.tensorFunction F T gArch φ
  have hreal (x : PoissonS.Space F T) :
      f x = Complex.ofReal (g x.1 * ∏ v : T,
        (if ‖x.2 v‖ ≤ 1 then 1 else 0 : ℝ)) := by
    change (g x.1 : ℂ) * (∏ v : T, φ v (x.2 v)) = _
    simp [φ, Complex.ofReal_prod, apply_ite Complex.ofReal]
  have hn (x : PoissonS.Space F T) : 0 ≤ (f x).re := by
    rw [hreal, Complex.ofReal_re]
    apply mul_nonneg (hgn (Set.mem_range_self _)).1
    exact Finset.prod_nonneg (fun v _ => by split_ifs <;> norm_num)
  have hzero : f 0 = 1 := by
    rw [hreal]
    simp [hg0]
  have hs : Summable (fun m : sIntegerRing F T =>
      f (PoissonS.diagonalHom F T (m : F))) := by
    have hnorm := PoissonS.summable_norm_tensorFunction_lattice F T gArch φ
      (fun v => (hφ v).1) (fun v => (hφ v).2) 1 one_ne_zero
    exact ((PoissonS.ScaleShift.diagonalLatticeEquiv F T).summable_iff.mpr
      hnorm).of_norm
  refine ⟨f, Submodule.subset_span ⟨gArch, φ, (fun v => (hφ v).1),
    (fun v => (hφ v).2), rfl⟩, ?_⟩
  have hpos : 0 < (theta F T f).re := by
    rw [theta, Complex.re_tsum hs]
    apply (Complex.reCLM.summable hs).tsum_pos
      (fun m => hn _) (0 : sIntegerRing F T)
    simpa [hzero] using (show (0 : ℝ) < 1 by norm_num)
  intro h
  simpa [h] using hpos

end DedekindZetaZeroFree.QuadraticRawProduct

end

end

section

noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.QuadraticRawProduct

variable {F : Type} [Field F] [NumberField F]

local instance thetaCompletionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance thetaCompletionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private theorem fourier_add (T : Finset (HeightOneSpectrum (𝓞 F)))
    (f g : PoissonS.Space F T → ℂ)
    (hf : Integrable f (PoissonS.productMeasure F T (fun v => localNormalizedHaar F v.val)))
    (hg : Integrable g (PoissonS.productMeasure F T (fun v => localNormalizedHaar F v.val))) :
    fourier F T (f + g) = fourier F T f + fourier F T g := by
  funext y
  have h := PoissonS.ScaleShift.fourierIntegral_finset_sum F T
    (fun v => localFiniteCharacter F v.val) (fun v => localNormalizedHaar F v.val)
    (fun v => continuous_localFiniteCharacter F v.val)
    (Finset.univ : Finset Bool) (fun _ => (1 : ℂ))
    (fun b => if b then g else f)
    (by intro b hb; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> assumption) y
  simpa [fourier, Pi.add_def, add_comm] using h

private theorem theta_symmetry_fourier_smul (T : Finset (HeightOneSpectrum (𝓞 F)))
    (c : ℂ) (f : PoissonS.Space F T → ℂ) :
    fourier F T (c • f) = c • fourier F T f := by
  funext y
  simp only [fourier, PoissonS.fourierIntegral, Pi.smul_apply, smul_eq_mul,
    mul_assoc, integral_const_mul]

theorem theta_fourier (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : PoissonS.ContainsDifferent F T)
    (f : PoissonS.Space F T → ℂ) (hf : f ∈ testSpace F T) :
    theta F T (fourier F T f) = theta F T f := by
  have hnorm : PoissonS.LocalNormalization F T (fun v => localNormalizedHaar F v.val) := by
    intro v
    have hset : {x : v.val.adicCompletion F | ‖x‖ ≤ 1} =
        (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F)) := by
      ext x
      simp [HeightOneSpectrum.mem_adicCompletionIntegers]
    rw [hset, localNormalizedHaar_integerRing]
    congr 1
    rw [localHalfDifferentFactor_eq_inv_sqrt, localDifferentNorm,
      PoissonS.integerVolume,
      FiniteOscillatoryStabilization.globalDifferentExponent_eq_localDifferentExponent]
    simp
  have hmain : ∀ f ∈ testSpace F T,
      Integrable f (PoissonS.productMeasure F T (fun v => localNormalizedHaar F v.val)) ∧
      Summable (fun m : sIntegerRing F T => f (PoissonS.diagonalHom F T (m : F))) ∧
      Summable (fun m : sIntegerRing F T => fourier F T f (PoissonS.diagonalHom F T (m : F))) ∧
      theta F T (fourier F T f) = theta F T f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨fArch, φ, hl, hs, rfl⟩ := hf
      have hp := PoissonS.poisson_sum_tensorFunction F T hT
        (fun v => localNormalizedHaar F v.val) hnorm fArch φ hl hs
      exact ⟨PoissonS.tensorFunction_integrable F T _ fArch φ hl hs,
        hp.1.of_norm, hp.2.1.of_norm, hp.2.2.symm⟩
    | zero =>
      have hz : fourier F T 0 = 0 := by
        funext y
        simp [fourier, PoissonS.fourierIntegral]
      simp only [hz]
      exact ⟨integrable_zero _ _ _, summable_zero, summable_zero, trivial⟩
    | add f g hf hg ihf ihg =>
      rcases ihf with ⟨hfi, hfs, hfh, hfp⟩
      rcases ihg with ⟨hgi, hgs, hgh, hgp⟩
      have hh := fourier_add T f g hfi hgi
      refine ⟨hfi.add hgi, hfs.add hgs, ?_, ?_⟩
      · simpa only [hh, Pi.add_apply] using hfh.add hgh
      · simp only [hh, theta, Pi.add_apply]
        rw [hfh.tsum_add hgh, hfs.tsum_add hgs]
        exact congrArg₂ (· + ·) hfp hgp
    | smul c f hf ih =>
      rcases ih with ⟨hi, hs, hh, hp⟩
      refine ⟨hi.smul c, ?_, ?_, ?_⟩
      · simpa only [Pi.smul_apply, smul_eq_mul] using hs.mul_left c
      · simpa only [theta_symmetry_fourier_smul, Pi.smul_apply, smul_eq_mul] using hh.mul_left c
      · simpa only [theta_symmetry_fourier_smul, theta, Pi.smul_apply, smul_eq_mul, tsum_mul_left] using
          congrArg (c * ·) hp
  exact (hmain f hf).2.2.2

end DedekindZetaZeroFree.QuadraticRawProduct

end

end

section

noncomputable section
open scoped NumberField Classical Valued SchwartzMap
open WithZero Multiplicative
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.SArithmeticData

variable {F : Type} [Field F] [NumberField F]

abbrev QuadraticGlobalPlace (F : Type) [Field F] [NumberField F] :=
  InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)

def globalQuadraticGamma (A : SArithmeticData F) (a : Fˣ) :
    QuadraticGlobalPlace F → ℂ
  | Sum.inl v => A.complexGamma v
      (Units.map (algebraMap F v.Completion).toMonoidHom a)
  | Sum.inr v => A.finiteGamma v
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)

def globalQuadraticWeilPhase (A : SArithmeticData F) (a : Fˣ)
    (v : QuadraticGlobalPlace F) : ℂ :=
  A.globalQuadraticGamma a v / A.globalQuadraticGamma 1 v

theorem globalQuadraticGamma_infinite (A : SArithmeticData F) (a : Fˣ)
    (w : InfinitePlace F) : A.globalQuadraticGamma a (Sum.inl w) = 1 := rfl

theorem globalQuadraticGamma_finprod_eq_finite (A : SArithmeticData F) (a : Fˣ) :
    (∏ᶠ v : QuadraticGlobalPlace F, A.globalQuadraticGamma a v) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F),
        A.finiteGamma v
          (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) := by
  have hsub : Function.mulSupport (A.globalQuadraticGamma a) ⊆
      Set.range (Sum.inr : HeightOneSpectrum (𝓞 F) → QuadraticGlobalPlace F) := by
    intro x hx
    cases x with
    | inl w => exact absurd (A.globalQuadraticGamma_infinite a w) hx
    | inr v => exact ⟨v, rfl⟩
  calc ∏ᶠ v : QuadraticGlobalPlace F, A.globalQuadraticGamma a v
      = ∏ᶠ v ∈ Set.range
          (Sum.inr : HeightOneSpectrum (𝓞 F) → QuadraticGlobalPlace F),
            A.globalQuadraticGamma a v := by
        rw [← finprod_mem_univ (A.globalQuadraticGamma a)]
        exact finprod_mem_inter_mulSupport_eq' _ _ _
          (fun x hx => ⟨fun _ => hsub hx, fun _ => trivial⟩)
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 F),
          A.finiteGamma v
            (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) := by
        rw [finprod_mem_range Sum.inr_injective]
        rfl

private theorem globalGamma_conductorZero (v : HeightOneSpectrum (𝓞 F)) (hself : ResidueTrace.IsSelfDual v)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) :
    OddTraceConductor v π hπ 0 := by
  constructor
  · intro x
    simpa using (hself 1).mpr (by simp) x
  · have hnot : ((↑(oddUniformizerUnit v π hπ)⁻¹) :
        v.adicCompletion F) ∉ v.adicCompletionIntegers F := by
      intro hm
      apply hπ.not_isUnit
      apply isUnit_iff_exists_inv.mpr
      refine ⟨⟨_, hm⟩, ?_⟩
      apply Subtype.ext
      exact (oddUniformizerUnit v π hπ).val_inv
    have ht := mt (hself ((↑(oddUniformizerUnit v π hπ)⁻¹) : v.adicCompletion F)).mp hnot
    push Not at ht
    simpa using ht

private theorem globalGamma_localUnit (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) (hval : v.valuation F (a : F) = 1) :
    ∃ u : (v.adicCompletionIntegers F)ˣ,
      oddLocalUnit v u = Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a := by
  let b := Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a
  have hv : (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) (b : v.adicCompletion F) = 1 := by
    change (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)
      (algebraMap F (v.adicCompletion F) (a : F)) = 1
    exact (HeightOneSpectrum.adicCompletion.valued_coe F v (a : F)).trans hval
  have hm : (b : v.adicCompletion F) ∈ v.adicCompletionIntegers F := hv.le
  have hi : (↑b⁻¹ : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
    change (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) (↑b⁻¹ : v.adicCompletion F) ≤ 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
  refine ⟨⟨⟨_, hm⟩, ⟨_, hi⟩, ?_, ?_⟩, ?_⟩
  · exact Subtype.ext b.val_inv
  · exact Subtype.ext b.inv_val
  · exact Units.ext rfl

private theorem globalGamma_odd (v : HeightOneSpectrum (𝓞 F))
    (hv : (2 : 𝓞 F) ∉ v.asIdeal) : ringChar (OddLocalResidue v) ≠ 2 := by
  let e : (𝓞 F ⧸ v.asIdeal) ≃+* OddLocalResidue v :=
    (finitePlaceIdealResidueEquivCompletion v).trans
      (IsLocalRing.ResidueField.mapEquiv (finitePlaceCompletionIntegerRingEquiv v))
  intro hc
  have hz : (2 : OddLocalResidue v) = 0 := by
    haveI : CharP (OddLocalResidue v) 2 := ringChar.of_eq hc
    exact CharP.cast_eq_zero _ 2
  have hq : (2 : 𝓞 F ⧸ v.asIdeal) = 0 := e.injective (by simpa only [map_ofNat, map_zero] using hz)
  exact hv ((Ideal.Quotient.eq_zero_iff_mem).mp hq)

theorem finiteGamma_diagonal_eq_one_of_good (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (hodd : (2 : 𝓞 F) ∉ v.asIdeal) (hself : ResidueTrace.IsSelfDual v)
    (a : Fˣ) (hval : v.valuation F (a : F) = 1) :
    A.finiteGamma v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  obtain ⟨u, hu⟩ := globalGamma_localUnit v a hval
  have hc := globalGamma_conductorZero v hself π hπ
  have he := A.finiteGamma_odd_evaluation v (globalGamma_odd v hodd) π hπ 0 hc u 0
  simpa [hu] using he

theorem finiteGamma_diagonal_cofinite (A : SArithmeticData F) (a : Fˣ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      A.finiteGamma v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) = 1 := by
  obtain ⟨T, hT⟩ := ArithmeticContext.exists_trace_exclusion_set F
  have hself : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ResidueTrace.IsSelfDual v := by
    have ht : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v ∉ T := by
      simpa using Filter.eventually_cofinite.mpr T.finite_toSet
    filter_upwards [ht] with v hv
    exact hT v hv
  have hodd : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, (2 : 𝓞 F) ∉ v.asIdeal := by
    apply Filter.eventually_cofinite.mpr
    convert Ideal.finite_factors (show Ideal.span {(2 : 𝓞 F)} ≠ (0 : Ideal (𝓞 F)) by
      simp) using 1
    ext v
    simp only [Set.mem_setOf_eq, not_not, Ideal.dvd_span_singleton]
  filter_upwards [hself, hodd, Detector.FrequencyDetection.valuation_unit_cofinite a] with v hs ho hv
  exact finiteGamma_diagonal_eq_one_of_good A v ho hs a hv

theorem globalQuadraticGamma_hasFiniteMulSupport (A : SArithmeticData F) (a : Fˣ) :
    Function.HasFiniteMulSupport (A.globalQuadraticGamma a) := by
  have hf : Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 F) =>
      A.finiteGamma v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)) := by
    exact Filter.eventually_cofinite.mp (finiteGamma_diagonal_cofinite A a)
  change (Function.mulSupport (A.globalQuadraticGamma a)).Finite
  apply (hf.image (Sum.inr : HeightOneSpectrum (𝓞 F) → QuadraticGlobalPlace F)).subset
  intro v hv
  cases v with
  | inl w => exact False.elim (hv (A.globalQuadraticGamma_infinite a w))
  | inr v => exact ⟨v, hv, rfl⟩

theorem exists_quadratic_auxiliary_set (A : SArithmeticData F) (a : Fˣ) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), A.Sf ⊆ T ∧
      PoissonS.ContainsDifferent F T ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T →
        (2 : 𝓞 F) ∉ v.asIdeal ∧ ResidueTrace.IsSelfDual v ∧
          v.valuation F (a : F) = 1 ∧ v.valuation F (2 * (a : F)) = 1 := by
  let two : Fˣ := Units.mk0 2 (by norm_num)
  obtain ⟨T₀, hT₀⟩ := ArithmeticContext.exists_trace_exclusion_set F
  have hg : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ResidueTrace.IsSelfDual v ∧ v.valuation F (a : F) = 1 ∧
        v.valuation F (2 * (a : F)) = 1 := by
    have ht : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v ∉ T₀ := by
      simpa using Filter.eventually_cofinite.mpr T₀.finite_toSet
    filter_upwards [ht, Detector.FrequencyDetection.valuation_unit_cofinite a,
      Detector.FrequencyDetection.valuation_unit_cofinite (two * a)] with v hv ha h2a
    exact ⟨hT₀ v hv, ha, h2a⟩
  let B := (Filter.eventually_cofinite.mp hg).toFinset
  let D := (Ideal.finite_factors
    (show differentIdeal ℤ (𝓞 F) ≠ (0 : Ideal (𝓞 F)) from differentIdeal_ne_bot)).toFinset
  refine ⟨A.Sf ∪ D ∪ B, ?_, ?_, ?_⟩
  · exact fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  · intro v hv
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa [D] using hv))
  · intro v hv
    have hs : v ∉ A.Sf := fun hs => hv (Finset.mem_union_left _ (Finset.mem_union_left _ hs))
    have hb : v ∉ B := fun hb => hv (Finset.mem_union_right _ hb)
    have hgood : ResidueTrace.IsSelfDual v ∧ v.valuation F (a : F) = 1 ∧
        v.valuation F (2 * (a : F)) = 1 := by
      simpa [B] using hb
    refine ⟨?_, hgood⟩
    intro h2
    apply hs
    apply A.above_six
    convert v.asIdeal.mul_mem_left (3 : 𝓞 F) h2 using 1 <;> norm_num

theorem globalQuadraticGamma_finprod_eq_auxiliary (A : SArithmeticData F) (a : Fˣ)
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T →
      (2 : 𝓞 F) ∉ v.asIdeal ∧ ResidueTrace.IsSelfDual v ∧ v.valuation F (a : F) = 1) :
    (∏ᶠ v : QuadraticGlobalPlace F, A.globalQuadraticGamma a v) =
      ∏ v ∈ T, A.finiteGamma v
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) := by
  rw [A.globalQuadraticGamma_finprod_eq_finite a]
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra hn
  obtain ⟨ho, hs, hu⟩ := hT v hn
  exact hv (A.finiteGamma_diagonal_eq_one_of_good v ho hs a hu)

theorem quadraticAuxiliary_productModule_eq_one
    (T : Finset (HeightOneSpectrum (𝓞 F))) (a : Fˣ)
    (hT : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ T → v.valuation F (a : F) = 1) :
    PoissonS.productModule F T (a : F) = 1 := by
  have hout (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ T) :
      FinitePlace.mk v (a : F) = 1 := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding,
      HeightOneSpectrum.adicAbv_def, hT v hv]
    simp
  have hfin : (∏ᶠ w : FinitePlace F, w (a : F)) =
      ∏ v ∈ T, FinitePlace.mk v (a : F) := by
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    simp only [FinitePlace.equivHeightOneSpectrum_symm_apply]
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra hn
    exact hv (hout v hn)
  unfold PoissonS.productModule
  rw [← hfin]
  exact NumberField.prod_abs_eq_one a.ne_zero

theorem globalQuadraticGamma_product (A : SArithmeticData F) (a : Fˣ) :
    Function.HasFiniteMulSupport (A.globalQuadraticGamma a) ∧
      (∏ᶠ v : QuadraticGlobalPlace F, A.globalQuadraticGamma a v) = 1 := by
  refine ⟨A.globalQuadraticGamma_hasFiniteMulSupport a, ?_⟩
  obtain ⟨T, _hSf, hdiff, hgood⟩ := A.exists_quadratic_auxiliary_set a
  have ha := fun v hv => (hgood v hv).2.2.1
  have h2a := fun v hv => (hgood v hv).2.2.2
  rw [A.globalQuadraticGamma_finprod_eq_auxiliary a T
    (fun v hv => ⟨(hgood v hv).1, (hgood v hv).2.1, ha v hv⟩)]
  let twoa : Fˣ := Units.mk0 (2 * (a : F)) (mul_ne_zero (by norm_num) a.ne_zero)
  have hmodule : PoissonS.productModule F T (2 * (a : F)) = 1 :=
    quadraticAuxiliary_productModule_eq_one T twoa h2a
  obtain ⟨hchirpa, hchirpb, hdilation⟩ :=
    QuadraticRawProduct.theta_auxiliary_symmetries T hdiff a ha h2a
  obtain ⟨f, hf, hnonzero⟩ := QuadraticRawProduct.exists_nonzero_theta (F := F) T
  have hFf := (QuadraticRawProduct.testSpace_stability A T 0 f hf).1
  have hMaFf := (QuadraticRawProduct.testSpace_stability A T (a : F)
    (QuadraticRawProduct.fourier F T f) hFf).2
  have hMbf := (QuadraticRawProduct.testSpace_stability A T (-1 / (4 * (a : F)))
    f hf).2
  have hkernel := congrArg (QuadraticRawProduct.theta F T)
    (QuadraticRawProduct.tensor_quadratic_operator A T a f hf)
  rw [QuadraticRawProduct.theta_fourier T hdiff _ hMaFf, hchirpa,
    QuadraticRawProduct.theta_fourier T hdiff _ hf,
    QuadraticRawProduct.theta_const_mul, hchirpb, hdilation,
    QuadraticRawProduct.theta_fourier T hdiff _ hMbf, hchirpb] at hkernel
  simp only [hmodule, Real.sqrt_one, inv_one, Complex.ofReal_one, mul_one] at hkernel
  exact (mul_eq_right₀ hnonzero).mp hkernel.symm

theorem globalQuadraticWeilPhase_product (A : SArithmeticData F) (a : Fˣ) :
    Function.HasFiniteMulSupport (A.globalQuadraticWeilPhase a) ∧
      (∏ᶠ v : QuadraticGlobalPlace F, A.globalQuadraticWeilPhase a v) = 1 := by
  obtain ⟨hfa, hpa⟩ := A.globalQuadraticGamma_product a
  obtain ⟨hf1, hp1⟩ := A.globalQuadraticGamma_product 1
  have hdiv : A.globalQuadraticWeilPhase a =
      A.globalQuadraticGamma a / A.globalQuadraticGamma 1 := rfl
  constructor
  · rw [hdiv]
    exact hfa.div hf1
  · rw [hdiv]
    simp only [Pi.div_apply]
    rw [finprod_div_distrib hfa hf1, hpa, hp1, div_one]

end DedekindZetaZeroFree.SArithmeticData

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.DyadicHilbertDefect
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]

private lemma odd_char (v : HeightOneSpectrum (𝓞 F)) (h : (2 : 𝓞 F) ∉ v.asIdeal) :
    ringChar (OddLocalResidue v) ≠ 2 := by
  classical
  intro hc
  have hu : IsUnit (2 : v.adicCompletionIntegers F) := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hv := (v.valuation_eq_one_iff_notMem (K := F)).mpr h
    change Valued.v (2 : v.adicCompletion F) = 1
    have he' : Valued.v (algebraMap F (v.adicCompletion F) (2 : F)) = _ :=
      v.valuedAdicCompletion_eq_valuation' (K := F) (2 : F)
    simpa only [map_ofNat] using he'.trans (by simpa only [map_ofNat] using hv)
  have hn := (hu.map (IsLocalRing.residue (v.adicCompletionIntegers F)))
  have hz : (2 : OddLocalResidue v) = 0 := (ringChar.spec _ 2).mpr (by rw [hc])
  rw [map_ofNat, hz] at hn
  exact not_isUnit_zero hn
private lemma symbol_embed (A : SArithmeticData F) (σ : F →+* ℂ)
    (v : HeightOneSpectrum (𝓞 F)) (a b : (v.adicCompletion F)ˣ) :
    A.finiteQuadraticHilbertCoefficient v a b =
      σ (((A.actualLocalSymbol v 2 (Or.inl rfl) a b : rootsOfUnity 2 F) : Fˣ) : F) := by
  let z := A.actualLocalSymbol v 2 (Or.inl rfl) a b
  have hz : (z.val.val : F) ^ 2 = 1 := by
    have h := (mem_rootsOfUnity 2 z.val).mp z.property
    exact congrArg Units.val h
  obtain h | h := sq_eq_one_iff.mp hz
  · have h1 : z = 1 := Subtype.ext (Units.ext h)
    change (if z = 1 then 1 else -1) = σ z.val.val
    rw [if_pos h1]
    simp only [h, map_one]
  · have h1 : z ≠ 1 := by
      intro h1
      have : (1 : F) = -1 := by simpa [h1] using h
      have : (2 : F) = 0 := by linear_combination this
      exact (two_ne_zero : (2 : F) ≠ 0) this
    change (if z = 1 then 1 else -1) = σ z.val.val
    rw [if_neg h1, h, map_neg, map_one]
private lemma sum_prod {I J : Type*} (f : I ⊕ J → ℂ) (h : ∀ i : I, f (Sum.inl i) = 1) :
    (∏ᶠ p : I ⊕ J, f p) = ∏ᶠ j : J, f (Sum.inr j) := by
  classical
  rw [← finprod_mem_range (f := f) (g := Sum.inr) Sum.inr_injective, finprod_mem_def]
  apply finprod_congr
  intro p
  rcases p with i | j
  · simp [Set.mulIndicator, h i]
  · simp [Set.mulIndicator]
private lemma phase_product (A : SArithmeticData F) (x : Fˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 F),
      A.finiteWeilPhase v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x)) = 1 ∧
    Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 F) =>
      A.finiteWeilPhase v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x)) := by
  have hp := A.globalQuadraticWeilPhase_product x
  have hs : ∀ w : InfinitePlace F, A.globalQuadraticWeilPhase x (Sum.inl w) = 1 := by
    intro w
    simp [globalQuadraticWeilPhase, globalQuadraticGamma, complexGamma]
  have hprod := sum_prod (A.globalQuadraticWeilPhase x) hs
  have heq (v : HeightOneSpectrum (𝓞 F)) :
      A.globalQuadraticWeilPhase x (Sum.inr v) =
        A.finiteWeilPhase v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x) := by
    rfl
  constructor
  · have hp2 := hprod.symm.trans hp.2
    simpa only [heq] using hp2
  · convert hp.1.comp_of_injective Sum.inr_injective using 1
    funext v
    exact (heq v).symm
 def rootMap (σ : F →+* ℂ) : rootsOfUnity 2 F →* ℂ :=
  σ.toMonoidHom.comp ((Units.coeHom F).comp (rootsOfUnity 2 F).subtype)
private lemma symbol_product (A : SArithmeticData F) (σ : F →+* ℂ) (x y : Fˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 F),
      σ (((A.actualLocalSymbol v 2 (Or.inl rfl)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom y) : rootsOfUnity 2 F) : Fˣ) : F)) = 1 ∧
    Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 F) =>
      σ (((A.actualLocalSymbol v 2 (Or.inl rfl)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom y) : rootsOfUnity 2 F) : Fˣ) : F)) := by
  classical
  let raw := fun v : HeightOneSpectrum (𝓞 F) =>
    ClassFieldTheory.GlobalHilbertPairingFamily.finiteFactor F
      (A.actualRawHilbert 2 (Or.inl rfl)) (A.actualHilbert_roots 2 (Or.inl rfl)) v x y
  have hp := ClassFieldTheory.finitePlaceAdicHilbertPairingFamily_productFormula
    F 2 (A.actualHilbert_roots 2 (Or.inl rfl))
  have hs : Function.HasFiniteMulSupport raw := hp.2.1 x y
  have hi : ∀ w : InfinitePlace F,
      ClassFieldTheory.globalInfinitePlaceHilbertSymbol F 2 w x y = 1 := by
    intro w
    simp [ClassFieldTheory.globalInfinitePlaceHilbertSymbol,
      InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place w)]
  have hr : (∏ᶠ v, raw v) = 1 := by
    simpa only [hi, Finset.prod_const_one, one_mul, raw, actualRawHilbert] using hp.2.2 x y
  have hs' := hs.fun_inv
  have hmap := (rootMap σ).map_finprod hs'
  have heq (v : HeightOneSpectrum (𝓞 F)) : (rootMap σ) ((raw v)⁻¹) =
      σ (((A.actualLocalSymbol v 2 (Or.inl rfl)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x)
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom y) : rootsOfUnity 2 F) : Fˣ) : F) := by
    rw [A.actualLocalSymbol_diagonal]
    rfl
  constructor
  · rw [finprod_inv_distrib, hr, inv_one, map_one] at hmap
    simpa only [heq] using hmap.symm
  · have hfin := hs'.fun_comp (rootMap σ).map_one
    simpa only [heq] using hfin
private lemma square_ratio {G : Type*} [CommGroup G] {a b : G} (h : IsSquare (a / b)) :
    ∃ t : G, a = b * t ^ 2 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  have : a / b = t ^ 2 := by simpa only [pow_two] using ht
  calc
    a = b * (a / b) := by simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    _ = b * t ^ 2 := by rw [this]
private lemma phase_class (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    {a b : (v.adicCompletion F)ˣ} (h : IsSquare (a / b)) :
    A.finiteWeilPhase v a = A.finiteWeilPhase v b := by
  obtain ⟨t, rfl⟩ := square_ratio h
  exact A.finiteWeilPhase_mul_sq v b t
private lemma square_class_one (v : HeightOneSpectrum (𝓞 F))
    {a : (v.adicCompletion F)ˣ} (h : IsSquare a) :
    QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) ((2 : ℕ+) : ℕ)).range a = 1 := by
  apply (QuotientGroup.eq_one_iff a).mpr
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by change t ^ 2 = a; simpa only [pow_two] using ht.symm⟩
private lemma symbol_sq (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    {a : (v.adicCompletion F)ˣ} (h : IsSquare a) (b : (v.adicCompletion F)ˣ) :
    A.actualLocalSymbol v 2 (Or.inl rfl) a b = 1 := by
  unfold actualLocalSymbol
  rw [square_class_one v h, map_one, MonoidHom.one_apply]
private lemma symbol_class (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    {a b c d : (v.adicCompletion F)ˣ} (ha : IsSquare (a / c)) (hb : IsSquare (b / d)) :
    A.actualLocalSymbol v 2 (Or.inl rfl) a b = A.actualLocalSymbol v 2 (Or.inl rfl) c d := by
  have hq {x y : (v.adicCompletion F)ˣ} (h : IsSquare (x / y)) :
      QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) ((2 : ℕ+) : ℕ)).range x =
        QuotientGroup.mk' (powMonoidHom (α := (v.adicCompletion F)ˣ) ((2 : ℕ+) : ℕ)).range y := by
    have hs := square_class_one v h
    rw [map_div] at hs
    exact div_eq_one.mp hs
  unfold actualLocalSymbol
  rw [hq ha, hq hb]
private lemma lift_product {I : Type*} (f : I → ℂ) (hf : ∀ i, f i ≠ 0)
    (hp : (∏ᶠ i, f i) = 1 ∧ Function.HasFiniteMulSupport f) :
    (∏ᶠ i, Units.mk0 (f i) (hf i)) = 1 ∧
    Function.HasFiniteMulSupport (fun i => Units.mk0 (f i) (hf i)) := by
  have hs : Function.HasFiniteMulSupport (fun i => Units.mk0 (f i) (hf i)) := by
    convert hp.2 using 1
    simp only [Function.HasFiniteMulSupport, Function.mulSupport, ne_eq, Units.ext_iff, Units.val_mk0, Units.val_one]
  constructor
  · apply Units.ext
    have hm := (Units.coeHom ℂ).map_finprod hs
    exact hm.trans hp.1
  · exact hs
private lemma phase_nonzero (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) : A.finiteWeilPhase v a ≠ 0 := by
  intro h
  have hh := A.finiteWeilPhase_norm v a
  rw [h, norm_zero] at hh
  exact zero_ne_one hh
private lemma symbol_nonzero (A : SArithmeticData F) (σ : F →+* ℂ)
    (v : HeightOneSpectrum (𝓞 F)) (a b : (v.adicCompletion F)ˣ) :
    σ (((A.actualLocalSymbol v 2 (Or.inl rfl) a b : rootsOfUnity 2 F) : Fˣ) : F) ≠ 0 :=
  (map_ne_zero σ).mpr (A.actualLocalSymbol v 2 (Or.inl rfl) a b).val.ne_zero
private lemma isolated_law (A : SArithmeticData F) (σ : F →+* ℂ)
    (v₀ : HeightOneSpectrum (𝓞 F)) (x y : Fˣ)
    (hx : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → v ≠ v₀ →
      IsSquare (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x))
    (hy : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → v ≠ v₀ →
      IsSquare (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom y)) :
    let xm := Units.map (algebraMap F (v₀.adicCompletion F)).toMonoidHom x
    let ym := Units.map (algebraMap F (v₀.adicCompletion F)).toMonoidHom y
    A.finiteWeilPhase v₀ xm * A.finiteWeilPhase v₀ ym =
      σ (((A.actualLocalSymbol v₀ 2 (Or.inl rfl) xm ym : rootsOfUnity 2 F) : Fˣ) : F) *
        A.finiteWeilPhase v₀ (xm * ym) := by
  classical
  let m := fun v : HeightOneSpectrum (𝓞 F) =>
    Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom
  let P := fun (z : Fˣ) (v : HeightOneSpectrum (𝓞 F)) =>
    Units.mk0 (A.finiteWeilPhase v (m v z)) (phase_nonzero A v _)
  let S := fun v : HeightOneSpectrum (𝓞 F) =>
    Units.mk0 (σ (((A.actualLocalSymbol v 2 (Or.inl rfl) (m v x) (m v y) :
      rootsOfUnity 2 F) : Fˣ) : F)) (symbol_nonzero A σ v _ _)
  have hp (z : Fˣ) : (∏ᶠ v, P z v) = 1 ∧ Function.HasFiniteMulSupport (P z) :=
    lift_product _ _ (phase_product A z)
  have hs : (∏ᶠ v, S v) = 1 ∧ Function.HasFiniteMulSupport S :=
    lift_product _ _ (symbol_product A σ x y)
  let D := fun v => (P x v * P y v) / (S v * P (x*y) v)
  have hd : (∏ᶠ v, D v) = 1 := by
    dsimp [D]
    change (∏ᶠ v, (P x * P y) v / (S * P (x*y)) v) = 1
    rw [finprod_div_distrib ((hp x).2.mul (hp y).2) (hs.2.mul (hp (x*y)).2)]
    simp only [Pi.mul_apply]
    rw [finprod_mul_distrib (hp x).2 (hp y).2,
      finprod_mul_distrib hs.2 (hp (x*y)).2, (hp x).1, (hp y).1, hs.1, (hp (x*y)).1]
    simp
  have off : ∀ v, v ≠ v₀ → D v = 1 := by
    intro v hv
    apply div_eq_one.mpr
    apply Units.ext
    change A.finiteWeilPhase v (m v x) * A.finiteWeilPhase v (m v y) =
      σ (((A.actualLocalSymbol v 2 (Or.inl rfl) (m v x) (m v y) : rootsOfUnity 2 F) : Fˣ) : F) *
        A.finiteWeilPhase v (m v (x*y))
    rw [map_mul]
    by_cases hv2 : (2 : 𝓞 F) ∈ v.asIdeal
    · obtain ⟨r, hr⟩ := hx v hv2 hv
      obtain ⟨t, ht⟩ := hy v hv2 hv
      have hphase {a : (v.adicCompletion F)ˣ} (h : IsSquare a) : A.finiteWeilPhase v a = 1 := by
        obtain ⟨s, hs⟩ := h
        rw [hs, ← pow_two, A.finiteWeilPhase_sq]
      rw [hphase (hx v hv2 hv), hphase (hy v hv2 hv),
        hphase ((hx v hv2 hv).mul (hy v hv2 hv)), symbol_sq A v (hx v hv2 hv)]
      simp
    · rw [← symbol_embed A σ]
      exact A.finiteWeilPhase_odd_hilbert_defect v (odd_char v hv2) _ _
  have hone : D v₀ = 1 := (finprod_eq_single D v₀ off).symm.trans hd
  have he := div_eq_one.mp hone
  have he' := congrArg Units.val he
  simpa only [P, S, m, Units.val_mul, Units.val_mk0, map_mul] using he'

theorem finiteWeilPhase_mul_dyadic (A : SArithmeticData F) (σ : F →+* ℂ)
    (v : HeightOneSpectrum (𝓞 F)) (hv : (2 : 𝓞 F) ∈ v.asIdeal)
    (a b : (v.adicCompletion F)ˣ) :
    A.finiteWeilPhase v a * A.finiteWeilPhase v b =
      σ (((A.actualLocalSymbol v 2 (Or.inl rfl) a b : rootsOfUnity 2 F) : Fˣ) : F) *
        A.finiteWeilPhase v (a * b) := by
  obtain ⟨x, hx, hxoff⟩ := weil_dyadic_squareclass_approximation F v hv a
  obtain ⟨y, hy, hyoff⟩ := weil_dyadic_squareclass_approximation F v hv b
  have h := isolated_law A σ v x y hxoff hyoff
  dsimp only at h
  have hab : IsSquare
      ((Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom x *
        Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom y) / (a*b)) := by
    simpa only [mul_div_mul_comm] using hx.mul hy
  rw [phase_class A v hx, phase_class A v hy, phase_class A v hab,
    symbol_class A v hx hy] at h
  exact h

end DedekindZetaZeroFree.SArithmeticData

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.NormalizedLocalIndicesAndProductFormula
section






open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.SArithmeticData

noncomputable section
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

open MeasureTheory Filter
open scoped ENNReal

local instance (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
local instance (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
private lemma normalizedHaar (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ μ : Measure (v.adicCompletion F), μ.IsAddHaarMeasure ∧
      μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1 ∧
      A.finiteTraceHaar v = ENNReal.ofReal (PoissonS.integerVolume F v) • μ := by
  let K := v.adicCompletion F
  letI : LocallyCompactSpace K :=
    (PoissonS.finite_components_locallyCompact F {v}).1 ⟨v, Finset.mem_singleton_self v⟩
  let μ₀ : Measure K := Measure.addHaar
  have hO : (v.adicCompletionIntegers F : Set K) = {x | ‖x‖ ≤ (1 : ℝ)} := by
    ext x
    exact ⟨norm_le_one_of_mem_adicCompletionIntegers v,
      mem_adicCompletionIntegers_of_norm_le_one v⟩
  have hp : 0 < μ₀ (v.adicCompletionIntegers F : Set K) := by
    rw [hO]
    apply IsOpen.measure_pos
    · simpa [Metric.closedBall, dist_zero_right] using
        IsUltrametricDist.isOpen_closedBall (0 : K) one_ne_zero
    · exact ⟨0, by simp⟩
  have hf : μ₀ (v.adicCompletionIntegers F : Set K) ≠ ⊤ := by
    rw [hO]
    have hc : IsCompact {x : K | ‖x‖ ≤ (1 : ℝ)} := by
      simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : K) (1 : ℝ)
    exact hc.measure_lt_top.ne
  refine ⟨(μ₀ (v.adicCompletionIntegers F : Set K))⁻¹ • μ₀, ?_, ?_, ?_⟩
  · exact Measure.IsAddHaarMeasure.smul μ₀ (ENNReal.inv_ne_zero.mpr hf)
      (ENNReal.inv_ne_top.mpr hp.ne')
  · simp [Measure.smul_apply, ENNReal.inv_mul_cancel hp.ne' hf]
  · simp only [finiteTraceHaar, div_eq_mul_inv, hO, smul_smul]
    rfl
private lemma cutoff_scale (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) (c : ℝ≥0∞)
    (a : (v.adicCompletion F)ˣ) (n : ℕ) :
    exteriorRawQuadraticCutoff v (c • μ) a n =
      (c.toReal : ℂ) * exteriorRawQuadraticCutoff v μ a n := by
  unfold exteriorRawQuadraticCutoff
  rw [Measure.restrict_smul, integral_smul_measure]
  simp [smul_eq_mul]
  ring

theorem finiteWeilCutoff_stabilizes (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) :
    A.FiniteQuadraticStabilizes v a :=
  A.finiteQuadratic_stabilizes v a

private lemma normalizedRatio_eventually (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ)
    (μ : Measure (v.adicCompletion F))
    (hμ : A.finiteTraceHaar v = ENNReal.ofReal (PoissonS.integerVolume F v) • μ) :
    ∀ᶠ n : ℕ in atTop,
      exteriorRawQuadraticCutoff v μ a n / exteriorRawQuadraticCutoff v μ 1 n =
        A.finiteWeilPhase v a := by
  have hc : (PoissonS.integerVolume F v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (PoissonS.integerVolume_pos F v).ne'
  have ha := A.finiteQuadraticCutoff_eventually_eq_gamma v a (A.finiteWeilCutoff_stabilizes v a)
  have h1 := A.finiteQuadraticCutoff_eventually_eq_gamma v 1 (A.finiteWeilCutoff_stabilizes v 1)
  filter_upwards [ha, h1] with n han h1n
  change exteriorRawQuadraticCutoff v (A.finiteTraceHaar v) a n = _ at han
  change exteriorRawQuadraticCutoff v (A.finiteTraceHaar v) 1 n = _ at h1n
  rw [hμ, cutoff_scale, ENNReal.toReal_ofReal (PoissonS.integerVolume_pos F v).le] at han h1n
  unfold finiteWeilPhase
  rw [← han, ← h1n, mul_div_mul_left _ _ hc]

def finiteWeilIndex (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletion F)ˣ) : Circle :=
  ⟨A.finiteWeilPhase v a, (mem_sphere_zero_iff_norm).2
    (A.finiteWeilPhase_norm v a)⟩

def infiniteWeilIndex (A : SArithmeticData F)
    (v : InfinitePlace F) (a : v.Completionˣ) : Circle :=
  ⟨A.complexWeilPhase v a, by simp [complexWeilPhase, complexGamma]⟩

private lemma quadCoeff (A : SArithmeticData F) (σ : F →+* ℂ)
    (v : HeightOneSpectrum (𝓞 F)) (a b : (v.adicCompletion F)ˣ) :
    A.finiteQuadraticHilbertCoefficient v a b =
      σ (((A.actualLocalSymbol v 2 (Or.inl rfl) a b : rootsOfUnity 2 F) : Fˣ) : F) := by
  let r := A.actualLocalSymbol v 2 (Or.inl rfl) a b
  have hr : (r : Fˣ) ∈ rootsOfUnity 2 F := r.property
  have hs : ((r : Fˣ) : F)^2 = 1 := by
    exact congrArg Units.val ((mem_rootsOfUnity 2 _).mp hr)
  change (if r = 1 then (1 : ℂ) else -1) = σ ((r : Fˣ) : F)
  rcases (sq_eq_one_iff).mp hs with h | h
  · have he : r = 1 := rootsOfUnity.coe_injective h
    rw [if_pos he, h, map_one]
  · have he : r ≠ 1 := by
      intro he
      have : (1 : F) = -1 := by simpa [he] using h
      exact (neg_ne_self.mpr (one_ne_zero : (1 : F) ≠ 0)) this.symm
    rw [if_neg he, h, map_neg, map_one]
private lemma oddOfNonDyadic (v : HeightOneSpectrum (𝓞 F))
    (hv : (2 : 𝓞 F) ∉ v.asIdeal) : ringChar (OddLocalResidue v) ≠ 2 := by
  let e : (𝓞 F ⧸ v.asIdeal) ≃+* OddLocalResidue v :=
    (finitePlaceIdealResidueEquivCompletion v).trans
      (IsLocalRing.ResidueField.mapEquiv (finitePlaceCompletionIntegerRingEquiv v))
  intro hc
  have hz : (2 : OddLocalResidue v) = 0 := by
    haveI : CharP (OddLocalResidue v) 2 := ringChar.of_eq hc
    exact CharP.cast_eq_zero _ 2
  have hq : (2 : 𝓞 F ⧸ v.asIdeal) = 0 := e.injective (by simpa only [map_ofNat, map_zero] using hz)
  exact hv ((Ideal.Quotient.eq_zero_iff_mem).mp hq)

theorem finiteWeilIndex_mul (A : SArithmeticData F) (σ : F →+* ℂ)
    (v : HeightOneSpectrum (𝓞 F)) (a b : (v.adicCompletion F)ˣ) :
    (A.finiteWeilIndex v a : ℂ) * (A.finiteWeilIndex v b : ℂ) =
      σ (((A.actualLocalSymbol v 2 (Or.inl rfl) a b : rootsOfUnity 2 F) : Fˣ) : F) *
        (A.finiteWeilIndex v (a * b) : ℂ) := by
  change A.finiteWeilPhase v a * A.finiteWeilPhase v b = _ * A.finiteWeilPhase v (a*b)
  by_cases hv : (2 : 𝓞 F) ∈ v.asIdeal
  · exact A.finiteWeilPhase_mul_dyadic σ v hv a b
  · rw [← quadCoeff]
    exact A.finiteWeilPhase_odd_hilbert_defect v (oddOfNonDyadic v hv) a b

theorem normalizedWeilIndex_product (A : SArithmeticData F) (a : Fˣ) :
    (∏ w : InfinitePlace F,
      A.infiniteWeilIndex w
        (Units.map (algebraMap F w.Completion).toMonoidHom a)) *
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        A.finiteWeilIndex v
          (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)) = 1 := by
  have hinf (w : InfinitePlace F) : A.infiniteWeilIndex w
      (Units.map (algebraMap F w.Completion).toMonoidHom a) = 1 := by
    apply Circle.ext
    simp [infiniteWeilIndex, complexWeilPhase, complexGamma]
  simp only [hinf, Finset.prod_const_one, one_mul]
  apply Circle.ext
  change Circle.coeHom (∏ᶠ v : HeightOneSpectrum (𝓞 F),
    A.finiteWeilIndex v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)) = 1
  rw [Circle.coeHom.map_finprod_of_injective Subtype.val_injective]
  have hp := (A.globalQuadraticWeilPhase_product a).2
  have hg : ∏ᶠ v : QuadraticGlobalPlace F, A.globalQuadraticWeilPhase a v =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), A.globalQuadraticWeilPhase a (Sum.inr v) := by
    rw [← finprod_mem_range Sum.inr_injective, ← finprod_mem_univ]
    apply finprod_mem_inter_mulSupport_eq'
    intro v hv
    cases v with
    | inl w =>
      exfalso
      apply hv
      simp [globalQuadraticWeilPhase, globalQuadraticGamma, complexGamma]
    | inr v => simp
  rw [hg] at hp
  change (∏ᶠ v : HeightOneSpectrum (𝓞 F),
    A.finiteWeilPhase v (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)) = 1
  simpa [finiteWeilPhase, globalQuadraticWeilPhase, globalQuadraticGamma] using hp

theorem finiteWeilIndex_exterior_unit (A : SArithmeticData F)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F))
    (hIv : I.val = v.asIdeal)
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v)
    (u : (v.adicCompletionIntegers F)ˣ) :
    A.finiteWeilIndex v
      (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) = 1 := by
  obtain ⟨μ, hhaar, hvol, hμ⟩ := normalizedHaar A v
  letI := hhaar
  have h := (normalizedRatio_eventually A v
    (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) μ hμ).and
      (A.exterior_raw_quadratic_ratio_unit_eventually I v hIv hgood hzero μ hvol u)
  obtain ⟨n, hn, h1⟩ := h.exists
  apply Circle.ext
  exact hn.symm.trans h1

theorem finiteWeilIndex_exterior_inv_generator
    (A : SArithmeticData F) (σ : F →+* ℂ)
    (hS : A.ContainsTraceBadPlaces) (B : Subgroup A.V)
    (I : A.Exterior) (v : HeightOneSpectrum (𝓞 F)) (hIv : I.val = v.asIdeal)
    (hgood : ¬ (ResidueTrace.rationalPrimeBelow v).val ∣ 6)
    (hzero : ResidueTrace.IsSelfDual v) (p : A.R) (hp : A.Generates I p)
    (a : Fˣ) (hap : (a : F) = (p : F)) (ha : A.IsAllowed B a) :
    (A.finiteWeilIndex v
        ((Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)⁻¹) : ℂ) =
      A.exteriorQuadraticGauss hS I v hIv p hp ∧
    A.exteriorQuadraticGauss hS I v hIv p hp =
      A.idealGauss σ hS I p hp 3 := by
  have he := A.exteriorQuadraticGauss_eq_idealGauss_three σ hS B I v hIv hgood hzero p hp a hap ha
  refine ⟨?_, he⟩
  obtain ⟨μ, hhaar, hvol, hμ⟩ := normalizedHaar A v
  letI := hhaar
  have h := (normalizedRatio_eventually A v
    ((Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)⁻¹) μ hμ).and
      (A.exterior_raw_quadratic_ratio_eq_gamma_three σ hS B I v hIv hgood hzero p hp a hap ha μ hvol)
  obtain ⟨n, hn, h1⟩ := h.exists
  exact (hn.symm.trans h1).trans he.symm

end
end DedekindZetaZeroFree.SArithmeticData

end
