-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0537
public import DZ436.P0534
public import DZ436.P0543
public import DZ436.P0526

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.CompactLocalFormRestriction
section







set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualFormLocalRestrictionCompact

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualFixedHaarCoreLocalizers
open KPContSectorLineL2Isometry
open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra
open KPContSectorFixedPushforwardSupport KPContSectorClosedLpSubspace

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "Q" => KPContActualCuspRadialFormComparison.Q_U F ζ hζ U R P H μG hμG hR realization
local notation "jU" => KPContActualCuspRadialFormComparison.j_U F ζ hζ U R P H μG hμG hR realization
local notation "qU" => KPContActualCuspRadialFormComparison.q_U F ζ hζ U R P H μG hμG hR realization
local notation "HU" => H_U F ζ hζ U R
local notation "ActualD" => KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization
local notation "ActualV" => KPContActualSectorCotangentL2.V F ζ hζ U R P H
local notation "BU" => KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR realization

theorem actual_coreTest_dense :
    DenseRange (KPContActualFormCutoffClosedProduct.graphTestLinear F ζ hζ U R P H μG hμG hR realization) := by
  intro w
  rw [mem_closure_iff_seq_limit]
  have hprops := kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H realization
  have hmem : (WithLp.linearEquiv 2 ℂ (HU × ActualV)) (w : WithLp 2 (HU × ActualV)) ∈ (ActualD).closure.graph := w.property
  obtain ⟨hv, hvv⟩ := (ActualD).closure.mem_graph_iff.mp hmem
  rw [WithLp.coe_linearEquiv] at hvv
  have hfd : closedGradientEmbedding ActualD w = (WithLp.ofLp (w : WithLp 2 (HU × ActualV))).1 := rfl
  have hu : closedGradientEmbedding ActualD w ∈ (ActualD).closure.domain := by
    rw [hfd, ← hvv.1]
    exact hv.property
  obtain ⟨s, hs1, hs2, -⟩ := hprops.form_core ⟨closedGradientEmbedding ActualD w, hu⟩
  refine ⟨fun n => KPContActualFormCutoffClosedProduct.graphTestLinear F ζ hζ U R P H μG hμG hR realization (s n),
    fun n => ⟨s n,rfl⟩, ?_⟩
  rw [tendsto_subtype_rng]
  have hw : (w : WithLp 2 (HU × ActualV)) =
      WithLp.toLp 2 (closedGradientEmbedding ActualD w,
        (ActualD).closure ⟨closedGradientEmbedding ActualD w, hu⟩) := by
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_toLp]
    apply Prod.ext
    · exact hfd.symm
    · rw [← hvv.2]
      congr 1
      exact Subtype.ext (hvv.1.trans hfd.symm)
  rw [hw]
  exact ((WithLp.prod_continuous_toLp 2 HU ActualV).tendsto _).comp (hs1.prodMk_nhds hs2)

private theorem gradient_adjoint_lift
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : H →ₗ.[ℂ] V) (hdense : Dense (D.domain : Set H)) (hclosable : D.IsClosable) :
    ∃ b : H →L[ℂ] ClosedGradientSpace D,
      (closedGradientEmbedding D).comp b = closedGradientResolvent D hclosable ∧ ‖b‖ ≤ 1 := by
  letI : CompleteSpace (ClosedGradientSpace D) := closedGradientSpace_complete D hclosable
  refine ⟨ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := ClosedGradientSpace D) (F := H)
    (closedGradientEmbedding D), rfl, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using closedGradientFriedrichsOperator_riesz_estimate D hdense hclosable f

instance form_complete : CompleteSpace Q :=
  (kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG U R hR P H realization).friedrichs.form_hilbert

theorem form_norm_sq (v : Q) : ‖v‖ ^ 2 = qU v + ‖jU v‖ ^ 2 := by
  change ‖v.val‖ ^ 2 = ‖v.val.snd‖ ^ 2 + ‖v.val.fst‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2, add_comm]

theorem formLift_exists : ∃ b : HU →L[ℂ] Q, (jU).comp b = BU ∧ ‖b‖ ≤ 1 := by
  have hdense :
      Dense ((KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR
        realization).domain : Set (KPContSectorClosedLpSubspace.H F ζ hζ R U)) :=
    (kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG U R hR P H
      realization).friedrichs.gradient_dense
  have hclosable :
      (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR
        realization).IsClosable :=
    (kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG U R hR P H
      realization).friedrichs.gradient_closable
  obtain ⟨b, hb1, hb2⟩ := gradient_adjoint_lift
    (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization)
    hdense hclosable
  exact ⟨b, hb1, hb2⟩

def b_U : HU →L[ℂ] Q :=
  Classical.choose (formLift_exists F ζ hζ U R P H μG hμG hR realization)

theorem b_U_properties :
    (jU).comp (b_U F ζ hζ U R P H μG hμG hR realization) = BU ∧
      ‖b_U F ζ hζ U R P H μG hμG hR realization‖ ≤ 1 :=
  Classical.choose_spec (formLift_exists F ζ hζ U R P H μG hμG hR realization)

variable (K : Set (X_U F ζ hζ U)) (hK : IsCompact K)

section

attribute [-instance] QuotientModule.Quotient.topologicalSpace
local instance : TopologicalSpace (H_K F ζ hζ U R P H K) :=
  (instNormedAddCommGroupHK F ζ hζ U R P H K).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance : AddCommMonoid (H_K F ζ hζ U R P H K) :=
  (instNormedAddCommGroupHK F ζ hζ U R P H K).toSeminormedAddCommGroup.toAddCommMonoid
local instance : TopologicalSpace (H_U F ζ hζ U R) :=
  (inferInstance : NormedAddCommGroup (H_U F ζ hζ U R)).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

def r_K : Q →L[ℂ] H_K F ζ hζ U R P H K :=
  (res_K F ζ hζ U R P H K hK.measurableSet).comp (jU)

def ChartFactorization (A : Localizers F ζ hζ U R P H K hK) : Prop :=
  ∃ L : ∀ i : Fin A.count, Q →L[ℂ]
      KPCubeGraphRellich.GraphSpace (A.chart i).n (A.chart i).a,
    (∀ i, (KPCubeGraphRellich.projection (A.chart i).n (A.chart i).a).comp (L i) =
      (A.T i).comp (jU)) ∧
    r_K F ζ hζ U R P H μG hμG hR realization K hK =
      ∑ i : Fin A.count, (A.Rmap i).comp
        ((KPCubeGraphRellich.projection (A.chart i).n (A.chart i).a).comp (L i))

 theorem actual_jet_add (n : ℕ) (a : ℝ) (f g : KPCubeAverage.Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    KPCubeGraphRellich.smoothJet n a (f + g) (hf.add hg) =
      KPCubeGraphRellich.smoothJet n a f hf + KPCubeGraphRellich.smoothJet n a g hg := by
  open KPCubeGraphRellich KPCubeAverage in
    rw [smoothJet, smoothJet, smoothJet, WithLp.ext_iff]
    simp only [WithLp.ofLp_toLp, WithLp.ofLp_add, Prod.mk_add_mk]
    refine Prod.ext ?_ ?_
    · rw [← MemLp.toLp_add (smooth_memLp n a f hf) (smooth_memLp n a g hg)]
    · rw [← WithLp.toLp_add, WithLp.ext_iff, WithLp.ofLp_toLp]
      funext j
      simp only [Pi.add_apply]
      rw [← MemLp.toLp_add (smooth_coordinate_memLp n a f hf j)
        (smooth_coordinate_memLp n a g hg j)]
      apply MemLp.toLp_congr
      apply Filter.EventuallyEq.of_eq
      funext x
      simp only [coordinateDerivative, Pi.add_apply]
      rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
        ContinuousLinearMap.add_apply]

 theorem actual_jet_smul (n : ℕ) (a : ℝ) (f : KPCubeAverage.Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℂ) :
    KPCubeGraphRellich.smoothJet n a (c • f) (hf.const_smul c) =
      c • KPCubeGraphRellich.smoothJet n a f hf := by
  open KPCubeGraphRellich KPCubeAverage in
    rw [smoothJet, smoothJet, WithLp.ext_iff]
    simp only [WithLp.ofLp_toLp, WithLp.ofLp_smul, Prod.smul_mk]
    refine Prod.ext ?_ ?_
    · rw [← MemLp.toLp_const_smul c (smooth_memLp n a f hf)]
    · rw [← WithLp.toLp_smul, WithLp.ext_iff, WithLp.ofLp_toLp]
      funext j
      simp only [Pi.smul_apply]
      rw [← MemLp.toLp_const_smul c (smooth_coordinate_memLp n a f hf j)]
      apply MemLp.toLp_congr
      apply Filter.EventuallyEq.of_eq
      funext x
      simp only [coordinateDerivative, Pi.smul_apply]
      rw [fderiv_const_smul (hf.differentiable (by simp) x) c, ContinuousLinearMap.smul_apply]

 theorem actual_jet_congr (n : ℕ) (a : ℝ) (f g : KPCubeAverage.Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h : f = g) :
    KPCubeGraphRellich.smoothJet n a f hf = KPCubeGraphRellich.smoothJet n a g hg := by
  subst g
  rfl

 theorem actualLocalCoefficient_add (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (f g : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) :
    actualLocalCoefficient F ζ hζ U R P H K hK A i (f + g) =
      actualLocalCoefficient F ζ hζ U R P H K hK A i f +
        actualLocalCoefficient F ζ hζ U R P H K hK A i g := by
  funext x
  simp only [actualLocalCoefficient, map_add, Pi.add_apply, Submodule.coe_add]
  exact mul_add _ _ _

 theorem actualLocalCoefficient_smul (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (c : ℂ) (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) :
    actualLocalCoefficient F ζ hζ U R P H K hK A i (c • f) =
      c • actualLocalCoefficient F ζ hζ U R P H K hK A i f := by
  funext x
  simp only [actualLocalCoefficient, map_smul, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul]
  ring

def actualCoreJet (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count) :
    KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H →ₗ[ℂ]
      KPCubeGraphRellich.GraphSpace (A.chart i).n (A.chart i).a where
  toFun f := ⟨KPCubeGraphRellich.smoothJet (A.chart i).n (A.chart i).a
    (actualLocalCoefficient F ζ hζ U R P H K hK A i f)
    (actualLocalCoefficient_smooth F ζ hζ U R P H μG hμG hR realization K hK A i f),
      Submodule.le_topologicalClosure _ ((KPCubeGraphRellich.mem_smoothSubspace_iff _ _ _).mpr ⟨_,_,rfl⟩)⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [Submodule.coe_add]
    have hf := actualLocalCoefficient_smooth F ζ hζ U R P H μG hμG hR realization K hK A i f
    have hg := actualLocalCoefficient_smooth F ζ hζ U R P H μG hμG hR realization K hK A i g
    exact (actual_jet_congr _ _ _ _ _ (hf.add hg)
      (actualLocalCoefficient_add F ζ hζ U R P H K hK A i f g)).trans
        (actual_jet_add _ _ _ _ hf hg)
  map_smul' c f := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply]
    have hf := actualLocalCoefficient_smooth F ζ hζ U R P H μG hμG hR realization K hK A i f
    exact (actual_jet_congr _ _ _ _ _ (hf.const_smul c)
      (actualLocalCoefficient_smul F ζ hζ U R P H K hK A i c f)).trans
        (actual_jet_smul _ _ _ hf c)

include μG hμG hR realization in
private theorem actual_test_representative (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) :
    ∃ s : BorelL2Sections F ζ hζ U R P H,
      sectorLineIsometry F ζ hζ U R P H (KPContActualSectorTestEmbeddings.iota f) = mk F ζ hζ U R P H s ∧
      s.val = KPContActualSectorSmoothTestModules.scalarSections f := by
  have hprops := kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization
  have hcont := (kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG U R hR P H realization).embeddings.scalar_continuous f
  let fB : BorelL2Scalars F ζ hζ U R := ⟨KPContActualSectorSmoothTestModules.scalarCovered f, hcont.measurable, KPContActualSectorTestEmbeddings.scalar_memLp f⟩
  let s := borelS F ζ hζ U R P H fB
  refine ⟨s, ?_, ?_⟩
  · have he : scalarEmbedding F ζ hζ U R P H fB = KPContActualSectorTestEmbeddings.iota f := by
      apply Subtype.ext
      rw [scalarEmbedding_coe]
      rfl
    rw [← he]
    exact sectorLineIsometry_toSector F ζ hζ U R P H fB
  · exact hprops.covered_realization f

private theorem actualCoreJet_projection_test (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) :
    (KPCubeAverage.smooth_memLp (A.chart i).n (A.chart i).a
      (actualLocalCoefficient F ζ hζ U R P H K hK A i f)
      (actualLocalCoefficient_smooth F ζ hζ U R P H μG hμG hR realization K hK A i f)).toLp _ = A.T i (KPContActualSectorTestEmbeddings.iota f) := by
  obtain ⟨s,hs,hsval⟩ := actual_test_representative F ζ hζ U R P H μG hμG hR realization f
  apply Lp.ext
  have ht := A.T_formula i (KPContActualSectorTestEmbeddings.iota f) s hs
  have hg := (KPCubeAverage.smooth_memLp (A.chart i).n (A.chart i).a
      (actualLocalCoefficient F ζ hζ U R P H K hK A i f)
      (actualLocalCoefficient_smooth F ζ hζ U R P H μG hμG hR realization K hK A i f)).coeFn_toLp
  filter_upwards [ht,hg] with x htx hgx
  rw [hgx, htx]
  rw [hsval]
  rfl

theorem actual_form_graph_lift (A : Localizers F ζ hζ U R P H K hK) :
    ∃ L : ∀ i : Fin A.count, Q →L[ℂ]
        KPCubeGraphRellich.GraphSpace (A.chart i).n (A.chart i).a,
      ∀ i, (KPCubeGraphRellich.projection (A.chart i).n (A.chart i).a).comp (L i) =
        (A.T i).comp (jU) := by
  obtain ⟨C,hC,hbound⟩ := actual_smooth_jet_bound F ζ hζ U R P H μG hμG hR realization K hK A
  have hext : ∀ i : Fin A.count, ∃ L : Q →L[ℂ] KPCubeGraphRellich.GraphSpace (A.chart i).n (A.chart i).a,
      (KPCubeGraphRellich.projection (A.chart i).n (A.chart i).a).comp L = (A.T i).comp (jU) := by
    intro i
    obtain ⟨L,-,-,hL⟩ := KPLocalizedFormGraph.dense_bounded_extension
      (KPContActualFormCutoffClosedProduct.graphTestLinear F ζ hζ U R P H μG hμG hR realization)
      (actual_coreTest_dense F ζ hζ U R P H μG hμG hR realization)
      (actualCoreJet F ζ hζ U R P H μG hμG hR realization K hK A i)
      (C i) (hC i) (hbound i)
      (KPCubeGraphRellich.projection (A.chart i).n (A.chart i).a)
      ((A.T i).comp (jU)) (by
        intro f
        change (KPCubeAverage.smooth_memLp (A.chart i).n (A.chart i).a
          (actualLocalCoefficient F ζ hζ U R P H K hK A i f)
          (actualLocalCoefficient_smooth F ζ hζ U R P H μG hμG hR realization K hK A i f)).toLp _ =
            A.T i (KPContActualSectorTestEmbeddings.iota f)
        exact actualCoreJet_projection_test F ζ hζ U R P H μG hμG hR realization K hK A i f)
    exact ⟨L,hL⟩
  choose L hL using hext
  exact ⟨L,hL⟩

theorem restriction_factorization (A : Localizers F ζ hζ U R P H K hK) :
    ChartFactorization F ζ hζ U R P H μG hμG hR realization K hK A := by
  obtain ⟨L, hL⟩ := actual_form_graph_lift F ζ hζ U R P H μG hμG hR realization K hK A
  refine ⟨L, hL, ?_⟩
  simp_rw [hL]
  apply ContinuousLinearMap.ext
  intro u
  have hrec := congrArg (fun T : HU →L[ℂ] H_K F ζ hζ U R P H K => T (jU u)) A.reconstruction
  simpa [r_K, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply] using hrec

theorem restriction_isCompactOperator :
    IsCompactOperator (r_K F ζ hζ U R P H μG hμG hR realization K hK) := by
  obtain ⟨A⟩ :=
    kp_cont_actual_fixed_haar_core_localizers F ζ hζ μG hμG U R hR P H realization K hK
  obtain ⟨L, _, hfactor⟩ :=
    restriction_factorization F ζ hζ U R P H μG hμG hR realization K hK A
  rw [hfactor]
  apply (compactOperator (RingHom.id ℂ) _ _).sum_mem
  intro i _
  have hJ := KPCubeGraphRellich.projection_isCompactOperator
    (A.chart i).n (A.chart i).positive_n (A.chart i).a (A.chart i).positive_a
  have hJL : IsCompactOperator
      ((KPCubeGraphRellich.projection (A.chart i).n (A.chart i).a).comp (L i)) :=
    hJ.comp_clm (L i)
  exact hJL.continuous_comp (A.Rmap i).continuous

theorem restriction_closedBall_isCompact :
    IsCompact (closure (r_K F ζ hζ U R P H μG hμG hR realization K hK ''
      Metric.closedBall (0 : Q) 1)) := by
  obtain ⟨K₀, hK₀, hsub⟩ :=
    (restriction_isCompactOperator F ζ hζ U R P H μG hμG hR realization K hK).image_closedBall_subset_compact 1
  exact hK₀.closure_of_subset hsub

def SmoothScalar (ρ : X_U F ζ hζ U → ℂ) : Prop :=
  Continuous ρ ∧ ∀ a : KPContActualSectorSmoothTestModules.ActualChart (U := U) (H := H),
    KPContActualSectorSmoothTestModules.SmoothOnLift a
      (fun x => ρ (KPContCotangentOverlapRationalBranches.q a x.val))

section BoundedMultiplier
variable (ρ : X_U F ζ hζ U → ℂ) (hρ : Continuous ρ) (B : ℝ) (hB : 0 ≤ B)
variable (hbρ : ∀ x, ‖ρ x‖ ≤ B)
 def weight (x : CoveredSpherical F ζ hζ U) : ℂ := ρ (q F ζ hζ U x)
include hρ in
private theorem weight_cont : Continuous (weight F ζ hζ U ρ) :=
  hρ.comp (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U)
include hρ B hbρ in
 theorem mulMem (f : CoveredL2 F ζ hζ R U) :
    MemLp (fun x => weight F ζ hζ U ρ x * f x) 2 (coveredMeasure F ζ hζ R U) := by
  have hm : AEStronglyMeasurable (weight F ζ hζ U ρ) (coveredMeasure F ζ hζ R U) :=
    (weight_cont F ζ hζ U ρ hρ).measurable.aestronglyMeasurable
  exact (memLp_top_of_bound hm B (Filter.Eventually.of_forall fun x => hbρ _)).mul (Lp.memLp f)
 def mulLinear : CoveredL2 F ζ hζ R U →ₗ[ℂ] CoveredL2 F ζ hζ R U where
  toFun f := (mulMem F ζ hζ U R ρ hρ B hbρ f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(mulMem F ζ hζ U R ρ hρ B hbρ (f+g)).coeFn_toLp,
      (mulMem F ζ hζ U R ρ hρ B hbρ f).coeFn_toLp, (mulMem F ζ hζ U R ρ hρ B hbρ g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((mulMem F ζ hζ U R ρ hρ B hbρ f).toLp _) ((mulMem F ζ hζ U R ρ hρ B hbρ g).toLp _)]
      with x h1 h2 h3 h4 h5
    simp only [h1,h5,Pi.add_apply,h2,h3,h4,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(mulMem F ζ hζ U R ρ hρ B hbρ (c • f)).coeFn_toLp,
      (mulMem F ζ hζ U R ρ hρ B hbρ f).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((mulMem F ζ hζ U R ρ hρ B hbρ f).toLp _)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply,h1,h4,Pi.smul_apply,h2,h3,smul_eq_mul,mul_left_comm]
 def mulCLM : CoveredL2 F ζ hζ R U →L[ℂ] CoveredL2 F ζ hζ R U := by
  refine (mulLinear F ζ hζ U R ρ hρ B hbρ).mkContinuous B ?_
  intro f
  change ‖(mulMem F ζ hζ U R ρ hρ B hbρ f).toLp _‖ ≤ B * ‖f‖
  rw [Lp.norm_toLp,Lp.norm_def]
  have hh : eLpNorm (fun x => weight F ζ hζ U ρ x * f x) 2 (coveredMeasure F ζ hζ R U) ≤
      ENNReal.ofReal B * eLpNorm f 2 (coveredMeasure F ζ hζ R U) := by
    calc _ ≤ eLpNorm (fun x => (B : ℂ) * f x) 2 (coveredMeasure F ζ hζ R U) := by
           apply eLpNorm_mono (mulMem F ζ hζ U R ρ hρ B hbρ f).aestronglyMeasurable
           intro x
           rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
           exact mul_le_mul_of_nonneg_right (hbρ _) (norm_nonneg _)
         _ = _ := by
           change eLpNorm ((B : ℂ) • (fun x => f x)) 2 (coveredMeasure F ζ hζ R U) = _
           rw [eLpNorm_const_smul, ← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := B)) (Lp.memLp f).eLpNorm_ne_top) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at hr
  exact hr
include hρ B hB hbρ in
private theorem mulCLM_ae (f : CoveredL2 F ζ hζ R U) :
    mulCLM F ζ hζ U R ρ hρ B hB hbρ f =ᵐ[coveredMeasure F ζ hζ R U]
      (fun x => weight F ζ hζ U ρ x * f x) :=
  (mulMem F ζ hζ U R ρ hρ B hbρ f).coeFn_toLp
include hρ B hB hbρ in
 theorem mulCLM_mem (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) :
    mulCLM F ζ hζ U R ρ hρ B hB hbρ u.val ∈ KPContSectorClosedLpSubspace.H F ζ hζ R U := by
  rw [mem_H_iff]
  intro ε
  have ha := mulCLM_ae F ζ hζ U R ρ hρ B hB hbρ u.val
  have haz := (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε).quasiMeasurePreserving.ae ha
  have hu := (mem_H_iff F ζ hζ R U u.val).mp u.property ε
  filter_upwards [ha,haz,hu] with x h1 h2 h3
  change mulCLM F ζ hζ U R ρ hρ B hB hbρ u.val (z F ζ hζ U ε x) =
    (chi F ζ hζ ε : ℂ) * mulCLM F ζ hζ U R ρ hρ B hB hbρ u.val x
  rw [h2,h1]
  have hw : weight F ζ hζ U ρ (z F ζ hζ U ε x) = weight F ζ hζ U ρ x := by rw [weight,weight,q_z]
  change u.val (z F ζ hζ U ε x) = (chi F ζ hζ ε : ℂ) * u.val x at h3
  rw [hw,h3,mul_left_comm]
 def sectorCLM : KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ] KPContSectorClosedLpSubspace.H F ζ hζ R U :=
  (((mulCLM F ζ hζ U R ρ hρ B hB hbρ).comp (KPContSectorClosedLpSubspace.H F ζ hζ R U).subtypeL).codRestrict
    (KPContSectorClosedLpSubspace.H F ζ hζ R U) (mulCLM_mem F ζ hζ U R ρ hρ B hB hbρ))

private theorem scalar_mask_formula (K : Set (X_U F ζ hζ U)) (hK : MeasurableSet K)
    (s : BorelL2Sections F ζ hζ U R P H) :
    (scalarRepresentative F ζ hζ U R P H (mask F ζ hζ U R P H K hK s).val).val =
      (fun x => K.indicator (fun _ => (scalarRepresentative F ζ hζ U R P H s.val).val x)
        (q F ζ hζ U x)) := by
  let g := scalarRepresentative F ζ hζ U R P H s.val
  let gK : GenuineCoveredScalars F ζ hζ U := ⟨fun x =>
    K.indicator (fun _ => g.val x) (q F ζ hζ U x), by
      intro ε x
      change K.indicator (fun _ => g.val (z F ζ hζ U ε x)) (q F ζ hζ U (z F ζ hζ U ε x)) =
        (chi F ζ hζ ε : ℂ) * K.indicator (fun _ => g.val x) (q F ζ hζ U x)
      rw [q_z]
      by_cases hx : q F ζ hζ U x ∈ K
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        exact g.property ε x
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        simp⟩
  have hg : S F ζ hζ U R P H g = s.val := (S F ζ hζ U R P H).apply_symm_apply s.val
  have he : S F ζ hζ U R P H gK = (mask F ζ hζ U R P H K hK s).val := by
    funext i
    apply Subtype.ext
    funext x
    rw [S_apply, mask_val_apply]
    change K.indicator (fun _ => g.val (Quotient.mk _ (x,(H.atlas U).representative i)))
      (q F ζ hζ U (Quotient.mk _ (x,(H.atlas U).representative i))) = _
    rw [q_mk]
    change K.indicator (fun _ => g.val (Quotient.mk _ (x,(H.atlas U).representative i)))
      (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i) (Quotient.mk _ x)) = _
    rw [← (H.atlas U).components_formula]
    have hxg := congrArg (fun t => (t i).val x) hg
    rw [S_apply] at hxg
    rw [hxg]
  have hback := congrArg (S F ζ hζ U R P H).symm he
  rw [LinearEquiv.symm_apply_apply] at hback
  exact congrArg (fun f : GenuineCoveredScalars F ζ hζ U => f.val) hback.symm

include hρ B hB hbρ in
theorem bounded_multiplier_exists : ∃ M : H_U F ζ hζ U R →L[ℂ] H_U F ζ hζ U R,
    ∀ u, ((M u).val : CoveredSpherical F ζ hζ U → ℂ) =ᵐ[coveredMeasure F ζ hζ R U]
      (fun x => ρ (q F ζ hζ U x) * u.val x) := by
  refine ⟨sectorCLM F ζ hζ U R ρ hρ B hB hbρ, ?_⟩
  intro u
  exact mulCLM_ae F ζ hζ U R ρ hρ B hB hbρ u.val

theorem restriction_mask_ae (K : Set (X_U F ζ hζ U)) (hK : MeasurableSet K)
    (u : H_U F ζ hζ U R) :
    (((sectorLineIsometry F ζ hζ U R P H).symm
      (zeroExtension F ζ hζ U R P H K hK (res_K F ζ hζ U R P H K hK u))).val :
        CoveredSpherical F ζ hζ U → ℂ) =ᵐ[coveredMeasure F ζ hζ R U]
      (fun x => K.indicator (fun _ => u.val x) (q F ζ hζ U x)) := by
  obtain ⟨s,hs⟩ := @Submodule.Quotient.mk_surjective ℂ (BorelL2Sections F ζ hζ U R P H)
    inferInstance inferInstance inferInstance (nullSections F ζ hζ U R P H)
      (sectorLineIsometry F ζ hζ U R P H u)
  change mk F ζ hζ U R P H s = sectorLineIsometry F ζ hζ U R P H u at hs
  have hus : (sectorLineIsometry F ζ hζ U R P H).symm (mk F ζ hζ U R P H s) = u := by
    rw [hs, LinearIsometryEquiv.symm_apply_apply]
  have hm : zeroExtension F ζ hζ U R P H K hK (res_K F ζ hζ U R P H K hK u) =
      mk F ζ hζ U R P H (mask F ζ hζ U R P H K hK s) := by
    change zeroExtension F ζ hζ U R P H K hK
      (lineRestriction F ζ hζ U R P H K hK (sectorLineIsometry F ζ hζ U R P H u)) = _
    rw [← hs,lineRestriction_mk]
    rfl
  rw [hm]
  have ha := (representative_memLp F ζ hζ U R P H (mask F ζ hζ U R P H K hK s)).coeFn_toLp
  have hb := (representative_memLp F ζ hζ U R P H s).coeFn_toLp
  rw [← sectorLineIsometry_symm_mk, hus] at hb
  rw [sectorLineIsometry_symm_mk]
  filter_upwards [ha,hb] with x hax hbx
  rw [hax]
  rw [congrFun (scalar_mask_formula F ζ hζ U R P H K hK s) x]
  by_cases hx : q F ζ hζ U x ∈ K
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hbx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
end BoundedMultiplier

variable (ρ : X_U F ζ hζ U → ℂ)

structure MultiplierData where
  M_ρ : HU →L[ℂ] HU
  m_ρ_K : H_K F ζ hζ U R P H (tsupport ρ) →L[ℂ] HU
  global_formula : ∀ u : HU,
    ((M_ρ u).val : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U → ℂ)
      =ᵐ[KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U]
        (fun x => ρ (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) * u.val x)
  localized_formula : ∀ v : H_K F ζ hζ U R P H (tsupport ρ),
    ((m_ρ_K v).val : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U → ℂ)
      =ᵐ[KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U]
        (fun x => ρ (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) *
          (((sectorLineIsometry F ζ hζ U R P H).symm
            (zeroExtension F ζ hζ U R P H (tsupport ρ)
              (isClosed_tsupport ρ).measurableSet v)).val x))
  multiplication_factor : M_ρ = m_ρ_K.comp
    (res_K F ζ hζ U R P H (tsupport ρ) (isClosed_tsupport ρ).measurableSet)

  resolvent_factor : ∀ hρ : HasCompactSupport ρ,
    M_ρ.comp BU = m_ρ_K.comp
      ((r_K F ζ hζ U R P H μG hμG hR realization (tsupport ρ) hρ).comp
        (b_U F ζ hζ U R P H μG hμG hR realization))
  localized_compact : IsCompactOperator (M_ρ.comp BU)

theorem multiplierData_nonempty (hρ : SmoothScalar F ζ hζ U R P H ρ)
    (hcρ : HasCompactSupport ρ) :
    Nonempty (MultiplierData F ζ hζ U R P H μG hμG hR realization ρ) := by
  have hbdd : BddAbove (Set.range (fun x : X_U F ζ hζ U => ‖ρ x‖)) :=
    hρ.1.norm.bddAbove_range_of_hasCompactSupport hcρ.norm
  let B : ℝ := max 1 (sSup (Set.range (fun x : X_U F ζ hζ U => ‖ρ x‖)))
  have hB : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  have hbρ : ∀ x : X_U F ζ hζ U, ‖ρ x‖ ≤ B := fun x =>
    le_trans (le_csSup hbdd ⟨x, rfl⟩) (le_max_right _ _)
  obtain ⟨M, hM⟩ := bounded_multiplier_exists F ζ hζ U R ρ hρ.1 B hB hbρ
  let ext : H_K F ζ hζ U R P H (tsupport ρ) →L[ℂ] HU :=
    LinearMap.mkContinuous
      (((sectorLineIsometry F ζ hζ U R P H).symm.toLinearEquiv.toLinearMap).comp
        (zeroExtension F ζ hζ U R P H (tsupport ρ) (isClosed_tsupport ρ).measurableSet))
      1 (fun v => by
        rw [LinearMap.comp_apply, one_mul]
        change ‖(sectorLineIsometry F ζ hζ U R P H).symm
          ((zeroExtension F ζ hζ U R P H (tsupport ρ) (isClosed_tsupport ρ).measurableSet) v)‖ ≤ ‖v‖
        rw [LinearIsometryEquiv.norm_map, zeroExtension_norm])
  let m : H_K F ζ hζ U R P H (tsupport ρ) →L[ℂ] HU := M.comp ext
  have hext_apply : ∀ v : H_K F ζ hζ U R P H (tsupport ρ),
      ext v = (sectorLineIsometry F ζ hζ U R P H).symm
        (zeroExtension F ζ hζ U R P H (tsupport ρ) (isClosed_tsupport ρ).measurableSet v) :=
    fun _ => rfl
  have hglob : ∀ u : HU, ((M u).val : CoveredSpherical F ζ hζ U → ℂ)
      =ᵐ[coveredMeasure F ζ hζ R U] (fun x => ρ (q F ζ hζ U x) * u.val x) := fun u => hM u
  have hloc : ∀ v : H_K F ζ hζ U R P H (tsupport ρ),
      ((m v).val : CoveredSpherical F ζ hζ U → ℂ)
      =ᵐ[coveredMeasure F ζ hζ R U]
        (fun x => ρ (q F ζ hζ U x) *
          (((sectorLineIsometry F ζ hζ U R P H).symm
            (zeroExtension F ζ hζ U R P H (tsupport ρ)
              (isClosed_tsupport ρ).measurableSet v)).val x)) := by
    intro v
    have h := hM (ext v)
    rw [hext_apply v] at h
    change ((M (ext v)).val : CoveredSpherical F ζ hζ U → ℂ)
      =ᵐ[coveredMeasure F ζ hζ R U]
        (fun x => ρ (q F ζ hζ U x) *
          (((sectorLineIsometry F ζ hζ U R P H).symm
            (zeroExtension F ζ hζ U R P H (tsupport ρ)
              (isClosed_tsupport ρ).measurableSet v)).val x))
    exact h
  have hmul : M = m.comp
      (res_K F ζ hζ U R P H (tsupport ρ) (isClosed_tsupport ρ).measurableSet) := by
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    rw [Lp.ext_iff]
    have h1 := hM u
    have h2 := hM (ext (res_K F ζ hζ U R P H (tsupport ρ)
      (isClosed_tsupport ρ).measurableSet u))
    have h3 := restriction_mask_ae F ζ hζ U R P H (tsupport ρ)
      (isClosed_tsupport ρ).measurableSet u
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hext_apply] at hx2
    show (M u).val x = (M (ext (res_K F ζ hζ U R P H (tsupport ρ)
      (isClosed_tsupport ρ).measurableSet u))).val x
    rw [hext_apply]
    rw [hx1, hx2, hx3]
    by_cases hx : q F ζ hζ U x ∈ tsupport ρ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, mul_zero, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hres : ∀ hc : HasCompactSupport ρ, M.comp BU = m.comp
      ((r_K F ζ hζ U R P H μG hμG hR realization (tsupport ρ) hc).comp
        (b_U F ζ hζ U R P H μG hμG hR realization)) := by
    intro hc
    rw [hmul, r_K]
    have hresK : res_K F ζ hζ U R P H (tsupport ρ) hc.measurableSet =
        res_K F ζ hζ U R P H (tsupport ρ) (isClosed_tsupport ρ).measurableSet :=
      congrArg (fun pr => res_K F ζ hζ U R P H (tsupport ρ) pr)
        (Subsingleton.elim hc.measurableSet (isClosed_tsupport ρ).measurableSet)
    rw [hresK]
    simp only [ContinuousLinearMap.comp_assoc,
      (b_U_properties F ζ hζ U R P H μG hμG hR realization).1]
  refine ⟨⟨M, m, hglob, hloc, hmul, hres, ?_⟩⟩
  rw [hres hcρ]
  exact ((restriction_isCompactOperator F ζ hζ U R P H μG hμG hR realization
    (tsupport ρ) hcρ).comp_clm (b_U F ζ hζ U R P H μG hμG hR realization)).continuous_comp
      m.continuous

structure Properties : Prop where
  form_norm : ∀ v : Q, ‖v‖ ^ 2 = qU v + ‖jU v‖ ^ 2
  form_lift : (jU).comp (b_U F ζ hζ U R P H μG hμG hR realization) = BU ∧
    ‖b_U F ζ hζ U R P H μG hμG hR realization‖ ≤ 1
  finite_factorization : ∀ (K : Set (X_U F ζ hζ U)) (hK : IsCompact K)
      (A : Localizers F ζ hζ U R P H K hK),
    ChartFactorization F ζ hζ U R P H μG hμG hR realization K hK A
  compact_restriction : ∀ (K : Set (X_U F ζ hζ U)) (hK : IsCompact K),
    IsCompactOperator (r_K F ζ hζ U R P H μG hμG hR realization K hK)
  compact_unit_ball : ∀ (K : Set (X_U F ζ hζ U)) (hK : IsCompact K),
    IsCompact (closure (r_K F ζ hζ U R P H μG hμG hR realization K hK ''
      Metric.closedBall (0 : Q) 1))
  localized_resolvent : ∀ ρ : X_U F ζ hζ U → ℂ,
    SmoothScalar F ζ hζ U R P H ρ → HasCompactSupport ρ →
      Nonempty (MultiplierData F ζ hζ U R P H μG hμG hR realization ρ)

end

end DedekindZetaZeroFree.KPContActualFormLocalRestrictionCompact

namespace DedekindZetaZeroFree

theorem kp_cont_actual_form_local_restriction_compact
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualFormLocalRestrictionCompact.Properties F ζ hζ U R P H μG hμG hR realization := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v => KPContActualFormLocalRestrictionCompact.form_norm_sq F ζ hζ U R P H μG hμG hR realization v
  · exact KPContActualFormLocalRestrictionCompact.b_U_properties F ζ hζ U R P H μG hμG hR realization
  · exact fun K hK A => KPContActualFormLocalRestrictionCompact.restriction_factorization F ζ hζ U R P H μG hμG hR realization K hK A
  · exact fun K hK => KPContActualFormLocalRestrictionCompact.restriction_isCompactOperator F ζ hζ U R P H μG hμG hR realization K hK
  · exact fun K hK => KPContActualFormLocalRestrictionCompact.restriction_closedBall_isCompact F ζ hζ U R P H μG hμG hR realization K hK
  · exact fun ρ hρ hcρ => KPContActualFormLocalRestrictionCompact.multiplierData_nonempty F ζ hζ U R P H μG hμG hR realization ρ hρ hcρ

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.IMSIdentity
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualFormIMSIdentity

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings
open KPContActualSectorTestDifferentialDescent
open KPContActualSquareEndPartition KPContSectorLineL2Isometry

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

abbrev Index := Option (CuspIndex F ζ hζ U R P H)

def cutoff {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T) :
    Index F ζ hζ U R P H → Cutoff F ζ hζ U R P H
  | none => partition.χ₀
  | some c => partition.χ c

def sectorMultiplier {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T) :
    (i : Index F ζ hζ U R P H) →
      SectorMultiplier F ζ hζ U R P H (cutoff F ζ hζ U R P H partition i)
  | none => partition.core_multiplier
  | some c => partition.cusp_multiplier c

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "D" => KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization

abbrev Q_U := ClosedGradientSpace D

abbrev j_U : Q_U F ζ hζ U R P H μG hμG hR realization →L[ℂ]
    KPContSectorClosedLpSubspace.H F ζ hζ R U := closedGradientEmbedding D

abbrev closedGradient : Q_U F ζ hζ U R P H μG hμG hR realization →L[ℂ]
    KPContActualSectorCotangentL2.V F ζ hζ U R P H := closedGradientCoordinate D

abbrev q_U (v : Q_U F ζ hζ U R P H μG hμG hR realization) : ℝ :=
  ‖closedGradient F ζ hζ U R P H μG hμG hR realization v‖ ^ 2

def coreLift (f : S_U F ζ hζ U R P H) :
    Q_U F ζ hζ U R P H μG hμG hR realization :=
  ⟨WithLp.toLp 2 (iota f, (D).closure
      (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f)),
    (D).closure.mem_graph
      (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f)⟩

local notation "Q" => Q_U F ζ hζ U R P H μG hμG hR realization
local notation "jQ" => j_U F ζ hζ U R P H μG hμG hR realization
local notation "∇Q" => closedGradient F ζ hζ U R P H μG hμG hR realization
local notation "qQ" => q_U F ζ hζ U R P H μG hμG hR realization
local notation "lift" => coreLift F ζ hζ U R P H μG hμG hR realization

theorem coreLift_scalar (f : S_U F ζ hζ U R P H) : jQ (lift f) = iota f := rfl

theorem coreLift_gradient (f : S_U F ζ hζ U R P H) : ∇Q (lift f) = j (D_U f) := by
  change (D).closure
    (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f) = _
  have h := LinearPMap.apply_comp_inclusion (D).le_closure
    ⟨iota f, LinearMap.mem_range_self iota f⟩
  exact h.symm.trans (KPTestOperator.descend_image _ _ _ _ f)

theorem coreLift_product (η : Cutoff F ζ hζ U R P H) (f : S_U F ζ hζ U R P H) :
    ∇Q (lift (scalarMultiply η f)) =
      j (cotangentMultiply η (D_U f)) + j (cutoffGradientTimes η f) := by
  rw [coreLift_gradient]
  rw [(kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H
    realization).differential_product, map_add]

theorem core_line_representative (v : Q) : ∃ s : BorelL2Sections F ζ hζ U R P H,
    sectorLineIsometry F ζ hζ U R P H (jQ v) = mk F ζ hζ U R P H s := by
  obtain ⟨s, hs⟩ := Quotient.exists_rep (sectorLineIsometry F ζ hζ U R P H (jQ v))
  exact ⟨s, hs.symm⟩

theorem cutoff_range {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T)
    (i : Index F ζ hζ U R P H) (x : Base F ζ hζ U) :
    0 ≤ (cutoff F ζ hζ U R P H partition i).val x ∧
      (cutoff F ζ hζ U R P H partition i).val x ≤ 1 := by
  cases i with
  | none => exact partition.core_range x
  | some c => exact partition.cusp_range c x

theorem cutoff_square_sum {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T)
    (x : Base F ζ hζ U) :
    ∑ i : Index F ζ hζ U R P H, (cutoff F ζ hζ U R P H partition i).val x ^ 2 = 1 := by
  simpa [Fintype.sum_option, cutoff] using partition.square_sum x

theorem cutoff_differential_bound {T : ℝ}
    (partition : SquareEndPartition F ζ hζ U R P H T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Index F ζ hζ U R P H)
      (a : ActualChart (U := U) (H := H))
      (y : KPContCotangentOverlapRationalBranches.omega a),
      ‖cutoffDifferential (cutoff F ζ hζ U R P H partition i) a y‖ ≤ Real.sqrt C := by
  obtain ⟨C, hC, hb⟩ := partition.error_bounded
  refine ⟨C, hC, fun i a y => ?_⟩
  have hn (η : Cutoff F ζ hζ U R P H) :
      0 ≤ differentialNormSquared F ζ hζ U R P H η
        (KPContCotangentOverlapRationalBranches.q a y.val) := by
    rw [differentialNormSquared_chart F ζ hζ U R P H η a y]
    positivity
  have he := hb (KPContCotangentOverlapRationalBranches.q a y.val)
  have hi : differentialNormSquared F ζ hζ U R P H
      (cutoff F ζ hζ U R P H partition i)
      (KPContCotangentOverlapRationalBranches.q a y.val) ≤ C := by
    cases i with
    | none =>
      change differentialNormSquared F ζ hζ U R P H partition.χ₀ _ ≤ C
      have hs := Finset.sum_nonneg (fun c (_ : c ∈ Finset.univ) => hn (partition.χ c))
      dsimp [collarError] at he
      linarith
    | some c =>
      change differentialNormSquared F ζ hζ U R P H (partition.χ c) _ ≤ C
      have hs := Finset.single_le_sum (fun c (_ : c ∈ Finset.univ) => hn (partition.χ c))
        (Finset.mem_univ c)
      dsimp [collarError] at he
      linarith [hn partition.χ₀]
  rw [differentialNormSquared_chart] at hi
  exact (Real.le_sqrt (norm_nonneg _) hC).mpr hi

theorem sector_mass {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) :
    ∑ i : Index F ζ hζ U R P H,
      ‖(sectorMultiplier F ζ hζ U R P H partition i).op u‖ ^ 2 = ‖u‖ ^ 2 := by
  let M := fun i : Index F ζ hζ U R P H =>
    (sectorMultiplier F ζ hζ U R P H partition i).op
  have hae : ∀ᵐ x ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U,
      ∀ i : Index F ζ hζ U R P H,
        ((M i u).val : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U → ℂ) x =
          ((cutoff F ζ hζ U R P H partition i).val
            (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) : ℂ) *
            (u.val : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U → ℂ) x := by
    rw [Filter.eventually_all]
    exact fun i => (sectorMultiplier F ζ hζ U R P H partition i).ae_apply u
  have hp : (fun x => ∑ i : Index F ζ hζ U R P H,
      inner ℂ ((M i u).val x) ((M i u).val x)) =ᵐ[
        KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U]
      (fun x => inner ℂ (u.val x) (u.val x)) := by
    filter_upwards [hae] with x hx
    simp only [hx, inner_self_eq_norm_sq_to_K, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow]
    push_cast
    have hs := cutoff_square_sum F ζ hζ U R P H partition
      (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x)
    norm_cast
    simp_rw [mul_pow, sq_abs]
    rw [← Finset.sum_mul, hs, one_mul]
  have hc : (∑ i, inner ℂ (M i u).val (M i u).val) = inner ℂ u.val u.val := by
    simp_rw [L2.inner_def]
    rw [← integral_finsetSum Finset.univ (fun i _ => L2.integrable_inner _ _)]
    exact integral_congr_ae hp
  simp only [inner_self_eq_norm_sq_to_K] at hc
  norm_cast at hc

theorem coreLift_eq_graphTestLift (f : S_U F ζ hζ U R P H) :
    lift f = KPContActualFormCutoffClosedProduct.graphTestLift
      F ζ hζ U R P H μG hμG hR realization f := by
  apply Subtype.ext
  apply (WithLp.linearEquiv 2 ℂ _).injective
  apply Prod.ext
  · rfl
  · exact coreLift_gradient F ζ hζ U R P H μG hμG hR realization f

theorem partition_lifts {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T) :
    ∃ A : Index F ζ hζ U R P H → Q →L[ℂ] Q,
      (∀ i, (jQ).comp (A i) =
        (sectorMultiplier F ζ hζ U R P H partition i).op.comp jQ) ∧
      ∀ i (f : S_U F ζ hζ U R P H),
        A i (lift f) = lift (scalarMultiply (cutoff F ζ hζ U R P H partition i) f) := by
  obtain ⟨C, hC, hd⟩ := cutoff_differential_bound F ζ hζ U R P H partition
  have hex (i : Index F ζ hζ U R P H) :
      ∃ A : Q →L[ℂ] Q, (jQ).comp A =
        (sectorMultiplier F ζ hζ U R P H partition i).op.comp jQ ∧
        ∀ f : S_U F ζ hζ U R P H,
          A (lift f) = lift (scalarMultiply (cutoff F ζ hζ U R P H partition i) f) := by
    obtain ⟨A, hA, ht⟩ := KPContActualFormCutoffClosedProduct.exists_lift
      F ζ hζ U R P H μG hμG hR realization
      (cutoff F ζ hζ U R P H partition i)
      (sectorMultiplier F ζ hζ U R P H partition i)
      1 (Real.sqrt C) zero_le_one (Real.sqrt_nonneg C)
      (fun x => by rw [abs_of_nonneg (cutoff_range F ζ hζ U R P H partition i x).1];
                   exact (cutoff_range F ζ hζ U R P H partition i x).2)
      (hd i)
    refine ⟨A, hA, fun f => ?_⟩
    simpa only [coreLift_eq_graphTestLift] using ht f
  choose A hA ht using hex
  exact ⟨A, hA, ht⟩

theorem collar_error_integrable {T : ℝ}
    (partition : SquareEndPartition F ζ hζ U R P H T)
    (s : BorelL2Sections F ζ hζ U R P H) :
    Integrable (fun x => collarError F ζ hζ U R P H partition.χ₀ partition.χ x *
      KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2)
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
  have hm : Measurable (fun x =>
      KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2) := by
    have h := ENNReal.measurable_toReal.comp
      (squaredNorm_measurable F ζ hζ U R P H s.val s.property.1)
    simpa only [Function.comp_def, squaredNorm, ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have hi : Integrable (fun x =>
      KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2)
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (sq_nonneg _), normIntegral, squaredNorm] using s.property.2
  have hc : Continuous (collarError F ζ hζ U R P H partition.χ₀ partition.χ) := by
    unfold collarError
    apply Continuous.add
    · exact (Classical.choose_spec
        (differentialNormSquared_descends F ζ hζ U R P H partition.χ₀)).1.1
    · apply continuous_finsetSum
      intro c _
      exact (Classical.choose_spec
        (differentialNormSquared_descends F ζ hζ U R P H (partition.χ c))).1.1
  obtain ⟨C, _, hb⟩ := partition.error_bounded
  apply hi.bdd_mul hc.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_of_nonneg (partition.error_nonnegative x)]
    exact hb x)

theorem coreLift_dense : DenseRange (lift) := by
  intro v
  have hv : (jQ v) ∈ (D).closure.domain :=
    (D).closure.mem_domain_of_mem_graph v.property
  obtain ⟨s, hs, hds, _⟩ :=
    (kp_cont_actual_sector_friedrichs_synthesis F ζ hζ μG hμG U R hR P H
      realization).form_core ⟨jQ v, hv⟩
  have hg : (D).closure ⟨jQ v, hv⟩ = ∇Q v :=
    (D).closure.mem_graph_snd_inj ((D).closure.mem_graph ⟨jQ v, hv⟩) v.property rfl
  have ht : Filter.Tendsto (fun n => (lift (s n)).val) Filter.atTop (nhds v.val) := by
    have hp := (WithLp.prod_continuous_toLp 2
      (KPContSectorClosedLpSubspace.H F ζ hζ R U)
      (KPContActualSectorCotangentL2.V F ζ hζ U R P H)).tendsto
        ((jQ v), ∇Q v)
    have hpair := hs.prodMk_nhds (hg ▸ hds)
    have hh := hp.comp hpair
    convert hh using 1
    · funext n
      apply (WithLp.linearEquiv 2 ℂ _).injective
      exact Prod.ext rfl (coreLift_gradient F ζ hζ U R P H μG hμG hR realization (s n))
    · rfl
  have hts : Filter.Tendsto (fun n => lift (s n)) Filter.atTop (nhds v) :=
    tendsto_subtype_rng.mpr ht
  exact isClosed_closure.mem_of_tendsto hts
    (Filter.Eventually.of_forall (fun n => subset_closure ⟨s n, rfl⟩))

theorem finite_norm_expansion {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (c : ι → ℝ) (d : ι → E) (w : E) (z : ℂ)
    (hc : ∑ i, c i ^ 2 = 1) (hd : ∑ i, (c i : ℂ) • d i = 0) :
    ∑ i, ‖(c i : ℂ) • w + z • d i‖ ^ 2 = ‖w‖ ^ 2 + ‖z‖ ^ 2 * ∑ i, ‖d i‖ ^ 2 := by
  have hx : ∑ i, inner ℂ ((c i : ℂ) • w) (z • d i) = 0 := by
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have he : (∑ i, z * ((c i : ℂ) * inner ℂ w (d i))) =
        z * inner ℂ w (∑ i, (c i : ℂ) • d i) := by
      simp only [inner_sum, inner_smul_right, Finset.mul_sum]
    rw [he, hd, inner_zero_right, mul_zero]
  simp_rw [norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hc]
  have hr : ∑ i, (inner ℂ ((c i : ℂ) • w) (z • d i)).re = 0 := by
    rw [← Complex.re_sum, hx, Complex.zero_re]
  rw [← Finset.mul_sum]
  change 1 * ‖w‖ ^ 2 + 2 * (∑ i, (inner ℂ ((c i : ℂ) • w) (z • d i)).re) +
    ‖z‖ ^ 2 * ∑ i, ‖d i‖ ^ 2 = _
  rw [hr]
  ring

include μG hμG hR realization in

theorem test_weighted_cutoff_gradient_zero {T : ℝ}
    (partition : SquareEndPartition F ζ hζ U R P H T)
    (f : S_U F ζ hζ U R P H) :
    ∑ i : Index F ζ hζ U R P H,
      cotangentMultiply (cutoff F ζ hζ U R P H partition i)
        (cutoffGradientTimes (cutoff F ζ hζ U R P H partition i) f) = 0 := by
  let η := cutoff F ζ hζ U R P H partition
  have hs : ∑ i : Index F ζ hζ U R P H,
      scalarMultiply (η i) (scalarMultiply (η i) f) = f := by
    apply Subtype.ext
    funext a y
    simp only [Submodule.coe_sum, Finset.sum_apply]
    change (∑ i, cutoffLift (η i) a y * (cutoffLift (η i) a y * f.val a y)) = f.val a y
    have hsq := cutoff_square_sum F ζ hζ U R P H partition
      (KPContCotangentOverlapRationalBranches.q a y.val)
    simp only [cutoffLift]
    simp_rw [← mul_assoc, ← pow_two]
    rw [← Finset.sum_mul]
    norm_cast at hsq ⊢
    simpa [η, hsq] using congrArg (fun c : ℝ => (c : ℂ) * f.val a y) hsq
  have hds := congrArg D_U hs
  rw [map_sum] at hds
  have hprod := (kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H
    realization).differential_product
  simp_rw [hprod] at hds
  apply Subtype.ext
  apply Subtype.ext
  funext a y
  apply PiLp.ext
  intro k
  simp only [Submodule.coe_sum, Submodule.coe_zero, Finset.sum_apply, Pi.zero_apply,
    WithLp.ofLp_sum, Finset.sum_apply, map_zero, PiLp.zero_apply]
  have he := congrArg
    (fun W : T_U F ζ hζ U R P H =>
      KPContActualCotangentMeasurableFamilies.coefficient W.val a y k) hds
  change ∑ i, cutoffLift (η i) a y *
    (f.val a y * cutoffDifferential (η i) a y k) = 0
  simp only [KPContActualCotangentMeasurableFamilies.coefficient, Submodule.coe_sum,
    Submodule.coe_add, Finset.sum_apply, Pi.add_apply, WithLp.ofLp_sum, WithLp.ofLp_add,
    cotangentMultiply, cutoffGradientTimes, scalarMultiply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul] at he
  have hsq : ∑ i, (cutoffLift (η i) a y) ^ 2 = (1 : ℂ) := by
    simp only [cutoffLift]
    norm_cast
    exact cutoff_square_sum F ζ hζ U R P H partition _
  change (∑ i, (cutoffLift (η i) a y *
    (cutoffLift (η i) a y * KPContActualCotangentMeasurableFamilies.coefficient (D_U f).val a y k +
      f.val a y * cutoffDifferential (η i) a y k) +
    (cutoffLift (η i) a y * f.val a y) * cutoffDifferential (η i) a y k)) =
    KPContActualCotangentMeasurableFamilies.coefficient (D_U f).val a y k at he
  have he' : (∑ i, cutoffLift (η i) a y ^ 2 *
      KPContActualCotangentMeasurableFamilies.coefficient (D_U f).val a y k) +
      2 * ∑ i, cutoffLift (η i) a y * (f.val a y * cutoffDifferential (η i) a y k) =
      KPContActualCotangentMeasurableFamilies.coefficient (D_U f).val a y k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← Finset.sum_mul, hsq, one_mul] at he'
  linear_combination (1 / 2 : ℂ) * he'

include μG hμG hR realization in

theorem test_chart_ims {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T)
    (f : S_U F ζ hζ U R P H) (a : ActualChart (U := U) (H := H))
    (y : KPContCotangentOverlapRationalBranches.omega a) :
    (∑ i : Index F ζ hζ U R P H,
      ‖KPContActualCotangentMeasurableFamilies.coefficient
        (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)).val a y‖ ^ 2) =
      ‖KPContActualCotangentMeasurableFamilies.coefficient (D_U f).val a y‖ ^ 2 +
      collarError F ζ hζ U R P H partition.χ₀ partition.χ
        (KPContCotangentOverlapRationalBranches.q a y.val) * ‖f.val a y‖ ^ 2 := by
  let η := cutoff F ζ hζ U R P H partition
  have hd := congrArg
    (fun W : T_U F ζ hζ U R P H =>
      KPContActualCotangentMeasurableFamilies.coefficient W.val a y)
    (test_weighted_cutoff_gradient_zero F ζ hζ U R P H μG hμG hR realization partition f)
  simp only [KPContActualCotangentMeasurableFamilies.coefficient, Submodule.coe_sum,
    Submodule.coe_zero, Finset.sum_apply, Pi.zero_apply, cotangentMultiply,
    cutoffGradientTimes] at hd
  have hx := finite_norm_expansion
    (fun i => (η i).val (KPContCotangentOverlapRationalBranches.q a y.val))
    (fun i => f.val a y • cutoffDifferential (η i) a y)
    (KPContActualCotangentMeasurableFamilies.coefficient (D_U f).val a y)
    1 (cutoff_square_sum F ζ hζ U R P H partition _) hd
  simp only [norm_one, one_pow, one_mul, one_smul, norm_smul, mul_pow] at hx
  simp_rw [(kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H
    realization).differential_product]
  change (∑ i, ‖cutoffLift (η i) a y •
    KPContActualCotangentMeasurableFamilies.coefficient (D_U f).val a y +
    f.val a y • cutoffDifferential (η i) a y‖ ^ 2) = _
  unfold cutoffLift
  rw [hx, ← Finset.mul_sum]
  have he : collarError F ζ hζ U R P H partition.χ₀ partition.χ
      (KPContCotangentOverlapRationalBranches.q a y.val) =
      ∑ i : Index F ζ hζ U R P H, ‖cutoffDifferential (η i) a y‖ ^ 2 := by
    simp only [Fintype.sum_option, η, cutoff, collarError]
    simp_rw [differentialNormSquared_chart]
  rw [he, mul_comm]

private theorem q_coordinates_actual
    (a : KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H)
    (y : a.domain) :
    KPContCotangentOverlapRationalBranches.q a
      (KPContActualCotangentPieceHilbertSum.coordinates a y).val = a.toBase y := by
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      KPContCotangentActualOverlap.labeledA (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
        (KPContCotangentActualOverlap.labeledAInv
          (KPContCotangentActualOverlap.placeEquiv F ζ hζ) z) = z := by
    intro z; funext k
    simp [KPContCotangentActualOverlap.labeledA, KPContCotangentActualOverlap.labeledAInv]
  simp only [KPContActualCotangentCountableShrinking.ShrunkChart.toBase,
    KPContCotangentOverlapRationalBranches.q,
    KPContActualCotangentPieceHilbertSum.coordinates]
  rw [hi]

include μG hμG hR realization in

theorem test_base_ims {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T)
    (f : S_U F ζ hζ U R P H) (x : Base F ζ hζ U) :
    (∑ i : Index F ζ hζ U R P H,
      (KPContActualCotangentMeasurableFamilies.normSquare
        (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)).val x : ℝ)) =
      (KPContActualCotangentMeasurableFamilies.normSquare (D_U f).val x : ℝ) +
      collarError F ζ hζ U R P H partition.χ₀ partition.χ x *
        (scalarPair f f x).re := by
  let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by
    rw [cover.covers]; exact Set.mem_univ x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y, hy⟩ := hn
  have hqx : KPContCotangentOverlapRationalBranches.q (cover.chart n)
      (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y).val = x := by
    rw [q_coordinates_actual F ζ hζ U R P H (cover.chart n) y, hy]
  have hsum : (∑ i : Index F ζ hζ U R P H,
      (KPContActualCotangentMeasurableFamilies.normSquare
        (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)).val x : ℝ)) =
      ∑ i : Index F ζ hζ U R P H,
        ‖KPContActualCotangentMeasurableFamilies.coefficient
          (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)).val
          (cover.chart n)
          (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← hqx, KPContActualCotangentMeasurableFamilies.normSquare_chart]
    simp
  have hb : (KPContActualCotangentMeasurableFamilies.normSquare (D_U f).val x : ℝ) =
      ‖KPContActualCotangentMeasurableFamilies.coefficient (D_U f).val (cover.chart n)
          (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y)‖ ^ 2 := by
    rw [← hqx, KPContActualCotangentMeasurableFamilies.normSquare_chart]
    simp
  have hs : (scalarPair f f x).re =
      ‖f.val (cover.chart n)
        (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y)‖ ^ 2 := by
    rw [← hqx, (kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H
      realization).scalar_pair_chart f f (cover.chart n)
        (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y)]
    have hz : inner ℂ (f.val (cover.chart n)
          (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y))
        (f.val (cover.chart n)
          (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y)) =
        ((‖f.val (cover.chart n)
          (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_num
    rw [hz, Complex.ofReal_re]
  rw [hsum, test_chart_ims F ζ hζ U R P H μG hμG hR realization partition f (cover.chart n)
    (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y), ← hb, ← hs]
  rw [← hqx]

private theorem sectionFields_apply_actual
    (s : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H)
    (a : KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H)
    (x : KPContCotangentOverlapRationalBranches.omega a) :
    sectionFields s a x = (s a.component).val
      (KPContCotangentActualOverlap.labeledA
        (KPContCotangentActualOverlap.placeEquiv F ζ hζ) x.val) := by
  have hcoe : (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).coefficient
      s x.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ
          ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).splitting x.val) : ℂ) *
        (s a.component).val
          ((KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).kind.representative •
            KPContCotangentActualOverlap.labeledA
              (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).places x.val) := rfl
  rw [sectionFields, hcoe]
  simp [KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
    KPContCotangentActualOverlap.ChartKind.representative]

private theorem measurable_sectionNorm (s : BorelL2Sections F ζ hζ U R P H) :
    Measurable (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val) := by
  have hme : Measurable (fun x =>
      KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2) := by
    have h := ENNReal.measurable_toReal.comp
      (squaredNorm_measurable F ζ hζ U R P H s.val s.property.1)
    simpa only [Function.comp_def, squaredNorm, ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have heq : KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val =
      fun x => Real.sqrt
        (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2) := by
    funext x
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
    obtain ⟨⟨i, w⟩, rfl⟩ := (H.atlas U).components.surjective x
    obtain ⟨z, rfl⟩ := Quotient.exists_rep w
    rw [KPContSectorSmoothFramesSupport.sectionNorm_component]
    exact norm_nonneg _
  rw [heq]; exact hme.sqrt

theorem sectionNorm_ae_eq_of_mk_eq (s t : BorelL2Sections F ζ hζ U R P H)
    (h : mk F ζ hζ U R P H s = mk F ζ hζ U R P H t) :
    KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val
      =ᵐ[KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U]
      KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H t.val := by
  have hnull := (KPContSectorLineL2Isometry.mk_eq_mk_iff F ζ hζ U R P H s t).mp h
  have hae := (KPContSectorLineL2Isometry.null_iff_scalar_ae_eq F ζ hζ U R P H s t).mp hnull
  have hq : AEMeasurable (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U)
      (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) :=
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).aemeasurable
  rw [← KPContSectorFixedPushforwardSupport.map_q_coveredMeasure F ζ hζ R P U]
  apply (ae_map_iff hq (measurableSet_eq_fun (measurable_sectionNorm F ζ hζ U R P H s)
    (measurable_sectionNorm F ζ hζ U R P H t))).mpr
  have hsv : s.val = KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
      (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val) :=
    ((KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply s.val).symm
  have htv : t.val = KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
      (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H t.val) :=
    ((KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply t.val).symm
  filter_upwards [hae] with v hv
  rw [hsv, KPContSectorSmoothFramesSupport.sectionNorm_pullback, htv,
    KPContSectorSmoothFramesSupport.sectionNorm_pullback, hv]

include μG hμG hR realization in

theorem sectorLineIsometry_iota (f : S_U F ζ hζ U R P H) :
    KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H (iota f) =
      mk F ζ hζ U R P H (borelS F ζ hζ U R P H
        ⟨scalarCovered f, (kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H
            realization).scalar_continuous f |>.measurable,
          KPContActualSectorTestEmbeddings.scalar_memLp f⟩) :=
  (kp_cont_sector_line_l2_isometry F ζ hζ U R P H).forward (iota f)
    ⟨scalarCovered f, (kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H
        realization).scalar_continuous f |>.measurable,
      KPContActualSectorTestEmbeddings.scalar_memLp f⟩
    ((kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H
        realization).scalar_represented f).symm

include μG hμG hR realization in

theorem sectionNorm_scalarSections_sq (f : S_U F ζ hζ U R P H) (x : Base F ζ hζ U) :
    KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H (scalarSections f) x ^ 2 =
      (scalarPair f f x).re := by
  let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by
    rw [cover.covers]; exact Set.mem_univ x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y, hy⟩ := hn
  have hqx : KPContCotangentOverlapRationalBranches.q (cover.chart n)
      (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y).val = x := by
    rw [q_coordinates_actual F ζ hζ U R P H (cover.chart n) y, hy]
  have hfields : sectionFields (scalarSections f) = f.val :=
    (Classical.choose_spec (scalar_gluing (F := F) (ζ := ζ) (hζ := hζ) (U := U)
      (R := R) (P := P) (H := H) f)).1.2.2
  have hq : KPContCotangentOverlapRationalBranches.q (cover.chart n)
      (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y).val =
      (H.atlas U).components ⟨(cover.chart n).component, Quotient.mk _
        (KPContCotangentActualOverlap.labeledA (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
          (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y).val)⟩ := by
    simp only [KPContCotangentOverlapRationalBranches.q, KPCuspSiegel.projection,
      (H.atlas U).components_formula]
  rw [← hqx, (kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H
    realization).scalar_pair_chart f f (cover.chart n)
      (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y)]
  rw [hq, KPContSectorSmoothFramesSupport.sectionNorm_component,
    ← sectionFields_apply_actual (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P)
      (H := H) (scalarSections f) (cover.chart n)
      (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y),
    congrFun (congrFun hfields (cover.chart n))
      (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y)]
  have hz : inner ℂ (f.val (cover.chart n)
        (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y))
      (f.val (cover.chart n)
        (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y)) =
      ((‖f.val (cover.chart n)
        (KPContActualCotangentPieceHilbertSum.coordinates (cover.chart n) y)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_num
  rw [hz, Complex.ofReal_re]

include μG hμG hR realization in

theorem test_ims_scalar {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T)
    (f : S_U F ζ hζ U R P H) :
    (∑ i : Index F ζ hζ U R P H,
        ‖j (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f))‖ ^ 2) =
      ‖j (D_U f)‖ ^ 2 +
      ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ x *
        (scalarPair f f x).re ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  have hte := kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization
  have hcl2 := kp_cont_actual_sector_cotangent_l2 F ζ hζ μG hμG U R hR P H realization
  have hinte (g : S_U F ζ hζ U R P H) : Integrable (fun x =>
      (KPContActualCotangentMeasurableFamilies.normSquare (D_U g).val x : ℝ))
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by
    have h := hte.cotangent_base_memLp (D_U g)
    refine h.integrable_sq.congr (Filter.Eventually.of_forall (fun x => ?_))
    simp only [Real.sq_sqrt (KPContActualCotangentMeasurableFamilies.normSquare
      (D_U g).val x).coe_nonneg]
  obtain ⟨C, hC, hb⟩ := partition.error_bounded
  have hEc : Continuous (collarError F ζ hζ U R P H partition.χ₀ partition.χ) := by
    unfold collarError
    apply Continuous.add
    · exact (Classical.choose_spec
        (differentialNormSquared_descends F ζ hζ U R P H partition.χ₀)).1.1
    · apply continuous_finsetSum
      intro c _
      exact (Classical.choose_spec
        (differentialNormSquared_descends F ζ hζ U R P H (partition.χ c))).1.1
  have hEbdd : ∀ᵐ x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P,
      ‖collarError F ζ hζ U R P H partition.χ₀ partition.χ x‖ ≤ C :=
    Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (partition.error_nonnegative x)]
      exact hb x)
  have hscal : Integrable (fun x => (scalarPair f f x).re)
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) :=
    (hte.scalar_pair_integrable f f).re
  have hIntScalar : Integrable (fun x =>
      collarError F ζ hζ U R P H partition.χ₀ partition.χ x * (scalarPair f f x).re)
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) :=
    hscal.bdd_mul hEc.aestronglyMeasurable hEbdd
  have hWi (i : Index F ζ hζ U R P H) :
      ‖j (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f))‖ ^ 2 =
      ∫ x, (KPContActualCotangentMeasurableFamilies.normSquare
        (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)).val x : ℝ)
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P :=
    hcl2.norm_integral _
      (KPContActualSectorTestEmbeddings.cotangentSquareFamily
        (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f))) rfl
  have hW : ‖j (D_U f)‖ ^ 2 =
      ∫ x, (KPContActualCotangentMeasurableFamilies.normSquare (D_U f).val x : ℝ)
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P :=
    hcl2.norm_integral _ (KPContActualSectorTestEmbeddings.cotangentSquareFamily (D_U f)) rfl
  have hsum_int : (∫ x, (∑ i : Index F ζ hζ U R P H,
        (KPContActualCotangentMeasurableFamilies.normSquare
          (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)).val x : ℝ))
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      ∑ i : Index F ζ hζ U R P H, ∫ x,
        (KPContActualCotangentMeasurableFamilies.normSquare
          (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)).val x : ℝ)
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P :=
    integral_finsetSum _
      (fun i _ => hinte (scalarMultiply (cutoff F ζ hζ U R P H partition i) f))
  have hcongr : (fun x => (∑ i : Index F ζ hζ U R P H,
        (KPContActualCotangentMeasurableFamilies.normSquare
          (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)).val x : ℝ)))
      =ᵐ[KPContActualSectorCotangentL2.muU F ζ hζ U R P]
      (fun x => (KPContActualCotangentMeasurableFamilies.normSquare (D_U f).val x : ℝ)
        + collarError F ζ hζ U R P H partition.χ₀ partition.χ x * (scalarPair f f x).re) :=
    Filter.Eventually.of_forall
      (fun x => test_base_ims F ζ hζ U R P H μG hμG hR realization partition f x)
  have hsplit : (∫ x, ((KPContActualCotangentMeasurableFamilies.normSquare (D_U f).val x : ℝ)
        + collarError F ζ hζ U R P H partition.χ₀ partition.χ x * (scalarPair f f x).re)
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      (∫ x, (KPContActualCotangentMeasurableFamilies.normSquare (D_U f).val x : ℝ)
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P)
        + ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ x * (scalarPair f f x).re
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P :=
    integral_add (hinte f) hIntScalar
  calc (∑ i : Index F ζ hζ U R P H,
        ‖j (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f))‖ ^ 2)
      = ∑ i : Index F ζ hζ U R P H, ∫ x,
          (KPContActualCotangentMeasurableFamilies.normSquare
            (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)).val x : ℝ)
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P :=
        Finset.sum_congr rfl (fun i _ => hWi i)
    _ = ∫ x, (∑ i : Index F ζ hζ U R P H,
          (KPContActualCotangentMeasurableFamilies.normSquare
            (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)).val x : ℝ))
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := hsum_int.symm
    _ = ∫ x, ((KPContActualCotangentMeasurableFamilies.normSquare (D_U f).val x : ℝ)
          + collarError F ζ hζ U R P H partition.χ₀ partition.χ x * (scalarPair f f x).re)
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := integral_congr_ae hcongr
    _ = (∫ x, (KPContActualCotangentMeasurableFamilies.normSquare (D_U f).val x : ℝ)
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P)
          + ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ x * (scalarPair f f x).re
            ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := hsplit
    _ = ‖j (D_U f)‖ ^ 2 +
          ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ x * (scalarPair f f x).re
            ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by rw [hW]

include μG hμG hR realization in

theorem test_ims {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T)
    (f : S_U F ζ hζ U R P H) (s : BorelL2Sections F ζ hζ U R P H)
    (hs : KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H (iota f) =
      mk F ζ hζ U R P H s) :
    (∑ i : Index F ζ hζ U R P H,
        ‖j (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f))‖ ^ 2) =
      ‖j (D_U f)‖ ^ 2 +
      ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ x *
        KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  rw [test_ims_scalar F ζ hζ U R P H μG hμG hR realization partition f]
  congr 1
  let fB : BorelL2Scalars F ζ hζ U R :=
    ⟨scalarCovered f, (kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H
        realization).scalar_continuous f |>.measurable,
      KPContActualSectorTestEmbeddings.scalar_memLp f⟩
  have hs0val : (borelS F ζ hζ U R P H fB).val = scalarSections f := by
    show KPContSectorScalarLineAlgebra.S F ζ hζ U R P H fB.val = scalarSections f
    rw [show fB.val = KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H
        (scalarSections f) from rfl]
    exact (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply (scalarSections f)
  have hmk : mk F ζ hζ U R P H s = mk F ζ hζ U R P H (borelS F ζ hζ U R P H fB) := by
    rw [← hs, sectorLineIsometry_iota F ζ hζ U R P H μG hμG hR realization f]
  have hsn := sectionNorm_ae_eq_of_mk_eq F ζ hζ U R P H s (borelS F ζ hζ U R P H fB) hmk
  rw [hs0val] at hsn
  apply integral_congr_ae
  filter_upwards [hsn] with x hx
  rw [hx, sectionNorm_scalarSections_sq F ζ hζ U R P H μG hμG hR realization f x]

private theorem lp_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : Lp ℂ 2 μ) : ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μ := by
  have hi := L2.inner_def (𝕜 := ℂ) w w
  have h2 : ∫ x, inner ℂ (w x) (w x) ∂μ = ((∫ x, ‖w x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have hcongr : ∫ x, inner ℂ (w x) (w x) ∂μ
        = ∫ x, ((‖w x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [inner_self_eq_norm_sq_to_K]; norm_num
    rw [hcongr]; exact integral_ofReal
  have h3 : (inner ℂ w w).re = ‖w‖ ^ 2 := by
    have hz : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_num
    rw [hz, Complex.ofReal_re]
  rw [← h3, hi, h2, Complex.ofReal_re]

private theorem continuous_weighted_l2 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : α → ℝ) (hEmeas : AEStronglyMeasurable E μ) (C : ℝ)
    (hE0 : ∀ᵐ x ∂μ, 0 ≤ E x) (hEbd : ∀ᵐ x ∂μ, E x ≤ C) :
    Continuous (fun w : Lp ℂ 2 μ => ∫ x, E x * ‖w x‖ ^ 2 ∂μ) := by
  have hfmeas : AEStronglyMeasurable (fun x => (Real.sqrt (E x) : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      hEmeas.aemeasurable.sqrt.aestronglyMeasurable
  have hfbdd : ∀ᵐ x ∂μ, ‖(Real.sqrt (E x) : ℂ)‖ ≤ Real.sqrt C := by
    filter_upwards [hE0, hEbd] with x h0 hb
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hb
  have hf : MemLp (fun x => (Real.sqrt (E x) : ℂ)) ⊤ μ :=
    memLp_top_of_bound hfmeas (Real.sqrt C) hfbdd
  let fL : Lp ℂ ⊤ μ := hf.toLp (fun x => (Real.sqrt (E x) : ℂ))
  have hfL : ∀ᵐ x ∂μ, fL x = (Real.sqrt (E x) : ℂ) := hf.coeFn_toLp
  have hMcont : Continuous (fun w : Lp ℂ 2 μ => (fL • w : Lp ℂ 2 μ)) := by
    apply LipschitzWith.continuous
    refine LipschitzWith.of_dist_le_mul (K := ‖fL‖₊) (fun w w' => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖(fL • w : Lp ℂ 2 μ) - fL • w'‖ = ‖(fL • (w - w') : Lp ℂ 2 μ)‖ := by
          rw [sub_eq_add_neg, ← Lp.smul_neg, ← Lp.add_smul, sub_eq_add_neg]
      _ ≤ ‖fL‖ * ‖w - w'‖ := Lp.norm_smul_le fL (w - w')
  have hkey : ∀ w : Lp ℂ 2 μ, (∫ x, E x * ‖w x‖ ^ 2 ∂μ) = ‖(fL • w : Lp ℂ 2 μ)‖ ^ 2 := by
    intro w
    rw [lp_norm_sq (fL • w : Lp ℂ 2 μ)]
    apply integral_congr_ae
    have hsl : (fL • w : Lp ℂ 2 μ) =ᵐ[μ] (fL : α → ℂ) • (w : α → ℂ) :=
      Lp.coeFn_lpSMul fL w
    filter_upwards [hsl, hfL, hE0] with x hx hfx h0
    simp only [hx, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hfx, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h0]
  rw [show (fun w : Lp ℂ 2 μ => ∫ x, E x * ‖w x‖ ^ 2 ∂μ)
      = fun w => ‖(fL • w : Lp ℂ 2 μ)‖ ^ 2 from funext hkey]
  exact hMcont.norm.pow 2

private theorem weighted_integral_eq {T : ℝ}
    (partition : SquareEndPartition F ζ hζ U R P H T)
    (w : Q_U F ζ hζ U R P H μG hμG hR realization)
    (s : BorelL2Sections F ζ hζ U R P H)
    (hs : KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H
        (j_U F ζ hζ U R P H μG hμG hR realization w) = mk F ζ hζ U R P H s) :
    (∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) *
        ‖(j_U F ζ hζ U R P H μG hμG hR realization w).val x‖ ^ 2
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) =
      ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ x *
        KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  have hs' : (KPContSectorLineL2Isometry.lineToSector F ζ hζ U R P H).symm
      (j_U F ζ hζ U R P H μG hμG hR realization w) = mk F ζ hζ U R P H s := hs
  have hts : KPContSectorLineL2Isometry.toSector F ζ hζ U R P H s =
      j_U F ζ hζ U R P H μG hμG hR realization w := by
    have h := congrArg (KPContSectorLineL2Isometry.lineToSector F ζ hζ U R P H) hs'
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hval : (j_U F ζ hζ U R P H μG hμG hR realization w).val =
      (KPContSectorLineL2Isometry.representative_memLp F ζ hζ U R P H s).toLp
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val).val := by
    rw [← hts]; rfl
  have hcoe : (KPContSectorLineL2Isometry.representative_memLp F ζ hζ U R P H s).toLp
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val).val
      =ᵐ[KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U]
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val).val :=
    (KPContSectorLineL2Isometry.representative_memLp F ζ hζ U R P H s).coeFn_toLp
  have hstep1 : (∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) *
        ‖(j_U F ζ hζ U R P H μG hμG hR realization w).val x‖ ^ 2
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) =
      ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) *
        ‖(KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val).val x‖ ^ 2
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U := by
    apply integral_congr_ae
    filter_upwards [hcoe] with x hx
    rw [hval, hx]
  rw [hstep1]
  rw [show KPContActualSectorCotangentL2.muU F ζ hζ U R P =
      Measure.map (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U)
        (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) from
      (KPContSectorFixedPushforwardSupport.map_q_coveredMeasure F ζ hζ R P U).symm]
  rw [MeasureTheory.integral_map]
  · apply integral_congr_ae
    filter_upwards with x
    have hS : KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val) = s.val :=
      (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply s.val
    have hsn : KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) =
        ‖(KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val).val x‖ := by
      conv_lhs => rw [← hS]
      exact KPContSectorSmoothFramesSupport.sectionNorm_pullback F ζ hζ U R P H _ x
    rw [hsn]
  · exact (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).aemeasurable
  · have hEc : Continuous (collarError F ζ hζ U R P H partition.χ₀ partition.χ) := by
      unfold collarError
      apply Continuous.add
      · exact continuous_differentialNormSquared F ζ hζ U R P H partition.χ₀
      · apply continuous_finsetSum
        intro c _
        exact continuous_differentialNormSquared F ζ hζ U R P H (partition.χ c)
    have hm : Measurable (fun y => collarError F ζ hζ U R P H partition.χ₀ partition.χ y *
        KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val y ^ 2) :=
      hEc.measurable.mul ((measurable_sectionNorm F ζ hζ U R P H s).pow_const 2)
    exact hm.aestronglyMeasurable

include μG hμG hR realization in

theorem ims_identity {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T)
    (A : Index F ζ hζ U R P H → Q →L[ℂ] Q)
    (ht : ∀ i (f : S_U F ζ hζ U R P H),
      A i (lift f) = lift (scalarMultiply (cutoff F ζ hζ U R P H partition i) f))
    (v : Q) (s : BorelL2Sections F ζ hζ U R P H)
    (hs : KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H (jQ v) =
      mk F ζ hζ U R P H s) :
    ∑ i, qQ (A i v) = qQ v +
      ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ x *
        KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  have hval : Continuous (fun w : Q => (jQ w).val) :=
    continuous_subtype_val.comp
      (j_U F ζ hζ U R P H μG hμG hR realization).continuous
  have hEc : Continuous (collarError F ζ hζ U R P H partition.χ₀ partition.χ) := by
    unfold collarError
    apply Continuous.add
    · exact continuous_differentialNormSquared F ζ hζ U R P H partition.χ₀
    · apply continuous_finsetSum
      intro c _
      exact continuous_differentialNormSquared F ζ hζ U R P H (partition.χ c)
  obtain ⟨C, hC, hb⟩ := partition.error_bounded
  have hGcont : Continuous (fun w : Q =>
      ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ
          (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) *
        ‖(jQ w).val x‖ ^ 2
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) := by
    have hq : Continuous (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U) :=
      KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U
    have hEmeas : AEStronglyMeasurable (fun x =>
        collarError F ζ hζ U R P H partition.χ₀ partition.χ
          (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x))
        (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) :=
      (hEc.comp hq).measurable.aestronglyMeasurable
    have hE0 : ∀ᵐ x ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U,
        0 ≤ collarError F ζ hζ U R P H partition.χ₀ partition.χ
          (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) :=
      Filter.Eventually.of_forall (fun x => partition.error_nonnegative _)
    have hEbd : ∀ᵐ x ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U,
        collarError F ζ hζ U R P H partition.χ₀ partition.χ
          (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) ≤ C :=
      Filter.Eventually.of_forall (fun x => hb _)
    exact (continuous_weighted_l2
      (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U)
      (fun x => collarError F ζ hζ U R P H partition.χ₀ partition.χ
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x))
      hEmeas C hE0 hEbd).comp hval
  have hFn : Continuous (fun w : Q => ∑ i : Index F ζ hζ U R P H, qQ (A i w)) := by
    apply continuous_finsetSum
    intro i _
    show Continuous (fun w : Q => ‖∇Q (A i w)‖ ^ 2)
    exact (((closedGradient F ζ hζ U R P H μG hμG hR realization).comp
      (A i)).continuous.norm.pow 2)
  have hGn : Continuous (fun w : Q => qQ w +
      ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ
          (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) *
        ‖(jQ w).val x‖ ^ 2
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) := by
    refine ((closedGradient F ζ hζ U R P H μG hμG hR realization).continuous.norm.pow 2).add ?_
    exact hGcont
  have hpt : ∀ f : S_U F ζ hζ U R P H,
      (∑ i : Index F ζ hζ U R P H, qQ (A i (lift f))) = qQ (lift f) +
        ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ
            (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) *
          ‖(jQ (lift f)).val x‖ ^ 2
          ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U := by
    intro f
    let fB : BorelL2Scalars F ζ hζ U R :=
      ⟨scalarCovered f, (kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H
          realization).scalar_continuous f |>.measurable,
        KPContActualSectorTestEmbeddings.scalar_memLp f⟩
    have hiota := sectorLineIsometry_iota F ζ hζ U R P H μG hμG hR realization f
    rw [weighted_integral_eq F ζ hζ U R P H μG hμG hR realization partition
      (lift f) (borelS F ζ hζ U R P H fB) hiota]
    have hL : (∑ i : Index F ζ hζ U R P H, qQ (A i (lift f))) =
        ∑ i : Index F ζ hζ U R P H,
          ‖j (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f))‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      show ‖∇Q (A i (lift f))‖ ^ 2 =
        ‖j (D_U (scalarMultiply (cutoff F ζ hζ U R P H partition i) f))‖ ^ 2
      rw [ht i f, coreLift_gradient F ζ hζ U R P H μG hμG hR realization _]
    have hQg : qQ (lift f) = ‖j (D_U f)‖ ^ 2 := by
      show ‖∇Q (lift f)‖ ^ 2 = ‖j (D_U f)‖ ^ 2
      rw [coreLift_gradient F ζ hζ U R P H μG hμG hR realization f]
    rw [hL, hQg]
    exact test_ims F ζ hζ U R P H μG hμG hR realization partition f
      (borelS F ζ hζ U R P H fB) hiota
  have heq := DenseRange.equalizer (coreLift_dense F ζ hζ U R P H μG hμG hR realization)
    hFn hGn (funext hpt)
  rw [congrFun heq v,
    weighted_integral_eq F ζ hζ U R P H μG hμG hR realization partition v s hs]

structure Properties {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T) where

  A : Index F ζ hζ U R P H → Q →L[ℂ] Q

  intertwines : ∀ i, (jQ).comp (A i) =
    (sectorMultiplier F ζ hζ U R P H partition i).op.comp jQ

  test_lift : ∀ i (f : S_U F ζ hζ U R P H),
    A i (lift f) = lift (scalarMultiply (cutoff F ζ hζ U R P H partition i) f)

  test_gradient : ∀ f : S_U F ζ hζ U R P H, ∇Q (lift f) = j (D_U f)

  test_product_rule : ∀ i (f : S_U F ζ hζ U R P H),
    ∇Q (A i (lift f)) =
      j (cotangentMultiply (cutoff F ζ hζ U R P H partition i) (D_U f)) +
      j (cutoffGradientTimes (cutoff F ζ hζ U R P H partition i) f)

  mass : ∀ v : Q, ∑ i, ‖jQ (A i v)‖ ^ 2 = ‖jQ v‖ ^ 2

  line_representative : ∀ v : Q, ∃ s : BorelL2Sections F ζ hζ U R P H,
    sectorLineIsometry F ζ hζ U R P H (jQ v) = mk F ζ hζ U R P H s

  ims : ∀ (v : Q) (s : BorelL2Sections F ζ hζ U R P H),
    sectorLineIsometry F ζ hζ U R P H (jQ v) = mk F ζ hζ U R P H s →
    Integrable (fun x => collarError F ζ hζ U R P H partition.χ₀ partition.χ x *
      KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2)
      (KPContActualSectorCotangentL2.muU F ζ hζ U R P) ∧
    ∑ i, qQ (A i v) = qQ v + ∫ x,
      collarError F ζ hζ U R P H partition.χ₀ partition.χ x *
        KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2
      ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P

end DedekindZetaZeroFree.KPContActualFormIMSIdentity

namespace DedekindZetaZeroFree

theorem kp_cont_actual_form_ims_identity
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (T : ℝ) (partition : KPContActualSquareEndPartition.SquareEndPartition F ζ hζ U R P H T) :
    Nonempty (KPContActualFormIMSIdentity.Properties F ζ hζ U R P H μG hμG hR realization partition) := by
  obtain ⟨A, hA, ht⟩ := KPContActualFormIMSIdentity.partition_lifts
    F ζ hζ U R P H μG hμG hR realization partition
  refine ⟨{
    A := A
    intertwines := hA
    test_lift := ht
    test_gradient := KPContActualFormIMSIdentity.coreLift_gradient
      F ζ hζ U R P H μG hμG hR realization
    test_product_rule := ?_
    mass := ?_
    line_representative := KPContActualFormIMSIdentity.core_line_representative
      F ζ hζ U R P H μG hμG hR realization
    ims := ?_ }⟩
  · intro i f
    rw [ht]
    exact KPContActualFormIMSIdentity.coreLift_product
      F ζ hζ U R P H μG hμG hR realization _ f
  · intro v
    have he (i) := congrArg (fun M => M v) (hA i)
    simp only [ContinuousLinearMap.comp_apply] at he
    simp_rw [he]
    exact
      KPContActualFormIMSIdentity.sector_mass F ζ hζ U R P H partition
        (KPContActualFormIMSIdentity.j_U F ζ hζ U R P H μG hμG hR realization v)
  · intro v s hs
    refine ⟨KPContActualFormIMSIdentity.collar_error_integrable F ζ hζ U R P H partition s, ?_⟩
    exact KPContActualFormIMSIdentity.ims_identity F ζ hζ U R P H μG hμG hR realization
      partition A ht v s hs

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.VariationalChartEquation
section






noncomputable section
open scoped Classical NumberField ContDiff ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContFriedrichsChartVariational

open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

open KPContActualCotangentCountableShrinking

set_option synthInstance.maxHeartbeats 200000 in
private theorem orbifold_action_mem (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (O : OrbifoldChart F ζ hζ U R P H i x)
    (σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x)
    (y : SymmetricSpace F) (hy : y ∈ O.neighborhood) :
    (σ.val : KPCuspArithmetic.PGL2 F) • y ∈ O.neighborhood := by
  let τ : MulAction.stabilizer (ArchComponent F ζ hζ U R P H i) x :=
    ⟨⟨complexProjectiveEmbedding F σ.val.val,
      ⟨σ.val.val, σ.val.property, rfl⟩⟩, by
      change complexProjectiveEmbedding F σ.val.val • x = x
      rw [complexProjectiveEmbedding_smul]
      exact σ.property⟩
  have h := Set.mem_image_of_mem (fun z : SymmetricSpace F => τ • z) hy
  rw [O.invariant τ] at h
  change complexProjectiveEmbedding F σ.val.val • y ∈ O.neighborhood at h
  simpa only [complexProjectiveEmbedding_smul] using h

private theorem compact_shrinking (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (O : OrbifoldChart F ζ hζ U R P H i x)
    (K : Set (SymmetricSpace F)) (hK : IsCompact K) (hKO : K ⊆ O.neighborhood) :
    ∃ a : ShrunkChart F ζ hζ U R P H,
      a.component = i ∧ a.center = x ∧ K ⊆ a.domain := by
  let G := MulAction.stabilizer (Component F ζ hζ U R P H i) x
  letI : Finite G := chart_stabilizer_finite F ζ hζ U R P H i x O
  letI := Fintype.ofFinite G
  let L := ⋃ g : G, (fun y : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • y) '' K
  have hLc : IsCompact L := isCompact_iUnion fun g =>
    hK.image (KPCuspSiegel.continuous_action F g.val.val)
  have hLO : L ⊆ O.neighborhood := by
    intro y hy
    obtain ⟨g, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    exact orbifold_action_mem F ζ hζ U R P H i x O g z (hKO hz)
  obtain ⟨W, hWo, hLW, hWsub, hWc⟩ :=
    exists_open_between_and_isCompact_closure hLc O.isOpen hLO
  let V := ⋂ g : G, (fun y : SymmetricSpace F => (g.val : KPCuspArithmetic.PGL2 F) • y) ⁻¹' W
  have hVo : IsOpen V := isOpen_iInter_of_finite fun g =>
    hWo.preimage (KPCuspSiegel.continuous_action F g.val.val)
  have hVW : V ⊆ W := by
    intro y hy
    simpa using Set.mem_iInter.mp hy (1 : G)
  have hKV : K ⊆ V := by
    intro y hy
    apply Set.mem_iInter.mpr
    intro g
    exact hLW (Set.mem_iUnion.mpr ⟨g, y, hy, rfl⟩)
  refine ⟨⟨i, x, O, V, hVo,
    hWc.of_isClosed_subset isClosed_closure (closure_mono hVW),
    (closure_mono hVW).trans hWsub, ?_⟩, rfl, rfl, hKV⟩
  intro g
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    apply Set.mem_iInter.mpr
    intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, ← mul_smul] using
      Set.mem_iInter.mp hz (h * g)
  · intro hy
    refine ⟨(g.val : KPCuspArithmetic.PGL2 F)⁻¹ • y, ?_, smul_inv_smul _ _⟩
    apply Set.mem_iInter.mpr
    intro h
    simpa only [Set.mem_preimage, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul] using
      Set.mem_iInter.mp hy (h * g⁻¹)

theorem closed_ball_shrinking (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (O : OrbifoldChart F ζ hζ U R P H i x)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆
      chartDomain F ζ hζ U R P H i x O) :
    ∃ a : KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H,
      a.component = i ∧ a.center = x ∧
        coordinates F '' KPContLocalCubeEmbedding.closedCarrier A ⊆ a.domain := by
  exact compact_shrinking F ζ hζ U R P H i x O _
    ((isCompact_closedBall A.center A.radius).image (coordinates F).continuous)
    (by rintro y ⟨p, hp, rfl⟩; exact hA hp)

open KPContLocalEnergy in
private theorem weighted_test_integrable {n : ℕ} {B : LocalBall n}
    {cρ Cρ κ Λ : ℝ} (D : Coefficients B cρ Cρ κ Λ)
    (w : BallL2 B) (φ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => (D.density x : ℂ) * w x * star (φ x))
      (volume.restrict B.carrier) := by
  have hD : MemLp (fun x => (D.density x : ℂ)) ⊤ (volume.restrict B.carrier) := by
    apply memLp_top_of_bound
      ((Complex.ofRealCLM.continuous.comp_continuousOn D.density_smooth.continuousOn).aestronglyMeasurable
        B.toOpens.isOpen.measurableSet) (max |cρ| |Cρ|)
    apply ae_restrict_of_forall_mem B.toOpens.isOpen.measurableSet
    intro x hx
    change ‖(D.density x : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hb := D.density_bounds x hx
    exact abs_le_max_abs_abs hb.1 hb.2
  have hw : MemLp (fun x => (D.density x : ℂ) * w x) 2
      (volume.restrict B.carrier) := hD.fun_mul (Lp.memLp w)
  exact hw.integrable_mul
    ((φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).star)

open KPContLocalEnergy in

theorem weakEquation_shift {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (ξ : IntegerSobolev B 1)
    (h : BallL2 B) (hξ : WeakEquation D 0 ξ h) (z : ℂ) :
    WeakEquation D z ξ (h - z • value ξ) := by
  intro φ
  have he := hξ φ
  simp only [zero_mul, sub_zero] at he
  have hr : (∫ x in B.carrier, (D.density x : ℂ) *
      (h - z • value ξ) x * star (φ x)) =
      (∫ x in B.carrier, (D.density x : ℂ) * h x * star (φ x)) -
        z * (∫ x in B.carrier, (D.density x : ℂ) * value ξ x * star (φ x)) := by
    calc
      _ = ∫ x in B.carrier, ((D.density x : ℂ) * h x * star (φ x) -
          z * ((D.density x : ℂ) * value ξ x * star (φ x))) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub h (z • value ξ), Lp.coeFn_smul z (value ξ)] with x hx hs
        rw [hx]
        simp only [Pi.sub_apply]
        rw [hs]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by
        rw [integral_sub (weighted_test_integrable D h φ)
          ((weighted_test_integrable D (value ξ) φ).const_mul z), integral_const_mul]
  exact he ▸ hr.symm

theorem chart_normalization_pos (i : Fin (H.atlas U).componentCount)
    (x : SymmetricSpace F) (O : OrbifoldChart F ζ hζ U R P H i x) :
    0 < ((H.disintegration U).componentWeight i /
      (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)).toReal := by
  apply ENNReal.toReal_pos
  · exact (ENNReal.div_pos (ne_of_gt ((H.disintegration U).positive_componentWeight i))
      (ENNReal.natCast_ne_top (isotropyOrder F ζ hζ U R P H i x))).ne'
  · exact (ENNReal.div_lt_top ((H.disintegration U).finite_componentWeight i).ne
      (by exact_mod_cast (isotropyOrder_pos F ζ hζ U R P H i x O).ne')).ne

open KPContLocalEnergy

 def reindexedBall {n m : ℕ} (e : Fin n ≃ Fin m) (A : LocalBall n) : LocalBall m where
  dimension_pos := by
    have hnm : n = m := by simpa using Fintype.card_congr e
    exact hnm ▸ A.dimension_pos
  center := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e A.center
  radius := A.radius
  radius_pos := A.radius_pos
 def reindexedIndex {n m : ℕ} (e : Fin n ≃ Fin m) (α : MultiIndex n 1) : MultiIndex m 1 :=
  ⟨fun j => α.val (e.symm j), by
    change (∑ j, (α.val (e.symm j)).val) ≤ 1
    rw [e.symm.sum_comp (fun i => (α.val i).val)]
    exact α.property⟩
 theorem reindexedBall_preimage {n m : ℕ} (e : Fin n ≃ Fin m) (A : LocalBall n) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) ⁻¹' (reindexedBall e A).carrier = A.carrier := by
  ext p
  simp only [LocalBall.carrier, reindexedBall, Set.mem_preimage, Metric.mem_ball]
  rw [(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).isometry.dist_eq]
private theorem index_cases {n : ℕ} (α : MultiIndex n 1) :
    α = zeroIndex n 1 ∨ ∃ i : Fin n, α = firstIndex i := by
  by_cases hz : ∀ i, (α.val i).val = 0
  · left
    apply Subtype.ext
    funext i
    exact Fin.ext (hz i)
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    right
    refine ⟨i, ?_⟩
    have hone : (α.val i).val = 1 := by omega
    apply Subtype.ext
    funext j
    apply Fin.ext
    by_cases hji : j = i
    · subst j; simpa [firstIndex] using hone
    · have hj : (α.val j).val = 0 := by
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (α.val i).val)
          (show ({i,j} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
        have h := α.property
        simp [Finset.sum_pair (Ne.symm hji), hone] at hsum
        omega
      simpa [firstIndex, hji] using hj
 theorem reindexed_zero {n m : ℕ} (e : Fin n ≃ Fin m) :
    reindexedIndex e (zeroIndex n 1) = zeroIndex m 1 := by rfl
private theorem reindexed_first {n m : ℕ} (e : Fin n ≃ Fin m) (j : Fin n) :
    reindexedIndex e (firstIndex j) = firstIndex (e j) := by
  apply Subtype.ext
  funext k
  simp [reindexedIndex, firstIndex, e.symm_apply_eq]
private theorem reindex_direction {n m : ℕ} (e : Fin n ≃ Fin m) (j : Fin n) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (EuclideanSpace.single j 1) =
      EuclideanSpace.single (e j) 1 := by
  ext k
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, PiLp.single_apply,
    e.symm_apply_eq, Pi.single_apply]
 def pullbackTest {n m : ℕ} (e : Fin n ≃ Fin m) (A : LocalBall n)
    (φ : TestFunction A.toOpens ℂ ⊤) : TestFunction (reindexedBall e A).toOpens ℂ ⊤ where
  toFun := fun p => φ ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm p)
  contDiff' := φ.contDiff.comp (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.contDiff
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.toHomeomorph
  tsupport_subset' := by
    let he := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.toHomeomorph
    have hs : Function.support (φ ∘ he) = he ⁻¹' Function.support φ := rfl
    have heq : (fun p => φ ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm p)) =
        φ ∘ he := by
      funext p
      simp [he, Function.comp_def, LinearIsometryEquiv.coe_toHomeomorph]
    rw [heq, tsupport]
    rw [hs, ← he.preimage_closure]
    intro p hp
    have hp' := φ.tsupport_subset hp
    have hx : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) (he p) ∈ (reindexedBall e A).carrier := by
      rw [← Set.mem_preimage, reindexedBall_preimage]
      exact hp'
    change p ∈ (reindexedBall e A).carrier
    simpa only [he, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.apply_symm_apply] using hx
 theorem reindex_test_derivative {n m : ℕ} (e : Fin n ≃ Fin m) (A : LocalBall n)
    (φ : TestFunction A.toOpens ℂ ⊤) (α : MultiIndex n 1) (p : Space n) :
    coordinateDerivative α (fun q => φ q) p =
      coordinateDerivative (reindexedIndex e α)
        (fun q => pullbackTest e A φ q) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e p) := by
  let E : Space n ≃ₗᵢ[ℝ] Space m := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  rcases index_cases α with rfl | ⟨j,rfl⟩
  · rw [reindexed_zero]
    rw [show coordinateDerivative (zeroIndex n 1) (fun q => φ q) = (fun q => φ q) from
      KPContLocalEnergy.SobolevEnergyEstimates.coordinateDerivative_zeroIndex _]
    rw [show coordinateDerivative (zeroIndex m 1) (fun q => pullbackTest e A φ q) =
        (fun q => pullbackTest e A φ q) from KPContLocalEnergy.SobolevEnergyEstimates.coordinateDerivative_zeroIndex _]
    change φ p = φ ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e p))
    rw [LinearIsometryEquiv.symm_apply_apply]
  · rw [reindexed_first]
    have hd : ∀ {k : ℕ} (i : Fin k), (firstIndex i).directions = [i] :=
      fun i => KPContLocalEnergy.SobolevEnergyEstimates.firstIndex_directions i
    simp only [coordinateDerivative, hd, coordinateDerivativeList]
    change fderiv ℝ (fun q => φ q) p (EuclideanSpace.single j 1) =
      fderiv ℝ (fun q => φ (E.symm q)) (E p) (EuclideanSpace.single (e j) 1)
    have h := φ.contDiff.differentiable (by simp)
    change fderiv ℝ (fun q => φ q) p (EuclideanSpace.single j 1) =
      fderiv ℝ (φ ∘ E.symm) (E p) (EuclideanSpace.single (e j) 1)
    rw [fderiv_comp _ (h (E.symm (E p))) E.symm.differentiableAt]
    simp only [ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.symm_apply_apply]
    have hf : fderiv ℝ (E.symm : Space m → Space n) (E p) =
        E.symm.toContinuousLinearEquiv.toContinuousLinearMap := E.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv
    rw [hf]
    change _ = fderiv ℝ (fun q => φ q) p (E.symm (EuclideanSpace.single (e j) 1))
    rw [← reindex_direction e j]
    simp only [E, LinearIsometryEquiv.symm_apply_apply]

 theorem reindexed_degree {n m : ℕ} (e : Fin n ≃ Fin m) (α : MultiIndex n 1) :
    (reindexedIndex e α).degree = α.degree := by
  unfold MultiIndex.degree
  change (∑ j, (α.val (e.symm j)).val) = _
  exact e.symm.sum_comp (fun i => (α.val i).val)
 def sobolevPullback {n m : ℕ} (e : Fin n ≃ Fin m) (A : LocalBall n)
    (h : IntegerSobolev (reindexedBall e A) 1) : IntegerSobolev A 1 where
  derivatives α := Lp.compMeasurePreserving (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
    (by
      have hm := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).measurePreserving.restrict_preimage
        (reindexedBall e A).toOpens.isOpen.measurableSet
      change MeasurePreserving (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
        (volume.restrict ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) ⁻¹' (reindexedBall e A).carrier))
        (volume.restrict (reindexedBall e A).carrier) at hm
      rw [reindexedBall_preimage] at hm
      exact hm) (h.derivatives (reindexedIndex e α))
  weak_derivatives := by
    intro α φ
    let E : Space n ≃ₗᵢ[ℝ] Space m := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    have hm : MeasurePreserving E (volume.restrict A.carrier)
        (volume.restrict (reindexedBall e A).carrier) := by
      have hh := E.measurePreserving.restrict_preimage (reindexedBall e A).toOpens.isOpen.measurableSet
      change MeasurePreserving E
        (volume.restrict (E ⁻¹' (reindexedBall e A).carrier))
        (volume.restrict (reindexedBall e A).carrier) at hh
      change MeasurePreserving (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
        (volume.restrict ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) ⁻¹' (reindexedBall e A).carrier))
        (volume.restrict (reindexedBall e A).carrier) at hh
      rw [reindexedBall_preimage] at hh
      exact hh
    have he := h.weak_derivatives (reindexedIndex e α) (pullbackTest e A φ)
    rw [reindexed_degree] at he
    have hz := reindexed_zero e
    have hz' : reindexedIndex e (⟨fun _ => 0, by simp⟩ : MultiIndex n 1) =
        (⟨fun _ => 0, by simp⟩ : MultiIndex m 1) := hz
    rw [← hm.integral_comp E.toHomeomorph.measurableEmbedding
      (fun x => h.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex m 1) x *
        coordinateDerivative (reindexedIndex e α) (fun y => pullbackTest e A φ y) x),
      ← hm.integral_comp E.toHomeomorph.measurableEmbedding
        (fun x => h.derivatives (reindexedIndex e α) x * pullbackTest e A φ x)] at he
    have hval := Lp.coeFn_compMeasurePreserving (h.derivatives (reindexedIndex e (zeroIndex n 1))) hm
    have hder := Lp.coeFn_compMeasurePreserving (h.derivatives (reindexedIndex e α)) hm
    have hl : (∫ x in A.carrier,
        (Lp.compMeasurePreserving E hm (h.derivatives (reindexedIndex e (zeroIndex n 1)))) x *
          coordinateDerivative α (fun y => φ y) x) =
        ∫ x in A.carrier, h.derivatives (zeroIndex m 1) (E x) *
          coordinateDerivative (reindexedIndex e α) (fun y => pullbackTest e A φ y) (E x) := by
      apply integral_congr_ae
      filter_upwards [hval] with x hx
      rw [hx, reindexed_zero, reindex_test_derivative]
      rfl
    have hr : (∫ x in A.carrier,
        (Lp.compMeasurePreserving E hm (h.derivatives (reindexedIndex e α))) x * φ x) =
        ∫ x in A.carrier, h.derivatives (reindexedIndex e α) (E x) * pullbackTest e A φ (E x) := by
      apply integral_congr_ae
      filter_upwards [hder] with x hx
      rw [hx]
      change h.derivatives (reindexedIndex e α) (E x) * φ x =
        h.derivatives (reindexedIndex e α) (E x) * φ (E.symm (E x))
      rw [LinearIsometryEquiv.symm_apply_apply]
    change (∫ x in A.carrier, (Lp.compMeasurePreserving E hm
        (h.derivatives (reindexedIndex e (zeroIndex n 1)))) x * coordinateDerivative α (fun y => φ y) x) =
      (-1 : ℂ)^α.degree * (∫ x in A.carrier, (Lp.compMeasurePreserving E hm
        (h.derivatives (reindexedIndex e α))) x * φ x)
    rw [hl, hr]
    exact he

 def canonicalIndex : Fin (KPCuspLogShape.dimension F * 3) ≃
    Fin (3 * KPContCotangentActualOverlap.d F) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr
    (KPContCotangentActualOverlap.placeEquiv F ζ hζ).symm (Equiv.refl _)).trans
      (KPContActualCotangentChartRestriction.coefficientIndex (F := F)))

private theorem canonical_coordinate (p : Space (KPCuspLogShape.dimension F * 3)) :
    KPContActualSectorChartEquivariantInputs.toActual (F := F) (ζ := ζ) (hζ := hζ)
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (canonicalIndex F ζ hζ) p) = coordinates F p := by
  funext i
  apply Prod.ext
  · apply Complex.ext <;> simp [KPContActualSectorChartEquivariantInputs.toActual,
      KPContActualSectorChartEquivariantInputs.baseReindex,
      KPContCotangentActualOverlap.labeledA, CotangentLogCoframe.A,
      KPContActualCotangentChartRestriction.coefficientIndex, canonicalIndex,
      LinearIsometryEquiv.piLpCongrLeft_apply, coordinates, KPArchRealCoordinates.coordinates]
  · simp [KPContActualSectorChartEquivariantInputs.toActual,
      KPContActualSectorChartEquivariantInputs.baseReindex,
      KPContCotangentActualOverlap.labeledA, CotangentLogCoframe.A,
      KPContActualCotangentChartRestriction.coefficientIndex, canonicalIndex,
      LinearIsometryEquiv.piLpCongrLeft_apply, coordinates, KPArchRealCoordinates.coordinates]

private theorem canonical_ball_inside (i : Fin (H.atlas U).componentCount)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (a : ShrunkChart F ζ hζ U R P H) (ha : coordinates F '' KPContLocalCubeEmbedding.closedCarrier A ⊆ a.domain) :
    KPContActualSectorFormWeakLocalization.InteriorBall (H := H) a
      (reindexedBall (canonicalIndex F ζ hζ) A) := by
  constructor
  · change IsCompact (closure (Metric.ball
      (reindexedBall (canonicalIndex F ζ hζ) A).center A.radius))
    rw [closure_ball _ (ne_of_gt A.radius_pos)]
    exact isCompact_closedBall _ _
  · intro p hp
    let E : Space (KPCuspLogShape.dimension F * 3) ≃ₗᵢ[ℝ]
        Space (3 * KPContCotangentActualOverlap.d F) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (canonicalIndex F ζ hζ)
    have hp' : E.symm p ∈ KPContLocalCubeEmbedding.closedCarrier A := by
      change E.symm p ∈ Metric.closedBall A.center A.radius
      change p ∈ closure (Metric.ball (E A.center) A.radius) at hp
      rw [closure_ball _ (ne_of_gt A.radius_pos)] at hp
      rw [Metric.mem_closedBall] at hp ⊢
      have hd := E.isometry.dist_eq (E.symm p) A.center
      rw [LinearIsometryEquiv.apply_symm_apply] at hd
      rw [hd] at hp
      exact hp
    change KPContActualSectorChartEquivariantInputs.toActual p ∈ a.domain
    have he := canonical_coordinate F ζ hζ (E.symm p)
    change KPContActualSectorChartEquivariantInputs.toActual (E (E.symm p)) = _ at he
    rw [LinearIsometryEquiv.apply_symm_apply] at he
    rw [he]
    exact ha ⟨_,hp',rfl⟩

private theorem exists_sobolev_value (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
    (hμG : μG.IsHaarMeasure) (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (v : (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization).closure.domain) :
    ∃ ξ : IntegerSobolev A 1, value ξ = restriction F ζ hζ U R P H i x O m A hA v.val := by
  obtain ⟨a, hai, hac, ha⟩ := closed_ball_shrinking F ζ hζ U R P H i x O A hA
  let e := canonicalIndex F ζ hζ
  let E : Space (KPCuspLogShape.dimension F * 3) ≃ₗᵢ[ℝ]
      Space (3 * KPContCotangentActualOverlap.d F) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let B := reindexedBall e A
  have hB := canonical_ball_inside F ζ hζ U R P H i A a ha
  obtain ⟨s, r, hs, hr, hw⟩ := (kp_cont_actual_sector_form_weak_localization
    F ζ hζ μG hμG U R hR P H realization).closed_gradient v
  obtain ⟨ε,hε⟩ := QuotientGroup.mk_surjective m
  change phaseClass F ζ hζ U ε = m at hε
  obtain ⟨h, hv, hd⟩ := hw a B hB ε
  obtain ⟨g,hg,hgLp,hgU,f₀,hf₀,hfLp,havg,hfU,hgen,hiso⟩ :=
    KPContSectorExactBorelRepresentatives.exists_exact_borel_representative F ζ hζ R U v.val
  let f : BorelL2Scalars F ζ hζ U R := ⟨⟨f₀,hgen⟩,hf₀,hfLp⟩
  have hf : scalarEmbedding F ζ hζ U R P H f = v.val := by
    apply Subtype.ext
    rw [scalarEmbedding_coe]
    exact hfU
  have ht : mk F ζ hζ U R P H s = mk F ζ hζ U R P H (borelS F ζ hζ U R P H f) := by
    rw [← hs, ← sectorLineIsometry_toSector F ζ hζ U R P H f]
    exact congrArg (sectorLineIsometry F ζ hζ U R P H) hf.symm
  have hscalar := KPContActualSectorCoordinateNullEquivalence.scalar_ae_of_mk_eq s
    (borelS F ζ hζ U R P H f) ht a B hB
  have hm : MeasurePreserving E (volume.restrict A.carrier) (volume.restrict B.carrier) := by
    have hh := E.measurePreserving.restrict_preimage B.toOpens.isOpen.measurableSet
    change MeasurePreserving E (volume.restrict (E ⁻¹' B.carrier)) (volume.restrict B.carrier) at hh
    have he : E ⁻¹' B.carrier = A.carrier := reindexedBall_preimage e A
    rwa [he] at hh
  have hvp := hm.quasiMeasurePreserving.ae (hv.and hscalar)
  refine ⟨sobolevPullback e A h, ?_⟩
  apply Lp.ext
  have hp := Lp.coeFn_compMeasurePreserving (h.derivatives (reindexedIndex e (zeroIndex _ 1))) hm
  have hre := restriction_representative F ζ hζ U R P H i x O m A hA v.val f hf
  filter_upwards [hp, hvp, hre, ae_restrict_mem A.toOpens.isOpen.measurableSet] with p hp hvp hre hpa
  change value (sobolevPullback e A h) p = restriction F ζ hζ U R P H i x O m A hA v.val p
  change (Lp.compMeasurePreserving E hm (h.derivatives (reindexedIndex e (zeroIndex _ 1)))) p = _
  rw [hp, reindexed_zero]
  change h.derivatives (KPContActualSectorFormWeakLocalization.zeroIndex _) (E p) = _
  rw [hvp.1, hre]
  have hsp : KPContActualSectorFormWeakLocalization.scalarCoordinate s a (E p) =
      KPContActualSectorFormWeakLocalization.scalarCoordinate (borelS F ζ hζ U R P H f) a (E p) := hvp.2
  rw [hsp, ← hε, frameCoefficient_class]
  congr 1
  have hmem : (KPContActualSectorChartEquivariantInputs.baseReindex (F := F)).symm (E p) ∈
      KPContCotangentOverlapRationalBranches.omega a :=
    hB.2 (subset_closure (show E p ∈ B.carrier from by
      rw [← Set.mem_preimage, reindexedBall_preimage]; exact hpa))
  simp only [KPContActualSectorFormWeakLocalization.scalarCoordinate,
    KPContActualSectorTestDifferentialDescent.liftExtension]
  rw [dif_pos hmem]
  simp only [KPContActualSectorSmoothTestModules.sectionFields,
    KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
    KPContCotangentActualOverlap.ChartKind.representative, map_one, Units.val_one, one_mul, one_smul]
  change ((borelS F ζ hζ U R P H f).val a.component).val
    (KPContActualSectorChartEquivariantInputs.toActual (E p)) = _
  rw [hai]
  have he := canonical_coordinate F ζ hζ p
  change KPContActualSectorChartEquivariantInputs.toActual (E p) = coordinates F p at he
  rw [he]
  rfl

private theorem diagonal_pairing {n : ℕ} (a : Fin n → ℝ) (b c : Fin n → ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, ((Matrix.diagonal a) i j : ℂ) * b j * c i) =
      ∑ i : Fin n, (a i : ℂ) * b i * c i := by
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diagonal_apply, apply_ite (fun t : ℝ => (t : ℂ)),
    mul_ite, ite_mul]

private theorem weakEquation_zero_of_diagonal_pairing {n : ℕ} {A : LocalBall n}
    {cρ Cρ κ Λ : ℝ} (D : Coefficients A cρ Cρ κ Λ)
    (ρ : Space n → ℝ) (g : Space n → Fin n → ℝ)
    (hρ : D.density = ρ) (hg : D.matrix = fun p => Matrix.diagonal (g p))
    (ξ : IntegerSobolev A 1) (h : BallL2 A)
    (he : ∀ φ : TestFunction A.toOpens ℂ ⊤,
      (∫ p in A.carrier, (ρ p : ℂ) * ∑ j, (g p j : ℂ) * gradient ξ j p *
        star (coordinateDerivativeList [j] (fun q => φ q) p)) =
      ∫ p in A.carrier, (ρ p : ℂ) * h p * star (φ p)) :
    WeakEquation D 0 ξ h := by
  intro φ
  simp only [zero_mul, sub_zero]
  rw [hρ,hg]
  have hdiag : (fun p => (ρ p : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
      ((Matrix.diagonal (g p)) i j : ℂ) * gradient ξ j p *
        star (coordinateDerivativeList [i] (fun q => φ q) p)) =
      fun p => (ρ p : ℂ) * ∑ j : Fin n, (g p j : ℂ) * gradient ξ j p *
        star (coordinateDerivativeList [j] (fun q => φ q) p) := by
    funext p
    rw [diagonal_pairing]
  rw [hdiag]
  exact he φ

theorem exists_xi (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ))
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
    (u : (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization).domain)
    (z : ℂ) :
    ∃ ξ : IntegerSobolev A 1,
      KPContLocalEnergy.value ξ = restriction F ζ hζ U R P H i x O m A hA u.val ∧
      KPContLocalEnergy.WeakEquation D z ξ
        (restriction F ζ hζ U R P H i x O m A hA
          (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization u - z • u.val)) := by
  have hv := (kp_cont_actual_sector_friedrichs_synthesis
    F ζ hζ μG hμG U R hR P H realization).variational
  obtain ⟨hu, hvar⟩ := (hv u.val
    (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization u)).mp
      ⟨u.property,rfl⟩
  obtain ⟨ξ,hξ⟩ := exists_sobolev_value F ζ hζ U R P H μG hμG hR realization i x O m A hA ⟨u.val,hu⟩
  refine ⟨ξ,hξ,?_⟩
  have hzero : WeakEquation D 0 ξ
      (restriction F ζ hζ U R P H i x O m A hA
        (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization u)) := by
    apply weakEquation_zero_of_diagonal_pairing D (density F)
      (fun p j => if (finProdFinEquiv.symm j).2 = 2 then 1 else
        Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) hρ hg
    intro φ
    obtain ⟨f,_,_,hs,hg'⟩ := KPContFriedrichsChartProjectedPairings.projected_test_pairings
      F ζ hζ U R P H μG hμG hR realization i x O m A hA φ
    have he := congrArg star (hvar
      (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f))
    change star (closedGradientForm
      (KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization)
      ⟨u.val,hu⟩ (KPContActualSectorFriedrichsSynthesis.formTest F ζ hζ U R P H μG hμG hR realization f)) =
      star (inner ℂ (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization u)
        (KPContActualSectorTestEmbeddings.iota f)) at he
    rw [hg' ⟨u.val,hu⟩ ξ hξ, hs] at he
    have hc : (((H.disintegration U).componentWeight i /
        (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)).toReal : ℂ) ≠ 0 := by
      exact_mod_cast (chart_normalization_pos F ζ hζ U R P H i x O).ne'
    exact mul_left_cancel₀ hc he
  have ht := weakEquation_shift D ξ _ hzero z
  rw [hξ] at ht
  simpa only [map_sub, map_smul] using ht

end DedekindZetaZeroFree.KPContFriedrichsChartVariational

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.CompactRemainderEstimate
section








set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCompactRemainderEstimate

open KPContActualSquareEndPartition KPContActualFormLocalRestrictionCompact

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def errorSup {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T) : ℝ :=
  sSup (Set.range (collarError F ζ hζ U R P H partition.χ₀ partition.χ))

def coefficient (ε : ℝ) {T : ℝ}
    (partition : SquareEndPartition F ζ hζ U R P H T) : ℝ :=
  KPContActualCuspRadialFormComparison.d F -
    min (ε / 2) (KPContActualCuspRadialFormComparison.d F / 2) +
    errorSup F ζ hζ U R P H partition

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "HU" => KPContSectorClosedLpSubspace.H F ζ hζ R U
local notation "Q" => KPContActualFormIMSIdentity.Q_U F ζ hζ U R P H μG hμG hR realization
local notation "jU" => KPContActualFormIMSIdentity.j_U F ζ hζ U R P H μG hμG hR realization
local notation "qU" => KPContActualFormIMSIdentity.q_U F ζ hζ U R P H μG hμG hR realization
local notation "BU" => KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR realization
local notation "bU" => b_U F ζ hζ U R P H μG hμG hR realization
local notation "AU" => KPContActualSectorFriedrichsSynthesis.A_U F ζ hζ U R P H μG hμG hR realization
local notation "ΔU" => KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization
local notation "dF" => KPContActualCuspRadialFormComparison.d F
local notation "μcov" => KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U
local notation "qcov" => KPContSectorCoveredQuotientVocabulary.q F ζ hζ U

def Kε (ε : ℝ) {T : ℝ} (partition : SquareEndPartition F ζ hζ U R P H T)
    (multiplier : MultiplierData F ζ hζ U R P H μG hμG hR realization
      (fun x => (partition.ρ.val x : ℂ))) : HU →L[ℂ] HU :=
  (Real.sqrt (coefficient F ζ hζ U R P H ε partition) : ℂ) •
    (multiplier.M_ρ.comp BU)

structure Construction (ε : ℝ) where
  positive_dimension : 0 < dF
  eta_positive : 0 < min (ε / 2) (dF / 2)
  eta_le_epsilon : min (ε / 2) (dF / 2) ≤ ε
  a_positive : 0 < dF - min (ε / 2) (dF / 2)
  T : ℝ
  above_end_starts : AboveEndStarts F ζ hζ U R P H T

  exterior_bound : ∀ (c : KPContActualCuspRadialFormComparison.Cusp F ζ hζ U R P H)
      (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H),
    KPContActualSectorSmoothTestModules.scalarSupport f.val ⊆
      KPContActualCuspRadialFormComparison.endSet F ζ hζ U R P H c T →
    (dF - min (ε / 2) (dF / 2)) * ‖KPContActualSectorTestEmbeddings.iota f‖ ^ 2 ≤
      KPContActualCuspRadialFormComparison.q_U F ζ hζ U R P H μG hμG hR realization
        (KPContActualCuspRadialFormComparison.coreLift F ζ hζ U R P H
          μG hμG hR realization f)
  partition : SquareEndPartition F ζ hζ U R P H T
  ims : KPContActualFormIMSIdentity.Properties F ζ hζ U R P H
    μG hμG hR realization partition
  rho_smooth : SmoothScalar F ζ hζ U R P H (fun x => (partition.ρ.val x : ℂ))
  rho_compact : HasCompactSupport (fun x => (partition.ρ.val x : ℂ))
  multiplier : MultiplierData F ζ hζ U R P H μG hμG hR realization
    (fun x => (partition.ρ.val x : ℂ))

  multiplier_binding : multiplier.M_ρ = partition.rho_multiplier.op
  error_sup_nonnegative : 0 ≤ errorSup F ζ hζ U R P H partition
  error_le_sup : ∀ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ x ≤
    errorSup F ζ hζ U R P H partition
  coefficient_nonnegative : 0 ≤ coefficient F ζ hζ U R P H ε partition

  form_bound : ∀ v : Q,
    (dF - min (ε / 2) (dF / 2)) * ‖jU v‖ ^ 2 ≤
      qU v + coefficient F ζ hζ U R P H ε partition * ‖multiplier.M_ρ (jU v)‖ ^ 2

  inverse_form_energy : ∀ u : HU, qU (bU u) = (inner ℂ (BU u) (u - BU u)).re
  remainder_compact : IsCompactOperator
    (Kε F ζ hζ U R P H μG hμG hR realization ε partition multiplier)
  remainder_norm_sq : ∀ u : HU,
    ‖Kε F ζ hζ U R P H μG hμG hR realization ε partition multiplier u‖ ^ 2 =
      coefficient F ζ hζ U R P H ε partition * ‖multiplier.M_ρ (BU u)‖ ^ 2
  remainder_estimate : ∀ u : HU,
    (dF - ε) * ‖BU u‖ ^ 2 ≤ (inner ℂ (BU u) (u - BU u)).re +
      ‖Kε F ζ hζ U R P H μG hμG hR realization ε partition multiplier u‖ ^ 2

private theorem coord_eq_closure_of_embedding
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : H →ₗ.[ℂ] V) (w : ClosedGradientSpace D) (u : D.closure.domain)
    (hw : closedGradientEmbedding D w = (u : H)) :
    closedGradientCoordinate D w = D.closure u := by
  have h := w.property
  simp only [closedGradientGraph, Submodule.mem_comap] at h
  rw [LinearPMap.mem_graph_iff] at h
  obtain ⟨y, hy1, hy2⟩ := h
  have hA : ((WithLp.linearEquiv 2 ℂ (H × V)) (w : WithLp 2 (H × V))).1 =
      closedGradientEmbedding D w := by
    simp only [WithLp.coe_linearEquiv, WithLp.ofLp_fst, closedGradientEmbedding,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, WithLp.fstL_apply]
  have hB : ((WithLp.linearEquiv 2 ℂ (H × V)) (w : WithLp 2 (H × V))).2 =
      closedGradientCoordinate D w := by
    simp only [WithLp.coe_linearEquiv, WithLp.ofLp_snd, closedGradientCoordinate,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, WithLp.sndL_apply]
  have hy1' : (y : H) = closedGradientEmbedding D w := hy1.trans hA
  have hy2' : D.closure y = closedGradientCoordinate D w := hy2.trans hB
  have hy : y = u := by
    apply Subtype.ext
    rw [hy1', hw]
  rw [← hy2', hy]

private theorem continuous_iff_isQuotientMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {q : X → Y} (hq : IsQuotientMap q)
    (f : Y → Z) : Continuous f ↔ Continuous (f ∘ q) := by
  refine ⟨fun h => h.comp hq.continuous, fun h => ?_⟩
  exact Continuous.mk fun s hs => by
    rw [← hq.isOpen_preimage]
    exact h.isOpen_preimage s hs

private theorem q_coordinates_here
    (a : KPContActualSectorSmoothTestModules.ActualChart (U := U) (H := H))
    (y : a.domain) :
    KPContCotangentOverlapRationalBranches.q a
        (KPContActualCotangentPieceHilbertSum.coordinates a y).val = a.toBase y := by
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      KPContCotangentActualOverlap.labeledA (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
        (KPContCotangentActualOverlap.labeledAInv (KPContCotangentActualOverlap.placeEquiv F ζ hζ) z)
      = z := by
    intro z; funext k; simp [KPContCotangentActualOverlap.labeledA,
      KPContCotangentActualOverlap.labeledAInv]
  simp only [KPContActualCotangentCountableShrinking.ShrunkChart.toBase,
    KPContCotangentOverlapRationalBranches.q,
    KPContActualCotangentPieceHilbertSum.coordinates]
  rw [hi]

private theorem lp_norm_sq_here {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : Lp ℂ 2 μ) : ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μ := by
  have hi := L2.inner_def (𝕜 := ℂ) w w
  have h2 : ∫ x, inner ℂ (w x) (w x) ∂μ = ((∫ x, ‖w x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have hcongr : ∫ x, inner ℂ (w x) (w x) ∂μ
        = ∫ x, ((‖w x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [inner_self_eq_norm_sq_to_K]; norm_num
    rw [hcongr]; exact integral_ofReal
  have h3 : (inner ℂ w w).re = ‖w‖ ^ 2 := by
    have hz : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_num
    rw [hz, Complex.ofReal_re]
  rw [← h3, hi, h2, Complex.ofReal_re]

private theorem norm_sq_ofReal_mul (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    ‖(r : ℂ) * z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]

private theorem measurable_sectionNorm_here (s : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H) :
    Measurable (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val) := by
  have hme : Measurable (fun x =>
      KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2) := by
    have h := ENNReal.measurable_toReal.comp
      (KPContSectorLineL2Isometry.squaredNorm_measurable F ζ hζ U R P H s.val s.property.1)
    simpa only [Function.comp_def, KPContSectorLineL2Isometry.squaredNorm,
      ENNReal.toReal_ofReal (sq_nonneg _)] using h
  have heq : KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val =
      fun x => Real.sqrt
        (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2) := by
    funext x
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
    obtain ⟨⟨i, w⟩, rfl⟩ := (H.atlas U).components.surjective x
    obtain ⟨z, rfl⟩ := Quotient.exists_rep w
    rw [KPContSectorSmoothFramesSupport.sectionNorm_component]
    exact norm_nonneg _
  rw [heq]; exact hme.sqrt

private theorem weighted_integral_eq_here {T : ℝ}
    (partition : SquareEndPartition F ζ hζ U R P H T)
    (w : Q) (s : KPContSectorLineL2Isometry.BorelL2Sections F ζ hζ U R P H)
    (hs : KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ U R P H (jU w) =
      KPContSectorLineL2Isometry.mk F ζ hζ U R P H s) :
    (∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) *
        ‖(jU w).val x‖ ^ 2
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) =
      ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ x *
        KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2
        ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  have hs' : (KPContSectorLineL2Isometry.lineToSector F ζ hζ U R P H).symm
      (jU w) = KPContSectorLineL2Isometry.mk F ζ hζ U R P H s := hs
  have hts : KPContSectorLineL2Isometry.toSector F ζ hζ U R P H s = jU w := by
    have h := congrArg (KPContSectorLineL2Isometry.lineToSector F ζ hζ U R P H) hs'
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hval : (jU w).val =
      (KPContSectorLineL2Isometry.representative_memLp F ζ hζ U R P H s).toLp
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val).val := by
    rw [← hts]; rfl
  have hcoe : (KPContSectorLineL2Isometry.representative_memLp F ζ hζ U R P H s).toLp
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val).val
      =ᵐ[KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U]
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val).val :=
    (KPContSectorLineL2Isometry.representative_memLp F ζ hζ U R P H s).coeFn_toLp
  have hstep1 : (∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) *
        ‖(jU w).val x‖ ^ 2
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) =
      ∫ x, collarError F ζ hζ U R P H partition.χ₀ partition.χ
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) *
        ‖(KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val).val x‖ ^ 2
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U := by
    apply integral_congr_ae
    filter_upwards [hcoe] with x hx
    rw [hval, hx]
  rw [hstep1]
  rw [show KPContActualSectorCotangentL2.muU F ζ hζ U R P =
      Measure.map (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U)
        (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) from
      (KPContSectorFixedPushforwardSupport.map_q_coveredMeasure F ζ hζ R P U).symm]
  rw [MeasureTheory.integral_map]
  · apply integral_congr_ae
    filter_upwards with x
    have hS : KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
        (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val) = s.val :=
      (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply s.val
    have hsn : KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) =
        ‖(KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ U R P H s.val).val x‖ := by
      conv_lhs => rw [← hS]
      exact KPContSectorSmoothFramesSupport.sectionNorm_pullback F ζ hζ U R P H _ x
    rw [hsn]
  · exact (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).aemeasurable
  · have hEc : Continuous (collarError F ζ hζ U R P H partition.χ₀ partition.χ) :=
      collarError_continuous_nonnegative F ζ hζ U R P H partition.χ₀ partition.χ |>.1
    have hm : Measurable (fun y => collarError F ζ hζ U R P H partition.χ₀ partition.χ y *
        KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val y ^ 2) :=
      hEc.measurable.mul ((measurable_sectionNorm_here F ζ hζ U R P H s).pow_const 2)
    exact hm.aestronglyMeasurable

theorem construction_nonempty (ε : ℝ) (hε : 0 < ε) :
    Nonempty (Construction F ζ hζ U R P H μG hμG hR realization ε) := by
  classical
  have hfr : KPContActualSectorTestFriedrichs.Properties F ζ hζ U R P H μG hμG hR
      realization :=
    kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG U R hR P H realization
  have hd : 0 < dF :=
    (kp_cont_actual_cusp_radial_form_comparison F ζ hζ μG hμG U R hR P H realization
      hfr).positive_dimension
  have hηpos : 0 < min (ε / 2) (dF / 2) := by
    rw [lt_min_iff]; exact ⟨by linarith, by linarith⟩
  have hηle : min (ε / 2) (dF / 2) ≤ ε := by
    have := min_le_left (ε / 2) (dF / 2); linarith
  have hapos : 0 < dF - min (ε / 2) (dF / 2) := by
    have := min_le_right (ε / 2) (dF / 2); linarith
  obtain ⟨T, hTthr, hextb⟩ :=
    (kp_cont_actual_cusp_exterior_form_bound F ζ hζ μG hμG U R hR P H realization
      hfr).exterior_lower_bound (min (ε / 2) (dF / 2)) hηpos
  obtain ⟨part⟩ := kp_cont_actual_square_end_partition F ζ hζ U R P H realization T hTthr
  obtain ⟨ims⟩ := kp_cont_actual_form_ims_identity F ζ hζ U R P H μG hμG hR realization T part
  have hρsm : SmoothScalar F ζ hζ U R P H (fun x => (part.ρ.val x : ℂ)) := by
    have hcont : Continuous (fun x => (part.ρ.val x : ℂ)) := by
      let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
      refine continuous_of_cover_nhds (s := fun n => (cover.chart n).baseDomain) ?_ ?_
      · intro x
        have hx : x ∈ ⋃ n, (cover.chart n).baseDomain := by
          rw [cover.covers]; exact Set.mem_univ x
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact ⟨n, (cover.properties n).base_open.mem_nhds hn⟩
      · intro n
        set a := cover.chart n
        have hP := KPContActualCotangentCountableShrinking.every_shrunkChart_properties F ζ hζ U R P H a
        obtain ⟨g, hg, hgv⟩ := part.ρ.smooth a
        have hloc : Continuous (fun y : a.domain =>
            (part.ρ.val (KPContCotangentOverlapRationalBranches.q a
              (KPContActualCotangentPieceHilbertSum.coordinates a y).val) : ℂ)) := by
          have heq : (fun y : a.domain =>
              (part.ρ.val (KPContCotangentOverlapRationalBranches.q a
                (KPContActualCotangentPieceHilbertSum.coordinates a y).val) : ℂ)) =
              fun y : a.domain =>
                (g (KPContActualCotangentPieceHilbertSum.coordinates a y).val : ℂ) := by
            funext y; rw [hgv (KPContActualCotangentPieceHilbertSum.coordinates a y)]
          rw [heq]
          exact Complex.continuous_ofReal.comp
            ((hg.continuousOn.domRestrict).comp
              (KPContActualCotangentPieceHilbertSum.coordinates_continuous a))
        have hquot : (fun z : a.baseDomain => (part.ρ.val z.val : ℂ)) ∘ a.quotientMap =
            fun y : a.domain =>
              (part.ρ.val (KPContCotangentOverlapRationalBranches.q a
                (KPContActualCotangentPieceHilbertSum.coordinates a y).val) : ℂ) := by
          funext y
          show (part.ρ.val (a.toBase y) : ℂ) = _
          rw [q_coordinates_here F ζ hζ U R P H a y]
        have hF' : Continuous (fun z : a.baseDomain => (part.ρ.val z.val : ℂ)) :=
          (continuous_iff_isQuotientMap hP.quotient _).mpr (hquot ▸ hloc)
        rw [continuousOn_iff_continuous_domRestrict]
        exact hF'
    refine ⟨hcont, fun a => ?_⟩
    obtain ⟨g, hg, hgv⟩ := part.ρ.smooth a
    refine ⟨fun x => (g x : ℂ), ?_, ?_⟩
    · simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.contDiff).comp_contDiffOn hg
    · intro x; exact congrArg (fun r : ℝ => (r : ℂ)) (hgv x)
  have hρc : HasCompactSupport (fun x => (part.ρ.val x : ℂ)) := by
    have h := part.compact_rho_support.comp_left (by simp : Complex.ofReal 0 = 0)
    simpa only [Function.comp_def] using h
  obtain ⟨mult⟩ :=
    multiplierData_nonempty F ζ hζ U R P H μG hμG hR realization
      (fun x => (part.ρ.val x : ℂ)) hρsm hρc
  have hsupBdd : BddAbove (Set.range (collarError F ζ hζ U R P H part.χ₀ part.χ)) := by
    obtain ⟨C, _, hC⟩ := part.error_bounded
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  have hsup : 0 ≤ errorSup F ζ hζ U R P H part := by
    rw [errorSup]
    rcases Set.eq_empty_or_nonempty
      (Set.range (collarError F ζ hζ U R P H part.χ₀ part.χ)) with h | hne
    · rw [h, Real.sSup_empty]
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨x, rfl⟩ := hy
      exact le_trans (part.error_nonnegative x) (le_csSup hsupBdd (Set.mem_range_self x))
  have hle : ∀ x, collarError F ζ hζ U R P H part.χ₀ part.χ x ≤
      errorSup F ζ hζ U R P H part := by
    intro x
    rw [errorSup]
    exact le_csSup hsupBdd (Set.mem_range_self x)
  have hcoef : 0 ≤ coefficient F ζ hζ U R P H ε part := by
    rw [coefficient]
    exact add_nonneg (le_of_lt hapos) hsup
  have hbind : mult.M_ρ = part.rho_multiplier.op := by
    ext u
    filter_upwards [mult.global_formula u, part.rho_multiplier.ae_apply u] with x hx1 hx2
    rw [hx1, hx2]
  have hcomp : IsCompactOperator
      (Kε F ζ hζ U R P H μG hμG hR realization ε part mult) := by
    rw [Kε]
    exact mult.localized_compact.smul
      (Real.sqrt (coefficient F ζ hζ U R P H ε part) : ℂ)
  have hsqrt : ‖(Real.sqrt (coefficient F ζ hζ U R P H ε part) : ℂ)‖ =
      Real.sqrt (coefficient F ζ hζ U R P H ε part) := by
    rw [show (Real.sqrt (coefficient F ζ hζ U R P H ε part) : ℂ) =
        algebraMap ℝ ℂ (Real.sqrt (coefficient F ζ hζ U R P H ε part)) from rfl,
      RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hnsq : ∀ u : HU, ‖Kε F ζ hζ U R P H μG hμG hR realization ε part mult u‖ ^ 2 =
      coefficient F ζ hζ U R P H ε part * ‖mult.M_ρ (BU u)‖ ^ 2 := by
    intro u
    rw [Kε, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
      hsqrt, mul_pow, Real.sq_sqrt hcoef]
  have hformbound : ∀ v : Q,
      (dF - min (ε / 2) (dF / 2)) * ‖jU v‖ ^ 2 ≤
        qU v + coefficient F ζ hζ U R P H ε part * ‖mult.M_ρ (jU v)‖ ^ 2 := by

    have hcusp : ∀ (c : KPContActualCuspRadialFormComparison.Cusp F ζ hζ U R P H) (v : Q),
        (dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A (some c) v)‖ ^ 2 ≤
          qU (ims.A (some c) v) := by
      intro c
      have hcont : Continuous (fun v : Q =>
          qU (ims.A (some c) v) - (dF - min (ε / 2) (dF / 2)) *
            ‖jU (ims.A (some c) v)‖ ^ 2) := by
        have h1 : Continuous (fun v : Q => qU (ims.A (some c) v)) := by
          show Continuous (fun v : Q => ‖KPContActualFormIMSIdentity.closedGradient F ζ hζ U R P H
            μG hμG hR realization (ims.A (some c) v)‖ ^ 2)
          exact (((KPContActualFormIMSIdentity.closedGradient F ζ hζ U R P H μG hμG hR
            realization).comp (ims.A (some c))).continuous.norm.pow 2)
        have h2 : Continuous (fun v : Q => ‖jU (ims.A (some c) v)‖ ^ 2) :=
          ((((jU).comp (ims.A (some c))).continuous).norm.pow 2)
        exact h1.sub (continuous_const.mul h2)
      have hnonneg : ∀ v ∈ Set.range (KPContActualFormIMSIdentity.coreLift F ζ hζ U R P H
          μG hμG hR realization),
          0 ≤ qU (ims.A (some c) v) - (dF - min (ε / 2) (dF / 2)) *
            ‖jU (ims.A (some c) v)‖ ^ 2 := by
        rintro v ⟨f, rfl⟩
        have hsupp : KPContActualSectorSmoothTestModules.scalarSupport
            (KPContActualSectorTestDifferentialDescent.scalarMultiply (part.χ c) f).val ⊆
            KPContActualCuspRadialFormComparison.endSet F ζ hζ U R P H c T := by
          refine subset_trans ?_ (part.cusp_support_in_tail c)
          rw [KPContActualSectorSmoothTestModules.scalarSupport, tsupport]
          apply closure_mono
          rintro x ⟨a, y, hq, hne⟩
          simp only [Function.mem_support]
          intro hzero
          exact hne (by
            show (KPContActualSectorTestDifferentialDescent.scalarMultiply (part.χ c) f).val a y = 0
            rw [show (KPContActualSectorTestDifferentialDescent.scalarMultiply (part.χ c) f).val a y =
                KPContActualSectorTestDifferentialDescent.cutoffLift (part.χ c) a y * f.val a y
                from rfl,
              KPContActualSectorTestDifferentialDescent.cutoffLift, hq, hzero,
              Complex.ofReal_zero, zero_mul])
        have hext := hextb c (KPContActualSectorTestDifferentialDescent.scalarMultiply
          (part.χ c) f) hsupp
        have hA : ims.A (some c) (KPContActualFormIMSIdentity.coreLift F ζ hζ U R P H
            μG hμG hR realization f) =
            KPContActualFormIMSIdentity.coreLift F ζ hζ U R P H μG hμG hR realization
              (KPContActualSectorTestDifferentialDescent.scalarMultiply (part.χ c) f) :=
          ims.test_lift (some c) f
        rw [hA]
        have hjs : jU (KPContActualFormIMSIdentity.coreLift F ζ hζ U R P H μG hμG hR
            realization (KPContActualSectorTestDifferentialDescent.scalarMultiply (part.χ c) f)) =
            KPContActualSectorTestEmbeddings.iota
              (KPContActualSectorTestDifferentialDescent.scalarMultiply (part.χ c) f) :=
          KPContActualFormIMSIdentity.coreLift_scalar F ζ hζ U R P H μG hμG hR realization _
        rw [hjs]
        have hqe : qU (KPContActualFormIMSIdentity.coreLift F ζ hζ U R P H μG hμG hR
            realization (KPContActualSectorTestDifferentialDescent.scalarMultiply (part.χ c) f)) =
            KPContActualCuspRadialFormComparison.q_U F ζ hζ U R P H μG hμG hR realization
              (KPContActualCuspRadialFormComparison.coreLift F ζ hζ U R P H μG hμG hR
                realization (KPContActualSectorTestDifferentialDescent.scalarMultiply
                  (part.χ c) f)) := rfl
        rw [hqe]
        linarith [hext]
      intro v
      have hv : v ∈ closure {b | 0 ≤ qU (ims.A (some c) b) -
          (dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A (some c) b)‖ ^ 2} :=
        closure_mono (show Set.range (KPContActualFormIMSIdentity.coreLift
          F ζ hζ U R P H μG hμG hR realization) ⊆
            {b | 0 ≤ qU (ims.A (some c) b) -
              (dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A (some c) b)‖ ^ 2} from
            fun _ hb => hnonneg _ hb)
          (by rw [Dense.closure_eq (KPContActualFormIMSIdentity.coreLift_dense
              F ζ hζ U R P H μG hμG hR realization)]; exact Set.mem_univ v)
      exact le_of_sub_nonneg ((isClosed_le continuous_const hcont).closure_subset hv)
    intro v

    obtain ⟨s, hs⟩ := ims.line_representative v
    have hims := (ims.ims v s hs).2
    have hsplit : ∑ i : KPContActualFormIMSIdentity.Index F ζ hζ U R P H,
        ‖jU (ims.A i v)‖ ^ 2 =
        ‖jU (ims.A none v)‖ ^ 2 +
          ∑ c : KPContActualCuspRadialFormComparison.Cusp F ζ hζ U R P H,
            ‖jU (ims.A (some c) v)‖ ^ 2 := Fintype.sum_option _
    have hcore_nonneg : 0 ≤ qU (ims.A none v) := by
      show 0 ≤ ‖KPContActualFormIMSIdentity.closedGradient F ζ hζ U R P H μG hμG hR
        realization (ims.A none v)‖ ^ 2
      positivity
    have hcusp_sum : ∑ c : KPContActualCuspRadialFormComparison.Cusp F ζ hζ U R P H,
        (dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A (some c) v)‖ ^ 2 ≤
        ∑ c : KPContActualCuspRadialFormComparison.Cusp F ζ hζ U R P H,
          qU (ims.A (some c) v) :=
      Finset.sum_le_sum (fun c _ => hcusp c v)
    have hsum_opt : ∑ c : KPContActualCuspRadialFormComparison.Cusp F ζ hζ U R P H,
        qU (ims.A (some c) v) ≤
        ∑ i : KPContActualFormIMSIdentity.Index F ζ hζ U R P H, qU (ims.A i v) := by
      rw [Fintype.sum_option (fun i => qU (ims.A i v))]
      exact le_add_of_nonneg_left hcore_nonneg

    have herr : (dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A none v)‖ ^ 2 +
        (∫ x, collarError F ζ hζ U R P H part.χ₀ part.χ x *
          KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2
          ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) ≤
        coefficient F ζ hζ U R P H ε part * ‖mult.M_ρ (jU v)‖ ^ 2 := by
        have ha : (0 : ℝ) ≤ dF - min (ε / 2) (dF / 2) := le_of_lt hapos

        obtain ⟨V, _hVopen, hVsub, hVone⟩ := part.rho_one_neighborhood
        have hpt : ∀ x : KPContActualSquareEndPartition.Base F ζ hζ U,
            (dF - min (ε / 2) (dF / 2)) * part.χ₀.val x ^ 2 +
              collarError F ζ hζ U R P H part.χ₀ part.χ x ≤
            coefficient F ζ hζ U R P H ε part * part.ρ.val x ^ 2 := by
          intro x
          by_cases hx : x ∈ V
          · have h1 : part.ρ.val x = 1 := hVone x hx
            have hχ2 : part.χ₀.val x ^ 2 ≤ 1 := by nlinarith [part.core_range x]
            have hmul : (dF - min (ε / 2) (dF / 2)) * part.χ₀.val x ^ 2 ≤
                dF - min (ε / 2) (dF / 2) := by
              simpa using mul_le_mul_of_nonneg_left hχ2 ha
            have hE := hle x
            rw [h1, one_pow, mul_one, coefficient]
            linarith
          · have hχ0 : part.χ₀.val x = 0 := by
              by_contra h
              exact hx (hVsub (Or.inl (subset_closure (Function.mem_support.mpr h))))
            have hE0 : collarError F ζ hζ U R P H part.χ₀ part.χ x = 0 := by
              by_contra h
              exact hx (hVsub (Or.inr (subset_closure (Function.mem_support.mpr h))))
            rw [hχ0, hE0]
            linarith [mul_nonneg hcoef (sq_nonneg (part.ρ.val x))]

        have hcore_sq : Integrable (fun x =>
            ‖(part.core_multiplier.op (jU v)).val x‖ ^ 2) μcov :=
          (Lp.memLp (part.core_multiplier.op (jU v) : Lp ℂ 2 μcov)).integrable_norm_pow (p := 2)
            (by norm_num)
        have hrho_sq : Integrable (fun x =>
            ‖(part.rho_multiplier.op (jU v)).val x‖ ^ 2) μcov :=
          (Lp.memLp (part.rho_multiplier.op (jU v) : Lp ℂ 2 μcov)).integrable_norm_pow (p := 2)
            (by norm_num)
        have hw_sq : Integrable (fun x => ‖(jU v).val x‖ ^ 2) μcov :=
          (Lp.memLp (jU v : Lp ℂ 2 μcov)).integrable_norm_pow (p := 2) (by norm_num)
        have hcore_int : Integrable (fun x =>
            (dF - min (ε / 2) (dF / 2)) *
              ‖(part.core_multiplier.op (jU v)).val x‖ ^ 2) μcov :=
          hcore_sq.const_mul _
        have hrho_int : Integrable (fun x =>
            coefficient F ζ hζ U R P H ε part *
              ‖(part.rho_multiplier.op (jU v)).val x‖ ^ 2) μcov :=
          hrho_sq.const_mul _
        have hE_int : Integrable (fun x =>
            collarError F ζ hζ U R P H part.χ₀ part.χ (qcov x) *
              ‖(jU v).val x‖ ^ 2) μcov := by
          refine Integrable.mono_nonneg
            (g := fun x => errorSup F ζ hζ U R P H part * ‖(jU v).val x‖ ^ 2)
            (hw_sq.const_mul _) ?_ ?_ ?_
          · exact ((((collarError_continuous_nonnegative F ζ hζ U R P H part.χ₀
                part.χ).1.comp
                (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U)).measurable.aemeasurable).mul
              ((Lp.aestronglyMeasurable (jU v : Lp ℂ 2 μcov)).norm.aemeasurable.pow_const 2)).aestronglyMeasurable
          · filter_upwards with x
            exact mul_nonneg (part.error_nonnegative (qcov x)) (sq_nonneg _)
          · filter_upwards with x
            exact mul_le_mul_of_nonneg_right (hle (qcov x)) (sq_nonneg _)

        have hcore_ae := part.core_multiplier.ae_apply (jU v)
        have hrho_ae := part.rho_multiplier.ae_apply (jU v)
        have hpt_ae : (fun x =>
            (dF - min (ε / 2) (dF / 2)) *
                ‖(part.core_multiplier.op (jU v)).val x‖ ^ 2 +
              collarError F ζ hζ U R P H part.χ₀ part.χ (qcov x) *
                ‖(jU v).val x‖ ^ 2)
            ≤ᵐ[μcov] fun x => coefficient F ζ hζ U R P H ε part *
              ‖(part.rho_multiplier.op (jU v)).val x‖ ^ 2 := by
          filter_upwards [hcore_ae, hrho_ae] with x hcx hrx
          rw [hcx, hrx, norm_sq_ofReal_mul _ (part.core_range (qcov x)).1,
            norm_sq_ofReal_mul _ (part.rho_range (qcov x)).1]
          calc (dF - min (ε / 2) (dF / 2)) *
                (part.χ₀.val (qcov x) ^ 2 * ‖(jU v).val x‖ ^ 2) +
                collarError F ζ hζ U R P H part.χ₀ part.χ (qcov x) *
                  ‖(jU v).val x‖ ^ 2
              = ((dF - min (ε / 2) (dF / 2)) * part.χ₀.val (qcov x) ^ 2 +
                  collarError F ζ hζ U R P H part.χ₀ part.χ (qcov x)) *
                  ‖(jU v).val x‖ ^ 2 := by ring
            _ ≤ (coefficient F ζ hζ U R P H ε part * part.ρ.val (qcov x) ^ 2) *
                  ‖(jU v).val x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hpt (qcov x)) (sq_nonneg _)
            _ = coefficient F ζ hζ U R P H ε part *
                  (part.ρ.val (qcov x) ^ 2 * ‖(jU v).val x‖ ^ 2) := by ring
        have hA0 : jU (ims.A none v) = part.core_multiplier.op (jU v) := by
          have h := DFunLike.congr_fun (ims.intertwines none) v
          simpa only [ContinuousLinearMap.comp_apply,
            KPContActualFormIMSIdentity.sectorMultiplier] using h
        have hnorm_core : ‖part.core_multiplier.op (jU v)‖ ^ 2 =
            ‖(part.core_multiplier.op (jU v) : Lp ℂ 2 μcov)‖ ^ 2 := by
          rw [Submodule.norm_coe]
        have hnorm_rho : ‖part.rho_multiplier.op (jU v)‖ ^ 2 =
            ‖(part.rho_multiplier.op (jU v) : Lp ℂ 2 μcov)‖ ^ 2 := by
          rw [Submodule.norm_coe]
        rw [hA0, hbind, hnorm_core, hnorm_rho,
          lp_norm_sq_here (μ := μcov) (part.core_multiplier.op (jU v) : Lp ℂ 2 μcov),
          lp_norm_sq_here (μ := μcov) (part.rho_multiplier.op (jU v) : Lp ℂ 2 μcov),
          ← weighted_integral_eq_here F ζ hζ U R P H μG hμG hR realization part v s hs,
          ← MeasureTheory.integral_const_mul (dF - min (ε / 2) (dF / 2))
            (fun x => ‖(part.core_multiplier.op (jU v)).val x‖ ^ 2),
          ← MeasureTheory.integral_add hcore_int hE_int,
          ← MeasureTheory.integral_const_mul (coefficient F ζ hζ U R P H ε part)
            (fun x => ‖(part.rho_multiplier.op (jU v)).val x‖ ^ 2)]
        exact MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x =>
            add_nonneg (mul_nonneg ha (sq_nonneg _))
              (mul_nonneg (part.error_nonnegative (qcov x)) (sq_nonneg _)))
          hrho_int hpt_ae
    calc (dF - min (ε / 2) (dF / 2)) * ‖jU v‖ ^ 2
        = (dF - min (ε / 2) (dF / 2)) *
            ∑ i : KPContActualFormIMSIdentity.Index F ζ hζ U R P H, ‖jU (ims.A i v)‖ ^ 2 := by
          rw [ims.mass]
      _ = (dF - min (ε / 2) (dF / 2)) * (‖jU (ims.A none v)‖ ^ 2 +
            ∑ c : KPContActualCuspRadialFormComparison.Cusp F ζ hζ U R P H,
              ‖jU (ims.A (some c) v)‖ ^ 2) := by rw [hsplit]
      _ = (dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A none v)‖ ^ 2 +
            ∑ c : KPContActualCuspRadialFormComparison.Cusp F ζ hζ U R P H,
              (dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A (some c) v)‖ ^ 2 := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ (dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A none v)‖ ^ 2 +
            ∑ c : KPContActualCuspRadialFormComparison.Cusp F ζ hζ U R P H,
              qU (ims.A (some c) v) := by linarith [hcusp_sum]
      _ ≤ (dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A none v)‖ ^ 2 +
            ∑ i : KPContActualFormIMSIdentity.Index F ζ hζ U R P H, qU (ims.A i v) :=
          by linarith [hsum_opt]
      _ = (dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A none v)‖ ^ 2 +
            (qU v + ∫ x, collarError F ζ hζ U R P H part.χ₀ part.χ x *
              KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2
              ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by rw [hims]
      _ = qU v + ((dF - min (ε / 2) (dF / 2)) * ‖jU (ims.A none v)‖ ^ 2 +
            ∫ x, collarError F ζ hζ U R P H part.χ₀ part.χ x *
              KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ U R P H s.val x ^ 2
              ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) := by ring
      _ ≤ qU v + coefficient F ζ hζ U R P H ε part * ‖mult.M_ρ (jU v)‖ ^ 2 :=
          by linarith [herr]
  have hjbU : ∀ u : HU, jU (bU u) = BU u := fun u => by
    have h := DFunLike.congr_fun
      (b_U_properties F ζ hζ U R P H μG hμG hR realization).1 u
    simpa using h
  have hife : ∀ u : HU, qU (bU u) = (inner ℂ (BU u) (u - BU u)).re := by
    intro u
    have hvar := hfr.friedrichs.variational
    obtain ⟨hR, h1, h2⟩ := hfr.friedrichs.genuine_inverse
    have hΔeq : ΔU ⟨BU u, hR u⟩ = u - BU u := by
      have h := h1 u
      rw [neg_smul, one_smul, sub_neg_eq_add] at h
      exact eq_sub_of_add_eq h
    obtain ⟨hmem, hform⟩ := (hvar (BU u) (u - BU u)).mp ⟨hR u, hΔeq⟩
    have hv := hform ⟨BU u, hmem⟩
    have hq : qU (bU u) = closedGradientEnergy AU ⟨BU u, hmem⟩ := by
      show ‖closedGradientCoordinate AU (bU u)‖ ^ 2 =
        closedGradientEnergy AU ⟨BU u, hmem⟩
      rw [coord_eq_closure_of_embedding AU (bU u) ⟨BU u, hmem⟩ (hjbU u),
        closedGradientEnergy]
    have hre : (inner ℂ (BU u) (u - BU u)).re =
        closedGradientEnergy AU ⟨BU u, hmem⟩ := by
      rw [← inner_conj_symm (𝕜 := ℂ) (BU u) (u - BU u), Complex.conj_re]
      rw [← hv, closedGradientForm, closedGradientEnergy, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [hq, ← hre]
  have hest : ∀ u : HU, (dF - ε) * ‖BU u‖ ^ 2 ≤
      (inner ℂ (BU u) (u - BU u)).re +
        ‖Kε F ζ hζ U R P H μG hμG hR realization ε part mult u‖ ^ 2 := by
    intro u
    have h1 := hformbound (bU u)
    have hjb := hjbU u
    rw [hjb, hife u, ← hnsq u] at h1
    calc (dF - ε) * ‖BU u‖ ^ 2
        ≤ (dF - min (ε / 2) (dF / 2)) * ‖BU u‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); linarith
      _ ≤ (inner ℂ (BU u) (u - BU u)).re +
          ‖Kε F ζ hζ U R P H μG hμG hR realization ε part mult u‖ ^ 2 := h1
  refine ⟨
    { positive_dimension := hd
      eta_positive := hηpos
      eta_le_epsilon := hηle
      a_positive := hapos
      T := T
      above_end_starts := hTthr
      exterior_bound := hextb
      partition := part
      ims := ims
      rho_smooth := hρsm
      rho_compact := hρc
      multiplier := mult
      multiplier_binding := hbind
      error_sup_nonnegative := hsup
      error_le_sup := hle
      coefficient_nonnegative := hcoef
      form_bound := hformbound
      inverse_form_energy := hife
      remainder_compact := hcomp
      remainder_norm_sq := hnsq
      remainder_estimate := hest }⟩

end DedekindZetaZeroFree.KPContActualCompactRemainderEstimate

namespace DedekindZetaZeroFree

theorem kp_cont_actual_compact_remainder_estimate
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    ∀ ε : ℝ, 0 < ε → ∃ K : KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ]
        KPContSectorClosedLpSubspace.H F ζ hζ R U,
      IsCompactOperator K ∧ ∀ u : KPContSectorClosedLpSubspace.H F ζ hζ R U,
        (KPContActualCuspRadialFormComparison.d F - ε) *
            ‖KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR realization u‖ ^ 2 ≤
          (inner ℂ
            (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR realization u)
            (u - KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H
              μG hμG hR realization u)).re + ‖K u‖ ^ 2 := by
  intro ε hε
  obtain ⟨c⟩ :=
    KPContActualCompactRemainderEstimate.construction_nonempty
      F ζ hζ U R P H μG hμG hR realization ε hε
  exact ⟨KPContActualCompactRemainderEstimate.Kε
      F ζ hζ U R P H μG hμG hR realization ε c.partition c.multiplier,
    c.remainder_compact, c.remainder_estimate⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSector.BelowThresholdResolvent
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorResolventSpecialization

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "Hactual" => KPContSectorClosedLpSubspace.H F ζ hζ R U
local notation "B" => KPContActualSectorFriedrichsSynthesis.B_U
  F ζ hζ U R P H μG hμG hR realization
local notation "Δ" => KPContActualSectorFriedrichsSynthesis.Δ_U
  F ζ hζ U R P H μG hμG hR realization
local notation "d" => (Module.finrank ℚ F : ℝ) / 2

def R_U (z : ℂ) : Hactual →L[ℂ] Hactual :=
  KPResolventPencil.shiftedResolvent B z

local notation "Ractual" => R_U F ζ hζ U R P H μG hμG hR realization

structure Properties : Prop where
  threshold_positive : 0 < d

  compact_remainder : ∀ ε : ℝ, 0 < ε →
    ∃ K : Hactual →L[ℂ] Hactual, IsCompactOperator K ∧
      ∀ u : Hactual, (d - ε) * ‖B u‖ ^ 2 ≤
        (inner ℂ (B u) (u - B u)).re + ‖K u‖ ^ 2

  resolvent_exact : ∀ z : ℂ, Ractual z = KPResolventPencil.shiftedResolvent B z
  norm_meromorphic : MeromorphicOn Ractual (KPBelowThresholdResolvent.domain d)
  full_inverse_region :
    KPResolventPencil.resolventSet Δ ∩ KPBelowThresholdResolvent.domain d =
      KPBelowThresholdResolvent.domain d \ KPBelowThresholdResolvent.poleSet Δ d
  base_inverse : KPResolventPencil.GenuineInverse Δ (-1) B
  base_value : Ractual (-1) = B
  bounded_positive : (B).IsPositive
  bounded_selfadjoint : IsSelfAdjoint B
  bounded_contraction : ‖B‖ ≤ 1
  norm_holomorphic_off_poles : AnalyticOnNhd ℂ Ractual
    (KPBelowThresholdResolvent.domain d \ KPBelowThresholdResolvent.poleSet Δ d)
  genuine_inverse_off_poles :
    ∀ z ∈ KPBelowThresholdResolvent.domain d \ KPBelowThresholdResolvent.poleSet Δ d,
      KPResolventPencil.GenuineInverse Δ z (Ractual z) ∧
      (∀ u : Hactual, Ractual z u ∈ (Δ).domain) ∧
      ∀ Q : Hactual →L[ℂ] Hactual, KPResolventPencil.GenuineInverse Δ z Q → Q = Ractual z

  poles_locally_finite : ∀ z ∈ KPBelowThresholdResolvent.domain d,
    ∃ r : ℝ, 0 < r ∧
      (KPBelowThresholdResolvent.poleSet Δ d ∩ Metric.closedBall z r).Finite

  exact_simple_poles : ∀ z ∈ KPBelowThresholdResolvent.domain d,
    z ∈ KPBelowThresholdResolvent.poleSet Δ d ↔
      meromorphicOrderAt Ractual z = ((-1 : ℤ) : WithTop ℤ)

  full_orthogonal_laurent :
    ∀ μ : ℝ, μ < d → KPBelowThreshold.eigenspace Δ μ ≠ ⊥ →
      0 ≤ μ ∧
      KPBelowThresholdResolvent.poleProjection B μ ≠ 0 ∧
      IsSelfAdjoint (KPBelowThresholdResolvent.poleProjection B μ) ∧
      KPBelowThresholdResolvent.poleProjection B μ *
        KPBelowThresholdResolvent.poleProjection B μ =
          KPBelowThresholdResolvent.poleProjection B μ ∧
      (KPBelowThresholdResolvent.poleProjection B μ).range =
        KPBelowThreshold.eigenspace Δ μ ∧
      FiniteDimensional ℂ (KPBelowThresholdResolvent.poleProjection B μ).range ∧
      (∀ u : Hactual, u ∈ KPBelowThreshold.eigenspace Δ μ →
        KPBelowThresholdResolvent.poleProjection B μ u = u) ∧
      Filter.Tendsto (fun z : ℂ => (z - (μ : ℂ)) • Ractual z)
        (𝓝[≠] (μ : ℂ)) (𝓝 (-KPBelowThresholdResolvent.poleProjection B μ)) ∧
      (¬ ∃ G : ℂ → (Hactual →L[ℂ] Hactual),
        ContinuousAt G (μ : ℂ) ∧ G =ᶠ[𝓝[≠] (μ : ℂ)] Ractual) ∧
      ∃ r : ℝ, 0 < r ∧
        Metric.ball (μ : ℂ) r ⊆ KPBelowThresholdResolvent.domain d ∧
        AnalyticOnNhd ℂ (KPIsolatedLaurent.holomorphicComplement B ((1 + μ)⁻¹))
          (Metric.ball (μ : ℂ) r) ∧
        ∀ z : ℂ, 0 < ‖z - (μ : ℂ)‖ → ‖z - (μ : ℂ)‖ < r →
          z ∈ KPResolventPencil.resolventSet Δ ∧
          Ractual z = ((μ : ℂ) - z)⁻¹ • KPBelowThresholdResolvent.poleProjection B μ +
            KPIsolatedLaurent.holomorphicComplement B ((1 + μ)⁻¹) z

end DedekindZetaZeroFree.KPContActualSectorResolventSpecialization

namespace DedekindZetaZeroFree

private theorem eigen_not_resolvent_aux
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Δ : H →ₗ.[ℂ] H) (μ : ℝ)
    (he : KPBelowThreshold.eigenspace Δ μ ≠ ⊥) :
    (μ : ℂ) ∉ KPResolventPencil.resolventSet Δ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_map).mp hx
  intro hres
  obtain ⟨R, hR⟩ := hres
  have h := hR.2.2 v
  have hz : Δ v - (μ : ℂ) • (v : H) = 0 := hv
  rw [hz, map_zero] at h
  exact hx0 h.symm

theorem kp_cont_actual_sector_resolvent_specialization
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSectorResolventSpecialization.Properties
      F ζ hζ U R P H μG hμG hR realization := by
  classical
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) / 2 := by
    have h1 : 0 < Module.finrank ℚ F := Module.finrank_pos
    positivity
  have hcoer : ∀ ε : ℝ, 0 < ε →
      ∃ K : KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ]
          KPContSectorClosedLpSubspace.H F ζ hζ R U,
        IsCompactOperator K ∧
        ∀ u : KPContSectorClosedLpSubspace.H F ζ hζ R U,
          ((Module.finrank ℚ F : ℝ) / 2 - ε) *
              ‖KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR
                realization u‖ ^ 2 ≤
            (inner ℂ
              (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR
                realization u)
              (u - KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR
                realization u)).re + ‖K u‖ ^ 2 :=
    kp_cont_actual_compact_remainder_estimate F ζ hζ μG hμG U R hR P H realization
  have hfr := (kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG U R hR P H
    realization).friedrichs
  obtain ⟨hmem, hbaseval, hBpos, hBsa, hBnorm, hmero, hregion, hanalytic,
    hinvoff, hpoles, hlaurent⟩ :=
    kp_cont_below_threshold_resolvent
      (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization)
      hfr.laplacian_dense
      (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR realization)
      ((Module.finrank ℚ F : ℝ) / 2) hd hfr.laplacian_selfadjoint
      hfr.laplacian_nonnegative hfr.genuine_inverse hcoer
  obtain ⟨_, _, _, _, _, _, hreal, _, _, _, hwindow, _⟩ :=
    kp_cont_resolvent_spectrum_transfer
      (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization)
      hfr.laplacian_dense
      (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR realization)
      ((Module.finrank ℚ F : ℝ) / 2) hd hfr.laplacian_selfadjoint
      hfr.laplacian_nonnegative hfr.genuine_inverse hcoer
  refine ⟨hd, hcoer, (fun z => rfl), ?_, hregion, hfr.genuine_inverse, ?_,
    hBpos, hBsa, hBnorm, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmero
  · exact hbaseval
  · exact hanalytic
  · intro z hz
    exact hinvoff z hz
  ·
    intro z hz
    by_cases hzim : z.im = 0
    ·
      have hzre : z.re < (Module.finrank ℚ F : ℝ) / 2 := by
        by_contra h
        exact hz ⟨z.re, not_lt.mp h, Complex.ext (by simp) (by simp [hzim])⟩
      set r : ℝ := ((Module.finrank ℚ F : ℝ) / 2 - z.re) / 2 with hrdef
      have hr : 0 < r := by rw [hrdef]; linarith
      have hbd : z.re + r < (Module.finrank ℚ F : ℝ) / 2 := by rw [hrdef]; linarith
      have hfin : (KPBelowThreshold.realSpectrum
          (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR
            realization) ∩ Set.Icc (z.re - r) (z.re + r)).Finite :=
        hwindow (z.re - r) (z.re + r) hbd
      refine ⟨r, hr, Set.Finite.subset (hfin.image Complex.ofReal) ?_⟩
      intro w hw
      obtain ⟨hwP, hwB⟩ := hw
      obtain ⟨μ, hμd, heμ, rfl⟩ := hwP
      rw [Metric.mem_closedBall, dist_eq_norm] at hwB
      have hz_eq : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzim])
      have habs : |μ - z.re| ≤ r := by
        rw [hz_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hwB
        exact hwB
      have hμmem : μ ∈ Set.Icc (z.re - r) (z.re + r) := by
        rw [Set.mem_Icc]
        exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
      have hμspec : μ ∈ KPBelowThreshold.realSpectrum
          (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR
            realization) :=
        (hreal μ).mpr (eigen_not_resolvent_aux
          (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR
            realization) μ heμ)
      exact ⟨μ, ⟨hμspec, hμmem⟩, rfl⟩
    ·
      set r : ℝ := |z.im| / 2 with hrdef
      have hr : 0 < r := by rw [hrdef]; exact half_pos (abs_pos.mpr hzim)
      have hempty : KPBelowThresholdResolvent.poleSet
          (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR
            realization) ((Module.finrank ℚ F : ℝ) / 2) ∩ Metric.closedBall z r = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hwP, hwB⟩ := hw
        obtain ⟨μ, -, -, rfl⟩ := hwP
        rw [Metric.mem_closedBall, dist_eq_norm] at hwB
        have h1 : |z.im| ≤ ‖(μ : ℂ) - z‖ := by
          have := RCLike.abs_im_le_norm ((μ : ℂ) - z)
          simpa using this
        have h2 : 2 * r = |z.im| := by rw [hrdef]; ring
        nlinarith [hwB, h1, h2, hr]
      refine ⟨r, hr, ?_⟩
      rw [hempty]
      exact Set.finite_empty
  · intro z hz
    exact hpoles z hz
  · intro μ hμd he
    obtain ⟨hμ0, hPne, hPsa, hPP, hPrange, hPfd, hTend, hNonrem, hDisk⟩ :=
      hlaurent μ hμd he
    have hfix : ∀ u : KPContSectorClosedLpSubspace.H F ζ hζ R U,
        u ∈ KPBelowThreshold.eigenspace
          (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR
            realization) μ →
        KPBelowThresholdResolvent.poleProjection
          (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR
            realization) μ u = u := by
      intro u hu
      have hu' : u ∈ (KPBelowThresholdResolvent.poleProjection
          (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR
            realization) μ).range := by
        rw [hPrange]; exact hu
      obtain ⟨v, hv⟩ := hu'
      rw [← hv]
      change (KPBelowThresholdResolvent.poleProjection
          (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR
            realization) μ *
        KPBelowThresholdResolvent.poleProjection
          (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR
            realization) μ) v =
        KPBelowThresholdResolvent.poleProjection
          (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR
            realization) μ v
      rw [hPP]
    exact ⟨hμ0, hPne, hPsa, hPP, hPrange, hPfd, hfix, hTend, hNonrem, hDisk⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Spherical.HilbertResolventGerms
section








noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree

private lemma analyticAt_clm_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℂ → E →L[ℂ] E} {B : ℂ → E} {x : ℂ}
    (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x) :
    AnalyticAt ℂ (fun z => A z (B z)) x :=
  (ContinuousLinearMap.analyticAt_bilinear (ContinuousLinearMap.id ℂ (E →L[ℂ] E))
    (A x, B x)).comp₂ hA hB

private lemma meromorphicAt_clm_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℂ → E →L[ℂ] E} {B : ℂ → E} {x : ℂ}
    (hA : MeromorphicAt A x) (hB : AnalyticAt ℂ B x) :
    MeromorphicAt (fun z => A z (B z)) x := by
  obtain ⟨n, hn⟩ := hA
  refine ⟨n, (analyticAt_clm_apply' hn hB).congr ?_⟩
  filter_upwards with z
  simp [ContinuousLinearMap.smul_apply]

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma analyticAt_clear {A : ℂ → E} {x : ℂ} (hA : AnalyticAt ℂ A x) :
    AnalyticAt ℂ (fun s : ℂ => (s-x) • A s) x :=
  (show AnalyticAt ℂ (fun s : ℂ => s-x) x by fun_prop).smul hA

private lemma clear_zero (A : E) (x : ℂ) : (x-x) • A = 0 := by simp

private lemma analytic_cleared_source {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {G : ℂ → V →L[ℂ] V} {h : ℂ → V} {x : ℂ}
    (hG : AnalyticAt ℂ G x) (hh : AnalyticAt ℂ h x) :
    AnalyticAt ℂ (fun s => -(G s (h s))) x := (analyticAt_clm_apply' hG hh).neg

private lemma cleared_source_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (G A : V →L[ℂ] V) (u : V) (c : ℂ) (heq : c • A = G) :
    -(G u) = c • (-(A u)) := by rw [← heq]; simp

private lemma cleared_source_center {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (G P : V →L[ℂ] V) (u : V) (c : ℂ) (heq : G = -c • P) :
    -(G u) = c • P u := by rw [heq]; simp

private lemma cleared_source_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (G : V →L[ℂ] V) (u : V) (heq : G = 0) : -(G u) = 0 := by rw [heq]; simp

private lemma clear_simple {A : ℂ → E} {x : ℂ} {L : E}
    (hA : MeromorphicAt A x) (ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt A x)
    (hl : Tendsto (fun s => (s-x) • A s) (𝓝[≠] x) (𝓝 L)) :
    ∃ G : ℂ → E, AnalyticAt ℂ G x ∧
      (fun s => (s-x) • A s) =ᶠ[𝓝[≠] x] G ∧ G x = L := by
  have hm : MeromorphicAt (fun s => (s-x) • A s) x :=
    (show AnalyticAt ℂ (fun s => s-x) x by fun_prop).meromorphicAt.smul hA
  have hn : 0 ≤ meromorphicOrderAt (fun s => (s-x) • A s) x := by
    change 0 ≤ meromorphicOrderAt ((fun s => s-x) • A) x
    rw [meromorphicOrderAt_smul (show MeromorphicAt (fun s => s-x) x from
      (show AnalyticAt ℂ (fun s => s-x) x by fun_prop).meromorphicAt) hA]
    simp only [meromorphicOrderAt_id_sub_const]
    calc
      0 = (1 : WithTop ℤ) + (-1) := by norm_num
      _ ≤ 1 + meromorphicOrderAt A x := add_le_add_right ho _
  obtain ⟨G, hG, heq⟩ := hm.meromorphicOrderAt_nonneg_iff.mp hn
  refine ⟨G, hG, heq, ?_⟩
  exact tendsto_nhds_unique (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hl.congr' heq)

private lemma pull_limit {A : ℂ → E} {a : ℂ → ℂ} {x : ℂ} {L : E}
    (ha : HasDerivAt a (deriv a x) x) (hne : deriv a x ≠ 0)
    (hinj : ∀ᶠ s in 𝓝 x, a s = a x → s = x)
    (hl : Tendsto (fun z => (z-a x) • A z) (𝓝[≠] (a x)) (𝓝 L)) :
    Tendsto (fun s => (s-x) • A (a s)) (𝓝[≠] x) (𝓝 ((deriv a x)⁻¹ • L)) := by
  have hat : Tendsto a (𝓝[≠] x) (𝓝[≠] (a x)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hinj.filter_mono nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin] with s hs hsx
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
        (fun h => hsx (hs h))
  have ht := (ha.tendsto_slope.inv₀ hne).smul (hl.comp hat)
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin, hat.eventually eventually_mem_nhdsWithin] with s hs hsa
  have hs' : s-x ≠ 0 := sub_ne_zero.mpr hs
  have hsa' : a s-a x ≠ 0 := sub_ne_zero.mpr hsa
  change ((s-x)⁻¹ * (a s-a x))⁻¹ • ((a s-a x) • A (a s)) = (s-x) • A (a s)
  rw [← mul_smul]
  congr 1
  field_simp

private lemma exists_ball_inter_subset_singleton {α : Type*} [MetricSpace α]
    {S : Set α} {z : α} {r : ℝ} (hr : 0 < r)
    (hfin : (S ∩ Metric.closedBall z r).Finite) (hz : z ∈ S) :
    ∃ r' : ℝ, 0 < r' ∧ S ∩ Metric.ball z r' ⊆ {z} := by
  by_cases hempty : (S ∩ Metric.closedBall z r) \ {z} = ∅
  · have hsub : S ∩ Metric.closedBall z r ⊆ {z} := by
      intro w hw
      by_contra hwz
      have hmem : w ∈ (S ∩ Metric.closedBall z r) \ {z} :=
        ⟨hw, by simpa [Set.mem_singleton_iff] using hwz⟩
      rw [hempty] at hmem
      exact hmem
    refine ⟨r / 2, by linarith, ?_⟩
    intro w hw
    obtain ⟨hwS, hwb⟩ := hw
    have hd : dist w z < r / 2 := Metric.mem_ball.mp hwb
    exact hsub ⟨hwS, Metric.mem_closedBall.mpr (by linarith)⟩
  · have hne : ((S ∩ Metric.closedBall z r) \ {z}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image ((S ∩ Metric.closedBall z r) \ {z})
      (fun w => dist w z) (hfin.subset Set.sdiff_subset) hne
    have haz : a ≠ z := by
      intro h; exact ha.2 (by simpa [Set.mem_singleton_iff, h] using rfl)
    have hpos : 0 < dist a z := dist_pos.mpr haz
    refine ⟨min (dist a z) r / 2, by positivity, ?_⟩
    intro w hw
    by_contra hwz
    obtain ⟨hwS, hwb⟩ := hw
    have hd : dist w z < min (dist a z) r / 2 := Metric.mem_ball.mp hwb
    have hwa : w ∈ (S ∩ Metric.closedBall z r) \ {z} :=
      ⟨⟨hwS, Metric.mem_closedBall.mpr (by linarith [min_le_right (dist a z) r])⟩,
        by simpa [Set.mem_singleton_iff] using hwz⟩
    have := hmin w hwa
    linarith [hd, this, min_le_left (dist a z) r]

private lemma exists_ball_disjoint_of_finite {α : Type*} [MetricSpace α]
    {S : Set α} {z : α} (hfin : S.Finite) (hz : z ∉ S) :
    ∃ r : ℝ, 0 < r ∧ S ∩ Metric.ball z r = ∅ := by
  by_cases hempty : S = ∅
  · exact ⟨1, one_pos, by rw [hempty]; simp⟩
  · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S (fun w => dist w z) hfin
      (Set.nonempty_iff_ne_empty.mpr hempty)
    have haz : a ≠ z := fun h => hz (h ▸ ha)
    have hpos : 0 < dist a z := dist_pos.mpr haz
    refine ⟨dist a z / 2, by linarith, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hwS, hwb⟩ := hw
    have hd : dist w z < dist a z / 2 := Metric.mem_ball.mp hwb
    have := hmin w hwS
    linarith [hd, this]

end DedekindZetaZeroFree

namespace DedekindZetaZeroFree.KPContActualHilbertSimpleGerms

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Hactual" => KPContActualAllCuspSource.Sector F ζ hζ C R P H U
local notation "d" => (Module.finrank ℚ F / 2 : ℕ)
local notation "a" => KPContinuation.spectralCoordinate (d : ℤ)

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)

local notation "Bactual" => KPContActualSectorFriedrichsSynthesis.B_U
  F ζ hζ level R P H μG hμG hR realization
local notation "Δactual" => KPContActualSectorFriedrichsSynthesis.Δ_U
  F ζ hζ level R P H μG hμG hR realization

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)

def v (s : ℂ) : Hactual :=
  -(KPResolventPencil.shiftedResolvent Bactual (a s) (source.h s))

def Sigma : Set ℂ :=
  {s ∈ Ω | a s ∈ KPBelowThresholdResolvent.poleSet Δactual (d : ℝ)}

local notation "vactual" => v F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source
local notation "Σactual" => Sigma F ζ hζ C R P H U μG hμG hR realization Ω

structure Properties : Prop where

  poles_locally_finite : ∀ s₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧
    Metric.ball s₀ r ⊆ Ω ∧ (Σactual ∩ Metric.closedBall s₀ r).Finite
  hilbert_meromorphic : MeromorphicOn vactual Ω

  simple_germs : ∀ s₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧
    Metric.ball s₀ r ⊆ Ω ∧ Metric.ball s₀ r ∩ Σactual ⊆ {s₀} ∧
    ∃ w : ℂ → Hactual, DifferentiableOn ℂ w (Metric.ball s₀ r) ∧
      (∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → w s = (s - s₀) • vactual s) ∧
      (s₀ ∈ Σactual → ∀ μ : ℝ, a s₀ = (μ : ℂ) →
        w s₀ = (deriv a s₀)⁻¹ • KPBelowThresholdResolvent.poleProjection Bactual μ (source.h s₀)) ∧
      (s₀ ∉ Σactual → w s₀ = 0)

  cleared_hilbert_germs : ∀ s₀ ∈ Ω, KPSphericalL2Formula.ClearedHilbertGerm vactual Ω s₀

  cleared_at_zero : 0 ∈ Ω → KPSphericalL2Formula.ClearedHilbertGerm vactual Ω 0

  domain_equation : ∀ s ∈ Ω \ Σactual, ∃ hv : vactual s ∈ (Δactual).domain,
    Δactual ⟨vactual s, hv⟩ - a s • vactual s = -(source.h s)

set_option synthInstance.maxSize 256 in
private theorem aux
    (hι : Function.Injective ι)
    (hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (hΩopen : IsOpen Ω) (hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (hf : DifferentiableOn ℂ f Ω) :
    Properties F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source := by
  classical
  haveI : NumberField.IsTotallyComplex F :=
    NumberField.nrRealPlaces_eq_zero_iff.mp H.totallyComplex
  have hfin : Module.finrank ℚ F = 2 * NumberField.InfinitePlace.nrComplexPlaces F :=
    NumberField.IsTotallyComplex.finrank F
  have hnat : (Module.finrank ℚ F / 2 : ℕ) = NumberField.InfinitePlace.nrComplexPlaces F := by
    rw [hfin]; omega
  have hdcast : (d : ℝ) = (Module.finrank ℚ F : ℝ) / 2 := by
    have h1 : d = NumberField.InfinitePlace.nrComplexPlaces F := hnat
    rw [h1, hfin]; push_cast; ring
  have hdZ : (0 : ℤ) < (d : ℤ) := by
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    have : (0 : ℕ) < d := by
      rw [show d = NumberField.InfinitePlace.nrComplexPlaces F from hnat]
      omega
    exact_mod_cast this

  have ha_inj : Set.InjOn a KPContinuation.spectralDomain := by
    intro s hs s' hs' heq
    have hdne : (d : ℂ) ≠ 0 := by
      have hdR : (0 : ℝ) < (d : ℝ) := by
        rw [hdcast]
        have : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
          exact_mod_cast Module.finrank_pos
        linarith
      have : ((d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdR)
      simpa using this
    simp only [KPContinuation.spectralCoordinate] at heq
    have hu : ((1 : ℂ) / 3 + 2 * s) ^ 2 = ((1 : ℂ) / 3 + 2 * s') ^ 2 := by
      have h1 := mul_left_cancel₀ hdne heq
      linear_combination -h1
    have hprod : (((1 : ℂ) / 3 + 2 * s) - ((1 : ℂ) / 3 + 2 * s')) *
        (((1 : ℂ) / 3 + 2 * s) + ((1 : ℂ) / 3 + 2 * s')) = 0 := by
      linear_combination hu
    rcases mul_eq_zero.mp hprod with h | h
    · have h2 : 2 * s = 2 * s' := by linear_combination h
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
    · exfalso
      have hre := congrArg Complex.re h
      have hs2 : -(1 : ℝ) / 6 < s.re := hs
      have hs3 : -(1 : ℝ) / 6 < s'.re := hs'
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      norm_num at hre
      linarith

  have hspec := kp_cont_actual_sector_resolvent_specialization
    F ζ hζ μG hμG level R hR P H realization
  let RR : ℂ → Hactual →L[ℂ] Hactual := KPResolventPencil.shiftedResolvent Bactual
  have ha_an (s : ℂ) : AnalyticAt ℂ a s := by
    unfold KPContinuation.spectralCoordinate
    fun_prop
  have ha_dom (s : ℂ) (hs : s ∈ Ω) :
      a s ∈ KPBelowThresholdResolvent.domain ((Module.finrank ℚ F : ℝ) / 2) := by
    have hh := KPContinuation.spectralCoordinate_avoids_thresholdRay (d : ℤ) hdZ
      (Set.mem_image_of_mem _ (hΩ hs))
    intro hp
    obtain ⟨μ, hμ, heq⟩ := hp
    apply hh
    have heq' : a s = (μ : ℂ) := heq.symm
    change (a s).im = 0 ∧ ((d : ℤ) : ℝ) ≤ (a s).re
    rw [heq']
    simpa only [Int.cast_natCast, Complex.ofReal_im, Complex.ofReal_re,
      hdcast, Set.mem_Ici, true_and] using hμ
  have hRa (s : ℂ) (hs : s ∈ Ω) : MeromorphicAt (fun s => RR (a s)) s :=
    (hspec.norm_meromorphic (a s) (ha_dom s hs)).comp_analyticAt (ha_an s)
  have hmero : MeromorphicOn vactual Ω := by
    intro s hs
    exact (meromorphicAt_clm_apply' (hRa s hs)
      (source.hilbert_holomorphic.analyticAt (hΩopen.mem_nhds hs))).neg
  have hop : ∀ s₀ ∈ Ω, ∃ G : ℂ → Hactual →L[ℂ] Hactual,
      AnalyticAt ℂ G s₀ ∧
      (fun s => (s-s₀) • RR (a s)) =ᶠ[𝓝[≠] s₀] G ∧
      (s₀ ∈ Σactual → ∀ μ : ℝ, a s₀ = (μ : ℂ) →
        G s₀ = -(deriv a s₀)⁻¹ • KPBelowThresholdResolvent.poleProjection Bactual μ) ∧
      (s₀ ∉ Σactual → G s₀ = 0) := by
    intro s₀ hs₀
    by_cases hp : s₀ ∈ Σactual
    · obtain ⟨_, μ, hμd, hμe, hμeq⟩ := hp
      have hpkeep : s₀ ∈ Σactual := ⟨hs₀, μ, hμd, hμe, hμeq⟩
      have hμd' : μ < (Module.finrank ℚ F : ℝ) / 2 := by simpa [hdcast] using hμd
      obtain ⟨_, _, _, _, _, _, _, hlim, _⟩ := hspec.full_orthogonal_laurent μ hμd' hμe
      have hμeq' : a s₀ = (μ : ℂ) := hμeq
      have hinj : ∀ᶠ s in 𝓝 s₀, a s = a s₀ → s = s₀ := by
        filter_upwards [hΩopen.mem_nhds hs₀] with s hs h
        exact ha_inj (hΩ hs) (hΩ hs₀) h
      have hlim' : Filter.Tendsto (fun s => (s-s₀) • RR (a s)) (𝓝[≠] s₀)
          (𝓝 ((deriv a s₀)⁻¹ • (-KPBelowThresholdResolvent.poleProjection Bactual μ))) := by
        apply pull_limit (A := RR) (L := -KPBelowThresholdResolvent.poleProjection Bactual μ) ((KPContinuation.spectralCoordinate_hasDerivAt (d : ℤ) s₀).differentiableAt.hasDerivAt)
          (KPContinuation.spectralCoordinate_deriv_ne_zero (d : ℤ) hdZ s₀ (hΩ hs₀)) hinj
        simpa only [hμeq', RR, KPContActualSectorResolventSpecialization.R_U] using hlim
      have ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s => RR (a s)) s₀ := by
        have he := (hspec.exact_simple_poles (a s₀) (ha_dom s₀ hs₀)).mp
          (by simpa only [hdcast] using (show a s₀ ∈ KPBelowThresholdResolvent.poleSet Δactual (d : ℝ) from hpkeep.2))
        rw [show (fun s => RR (a s)) = RR ∘ a from rfl,
          meromorphicOrderAt_comp_of_deriv_ne_zero (ha_an s₀)
          (KPContinuation.spectralCoordinate_deriv_ne_zero (d : ℤ) hdZ s₀ (hΩ hs₀))]
        exact le_of_eq he.symm
      obtain ⟨G, hG, heq, hval⟩ := clear_simple (hRa s₀ hs₀) ho hlim'
      refine ⟨G, hG, heq, ?_, fun hn => (hn hpkeep).elim⟩
      intro _ ν hν
      have : ν = μ := Complex.ofReal_injective (hν.symm.trans hμeq')
      subst ν
      simpa only [smul_neg, neg_smul] using hval
    · have hn : a s₀ ∈ KPBelowThresholdResolvent.domain ((Module.finrank ℚ F : ℝ) / 2) \
          KPBelowThresholdResolvent.poleSet Δactual ((Module.finrank ℚ F : ℝ) / 2) :=
        ⟨ha_dom s₀ hs₀, by simpa only [← hdcast, Sigma, Set.mem_setOf_eq, not_and,
          hs₀, true_implies] using hp⟩
      have hAn : AnalyticAt ℂ (fun s => RR (a s)) s₀ :=
        (hspec.norm_holomorphic_off_poles (a s₀) hn).comp (ha_an s₀)
      refine ⟨fun s => (s-s₀) • RR (a s), analyticAt_clear hAn,
        Filter.EventuallyEq.rfl, fun hp' => (hp hp').elim, ?_⟩
      intro _
      exact clear_zero (RR (a s₀)) s₀
  have hfinite : ∀ s₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧
      Metric.ball s₀ r ⊆ Ω ∧ (Σactual ∩ Metric.closedBall s₀ r).Finite := by
    intro s₀ hs₀
    obtain ⟨ρ, hρ, hfin⟩ := hspec.poles_locally_finite (a s₀) (ha_dom s₀ hs₀)
    have hevent : ∀ᶠ s in 𝓝 s₀, s ∈ Ω ∧ a s ∈ Metric.ball (a s₀) ρ :=
      Filter.Eventually.and (hΩopen.mem_nhds hs₀) ((ha_an s₀).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hρ))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hevent
    refine ⟨r/2, by positivity, ?_, ?_⟩
    · intro s hs
      exact (hball (lt_trans (Metric.mem_ball.mp hs) (by linarith))).1
    · apply Set.Finite.of_finite_image (f := a)
      · apply hfin.subset
        rintro z ⟨s, hs, rfl⟩
        have hsnear : dist s s₀ < r := lt_of_le_of_lt (Metric.mem_closedBall.mp hs.2) (by linarith)
        exact ⟨by simpa only [hdcast] using hs.1.2,
          Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp (hball hsnear).2))⟩
      · intro s hs t ht heq
        exact ha_inj (hΩ hs.1.1) (hΩ ht.1.1) heq
  have hisolate : ∀ s₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball s₀ r ⊆ Ω ∧
      Metric.ball s₀ r ∩ Σactual ⊆ {s₀} := by
    intro s₀ hs₀
    obtain ⟨r, hr, hrΩ, hfin⟩ := hfinite s₀ hs₀
    by_cases hp : s₀ ∈ Σactual
    · obtain ⟨r', hr', hiso⟩ := exists_ball_inter_subset_singleton hr hfin hp
      refine ⟨min r r', lt_min hr hr', (Metric.ball_subset_ball (min_le_left _ _)).trans hrΩ, ?_⟩
      intro s hs
      exact hiso ⟨hs.2, Metric.ball_subset_ball (min_le_right _ _) hs.1⟩
    · obtain ⟨r', hr', hiso⟩ := exists_ball_disjoint_of_finite hfin (by intro h; exact hp h.1)
      refine ⟨min r r', lt_min hr hr', (Metric.ball_subset_ball (min_le_left _ _)).trans hrΩ, ?_⟩
      intro s hs
      have hem : s ∈ (Σactual ∩ Metric.closedBall s₀ r) ∩ Metric.ball s₀ r' :=
        ⟨⟨hs.2, Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (Metric.mem_ball.mp hs.1) (min_le_left _ _)))⟩,
          Metric.ball_subset_ball (min_le_right _ _) hs.1⟩
      rw [hiso] at hem
      exact hem.elim
  have hgerms : ∀ s₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧
      Metric.ball s₀ r ⊆ Ω ∧ Metric.ball s₀ r ∩ Σactual ⊆ {s₀} ∧
      ∃ w : ℂ → Hactual, DifferentiableOn ℂ w (Metric.ball s₀ r) ∧
        (∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → w s = (s - s₀) • vactual s) ∧
        (s₀ ∈ Σactual → ∀ μ : ℝ, a s₀ = (μ : ℂ) →
          w s₀ = (deriv a s₀)⁻¹ • KPBelowThresholdResolvent.poleProjection Bactual μ (source.h s₀)) ∧
        (s₀ ∉ Σactual → w s₀ = 0) := by
    intro s₀ hs₀
    obtain ⟨G, hG, heq, hcenter, hzero⟩ := hop s₀ hs₀
    let w : ℂ → Hactual := fun s => -(G s (source.h s))
    have hw : AnalyticAt ℂ w s₀ := analytic_cleared_source hG
      (source.hilbert_holomorphic.analyticAt (hΩopen.mem_nhds hs₀))
    have heq' : ∀ᶠ s in 𝓝 s₀, s ≠ s₀ → (s-s₀) • RR (a s) = G s :=
      eventually_nhdsWithin_iff.mp heq
    obtain ⟨ρ, hρ, hρprop⟩ := Metric.eventually_nhds_iff.mp (hw.eventually_analyticAt.and heq')
    obtain ⟨r, hr, hrΩ, hiso⟩ := hisolate s₀ hs₀
    refine ⟨min r ρ, lt_min hr hρ, (Metric.ball_subset_ball (min_le_left _ _)).trans hrΩ,
      ?_, w, ?_, ?_, ?_, ?_⟩
    · intro s hs
      exact hiso ⟨Metric.ball_subset_ball (min_le_left _ _) hs.1, hs.2⟩
    · intro s hs
      exact (hρprop (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_right _ _))).1.differentiableAt.differentiableWithinAt
    · intro s hs hne
      exact cleared_source_eq (G s) (RR (a s)) (source.h s) (s-s₀)
        ((hρprop (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_right _ _))).2 hne)
    · intro hp μ hμ
      exact cleared_source_center (G s₀) (KPBelowThresholdResolvent.poleProjection Bactual μ)
        (source.h s₀) (deriv a s₀)⁻¹ (hcenter hp μ hμ)
    · intro hp
      exact cleared_source_zero (G s₀) (source.h s₀) (hzero hp)
  have hcleared : ∀ s₀ ∈ Ω, KPSphericalL2Formula.ClearedHilbertGerm vactual Ω s₀ := by
    intro s₀ hs₀
    obtain ⟨r, hr, hrΩ, _, w, hw, heq, _, _⟩ := hgerms s₀ hs₀
    exact ⟨r, hr, hrΩ, w, hw, heq⟩
  refine ⟨hfinite, hmero, hgerms, hcleared, hcleared 0, ?_⟩
  intro s hs
  have hz : a s ∈ KPBelowThresholdResolvent.domain ((Module.finrank ℚ F : ℝ) / 2) \
      KPBelowThresholdResolvent.poleSet Δactual ((Module.finrank ℚ F : ℝ) / 2) :=
    ⟨ha_dom s hs.1, by
      intro hp
      apply hs.2
      exact ⟨hs.1, by simpa only [hdcast] using hp⟩⟩
  obtain ⟨hInv, _, _⟩ := hspec.genuine_inverse_off_poles (a s) hz
  obtain ⟨hRange, hEq, _⟩ := hInv
  have hv : vactual s ∈ (Δactual).domain := (Δactual).domain.neg_mem (hRange (source.h s))
  refine ⟨hv, ?_⟩
  have heq := hEq (source.h s)
  change Δactual ⟨-(RR (a s) (source.h s)), hv⟩ - a s • (-(RR (a s) (source.h s))) = -(source.h s)
  have hneg : (⟨-(RR (a s) (source.h s)), hv⟩ : (Δactual).domain) =
      -⟨RR (a s) (source.h s), hRange (source.h s)⟩ := rfl
  rw [hneg]
  rw [LinearPMap.map_neg, smul_neg]
  simpa only [neg_sub, neg_sub_neg, RR, KPContActualSectorResolventSpecialization.R_U] using congrArg Neg.neg heq

end DedekindZetaZeroFree.KPContActualHilbertSimpleGerms

namespace DedekindZetaZeroFree

theorem kp_cont_actual_hilbert_simple_germs
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (_hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (_hΩopen : IsOpen Ω) (_hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (f : ℂ → S) (_hf : DifferentiableOn ℂ f Ω)
    {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ) :
    KPContActualHilbertSimpleGerms.Properties
      F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source := by
  exact KPContActualHilbertSimpleGerms.aux F ζ hζ C R P H U μG hμG hR realization
    ι buffer Ω f χ source _hι _hStage _hΩopen _hΩ _hf
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chamber.HolomorphicResolventInverse
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualChamberInverse

variable (F : Type) [Field F] [NumberField F]

def a_U (s : ℂ) : ℂ :=
  (((Module.finrank ℚ F : ℝ) / 2 : ℝ) : ℂ) *
    (1 - ((1 : ℂ) / 3 + 2 * s) ^ 2)

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)

local notation "Hactual" => KPContSectorClosedLpSubspace.H F ζ hζ R U
local notation "B" => KPContActualSectorFriedrichsSynthesis.B_U
  F ζ hζ U R P H μG hμG hR realization
local notation "Δ" => KPContActualSectorFriedrichsSynthesis.Δ_U
  F ζ hζ U R P H μG hμG hR realization
local notation "d" => (Module.finrank ℚ F : ℝ) / 2

def Sigma_U : Set ℂ :=
  KPContinuation.spectralDomain ∩
    (a_U F ⁻¹' KPBelowThresholdResolvent.poleSet Δ d)

local notation "Σactual" => Sigma_U F ζ hζ U R P H μG hμG hR realization

structure Properties : Prop where
  threshold_positive : 0 < d

  coordinate_avoids_nonnegative : ∀ s : ℂ, (1 : ℝ) / 3 < s.re →
    a_U F s ∉ Complex.ofReal '' Set.Ici (0 : ℝ)

  chamber_regular : ∀ s : ℂ, (1 : ℝ) / 3 < s.re →
    s ∈ KPContinuation.spectralDomain \ Σactual ∧
    a_U F s ∈ KPBelowThresholdResolvent.domain d \
      KPBelowThresholdResolvent.poleSet Δ d
  genuine_inverse : ∀ s : ℂ, (1 : ℝ) / 3 < s.re →
    KPResolventPencil.GenuineInverse Δ (a_U F s)
      (KPResolventPencil.shiftedResolvent B (a_U F s))
  poles_disjoint_chamber : Disjoint Σactual {s : ℂ | (1 : ℝ) / 3 < s.re}

  operator_holomorphic : AnalyticOnNhd ℂ
    (fun s : ℂ => KPResolventPencil.shiftedResolvent B (a_U F s))
    {s : ℂ | (1 : ℝ) / 3 < s.re}

  correction_holomorphic : ∀ f : ℂ → Hactual,
    AnalyticOnNhd ℂ f {s : ℂ | (1 : ℝ) / 3 < s.re} →
    AnalyticOnNhd ℂ
      (fun s : ℂ => -(KPResolventPencil.shiftedResolvent B (a_U F s) (f s)))
      {s : ℂ | (1 : ℝ) / 3 < s.re}

end DedekindZetaZeroFree.KPContActualChamberInverse

namespace DedekindZetaZeroFree

theorem kp_cont_actual_chamber_inverse
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualChamberInverse.Properties F ζ hζ U R P H μG hμG hR realization := by
  classical
  have hspec := kp_cont_actual_sector_resolvent_specialization
    F ζ hζ μG hμG U R hR P H realization
  have hd : 0 < (Module.finrank ℚ F : ℝ) / 2 := hspec.threshold_positive
  have hpole_nonneg : ∀ z ∈ KPBelowThresholdResolvent.poleSet
      (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization)
      ((Module.finrank ℚ F : ℝ) / 2), z ∈ Complex.ofReal '' Set.Ici (0 : ℝ) := by
    rintro z ⟨μ, hμd, he, rfl⟩
    exact ⟨μ, (hspec.full_orthogonal_laurent μ hμd he).1, rfl⟩
  have havoid : ∀ s : ℂ, (1 : ℝ) / 3 < s.re →
      KPContActualChamberInverse.a_U F s ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
    intro s hs hmem
    rcases hmem with ⟨t, ht, htz⟩
    have him : (KPContActualChamberInverse.a_U F s).im = 0 := by rw [← htz]; simp
    have hre : 0 ≤ (KPContActualChamberInverse.a_U F s).re := by
      rw [← htz]; simpa using ht
    set u : ℂ := (1 : ℂ) / 3 + 2 * s with hu
    have hval : KPContActualChamberInverse.a_U F s =
        (((Module.finrank ℚ F : ℝ) / 2 : ℝ) : ℂ) * (1 - u ^ 2) := by
      unfold KPContActualChamberInverse.a_U; rw [hu]
    have hui : u.im = 2 * s.im := by simp [hu, Complex.add_im, Complex.mul_im]
    have hur : u.re = (1 : ℝ) / 3 + 2 * s.re := by
      simp [hu, Complex.add_re, Complex.mul_re]
    have hu_gt : 1 < u.re := by rw [hur]; linarith
    have him' : (KPContActualChamberInverse.a_U F s).im =
        -(((Module.finrank ℚ F : ℝ) / 2) * (2 * u.re * u.im)) := by
      rw [hval]
      rw [Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, pow_two, Complex.mul_im, hui, hur]
      ring
    have hui0 : u.im = 0 := by
      have hprod : (Module.finrank ℚ F : ℝ) / 2 * (2 * u.re * u.im) = 0 := by
        have h := him; rw [him'] at h; linarith
      have hdne : ((Module.finrank ℚ F : ℝ) / 2) ≠ 0 := ne_of_gt hd
      have h1 : 2 * u.re ≠ 0 := by
        intro hz; linarith [hu_gt, hz]
      have h2 : 2 * u.re * u.im = 0 := (mul_eq_zero.mp hprod).resolve_left hdne
      exact (mul_eq_zero.mp h2).resolve_left h1
    have hre' : (KPContActualChamberInverse.a_U F s).re =
        ((Module.finrank ℚ F : ℝ) / 2) * (1 - u.re ^ 2) := by
      rw [hval]
      rw [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, pow_two, Complex.mul_re, hui0, hur]
      ring
    have hneg : (KPContActualChamberInverse.a_U F s).re < 0 := by
      rw [hre']
      exact mul_neg_of_pos_of_neg hd (by nlinarith [hu_gt])
    linarith
  have hchamber : ∀ s : ℂ, (1 : ℝ) / 3 < s.re →
      KPContActualChamberInverse.a_U F s ∈
        KPBelowThresholdResolvent.domain ((Module.finrank ℚ F : ℝ) / 2) \
          KPBelowThresholdResolvent.poleSet
            (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ U R P H μG hμG hR realization)
            ((Module.finrank ℚ F : ℝ) / 2) := by
    intro s hs
    refine ⟨?_, fun hp => havoid s hs (hpole_nonneg _ hp)⟩
    intro hmem
    rcases hmem with ⟨r, hr, hrz⟩
    exact havoid s hs ⟨r, le_trans hd.le hr, hrz⟩
  have hSigma : ∀ s : ℂ, (1 : ℝ) / 3 < s.re →
      s ∉ KPContActualChamberInverse.Sigma_U F ζ hζ U R P H μG hμG hR realization := by
    intro s hs hmem
    exact havoid s hs (hpole_nonneg _ hmem.2)
  have ha : AnalyticOnNhd ℂ (fun s : ℂ => KPContActualChamberInverse.a_U F s)
      {s : ℂ | (1 : ℝ) / 3 < s.re} := by
    unfold KPContActualChamberInverse.a_U
    fun_prop
  have hop : AnalyticOnNhd ℂ
      (fun s : ℂ => KPResolventPencil.shiftedResolvent
        (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ U R P H μG hμG hR realization)
        (KPContActualChamberInverse.a_U F s))
      {s : ℂ | (1 : ℝ) / 3 < s.re} := by
    have hR_an := hspec.norm_holomorphic_off_poles
    have hcomp := hR_an.comp ha (fun s hs => hchamber s hs)
    unfold KPContActualSectorResolventSpecialization.R_U at hcomp
    exact hcomp
  refine ⟨hd, havoid, ?_, ?_, ?_, hop, ?_⟩
  · intro s hs
    exact ⟨⟨KPContinuation.convergenceHalfPlane_subset_spectralDomain hs, hSigma s hs⟩,
      hchamber s hs⟩
  · intro s hs
    have h := (hspec.genuine_inverse_off_poles _ (hchamber s hs)).1
    simpa only [KPContActualSectorResolventSpecialization.R_U] using h
  · rw [Set.disjoint_left]
    intro s hsSig hsC
    exact hSigma s hsC hsSig
  · intro f hf
    have hev : AnalyticOnNhd ℂ
        (fun p : (KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ]
            KPContSectorClosedLpSubspace.H F ζ hζ R U) ×
            KPContSectorClosedLpSubspace.H F ζ hζ R U => p.1 p.2) Set.univ :=
      isBoundedBilinearMap_apply.contDiff.analyticOnNhd
    have hcomp := hev.comp₂ hop hf (fun x _ => Set.mem_univ _)
    exact hcomp.neg

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Resolvent.ClearedNegativeGraphGerms
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualClearedNegativeGraph

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Hactual" => KPContActualAllCuspSource.Sector F ζ hζ C R P H U
local notation "d" => (Module.finrank ℚ F / 2 : ℕ)
local notation "a" => KPContinuation.spectralCoordinate (d : ℤ)

variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)

local notation "Δactual" => KPContActualSectorFriedrichsSynthesis.Δ_U
  F ζ hζ level R P H μG hμG hR realization

local notation "Bactual" => KPContActualSectorFriedrichsSynthesis.B_U
  F ζ hζ level R P H μG hμG hR realization

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)

def GraphEquationOn (s₀ : ℂ) (w : ℂ → Hactual) (O : Set ℂ) : Prop :=
  (∀ s ∈ O, ∃ hs : w s ∈ (Δactual).domain,
    Δactual ⟨w s, hs⟩ = a s • w s - (s - s₀) • source.h s) ∧
  KPClearedResolvent.GraphHolomorphicOn Δactual w
    (fun s => a s • w s - (s - s₀) • source.h s) O

end DedekindZetaZeroFree.KPContActualClearedNegativeGraph

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cleared_negative_graph
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (hR : R.adelicHaar = μG)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (_hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (_hΩopen : IsOpen Ω) (_hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (f : ℂ → S) (_hf : DifferentiableOn ℂ f Ω)
    {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer Ω f χ)
    (s₀ : ℂ) (_hs₀ : s₀ ∈ Ω) (r : ℝ) (_hr : 0 < r)
    (_hball : Metric.ball s₀ r ⊆ Ω)
    (_hisolates : Metric.ball s₀ r ∩
      KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR realization Ω ⊆ {s₀})
    (w : ℂ → KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (_hw : DifferentiableOn ℂ w (Metric.ball s₀ r))
    (_hclears : ∀ s ∈ Metric.ball s₀ r, s ≠ s₀ →
      w s = (s - s₀) • KPContActualHilbertSimpleGerms.v
        F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source s) :
    KPContActualClearedNegativeGraph.GraphEquationOn
      F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source s₀ w
      (Metric.ball s₀ r) ∧
    (∀ r' : ℝ, 0 < r' → r' ≤ r →
      KPContActualClearedNegativeGraph.GraphEquationOn
        F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source s₀ w
        (Metric.ball s₀ r')) := by
  have hcp := KPArch.complex_places_of_primitive_twelfth_root F ζ hζ
  have hrank := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have hfin : Module.finrank ℚ F = 2 * NumberField.InfinitePlace.nrComplexPlaces F := by
    have h := hrank
    rw [hcp.1, zero_add] at h
    omega
  have hdeq : ((Module.finrank ℚ F / 2 : ℕ) : ℝ) = (Module.finrank ℚ F : ℝ) / 2 := by
    rw [← hcp.2.1, hfin]; push_cast; ring
  have hdeqZ : (((Module.finrank ℚ F / 2 : ℕ) : ℤ) : ℝ) =
      (Module.finrank ℚ F : ℝ) / 2 := by
    exact_mod_cast hdeq
  have hd : 0 < Module.finrank ℚ F / 2 :=
    KPContFlatArchDiagonalMultiplier.complexDimension_pos F ζ hζ
  have hdZ : 0 < ((Module.finrank ℚ F / 2 : ℕ) : ℤ) := by exact_mod_cast hd
  have hprops := kp_cont_actual_hilbert_simple_germs F ζ hζ C R P H U μG hμG hR realization
    ι _hι _hStage Ω _hΩopen _hΩ f _hf buffer χ source
  have hspec := kp_cont_actual_sector_resolvent_specialization F ζ hζ μG hμG
    (KPContActualAllCuspSource.level F ζ hζ C R P H U) R hR P H realization
  have hcl : ((KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization)).IsClosed :=
    (kp_cont_actual_sector_test_friedrichs F ζ hζ μG hμG
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R hR P H
      realization).friedrichs.laplacian_closed
  have hcorr : ∀ s : ℂ, KPClearedResolvent.correction (Module.finrank ℚ F / 2) (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization)
      (fun s => -source.h s) s =
      KPContActualHilbertSimpleGerms.v F ζ hζ C R P H U μG hμG hR realization
        ι buffer Ω f χ source s := by
    intro s
    simp only [KPClearedResolvent.correction, KPContActualHilbertSimpleGerms.v, map_neg]
  have hw0 : s₀ ∉ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR
      realization Ω → w s₀ = 0 := by
    intro hSig
    obtain ⟨r', hr', _hball', _, w', hw'diff, hw'clear, -, hw'zero⟩ :=
      hprops.simple_germs s₀ _hs₀
    have hw'0 : w' s₀ = 0 := hw'zero hSig
    have hmin : 0 < min r r' := lt_min _hr hr'
    have hcont : Filter.Tendsto (fun s => w s - w' s) (𝓝[≠] s₀) (𝓝 (w s₀ - w' s₀)) := by
      have hc : ContinuousAt (fun s => w s - w' s) s₀ :=
        ((_hw.continuousOn.continuousAt (Metric.ball_mem_nhds s₀ _hr)).sub
          (hw'diff.continuousOn.continuousAt (Metric.ball_mem_nhds s₀ hr')))
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun s => w s - w' s) =ᶠ[𝓝[≠] s₀] (fun _ => (0 : KPContActualAllCuspSource.Sector F ζ hζ C R P H U)) := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds s₀ hmin] with s hsB hsne
      rw [_hclears s (Metric.ball_subset_ball (min_le_left _ _) hsB) hsne,
        hw'clear s (Metric.ball_subset_ball (min_le_right _ _) hsB) hsne]
      simp
    have hlim := tendsto_nhds_unique_of_eventuallyEq hcont tendsto_const_nhds hev
    rw [sub_eq_zero.mp hlim, hw'0]
  have aux : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      KPContActualClearedNegativeGraph.GraphEquationOn
        F ζ hζ C R P H U μG hμG hR realization ι buffer Ω f χ source s₀ w
        (Metric.ball s₀ ρ) := by
    intro ρ hρ hρr
    have hρr' : Metric.ball s₀ ρ ⊆ Metric.ball s₀ r := Metric.ball_subset_ball hρr
    have hballρ : Metric.ball s₀ ρ ⊆ Ω := hρr'.trans _hball
    have hdisc : IsDiscrete (Metric.ball s₀ ρ ∩
        KPClearedResolvent.parameterPoleSet (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization) (Module.finrank ℚ F / 2)) := by
      apply Set.Subsingleton.isDiscrete
      intro x hx y hy
      have hxS : x ∈ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR
          realization Ω := ⟨hballρ hx.1, hx.2⟩
      have hyS : y ∈ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR
          realization Ω := ⟨hballρ hy.1, hy.2⟩
      have hx0 : x = s₀ := by simpa using _hisolates ⟨hρr' hx.1, hxS⟩
      have hy0 : y = s₀ := by simpa using _hisolates ⟨hρr' hy.1, hyS⟩
      rw [hx0, hy0]
    have hRρ : ∀ s ∈ Metric.ball s₀ ρ \
        KPClearedResolvent.parameterPoleSet (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization) (Module.finrank ℚ F / 2),
        KPResolventPencil.GenuineInverse (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization) (KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s)
          (KPResolventPencil.shiftedResolvent (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization) (KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s)) := by
      intro s hs
      rcases hs with ⟨hsball, hsS⟩
      have hsSpec : s ∈ KPContinuation.spectralDomain := _hΩ (hballρ hsball)
      have hzAvoid : KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s ∈
          (KPContinuation.thresholdRay ((Module.finrank ℚ F / 2 : ℕ) : ℤ))ᶜ :=
        KPContinuation.spectralCoordinate_avoids_thresholdRay
          ((Module.finrank ℚ F / 2 : ℕ) : ℤ) hdZ (Set.mem_image_of_mem _ hsSpec)
      have hzdom : KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s ∈ KPBelowThresholdResolvent.domain ((Module.finrank ℚ F : ℝ) / 2) := by
        rw [KPBelowThresholdResolvent.domain]
        rintro ⟨t, ht, htz⟩
        exact hzAvoid ⟨by rw [← htz]; simp,
          by rw [← htz, Complex.ofReal_re, hdeqZ]; exact ht⟩
      have hzpole : KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s ∉ KPBelowThresholdResolvent.poleSet (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization)
          ((Module.finrank ℚ F : ℝ) / 2) := fun hmem =>
        hsS (by
          show KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s ∈ KPBelowThresholdResolvent.poleSet (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization) (((Module.finrank ℚ F / 2 : ℕ)) : ℝ)
          rwa [hdeq])
      have hg := (hspec.genuine_inverse_off_poles (KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s) ⟨hzdom, hzpole⟩).1
      rwa [hspec.resolvent_exact (KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s)] at hg
    have hclearsρ : ∀ s ∈ Metric.ball s₀ ρ \
        KPClearedResolvent.parameterPoleSet (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization) (Module.finrank ℚ F / 2),
        w s = (fun s => s - s₀) s •
          KPClearedResolvent.correction (Module.finrank ℚ F / 2) (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization)
            (fun s => -source.h s) s := by
      intro s hs
      rcases hs with ⟨hsball, hsS⟩
      by_cases hss : s = s₀
      · subst hss
        have hSig : s ∉ KPContActualHilbertSimpleGerms.Sigma F ζ hζ C R P H U μG hμG hR
            realization Ω := fun h => hsS (by
              show KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s ∈ KPBelowThresholdResolvent.poleSet (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization) (((Module.finrank ℚ F / 2 : ℕ)) : ℝ)
              simpa only [hdeq] using h.2)
        rw [hw0 hSig]; simp
      · rw [_hclears s (hρr' hsball) hss, hcorr s]
    have hwρ : DifferentiableOn ℂ w (Metric.ball s₀ ρ) := _hw.mono hρr'
    have hhρ : DifferentiableOn ℂ (fun s => -source.h s) (Metric.ball s₀ ρ) :=
      (source.hilbert_holomorphic.mono hballρ).neg
    have hqρ : DifferentiableOn ℂ (fun s => s - s₀) (Metric.ball s₀ ρ) := by fun_prop
    have hqneρ : ∃ s ∈ Metric.ball s₀ ρ, (fun s => s - s₀) s ≠ 0 := by
      refine ⟨s₀ + (↑(ρ / 2) : ℂ), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · simp [hρ.ne']
    have key := kp_cont_local_cleared_resolvent (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization) hcl (Module.finrank ℚ F / 2) hd (KPContActualSectorFriedrichsSynthesis.B_U F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H μG hμG hR realization)
      s₀ ρ hρ (hballρ.trans _hΩ) hdisc hRρ (fun s => -source.h s) w (fun s => s - s₀)
      hhρ hqρ hqneρ hwρ hclearsρ
    refine ⟨?_, ?_⟩
    · intro s hs
      obtain ⟨hsd, heq⟩ := key.1 s hs
      exact ⟨hsd, by rw [heq, smul_neg]; abel⟩
    · rw [show (fun s => KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s • w s - (s - s₀) • source.h s) =
          (fun s => KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s • w s + (s - s₀) • (-source.h s)) from by
        funext s; rw [smul_neg]; abel]
      exact key.2
  exact ⟨aux r _hr le_rfl, fun r' hr' hr'r => aux r' hr' hr'r⟩

end DedekindZetaZeroFree

end

end
