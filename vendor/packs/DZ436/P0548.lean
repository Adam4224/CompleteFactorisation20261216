-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0519
public import DZ436.P0407
public import DZ436.P0530
public import DZ436.P0395
public import DZ436.P0415
public import DZ436.P0535
public import DZ436.P0362
public import DZ436.P0270
public import Mathlib
public import DZ436.P0526
public import DZ436.P0360
public import DZ436.P0505
public import DZ436.P0515
public import DZ436.P0468
public import DZ436.P0534
public import DZ436.P0523
public import DZ436.P0394
public import DZ436.P0385
public import DZ436.P0255
public import DZ436.P0484
public import DZ436.P0455
public import DZ436.P0460

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.Localizers.OperatorReconstruction
section







set_option maxHeartbeats 2400000
noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPFixedHaarLocalizersBodies

open KPContActualFixedHaarCoreLocalizers KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry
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

open scoped InnerProductSpace Matrix
open HyperbolicChart
 def scaleTFun (d : ℕ) (z : KPArch.Space d) (v : KPArch.Space d) :
    HyperbolicChart.Space d :=
  WithLp.toLp 2 (fun ik : Fin d × Fin 3 =>
    if ik.2 = 2 then (v ik.1).2
    else (KPArch.height (z ik.1))⁻¹ *
      (if ik.2 = 0 then (v ik.1).1.re else (v ik.1).1.im))

 def scaleTLin (d : ℕ) (z : KPArch.Space d) :
    KPArch.Space d →ₗ[ℝ] HyperbolicChart.Space d where
  toFun := scaleTFun d z
  map_add' := by
    intro a b
    ext ik
    simp only [scaleTFun, PiLp.toLp_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add,
      Complex.add_re, Complex.add_im]
    by_cases h2 : ik.2 = 2
    · simp [h2]
    · by_cases h0 : ik.2 = 0
      · simp [h2, h0, mul_add]
      · simp [h2, h0, mul_add]
  map_smul' := by
    intro c a
    ext ik
    simp only [scaleTFun, PiLp.toLp_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      Complex.smul_re, Complex.smul_im]
    by_cases h2 : ik.2 = 2
    · simp [h2]
    · by_cases h0 : ik.2 = 0
      · simp [h2, h0, mul_comm, mul_left_comm, mul_assoc]
      · simp [h2, h0, mul_comm, mul_left_comm, mul_assoc]

 def scaleT (d : ℕ) (z : KPArch.Space d) :
    KPArch.Space d →L[ℝ] HyperbolicChart.Space d :=
  (scaleTLin d z).toContinuousLinearMap

private lemma scaleT_apply (d : ℕ) (z : KPArch.Space d) (v : KPArch.Space d) :
    scaleT d z v = scaleTFun d z v := rfl

private lemma scaleT_norm_sq (d : ℕ) (z : KPArch.Space d) (v : KPArch.Space d) :
    ‖scaleT d z v‖ ^ 2 = KPArch.metric d z v := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, KPArch.metric]
  simp only [scaleT_apply, scaleTFun, PiLp.toLp_apply, Fin.sum_univ_three]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  norm_num
  ring

private lemma gram_quadform {n d : ℕ}
    (S : EuclideanSpace ℝ (Fin n) →L[ℝ] HyperbolicChart.Space d)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ j, ∑ k, ((‖S (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)‖ ^ 2 -
        ‖S (EuclideanSpace.single j 1)‖ ^ 2 - ‖S (EuclideanSpace.single k 1)‖ ^ 2) / 2)
        * ξ j * ξ k) = ‖S ξ‖ ^ 2 := by
  have hinner : ∀ j k, ((‖S (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)‖ ^ 2 -
        ‖S (EuclideanSpace.single j 1)‖ ^ 2 - ‖S (EuclideanSpace.single k 1)‖ ^ 2) / 2)
        = ⟪S (EuclideanSpace.single j 1), S (EuclideanSpace.single k 1)⟫_ℝ := by
    intro j k
    rw [map_add, norm_add_sq_real]
    ring
  simp only [hinner]
  have hξ : ξ = ∑ j, ξ j • EuclideanSpace.single j 1 := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ξ]
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  have hS : S ξ = ∑ j, ξ j • S (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hξ]
    rw [map_sum]
    simp only [map_smul]
  rw [hS, ← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

private theorem metric_positive (C : Chart F ζ hζ U R P H) :
    ∀ x ∈ C.extendedDomain, (C.metricMatrix F ζ hζ H.totallyComplex U x).PosDef := by
  let d := KPCuspLogShape.dimension F
  have hscale : ∀ z : KPArch.Space d, Function.Injective (scaleT d z) := by
    intro z v w h
    have heq : ∀ i k, scaleTFun d z v (i, k) = scaleTFun d z w (i, k) :=
      fun i k => congrArg (fun a : HyperbolicChart.Space d => a (i, k)) h
    ext i : 1
    apply Prod.ext
    · apply Complex.ext
      · have hh := heq i 0
        simpa [scaleTFun, KPArch.height, Real.exp_ne_zero] using hh
      · have hh := heq i 1
        simpa [scaleTFun, KPArch.height, Real.exp_ne_zero] using hh
    · have hh := heq i 2
      simpa [scaleTFun] using hh
  have hinj : ∀ x ∈ C.extendedDomain, Function.Injective (fderiv ℝ C.coordinates x) := by
    obtain ⟨g, hg, hleft⟩ := C.smooth_inverse
    intro x hx
    have hc := (C.smooth_coordinates.contDiffAt (C.open_extendedDomain.mem_nhds hx)).differentiableAt (by simp)
    have hg' := (hg.contDiffAt (C.coordinates_open.mem_nhds ⟨x, hx, rfl⟩)).differentiableAt (by simp)
    have heq : (g ∘ C.coordinates) =ᶠ[𝓝 x] id := by
      filter_upwards [C.open_extendedDomain.mem_nhds hx] with y hy
      exact hleft y hy
    have hder : (fderiv ℝ g (C.coordinates x)).comp (fderiv ℝ C.coordinates x) =
        ContinuousLinearMap.id ℝ (KPCoreChartLocalizers.E C.n) := by
      rw [← fderiv_comp x hg' hc, heq.fderiv_eq]
      exact fderiv_id
    intro v w hvw
    have := congrArg (fun T : KPCoreChartLocalizers.E C.n →L[ℝ] KPCoreChartLocalizers.E C.n => T v) hder
    have := congrArg (fun T : KPCoreChartLocalizers.E C.n →L[ℝ] KPCoreChartLocalizers.E C.n => T w) hder
    have hv : fderiv ℝ g (C.coordinates x) (fderiv ℝ C.coordinates x v) = v :=
      congrArg (fun T : KPCoreChartLocalizers.E C.n →L[ℝ] KPCoreChartLocalizers.E C.n => T v) hder
    have hw : fderiv ℝ g (C.coordinates x) (fderiv ℝ C.coordinates x w) = w :=
      congrArg (fun T : KPCoreChartLocalizers.E C.n →L[ℝ] KPCoreChartLocalizers.E C.n => T w) hder
    rw [hvw, hw] at hv
    exact hv.symm
  let Sx : KPCoreChartLocalizers.E C.n → (KPCoreChartLocalizers.E C.n →L[ℝ] HyperbolicChart.Space d) :=
    fun x => (scaleT d (C.coordinates x)).comp (fderiv ℝ C.coordinates x)
  have hmetric : ∀ x w, KPArch.metric d (C.coordinates x) (fderiv ℝ C.coordinates x w) = ‖Sx x w‖ ^ 2 := by
    intro x w
    exact (scaleT_norm_sq d _ _).symm
  dsimp only [d] at hmetric
  have hMentry : ∀ x j k, C.metricMatrix F ζ hζ H.totallyComplex U x j k =
      ⟪Sx x (EuclideanSpace.single j 1), Sx x (EuclideanSpace.single k 1)⟫_ℝ := by
    intro x j k
    unfold KPCoreChartLocalizers.Chart.metricMatrix
    rw [hmetric, hmetric, hmetric, map_add, norm_add_sq_real]
    ring
  have hquad : ∀ x (v : Fin C.n → ℝ),
      v ⬝ᵥ (C.metricMatrix F ζ hζ H.totallyComplex U x *ᵥ v) = ‖Sx x (WithLp.toLp 2 v)‖ ^ 2 := by
    intro x v
    rw [← gram_quadform (Sx x) (WithLp.toLp 2 v)]
    simp only [KPCoreChartLocalizers.Chart.metricMatrix, hmetric, dotProduct, Matrix.mulVec, Finset.mul_sum,
      PiLp.toLp_apply]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hposdef : ∀ x ∈ C.extendedDomain, (C.metricMatrix F ζ hζ H.totallyComplex U x).PosDef := by
    intro x hx
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · ext j k
      simp only [Matrix.conjTranspose_apply, star_trivial, hMentry]
      exact real_inner_comm _ _
    · intro v hv
      simp only [star_trivial, hquad]
      apply sq_pos_of_pos
      apply norm_pos_iff.mpr
      intro heq
      have hh : Sx x (WithLp.toLp 2 v) = Sx x 0 := by simpa using heq
      have hz := hinj x hx ((hscale (C.coordinates x)) hh)
      apply hv
      exact congrArg WithLp.ofLp hz
  exact hposdef

theorem metric_upper_bound (C : Chart F ζ hζ U R P H) : ∃ B : ℝ,
    ∀ x ∈ closure (Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius),
    ∀ ξ : KPCoreChartLocalizers.E C.n,
      (∑ j, ∑ k, C.energyMatrix F ζ hζ H.totallyComplex U x j k * ξ j * ξ k) ≤ B * ‖ξ‖ ^ 2 := by
  have hc : ContinuousOn (C.metricMatrix F ζ hζ H.totallyComplex U) C.extendedDomain := by
    apply continuousOn_pi.mpr
    intro j
    apply continuousOn_pi.mpr
    intro k
    have hD := C.smooth_coordinates.continuousOn_fderiv_of_isOpen C.open_extendedDomain (by simp)
    have hf (v : KPCoreChartLocalizers.E C.n) : ContinuousOn (fun x => fderiv ℝ C.coordinates x v) C.extendedDomain :=
      hD.clm_apply continuousOn_const
    have hm (v : KPCoreChartLocalizers.E C.n) : ContinuousOn
        (fun x => KPArch.metric (KPCuspLogShape.dimension F) (C.coordinates x) (fderiv ℝ C.coordinates x v)) C.extendedDomain := by
      unfold KPArch.metric KPArch.height
      apply continuousOn_finsetSum
      intro i hi
      have hci := ((continuous_apply i).comp_continuousOn C.smooth_coordinates.continuousOn).snd
      have hfi := (continuous_apply i).comp_continuousOn (hf v)
      convert ((hfi.fst.norm.div (Real.continuous_exp.comp_continuousOn hci) (fun x hx => Real.exp_ne_zero _)).pow 2).add (hfi.snd.pow 2) using 1 <;> funext x <;> simp [Function.comp_def, div_pow, div_eq_mul_inv, mul_comm, mul_pow, inv_pow]
    exact (((hm _).sub (hm _)).sub (hm _)).div_const 2
  have he : ContinuousOn (C.energyMatrix F ζ hζ H.totallyComplex U) C.extendedDomain := by
    intro x hx
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (metric_positive F ζ hζ U R P H C x hx).isUnit
    exact (continuousAt_matrix_inv _ (hu.unit_spec ▸ NormedRing.inverse_continuousAt hu.unit)).comp_continuousWithinAt (hc x hx)
  let K := closure (Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius)
  have hK : IsCompact K := by
    rw [show K = Metric.closedBall (0 : KPCoreChartLocalizers.E C.n) C.radius from closure_ball _ C.positive_radius.ne']
    exact isCompact_closedBall _ _
  have hentry : ∀ j k : Fin C.n, ∃ B : ℝ, ∀ x ∈ K,
      |C.energyMatrix F ζ hζ H.totallyComplex U x j k| ≤ B := by
    intro j k
    have hc' := (continuous_apply k).comp_continuousOn
      ((continuous_apply j).comp_continuousOn (he.mono C.closed_ball_in_extension))
    obtain ⟨B,hB0,hB⟩ := (hK.image_of_continuousOn hc'.abs).bddAbove.exists_ge 0
    exact ⟨B,fun x hx => hB _ ⟨x,hx,rfl⟩⟩
  choose B hB using hentry
  let B' := ∑ j : Fin C.n, ∑ k : Fin C.n, max (B j k) 0
  have hB' : ∀ j k : Fin C.n, max (B j k) 0 ≤ B' := by
    intro j k
    exact (Finset.single_le_sum (fun i hi => le_max_right _ _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun i hi => Finset.sum_nonneg (fun l hl => le_max_right _ _)) (Finset.mem_univ j))
  have hB'0 : 0 ≤ B' := Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => le_max_right _ _
  refine ⟨(C.n:ℝ)^2 * B',?_⟩
  intro x hx ξ
  calc
    _ ≤ ∑ j : Fin C.n, ∑ k : Fin C.n, B' * ‖ξ‖^2 := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      have hentry : |C.energyMatrix F ζ hζ H.totallyComplex U x j k| ≤ B' :=
        (hB j k x hx).trans ((le_max_left _ _).trans (hB' j k))
      have hj' : |ξ j| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
      have hk' : |ξ k| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ k
      calc
        _ ≤ |C.energyMatrix F ζ hζ H.totallyComplex U x j k| * |ξ j| * |ξ k| := by
          rw [← abs_mul,← abs_mul]; exact le_abs_self _
        _ ≤ B' * ‖ξ‖ * ‖ξ‖ := mul_le_mul (mul_le_mul hentry hj' (abs_nonneg _) (by positivity)) hk'
          (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := by simp [Finset.sum_const, Fintype.card_fin]; ring

theorem componentWeight_toReal_pos (i : Fin (H.atlas U).componentCount) :
    0 < ((H.disintegration U).componentWeight i).toReal :=
  ENNReal.toReal_pos (ne_of_gt ((H.disintegration U).positive_componentWeight i))
    (ne_of_lt ((H.disintegration U).finite_componentWeight i))

theorem actualWeight_bounds (C : Chart F ζ hζ U R P H) :
    0 < ((H.disintegration U).componentWeight C.component).toReal * C.lower ∧
    ∀ x ∈ closure (Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius),
      ((H.disintegration U).componentWeight C.component).toReal * C.lower ≤
        actualWeight F ζ hζ U R P H C x ∧
      actualWeight F ζ hζ U R P H C x ≤
        ((H.disintegration U).componentWeight C.component).toReal * C.upper := by
  have hc := componentWeight_toReal_pos F ζ hζ U R P H C.component
  refine ⟨mul_pos hc C.positive_lower, ?_⟩
  intro x hx
  exact ⟨mul_le_mul_of_nonneg_left (C.finite_bounds x hx).1 hc.le,
    mul_le_mul_of_nonneg_left (C.finite_bounds x hx).2 hc.le⟩

theorem smooth_cutoff_coefficient
    (C : Chart F ζ hζ U R P H) (η : KPCoreChartLocalizers.E C.n → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Metric.ball 0 C.radius)
    (s : Sections F ζ hζ U R P H) (hs : IsSmoothSections F ζ hζ U R P H s) :
    let g := fun x => (η x : ℂ) * (s C.component).val (C.coordinates x)
    ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ interior (KPCoreChartLocalizers.cube C.n C.a) := by
  dsimp only
  let g := fun x => (η x : ℂ) * (s C.component).val (C.coordinates x)
  have hcut : ContDiff ℝ (⊤ : ℕ∞) (fun x => (η x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hη
  have hsupport : tsupport g ⊆ tsupport η :=
    Set.Subset.trans tsupport_mul_subset_left (by
      apply tsupport_comp_subset (g := fun x : ℝ => (x : ℂ))
      rfl)
  refine ⟨?_, hηc.of_isClosed_subset (isClosed_tsupport g) hsupport,
    hsupport.trans (hηs.trans (subset_closure.trans C.closed_ball_in_cube))⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport η
  · have hxe : x ∈ C.extendedDomain := C.closed_ball_in_extension
      (subset_closure (hηs hx))
    exact hcut.contDiffAt.mul ((hs C.component).contDiffAt.comp x
      (C.smooth_coordinates.contDiffAt (C.open_extendedDomain.mem_nhds hxe)))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [g, hy]

theorem average_cutoff_section
    (C : Chart F ζ hζ U R P H) (η : KPCoreChartLocalizers.E C.n → ℝ)
    (hη : ∀ (g : C.G F ζ hζ H.totallyComplex U) x, η (C.orthogonal g x) = η x)
    (s : Sections F ζ hζ U R P H) {x : KPCoreChartLocalizers.E C.n}
    (hx : x ∈ Metric.ball 0 C.radius) :
    ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
      (C.average F ζ hζ H.totallyComplex U
        (fun y => (η y : ℂ) * (s C.component).val (C.coordinates y)) x) : ℂ) =
      (η x : ℂ) * (s C.component).val (C.coordinates x) := by
  have heq : ∀ (g : C.G F ζ hζ H.totallyComplex U) y,
      y ∈ Metric.ball 0 C.radius →
      (η (C.orthogonal g y) : ℂ) * (s C.component).val (C.coordinates (C.orthogonal g y)) =
        (C.rho F ζ hζ H.totallyComplex U g : ℂ) *
          ((η y : ℂ) * (s C.component).val (C.coordinates y)) := by
    intro g y hy
    rw [hη, C.equivariance g y (C.closed_ball_in_extension (subset_closure hy))]
    have hs := (s C.component).property.2 g.val (C.coordinates y)
    rw [hs]
    simp only [KPCoreChartLocalizers.Chart.rho, MonoidHom.comp_apply, Subgroup.subtype_apply]
    ring
  rw [C.average_eq_self F ζ hζ H.totallyComplex U _ heq hx]
  let v : KPCuspGenuineMonodromy.scalarFiber F ζ hζ U :=
    ⟨(η x : ℂ) * (s C.component).val (C.coordinates x),
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).smul_mem (η x : ℂ)
        ((s C.component).property.1 (C.coordinates x))⟩
  exact congrArg Subtype.val
    ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto_mem_subspace_eq_self v)

 def mulSections (φ : X_U F ζ hζ U → ℝ) (s : Sections F ζ hζ U R P H) :
    Sections F ζ hζ U R P H := fun i =>
  ⟨fun x => (φ ((H.atlas U).components ⟨i, Quotient.mk _ x⟩) : ℂ) * (s i).val x,
    (by intro x; exact (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).smul_mem _ ((s i).property.1 x)),
    (by
      intro γ x
      have hq : (Quotient.mk _ ((γ : KPCuspArithmetic.PGL2 F) • x) :
          KPCuspSiegel.OrbitQuotient F (KPCuspGenuineMonodromy.Component F ζ hζ U
            ((H.atlas U).representative i))) = Quotient.mk _ x :=
        (Quotient.sound (MulAction.orbitRel_apply.mpr
          (MulAction.mem_orbit_iff.mpr ⟨γ⁻¹, inv_smul_smul γ x⟩))).symm
      dsimp only
      rw [hq, (s i).property.2 γ x]
      ring)⟩

 theorem mulSections_norm (φ : X_U F ζ hζ U → ℝ) (s : Sections F ζ hζ U R P H)
    (b : X_U F ζ hζ U) :
    sectionNorm F ζ hζ U R P H (mulSections F ζ hζ U R P H φ s) b =
      |φ b| * sectionNorm F ζ hζ U R P H s b := by
  obtain ⟨⟨i,q⟩,rfl⟩ := (H.atlas U).components.surjective b
  refine Quotient.inductionOn q fun x => ?_
  rw [sectionNorm_component, sectionNorm_component]
  exact (norm_mul _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs])

 def mulBorel (φ : X_U F ζ hζ U → ℝ)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun z => φ
      (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative j)
        (KPCuspSiegel.projection F _ z))))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ b, |φ b| ≤ M)
    (s : BorelL2Sections F ζ hζ U R P H) : BorelL2Sections F ζ hζ U R P H := by
  refine ⟨mulSections F ζ hζ U R P H φ s.val, ?_, ?_⟩
  · intro i
    have hm : Measurable (fun x => φ ((H.atlas U).components ⟨i,Quotient.mk _ x⟩)) := by
      convert (hφ i).continuous.measurable using 1
      funext x
      rw [(H.atlas U).components_formula]
      rfl
    exact hm.complex_ofReal.mul (s.property.1 i)
  · unfold normIntegral squaredNorm
    have he : ∀ b, ENNReal.ofReal (sectionNorm F ζ hζ U R P H
        (mulSections F ζ hζ U R P H φ s.val) b ^ 2) ≤
        ENNReal.ofReal (M^2) * squaredNorm F ζ hζ U R P H s.val b := by
      intro b
      rw [mulSections_norm, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hbound b) 2)) _
    apply (lintegral_mono he).trans_lt
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top s.property.2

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

private theorem local_null_global
    (K : Set (X_U F ζ hζ U)) (hK : MeasurableSet K)
    (C : Chart F ζ hζ U R P H)
    (hchart : Measure.map (C.toBase F ζ hζ H.totallyComplex U)
      ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 C.radius)).withDensity
          (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x))) =
      (muU F ζ hζ U R P).restrict (C.O F ζ hζ H.totallyComplex U))
    (s : BorelL2Sections F ζ hζ U R P H)
    (heq : ∀ᵐ x ∂volume.restrict (Metric.ball 0 C.radius),
      C.toBase F ζ hζ H.totallyComplex U x ∈ K → (s.val C.component).val (C.coordinates x) = 0)
    (hoff : ∀ᵐ b ∂(muU F ζ hζ U R P).restrict K,
      b ∉ C.O F ζ hζ H.totallyComplex U → squaredNorm F ζ hζ U R P H s.val b = 0) :
    mkK F ζ hζ U R P H K s = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change squaredNorm F ζ hζ U R P H s.val =ᵐ[(muU F ζ hζ U R P).restrict K] 0
  let ν := ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 C.radius)).withDensity
          (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x)))
  have hν : ν ≪ volume.restrict (Metric.ball 0 C.radius) :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hcoord : ∀ᵐ x ∂ν, C.toBase F ζ hζ H.totallyComplex U x ∈ K →
      squaredNorm F ζ hζ U R P H s.val (C.toBase F ζ hζ H.totallyComplex U x) = 0 := by
    filter_upwards [hν.ae_le heq] with x hx hmem
    rw [squaredNorm, KPCoreChartLocalizers.Chart.toBase, ← (H.atlas U).components_formula,
      KPCuspSiegel.projection, sectionNorm_component, hx hmem]
    simp
  have hm := squaredNorm_measurable F ζ hζ U R P H s.val s.property.1
  have hb : AEMeasurable (C.toBase F ζ hζ H.totallyComplex U) ν :=
    ((continuousOn_iff_continuous_restrict.mpr
      (C.toBase_ball_continuous F ζ hζ H.totallyComplex U)).aemeasurable
      Metric.isOpen_ball.measurableSet).mono_ac hν
  have hon : ∀ᵐ b ∂(muU F ζ hζ U R P).restrict (C.O F ζ hζ H.totallyComplex U),
      b ∈ K → squaredNorm F ζ hζ U R P H s.val b = 0 := by
    rw [← hchart]
    have hms : MeasurableSet {b | b ∈ K → squaredNorm F ζ hζ U R P H s.val b = 0} := by
      have he : {b | b ∈ K → squaredNorm F ζ hζ U R P H s.val b = 0} =
          Kᶜ ∪ {b | squaredNorm F ζ hζ U R P H s.val b = 0} := by
        ext b; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff]; tauto
      rw [he]
      exact hK.compl.union (hm (measurableSet_singleton 0))
    exact (ae_map_iff hb hms).mpr hcoord
  rw [ae_restrict_iff' (C.open_image F ζ hζ H.totallyComplex U).measurableSet] at hon
  have hk := ae_restrict_mem (μ := muU F ζ hζ U R P) hK
  filter_upwards [Filter.Eventually.filter_mono ae_restrict_le hon, hoff, hk] with b hb ho hbk
  by_cases hx : b ∈ C.O F ζ hζ H.totallyComplex U
  · exact hb hx hbk
  · exact ho hx

theorem chart_reconstruction
    (K : Set (X_U F ζ hζ U)) (hK : IsCompact K) (C : Chart F ζ hζ U R P H)
    (φ : X_U F ζ hζ U → ℝ)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun z => φ
      (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative j)
        (KPCuspSiegel.projection F _ z))))
    (hφs : tsupport φ ⊆ C.O F ζ hζ H.totallyComplex U)
    (η : KPCoreChartLocalizers.E C.n → ℝ)
    (hη : η = (Metric.ball 0 C.radius).indicator (fun x => φ (C.toBase F ζ hζ H.totallyComplex U x)))
    (hηinv : ∀ (g : C.G F ζ hζ H.totallyComplex U) x, η (C.orthogonal g x) = η x)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ b, |φ b| ≤ M)
    (T : H_U F ζ hζ U R →L[ℂ] Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)))
    (hT : ∀ u s, sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s →
      T u =ᵐ[volume.restrict (KPCoreChartLocalizers.cube C.n C.a)]
        (fun x => (η x : ℂ) * (s.val C.component).val (C.coordinates x)))
    (Rmap : Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube C.n C.a)) →L[ℂ] H_K F ζ hζ U R P H K)
    (hR : ∀ f, ∃ t : BorelL2Sections F ζ hζ U R P H, Rmap f = mkK F ζ hζ U R P H K t ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 C.radius), C.toBase F ζ hζ H.totallyComplex U x ∈ K →
        (t.val C.component).val (C.coordinates x) =
          ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
            (C.average F ζ hζ H.totallyComplex U f x) : ℂ)) ∧
      (∀ᵐ b ∂(muU F ζ hζ U R P).restrict K, b ∉ C.O F ζ hζ H.totallyComplex U →
        squaredNorm F ζ hζ U R P H t.val b = 0))
    (hchart : Measure.map (C.toBase F ζ hζ H.totallyComplex U)
      ((Fintype.card (C.G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 C.radius)).withDensity
          (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H C x))) =
      (muU F ζ hζ U R P).restrict (C.O F ζ hζ H.totallyComplex U))
    (u : H_U F ζ hζ U R) (s : BorelL2Sections F ζ hζ U R P H)
    (hs : sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s) :
    Rmap (T u) = mkK F ζ hζ U R P H K (mulBorel F ζ hζ U R P H φ hφ M hM hbound s) := by
  obtain ⟨t,ht,hball,hoff⟩ := hR (T u)
  rw [ht]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply local_null_global F ζ hζ U R P H K hK.measurableSet C hchart
  · have hsub : Metric.ball (0 : KPCoreChartLocalizers.E C.n) C.radius ⊆
        KPCoreChartLocalizers.cube C.n C.a := subset_closure.trans (C.closed_ball_in_cube.trans interior_subset)
    have ha := C.average_congr_ae F ζ hζ H.totallyComplex U
      ((hT u s hs).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
    filter_upwards [hball,ha,ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx ha hxb hmem
    change (t.val C.component).val (C.coordinates x) -
      (φ ((H.atlas U).components ⟨C.component,Quotient.mk _ (C.coordinates x)⟩) : ℂ) *
        (s.val C.component).val (C.coordinates x) = 0
    rw [hx hmem,ha,average_cutoff_section F ζ hζ U R P H C η hηinv s.val hxb]
    rw [hη,Set.indicator_of_mem hxb]
    rw [(H.atlas U).components_formula]
    simp only [KPCoreChartLocalizers.Chart.toBase, KPCuspSiegel.projection, sub_self]
  · filter_upwards [hoff] with b hb hout
    apply zero_difference F ζ hζ U R P H _ _ b (hb hout)
    change squaredNorm F ζ hζ U R P H (mulSections F ζ hζ U R P H φ s.val) b = 0
    rw [squaredNorm,mulSections_norm]
    have hz : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => hout (hφs h))
    simp [hz]

theorem finite_reconstruction {n : ℕ}
    (K : Set (X_U F ζ hζ U)) (hK : IsCompact K)
    (C : Fin n → Chart F ζ hζ U R P H)
    (φ : Fin n → X_U F ζ hζ U → ℝ)
    (hφ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z => φ i
      (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative j)
        (KPCuspSiegel.projection F _ z))))
    (hφs : ∀ i, tsupport (φ i) ⊆ (C i).O F ζ hζ H.totallyComplex U)
    (hpart : ∀ b ∈ K, ∑ i, φ i b = 1)
    (η : ∀ i, KPCoreChartLocalizers.E (C i).n → ℝ)
    (hη : ∀ i, η i = (Metric.ball 0 (C i).radius).indicator
      (fun x => φ i ((C i).toBase F ζ hζ H.totallyComplex U x)))
    (hηinv : ∀ i (g : (C i).G F ζ hζ H.totallyComplex U) x, η i ((C i).orthogonal g x) = η i x)
    (M : Fin n → ℝ) (hM : ∀ i, 0 ≤ M i) (hbound : ∀ i b, |φ i b| ≤ M i)
    (T : ∀ i, H_U F ζ hζ U R →L[ℂ] Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube (C i).n (C i).a)))
    (hT : ∀ i u s, sectorLineIsometry F ζ hζ U R P H u = mk F ζ hζ U R P H s →
      T i u =ᵐ[volume.restrict (KPCoreChartLocalizers.cube (C i).n (C i).a)]
        (fun x => (η i x : ℂ) * (s.val (C i).component).val ((C i).coordinates x)))
    (Rmap : ∀ i, Lp ℂ 2 (volume.restrict (KPCoreChartLocalizers.cube (C i).n (C i).a)) →L[ℂ] H_K F ζ hζ U R P H K)
    (hR : ∀ i f, ∃ t : BorelL2Sections F ζ hζ U R P H, Rmap i f = mkK F ζ hζ U R P H K t ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 (C i).radius), (C i).toBase F ζ hζ H.totallyComplex U x ∈ K →
        (t.val (C i).component).val ((C i).coordinates x) =
          ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).orthogonalProjectionOnto
            ((C i).average F ζ hζ H.totallyComplex U f x) : ℂ)) ∧
      (∀ᵐ b ∂(muU F ζ hζ U R P).restrict K, b ∉ (C i).O F ζ hζ H.totallyComplex U →
        squaredNorm F ζ hζ U R P H t.val b = 0))
    (hchart : ∀ i, Measure.map ((C i).toBase F ζ hζ H.totallyComplex U)
      ((Fintype.card ((C i).G F ζ hζ H.totallyComplex U) : ℝ≥0∞)⁻¹ •
        (volume.restrict (Metric.ball 0 (C i).radius)).withDensity
          (fun x => ENNReal.ofReal (actualWeight F ζ hζ U R P H (C i) x))) =
      (muU F ζ hζ U R P).restrict ((C i).O F ζ hζ H.totallyComplex U)) :
    res_K F ζ hζ U R P H K hK.measurableSet = ∑ i, (Rmap i).comp (T i) := by
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨s,hs⟩ := Quotient.exists_rep (sectorLineIsometry F ζ hζ U R P H u)
  change mk F ζ hζ U R P H s = sectorLineIsometry F ζ hζ U R P H u at hs
  have hr : res_K F ζ hζ U R P H K hK.measurableSet u = mkK F ζ hζ U R P H K s := by
    change lineRestriction F ζ hζ U R P H K hK.measurableSet (sectorLineIsometry F ζ hζ U R P H u) = _
    rw [← hs,lineRestriction_mk]
  rw [hr,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.comp_apply]
  have he : ∀ i, Rmap i (T i u) = mkK F ζ hζ U R P H K
      (mulBorel F ζ hζ U R P H (φ i) (hφ i) (M i) (hM i) (hbound i) s) := fun i =>
    chart_reconstruction F ζ hζ U R P H K hK (C i) (φ i) (hφ i) (hφs i)
      (η i) (hη i) (hηinv i) (M i) (hM i) (hbound i) (T i) (hT i)
      (Rmap i) (hR i) (hchart i) u s hs.symm
  simp_rw [he]
  rw [← map_sum]
  apply (mkK_eq_iff F ζ hζ U R P H K _ _).mpr
  filter_upwards [ae_restrict_mem hK.measurableSet] with b hb
  obtain ⟨⟨j,q⟩,rfl⟩ := (H.atlas U).components.surjective b
  refine Quotient.inductionOn q (fun x => ?_) hb
  intro hx
  rw [squaredNorm,sectionNorm_component]
  have heq : (s.val j).val x = ((∑ i, (mulBorel F ζ hζ U R P H (φ i) (hφ i)
      (M i) (hM i) (hbound i) s)).val j).val x := by
    simp only [Submodule.coe_sum, Finset.sum_apply]
    change (s.val j).val x = ∑ i, (φ i ((H.atlas U).components ⟨j,Quotient.mk _ x⟩) : ℂ) * (s.val j).val x
    rw [← Finset.sum_mul,← Complex.ofReal_sum,hpart _ hx,Complex.ofReal_one,one_mul]
  change ENNReal.ofReal (‖(s.val j).val x - _‖ ^ 2) = 0
  rw [heq,sub_self]
  simp

end DedekindZetaZeroFree.KPFixedHaarLocalizersBodies

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.HaarCoreLocalizers
section








noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree

open KPContActualFixedHaarCoreLocalizers KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry
section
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

end

theorem kp_cont_actual_fixed_haar_core_localizers
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K) :
    Nonempty (KPContActualFixedHaarCoreLocalizers.Localizers F ζ hζ U R P H K hK) := by
  obtain ⟨M,hM⟩ := KPCoreChartLocalizers.actual_realization_and_localizers F ζ hζ H.totallyComplex U (H.atlas U)
  obtain ⟨C⟩ := hM K hK
  choose D hD hDb using (fun i => KPCoreChartLocalizers.cutoff_derivative_bounds (C.smooth_cutoff i) (C.compact_cutoff i))
  have hcut : ∀ i x, |C.cutoff i x| ≤ D i 0 := by
    intro i x
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hDb i 0 x
  have hphi : ∀ i x, |C.phi i x| ≤ D i 0 := by
    intro i x
    by_cases hx : x ∈ (C.chart i).O F ζ hζ H.totallyComplex U
    · obtain ⟨y,hy,rfl⟩ := hx
      have hh := hcut i y
      rw [C.cutoff_formula,Set.indicator_of_mem hy] at hh
      exact hh
    · have hz : C.phi i x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (C.support_phi i h))
      rw [hz,abs_zero]
      exact hD i 0
  have hchart := fun i => KPFixedHaarLocalizersBodies.actual_chart_measure F ζ hζ U R P H (C.chart i)
  choose T hTn hT using (fun i => KPFixedHaarNormalBallMaps.chartPullback_exists F ζ hζ U R P H
    (C.chart i) (C.cutoff i) (C.smooth_cutoff i) (C.compact_cutoff i) (C.support_cutoff i)
    (C.invariant_cutoff i) (D i 0) (hD i 0) (hcut i) (hchart i))
  choose Rmap hRn hRf using (fun i => KPFixedHaarNormalBallMaps.averagedZeroExtension_exists F ζ hζ U R P H
    K hK (C.chart i) (hchart i))
  choose B hB using (fun i => KPFixedHaarLocalizersBodies.metric_upper_bound F ζ hζ U R P H (C.chart i))
  refine ⟨{
    count := C.count
    empty_case := C.empty_case
    chart := C.chart
    open_image := C.open_image
    quotient_chart := C.quotient_chart
    quotient_chart_formula := C.quotient_chart_formula
    orbit_relation := C.orbit_relation
    line_orbit_relation := C.line_orbit_relation
    line_chart_surjective := C.line_chart_surjective
    invariant_ball := C.invariant_ball
    unitary_character := C.unitary_character
    chart_measure := hchart
    lower := fun i => ((H.disintegration U).componentWeight (C.chart i).component).toReal * (C.chart i).lower
    upper := fun i => ((H.disintegration U).componentWeight (C.chart i).component).toReal * (C.chart i).upper
    positive_lower := fun i => (KPFixedHaarLocalizersBodies.actualWeight_bounds F ζ hζ U R P H (C.chart i)).1
    density_bounds := fun i => (KPFixedHaarLocalizersBodies.actualWeight_bounds F ζ hζ U R P H (C.chart i)).2
    phi := C.phi
    nonnegative_phi := C.nonnegative_phi
    compact_phi := C.compact_phi
    support_phi := C.support_phi
    smooth_phi := C.smooth_phi
    neighborhood := C.neighborhood
    open_neighborhood := C.open_neighborhood
    covers_compact := C.covers_compact
    partition := C.partition
    cutoff := C.cutoff
    cutoff_formula := C.cutoff_formula
    smooth_cutoff := C.smooth_cutoff
    compact_cutoff := C.compact_cutoff
    support_cutoff := C.support_cutoff
    invariant_cutoff := C.invariant_cutoff
    derivativeBound := D
    nonnegative_derivativeBound := hD
    derivative_bounds := fun i k x hx => hDb i k x
    ellipticity := C.ellipticity
    metricUpper := B
    positive_ellipticity := C.positive_ellipticity
    metric_bounds := fun i x hx ξ => ⟨C.uniform_ellipticity i x (subset_closure (C.support_cutoff i hx)) ξ,
      hB i x (subset_closure (C.support_cutoff i hx)) ξ⟩
    T := T
    T_formula := hT
    Rmap := Rmap
    R_formula := hRf
    reconstruction := KPFixedHaarLocalizersBodies.finite_reconstruction F ζ hζ U R P H
      K hK C.chart C.phi C.smooth_phi C.support_phi
      (fun b hb => C.partition b (C.covers_compact hb)) C.cutoff C.cutoff_formula C.invariant_cutoff
      (fun i => D i 0) (fun i => hD i 0) hphi T hT Rmap hRf hchart
    smooth_test_image := ?_
  }⟩
  intro i f
  let fs : BorelL2Scalars F ζ hζ U R := ⟨KPContActualSectorSmoothTestModules.scalarCovered f,
    (kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization).scalar_continuous f |>.measurable,
    KPContActualSectorTestEmbeddings.scalar_memLp f⟩
  let ss := borelS F ζ hζ U R P H fs
  have hs : sectorLineIsometry F ζ hζ U R P H (KPContActualSectorTestEmbeddings.iota f) = mk F ζ hζ U R P H ss :=
    (kp_cont_sector_line_l2_isometry F ζ hζ U R P H).forward _ fs
      (KPContActualSectorTestEmbeddings.scalar_represented f).symm
  have hsm : IsSmoothSections F ζ hζ U R P H ss.val := by
    change IsSmoothSections F ζ hζ U R P H (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H fs.val)
    rw [(kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization).covered_realization f]
    exact (kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization).scalar_smooth f
  obtain ⟨hg,hgc,hgs⟩ := KPFixedHaarLocalizersBodies.smooth_cutoff_coefficient F ζ hζ U R P H
    (C.chart i) (C.cutoff i) (C.smooth_cutoff i) (C.compact_cutoff i) (C.support_cutoff i) ss.val hsm
  exact ⟨_,hg,hgc,hgs,hT i _ ss hs⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GradientForms.LocalCutoffCoefficient
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualFormLocalRestrictionCompact
attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU
open KPContActualFixedHaarCoreLocalizers KPContSectorLineL2Isometry
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
variable (hR : R.adelicHaar = μG)
variable (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
variable (K : Set (X_U F ζ hζ U)) (hK : IsCompact K)

def actualLocalCoefficient (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) :
    KPCoreChartLocalizers.E (A.chart i).n → ℂ := fun x =>
  (A.cutoff i x : ℂ) * (KPContActualSectorSmoothTestModules.scalarSections f (A.chart i).component).val
    ((A.chart i).coordinates x)

include μG hμG hR realization in
theorem actualLocalCoefficient_smooth (A : Localizers F ζ hζ U R P H K hK) (i : Fin A.count)
    (f : KPContActualSectorSmoothTestModules.S_U F ζ hζ U R P H) :
    ContDiff ℝ (⊤ : ℕ∞) (actualLocalCoefficient F ζ hζ U R P H K hK A i f) := by
  have hs := (kp_cont_actual_sector_smooth_test_modules F ζ hζ μG hμG U R hR P H realization).scalar_smooth f
  let g := actualLocalCoefficient F ζ hζ U R P H K hK A i f
  have hcut : ContDiff ℝ (⊤ : ℕ∞) (fun x => (A.cutoff i x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (A.smooth_cutoff i)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (A.cutoff i)
  · have hxe : x ∈ (A.chart i).extendedDomain := (A.chart i).closed_ball_in_extension
      (subset_closure (A.support_cutoff i hx))
    exact hcut.contDiffAt.mul ((hs (A.chart i).component).contDiffAt.comp x
      ((A.chart i).smooth_coordinates.contDiffAt ((A.chart i).open_extendedDomain.mem_nhds hxe)))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [actualLocalCoefficient, hy]

end DedekindZetaZeroFree.KPContActualFormLocalRestrictionCompact

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.Cusps.WeightedShapeIntegration
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming angular_measurable → angular_measurable
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming kernel_angular_lintegral → kernel_angular_lintegral
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming angular_marginal_of_disintegration → angular_marginal_of_disintegration
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming cross_section_inclusion_measurable → cross_section_inclusion_measurable
open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming weighted_section_measure → weighted_section_measure

namespace DedekindZetaZeroFree.KPMsActualNativeWeightedShapeMeasure

open KPMsFixedHaarDisintegration
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : SphericalTransport F ζ hζ}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : Level F ζ hζ} (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

theorem angularProjection_measurable : Measurable (angularProjection A) :=
  angular_measurable A

def actualKernel (D : Disintegration A R P) : KPMsFixedHaar.FiberKernel A where
  unipotent := D.unipotent
  probability_unipotent := D.probability_unipotent
  fiber_support := D.fiber_support
  measurable_kernel := D.measurable_kernel
  fiber_formula := D.fiber_formula

theorem kernel_angular (D : Disintegration A R P) (ω : Omega A)
    (f : Omega A → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (angularProjection A x) ∂D.unipotent ω) = f ω :=
  kernel_angular_lintegral A (actualKernel A D) ω f hf

abbrev sectionMeasure (D : Disintegration A R P) : Measure (CrossSection A) :=
  KPMsFixedHaar.WeightedSectionGlobalization.weightedSectionMeasure A D.componentWeight

theorem section_shape_measure (D : Disintegration A R P) :
    Measure.map (angularProjection A) (sectionMeasure A D) = D.beta :=
  angular_marginal_of_disintegration A (actualKernel A D) D.componentWeight D.beta
    D.section_disintegration

theorem offset_section_shape_measure (D : Disintegration A R P)
    (density : Omega A → ℝ≥0∞) (hdensity : Measurable density) :
    Measure.map (angularProjection A)
      ((sectionMeasure A D).withDensity (density ∘ angularProjection A)) =
        D.beta.withDensity density := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (angularProjection_measurable A)]
  change (∫⁻ x, (f ∘ angularProjection A) x
    ∂(sectionMeasure A D).withDensity (density ∘ angularProjection A)) = _
  rw [lintegral_withDensity_eq_lintegral_mul (sectionMeasure A D)
      (hdensity.comp (angularProjection_measurable A)) (hf.comp (angularProjection_measurable A)),
    lintegral_withDensity_eq_lintegral_mul D.beta hdensity hf]
  have hmap := congrArg (fun μ : Measure (Omega A) => ∫⁻ ω, density ω * f ω ∂μ)
    (section_shape_measure A D)
  change (∫⁻ ω, (density * f) ω ∂Measure.map (angularProjection A) (sectionMeasure A D)) = _ at hmap
  rw [lintegral_map (hdensity.mul hf) (angularProjection_measurable A)] at hmap
  exact hmap

theorem spherical_shell_shape_measure (D : Disintegration A R P) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y) :
    ∃ s : KPMsFixedHaarDisintegration.Spherical F ζ hζ U →
        KPMsFixedHaarDisintegration.Omega A,
      Measurable s ∧
      (∀ x r, s (D.chart Y hY (x,r)) =
        KPMsFixedHaarDisintegration.angularProjection _ x) ∧
      Measure.map s (ENNReal.ofReal (2 * Y) •
        (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
          (KPMsFixedHaarDisintegration.cuspEnds A Y ∩
            {v | Y < D.modulus v ∧
              D.modulus v ≤ 2 * Y})) =
        D.beta := by
  let DD := D
  let AA := A
  let E := {v | Y < DD.modulus v ∧ DD.modulus v ≤ 2 * Y}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const DD.measurable_modulus).inter
      (measurableSet_le DD.measurable_modulus measurable_const)
  have he : MeasurableSet (KPMsFixedHaarDisintegration.cuspEnds AA Y) := by
    apply IsOpen.measurableSet
    apply isOpen_iUnion
    intro j
    have hm : IsOpenMap (KPFiniteCuspAtlas.componentMap F ζ hζ U
        (AA.representative j.1)) := by
      have heq : KPFiniteCuspAtlas.componentMap F ζ hζ U
          (AA.representative j.1) = AA.components ∘ Sigma.mk j.1 := by
        funext x
        exact (AA.components_formula j.1 x).symm
      rw [heq]
      exact AA.components.isOpenMap.comp isOpenMap_sigmaMk
    exact hm _ (KPFiniteAdelicCuspEnds.component_open_end F _ _ _)
  letI : Nonempty (KPMsFixedHaarDisintegration.CrossSection AA) := by
    let i : Fin AA.componentCount := ⟨0, AA.positive_componentCount⟩
    let j : KPMsFixedHaarDisintegration.CuspIndex AA :=
      ⟨i, ⟨0, (AA.cuspAtlas i).positive_cuspCount⟩⟩
    exact ⟨⟨j, Quotient.mk _ (0 : KPCuspCharts.Cross F)⟩⟩
  letI : Nonempty (Set.Ioi Y) := ⟨⟨Y + 1, by simp⟩⟩
  let emb := (DD.chart_embedding Y hY).measurableEmbedding (DD.chart_range Y hY ▸ he)
  let s := KPMsFixedHaarDisintegration.angularProjection AA ∘ Prod.fst ∘ emb.invFun
  have hs : Measurable s := (angularProjection_measurable A).comp
    (measurable_fst.comp emb.measurable_invFun)
  have hsc : ∀ x r, s (DD.chart Y hY (x,r)) =
      KPMsFixedHaarDisintegration.angularProjection AA x := by
    intro x r
    simp only [s, Function.comp_apply, emb.leftInverse_invFun (x,r)]
  refine ⟨s, hs, hsc, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hs, lintegral_smul_measure]
  have hi := DD.cusp_integral Y hY (E.indicator (f ∘ s)) ((hf.comp hs).indicator hE)
  have heq : ∀ r : Set.Ioi Y, ∀ x : KPMsFixedHaarDisintegration.CrossSection AA,
      E.indicator (f ∘ s) (DD.chart Y hY (x,r)) =
        (Set.Iic (2 * Y)).indicator (fun _ =>
          f (KPMsFixedHaarDisintegration.angularProjection AA x)) r.val := by
    intro r x
    simp only [E, Set.indicator_apply, Set.mem_ofPred_eq, DD.chart_modulus,
      Function.comp_apply, hsc, Set.mem_Iic]
    have hr : Y < r.val := r.property
    simp only [hr, true_and]
  have hk : ∀ r : Set.Ioi Y, ∀ ω : KPMsFixedHaarDisintegration.Omega AA,
      (∫⁻ x, (Set.Iic (2 * Y)).indicator (fun _ =>
          f (KPMsFixedHaarDisintegration.angularProjection AA x)) r.val ∂DD.unipotent ω) =
        (Set.Iic (2 * Y)).indicator (fun _ => f ω) r.val := by
    intro r ω
    by_cases hr : r.val ∈ Set.Iic (2 * Y)
    · simp only [Set.indicator_of_mem hr]
      exact kernel_angular A D ω f hf
    · simp only [Set.indicator_of_notMem hr, lintegral_zero]
  have ho : ∀ r : Set.Ioi Y,
      (∫⁻ ω, (Set.Iic (2 * Y)).indicator (fun _ => f ω) r.val
        ∂KPMsFixedHaarDisintegration.probability AA DD.beta) =
        (Set.Iic (2 * Y)).indicator
          (fun _ => ∫⁻ ω, f ω ∂KPMsFixedHaarDisintegration.probability AA DD.beta) r.val := by
    intro r
    by_cases hr : r.val ∈ Set.Iic (2 * Y)
    · simp only [Set.indicator_of_mem hr]
    · simp only [Set.indicator_of_notMem hr, lintegral_zero]
  rw [lintegral_indicator hE, Measure.restrict_restrict hE] at hi
  simp_rw [heq] at hi
  simp_rw [hk] at hi
  have ho' : (fun r : Set.Ioi Y => ∫⁻ ω, (Set.Iic (2 * Y)).indicator
      (fun _ => f ω) r.val ∂KPMsFixedHaarDisintegration.probability AA DD.beta) =
      (fun r : Set.Ioi Y => (Set.Iic (2 * Y)).indicator
        (fun _ => ∫⁻ ω, f ω ∂KPMsFixedHaarDisintegration.probability AA DD.beta) r.val) :=
    funext ho
  dsimp only [AA] at ho'
  rw [ho'] at hi
  rw [lintegral_subtype_comap measurableSet_Ioi, lintegral_indicator measurableSet_Iic,
    lintegral_const, Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_apply_univ] at hi
  have hI : Set.Iic (2 * Y) ∩ Set.Ioi Y = Set.Ioc Y (2 * Y) := by
    ext r; simp [and_comm]
  rw [hI] at hi
  have hrad : KPMsFixedHaarDisintegration.radialMeasure (Set.Ioc Y (2 * Y)) =
      ENNReal.ofReal (2 * Y)⁻¹ :=
    KPMsFixedHaar.RadialIntegrationSteps.radial_shell Y hY.1
  have hrestrict :
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
        (KPMsFixedHaarDisintegration.cuspEnds AA Y ∩ E) =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
        (E ∩ KPMsFixedHaarDisintegration.cuspEnds AA Y) := by
    rw [Set.inter_comm]
  rw [hrestrict]
  change ENNReal.ofReal (2 * Y) •
    (∫⁻ a in E ∩ KPMsFixedHaarDisintegration.cuspEnds A Y,
      (f ∘ s) a ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) = _
  rw [hi, hrad]
  letI := DD.finite_beta
  rw [KPMsFixedHaarDisintegration.probability, lintegral_smul_measure]
  have hc : ENNReal.ofReal (2 * Y) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by linarith [hY.1])
  have hb : DD.beta Set.univ ≠ 0 := DD.positive_beta
  have hbt : DD.beta Set.univ ≠ ⊤ := measure_ne_top DD.beta Set.univ
  simp only [smul_eq_mul]
  rw [ENNReal.ofReal_inv_of_pos (show 0 < 2 * Y by linarith [hY.1])]
  calc
    _ = (ENNReal.ofReal (2 * Y) * (ENNReal.ofReal (2 * Y))⁻¹) *
        (DD.beta Set.univ * (DD.beta Set.univ)⁻¹) * ∫⁻ ω, f ω ∂DD.beta := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hc ENNReal.ofReal_ne_top,
      ENNReal.mul_inv_cancel hb hbt]; simp; rfl

theorem cuspDensity_measurable (c : CuspIndex A → ℝ≥0∞) :
    Measurable (fun ω : Omega A => c ω.1) := by
  have hc : Continuous (fun ω : Omega A => c ω.1) := by
    exact continuous_sigma (σ := fun j : CuspIndex A =>
      KPCuspCharts.Base F hF (Parabolic A j).E (Parabolic A j).integralUnits)
      (fun j => (continuous_const (X := KPCuspCharts.Base F hF
        (Parabolic A j).E (Parabolic A j).integralUnits) (y := c j)))
  exact hc.measurable

def cuspWeightedSection (D : Disintegration A R P) (c : CuspIndex A → ℝ≥0∞) :
    Measure (CrossSection A) :=
  ∑ j : CuspIndex A,
    (c j * (D.componentWeight j.1 /
      ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ)))) •
      Measure.map (fun x => (⟨j,x⟩ : CrossSection A)) (Geometry A j).sectionMeasure

theorem cuspWeightedSection_eq_withDensity (D : Disintegration A R P)
    (c : CuspIndex A → ℝ≥0∞) :
    cuspWeightedSection A D c = (sectionMeasure A D).withDensity
      (fun x => c (angularProjection A x).1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hc : Measurable (fun x : CrossSection A => c (angularProjection A x).1) :=
    (cuspDensity_measurable A c).comp (angularProjection_measurable A)
  rw [lintegral_withDensity_eq_lintegral_mul (sectionMeasure A D) hc hf]
  simp only [cuspWeightedSection, sectionMeasure,
    KPMsFixedHaar.WeightedSectionGlobalization.weightedSectionMeasure,
    weighted_section_measure, lintegral_finsetSum_measure, lintegral_smul_measure]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_map hf (cross_section_inclusion_measurable A j),
    lintegral_map (hc.mul hf) (cross_section_inclusion_measurable A j)]
  change (c j * (D.componentWeight j.1 / ENNReal.ofReal
    (2 * (KPCuspLogShape.dimension F : ℝ)))) * (∫⁻ x, f ⟨j,x⟩ ∂(Geometry A j).sectionMeasure) =
    (D.componentWeight j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
      (∫⁻ x, c j * f ⟨j,x⟩ ∂(Geometry A j).sectionMeasure)
  have hfj := hf.comp (cross_section_inclusion_measurable A j)
  change Measurable (fun x => f (⟨j,x⟩ : CrossSection A)) at hfj
  rw [lintegral_const_mul (c j) hfj]
  ring

theorem cusp_section_shape_measure (D : Disintegration A R P)
    (c : CuspIndex A → ℝ≥0∞) :
    Measure.map (angularProjection A) (cuspWeightedSection A D c) =
      D.beta.withDensity (fun ω => c ω.1) := by
  rw [cuspWeightedSection_eq_withDensity A D c]
  exact offset_section_shape_measure A D (fun ω => c ω.1) (cuspDensity_measurable A c)

def sphericalShell (D : Disintegration A R P) (Y : ℝ) : Set (Spherical F ζ hζ U) :=
  cuspEnds A Y ∩ {v | Y < D.modulus v ∧ D.modulus v ≤ 2 * Y}

theorem sphericalShell_measurable (D : Disintegration A R P) (Y : ℝ) :
    MeasurableSet (sphericalShell A D Y) := by
  apply MeasurableSet.inter
  · apply IsOpen.measurableSet
    apply isOpen_iUnion
    intro j
    have hm : IsOpenMap (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1)) := by
      have heq : KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative j.1) =
          A.components ∘ Sigma.mk j.1 := by
        funext x
        exact (A.components_formula j.1 x).symm
      rw [heq]
      exact A.components.isOpenMap.comp isOpenMap_sigmaMk
    exact hm _ (KPFiniteAdelicCuspEnds.component_open_end F _ _ _)
  · exact (measurableSet_lt measurable_const D.measurable_modulus).inter
      (measurableSet_le D.measurable_modulus measurable_const)

end DedekindZetaZeroFree.KPMsActualNativeWeightedShapeMeasure

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.FinitePlaceNormalization
section






noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.CurrentFiniteHaarBinding
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
set_option backward.isDefEq.respectTransparency false

theorem integerVolume_eq (q : KPFinitePlace F) :
    PoissonS.integerVolume F q = localHalfDifferentFactor F q := by
  rw [PoissonS.integerVolume,
    FiniteOscillatoryStabilization.globalDifferentExponent_eq_localDifferentExponent F q,
    zpow_natCast, localHalfDifferentFactor_eq_inv_sqrt F q,
    localDifferentNorm, Nat.cast_pow, one_div]

theorem finiteHaar_eq (N : MomentSources.TraceHaarTransport R) (q : KPFinitePlace F) :
    N.finiteHaar q = localNormalizedHaar F q := by
  letI := N.finiteHaar_add q
  let K := finiteCompletionIntegersPositiveCompacts F q
  have h := Measure.addHaarMeasure_unique (N.finiteHaar q) K
  have hO : (K : Set (q.adicCompletion F)) = {x | ‖x‖ ≤ (1 : ℝ)} := by
    rw [coe_finiteCompletionIntegersPositiveCompacts]
    ext x
    exact ⟨norm_le_one_of_mem_adicCompletionIntegers q,
      mem_adicCompletionIntegers_of_norm_le_one q⟩
  rw [hO, N.finite_mass q, integerVolume_eq] at h
  exact h

end DedekindZetaZeroFree.FourierContinuation.CurrentFiniteHaarBinding

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.RationalQuotients.CompactMultiplicity
section







noncomputable section
open MeasureTheory Topology
open scoped ENNReal Classical Pointwise
namespace DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2

theorem pushforward_le_of_orbit_multiplicity {G X Q : Type*}
    [Group G] [MulAction G X] [MeasurableSpace X] [MeasurableSpace Q]
    [Countable G] [MeasurableConstSMul G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ]
    (D : Set X) (hD : IsFundamentalDomain G D μ)
    (q : X → Q) (hq : Measurable q) (hqin : ∀ γ : G, ∀ x, q (γ • x) = q x)
    (C : Set X) (hC : MeasurableSet C) (N : ℕ)
    (hN : ∀ x, (∑' γ : G, C.indicator (fun _ => (1 : ℝ≥0∞)) (γ • x)) ≤ N) :
    Measure.map q (μ.restrict C) ≤ (N : ℝ≥0∞) • Measure.map q (μ.restrict D) := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply hq hS, Measure.restrict_apply (hq hS),
    Measure.smul_apply, smul_eq_mul, Measure.map_apply hq hS,
    Measure.restrict_apply (hq hS)]
  let f : X → ℝ≥0∞ := (q ⁻¹' S ∩ C).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator ((hq hS).inter hC)
  rw [← lintegral_indicator_one ((hq hS).inter hC)]
  change (∫⁻ x, f x ∂μ) ≤ _
  rw [hD.lintegral_eq_tsum'' f]
  have hft : ∀ γ : G, AEMeasurable (fun x => f (γ • x)) (μ.restrict D) :=
    fun γ => (hf.comp (measurable_const_smul γ)).aemeasurable
  rw [← lintegral_tsum hft]
  calc
    (∫⁻ x in D, ∑' γ : G, f (γ • x) ∂μ) ≤
        ∫⁻ x in D, (q ⁻¹' S).indicator (fun _ => (N : ℝ≥0∞)) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : q x ∈ S
      · rw [Set.indicator_of_mem (show x ∈ q ⁻¹' S from hx)]
        exact (ENNReal.tsum_le_tsum (fun γ => by
          by_cases hc : γ • x ∈ C
          · simp [f, Set.indicator_apply, hc, hqin, hx]
          · simp [f, Set.indicator_apply, hc])).trans (hN x)
      · have hz : ∀ γ : G, f (γ • x) = 0 := by
          intro γ
          exact Set.indicator_of_notMem (by
            intro h; exact hx (hqin γ x ▸ h.1)) _
        simp only [hz, tsum_zero]
        exact bot_le
    _ = (N : ℝ≥0∞) * μ (q ⁻¹' S ∩ D) := by
      rw [lintegral_indicator (hq hS), lintegral_const,
        Measure.restrict_restrict (hq hS), Measure.restrict_apply MeasurableSet.univ]
      simp only [Set.univ_inter]

theorem compact_haar_recipe_pushforward_bound (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) (hC : IsCompact C) :
    ∃ N : ℕ, Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)
      (R.adelicHaar.restrict C) ≤ (N : ℝ≥0∞) • R.quotientHaar := by
  letI : IsTopologicalGroup (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI : LocallyCompactSpace (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI : T2Space (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI : SecondCountableTopology (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : BorelSpace (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) := ⟨rfl⟩
  letI : BorelSpace (KPSmoothLocalQuotientCharts.X F ζ hζ) := ⟨rfl⟩
  letI : R.adelicHaar.IsHaarMeasure := R.adelic_isHaar
  let Γ := KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ
  haveI : Countable Γ := by
    have hd := (ActualQuotient.actual_rational_closed_discrete F ζ hζ).2
    exact (IsLindelof.countable_of_isDiscrete
      (ActualQuotient.actual_rational_closed_discrete F ζ hζ).1.isLindelof hd).to_subtype
  obtain ⟨N, hN⟩ :=
    KPSmoothAutomorphicEvaluation.OrbitTubeComparison.compact_orbit_indicator_bound Γ
      (ActualQuotient.actual_rational_closed_discrete F ζ hζ).1
      (ActualQuotient.actual_rational_closed_discrete F ζ hζ).2 C hC
  refine ⟨N, ?_⟩
  rw [← R.quotient_normalization]
  apply pushforward_le_of_orbit_multiplicity R.adelicHaar R.domain R.domain_fundamental
    (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) continuous_quotient_mk'.measurable
    _ C hC.isClosed.measurableSet N
  · exact hN
  · intro γ g
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    change g * ((γ : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) * g)⁻¹ ∈ Γ
    simpa only [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul] using Γ.inv_mem γ.property

end DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ProbeAndUniformSection
section






noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.GaussianSmoothing
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
open MomentSources ThetaProfileHaarSheets

 def castMeasure {X : Type*} {m n : MeasurableSpace X} (h : m = n)
    (μ : @Measure X m) : @Measure X n := h ▸ μ

private theorem castMeasure_haar {X : Type*} [Group X] [TopologicalSpace X]
    {m n : MeasurableSpace X} (h : m = n) (μ : @Measure X m)
    (hμ : @Measure.IsHaarMeasure X _ _ m μ) :
    @Measure.IsHaarMeasure X _ _ n (castMeasure h μ) := by
  subst n
  exact hμ

def probeHaar (R : PrincipalMellin.ActualRecipe S η) : Measure R.A.G1 :=
  castMeasure (BorelSpace.measurable_eq (α := R.A.G1)).symm R.probe.domain.measure

theorem probeHaar_isHaar (R : PrincipalMellin.ActualRecipe S η) :
    (probeHaar R).IsHaarMeasure :=
  castMeasure_haar _ _ R.probe.domain.haar

private theorem map_prod_cast {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {m n : MeasurableSpace Y} (h : m = n) (μ : Measure X) (ν : @Measure Y m)
    (e : X × Y → Z) :
    @Measure.map _ _ (@Prod.instMeasurableSpace _ _ _ n) _ e
      (@Measure.prod X Y _ n μ (castMeasure h ν)) =
    @Measure.map _ _ (@Prod.instMeasurableSpace _ _ _ m) _ e
      (@Measure.prod X Y _ m μ ν) := by
  subst n
  rfl

private theorem integral_cast {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : MeasurableSpace X} (h : m = n) (μ : @Measure X m) (f : X → E) :
    @integral X E _ _ n (castMeasure h μ) f = @integral X E _ _ m μ f := by
  subst n
  rfl

private theorem integrable_cast {X E : Type*} [NormedAddCommGroup E]
    {m n : MeasurableSpace X} (h : m = n) (μ : @Measure X m) (f : X → E) :
    @Integrable E _ _ X n f (castMeasure h μ) ↔ @Integrable E _ _ X m f μ := by
  subst n
  rfl

theorem probeHaar_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R.A.G1 → E) :
    (∫ z, f z ∂probeHaar R) =
      @integral R.A.G1 E _ _ (borel _) R.probe.domain.measure f :=
  integral_cast _ _ _

theorem probeHaar_integrable {E : Type*} [NormedAddCommGroup E] (f : R.A.G1 → E) :
    Integrable f (probeHaar R) ↔
      @Integrable E _ _ R.A.G1 (borel _) f R.probe.domain.measure :=
  integrable_cast _ _ _

theorem kernelHaar_eq_probe (N : TraceHaarTransport R) (w : InfinitePlace F) :
    letI := N.groupHaar_isHaar
    kernelHaar R.A w N.groupHaar = probeHaar R := by
  letI := N.groupHaar_isHaar
  apply (exists_unique_kernelHaar R.A w N.groupHaar).unique
  · exact ⟨kernelHaar_isHaarMeasure R.A w N.groupHaar,
      map_product_kernelHaar R.A w N.groupHaar⟩
  · refine ⟨probeHaar_isHaar R, ?_⟩
    exact (map_prod_cast _ _ _ _).trans (N.disintegration w)

def sectionRatio (A : SArithmeticData F) (w : InfinitePlace F) (x : PositiveAxis) : A.G1 :=
  ⟨normSection A w x / A.radialSection x.val x.property, by
    change A.norm _ = 1
    have hdiv (a b : A.G) : A.norm (a / b) = A.norm a / A.norm b := by
      simp [SArithmeticData.norm, norm_div, div_pow, Finset.prod_div_distrib,
        mul_div_mul_comm]
    rw [hdiv, norm_normSection, A.norm_radialSection, div_self x.property.ne']⟩

theorem integrable_uniform_iff (N : TraceHaarTransport R) (w : InfinitePlace F)
    (x : PositiveAxis) (f : R.A.G → ℝ) :
    Integrable (fun z : R.A.G1 => f (normSection R.A w x * z.val)) (probeHaar R) ↔
    Integrable (fun z : R.A.G1 => f (z.val * R.A.radialSection x.val x.property))
      (probeHaar R) := by
  letI := probeHaar_isHaar R
  let q := sectionRatio R.A w x
  have h (z : R.A.G1) : normSection R.A w x * z.val =
      (q * z).val * R.A.radialSection x.val x.property := by
    change _ = (normSection R.A w x / R.A.radialSection x.val x.property * z.val) * _
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  simp_rw [h]
  exact (measurePreserving_mul_left (probeHaar R) q).integrable_comp_emb
    (Homeomorph.mulLeft q).measurableEmbedding
    (g := fun z : R.A.G1 => f (z.val * R.A.radialSection x.val x.property))

theorem integral_uniform_eq (N : TraceHaarTransport R) (w : InfinitePlace F)
    (x : PositiveAxis) (f : R.A.G → ℝ)
    (_hf : Integrable (fun z : R.A.G1 => f (normSection R.A w x * z.val)) (probeHaar R)) :
    (∫ z : R.A.G1, f (normSection R.A w x * z.val) ∂(probeHaar R)) =
    ∫ z : R.A.G1, f (z.val * R.A.radialSection x.val x.property) ∂(probeHaar R) := by
  letI := probeHaar_isHaar R
  let q := sectionRatio R.A w x
  have h (z : R.A.G1) : normSection R.A w x * z.val =
      (q * z).val * R.A.radialSection x.val x.property := by
    change _ = (normSection R.A w x / R.A.radialSection x.val x.property * z.val) * _
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  simp_rw [h]
  exact integral_mul_left_eq_self (μ := probeHaar R)
    (fun z : R.A.G1 => f (z.val * R.A.radialSection x.val x.property)) q
end DedekindZetaZeroFree.GaussianSmoothing

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PositiveProfileTransform
section







set_option synthInstance.maxHeartbeats 160000

noncomputable section
open scoped NumberField Classical ENNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.GaussianSmoothing
open MomentSources ThetaProfileHaarSheets ThetaPositiveSheetMellin
open _root_.DedekindZetaZeroFree renaming radial_integrable → radial_integrable
open _root_.DedekindZetaZeroFree.ThetaPositiveSheetMellin renaming PA → PA
open _root_.DedekindZetaZeroFree.ThetaPositiveSheetMellin renaming polarEquiv → polarEquiv
open _root_.DedekindZetaZeroFree.ThetaPositiveSheetMellin renaming polarEquiv_eq → polarEquiv_eq
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

theorem compact_subgroup_norm_one {K : Type*} [NormedField K]
    (U : Subgroup Kˣ) (hU : IsCompact (U : Set Kˣ)) (z : Kˣ) (hz : z ∈ U) :
    ‖(z : K)‖ = 1 := by
  obtain ⟨a, ha, hmax⟩ := hU.exists_isMaxOn ⟨1, U.one_mem⟩
    (Units.continuous_val.norm.continuousOn)
  have hle (u : Kˣ) (hu : u ∈ U) : ‖(u : K)‖ ≤ 1 := by
    have h := hmax (U.mul_mem hu ha)
    change ‖((u * a : Kˣ) : K)‖ ≤ ‖(a : K)‖ at h
    rw [Units.val_mul, norm_mul] at h
    nlinarith [norm_pos_iff.mpr a.ne_zero]
  have h1 := hle z hz
  have h2 := hle z⁻¹ (U.inv_mem hz)
  have hm : ‖(z : K)‖ * ‖((z⁻¹ : Kˣ) : K)‖ = 1 := by
    rw [← norm_mul]; simp
  nlinarith [norm_nonneg (z : K), norm_nonneg ((z⁻¹ : Kˣ) : K)]

def radial (P : Packet R Q) (y : R.A.G) : ℝ :=
  (if ∀ p : R.A.Sf, y.2 p ∈ P.cutoff p then 1 else 0) *
    ∏ w : InfinitePlace F, thirdBesselRadialProfile (P.scale w) (‖(y.1 w : w.Completion)‖ ^ 2)

def polarC0 (N : TraceHaarTransport R) (P : Packet R Q) : ℝ :=
  (∏ p : R.A.Sf, (N.finiteMultHaar p (P.cutoff p : Set (p.val.adicCompletion F)ˣ)).toReal) *
  (∏ w : InfinitePlace F, (N.angularHaar w Set.univ).toReal) *
    ∏ w : InfinitePlace F, (2 / P.scale w ^ 2)

theorem polarC0_pos (N : TraceHaarTransport R) (P : Packet R Q) : 0 < polarC0 N P := by
  letI := N.finiteMultHaar_isHaar
  letI := N.angularHaar_isHaar
  unfold polarC0
  apply mul_pos
  · apply mul_pos
    · apply Finset.prod_pos
      intro p _
      exact ENNReal.toReal_pos ((P.cutoff_open p).measure_ne_zero _ ⟨1, (P.cutoff p).one_mem⟩)
        (P.cutoff_compact p).measure_ne_top
    · apply Finset.prod_pos
      intro w _
      exact ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ Set.univ_nonempty)
        isCompact_univ.measure_ne_top
  · exact Finset.prod_pos (fun w _ => div_pos (by norm_num) (sq_pos_of_pos (P.scale_pos w)))

theorem radial_nonneg (P : Packet R Q) (y : R.A.G) : 0 ≤ radial P y := by
  unfold radial
  apply mul_nonneg (by split_ifs <;> norm_num)
  apply Finset.prod_nonneg
  intro w _
  exact (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (y.1 w).ne_zero))
    (KThird_pos _ (mul_pos (P.scale_pos w)
      (Real.sqrt_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (y.1 w).ne_zero)))))).le

theorem continuous_radial (P : Packet R Q) : Continuous (radial P) := by
  have hi : IsClopen (Set.pi Set.univ
      (fun p : R.A.Sf => (P.cutoff p : Set (p.val.adicCompletion F)ˣ))) :=
    ⟨isClosed_set_pi (fun p _ => (P.cutoff p).isClosed_of_isOpen (P.cutoff_open p)),
      isOpen_set_pi Set.finite_univ (fun p _ => P.cutoff_open p)⟩
  have he : radial P = fun y : R.A.G =>
      (Set.pi Set.univ (fun p => (P.cutoff p : Set _))).indicator (fun _ => (1 : ℝ)) y.2 *
        ∏ w, thirdBesselRadialProfile (P.scale w) (‖(y.1 w : w.Completion)‖ ^ 2) := by
    funext y
    simp [radial, Set.indicator, Set.mem_pi]
  rw [he]
  apply (hi.continuous_indicator continuous_const).comp continuous_snd |>.mul
  apply continuous_finsetProd
  intro w _
  have ht : Continuous (fun y : R.A.G => ‖(y.1 w : w.Completion)‖ ^ 2) :=
    ((Units.continuous_val.comp ((continuous_apply w).comp continuous_fst)).norm).pow 2
  have harg : Continuous (fun y : R.A.G => P.scale w * Real.sqrt (‖(y.1 w : w.Completion)‖ ^ 2)) :=
    continuous_const.mul (Real.continuous_sqrt.comp ht)
  exact ht.mul (KThird_continuousOn.comp_continuous harg (fun y =>
    mul_pos (P.scale_pos w) (Real.sqrt_pos.mpr
      (sq_pos_of_pos (norm_pos_iff.mpr (y.1 w).ne_zero)))))

lemma axis_radial_integrable (c : ℝ) (hc : 0 < c) (s : ℂ) (hs : -(5/6 : ℝ) < s.re) :
    Integrable (fun t : PositiveAxis => (thirdBesselRadialProfile c t.val : ℂ) * (t.val : ℂ)^s)
      positiveHaar := by
  let g := fun t : ℝ => (thirdBesselRadialProfile c t : ℂ) * (t : ℂ)^s
  change Integrable (g ∘ Subtype.val) positiveHaar
  have he : MeasurableEmbedding (Subtype.val : PositiveAxis → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  rw [← he.integrable_map_iff,
    positiveHaar_map_val, restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hi := radial_integrable c hc s hs
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [g, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le),
    Complex.real_smul, div_eq_mul_inv, mul_comm, mul_left_comm]

lemma axis_radial_mellin (c : ℝ) (hc : 0 < c) (s : ℂ) (hs : -(5/6 : ℝ) < s.re) :
    (∫ t : PositiveAxis, (thirdBesselRadialProfile c t.val : ℂ) * (t.val : ℂ)^s ∂positiveHaar) =
      (2 / c^2 : ℝ) * (4 / c^2 : ℝ)^ (s : ℂ) * Complex.Gamma (s+5/6) * Complex.Gamma (s+7/6) := by
  have he : MeasurableEmbedding (Subtype.val : PositiveAxis → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  rw [← he.integral_map (g := fun t : ℝ => (thirdBesselRadialProfile c t : ℂ) * (t : ℂ)^s),
    positiveHaar_map_val, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  convert thirdBesselRadialProfile_mellin c hc s hs using 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le), smul_eq_mul, Complex.real_smul]
  ring

lemma norm_sq_sqrtUnit (A : SArithmeticData F) (w : InfinitePlace F) (x : PositiveAxis) :
    ‖(sqrtUnit A w x : w.Completion)‖ ^ 2 = x.val := by
  have h := (InfinitePlace.Completion.isometry_extensionEmbedding w).dist_eq
    (sqrtUnit A w x : w.Completion) 0
  have he : InfinitePlace.Completion.extensionEmbedding w (sqrtUnit A w x : w.Completion) =
      (Real.sqrt x.val : ℂ) := by
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w))
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm
        (Real.sqrt x.val : ℂ)) = _
    exact RingEquiv.apply_symm_apply _ _
  simp only [map_zero, dist_zero_right, he] at h
  rw [← h]
  simp [abs_of_pos (Real.sqrt_pos.mpr x.property), Real.sq_sqrt x.property.le]

lemma polarUnit_norm_sq (A : SArithmeticData F) (w : InfinitePlace F) (p : PositiveAxis × Circle) :
    ‖(polarUnit A w p : w.Completion)‖ ^ 2 = p.1.val := by
  rw [polarUnit, Units.val_mul, norm_mul, mul_pow, norm_sq_sqrtUnit]
  have h := (InfinitePlace.Completion.isometry_extensionEmbedding w).dist_eq
    ((Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (A.complex_place w)).symm.toMonoidHom p.2.toUnits : w.Completionˣ) : w.Completion) 0
  have he : InfinitePlace.Completion.extensionEmbedding w
      ((Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (A.complex_place w)).symm.toMonoidHom p.2.toUnits : w.Completionˣ) : w.Completion) = (p.2 : ℂ) := by
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w))
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm (p.2 : ℂ)) = _
    exact RingEquiv.apply_symm_apply _ _
  simp only [map_zero, dist_zero_right, he, Circle.norm_coe] at h
  rw [← h]; simp

lemma arch_integrable (A : SArithmeticData F) (w : InfinitePlace F)
    (ν : Measure Circle) [ν.IsHaarMeasure] (c : ℝ) (hc : 0 < c)
    (s : ℂ) (hs : -(5/6 : ℝ) < s.re) :
    Integrable (fun z : w.Completionˣ =>
      (thirdBesselRadialProfile c (‖(z : w.Completion)‖ ^ 2) : ℂ) *
        ((‖(z : w.Completion)‖ ^ 2 : ℝ) : ℂ)^s) (archHaar A w ν) := by
  have hp : polarUnit A w = polarEquiv A w := funext (fun p => (polarEquiv_eq A w p).symm)
  unfold archHaar
  rw [hp]
  apply (polarEquiv A w).toHomeomorph.measurableEmbedding.integrable_map_iff.mpr
  change Integrable (fun p : PA × Circle =>
    (thirdBesselRadialProfile c (‖(polarEquiv A w p : w.Completion)‖ ^ 2) : ℂ) *
      ((‖(polarEquiv A w p : w.Completion)‖ ^ 2 : ℝ) : ℂ)^s) _
  simp_rw [polarEquiv_eq, polarUnit_norm_sq]
  exact (axis_radial_integrable c hc s hs).comp_fst (ν := ν)

lemma arch_mellin (A : SArithmeticData F) (w : InfinitePlace F)
    (ν : Measure Circle) [ν.IsHaarMeasure] (c : ℝ) (hc : 0 < c)
    (s : ℂ) (hs : -(5/6 : ℝ) < s.re) :
    (∫ z : w.Completionˣ, (thirdBesselRadialProfile c (‖(z : w.Completion)‖ ^ 2) : ℂ) *
      ((‖(z : w.Completion)‖ ^ 2 : ℝ) : ℂ)^s ∂archHaar A w ν) =
      (ν Set.univ).toReal * (2 / c^2 : ℝ) * (4 / c^2 : ℝ)^(s : ℂ) *
        (Complex.Gamma (s+5/6) * Complex.Gamma (s+7/6)) := by
  have hp : polarUnit A w = polarEquiv A w := funext (fun p => (polarEquiv_eq A w p).symm)
  unfold archHaar
  rw [hp]
  have ht : (⇑(polarEquiv A w)) = ⇑(polarEquiv A w).toHomeomorph := rfl
  rw [ht, (polarEquiv A w).toHomeomorph.measurableEmbedding.integral_map]
  change (∫ p : PA × Circle,
    (thirdBesselRadialProfile c (‖(polarEquiv A w p : w.Completion)‖ ^ 2) : ℂ) *
      ((‖(polarEquiv A w p : w.Completion)‖ ^ 2 : ℝ) : ℂ)^s ∂_) = _
  simp_rw [polarEquiv_eq, polarUnit_norm_sq]
  change (∫ p : PA × Circle, (fun t : PA =>
    (thirdBesselRadialProfile c t.val : ℂ) * (t.val : ℂ)^s) p.1 ∂_) = _
  rw [integral_fun_fst (μ := positiveHaar) (ν := ν)
    (fun t : PA => (thirdBesselRadialProfile c t.val : ℂ) * (t.val : ℂ)^s),
    axis_radial_mellin c hc s hs]
  simp only [smul_eq_mul, Complex.real_smul, measureReal_def]
  ring

private lemma ofReal_prod_cpow {ι : Type*} (t : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (s : ℂ) :
    ((∏ i ∈ t, a i : ℝ) : ℂ)^s = ∏ i ∈ t, (a i : ℂ)^s := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (ha i) (Finset.prod_nonneg (fun j _ => ha j)),
      ih, Finset.prod_insert hi]

theorem global_mellin (N : TraceHaarTransport R) (P : Packet R Q)
    (s : ℂ) (hs : -(5/6 : ℝ) < s.re) :
    Integrable (fun y : R.A.G => (radial P y : ℂ) * (R.A.norm y : ℂ)^s) N.groupHaar ∧
    (∫ y : R.A.G, (radial P y : ℂ) * (R.A.norm y : ℂ)^s ∂N.groupHaar) =
      (polarC0 N P : ℂ) * (P.A₀ : ℂ)^s *
        (Complex.Gamma (s+5/6) * Complex.Gamma (s+7/6))^Fintype.card (InfinitePlace F) := by
  letI := N.finiteMultHaar_isHaar
  letI := N.angularHaar_isHaar
  let a := fun z : ((w : InfinitePlace F) → w.Completionˣ) => ∏ w,
    (thirdBesselRadialProfile (P.scale w) (‖(z w : w.Completion)‖ ^ 2) : ℂ) *
      ((‖(z w : w.Completion)‖ ^ 2 : ℝ) : ℂ)^s
  let b := fun z : ((p : R.A.Sf) → (p.val.adicCompletion F)ˣ) => ∏ p,
    (P.cutoff p : Set _).indicator (fun _ => (1 : ℂ)) (z p)
  have heq (y : R.A.G) : (radial P y : ℂ) * (R.A.norm y : ℂ)^s = a y.1 * b y.2 := by
    by_cases hmem : ∀ p : R.A.Sf, y.2 p ∈ P.cutoff p
    · have hb : b y.2 = 1 := Finset.prod_eq_one (fun p _ => Set.indicator_of_mem (hmem p) _)
      have hfin : (∏ p : R.A.Sf, ‖(y.2 p : p.val.adicCompletion F)‖) = 1 :=
        Finset.prod_eq_one (fun p _ => compact_subgroup_norm_one _ (P.cutoff_compact p) _ (hmem p))
      simp only [radial, if_pos hmem, one_mul, SArithmeticData.norm, hfin, mul_one, hb]
      rw [ofReal_prod_cpow]
      · simp [a, Finset.prod_mul_distrib, Complex.ofReal_prod]
      · intro w; positivity
    · obtain ⟨p, hp⟩ := not_forall.mp hmem
      have hb : b y.2 = 0 := Finset.prod_eq_zero (Finset.mem_univ p) (Set.indicator_of_notMem hp _)
      rw [radial, if_neg hmem, zero_mul, Complex.ofReal_zero, zero_mul, hb, mul_zero]
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (R.A.complex_place w)).toHomeomorph.secondCountableTopology
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completionˣ :=
    fun w => Units.isEmbedding_val₀.secondCountableTopology
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : ∀ p : R.A.Sf, TopologicalSpace.SeparableSpace (p.val.adicCompletion F) :=
    fun p => TopologicalSpace.SeparableSpace.of_denseRange _ (p.val.denseRange_algebraMap F)
  letI : ∀ p : R.A.Sf, SecondCountableTopology (p.val.adicCompletion F) := fun p => inferInstance
  letI : ∀ p : R.A.Sf, SecondCountableTopology (p.val.adicCompletion F)ˣ :=
    fun p => Units.isEmbedding_val₀.secondCountableTopology
  letI : ∀ w : InfinitePlace F, LocallyCompactSpace w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (R.A.complex_place w)).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have ha : Integrable a (Measure.pi (fun w => archHaar R.A w (N.angularHaar w))) :=
    Integrable.fintype_prod_dep (fun w => arch_integrable R.A w _ _ (P.scale_pos w) s hs)
  have hb : Integrable b (Measure.pi N.finiteMultHaar) := by
    apply Integrable.fintype_prod_dep
    intro p
    exact (integrable_indicator_iff (P.cutoff_open p).measurableSet).mpr
      (integrableOn_const (C := (1 : ℂ)) (μ := N.finiteMultHaar p) (P.cutoff_compact p).measure_ne_top)
  rw [N.polar_transport]
  unfold productHaar
  rw [groupMeasurableSpace_eq_prod R.A, Measure.map_id']
  simp_rw [heq]
  refine ⟨ha.mul_prod hb, ?_⟩
  rw [integral_prod_mul]
  unfold a b
  rw [integral_fintype_prod_eq_prod (fun (w : InfinitePlace F) (z : w.Completionˣ) =>
      (thirdBesselRadialProfile (P.scale w) (‖(z : w.Completion)‖ ^ 2) : ℂ) *
        ((‖(z : w.Completion)‖ ^ 2 : ℝ) : ℂ)^s),
    integral_fintype_prod_eq_prod (fun (p : R.A.Sf) (z : (p.val.adicCompletion F)ˣ) =>
      (P.cutoff p : Set _).indicator (fun _ => (1 : ℂ)) z)]
  simp_rw [arch_mellin R.A _ _ _ (P.scale_pos _) s hs,
    integral_indicator_const (μ := N.finiteMultHaar _) (1 : ℂ) (P.cutoff_open _).measurableSet]
  simp only [measureReal_def, Complex.real_smul, mul_one]
  unfold polarC0 Packet.A₀
  rw [ofReal_prod_cpow _ _ (fun w => (div_pos (by norm_num) (sq_pos_of_pos (P.scale_pos w))).le)]
  simp only [Complex.ofReal_mul, Complex.ofReal_prod]
  rw [← Finset.card_univ,
    ← Finset.prod_const (Complex.Gamma (s+5/6) * Complex.Gamma (s+7/6))]
  simp only [Finset.prod_mul_distrib]
  ring
end DedekindZetaZeroFree.GaussianSmoothing

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.BesselSheets
section






set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.GaussianSmoothing
open MomentSources ThetaProfileHaarSheets
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

lemma bessel_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : KThird b ≤ KThird a := by
  rw [KThird_eq_integral _ (ha.trans_le hab), KThird_eq_integral _ ha]
  apply integral_mono (thirdBesselSchlafliIntegrand_integrable b (ha.trans_le hab))
    (thirdBesselSchlafliIntegrand_integrable a ha)
  intro u
  unfold thirdBesselSchlafliIntegrand
  apply mul_le_mul_of_nonneg_right _ (Real.cosh_pos _).le
  apply Real.exp_le_exp.mpr
  nlinarith [Real.cosh_pos u]

lemma profile_scale_le (c a b t : ℝ) (hc : 0 < c) (ha : 0 < a)
    (hab : a ≤ b) (ht : 0 < t) :
    thirdBesselRadialProfile c (b*t) ≤ (b/a) * thirdBesselRadialProfile c (a*t) := by
  have hk : KThird (c * Real.sqrt (b*t)) ≤ KThird (c * Real.sqrt (a*t)) := by
    apply bessel_antitone (mul_pos hc (Real.sqrt_pos.mpr (mul_pos ha ht)))
    gcongr
  unfold thirdBesselRadialProfile
  calc
    _ ≤ (b*t) * KThird (c * Real.sqrt (a*t)) :=
      mul_le_mul_of_nonneg_left hk (mul_pos (ha.trans_le hab) ht).le
    _ = _ := by field_simp

lemma section_norm_sq (A : SArithmeticData F) (w v : InfinitePlace F)
    (x : PositiveAxis) (z : A.G) :
    ‖((normSection A w x * z).1 v : v.Completion)‖ ^ 2 =
      (if v = w then x.val else 1) * ‖(z.1 v : v.Completion)‖ ^ 2 := by
  simp only [Prod.fst_mul, Pi.mul_apply, Units.val_mul, norm_mul, mul_pow]
  by_cases hv : v = w
  · subst v
    simp [normSection, norm_sq_sqrtUnit]
  · simp [normSection_at_other_place A w v hv, hv]

lemma radial_section_le (P : Packet R Q) (w : InfinitePlace F)
    (x y : PositiveAxis) (hxy : x.val ≤ y.val) (z : R.A.G) :
    radial P (normSection R.A w y * z) ≤ (y.val/x.val) * radial P (normSection R.A w x * z) := by
  have hfin (a : PositiveAxis) : (normSection R.A w a * z).2 = z.2 := by
    simp [normSection]
  unfold radial
  simp_rw [hfin, section_norm_sq]
  rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem (Finset.mem_univ w),
    Finset.prod_eq_mul_prod_diff_singleton_of_mem (Finset.mem_univ w)]
  simp only [ite_true]
  have heq : (∏ v ∈ Finset.univ \ {w}, thirdBesselRadialProfile (P.scale v)
      ((if v = w then y.val else 1) * ‖(z.1 v : v.Completion)‖ ^ 2)) =
    ∏ v ∈ Finset.univ \ {w}, thirdBesselRadialProfile (P.scale v)
      ((if v = w then x.val else 1) * ‖(z.1 v : v.Completion)‖ ^ 2) := by
    apply Finset.prod_congr rfl
    intro v hv
    have hne : v ≠ w := (Finset.mem_sdiff.mp hv).2 ∘ Finset.mem_singleton.mpr
    simp [hne]
  rw [heq]
  have hrest : 0 ≤ ∏ v ∈ Finset.univ \ {w}, thirdBesselRadialProfile (P.scale v)
      ((if v = w then x.val else 1) * ‖(z.1 v : v.Completion)‖ ^ 2) := by
    apply Finset.prod_nonneg
    intro v hv
    have ht : 0 < (if v = w then x.val else 1) * ‖(z.1 v : v.Completion)‖ ^ 2 := by
      apply mul_pos
      · split_ifs
        · exact x.property
        · exact zero_lt_one
      · exact sq_pos_of_pos (norm_pos_iff.mpr (z.1 v).ne_zero)
    exact (mul_pos ht (KThird_pos _ (mul_pos (P.scale_pos v) (Real.sqrt_pos.mpr ht)))).le
  have hb := profile_scale_le (P.scale w) x.val y.val (‖(z.1 w : w.Completion)‖ ^ 2)
    (P.scale_pos w) x.property hxy (sq_pos_of_pos (norm_pos_iff.mpr (z.1 w).ne_zero))
  have hi : 0 ≤ (if ∀ p : R.A.Sf, z.2 p ∈ P.cutoff p then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  calc
    _ ≤ (if ∀ p : R.A.Sf, z.2 p ∈ P.cutoff p then (1 : ℝ) else 0) *
      (((y.val/x.val) * thirdBesselRadialProfile (P.scale w)
        (x.val * ‖(z.1 w : w.Completion)‖ ^ 2)) * _) := by gcongr
    _ = _ := by ring

def sheet (N : TraceHaarTransport R) (P : Packet R Q) (x : PositiveAxis) : ℝ :=
  ∫ z : R.A.G1, radial P (normSection R.A P.v₀ x * z.val) ∂probeHaar R

lemma global_radial_integrable (N : TraceHaarTransport R) (P : Packet R Q) :
    Integrable (radial P) N.groupHaar := by
  have h := Complex.reCLM.integrable_comp ((global_mellin N P 0 (by norm_num)).1)
  simpa using h

theorem sheet_integrable (N : TraceHaarTransport R) (P : Packet R Q) (x : PositiveAxis) :
    Integrable (fun z : R.A.G1 => radial P (normSection R.A P.v₀ x * z.val)) (probeHaar R) := by
  letI := N.groupHaar_isHaar
  have hae := (integral_disintegration R.A P.v₀ N.groupHaar
    (fun y => (radial P y : ℂ)) (Complex.ofRealCLM.integrable_comp (global_radial_integrable N P))).1
  have hker (a : PositiveAxis) :
    Integrable (fun y : Sheet R.A a => radial P y.val) (sheetHaar R.A P.v₀ N.groupHaar a) ↔
    Integrable (fun z : R.A.G1 => radial P (normSection R.A P.v₀ a * z.val)) (probeHaar R) := by
    rw [← kernelHaar_eq_probe N P.v₀]
    exact (sheetTranslation R.A P.v₀ a).toMeasurableEquiv.measurableEmbedding.integrable_map_iff
  let t : Set PositiveAxis := {y | y.val < x.val}
  have ht : IsOpen t := isOpen_lt continuous_subtype_val continuous_const
  have hne : t.Nonempty := ⟨⟨x.val/2, half_pos x.property⟩, by dsimp [t]; linarith [x.property]⟩
  obtain ⟨a, ha, hint⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ht.measure_ne_zero positiveHaar hne) (ae_restrict_of_ae hae)
  have hintR := Complex.reCLM.integrable_comp hint
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hintR
  have hi := (hker a).mp hintR
  refine (hi.const_mul (x.val/a.val)).mono'
    (((continuous_radial P).comp (sheetTranslation R.A P.v₀ x).continuous.subtype_val).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (radial_nonneg P _)]
  exact radial_section_le P P.v₀ a x (le_of_lt ha) z.val

theorem sheet_pos (N : TraceHaarTransport R) (P : Packet R Q) (x : PositiveAxis) :
    0 < sheet N P x := by
  letI := probeHaar_isHaar R
  have hc : Continuous (fun z : R.A.G1 => radial P (normSection R.A P.v₀ x * z.val)) :=
    (continuous_radial P).comp (sheetTranslation R.A P.v₀ x).continuous.subtype_val
  have hpos : 0 < radial P (normSection R.A P.v₀ x * (1 : R.A.G1).val) := by
    rw [Subgroup.coe_one, mul_one]
    unfold radial
    have hcut : ∀ p : R.A.Sf, (normSection R.A P.v₀ x).2 p ∈ P.cutoff p := by
      intro p
      rw [normSection_at_finite_place]
      exact (P.cutoff p).one_mem
    rw [if_pos hcut, one_mul]
    apply Finset.prod_pos
    intro w _
    have ht : 0 < ‖((normSection R.A P.v₀ x).1 w : w.Completion)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr ((normSection R.A P.v₀ x).1 w).ne_zero)
    exact mul_pos ht (KThird_pos _ (mul_pos (P.scale_pos w) (Real.sqrt_pos.mpr ht)))
  exact integral_pos_of_integrable_nonneg_nonzero hc (sheet_integrable N P x)
    (fun z => radial_nonneg P _) hpos.ne'

theorem positiveSheet_eq (N : TraceHaarTransport R) (P : Packet R Q) :
    P.positiveSheet = sheet N P := by
  funext x
  rw [sheet, integral_uniform_eq N P.v₀ x (radial P) (sheet_integrable N P x),
    probeHaar_integral]
  rfl

theorem positive_sheet_integrable (N : TraceHaarTransport R) (P : Packet R Q) (x : PositiveAxis) :
    letI : MeasurableSpace R.A.G1 := borel _
    Integrable (fun z : R.A.G1 =>
      let y := z.val * R.A.radialSection x.val x.property
      (if ∀ p : R.A.Sf, y.2 p ∈ P.cutoff p then 1 else 0) *
        ∏ w : InfinitePlace F, ‖(y.1 w : w.Completion)‖ ^ 2 *
          KThird (P.scale w * Real.sqrt (‖(y.1 w : w.Completion)‖ ^ 2))) R.probe.domain.measure := by
  exact (probeHaar_integrable _).mp
    ((integrable_uniform_iff N P.v₀ x (radial P)).mp (sheet_integrable N P x))

theorem continuous_sheet (N : TraceHaarTransport R) (P : Packet R Q) : Continuous (sheet N P) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  let a : PositiveAxis := ⟨x₀.val/2, half_pos x₀.property⟩
  have ha : a.val < x₀.val := by dsimp [a]; linarith [x₀.property]
  refine continuousAt_of_dominated
    (bound := fun z : R.A.G1 => (2*x₀.val/a.val) * radial P (normSection R.A P.v₀ a * z.val)) ?_ ?_ ?_ ?_
  · filter_upwards with x
    exact ((continuous_radial P).comp (sheetTranslation R.A P.v₀ x).continuous.subtype_val).aestronglyMeasurable
  · have hlo : ∀ᶠ x : PositiveAxis in 𝓝 x₀, a.val < x.val :=
      continuous_subtype_val.continuousAt.eventually (Ioi_mem_nhds ha)
    have hup : ∀ᶠ x : PositiveAxis in 𝓝 x₀, x.val < 2*x₀.val :=
      continuous_subtype_val.continuousAt.eventually (Iio_mem_nhds (by linarith [x₀.property]))
    filter_upwards [hlo, hup] with x hx hx'
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (radial_nonneg P _)]
    refine (radial_section_le P P.v₀ a x hx.le z.val).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hx'.le a.property.le) (radial_nonneg P _)
  · exact (sheet_integrable N P a).const_mul _
  · filter_upwards with z
    exact ((continuous_radial P).comp
      ((normSplit R.A P.v₀).continuous.comp (continuous_id.prodMk continuous_const))).continuousAt

theorem sheet_mellin (N : TraceHaarTransport R) (P : Packet R Q)
    (s : ℂ) (hs : -(5/6 : ℝ) < s.re) :
    Integrable (fun x : PositiveAxis => (P.positiveSheet x : ℂ) * (x.val : ℂ)^s) positiveHaar ∧
    (∫ x : PositiveAxis, (P.positiveSheet x : ℂ) * (x.val : ℂ)^s ∂positiveHaar) =
      (polarC0 N P : ℂ) * (P.A₀ : ℂ)^s *
        (Complex.Gamma (s+5/6) * Complex.Gamma (s+7/6))^Fintype.card (InfinitePlace F) := by
  letI := N.groupHaar_isHaar
  have h := global_mellin N P s hs
  have hd := integral_disintegration R.A P.v₀ N.groupHaar
    (fun y => (radial P y : ℂ) * (R.A.norm y : ℂ)^s) h.1
  have heq (x : PositiveAxis) :
    (∫ y : Sheet R.A x, (radial P y.val : ℂ) * (R.A.norm y.val : ℂ)^s
      ∂sheetHaar R.A P.v₀ N.groupHaar x) = (P.positiveSheet x : ℂ) * (x.val : ℂ)^s := by
    simp_rw [show ∀ y : Sheet R.A x, R.A.norm y.val = x.val from fun y => y.property]
    rw [integral_mul_const]
    congr 1
    rw [integral_complex_ofReal (f := fun y : Sheet R.A x => radial P y.val)]
    congr 1
    have ht := (sheetTranslation R.A P.v₀ x).toMeasurableEquiv.measurableEmbedding.integral_map
      (μ := kernelHaar R.A P.v₀ N.groupHaar) (fun y : Sheet R.A x => radial P y.val)
    change (∫ y : Sheet R.A x, radial P y.val ∂sheetHaar R.A P.v₀ N.groupHaar x) = _
    calc
      _ = ∫ z : R.A.G1, radial P (normSection R.A P.v₀ x * z.val)
          ∂kernelHaar R.A P.v₀ N.groupHaar := ht
      _ = P.positiveSheet x := by
        rw [kernelHaar_eq_probe N P.v₀, positiveSheet_eq N P]
        rfl
  simp_rw [heq] at hd
  exact ⟨hd.2.1, hd.2.2.symm.trans h.2⟩

theorem C0_exact (N : TraceHaarTransport R) (P : Packet R Q) : P.C₀ = polarC0 N P := by
  have h := congrArg Complex.re ((sheet_mellin N P 0 (by norm_num)).2)
  simp only [Complex.cpow_zero, mul_one, zero_add] at h
  rw [integral_complex_ofReal (f := P.positiveSheet), Complex.ofReal_re] at h
  have hg1 : Complex.Gamma (5/6) = (Real.Gamma (5/6) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; norm_num
  have hg2 : Complex.Gamma (7/6) = (Real.Gamma (7/6) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; norm_num
  rw [hg1, hg2, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re] at h
  have hn : (Real.Gamma (5/6) * Real.Gamma (7/6))^Fintype.card (InfinitePlace F) ≠ 0 := by
    exact (pow_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) _).ne'
  unfold Packet.C₀
  rw [h, mul_div_cancel_right₀ _ hn]
end DedekindZetaZeroFree.GaussianSmoothing

end

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.Integration.FiniteAlmostEverywherePartitions
section






namespace DedekindZetaZeroFree.KPCubeAverageError

open MeasureTheory

theorem integral_finite_ae_partition {α I : Type*} [MeasurableSpace α] [Fintype I]
    (μ : Measure α) (Q : Set α) (C : I → Set α)
    (hC : ∀ i, MeasurableSet (C i)) (hsub : ∀ i, C i ⊆ Q)
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hcover : ∀ᵐ x ∂μ, x ∈ Q ↔ x ∈ ⋃ i, C i)
    (g : α → ℝ) (hg : Integrable g (μ.restrict Q)) :
    ∑ i, ∫ x in C i, g x ∂μ = ∫ x in Q, g x ∂μ := by
  classical
  have hUC : (⋃ i, C i) =ᵐ[μ] Q := by
    filter_upwards [hcover] with x hx using hx.symm
  have hunion := integral_iUnion_fintype (μ := μ) (s := C) (f := g) hC hdisj
    (fun i => IntegrableOn.mono_set (f := g) hg (hsub i))
  rw [← hunion, setIntegral_congr_set hUC]

end DedekindZetaZeroFree.KPCubeAverageError

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Cubes.CellAverageError
section







namespace DedekindZetaZeroFree
namespace KPCubeAverage

open MeasureTheory
open scoped ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cube (n : ℕ) (a : ℝ) : Set (Space n) :=
  {x | ∀ j, -a ≤ x j ∧ x j ≤ a}

noncomputable def cubeMeasure (n : ℕ) (a : ℝ) : Measure (Space n) :=
  volume.restrict (cube n a)

noncomputable abbrev CubeLp (n : ℕ) (a : ℝ) := Lp ℂ 2 (cubeMeasure n a)

abbrev CellIndex (n m : ℕ) := Fin n → Fin m

noncomputable def side (a : ℝ) (m : ℕ) : ℝ := 2 * a / m

noncomputable def cell (n : ℕ) (a : ℝ) (m : ℕ)
    (i : CellIndex n m) : Set (Space n) :=
  {x | ∀ j, -a + (i j : ℝ) * side a m ≤ x j ∧
    x j < -a + ((i j : ℝ) + 1) * side a m}

theorem cube_isCompact (n : ℕ) (a : ℝ) : IsCompact (cube n a) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have h : IsCompact {x : Fin n → ℝ | ∀ j, x j ∈ Set.Icc (-a) a} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  convert h.image e.symm.continuous using 1
  ext x
  constructor
  · intro hx
    exact ⟨e x, hx, e.symm_apply_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem cell_measurable (n : ℕ) (a : ℝ) (m : ℕ) (i : CellIndex n m) :
    MeasurableSet (cell n a m i) := by
  have h : MeasurableSet (⋂ j : Fin n, {x : Space n |
    -a + (i j : ℝ) * side a m ≤ x j ∧
      x j < -a + ((i j : ℝ) + 1) * side a m}) := MeasurableSet.iInter (fun j : Fin n =>
    (measurableSet_le measurable_const (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable).inter
      (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable measurable_const))
  simpa only [cell, Set.setOf_forall] using h

theorem cell_measure_ne_top (n : ℕ) (a : ℝ) (m : ℕ) (i : CellIndex n m) :
    cubeMeasure n a (cell n a m i) ≠ ⊤ := by
  change (volume.restrict (cube n a)) (cell n a m i) ≠ ⊤
  rw [Measure.restrict_apply (cell_measurable n a m i)]
  exact ne_top_of_le_ne_top ((cube_isCompact n a).measure_ne_top (μ := volume))
    (measure_mono Set.inter_subset_right)

private theorem cell_subset_cube (n : ℕ) (a : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) (i : CellIndex n m) : cell n a m i ⊆ cube n a := by
  intro x hx j
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hs : 0 < side a m := div_pos (by linarith) hmR
  have hmul : (m : ℝ) * side a m = 2 * a := by
    dsimp [side]
    field_simp
  have hi0 : (0 : ℝ) ≤ (i j : ℝ) := by positivity
  have hi1 : (i j : ℝ) + 1 ≤ m := by exact_mod_cast (i j).is_lt
  constructor
  · exact le_trans (by nlinarith) (hx j).1
  · have hh := (hx j).2
    nlinarith [mul_le_mul_of_nonneg_right hi1 (le_of_lt hs)]

private theorem cells_disjoint (n : ℕ) (a : ℝ) (ha : 0 < a) (m : ℕ) (hm : 1 ≤ m) :
    Pairwise (fun i j : CellIndex n m => Disjoint (cell n a m i) (cell n a m j)) := by
  intro i k hik
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hik
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hs : 0 < side a m := div_pos (by linarith) hmR
  apply Set.disjoint_left.mpr
  intro x hxi hxk
  have hi := hxi j
  have hk := hxk j
  rcases lt_or_gt_of_ne hj with h | h
  · have h' : (i j : ℝ) + 1 ≤ (k j : ℝ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hs.le]
  · have h' : (k j : ℝ) + 1 ≤ (i j : ℝ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hs.le]

private theorem interval_cell (a : ℝ) (ha : 0 < a) (m : ℕ) (hm : 1 ≤ m)
    (x : ℝ) (hx : -a ≤ x ∧ x < a) :
    ∃ i : Fin m, -a + (i : ℝ) * side a m ≤ x ∧ x < -a + ((i : ℝ) + 1) * side a m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hs : 0 < side a m := div_pos (by linarith) hmR
  have hmul : (m : ℝ) * side a m = 2 * a := by dsimp [side]; field_simp
  have ht : 0 ≤ (x + a) / side a m := div_nonneg (by linarith [hx.1]) hs.le
  have hlt : (x + a) / side a m < m := (div_lt_iff₀ hs).2 (by linarith [hx.2])
  refine ⟨⟨Nat.floor ((x + a) / side a m), (Nat.floor_lt ht).2 hlt⟩, ?_, ?_⟩
  · have hh := (le_div_iff₀ hs).1 (Nat.floor_le ht)
    dsimp only
    linarith
  · have hh := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one ((x + a) / side a m))
    dsimp only
    linarith

theorem cell_partition (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (CellIndex n m) = m ^ n ∧
    (∀ i, cell n a m i ⊆ cube n a) ∧
    Pairwise (fun i j : CellIndex n m => Disjoint (cell n a m i) (cell n a m j)) ∧
    (∀ᵐ x ∂(volume : Measure (Space n)),
      x ∈ cube n a ↔ x ∈ ⋃ i : CellIndex n m, cell n a m i) ∧
    ∀ i : CellIndex n m,
      volume (cell n a m i) = ENNReal.ofReal (side a m ^ n) ∧
      cubeMeasure n a (cell n a m i) = volume (cell n a m i) := by
  classical
  refine ⟨by simp [CellIndex], cell_subset_cube n a ha m hm,
    cells_disjoint n a ha m hm, ?_, ?_⟩
  · have hpi : (Set.univ.pi (fun _ : Fin n => Set.Ico (-a) a)) =ᵐ[volume]
        Set.Icc (fun _ : Fin n => -a) (fun _ : Fin n => a) :=
      Measure.univ_pi_Ico_ae_eq_Icc
    have he := (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae hpi
    filter_upwards [he] with x hx
    have hx' : (∀ j, -a ≤ x j ∧ x j < a) ↔ x ∈ cube n a := by
      simpa only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico, Set.mem_Icc,
        Pi.le_def, cube, Set.mem_setOf_eq, forall_and] using hx
    constructor
    · intro hxc
      have hc := hx'.2 hxc
      choose i hi using fun j => interval_cell a ha m hm (x j) (hc j)
      exact Set.mem_iUnion.2 ⟨i, hi⟩
    · intro hxc
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hxc
      exact cell_subset_cube n a ha m hm i hi
  · intro i
    refine ⟨?_, ?_⟩
    · have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
      have hs : 0 ≤ side a m := (div_pos (by linarith) hmR).le
      have hset : cell n a m i = WithLp.ofLp ⁻¹' (Set.univ.pi (fun j : Fin n =>
          Set.Ico (-a + (i j : ℝ) * side a m) (-a + ((i j : ℝ) + 1) * side a m))) := by
        ext x
        simp [cell]
      rw [hset, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
        ((MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet),
        Real.volume_pi_Ico]
      have hd : ∀ j : Fin n, (-a + ((i j : ℝ) + 1) * side a m) -
          (-a + (i j : ℝ) * side a m) = side a m := by intro j; ring
      simp_rw [hd]
      simp [ENNReal.ofReal_pow hs]
    · change (volume.restrict (cube n a)) (cell n a m i) = _
      rw [Measure.restrict_apply (cell_measurable n a m i),
        Set.inter_eq_left.mpr (cell_subset_cube n a ha m hm i)]

noncomputable def cellIndicator (n : ℕ) (a : ℝ) (m : ℕ) (i : CellIndex n m) :
    CubeLp n a :=
  indicatorConstLp 2 (cell_measurable n a m i) (cell_measure_ne_top n a m i) (1 : ℂ)

noncomputable def averageOfCells {n : ℕ} {a : ℝ} {I : Type*} [Fintype I]
    (C : I → Set (Space n)) (hC : ∀ i, MeasurableSet (C i))
    (hfin : ∀ i, cubeMeasure n a (C i) ≠ ⊤) : CubeLp n a →L[ℂ] CubeLp n a :=
  ∑ i, let e : CubeLp n a := indicatorConstLp 2 (hC i) (hfin i) (1 : ℂ)
       (((cubeMeasure n a (C i)).toReal : ℂ)⁻¹) • (innerSL ℂ e).smulRight e

noncomputable def average (n : ℕ) (a : ℝ) (m : ℕ) :
    CubeLp n a →L[ℂ] CubeLp n a :=
  averageOfCells (cell n a m) (cell_measurable n a m) (cell_measure_ne_top n a m)

private theorem average_apply (n : ℕ) (a : ℝ) (m : ℕ) (f : CubeLp n a) :
    average n a m f = ∑ i : CellIndex n m,
      (((cubeMeasure n a (cell n a m i)).toReal : ℂ)⁻¹ *
        inner ℂ (cellIndicator n a m i) f) • cellIndicator n a m i := by
  simp [average, averageOfCells, cellIndicator, innerSL_apply_apply, smul_smul]

theorem average_cell_value (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) (f : CubeLp n a) (i : CellIndex n m) :
    (∀ᵐ x ∂(volume.restrict (cell n a m i)),
      average n a m f x =
        ((volume (cell n a m i)).toReal : ℂ)⁻¹ *
          ∫ y in cell n a m i, f y ∂volume) := by
  classical
  let c : CellIndex n m → ℂ := fun k =>
    (((cubeMeasure n a (cell n a m k)).toReal : ℂ)⁻¹ *
      inner ℂ (cellIndicator n a m k) f)
  have hle : volume.restrict (cell n a m i) ≤ cubeMeasure n a :=
    Measure.restrict_mono (cell_subset_cube n a ha m hm i) le_rfl
  have hsum := (Lp.coeFn_finsetSum Finset.univ
    (fun k => c k • cellIndicator n a m k)).filter_mono (ae_mono hle)
  have hsmul : ∀ᵐ x ∂(volume.restrict (cell n a m i)), ∀ k : CellIndex n m,
      (c k • cellIndicator n a m k : CubeLp n a) x = c k *
        (cell n a m k).indicator (fun _ => (1 : ℂ)) x := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [(Lp.coeFn_smul (c k) (cellIndicator n a m k)).filter_mono (ae_mono hle),
      (indicatorConstLp_coeFn (p := 2) (hs := cell_measurable n a m k)
        (hμs := cell_measure_ne_top n a m k) (c := (1 : ℂ))).filter_mono (ae_mono hle)] with x hx hy
    rw [hx]
    change c k * (cellIndicator n a m k) x = _
    rw [show (cellIndicator n a m k) x = _ from hy]
  have hci : c i = ((volume (cell n a m i)).toReal : ℂ)⁻¹ *
      ∫ y in cell n a m i, f y ∂volume := by
    dsimp [c]
    rw [cellIndicator, L2.inner_indicatorConstLp_one]
    simp only [cubeMeasure, Measure.restrict_restrict_of_subset (cell_subset_cube n a ha m hm i),
      Measure.restrict_apply (cell_measurable n a m i),
      Set.inter_eq_left.mpr (cell_subset_cube n a ha m hm i)]
  filter_upwards [hsum, hsmul, ae_restrict_mem (cell_measurable n a m i)] with x hx hy hxi
  rw [average_apply]
  change (∑ k, c k • cellIndicator n a m k : CubeLp n a) x = _
  rw [hx]
  simp only [Finset.sum_apply]
  simp_rw [hy]
  rw [Finset.sum_eq_single i]
  · simpa [Set.indicator_of_mem hxi] using hci
  · intro k hk hki
    have hxk : x ∉ cell n a m k := fun hxk =>
      (Set.disjoint_left.mp (cells_disjoint n a ha m hm hki)) hxk hxi
    simp [Set.indicator_of_notMem hxk]
  · simp

theorem average_range (n : ℕ) (a : ℝ) (m : ℕ) :
    LinearMap.range (average n a m).toLinearMap ≤
      Submodule.span ℂ (Set.range (cellIndicator n a m)) := by
  classical
  rintro y ⟨f, rfl⟩
  simp only [average, averageOfCells, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact Submodule.subset_span (Set.mem_range_self i)

theorem cell_span_finiteDimensional (n : ℕ) (a : ℝ) (m : ℕ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range (cellIndicator n a m))) := by
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

noncomputable def coordinateDerivative (n : ℕ) (f : Space n → ℂ) (j : Fin n) (x : Space n) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ j)

noncomputable def gradientEnergy (n : ℕ) (f : Space n → ℂ) (x : Space n) : ℝ :=
  ∑ j : Fin n, ‖coordinateDerivative n f j x‖ ^ 2

theorem smooth_memLp (n : ℕ) (a : ℝ) (f : Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : MemLp f 2 (cubeMeasure n a) := by
  letI : IsFiniteMeasure (cubeMeasure n a) :=
    isFiniteMeasure_restrict.mpr ((cube_isCompact n a).measure_ne_top (μ := volume))
  obtain ⟨B, hB⟩ := ((cube_isCompact n a).image hf.continuous).isBounded.exists_norm_le
  apply (memLp_top_of_bound hf.continuous.aestronglyMeasurable B ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem (cube_isCompact n a).measurableSet] with x hx
  exact hB (f x) ⟨x, hx, rfl⟩

theorem smooth_gradient_integrable (n : ℕ) (a : ℝ) (f : Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Integrable (gradientEnergy n f) (cubeMeasure n a) := by
  apply ContinuousOn.integrableOn_compact (cube_isCompact n a)
  apply Continuous.continuousOn
  unfold gradientEnergy coordinateDerivative
  apply continuous_finsetSum
  intro j hj
  exact ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2

private theorem norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem integral_sq_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ (μ Set.univ).toReal * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let e : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) 1
  have he : ‖e‖ ^ 2 = (μ Set.univ).toReal := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcoe := (indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ _) (c := (1 : ℂ)))
    simp only [Set.indicator_univ, Pi.one_apply] at hcoe
    calc
      (∫ x, inner ℝ (e x) (e x) ∂μ) = ∫ x, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hcoe] with x hx
        change inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ) x)
          (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ) x) = 1
        rw [hx]
        norm_num [real_inner_self_eq_norm_sq]
      _ = _ := by simp [Measure.real]
  have hi : inner ℂ e (hf.toLp f) = ∫ x, f x ∂μ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ _),
      Measure.restrict_univ]
    exact integral_congr_ae hf.coeFn_toLp
  calc
    ‖∫ x, f x ∂μ‖ ^ 2 = ‖inner ℂ e (hf.toLp f)‖ ^ 2 := by rw [hi]
    _ ≤ (‖e‖ * ‖hf.toLp f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm e _ ) 2
    _ = (μ Set.univ).toReal * ∫ x, ‖f x‖ ^ 2 ∂μ := by
      rw [mul_pow, he, norm_toLp_sq hf]
private theorem interval_pair_bound (l r : ℝ) (hlr : l < r)
    (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x y : ℝ)
    (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r) :
    ‖f x - f y‖ ^ 2 ≤ (r - l) * ∫ t in Set.Icc l r, ‖deriv f t‖ ^ 2 := by
  have hd := hf.continuous_deriv (by simp)
  have hi : IntegrableOn (fun t => ‖deriv f t‖ ^ 2) (Set.Icc l r) volume :=
    (hd.norm.pow 2).continuousOn.integrableOn_Icc
  have he : 0 ≤ ∫ t in Set.Icc l r, ‖deriv f t‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  wlog hxy : y ≤ x generalizing x y
  · have h := this y x hy hx (le_of_not_ge hxy)
    simpa only [norm_sub_rev] using h
  have hsub : Set.Ioc y x ⊆ Set.Icc l r := fun t ht => ⟨hy.1.trans ht.1.le, ht.2.trans hx.2⟩
  have hmem : MemLp (deriv f) 2 (volume.restrict (Set.Ioc y x)) := by
    apply (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).2
    exact (show Integrable (fun t => ‖deriv f t‖ ^ 2) (volume.restrict (Set.Icc l r)) from hi).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hb := integral_sq_bound hmem
  have hftc : ∫ t in Set.Ioc y x, deriv f t = f x - f y := by
    rw [← intervalIntegral.integral_of_le hxy]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun t ht => (hf.differentiable (by simp)).differentiableAt) (hd.intervalIntegrable _ _)
  rw [hftc, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at hb
  have hmon : ∫ t in Set.Ioc y x, ‖deriv f t‖ ^ 2 ≤ ∫ t in Set.Icc l r, ‖deriv f t‖ ^ 2 :=
    integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hi
  calc
    _ ≤ (x - y) * ∫ t in Set.Ioc y x, ‖deriv f t‖ ^ 2 := hb
    _ ≤ (x - y) * ∫ t in Set.Icc l r, ‖deriv f t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hmon (sub_nonneg.mpr hxy)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.1]) he

noncomputable def coordinateLine {n : ℕ} (x : Space n) (j : Fin n) (t : ℝ) : Space n :=
  x + (t - x j) • EuclideanSpace.basisFun (Fin n) ℝ j

theorem coordinateLine_contDiff {n : ℕ} (x : Space n) (j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (coordinateLine x j) := by
  unfold coordinateLine
  fun_prop

set_option backward.isDefEq.respectTransparency false in
theorem coordinateLine_hasDerivAt {n : ℕ} (x : Space n) (j : Fin n) (t : ℝ) :
    HasDerivAt (coordinateLine x j) (EuclideanSpace.basisFun (Fin n) ℝ j) t := by
  convert (((((hasDerivAt_id t).sub_const (x j)).smul_const
      (EuclideanSpace.basisFun (Fin n) ℝ j)).const_add x)) using 1
  · funext s; rfl
  · simp only [one_smul]

theorem deriv_coordinateLine {n : ℕ} (f : Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Space n) (j : Fin n) (t : ℝ) :
    deriv (f ∘ coordinateLine x j) t = coordinateDerivative n f j (coordinateLine x j t) := by
  exact ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (coordinateLine_hasDerivAt x j t)).deriv

theorem coordinateLine_apply {n : ℕ} (x : Space n) (j k : Fin n) (t : ℝ) :
    coordinateLine x j t k = if k = j then t else x k := by
  classical
  simp only [coordinateLine, PiLp.add_apply, PiLp.smul_apply,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with h
  · subst k; simp
  · simp [h, Ne.symm h]

noncomputable def coordinateHybrid {n : ℕ} (x y : Space n) (k : ℕ) : Space n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j => if j.val < k then y j else x j)

theorem coordinateHybrid_apply {n : ℕ} (x y : Space n) (k : ℕ) (j : Fin n) :
    coordinateHybrid x y k j = if j.val < k then y j else x j := rfl

theorem coordinateHybrid_zero {n : ℕ} (x y : Space n) : coordinateHybrid x y 0 = x := by
  ext j
  simp [coordinateHybrid_apply]

theorem coordinateHybrid_last {n : ℕ} (x y : Space n) : coordinateHybrid x y n = y := by
  ext j
  simp [coordinateHybrid_apply, j.is_lt]

theorem coordinateHybrid_step {n : ℕ} (x y : Space n) (j : Fin n) :
    coordinateHybrid x y (j.val + 1) = coordinateLine (coordinateHybrid x y j.val) j (y j) := by
  ext k
  rw [coordinateHybrid_apply, coordinateLine_apply, coordinateHybrid_apply]
  split_ifs <;> simp_all <;> omega

theorem coordinateLine_self {n : ℕ} (x : Space n) (j : Fin n) :
    coordinateLine x j (x j) = x := by
  ext k
  rw [coordinateLine_apply]
  split_ifs with h
  · subst k; rfl
  · rfl

theorem coordinateHybrid_current {n : ℕ} (x y : Space n) (j : Fin n) :
    coordinateHybrid x y j.val j = x j := by
  simp [coordinateHybrid_apply]

theorem telescope_sq_bound {E : Type*} [NormedAddCommGroup E] (n : ℕ) (g : ℕ → E) :
    ‖g 0 - g n‖ ^ 2 ≤ (n : ℝ) * ∑ j ∈ Finset.range n, ‖g j - g (j + 1)‖ ^ 2 := by
  rw [← Finset.sum_range_sub' g n]
  calc
    _ ≤ (∑ j ∈ Finset.range n, ‖g j - g (j + 1)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.range n)
      (f := fun j => ‖g j - g (j + 1)‖))

theorem cell_pair_bound (n : ℕ) (a : ℝ) (ha : 0 < a) (m : ℕ) (hm : 1 ≤ m)
    (i : CellIndex n m) (f : Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x y : Space n) (hx : x ∈ cell n a m i) (hy : y ∈ cell n a m i) :
    ‖f x - f y‖ ^ 2 ≤ (n : ℝ) * side a m *
      ∑ j : Fin n, ∫ t in Set.Icc (-a + (i j : ℝ) * side a m)
        (-a + ((i j : ℝ) + 1) * side a m),
        ‖coordinateDerivative n f j (coordinateLine (coordinateHybrid x y j.val) j t)‖ ^ 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hs : 0 < side a m := div_pos (by linarith) hmR
  have hstep (j : Fin n) :
      ‖f (coordinateHybrid x y j.val) - f (coordinateHybrid x y (j.val + 1))‖ ^ 2 ≤
        side a m * ∫ t in Set.Icc (-a + (i j : ℝ) * side a m)
          (-a + ((i j : ℝ) + 1) * side a m),
          ‖coordinateDerivative n f j (coordinateLine (coordinateHybrid x y j.val) j t)‖ ^ 2 := by
    have h := interval_pair_bound (-a + (i j : ℝ) * side a m)
      (-a + ((i j : ℝ) + 1) * side a m) (by linarith)
      (f ∘ coordinateLine (coordinateHybrid x y j.val) j)
      (hf.comp (coordinateLine_contDiff _ j)) (x j) (y j)
      ⟨(hx j).1, (hx j).2.le⟩ ⟨(hy j).1, (hy j).2.le⟩
    have hlen : -a + ((i j : ℝ) + 1) * side a m -
        (-a + (i j : ℝ) * side a m) = side a m := by ring
    rw [hlen] at h
    simpa only [Function.comp_apply, deriv_coordinateLine f hf,
      ← coordinateHybrid_current x y j, coordinateLine_self, ← coordinateHybrid_step] using h
  have htel := telescope_sq_bound n (fun k => f (coordinateHybrid x y k))
  rw [coordinateHybrid_zero, coordinateHybrid_last] at htel
  calc
    _ ≤ (n : ℝ) * ∑ j : Fin n,
        ‖f (coordinateHybrid x y j.val) - f (coordinateHybrid x y (j.val + 1))‖ ^ 2 := by
      simpa only [← Fin.sum_univ_eq_sum_range] using htel
    _ ≤ (n : ℝ) * ∑ j : Fin n, side a m * ∫ t in Set.Icc
        (-a + (i j : ℝ) * side a m) (-a + ((i j : ℝ) + 1) * side a m),
        ‖coordinateDerivative n f j (coordinateLine (coordinateHybrid x y j.val) j t)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hstep j)) (Nat.cast_nonneg n)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

theorem average_error_eq_cell_sum (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) (f : Space n → ℂ) (hf : MemLp f 2 (cubeMeasure n a)) :
    ‖hf.toLp f - average n a m (hf.toLp f)‖ ^ 2 =
      ∑ i : CellIndex n m, ∫ x in cell n a m i,
        ‖f x - ((volume (cell n a m i)).toReal : ℂ)⁻¹ *
          (∫ y in cell n a m i, f y)‖ ^ 2 := by
  let F := hf.toLp f
  let G := F - average n a m F
  have hi : Integrable (fun x => ‖G x‖ ^ 2) (cubeMeasure n a) :=
    (Lp.memLp G).integrable_norm_pow (by norm_num)
  have hsq : ‖G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂(cubeMeasure n a) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun _ => real_inner_self_eq_norm_sq _)
  change ‖G‖ ^ 2 = _
  rw [hsq]
  obtain ⟨_, _, hdisj, hcover, _⟩ := cell_partition n hn a ha m hm
  change ∫ x in cube n a, ‖G x‖ ^ 2 = _
  have hsets : cube n a =ᵐ[volume] ⋃ i, cell n a m i :=
    hcover
  rw [Measure.restrict_congr_set hsets]
  rw [integral_iUnion_fintype (fun i => cell_measurable n a m i) hdisj
    (fun i => hi.mono_measure (Measure.restrict_mono (cell_subset_cube n a ha m hm i) le_rfl))]
  apply Finset.sum_congr rfl
  intro i hi'
  have hle : volume.restrict (cell n a m i) ≤ cubeMeasure n a :=
    Measure.restrict_mono (cell_subset_cube n a ha m hm i) le_rfl
  have hcoe := (Lp.coeFn_sub F (average n a m F)).filter_mono (ae_mono hle)
  have hF := hf.coeFn_toLp.filter_mono (ae_mono hle)
  have hav := average_cell_value n hn a ha m hm F i
  have hint : ∫ y in cell n a m i, F y = ∫ y in cell n a m i, f y := integral_congr_ae hF
  apply integral_congr_ae
  filter_upwards [hcoe, hF, hav] with x hx hy hz
  change ‖(F - average n a m F) x‖ ^ 2 = _
  rw [hx, Pi.sub_apply, hz, hint]
  change ‖hf.toLp f x - _‖ ^ 2 = _
  rw [hy]

theorem smooth_error_bound (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) (f : Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    let fQ := (smooth_memLp n a f hf).toLp f
    ‖fQ - average n a m fQ‖ ^ 2 ≤
      ((n : ℝ) + 1) ^ 2 * side a m ^ 2 *
        ∫ x, gradientEnergy n f x ∂(cubeMeasure n a) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hs : 0 < side a m := div_pos (by linarith) hmR
  have hbox (i : CellIndex n m) :
      KPCubeAverageError.box n (fun j => -a + (i j : ℝ) * side a m) (side a m) =
        cell n a m i := by
    have hu (j : Fin n) : -a + (i j : ℝ) * side a m + side a m =
        -a + ((i j : ℝ) + 1) * side a m := by ring
    simp only [KPCubeAverageError.box, cell, hu]
  have hcell (i : CellIndex n m) :
      ∫ x in cell n a m i,
        ‖f x - ((volume (cell n a m i)).toReal : ℂ)⁻¹ *
          (∫ y in cell n a m i, f y)‖ ^ 2 ≤
        (n : ℝ) * side a m ^ 2 * ∫ x in cell n a m i, gradientEnergy n f x := by
    have hu (j : Fin n) : -a + ((i j : ℝ) + 1) * side a m =
        -a + (i j : ℝ) * side a m + side a m := by ring
    have h := KPCubeAverageError.box_variance_bound_of_pair_bound n
      (fun j => -a + (i j : ℝ) * side a m) (side a m) hs f hf (by
        intro x hx y hy
        rw [hbox] at hx hy
        have hp := cell_pair_bound n a ha m hm i f hf x y hx hy
        simp_rw [hu] at hp
        simpa only [KPCubeAverageError.axis, KPCubeAverageError.mix,
          coordinateLine, coordinateHybrid, coordinateDerivative] using hp)
    simpa only [hbox, gradientEnergy, coordinateDerivative] using h
  obtain ⟨_, hsub, hdisj, hcover, _⟩ := cell_partition n hn a ha m hm
  have henergy : ∑ i : CellIndex n m, ∫ x in cell n a m i, gradientEnergy n f x =
      ∫ x, gradientEnergy n f x ∂(cubeMeasure n a) :=
    KPCubeAverageError.integral_finite_ae_partition volume (cube n a) (cell n a m)
      (cell_measurable n a m) hsub hdisj hcover (gradientEnergy n f)
      (smooth_gradient_integrable n a f hf)
  dsimp only
  rw [average_error_eq_cell_sum n hn a ha m hm f (smooth_memLp n a f hf)]
  calc
    _ ≤ ∑ i : CellIndex n m,
        (n : ℝ) * side a m ^ 2 * ∫ x in cell n a m i, gradientEnergy n f x :=
      Finset.sum_le_sum (fun i _ => hcell i)
    _ = (n : ℝ) * side a m ^ 2 *
        ∫ x, gradientEnergy n f x ∂(cubeMeasure n a) := by
      rw [← Finset.mul_sum, henergy]
    _ ≤ _ := by
      have he : 0 ≤ ∫ x, gradientEnergy n f x ∂(cubeMeasure n a) :=
        integral_nonneg (fun x => Finset.sum_nonneg (fun j _ => sq_nonneg _))
      apply mul_le_mul_of_nonneg_right _ he
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith

end KPCubeAverage
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.FiniteProductDensity.Fubini
section






noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DedekindZetaZeroFree.FiniteProductDensity

theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      rw [MeasurePreserving.lintegral_map_equiv (fun b => ∏ i, f i (b i))
        ((MeasurableEquiv.piFinSuccAbove E 0).symm)
        ((measurePreserving_piFinSuccAbove μ 0).symm)]
      simp only [Fin.prod_univ_succAbove _ 0, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
      have hgm : Measurable (fun y : (j : Fin n) → E (Fin.succAbove 0 j) =>
          ∏ x, f (Fin.succAbove 0 x) (y x)) := by
        simpa using Finset.measurable_prod (Finset.univ : Finset (Fin n))
          (fun i _ => (hf (Fin.succAbove 0 i)).comp (measurable_pi_apply i))
      rw [lintegral_prod_mul (hf 0).aemeasurable hgm.aemeasurable,
        ← n_ih (fun i => hf (Fin.succAbove 0 i))]

theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : ι) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← MeasurePreserving.lintegral_comp_emb (measurePreserving_piCongrLeft μ e)
    (MeasurableEquiv.measurableEmbedding _) (fun b => ∏ i, f i (b i))]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
    lintegral_fin_nat_prod_eq_prod (fun i => hf (e i))]

theorem lintegral_fintype_prod_eq_prod' {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : ι) → E i → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  classical
  choose g hgm hg using fun i => hf i
  have hpi : (fun x : (i : ι) → E i => ∏ i, f i (x i)) =ᵐ[Measure.pi μ]
      fun x => ∏ i, g i (x i) := by
    have h := Measure.ae_eq_pi (μ := μ) (f := f) (f' := g) hg
    filter_upwards [h] with x hx
    exact Finset.prod_congr rfl fun i _ => congrFun hx i
  rw [lintegral_congr_ae hpi,
    lintegral_fintype_prod_eq_prod (fun i => hgm i)]
  exact Finset.prod_congr rfl fun i _ => lintegral_congr_ae (hg i).symm

end DedekindZetaZeroFree.FiniteProductDensity

end

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.FiniteProductDensity.PiWithDensity
section






noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DedekindZetaZeroFree.FiniteProductDensity

theorem Measure.pi_withDensity {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (μ i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.pi Set.countable_univ fun i _ => hs i),
    Measure.restrict_pi_pi,
    lintegral_fintype_prod_eq_prod'
      (fun i => (hf i).mono_measure (Measure.restrict_le_self (μ := μ i) (s := s i)))]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply (f i) (hs i)).symm

theorem Measure.pi_withDensity_ofReal {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {g : ∀ i, α i → ℝ} (hg : ∀ i, AEMeasurable (g i) (μ i)) :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (g i x))) =
      (Measure.pi μ).withDensity (fun x => ∏ i, ENNReal.ofReal (g i (x i))) := by
  haveI : ∀ i, SigmaFinite ((μ i).withDensity fun x => ENNReal.ofReal (g i x)) := fun i =>
    SigmaFinite.withDensity_ofReal (g i)
  exact Measure.pi_withDensity μ fun i => (hg i).ennreal_ofReal

end DedekindZetaZeroFree.FiniteProductDensity

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LieGroups.SmoothChartDensity
section







section

noncomputable section
namespace DedekindZetaZeroFree.LocalQuotientCharts.ExponentialHaarFrame
open MeasureTheory Raw
open scoped NumberField Classical ENNReal NNReal Manifold ContDiff Matrix.Norms.Operator

private theorem map_density_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (ν : Measure X) (w : X → ℝ≥0∞) :
    Measure.map e (ν.withDensity w) =
      (Measure.map e ν).withDensity (fun y => w (e.symm y)) := by
  apply Measure.ext
  intro s hs
  rw [e.measurableEmbedding.map_apply, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, Measure.restrict_map e.measurable hs,
    e.measurableEmbedding.lintegral_map]
  simp only [e.symm_apply_apply]

attribute [local instance 2000] Raw.instMeasurableSpaceArchGroup
  PGLComplex.instMeasurableSpaceGroup PGLComplex.instTopologicalSpaceGroup
  PGLComplex.instIsTopologicalGroupGroup PGLComplex.instBorelSpaceGroup

private theorem product_chart_density {ι : Type*} [Fintype ι]
    (ν : Measure PGLComplex.Group) [hν : ν.IsHaarMeasure] [SigmaFinite ν]
    (g : ι → PGLComplex.Group) (c : ℝ)
    (hc : Measure.map PGLComplex.affineChart.symm (ν.restrict PGLComplex.affineTarget) =
      (volume.withDensity (fun x => ENNReal.ofReal (c / ‖PGLComplex.delta x‖ ^ 4))).restrict
        PGLComplex.affineSource) :
    Measure.map (OpenPartialHomeomorph.pi (fun i => PGLComplex.translatedAffineChart (g i)))
      ((Measure.pi (fun _ : ι => ν)).restrict
        (OpenPartialHomeomorph.pi (fun i => PGLComplex.translatedAffineChart (g i))).source) =
      (volume.withDensity (fun x : ι → PGLComplex.Coordinates =>
        ∏ i, ENNReal.ofReal (c / ‖PGLComplex.delta (x i)‖ ^ 4))).restrict
          (Set.univ.pi (fun _ : ι => PGLComplex.affineSource)) := by
  let e := fun i => PGLComplex.translatedAffineChart (g i)
  have he (i : ι) : Measure.map (e i) (ν.restrict (e i).source) =
      (volume.withDensity (fun x => ENNReal.ofReal (c / ‖PGLComplex.delta x‖ ^ 4))).restrict
        PGLComplex.affineSource :=
    @PGLExponential.translated_chart_haar_density ν hν (g i) c hc
  haveI (i : ι) : SigmaFinite (Measure.map (e i) (ν.restrict (e i).source)) := by
    rw [he i]; infer_instance
  change Measure.map (OpenPartialHomeomorph.pi e)
    ((Measure.pi (fun _ : ι => ν)).restrict (Set.univ.pi (fun i => (e i).source))) = _
  rw [Measure.restrict_pi_pi]
  change Measure.map (fun x i => e i (x i)) (Measure.pi (fun i => ν.restrict (e i).source)) = _
  rw [Measure.pi_map_pi (fun i => (e i).continuousOn.aemeasurable (e i).open_source.measurableSet)]
  simp_rw [he]
  rw [← Measure.restrict_pi_pi, FiniteProductDensity.Measure.pi_withDensity_ofReal]
  · rfl
  · intro i
    exact (measurable_const.div
      (PGLComplex.contDiff_delta.continuous.measurable.norm.pow_const 4)).aemeasurable

set_option backward.isDefEq.respectTransparency false in

theorem raw_affine_haar_density (F : Type) [Field F] [NumberField F]
    (μ : Measure (ArchGroup F)) (hμ : μ.IsHaarMeasure) (g : ArchGroup F) :
    ∃ ρ : Coordinates F → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) ρ (rawAffineChart F g).source ∧
      (∀ x ∈ (rawAffineChart F g).source, 0 < ρ x) ∧
      Measure.map (rawAffineChart F g).symm
        (μ.restrict (rawAffineChart F g).target) =
        (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict
          (rawAffineChart F g).source := by
  letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) := by
    change LocallyCompactSpace (Fin 2 → Fin 2 → ℂ); infer_instance
  letI : LocallyCompactSpace PGLComplex.Group := by
    change LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _)
    infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ); infer_instance
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology PGLComplex.Group := by
    change SecondCountableTopology (Matrix.GeneralLinearGroup (Fin 2) ℂ ⧸ Subgroup.center _)
    infer_instance
  letI : IsTopologicalGroup (ArchGroup F) := by
    change IsTopologicalGroup (NumberField.InfinitePlace F → PGLComplex.Group)
    infer_instance
  have hm : Raw.instMeasurableSpaceArchGroup F =
      @MeasurableSpace.pi (NumberField.InfinitePlace F) (fun _ => PGLComplex.Group)
        (fun _ => PGLComplex.instMeasurableSpaceGroup) :=
    (@BorelSpace.measurable_eq (ArchGroup F) _ MeasurableSpace.pi Pi.borelSpace).symm
  revert μ
  rw [hm]
  intro μ hμ
  letI : MeasurableSpace (ArchGroup F) := MeasurableSpace.pi
  letI := hμ
  let ν₀ : Measure PGLComplex.Group := Measure.haar
  obtain ⟨c, hcpos, hc⟩ := PGLComplex.affine_haar_density ν₀
  let ν : Measure (ArchGroup F) := Measure.pi (fun _ : NumberField.InfinitePlace F => ν₀)
  haveI : ν.IsHaarMeasure := by dsimp [ν]; infer_instance
  let a : ℝ≥0 := Measure.haarScalarFactor μ ν
  have ha : 0 < (a : ℝ) := NNReal.coe_pos.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν)
  have hμν : μ = a • ν := Measure.isMulLeftInvariant_eq_smul μ ν
  let R : Coordinates F ≃L[ℝ] (NumberField.InfinitePlace F → PGLComplex.Coordinates) :=
    (coordinateReindex F).trans (PGLComplex.productCoordinatesFlatten _).symm
  let E := OpenPartialHomeomorph.pi (fun w => PGLComplex.translatedAffineChart (g w))
  have hchart : rawAffineChart F g =
      R.toHomeomorph.toOpenPartialHomeomorph.trans E.symm := by
    simp [rawAffineChart, R, E, PGLComplex.productAffineChart, PGLComplex.translatedAffineChart,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ContinuousLinearEquiv.toHomeomorph_symm]
    have hr : ((coordinateReindex F).trans
        (PGLComplex.productCoordinatesFlatten (NumberField.InfinitePlace F)).symm).toHomeomorph =
        (coordinateReindex F).toHomeomorph.trans
          (PGLComplex.productCoordinatesFlatten (NumberField.InfinitePlace F)).toHomeomorph.symm := rfl
    rw [hr, Homeomorph.trans_toOpenPartialHomeomorph, OpenPartialHomeomorph.trans_assoc,
      Homeomorph.symm_toOpenPartialHomeomorph]
  let S : Set (NumberField.InfinitePlace F → PGLComplex.Coordinates) :=
    Set.univ.pi (fun _ => PGLComplex.affineSource)
  have htarget : E.target = S := by
    simp [E, S, PGLComplex.translatedAffineChart_target]
  have hsource : (rawAffineChart F g).source = R ⁻¹' S := by
    rw [hchart]
    simp [OpenPartialHomeomorph.trans_source, htarget]
  let w : (NumberField.InfinitePlace F → PGLComplex.Coordinates) → ℝ :=
    fun x => ∏ i, c / ‖PGLComplex.delta (x i)‖ ^ 4
  have hprod : Measure.map E (ν.restrict E.source) =
      (volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict S := by
    rw [product_chart_density ν₀ g c hc]
    congr 2
    funext x
    dsimp [w]
    rw [ENNReal.ofReal_prod_of_nonneg]
    intro i _
    exact div_nonneg hcpos.le (pow_nonneg (norm_nonneg _) _)
  let κ : Measure (Coordinates F) := Measure.map R.symm (volume : Measure (NumberField.InfinitePlace F → PGLComplex.Coordinates))
  haveI : κ.IsAddHaarMeasure := R.symm.isAddHaarMeasure_map _
  let b : ℝ≥0 := Measure.addHaarScalarFactor κ volume
  have hb : 0 < (b : ℝ) := NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure κ volume)
  have hκ : κ = b • volume := Measure.isAddLeftInvariant_eq_smul κ volume
  refine ⟨fun x => (a : ℝ) * (b : ℝ) * w (R x), ?_, ?_, ?_⟩
  · apply ContDiffOn.mul contDiffOn_const
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ i, c / ‖PGLComplex.delta (R x i)‖ ^ 4)
      (rawAffineChart F g).source
    apply contDiffOn_prod
    intro i _
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => PGLComplex.delta (R x i))
        (rawAffineChart F g).source :=
      (PGLComplex.contDiff_delta.comp ((contDiff_apply ℝ (fun _ => PGLComplex.Coordinates) i).comp R.contDiff)).contDiffOn
    have hz : ∀ x ∈ (rawAffineChart F g).source, PGLComplex.delta (R x i) ≠ 0 := by
      intro x hx
      rw [hsource] at hx
      exact hx i (Set.mem_univ i)
    exact contDiffOn_const.div ((hd.norm ℂ hz).pow 4)
      (fun x hx => pow_ne_zero _ (norm_ne_zero_iff.mpr (hz x hx)))
  · intro x hx
    apply mul_pos (mul_pos ha hb)
    apply Finset.prod_pos
    intro i _
    apply div_pos hcpos
    apply pow_pos
    apply norm_pos_iff.mpr
    rw [hsource] at hx
    exact hx i (Set.mem_univ i)
  · rw [hμν, Measure.restrict_smul, Measure.map_smul]
    · rw [hchart, PGLExponential.coordinate_pullback_trans]
      simp only [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target,
        Homeomorph.toOpenPartialHomeomorph_target, Measure.restrict_univ]
      rw [hprod, ← hchart]
      change a • Measure.map R.symm
        ((volume.withDensity (fun x => ENNReal.ofReal (w x))).restrict S) = _
      have hs : R.symm ⁻¹' (rawAffineChart F g).source = S := by
        rw [hsource]
        ext y
        simp
      rw [← hs, ← Measure.restrict_map R.symm.continuous.measurable
        (rawAffineChart F g).open_source.measurableSet]
      have hd := map_density_equiv R.symm.toHomeomorph.toMeasurableEquiv volume
        (fun x => ENNReal.ofReal (w x))
      change Measure.map R.symm (volume.withDensity (fun x => ENNReal.ofReal (w x))) =
        κ.withDensity (fun x => ENNReal.ofReal (w (R x))) at hd
      rw [hd]
      change a • (κ.withDensity (fun x => ENNReal.ofReal (w (R x)))).restrict
        (rawAffineChart F g).source = _
      rw [hκ]
      change (a : ℝ≥0∞) • (((b : ℝ≥0∞) • volume).withDensity
        (fun x => ENNReal.ofReal (w (R x)))).restrict (rawAffineChart F g).source = _
      rw [withDensity_smul_measure, Measure.restrict_smul, ← smul_assoc]
      rw [← Measure.restrict_smul]
      congr 1
      change (((a * b : ℝ≥0) : ℝ≥0∞) • volume.withDensity
        (fun x => ENNReal.ofReal (w (R x)))) = _
      rw [← withDensity_smul' (r := ((a * b : ℝ≥0) : ℝ≥0∞)) _ ENNReal.coe_ne_top]
      congr 1
      funext x
      simp [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul hb.le, mul_assoc]
    · exact (rawAffineChart F g).continuousOn_symm.aemeasurable
        (rawAffineChart F g).open_target.measurableSet

end DedekindZetaZeroFree.LocalQuotientCharts.ExponentialHaarFrame

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.LocalQuotientCharts.ExponentialHaarFrame
open MeasureTheory Topology Raw
open scoped NumberField Classical ENNReal Manifold ContDiff Matrix.Norms.Operator

private theorem smooth_det_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)}
    {F : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (ι → ℝ))}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (F x).det) U := by
  have hm (i j : ι) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι)
        (F x).toLinearMap i j) U := by
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    exact (contDiff_apply ℝ (fun _ => ℝ) i).contDiffOn.comp (hF.clm_apply contDiffOn_const)
      (fun _ _ => Set.mem_univ _)
  have hd (x : ι → ℝ) : (F x).det =
      ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
        ∏ i, LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι)
          (F x).toLinearMap (σ i) i := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ ι), Matrix.det_apply]
  simp_rw [hd]
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.const_smul
  exact contDiffOn_prod (fun i _ => hm (σ i) i)

private theorem diffeo_det_ne_zero_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ))
    (he : DifferentiableOn ℝ e e.source)
    (hei : DifferentiableOn ℝ e.symm e.target) {x : ι → ℝ} (hx : x ∈ e.source) :
    (fderiv ℝ e x).det ≠ 0 := by
  have hd := ((he x hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt
  have hi := ((hei (e x) (e.map_source hx)).differentiableAt
    (e.open_target.mem_nhds (e.map_source hx))).hasFDerivAt
  have hinv : (fun y => e.symm (e y)) =ᶠ[𝓝 x] id := e.eventually_left_inverse hx
  have hcomp := (hi.comp x hd).congr_of_eventuallyEq hinv.symm
  have hlin := hcomp.fderiv
  rw [fderiv_id] at hlin
  have hdet := congrArg (fun A : (ι → ℝ) →L[ℝ] (ι → ℝ) => A.det) hlin
  change (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).det =
    ((fderiv ℝ e.symm (e x)).toLinearMap.comp (fderiv ℝ e x).toLinearMap).det at hdet
  rw [LinearMap.det_id, LinearMap.det_comp] at hdet
  intro hz
  change (fderiv ℝ e x).toLinearMap.det = 0 at hz
  rw [hz, mul_zero] at hdet
  exact one_ne_zero hdet

private theorem smooth_positive_coordinate_change_density_pi {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (ν : Measure (ι → ℝ)) [ν.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ))
    (he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source)
    (hei : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    (w : (ι → ℝ) → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w e.target)
    (hwpos : ∀ x ∈ e.target, 0 < w x) :
    let ρ := fun x => |(fderiv ℝ e x).det| * w (e x)
    ContDiffOn ℝ (⊤ : ℕ∞) ρ e.source ∧
      (∀ x ∈ e.source, 0 < ρ x) ∧
      Measure.map e.symm ((ν.withDensity (fun x => ENNReal.ofReal (w x))).restrict e.target) =
        (ν.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict e.source := by
  dsimp only
  have hd := he.differentiableOn (by simp)
  have hdi := hei.differentiableOn (by simp)
  have hdet : ∀ x ∈ e.source, (fderiv ℝ e x).det ≠ 0 :=
    fun _ hx => diffeo_det_ne_zero_pi e hd hdi hx
  refine ⟨?_, ?_, ?_⟩
  · exact ((smooth_det_pi (he.fderiv_of_isOpen e.open_source (by simp))).abs
      (fun x hx => hdet x hx)).mul (hw.comp he e.mapsTo)
  · intro x hx
    exact mul_pos (abs_pos.mpr (hdet x hx)) (hwpos (e x) (e.map_source hx))
  · rw [PGLExponential.coordinate_change_density ν e hd]
    congr 2
    funext x
    exact (ENNReal.ofReal_mul (abs_nonneg _)).symm

private theorem glue_smooth_positive_density_pi {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X]
    [HereditarilyLindelofSpace X] [SigmaFinite (volume : Measure X)]
    [Measure.IsOpenPosMeasure (volume : Measure X)]
    (μ : Measure X) (S : Set X)
    (U : S → Set X) (hU : ∀ x, IsOpen (U x))
    (hxU : ∀ x : S, (x : X) ∈ U x)
    (hUS : ∀ x, U x ⊆ S)
    (w : S → X → ℝ)
    (hw : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (w x) (U x))
    (hpos : ∀ x y, y ∈ U x → 0 < w x y)
    (hμ : ∀ x, μ.restrict (U x) =
      (volume.withDensity (fun y => ENNReal.ofReal (w x y))).restrict (U x)) :
    ∃ ρ : X → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) ρ S ∧ (∀ y ∈ S, 0 < ρ y) ∧
      μ.restrict S = (volume.withDensity (fun y => ENNReal.ofReal (ρ y))).restrict S := by
  classical
  have heq (x z : S) : Set.EqOn (w x) (w z) (U x ∩ U z) := by
    have hx := congrArg (fun ν : Measure X => ν.restrict (U z)) (hμ x)
    have hz := congrArg (fun ν : Measure X => ν.restrict (U x)) (hμ z)
    simp only [Measure.restrict_restrict (hU _).measurableSet] at hx hz
    rw [Set.inter_comm (U z) (U x)] at hx
    have hh : (volume.withDensity (fun y => ENNReal.ofReal (w x y))).restrict (U x ∩ U z) =
        (volume.withDensity (fun y => ENNReal.ofReal (w z y))).restrict (U x ∩ U z) :=
      hx.symm.trans hz
    rw [restrict_withDensity (hU x |>.inter (hU z)).measurableSet,
      restrict_withDensity (hU x |>.inter (hU z)).measurableSet] at hh
    have hc1 : ContinuousOn (w x) (U x ∩ U z) := (hw x).continuousOn.mono Set.inter_subset_left
    have hc2 : ContinuousOn (w z) (U x ∩ U z) := (hw z).continuousOn.mono Set.inter_subset_right
    have hae := (withDensity_eq_iff_of_sigmaFinite
      ((ENNReal.continuous_ofReal.comp_continuousOn hc1).aemeasurable
        ((hU x).inter (hU z)).measurableSet)
      ((ENNReal.continuous_ofReal.comp_continuousOn hc2).aemeasurable
        ((hU x).inter (hU z)).measurableSet)).mp hh
    have he := Measure.eqOn_open_of_ae_eq hae ((hU x).inter (hU z))
      (ENNReal.continuous_ofReal.comp_continuousOn hc1)
      (ENNReal.continuous_ofReal.comp_continuousOn hc2)
    intro y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (hpos x y hy.1).le (hpos z y hy.2).le).mp (he hy)
  let ρ : X → ℝ := fun y => if hy : y ∈ S then w ⟨y, hy⟩ y else 0
  have hρ (x : S) : Set.EqOn ρ (w x) (U x) := by
    intro y hy
    have hyS := hUS x hy
    dsimp [ρ]
    rw [dif_pos hyS]
    exact heq ⟨y, hyS⟩ x ⟨hxU ⟨y, hyS⟩, hy⟩
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro y hy
    let x : S := ⟨y, hy⟩
    have hh : ρ =ᶠ[𝓝 y] w x := Filter.eventuallyEq_of_mem ((hU x).mem_nhds (hxU x)) (hρ x)
    exact ((hw x y (hxU x)).contDiffAt ((hU x).mem_nhds (hxU x))).congr_of_eventuallyEq hh
      |>.contDiffWithinAt
  · intro y hy
    simpa only [ρ, dif_pos hy] using hpos ⟨y, hy⟩ y (hxU ⟨y, hy⟩)
  · have hcov : S ⊆ ⋃ x, U x := by
      intro y hy
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩
    obtain ⟨t, htc, ht⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hU hcov
    have hunion : (⋃ x ∈ t, U x) = S := Set.Subset.antisymm
      (by simp only [Set.iUnion_subset_iff]; intro x _; exact hUS x) ht
    rw [← hunion]
    apply Measure.restrict_biUnion_congr htc |>.mpr
    intro x hx
    rw [hμ x]
    rw [restrict_withDensity (hU x).measurableSet,
      restrict_withDensity (hU x).measurableSet]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (hU x).measurableSet] with y hy
    exact congrArg ENNReal.ofReal (hρ x hy).symm

theorem raw_smooth_chart_haar_density (F : Type) [Field F] [NumberField F]
    {C : ChartedSpace (Coordinates F) (ArchGroup F)}
    [LieGroup (𝓘(ℝ, Coordinates F)) (⊤ : ℕ∞) (ArchGroup F)]
    (hC : ∀ g, chartAt (Coordinates F) g = (rawAffineChart F g).symm)
    (μ : Measure (ArchGroup F)) (hμ : μ.IsHaarMeasure)
    (E : OpenPartialHomeomorph (Coordinates F) (ArchGroup F))
    (hE : ContMDiffOn (𝓘(ℝ, Coordinates F)) (𝓘(ℝ, Coordinates F))
      (⊤ : ℕ∞) E E.source)
    (hEi : ContMDiffOn (𝓘(ℝ, Coordinates F)) (𝓘(ℝ, Coordinates F))
      (⊤ : ℕ∞) E.symm E.target) :
    ∃ ρ : Coordinates F → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) ρ E.source ∧
      (∀ x ∈ E.source, 0 < ρ x) ∧
      Measure.map E.symm (μ.restrict E.target) =
        (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict E.source := by
  haveI : BorelSpace (ArchGroup F) := ⟨rfl⟩
  let T (g : ArchGroup F) := chartAt (Coordinates F) g
  let Fx (x : E.source) := E.trans (T (E x))
  have hT (g : ArchGroup F) : (T g).target = (rawAffineChart F g).source := by
    dsimp [T]
    rw [hC, OpenPartialHomeomorph.symm_target]
  have hF (x : E.source) : ContDiffOn ℝ (⊤ : ℕ∞) (Fx x) (Fx x).source := by
    apply ContMDiffOn.contDiffOn
    exact (contMDiffOn_chart (I := 𝓘(ℝ, Coordinates F)) (x := E x)).comp
      (hE.mono (by rw [OpenPartialHomeomorph.trans_source]; exact Set.inter_subset_left))
      (by intro y hy; exact hy.2)
  have hFi (x : E.source) : ContDiffOn ℝ (⊤ : ℕ∞) (Fx x).symm (Fx x).target := by
    apply ContMDiffOn.contDiffOn
    exact hEi.comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Coordinates F)) (x := E x)).mono
        (by rw [OpenPartialHomeomorph.trans_target]; exact Set.inter_subset_left))
      (by intro y hy; exact hy.2)
  have htarget (x : E.source) : (Fx x).target ⊆ (rawAffineChart F (E x)).source := by
    rw [← hT (E x)]
    exact Set.inter_subset_left
  have htargetT (x : E.source) : (Fx x).target ⊆ (T (E x)).target := by
    rw [hT (E x)]
    exact htarget x
  let w (x : E.source) : Coordinates F → ℝ :=
    Classical.choose (raw_affine_haar_density F μ hμ (E x))
  have hw_spec (x : E.source) :
      ContDiffOn ℝ (⊤ : ℕ∞) (w x) (rawAffineChart F (E x)).source ∧
      (∀ y ∈ (rawAffineChart F (E x)).source, 0 < w x y) ∧
      Measure.map (rawAffineChart F (E x)).symm
        (μ.restrict (rawAffineChart F (E x)).target) =
        (volume.withDensity (fun y => ENNReal.ofReal (w x y))).restrict
          (rawAffineChart F (E x)).source :=
    Classical.choose_spec (raw_affine_haar_density F μ hμ (E x))
  have hsmooth (x : E.source) := smooth_positive_coordinate_change_density_pi volume
    (Fx x) (hF x) (hFi x) (w x) ((hw_spec x).1.mono (htarget x))
    (fun y hy => (hw_spec x).2.1 y (htarget x hy))
  let ρ (x : E.source) : Coordinates F → ℝ :=
    fun y => |(fderiv ℝ (Fx x) y).det| * w x (Fx x y)
  have hloc (x : E.source) :
      (Measure.map E.symm (μ.restrict E.target)).restrict (Fx x).source =
      (volume.withDensity (fun y => ENNReal.ofReal (ρ x y))).restrict (Fx x).source := by
    have hover := PGLExponential.coordinate_overlap_pullback E (T (E x)).symm μ
    simp only [OpenPartialHomeomorph.symm_symm] at hover
    rw [← hover]
    have ht : Measure.map (T (E x)) (μ.restrict (T (E x)).source) =
        (volume.withDensity (fun y => ENNReal.ofReal (w x y))).restrict
          (T (E x)).target := by
      dsimp only [T]
      rw [hC, OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target]
      exact (hw_spec x).2.2
    change Measure.map (Fx x).symm
      ((Measure.map (T (E x)) (μ.restrict (T (E x)).source)).restrict (Fx x).target) = _
    rw [ht, Measure.restrict_restrict_of_subset (htargetT x)]
    exact (hsmooth x).2.2
  obtain ⟨r, hr, hp, hm⟩ := glue_smooth_positive_density_pi
    (Measure.map E.symm (μ.restrict E.target)) E.source (fun x => (Fx x).source)
    (fun x => (Fx x).open_source)
    (fun x => ⟨x.property, mem_chart_source (Coordinates F) (E x)⟩)
    (fun x => Set.inter_subset_left) ρ
    (fun x => (hsmooth x).1) (fun x => (hsmooth x).2.1) hloc
  exact ⟨r, hr, hp, (PGLExponential.coordinate_pullback_support E μ).symm.trans hm⟩

end DedekindZetaZeroFree.LocalQuotientCharts.ExponentialHaarFrame

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.GroupCharts.ImageMeasureDensity
section







noncomputable section
open MeasureTheory Topology
open scoped Classical NumberField Manifold ContDiff ENNReal
namespace DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2
open KPContActualSphericalRightFieldIdentification
open LocalQuotientCharts.ExponentialHaarFrame

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem original_chart_raw_haar_density (D : GroupChart F ζ hζ U R P H)
    (μ : Measure (KPSmoothLocalQuotientCharts.ArchGroup F)) (hμ : μ.IsHaarMeasure) :
    ∃ ρ : KPSmoothLocalQuotientCharts.Coordinates F → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) ρ D.exponential.chart.source ∧
      (∀ x ∈ D.exponential.chart.source, 0 < ρ x) ∧
      Measure.map D.exponential.chart.symm (μ.restrict D.exponential.chart.target) =
        (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict
          D.exponential.chart.source := by
  letI := actualLieChartedSpace F
  letI := actualLieGroup F
  obtain ⟨E, he, hi⟩ := D.inverse_smooth
  have hE : ContMDiffOn (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F))
      (𝓘(ℝ, KPSmoothLocalQuotientCharts.Coordinates F)) (⊤ : ℕ∞) E E.source := by
    apply ((contMDiff_const (c := D.groupCenter)).mul
      (actualLieData F).exponential_smooth).contMDiffOn.congr
    intro a ha
    have hh := D.exponential.exponential_formula a (he ▸ ha)
    rw [← he] at hh
    exact hh.trans (congrArg (D.groupCenter * ·)
      (congrFun (actualLieData_exponential F) a)).symm
  have hC : ∀ g, chartAt (KPSmoothLocalQuotientCharts.Coordinates F) g =
      (rawAffineChart F g).symm :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (raw_lie_exponential_data F)))).2.2
  obtain ⟨ρ, hρ, hp, hm⟩ := @raw_smooth_chart_haar_density F _ _
    (actualLieChartedSpace F) (actualLieGroup F) hC μ hμ E hE hi
  exact ⟨ρ, he ▸ hρ, he ▸ hp, he ▸ hm⟩

theorem group_coordinates_volume_preserving (F : Type) [Field F] [NumberField F] :
    MeasurePreserving (groupCoordinates F) volume volume := by
  have hp := measurePreserving_piCongrLeft
    (fun _ : LieIndex F => (volume : Measure ℝ))
    (lieEnumeration F)
  have he : MeasurePreserving (EuclideanSpace.equiv
      (Fin (groupDimension F)) ℝ) volume volume := PiLp.volume_preserving_ofLp _
  have hp' : MeasurePreserving
      (ContinuousLinearEquiv.piCongrLeft ℝ
        (fun _ : LieIndex F => ℝ)
        (lieEnumeration F)) volume volume := by
    exact hp
  exact hp'.comp he

theorem original_chart_image_measure_density (D : GroupChart F ζ hζ U R P H)
    (μ : Measure (KPSmoothLocalQuotientCharts.ArchGroup F)) (hμ : μ.IsHaarMeasure) :
    ∃ ρ : KPContLocalNorm.Space (groupDimension F) → ℝ,
      ContinuousOn ρ D.T.carrier ∧ (∀ x ∈ D.T.carrier, 0 < ρ x) ∧
      ∀ S : Set (KPContLocalNorm.Space (groupDimension F)), MeasurableSet S →
        S ⊆ D.T.carrier →
        μ ((fun x => D.exponential.chart (groupCoordinates F x)) '' S) =
          ∫⁻ x in S, ENNReal.ofReal (ρ x) := by
  obtain ⟨r, hr, hp, hm⟩ := original_chart_raw_haar_density D μ hμ
  let L := groupCoordinates F
  let e := D.exponential.chart
  have hLT : Set.MapsTo L D.T.carrier e.source := by
    intro x hx
    exact D.closure_source ⟨x, subset_closure hx, rfl⟩
  refine ⟨r ∘ L, hr.continuousOn.comp L.continuous.continuousOn hLT,
    fun x hx => hp (L x) (hLT hx), ?_⟩
  intro S hS hST
  have hLS : L '' S ⊆ e.source := Set.image_subset_iff.mpr (hLT.mono_left hST)
  have hLSm : MeasurableSet (L '' S) := L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  have hpre : e.symm ⁻¹' (L '' S) ∩ e.target = e '' (L '' S) := by
    ext y
    constructor
    · rintro ⟨hy, hyt⟩
      exact ⟨e.symm y, hy, e.right_inv hyt⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, e.map_source (hLS hx)⟩
      change e.symm (e x) ∈ L '' S
      rwa [e.left_inv (hLS hx)]
  have het : IsOpen e.target := by
    letI := actualLieChartedSpace F
    obtain ⟨E, he, _⟩ := D.inverse_smooth
    change IsOpen D.exponential.chart.target
    rw [← he]
    exact E.open_target
  have hraw : μ (e '' (L '' S)) = ∫⁻ x in L '' S, ENNReal.ofReal (r x) := by
    have hh := congrArg (fun m : Measure (KPSmoothLocalQuotientCharts.Coordinates F) => m (L '' S)) hm
    change (Measure.map e.symm (μ.restrict e.target)) (L '' S) =
      ((volume.withDensity (fun x => ENNReal.ofReal (r x))).restrict e.source) (L '' S) at hh
    have hme : AEMeasurable e.symm (μ.restrict e.target) :=
      e.continuousOn_invFun.aemeasurable het.measurableSet
    rw [Measure.map_apply_of_aemeasurable hme hLSm,
      Measure.restrict_apply' het.measurableSet, hpre,
      Measure.restrict_apply hLSm, Set.inter_eq_left.mpr hLS,
      withDensity_apply _ hLSm] at hh
    exact hh
  change μ ((e ∘ L) '' S) = _
  rw [Set.image_comp]
  rw [hraw]
  exact ((group_coordinates_volume_preserving F).setLIntegral_comp_emb
    L.toHomeomorph.measurableEmbedding (fun x => ENNReal.ofReal (r x)) S).symm

end DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2

end

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.Density.CompactPositiveComparison
section






noncomputable section
open MeasureTheory
open scoped ENNReal
namespace DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2

theorem compact_positive_density_lower_bound {E : Type*} [TopologicalSpace E]
    {S K : Set E} {ρ : E → ℝ} (hK : IsCompact K) (hKS : K ⊆ S)
    (hρ : ContinuousOn ρ S) (hpos : ∀ x ∈ S, 0 < ρ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ ρ x := by
  exact hK.exists_forall_le' (hρ.mono hKS) (fun x hx => hpos x (hKS hx))

end DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.GroupCharts.CompatibleProductDensity
section







noncomputable section
open MeasureTheory Topology
open scoped Classical NumberField ENNReal
namespace DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2
open KPContActualSphericalRightFieldIdentification

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem exists_compatible_original_chart_density
    (chart : GroupChart F ζ hζ U R P H)
    (A : Set (KPContLocalNorm.Space (groupDimension F)))
    (hA : IsCompact A) (hAT : A ⊆ chart.T.carrier) :
    ∃ (μArch : Measure (KPSmoothLocalQuotientCharts.ArchGroup F))
      (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
      (ρ : KPContLocalNorm.Space (groupDimension F) → ℝ) (c : ℝ),
      μArch.IsHaarMeasure ∧ ν.IsHaarMeasure ∧
      Measure.map (fun p : KPSmoothLocalQuotientCharts.ArchGroup F ×
          KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * p.2)
          (μArch.prod ν) = R.adelicHaar ∧
      0 < ν (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) ∧
      ν (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) < ⊤ ∧
      ContinuousOn ρ chart.T.carrier ∧
      (∀ x ∈ chart.T.carrier, 0 < ρ x) ∧ 0 < c ∧
      (∀ x ∈ A, c ≤ ρ x) ∧
      ∀ S : Set (KPContLocalNorm.Space (groupDimension F)), MeasurableSet S →
        S ⊆ chart.T.carrier →
        μArch ((fun x => chart.exponential.chart (groupCoordinates F x)) '' S) =
          ∫⁻ x in S, ENNReal.ofReal (ρ x) := by
  have htransport : ∃ ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ),
      ν.IsHaarMeasure ∧
      Measure.map (fun p : KPSmoothLocalQuotientCharts.ArchGroup F ×
          KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * p.2)
          (R.archHaar.prod ν) = R.adelicHaar := by
    rw [← KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_finiteSubgroup_eq F ζ hζ]
    exact @PGLComplex.AdelicSlicesRaw.productHaarTransport F _ _ ζ hζ
      R.adelicHaar R.adelic_isHaar R.archHaar R.arch_isHaar
  obtain ⟨ν, hν, hprod⟩ := htransport
  letI : ν.IsHaarMeasure := hν
  obtain ⟨ρ, hρ, hp, hi⟩ := original_chart_image_measure_density chart R.archHaar R.arch_isHaar
  obtain ⟨c, hc, hb⟩ := compact_positive_density_lower_bound hA hAT hρ hp
  have hmass : 0 < ν (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) :=
    U.toOpenSubgroup.isOpen.measure_pos ν ⟨1, U.toOpenSubgroup.one_mem⟩
  have hmassT : ν (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) < ⊤ :=
    U.isCompact.measure_lt_top
  exact ⟨R.archHaar, ν, ρ, c, R.arch_isHaar, hν, hprod, hmass, hmassT, hρ, hp, hc, hb, hi⟩

end DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.GroupCharts.FiniteLevelTubeDomination
section







noncomputable section
open MeasureTheory Topology
open scoped Classical NumberField ENNReal Manifold ContDiff
namespace DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2
open KPContActualSphericalRightFieldIdentification

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem actual_original_chart_tube_domination
    (chart : GroupChart F ζ hζ U R P H)
    (A : Set (KPContLocalNorm.Space (groupDimension F)))
    (hA : IsCompact A) (hAT : A ⊆ chart.T.carrier) :
    ∃ (μArch : Measure (KPSmoothLocalQuotientCharts.ArchGroup F))
      (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) (C : ℝ),
      μArch.IsHaarMeasure ∧ ν.IsHaarMeasure ∧
      Measure.map (fun p : KPSmoothLocalQuotientCharts.ArchGroup F ×
          KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * p.2)
          (μArch.prod ν) = R.adelicHaar ∧
      0 < ν (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) ∧
      ν (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) < ⊤ ∧
      0 < C ∧
      Measure.map (fun p => KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (chart.groupLift p.1 * p.2))
        ((volume.restrict A).prod
          (ν.restrict (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)))) ≤
        ENNReal.ofReal C • R.quotientHaar := by
  obtain ⟨μArch, ν, ρ, c, hμArch, hν, hprod, hmass, hmassT, hρ, hpos, hc, hb, hi⟩ :=
    exists_compatible_original_chart_density chart A hA hAT
  letI := actualLieChartedSpace F
  letI := actualLieGroup F
  letI : IsTopologicalGroup (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI : T2Space (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI : BorelSpace (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) := ⟨rfl⟩
  letI : BorelSpace (KPSmoothLocalQuotientCharts.ArchGroup F) := ⟨rfl⟩
  letI : BorelSpace (KPSmoothLocalQuotientCharts.X F ζ hζ) := ⟨rfl⟩
  letI := hμArch
  letI := hν
  letI := R.adelic_isHaar
  obtain ⟨e, he⟩ := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_product_splitting F ζ hζ
  letI : SecondCountableTopology (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : SecondCountableTopology (KPSmoothLocalQuotientCharts.ArchGroup F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    e.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (KPSmoothLocalQuotientCharts.ArchGroup F) :=
    (isEmbedding_prodMkLeft (1 : KPFiniteCuspAtlas.FiniteCover F ζ hζ)).secondCountableTopology
  letI : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isEmbedding_prodMkRight (1 : KPSmoothLocalQuotientCharts.ArchGroup F)).secondCountableTopology
  letI : BorelSpace (KPFiniteCuspAtlas.FiniteCover F ζ hζ) := inferInstance
  letI : LocallyCompactSpace (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI : LocallyCompactSpace (KPSmoothLocalQuotientCharts.ArchGroup F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace (KPSmoothLocalQuotientCharts.ArchGroup F) :=
    (isOpenQuotientMap_fst (Y := KPFiniteCuspAtlas.FiniteCover F ζ hζ)).locallyCompactSpace
  letI : LocallyCompactSpace (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isOpenQuotientMap_snd (X := KPSmoothLocalQuotientCharts.ArchGroup F)).locallyCompactSpace
  haveI : SigmaFinite μArch := inferInstance
  haveI : SigmaFinite ν := inferInstance
  let a : KPContLocalNorm.Space (groupDimension F) → KPSmoothLocalQuotientCharts.ArchGroup F :=
    fun x => chart.groupCenter * (actualLieData F).exponential (groupCoordinates F x)
  have hac : Continuous a :=
    (contMDiff_const.mul (actualLieData F).exponential_smooth).continuous.comp
      (groupCoordinates F).continuous
  have haeq : ∀ x ∈ chart.T.carrier, a x = (fun x => chart.exponential.chart (groupCoordinates F x)) x := by
    intro x hx
    change a x = chart.exponential.chart (groupCoordinates F x)
    rw [chart.exponential.exponential_formula _
      (chart.closure_source ⟨x, subset_closure hx, rfl⟩)]
    exact congrArg (chart.groupCenter * ·) (congrFun (actualLieData_exponential F) _)
  let W := a '' A
  let K : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ) := U.toOpenSubgroup
  let k : ℝ≥0∞ := (ENNReal.ofReal c)⁻¹
  have himg : ∀ S, S ⊆ A → a '' S = (fun x => chart.exponential.chart (groupCoordinates F x)) '' S := by
    intro S hS
    apply Set.image_congr
    intro x hx
    exact haeq x (hAT (hS hx))
  have harch : Measure.map a (volume.restrict A) ≤ k • μArch.restrict W := by
    apply Measure.le_iff.mpr
    intro S hS
    rw [Measure.map_apply hac.measurable hS, Measure.restrict_apply (hac.measurable hS),
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    have hT : MeasurableSet (a ⁻¹' S ∩ A) := (hac.measurable hS).inter hA.measurableSet
    have hsub : a ⁻¹' S ∩ A ⊆ A := Set.inter_subset_right
    have hd : ENNReal.ofReal c * volume (a ⁻¹' S ∩ A) ≤
        μArch (a '' (a ⁻¹' S ∩ A)) := by
      rw [himg _ hsub]
      change _ ≤ μArch ((fun x => chart.exponential.chart (groupCoordinates F x)) '' _)
      rw [hi _ hT (hsub.trans hAT)]
      calc
        _ = ∫⁻ x in a ⁻¹' S ∩ A, ENNReal.ofReal c := by simp
        _ ≤ _ := by
          apply setLIntegral_mono' hT
          intro x hx
          exact ENNReal.ofReal_le_ofReal (hb x hx.2)
    have him : a '' (a ⁻¹' S ∩ A) ⊆ S ∩ W := by
      rintro y ⟨x, ⟨hxS, hxA⟩, rfl⟩
      exact ⟨hxS, ⟨x, hxA, rfl⟩⟩
    have hh := mul_le_mul_right (hd.trans (measure_mono him)) k
    rwa [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top] at hh
  let ψ := Homeomorph.prodCongr
    (Homeomorph.refl (KPSmoothLocalQuotientCharts.ArchGroup F))
    (Homeomorph.mulLeft chart.finiteRepresentative)
  let φ := ψ.trans e.toHomeomorph
  have hφ : ∀ p, φ p = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 *
      chart.finiteRepresentative * p.2 := by
    intro p
    change e (p.1, chart.finiteRepresentative * p.2) = _
    rw [he]
    simp only [Subgroup.coe_mul, mul_assoc]
  have hmapφ : Measure.map φ (μArch.prod ν) = R.adelicHaar := by
    have hψ : (ψ : _ → _) = Prod.map id (fun v => chart.finiteRepresentative * v) := rfl
    have heprod : Measure.map e (μArch.prod ν) = R.adelicHaar := by
      convert hprod using 1
      congr 1
      funext p
      exact he p.1 p.2
    change Measure.map (e.toHomeomorph ∘ ψ) (μArch.prod ν) = _
    have hmprod : Measure.map (Prod.map id (fun v => chart.finiteRepresentative * v)) (μArch.prod ν) =
        μArch.prod ν := by
      have hv : Measurable (fun v : KPFiniteCuspAtlas.FiniteCover F ζ hζ => chart.finiteRepresentative * v) :=
        (continuous_const.mul continuous_id).measurable
      rw [← Measure.map_prod_map _ _ measurable_id hv, Measure.map_id, map_mul_left_eq_self]
    rw [← Measure.map_map e.continuous.measurable ψ.continuous.measurable, hψ, hmprod]
    exact heprod
  let C := chart.piece A
  have hC : IsCompact C := chart.piece_compact A hA hAT
  have himgC : φ '' (W ×ˢ K) ⊆ C := by
    rintro g ⟨⟨y, v⟩, ⟨⟨x, hx, rfl⟩, hv⟩, rfl⟩
    refine ⟨x, hx, ⟨v, hv⟩, ?_⟩
    rw [hφ, haeq x (hAT hx)]
    rfl
  have hrestrict : Measure.map φ ((μArch.restrict W).prod (ν.restrict K)) ≤
      R.adelicHaar.restrict C := by
    rw [Measure.prod_restrict,
      ← φ.injective.preimage_image (W ×ˢ K), ← φ.measurableEmbedding.restrict_map,
      hmapφ]
    exact Measure.restrict_mono himgC le_rfl
  have hprodle : (Measure.map a (volume.restrict A)).prod (ν.restrict K) ≤
      k • ((μArch.restrict W).prod (ν.restrict K)) := by
    simpa only [Measure.prod_smul_left] using Measure.prod_mono harch (le_rfl : ν.restrict K ≤ ν.restrict K)
  let q := KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
  have hq : Measurable q := continuous_quotient_mk'.measurable
  obtain ⟨N, hN⟩ := compact_haar_recipe_pushforward_bound F ζ hζ R C hC
  have hfull : Measure.map (fun p => KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (chart.groupLift p.1 * p.2)) ((volume.restrict A).prod (ν.restrict K)) =
      Measure.map (q ∘ φ ∘ Prod.map a id) ((volume.restrict A).prod (ν.restrict K)) := by
    apply Measure.map_congr
    have hae : ∀ᵐ p ∂(volume.restrict A).prod (ν.restrict K), p.1 ∈ A :=
      (Measure.quasiMeasurePreserving_fst).ae (ae_restrict_mem hA.measurableSet)
    filter_upwards [hae] with p hp
    change q (chart.groupLift p.1 * p.2) = q (φ (a p.1, p.2))
    rw [hφ, haeq p.1 (hAT hp)]
    rfl
  have hbound : Measure.map (fun p => KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (chart.groupLift p.1 * p.2)) ((volume.restrict A).prod (ν.restrict K)) ≤
      (k * (N : ℝ≥0∞)) • R.quotientHaar := by
    rw [hfull, ← Measure.map_map hq (φ.continuous.measurable.comp (hac.measurable.prodMap measurable_id)),
      ← Measure.map_map φ.continuous.measurable (hac.measurable.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hac.measurable measurable_id, Measure.map_id]
    calc
      _ ≤ Measure.map q (Measure.map φ (k • ((μArch.restrict W).prod (ν.restrict K)))) :=
        Measure.map_mono (Measure.map_mono hprodle φ.continuous.measurable) hq
      _ = k • Measure.map q (Measure.map φ ((μArch.restrict W).prod (ν.restrict K))) := by
        rw [Measure.map_smul k φ.continuous.measurable.aemeasurable,
          Measure.map_smul k hq.aemeasurable]
      _ ≤ k • ((N : ℝ≥0∞) • R.quotientHaar) := by
        apply smul_le_smul_left
        exact (Measure.map_mono hrestrict hq).trans hN
      _ = _ := by rw [smul_smul]
  refine ⟨μArch, ν, (N : ℝ) / c + 1, hμArch, hν, hprod, hmass, hmassT,
    by positivity, hbound.trans ?_⟩
  apply Measure.le_iff.mpr
  intro S hS
  simp only [Measure.smul_apply, smul_eq_mul]
  apply mul_le_mul_left
  change (ENNReal.ofReal c)⁻¹ * (N : ℝ≥0∞) ≤ ENNReal.ofReal ((N : ℝ) / c + 1)
  rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_div_of_pos hc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.GroupCharts.TubeMeasureComparison
section






noncomputable section
open MeasureTheory Topology
open scoped Classical NumberField ENNReal
namespace DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2
open KPContActualSphericalRightFieldIdentification

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

def chartTube (chart : GroupChart F ζ hζ U R P H)
    (p : KPContLocalNorm.Space (groupDimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    KPSmoothLocalQuotientCharts.X F ζ hζ :=
  KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (chart.groupLift p.1 * p.2)

theorem group_chart_full_tube_haar_domination
    (chart : GroupChart F ζ hζ U R P H)
    (A : Set (KPContLocalNorm.Space (groupDimension F)))
    (hA : IsCompact A) (hAT : A ⊆ chart.T.carrier) :
    ∃ (μArch : Measure (KPSmoothLocalQuotientCharts.ArchGroup F))
      (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) (C : ℝ),
      μArch.IsHaarMeasure ∧ ν.IsHaarMeasure ∧
      Measure.map (fun p : KPSmoothLocalQuotientCharts.ArchGroup F ×
          KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * p.2)
          (μArch.prod ν) = R.adelicHaar ∧
      0 < ν (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) ∧
      ν (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) < ⊤ ∧
      0 < C ∧
      Measure.map (chartTube chart)
        ((volume.restrict A).prod
          (ν.restrict (U.toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ)))) ≤
        ENNReal.ofReal C • R.quotientHaar := by
  exact actual_original_chart_tube_domination chart A hA hAT

end DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.ChartL2Bounds
section








noncomputable section
open MeasureTheory Topology
open scoped Classical NumberField ENNReal
namespace DedekindZetaZeroFree.FourierContinuation.ResidualOutputSobolev
open KPContActualSphericalRightFieldIdentification KPMsGreenFlux KPGroupChartFullTubeHaarL2
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
theorem exists_original_chart_l2_bound
    (chart : GroupChart F ζ hζ U R P H)
    (A : Set (KPContLocalNorm.Space (groupDimension F)))
    (hA : IsCompact A) (hAT : A ⊆ chart.T.carrier) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : KPSmoothLocalQuotientCharts.X F ζ hζ → ℂ,
      MemLp f 2 R.quotientHaar →
      (∀ (v : U.toOpenSubgroup) (g : Cover F ζ hζ),
        f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (g * v.val.val)) =
        f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) →
      MemLp (fun x => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (chart.groupLift x))) 2 (volume.restrict A) ∧
      lpNorm (fun x => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (chart.groupLift x))) 2 (volume.restrict A) ≤ C * lpNorm f 2 R.quotientHaar := by
  obtain ⟨μArch, ν, D, hμArch, hν, hprod, hmass, hmassT, hD, hdom⟩ :=
    group_chart_full_tube_haar_domination chart A hA hAT
  let V : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ) := U.toOpenSubgroup
  let μ : Measure (KPContLocalNorm.Space (groupDimension F)) := volume.restrict A
  let σ : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ) := ν.restrict V
  haveI : SFinite μ := inferInstance
  haveI : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr hmassT.ne
  have hσ : σ Set.univ ≠ 0 := by
    simpa only [σ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, V] using hmass.ne'
  have hc : ContinuousOn chart.groupLift chart.T.carrier := by
    obtain ⟨E, he, hi⟩ := chart.inverse_smooth
    have hmaps : Set.MapsTo (groupCoordinates F) chart.T.carrier E.source := by
      intro x hx
      rw [he]
      exact chart.closure_source ⟨x, subset_closure hx, rfl⟩
    have hins := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1
    letI : IsTopologicalGroup (Cover F ζ hζ) :=
      (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
    have hh := (hins.continuousOn.comp (E.continuousOn.comp (groupCoordinates F).continuous.continuousOn hmaps)
      (fun x hx => Set.mem_univ _)).mul_const (chart.finiteRepresentative : Cover F ζ hζ)
    convert hh using 1
    funext x
    rw [GroupChart.groupLift, ← he]
    rfl
  have htube : AEMeasurable (chartTube chart) (μ.prod σ) := by
    letI : IsTopologicalGroup (Cover F ζ hζ) :=
      (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
    have hcont : ContinuousOn (chartTube chart) (A ×ˢ V) := by
      have hl : ContinuousOn (fun p : KPContLocalNorm.Space (groupDimension F) ×
          KPFiniteCuspAtlas.FiniteCover F ζ hζ => chart.groupLift p.1) (A ×ˢ V) :=
        (hc.mono hAT).comp continuousOn_fst (fun x (hx : x ∈ A ×ˢ V) => hx.1)
      have hr : ContinuousOn (fun p : KPContLocalNorm.Space (groupDimension F) ×
          KPFiniteCuspAtlas.FiniteCover F ζ hζ => (p.2 : Cover F ζ hζ)) (A ×ˢ V) :=
        continuous_subtype_val.continuousOn.comp continuousOn_snd (fun x hx => Set.mem_univ _)
      exact continuous_quotient_mk'.continuousOn.comp (hl.mul hr) (fun x hx => Set.mem_univ _)
    have hae : ∀ᵐ p ∂μ.prod σ, p ∈ A ×ˢ V := by
      have hx : ∀ᵐ p ∂μ.prod σ, p.1 ∈ A :=
        (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := σ)).ae (ae_restrict_mem hA.measurableSet)
      have hv : ∀ᵐ p ∂μ.prod σ, p.2 ∈ V :=
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := σ)).ae
          (ae_restrict_mem U.toOpenSubgroup.isOpen.measurableSet)
      exact hx.and hv
    have hm := hcont.aemeasurable (μ := μ.prod σ)
      (hA.measurableSet.prod U.toOpenSubgroup.isOpen.measurableSet)
    rw [Measure.restrict_eq_self_of_ae_mem hae] at hm
    exact hm
  obtain ⟨C, hC, hbound⟩ := exists_full_tube_l2_transfer_constant_ae μ σ R.quotientHaar
    (chartTube chart) htube ENNReal.ofReal_ne_top hdom hσ
  refine ⟨C,hC,?_⟩
  intro f hf hlevel
  apply hbound f hf (fun x => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
    (chart.groupLift x)))
  have hae : ∀ᵐ p ∂μ.prod σ, p ∈ A ×ˢ V := by
    have hx : ∀ᵐ p ∂μ.prod σ, p.1 ∈ A :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := σ)).ae (ae_restrict_mem hA.measurableSet)
    have hv : ∀ᵐ p ∂μ.prod σ, p.2 ∈ V :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := σ)).ae (ae_restrict_mem U.toOpenSubgroup.isOpen.measurableSet)
    exact hx.and hv
  filter_upwards [hae] with p hp
  exact hlevel ⟨p.2,hp.2⟩ (chart.groupLift p.1)
end DedekindZetaZeroFree.FourierContinuation.ResidualOutputSobolev

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ArchimedeanWeylCovariance
section







noncomputable section
open scoped NumberField Classical
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

theorem actual_forward_arch_covariance
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (s : ℂ) (v : S) (u : NumberField.InfinitePlace F → ℝ)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (∫ x : Adeles F, KPContActualSphericalFlatStage.L F ζ hζ U ι s v
      (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x *
        ((KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ u).val * g))
      ∂KPAdditiveHaar.adelicMeasure F) =
    Complex.exp (((2 : ℂ) / 3 - 2 * s) * ((∑ w, u w : ℝ) : ℂ)) *
      (∫ x : Adeles F, KPContActualSphericalFlatStage.L F ζ hζ U ι s v
        (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g)
        ∂KPAdditiveHaar.adelicMeasure F) := by
  simp_rw [forward_integrand_arch_transport F ζ hζ U ι s v u]
  rw [integral_const_mul, integral_arch_mul F ζ hζ u _
    (standard_measurable F ζ hζ U ι s v g)]
  rw [← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chamber.OutgoingZeroModeTails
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

abbrev level := KPContActualAllCuspSource.level F ζ hζ C R P H U
abbrev Cusps := KPContActualAllCuspSource.Cusps F ζ hζ C R P H U
abbrev atlas := H.atlas (level F ζ hζ C R P H U)
abbrev d := KPCuspLogShape.dimension F
abbrev V : Set ℂ := KPContActualChamberNormalSeries.V

theorem exponent_margin (s : ℂ) (hs : s ∈ V) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(d F : ℝ) * t) * ‖KPChamberOutgoingL2.outgoingFactor (d F) s t‖ ≤
      Real.exp (-(d F : ℝ) * t) := by
  have hc : 0 ≤ (d F : ℝ) := Nat.cast_nonneg _
  have hs' : (1 : ℝ) / 3 < s.re := hs
  have he : ‖KPChamberOutgoingL2.outgoingFactor (d F) s t‖ ≤ 1 := by
    rw [KPChamberOutgoingL2.outgoingFactor, Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hex : ((d F : ℂ) * ((2 / 3 : ℂ) - 2 * s) * (t : ℂ)).re =
        (d F : ℝ) * (2 / 3 - 2 * s.re) * t := by simp
    rw [hex]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)) ht
  exact mul_le_of_le_one_right (Real.exp_nonneg _) he

variable (a : Cusps F ζ hζ C R P H U)

abbrev geometry := KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a
abbrev KernelTorus := KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a
abbrev ZeroFiber := KPContFlatCuspIncomingEvaluation.ZeroFiber F ζ hζ C R P H U a
abbrev LocalZeroSections := KPContFlatCuspIncomingEvaluation.LocalZeroSections F ζ hζ C R P H U a
abbrev Chart := Fin (geometry F ζ hζ C R P H U a).atlas.chartCount

theorem unitary (u) (v : ZeroFiber F ζ hζ C R P H U a) :
    ‖((KPContFlatCuspIncomingEvaluation.frequencies F ζ hζ C R P H U a).constantSystem.transport u v).val 0‖ =
      ‖v.val 0‖ := by
  exact (KPContFlatCuspIncomingEvaluation.frequencies F ζ hζ C R P H U a).constantSystem.unitary u v

def endMeasure : Measure (KPCuspCharts.Coordinates F) :=
  (H.disintegration (level F ζ hζ C R P H U)).componentWeight a.1 •
    (((volume.prod (geometry F ζ hζ C R P H U a).shapeMeasure).prod
      (KPCuspCharts.radialMeasure (d F))).restrict
        {p | p.1 ∈ (geometry F ζ hζ C R P H U a).fundamentalDomain})

def tail (A : ℝ) : Set (KPCuspCharts.Coordinates F) := {p | A < p.2}

theorem end_exponential_mass_finite (κ : ℝ) (hκ : κ < 2*(d F : ℝ)) (A : ℝ) :
    (∫⁻ p in tail F A, ENNReal.ofReal (Real.exp (κ*p.2))
      ∂endMeasure F ζ hζ C R P H U a) < (⊤ : ℝ≥0∞) := by
  let G := geometry F ζ hζ C R P H U a
  let μ : Measure (KPCuspCharts.Cross F) :=
    (volume : Measure (KPCuspCharts.Horizontal F)).prod G.shapeMeasure
  let D := G.fundamentalDomain
  let ν := KPCuspCharts.radialMeasure (d F)
  let w := (H.disintegration (level F ζ hζ C R P H U)).componentWeight a.1
  have hrad : (∫⁻ t in Set.Ioi A, ENNReal.ofReal (Real.exp (κ*t)) ∂ν) < (⊤ : ℝ≥0∞) := by
    dsimp [ν, KPCuspCharts.radialMeasure]
    rw [restrict_withDensity measurableSet_Ioi]
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have he : (fun t : ℝ => ENNReal.ofReal (Real.exp (-2 * (KPCuspLogShape.dimension F : ℝ) * t)) *
        ENNReal.ofReal (Real.exp (κ*t))) =
        (fun t => ENNReal.ofReal (Real.exp ((κ-2*(KPCuspLogShape.dimension F : ℝ))*t))) := by
      funext t
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    simp only [Pi.mul_apply]
    rw [he, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (by linarith : κ-2*(KPCuspLogShape.dimension F : ℝ) < 0) A)
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
    exact ENNReal.ofReal_lt_top
  letI := KPCompactGreen.fundamentalDomain_finiteMeasure G
  have hμ : μ D < (⊤ : ℝ≥0∞) := by
    change (volume.prod G.shapeMeasure) G.fundamentalDomain < (⊤ : ℝ≥0∞)
    rw [← Measure.restrict_apply_univ G.fundamentalDomain]
    exact measure_lt_top _ _
  letI := G.haar_shapeMeasure
  letI : SFinite μ := by dsimp [μ]; infer_instance
  letI : SFinite ν := by dsimp [ν, KPCuspCharts.radialMeasure]; infer_instance
  have hm : ((μ.prod ν).restrict {p : KPCuspCharts.Coordinates F | p.1 ∈ D}).restrict
      {p | A < p.2} = (μ.restrict D).prod (ν.restrict (Set.Ioi A)) := by
    have ht : MeasurableSet {p : KPCuspCharts.Coordinates F | A < p.2} :=
      measurableSet_Ioi.preimage measurable_snd
    rw [Measure.restrict_restrict ht, Measure.prod_restrict]
    congr 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioi]
    exact and_comm
  change (∫⁻ p in {p : KPCuspCharts.Coordinates F | A < p.2},
    ENNReal.ofReal (Real.exp (κ*p.2)) ∂w • ((μ.prod ν).restrict {p | p.1 ∈ D})) < (⊤ : ℝ≥0∞)
  rw [Measure.restrict_smul, lintegral_smul_measure]
  rw [hm, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top ((H.disintegration _).finite_componentWeight a.1)
    (ENNReal.mul_lt_top hrad hμ)

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)
variable (f : ℂ → S)
variable (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B
  KPContinuation.spectralDomain f χ)

def cutoff (s : ℂ) (p : KPCuspCharts.Coordinates F) : ℂ :=
  KPContActualCutoffSmoothDescent.frameValue F ζ hζ C R P H U
    (source.descent.cutoff s) a p

def correctionSheet (s : ℂ) (t : ℝ) (x : KPCuspCharts.Horizontal F)
    (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) : ℂ :=
  KPContActualChamberNormalSeries.E F ζ hζ U ι f s
    (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t x b ε) -
  KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
    (source.descent.cutoff s)
    (KPContActualCutoffSmoothDescent.coveredPoint F ζ hζ C R P H U a ε ((x,b),t))

theorem cutoff_scalar_horizontal (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) (ht : B.τ < t)
    (x y : KPCuspCharts.Horizontal F) :
    KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.cutoff s)
      (KPContActualCutoffSmoothDescent.coveredPoint F ζ hζ C R P H U a ε ((x,b),t)) =
    KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.cutoff s)
      (KPContActualCutoffSmoothDescent.coveredPoint F ζ hζ C R P H U a ε ((y,b),t)) := by
  simp only [KPContActualCutoffSmoothDescent.scalar_coveredPoint,
    source.descent.cutoff_frame s hs a ((x,b),t) ht,
    source.descent.cutoff_frame s hs a ((y,b),t) ht,
    KPContActualCutoffSmoothDescent.incomingValue,
    KPContFlatCuspIncomingEvaluation.W,
    KPContFlatCuspIncomingEvaluation.zeroProjection_formula]

theorem correctionSheet_representative (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (s : ℂ) (hs : s ∈ V) (t : ℝ) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F) (ht : B.τ < t) (x y : KPCuspCharts.Horizontal F)
    (hxy : (QuotientAddGroup.mk x : KernelTorus F ζ hζ C R P H U a) = QuotientAddGroup.mk y) :
    correctionSheet F ζ hζ C R P H U a ι B f χ source s t x b ε =
      correctionSheet F ζ hζ C R P H U a ι B f χ source s t y b ε := by
  have hsΩ : s ∈ KPContinuation.spectralDomain := by
    change -(1 : ℝ) / 6 < s.re
    change (1 : ℝ) / 3 < s.re at hs
    linarith
  have he := KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_representative
    F ζ hζ C R P H U ι hι f hf a s hs t x y b ε hxy
  simp only [KPContActualChamberCasimirJets.cuspSheet,
    KPContActualChamberCasimirJets.jet, iteratedDerivWithin_zero] at he
  unfold correctionSheet
  rw [he, cutoff_scalar_horizontal F ζ hζ C R P H U a ι B f χ source s hsΩ t b ε ht x y]

theorem correctionSheet_kernel_continuous (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (s : ℂ) (hs : s ∈ V) (t : ℝ) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F) (ht : B.τ < t) :
    Continuous (fun z : KernelTorus F ζ hζ C R P H U a =>
      correctionSheet F ζ hζ C R P H U a ι B f χ source s t (Quotient.out z) b ε) := by
  have hsΩ : s ∈ KPContinuation.spectralDomain := by
    change -(1 : ℝ) / 6 < s.re
    change (1 : ℝ) / 3 < s.re at hs
    linarith
  let u : KPCuspCharts.Horizontal F → ℂ := fun x =>
    correctionSheet F ζ hζ C R P H U a ι B f χ source s t x b ε
  have hu : Continuous u := by
    have hh := (KPContActualChamberNormalSeries.smooth F ζ hζ U ι f hι hf s hs).1
    have harch : Continuous (fun x : KPCuspCharts.Horizontal F => KPCuspCharts.toArch F ((x,b),t)) :=
      (KPCuspCharts.toArch_contDiff F).continuous.comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have hsec := (KPContSectorArchSphericalFibers.section_continuous F ζ hζ).comp harch
    have hins := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp hsec
    have he : Continuous (fun x : KPCuspCharts.Horizontal F =>
        KPContActualChamberNormalSeries.E F ζ hζ U ι f s
          (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t x b ε)) := by
      simpa only [KPContFlatCuspIncomingEvaluation.cuspGroup,
        KPContFlatCuspIncomingEvaluation.localGroup, Function.comp_def, Pi.mul_apply] using
        hh.comp (continuous_const.mul (hins.mul continuous_const))
    have heq : u = fun x => KPContActualChamberNormalSeries.E F ζ hζ U ι f s
          (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t x b ε) -
        KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.cutoff s)
          (KPContActualCutoffSmoothDescent.coveredPoint F ζ hζ C R P H U a ε ((0,b),t)) := by
      funext x
      unfold u correctionSheet
      rw [cutoff_scalar_horizontal F ζ hζ C R P H U a ι B f χ source s hsΩ t b ε ht x 0]
    rw [heq]
    exact he.sub continuous_const
  have hrel : ∀ x y, (QuotientAddGroup.leftRel
      (KPCuspCharts.translationLattice F (KPCuspGenuineMonodromy.kernelLattice
        (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a)
        (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a)
        (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a)))).r x y → u x = u y := by
    intro x y h
    exact correctionSheet_representative F ζ hζ C R P H U a ι B f χ source hι hf
      s hs t b ε ht x y (Quotient.sound h)
  have heq : (fun z : KernelTorus F ζ hζ C R P H U a => u (Quotient.out z)) =
      Quotient.lift u hrel := by
    funext z
    conv_rhs => rw [← Quotient.out_eq z]
    rfl
  change Continuous (fun z : KernelTorus F ζ hζ C R P H U a => u (Quotient.out z))
  rw [heq]
  exact hu.quotient_lift hrel

theorem correctionSheet_kernel_integrable (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (s : ℂ) (hs : s ∈ V) (t : ℝ) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F) (ht : B.τ < t) :
    Integrable (fun z : KernelTorus F ζ hζ C R P H U a =>
      correctionSheet F ζ hζ C R P H U a ι B f χ source s t (Quotient.out z) b ε)
      (fiberMeasure F ζ hζ C R P H U a) := by
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := kernelTorus_borelSpace F ζ hζ C R P H U a
  letI := fiber_probability F ζ hζ C R P H U a
  exact (correctionSheet_kernel_continuous F ζ hζ C R P H U a ι B f χ source
    hι hf s hs t b ε ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def zeroMode (s : ℂ) (t : ℝ) (b : KPCuspCharts.Shape F) : ZeroFiber F ζ hζ C R P H U a :=
  KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
    (fun ε => ∫ z : KernelTorus F ζ hζ C R P H U a,
      correctionSheet F ζ hζ C R P H U a ι B f χ source s t (Quotient.out z) b ε
      ∂fiberMeasure F ζ hζ C R P H U a)

def standardIntegral (s : ℂ) (g : KPGlobalTorusFunctionData.G F ζ hζ) : ℂ :=
  ∫ x : KPGlobalTorusFunctionData.Adeles F,
    KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ) *
        KPGlobalTorusFunctionData.N F ζ hζ x * g)
    ∂KPAdditiveHaar.adelicMeasure F

def coefficient (s : ℂ) (b : KPCuspCharts.Shape F) : ZeroFiber F ζ hζ C R P H U a :=
  KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
    (fun ε => standardIntegral F ζ hζ U ι f s
      (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a 0 0 b ε))

private theorem inverse_fixed {z c : ℂ} (hz : z ≠ 0) (h : z * c = c) : z⁻¹ * c = c := by
  calc z⁻¹ * c = z⁻¹ * (z * c) := congrArg (z⁻¹ * ·) h.symm
       _ = c := by rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]

private theorem average_fixed {I : Type*} [Fintype I] [Nonempty I]
    (w : I → ℂ) (c : ℂ) (hw : ∀ i, w i * c = c) :
    ((Fintype.card I : ℂ)⁻¹ * ∑ i, w i) * c = c := by
  rw [mul_assoc, Finset.sum_mul]
  simp_rw [hw]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

set_option maxHeartbeats 1200000 in

theorem zeroProjection_reconstruct (v : ZeroFiber F ζ hζ C R P H U a) :
    KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
      (fun ε => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * v.val 0) = v := by
  letI := Fintype.ofFinite (rootsOfUnity 3 F)
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).finite_deck
  letI := Fintype.ofFinite (KPContFlatCuspIncomingEvaluation.TranslationDeck F ζ hζ C R P H U a)
  letI := Fintype.ofFinite (KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
    (KPContFlatCuspIncomingEvaluation.atlasLevel F ζ hζ C R P H U))
  apply Subtype.ext
  funext z
  rw [KPContFlatCuspIncomingEvaluation.zeroProjection_formula, v.property.2 z]
  unfold KPContFlatCuspIncomingEvaluation.projectedScalar
  have hs : ((Fintype.card (rootsOfUnity 3 F) : ℂ)⁻¹ * ∑ ε : rootsOfUnity 3 F,
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)⁻¹ *
        ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * v.val 0)) = v.val 0 := by
    simp only [← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rw [hs, mul_assoc]
  rw [average_fixed (fun η : KPContSectorPhaseComponentCharts.centralLevel F ζ hζ
    (KPContFlatCuspIncomingEvaluation.atlasLevel F ζ hζ C R P H U) =>
      (KPCuspGenuineMonodromy.chi F ζ hζ η.val : ℂ)⁻¹)
    (v.val 0) (fun η => inverse_fixed (Units.ne_zero _) (v.property.1.1 0 η.val η.property))]
  apply average_fixed
  intro q
  unfold KPContFlatCuspIncomingEvaluation.deckCoefficient
  apply inverse_fixed (Units.ne_zero _)
  have hv := (v.property.1.2 (Quotient.out q) 0).symm
  simpa only [v.property.2, QuotientAddGroup.mk_zero] using hv

theorem standardIntegral_height (s : ℂ) (t : ℝ) (b : KPCuspCharts.Shape F)
    (ε : rootsOfUnity 3 F) :
    standardIntegral F ζ hζ U ι f s
      (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a t 0 b ε) =
    KPChamberOutgoingL2.outgoingFactor (d F) s t *
      standardIntegral F ζ hζ U ι f s
        (KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ C R P H U a ε).val := by
  have hhorizontal : KPContinuation.ChamberFlatCasimir.horizontalAdele F ζ hζ
      (KPCuspCharts.toArch F ((0,b),t)) = 0 := by
    funext w
    simp [KPContinuation.ChamberFlatCasimir.horizontalAdele, KPCuspCharts.toArch]
    rfl
  have hheights : KPContinuation.ChamberFlatCasimir.heights F ζ hζ
      (KPCuspCharts.toArch F ((0,b),t)) =
      (fun w => t + (b : Fin (d F) → ℝ)
        (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)) := by
    funext w
    simp [KPContinuation.ChamberFlatCasimir.heights, KPCuspCharts.toArch]
  have hb : (∑ w : NumberField.InfinitePlace F, (b : Fin (d F) → ℝ)
      (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)) = 0 := by
    rw [Equiv.sum_comp (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ)]
    simpa [KPCuspLogShape.sumCoordinates, KPCuspLogShape.hyperplane] using b.property
  unfold standardIntegral
  rw [KPContFlatCuspIncomingEvaluation.localGroup,
    KPContinuation.ChamberFlatCasimir.iwasawa_insertion, hhorizontal]
  rw [show KPGlobalTorusFunctionData.N F ζ hζ ((0,0) : KPGlobalTorusFunctionData.Adeles F) = 1 from
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one]
  rw [one_mul]
  rw [hheights, KPContinuation.ChamberOutgoingSource.actual_forward_arch_covariance]
  congr 1
  rw [Finset.sum_add_distrib, hb, add_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← KPContFlatArchDiagonalMultiplier.complexDimension_eq_card F ζ hζ,
    KPContFlatArchDiagonalMultiplier.complexDimension_eq F ζ hζ]
  unfold KPChamberOutgoingL2.outgoingFactor d
  push_cast
  congr 1
  ring

theorem outgoing_formula (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (s : ℂ) (hs : s ∈ V) (t : ℝ) (b : KPCuspCharts.Shape F)
    (ht : T + 1 ≤ t) (hbuffer : B.τ < t) :
    zeroMode F ζ hζ C R P H U a ι B f χ source s t b =
      KPChamberOutgoingL2.outgoingFactor (d F) s t • coefficient F ζ hζ C R P H U a ι f s b := by
  have hsΩ : s ∈ KPContinuation.spectralDomain := by
    change -(1 : ℝ) / 6 < s.re
    change (1 : ℝ) / 3 < s.re at hs
    linarith
  let W := KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U a ι s (f s) t b
  have hcut : ∀ x ε,
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.cutoff s)
        (KPContActualCutoffSmoothDescent.coveredPoint F ζ hζ C R P H U a ε ((x,b),t)) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * W.val 0 := by
    intro x ε
    rw [KPContActualCutoffSmoothDescent.scalar_coveredPoint,
      source.descent.cutoff_frame s hsΩ a ((x,b),t) hbuffer,
      (χ a).one_above t ht]
    simp only [Complex.ofReal_one, one_mul, KPContActualCutoffSmoothDescent.incomingValue]
    exact congrArg ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * ·) (W.property.2 _)
  letI := fiber_probability F ζ hζ C R P H U a
  have hE : ∀ ε, Integrable (fun z : KernelTorus F ζ hζ C R P H U a =>
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s
        (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out z) b ε))
      (fiberMeasure F ζ hζ C R P H U a) := by
    intro ε
    simpa only [KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet,
      iteratedDerivWithin_zero] using
      KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_integrable
        F ζ hζ C R P H U ι hι f hf a s hs t b ε
  have hdiff : (fun ε => ∫ z : KernelTorus F ζ hζ C R P H U a,
      correctionSheet F ζ hζ C R P H U a ι B f χ source s t (Quotient.out z) b ε
      ∂fiberMeasure F ζ hζ C R P H U a) =
      (fun ε => ∫ z : KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberNormalSeries.E F ζ hζ U ι f s
          (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out z) b ε)
        ∂fiberMeasure F ζ hζ C R P H U a) -
      (fun ε => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * W.val 0) := by
    funext ε
    unfold correctionSheet
    simp_rw [hcut]
    rw [integral_sub (hE ε) (integrable_const _)]
    simp
  unfold zeroMode
  rw [hdiff, map_sub, zeroProjection_reconstruct,
    KPContinuation.ChamberOutgoingSource.actual_projected_kernel_period_eq F ζ hζ C R P H U ι f hι hf s hs a t b,
    KPContinuation.ChamberOutgoingSource.actual_projected_upper_constantTerm_eq F ζ hζ C R P H U ι f hι hf s hs a t b]
  rw [← KPContFlatCuspIncomingEvaluation.incoming_formula F ζ hζ C R P H U a ι s hsΩ (f s) t b]
  change W + _ - W = _
  rw [add_sub_cancel_left]
  have hforward : (fun ε => standardIntegral F ζ hζ U ι f s
      (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a t 0 b ε)) =
      KPChamberOutgoingL2.outgoingFactor (d F) s t •
      (fun ε => standardIntegral F ζ hζ U ι f s
        (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a 0 0 b ε)) := by
    funext ε
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [standardIntegral_height F ζ hζ C R P H U a ι f s t b ε,
      standardIntegral_height F ζ hζ C R P H U a ι f s 0 b ε]
    simp [KPChamberOutgoingL2.outgoingFactor]
  change KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
    (fun ε => standardIntegral F ζ hζ U ι f s
      (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a t 0 b ε)) = _
  rw [hforward, map_smul]
  rfl

theorem coefficient_shape_constant (s : ℂ) (b c : KPCuspCharts.Shape F) :
    coefficient F ζ hζ C R P H U a ι f s b = coefficient F ζ hζ C R P H U a ι f s c := by
  unfold coefficient
  congr 1
  funext ε
  rw [standardIntegral_height F ζ hζ C R P H U a ι f s 0 b ε,
    standardIntegral_height F ζ hζ C R P H U a ι f s 0 c ε]

private theorem monodromy_preserves_fiber (g : KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a) :
    MeasurePreserving ((KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).monodromy g)
      (fiberMeasure F ζ hζ C R P H U a) (fiberMeasure F ζ hζ C R P H U a) := by
  let D := KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a
  let M0 := KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a
  let μ := fiberMeasure F ζ hζ C R P H U a
  letI := kernelTorus_borelSpace F ζ hζ C R P H U a
  letI := M0.compact
  letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
  letI := fiber_probability F ζ hζ C R P H U a
  let M := M0.monodromy g
  let e : KernelTorus F ζ hζ C R P H U a ≃ₜ KernelTorus F ζ hζ C R P H U a :=
    M.trans (Homeomorph.addRight (-M 0))
  have hadd : ∀ x y, e (x+y) = e x + e y := by
    intro x y
    induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
        obtain ⟨A,hA,hc⟩ := D.upper g.val g.property
        change M (QuotientAddGroup.mk x + QuotientAddGroup.mk y) + -M 0 =
          (M (QuotientAddGroup.mk x) + -M 0) + (M (QuotientAddGroup.mk y) + -M 0)
        simp only [← sub_eq_add_neg]
        rw [← QuotientAddGroup.mk_add]
        have hz : (0 : KernelTorus F ζ hζ C R P H U a) =
            QuotientAddGroup.mk (0 : KPCuspCharts.Horizontal F) := rfl
        simp only [M, hz, M0.monodromy_formula g A _ hA hc]
        simp only [Pi.zero_apply, mul_zero, zero_add]
        rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub,
          ← QuotientAddGroup.mk_add]
        congr 1
        ext i
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
  let eadd : KernelTorus F ζ hζ C R P H U a ≃ₜ+ KernelTorus F ζ hζ C R P H U a :=
    ⟨{e.toEquiv with map_add' := hadd}, e.continuous, e.symm.continuous⟩
  letI : (μ.map eadd).IsAddHaarMeasure := eadd.isAddHaarMeasure_map μ
  letI : IsProbabilityMeasure (μ.map eadd) :=
    (Measure.isProbabilityMeasure_map_iff eadd.continuous.measurable.aemeasurable).mpr inferInstance
  have ha : MeasurePreserving eadd μ μ :=
    ⟨eadd.continuous.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  have hp := (measurePreserving_add_right μ (M 0)).comp ha
  convert hp using 1
  ext z
  change M z = (M z + -M 0) + M 0
  abel

private theorem kernel_mean_unit_covariance (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (s : ℂ) (hs : s ∈ V) (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F)
    (g : KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a) :
    let D := KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a
    let b' := b + KPCuspLogShape.logarithm F H.totallyComplex D.E D.integralUnits (Additive.ofMul (D.ratio g))
    (∫ z : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s
        (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out z) b' ε)
      ∂fiberMeasure F ζ hζ C R P H U a) =
    (KPCuspGenuineMonodromy.chi F ζ hζ (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a g) : ℂ) *
      (∫ z : KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberNormalSeries.E F ζ hζ U ι f s
          (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out z) b ε)
        ∂fiberMeasure F ζ hζ C R P H U a) := by
  dsimp only
  let D := KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a
  let b' := b + KPCuspLogShape.logarithm F H.totallyComplex D.E D.integralUnits (Additive.ofMul (D.ratio g))
  let M := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).monodromy g
  let φ : KPCuspCharts.Shape F → KernelTorus F ζ hζ C R P H U a → ℂ := fun b z =>
    KPContActualChamberNormalSeries.E F ζ hζ U ι f s
      (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out z) b ε)
  have hm (z : KernelTorus F ζ hζ C R P H U a) : φ b' (M z) =
      (KPCuspGenuineMonodromy.chi F ζ hζ (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a g) : ℂ) * φ b z := by
    obtain ⟨A,hA,hc⟩ := D.upper g g.property
    let x := Quotient.out z
    let x' : KPCuspCharts.Horizontal F := fun i => KPCuspCharts.embedding F ((D.ratio g : Fˣ) : F) i * x i +
      KPCuspCharts.embedding F (A 0 1 / A 1 1) i
    have hx : (QuotientAddGroup.mk x : KernelTorus F ζ hζ C R P H U a) = z := Quotient.out_eq _
    have hmx : M z = QuotientAddGroup.mk x' := by
      rw [← hx]
      exact (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).monodromy_formula g A x hA hc
    have hp : (geometry F ζ hζ C R P H U a).crossAction g (x,b) = (x',b') := by
      rw [(geometry F ζ hζ C R P H U a).crossAction_formula g A hA hc]
      rfl
    have hcov := KPContinuation.ChamberModerateGrowth.actualCuspSheet_crossAction F ζ hζ C R P H U
      ι hι f hf a s hs g t (x,b) ε
    rw [hp] at hcov
    have hrep := KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_representative F ζ hζ C R P H U
      ι hι f hf a s hs t (Quotient.out (M z)) x' b' ε ((Quotient.out_eq (M z)).trans hmx)
    simpa only [φ, KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet,
      iteratedDerivWithin_zero] using hrep.trans hcov
  have hmp := monodromy_preserves_fiber F ζ hζ C R P H U a g
  letI := kernelTorus_borelSpace F ζ hζ C R P H U a
  change (∫ z, φ b' z ∂_) = _
  rw [← hmp.integral_comp M.toMeasurableEquiv.measurableEmbedding (φ b')]
  change (∫ z, φ b' (M z) ∂_) = _
  simp_rw [hm]
  exact integral_const_mul _ _

theorem coefficient_local_system (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (s : ℂ) (hs : s ∈ V) :
    coefficient F ζ hζ C R P H U a ι f s ∈ LocalZeroSections F ζ hζ C R P H U a := by
  have hsΩ : s ∈ KPContinuation.spectralDomain := by
    change -(1 : ℝ) / 6 < s.re
    change (1 : ℝ) / 3 < s.re at hs
    linarith
  let J := KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
  let raw : KPCuspCharts.Shape F → ZeroFiber F ζ hζ C R P H U a := fun b => J
    (fun ε => ∫ z : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s
        (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a 0 (Quotient.out z) b ε)
      ∂fiberMeasure F ζ hζ C R P H U a)
  let incoming := (KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hsΩ (f s)).val
  have hraw (b : KPCuspCharts.Shape F) : raw b = incoming b + coefficient F ζ hζ C R P H U a ι f s b := by
    dsimp only [raw, J]
    rw [KPContinuation.ChamberOutgoingSource.actual_projected_kernel_period_eq F ζ hζ C R P H U ι f hι hf s hs a 0 b,
      KPContinuation.ChamberOutgoingSource.actual_projected_upper_constantTerm_eq F ζ hζ C R P H U ι f hι hf s hs a 0 b]
    simp only [KPIncomingCasimir.heightFactor, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    rfl
  have hcov (g : KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a) (b : KPCuspCharts.Shape F) :
      raw (b + KPCuspLogShape.logarithm F H.totallyComplex
        (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a).E
        (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a).integralUnits
        (Additive.ofMul ((KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a).ratio g))) =
      (KPCuspGenuineMonodromy.chi F ζ hζ (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a g) : ℂ) • raw b := by
    dsimp only [raw]
    rw [← map_smul]
    congr 1
    funext ε
    exact kernel_mean_unit_covariance F ζ hζ C R P H U a ι f hι hf s hs 0 b ε g
  intro g b
  apply Subtype.ext
  funext z
  rw [(KPContFlatCuspIncomingEvaluation.frequencies F ζ hζ C R P H U a).constantSystem.transition_formula g]
  have hi := (KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hsΩ (f s)).property g b
  have hi' := congrArg (fun v : ZeroFiber F ζ hζ C R P H U a => v.val 0) hi
  rw [(KPContFlatCuspIncomingEvaluation.frequencies F ζ hζ C R P H U a).constantSystem.transition_formula g] at hi'
  have hr := congrArg (fun v : ZeroFiber F ζ hζ C R P H U a => v.val 0) (hcov g b)
  rw [hraw, hraw] at hr
  simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at hr
  change (incoming (b + KPCuspLogShape.logarithm F H.totallyComplex
      (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a).E
      (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a).integralUnits
      (Additive.ofMul ((KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a).ratio g)))).val 0 =
    (KPCuspGenuineMonodromy.chi F ζ hζ (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a g) : ℂ) *
      (incoming b).val _ at hi'
  rw [(incoming b).property.2] at hi'
  have hfixed : (coefficient F ζ hζ C R P H U a ι f s b).val 0 =
      (KPCuspGenuineMonodromy.chi F ζ hζ (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a g) : ℂ) *
        (coefficient F ζ hζ C R P H U a ι f s b).val 0 := by
    rw [coefficient_shape_constant F ζ hζ C R P H U a ι f s _ b] at hr
    linear_combination hr - hi'
  simpa only [coefficient_shape_constant F ζ hζ C R P H U a ι f s _ b,
    (coefficient F ζ hζ C R P H U a ι f s b).property.2] using hfixed

private theorem integral_extension {B T : Type*}
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ]
    (π : C(B,T)) (hπ : Function.Surjective π) :
    ∃ I : C(B,ℂ) →L[ℂ] ℂ, ∀ u : C(T,ℂ), I (u.comp π) = ∫ q, u q ∂μ := by
  let J : C(T,ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun u => ∫ q, u q ∂μ
      map_add' := fun u v => integral_add
        (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c u => integral_smul c u }
    1 (by
      intro u
      simpa using norm_integral_le_of_norm_le_const (μ := μ)
        (Filter.Eventually.of_forall (u.norm_coe_le_norm)))
  let j : C(T,ℂ) →ₗᵢ[ℂ] C(B,ℂ) :=
    { toLinearMap := (ContinuousMap.compCLM ℂ ℂ π).toLinearMap
      norm_map' := by
        intro u
        apply le_antisymm
        · exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr (fun x => u.norm_coe_le_norm (π x))
        · exact (ContinuousMap.norm_le _ (norm_nonneg (u.comp π))).mpr (fun q => by
            obtain ⟨x, rfl⟩ := hπ q
            exact (u.comp π).norm_coe_le_norm x) }
  obtain ⟨I,hI,_⟩ := exists_extension_norm_eq j.toLinearMap.range
    (J.comp j.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨I, fun u => ?_⟩
  have h := hI (j.equivRange u)
  have hi : (j.equivRange u).val = u.comp π := by
    rw [LinearIsometry.equivRange_apply_coe]; rfl
  have hj : (J.comp j.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap) (j.equivRange u) = J u := by
    change J (j.equivRange.symm (j.equivRange u)) = J u
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hi, hj] at h
  exact h

private theorem kernel_integral_holomorphic (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    DifferentiableOn ℂ (fun s => ∫ z : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s
        (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out z) b ε)
      ∂fiberMeasure F ζ hζ C R P H U a) V := by
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := kernelTorus_borelSpace F ζ hζ C R P H U a
  letI := fiber_probability F ζ hζ C R P H U a
  obtain ⟨B,hB,hrep⟩ := KPContinuation.ChamberModerateGrowth.compact_kernel_representatives F ζ hζ C R P H U a
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let π : C(B,KernelTorus F ζ hζ C R P H U a) :=
    ⟨fun x => QuotientAddGroup.mk x.val, QuotientAddGroup.continuous_mk.comp continuous_subtype_val⟩
  have hπ : Function.Surjective π := fun q => by
    obtain ⟨x,hx,he⟩ := hrep q
    exact ⟨⟨x,hx⟩,he⟩
  obtain ⟨I,hI⟩ := integral_extension (fiberMeasure F ζ hζ C R P H U a) π hπ
  let c : KPCuspCharts.Horizontal F → KPContActualChamberNormalSeries.G F ζ hζ :=
    fun x => KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t x b ε
  have hc : Continuous c := by
    have harch : Continuous (fun x : KPCuspCharts.Horizontal F => KPCuspCharts.toArch F ((x,b),t)) :=
      (KPCuspCharts.toArch_contDiff F).continuous.comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have hsec := (KPContSectorArchSphericalFibers.section_continuous F ζ hζ).comp harch
    have hins := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp hsec
    exact continuous_const.mul (hins.mul continuous_const)
  let A := c '' B
  have hA : IsCompact A := hB.image hc
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let cB : C(B,A) := ⟨fun x => ⟨c x.val, ⟨x.val,x.property,rfl⟩⟩,
    (hc.comp continuous_subtype_val).subtype_mk _⟩
  let g : ℂ → C(B,ℂ) := fun s =>
    (KPContActualChamberNormalSeries.compactMixedJet F ζ hζ U ι f hι hf 0 [] A s).comp cB
  have hg : DifferentiableOn ℂ g V :=
    (ContinuousMap.compCLM ℂ ℂ cB).differentiable.comp_differentiableOn
      (KPContActualChamberNormalSeries.compactMixedJet_holomorphic F ζ hζ U ι f hι hf 0 [] A hA)
  apply (I.differentiable.comp_differentiableOn hg).congr
  intro s hs
  let u : C(KernelTorus F ζ hζ C R P H U a,ℂ) :=
    ⟨fun q => KPContActualChamberNormalSeries.E F ζ hζ U ι f s
      (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out q) b ε), by
      simpa only [KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet,
        iteratedDerivWithin_zero] using
        KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_continuous F ζ hζ C R P H U ι hι f hf a s hs t b ε⟩
  have he : g s = u.comp π := by
    ext x
    have hp := KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_representative F ζ hζ C R P H U
      ι hι f hf a s hs t x.val (Quotient.out (π x)) b ε (Quotient.out_eq (π x)).symm
    simpa [g, KPContActualChamberNormalSeries.compactMixedJet, hs, cB, c,
      KPContActualChamberNormalSeries.mixedJet, KPContActualChamberNormalSeries.rightWord,
      KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet, u] using hp
  change (∫ z, u z ∂fiberMeasure F ζ hζ C R P H U a) = I (g s)
  rw [he]
  exact (hI u).symm

theorem coefficient_holomorphic (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (b : KPCuspCharts.Shape F) :
    DifferentiableOn ℂ (fun s => (coefficient F ζ hζ C R P H U a ι f s b).val 0) V := by
  letI := Fintype.ofFinite (rootsOfUnity 3 F)
  let J : (rootsOfUnity 3 F → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun e => (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a e).val 0
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  let L := J.toContinuousLinearMap
  have he : DifferentiableOn ℂ (fun s ε => ∫ z : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s
        (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a 0 (Quotient.out z) b ε)
      ∂fiberMeasure F ζ hζ C R P H U a) V :=
    differentiableOn_pi.mpr (fun ε => kernel_integral_holomorphic F ζ hζ C R P H U a ι f hι hf 0 b ε)
  have hVΩ : V ⊆ KPContinuation.spectralDomain := by
    intro s hs
    change -(1 : ℝ) / 6 < s.re
    change (1 : ℝ) / 3 < s.re at hs
    linarith
  have hin : DifferentiableOn ℂ (fun s =>
      (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
        (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s (f s))).val 0) V := by
    have hi : DifferentiableOn ℂ (fun s =>
        KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s (f s)) V := by
      apply differentiableOn_pi.mpr
      intro ε
      let ev : S →ₗ[ℂ] ℂ := (LinearMap.proj ε).comp
        (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι 0)
      have hev := ev.toContinuousLinearMap.differentiable.comp_differentiableOn (hf.mono hVΩ)
      have hex : DifferentiableOn ℂ (fun s : ℂ => Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ
          (KPContFlatCuspIncomingEvaluation.finiteRepresentative F ζ hζ C R P H U a ε).val : ℂ))) V :=
        (differentiable_id.mul_const _).cexp.differentiableOn
      apply (hex.mul hev).congr
      intro s hs
      exact (KPContFlatCuspIncomingEvaluation.sheetEvaluation_formula F ζ hζ C R P H U a ι s (f s) ε)
    exact L.differentiable.comp_differentiableOn hi
  apply ((L.differentiable.comp_differentiableOn he).sub hin).congr
  intro s hs
  have hsΩ := hVΩ hs
  change (coefficient F ζ hζ C R P H U a ι f s b).val 0 = _
  have hct := KPContinuation.ChamberOutgoingSource.actual_projected_upper_constantTerm_eq F ζ hζ C R P H U
    ι f hι hf s hs a 0 b
  rw [← KPContinuation.ChamberOutgoingSource.actual_projected_kernel_period_eq F ζ hζ C R P H U ι f hι hf s hs a 0 b] at hct
  simp only [KPIncomingCasimir.heightFactor, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hct
  have hval := congrArg (fun v : ZeroFiber F ζ hζ C R P H U a => v.val 0) hct
  change L _ = _ + (coefficient F ζ hζ C R P H U a ι f s b).val 0 at hval
  have hinval : ((KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hsΩ (f s)).val b).val 0 =
      L (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s (f s)) := rfl
  rw [hinval] at hval
  dsimp only [Pi.sub_apply, Function.comp_apply]
  change _ = L _ - L _
  linear_combination -hval

private theorem coordinateDerivativeList_const {n : ℕ} (l : List (Fin n)) (c : ℂ) :
    KPContLocalNorm.coordinateDerivativeList l (fun _ : KPContLocalNorm.Space n => c) =
      fun _ => if l = [] then c else 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [KPContLocalNorm.coordinateDerivativeList, ih, List.cons_ne_nil, ite_false]
    split_ifs <;> simp

theorem coefficient_smooth_holomorphic (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (n : ℕ) (A : KPContLocalNorm.LocalBall n) (b : KPCuspCharts.Shape F)
    (e : KPContLocalNorm.Space n →L[ℝ] KPCuspCharts.Shape F) :
    KPCutoffSource.ChartSmoothHolomorphicOn A
      (fun s x => (coefficient F ζ hζ C R P H U a ι f s (b + e x)).val 0) V := by
  have heq : (fun s x => (coefficient F ζ hζ C R P H U a ι f s (b + e x)).val 0) =
      fun s (_ : KPContLocalNorm.Space n) => (coefficient F ζ hζ C R P H U a ι f s b).val 0 := by
    funext s x
    rw [coefficient_shape_constant F ζ hζ C R P H U a ι f s _ b]
  rw [heq]
  constructor
  · intro s hs
    exact contDiffOn_const
  · intro K hK hKA m
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let j : ℂ → KPContLocalNorm.CompactJets K m := fun s α =>
      ContinuousMap.const K (if α.directions = [] then
        (coefficient F ζ hζ C R P H U a ι f s b).val 0 else 0)
    refine ⟨j, ?_, ?_⟩
    · apply differentiableOn_pi.mpr
      intro α
      by_cases hα : α.directions = []
      · exact (ContinuousLinearMap.const ℂ K).differentiable.comp_differentiableOn
          (coefficient_holomorphic F ζ hζ C R P H U a ι f hι hf b) |>.congr (by intro s hs; simp only [j, hα, ite_true]; rfl)
      · simpa only [j, hα, ite_false] using (differentiableOn_const _ : DifferentiableOn ℂ
          (fun _ : ℂ => ContinuousMap.const K (0 : ℂ)) V)
    · intro s hs α x
      simp only [j, ContinuousMap.const_apply, KPContLocalNorm.coordinateDerivative,
        coordinateDerivativeList_const]

def zeroScalar (s : ℂ) (p : KPCuspCharts.Coordinates F) : ℂ :=
  (zeroMode F ζ hζ C R P H U a ι B f χ source s p.2 p.1.2).val 0

def parameterScalar (k : ℕ) (s : ℂ) (z : KPArch.Space (d F)) : ℂ :=
  iteratedDerivWithin k
    (fun w => zeroScalar F ζ hζ C R P H U a ι B f χ source w
      ((KPCuspCharts.toArchHomeomorph F
        (geometry F ζ hζ C R P H U a).positive_dimension).symm z)) V s

theorem parameterScalar_coordinates (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V) (p : KPCuspCharts.Coordinates F)
    (ht : T + 1 ≤ p.2) (hb : B.τ < p.2) :
    parameterScalar F ζ hζ C R P H U a ι B f χ source k s (KPCuspCharts.toArch F p) =
      iteratedDerivWithin k (fun w => KPChamberOutgoingL2.outgoingFactor (d F) w p.2 *
        (coefficient F ζ hζ C R P H U a ι f w 0).val 0) V s := by
  unfold parameterScalar
  change iteratedDerivWithin k
    (fun w => zeroScalar F ζ hζ C R P H U a ι B f χ source w
      ((KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension).symm
        ((KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension) p))) V s = _
  rw [Homeomorph.symm_apply_apply]
  apply iteratedDerivWithin_congr _ hs
  intro w hw
  change (zeroMode F ζ hζ C R P H U a ι B f χ source w p.2 p.1.2).val 0 = _
  rw [outgoing_formula F ζ hζ C R P H U a ι B f χ source hι hf w hw p.2 p.1.2 ht hb,
    coefficient_shape_constant F ζ hζ C R P H U a ι f w p.1.2 0]
  rfl

theorem coefficient_parameterJet_continuous (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (b : KPCuspCharts.Shape F) :
    ContinuousOn (iteratedDerivWithin k
      (fun s => (coefficient F ζ hζ C R P H U a ι f s b).val 0) V) V := by
  have h := (coefficient_holomorphic F ζ hζ C R P H U a ι f hι hf b).contDiffOn
    (n := (k : ℕ∞)) KPChamberL2Defect.chamber_isOpen
  exact h.continuousOn_iteratedDerivWithin (by simp) KPChamberL2Defect.chamber_isOpen.uniqueDiffOn

theorem outgoingFactor_parameter_deriv (n k : ℕ) (t : ℝ) (s : ℂ) (hs : s ∈ V) :
    iteratedDerivWithin k (fun w => KPChamberOutgoingL2.outgoingFactor n w t) V s =
      (-2 * (n : ℂ) * (t : ℂ)) ^ k * KPChamberOutgoingL2.outgoingFactor n s t := by
  let c : ℂ := -2 * (n : ℂ) * (t : ℂ)
  let a : ℂ := (n : ℂ) * (2 / 3 : ℂ) * (t : ℂ)
  have heq : (fun w => KPChamberOutgoingL2.outgoingFactor n w t) =
      fun w => Complex.exp a * Complex.exp (c * w) := by
    funext w
    rw [KPChamberOutgoingL2.outgoingFactor, ← Complex.exp_add]
    congr 1
    dsimp [a,c]
    ring
  rw [iteratedDerivWithin_eq_iteratedDeriv KPChamberL2Defect.chamber_isOpen.uniqueDiffOn
    (by rw [heq]; fun_prop) hs, heq]
  rw [iteratedDeriv_const_mul _ (by fun_prop)]
  simp only [iteratedDeriv_cexp_const_mul]
  rw [congrFun heq s]
  dsimp [c]
  ring

theorem parameterScalar_expansion (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V) (p : KPCuspCharts.Coordinates F)
    (ht : T + 1 ≤ p.2) (hb : B.τ < p.2) :
    parameterScalar F ζ hζ C R P H U a ι B f χ source k s (KPCuspCharts.toArch F p) =
      KPChamberOutgoingL2.outgoingFactor (d F) s p.2 *
        ∑ i ∈ Finset.range (k+1), (k.choose i : ℂ) * (-2 * (d F : ℂ) * (p.2 : ℂ)) ^ i *
          iteratedDerivWithin (k-i) (fun w => (coefficient F ζ hζ C R P H U a ι f w 0).val 0) V s := by
  rw [parameterScalar_coordinates F ζ hζ C R P H U a ι B f χ source hι hf k s hs p ht hb]
  have hprod := iteratedDerivWithin_mul (n := k) hs KPChamberL2Defect.chamber_isOpen.uniqueDiffOn
    (f := fun w => KPChamberOutgoingL2.outgoingFactor (d F) w p.2)
    (g := fun w => (coefficient F ζ hζ C R P H U a ι f w 0).val 0)
    (by unfold KPChamberOutgoingL2.outgoingFactor; fun_prop)
    (((coefficient_holomorphic F ζ hζ C R P H U a ι f hι hf 0).contDiffOn
      (n := (k : ℕ∞)) KPChamberL2Defect.chamber_isOpen).contDiffWithinAt hs)
  rw [show (fun w => KPChamberOutgoingL2.outgoingFactor (d F) w p.2 *
      (coefficient F ζ hζ C R P H U a ι f w 0).val 0) =
    (fun w => KPChamberOutgoingL2.outgoingFactor (d F) w p.2) *
      (fun w => (coefficient F ζ hζ C R P H U a ι f w 0).val 0) from rfl, hprod]
  simp_rw [outgoingFactor_parameter_deriv _ _ _ _ hs]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem coefficient_parameterJet_compact_bound (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K, ∀ i ≤ k,
      ‖iteratedDerivWithin i (fun w => (coefficient F ζ hζ C R P H U a ι f w 0).val 0) V s‖ ≤ c := by
  let g : ℂ → (Cusps F ζ hζ C R P H U × Fin (k+1) → ℂ) := fun s ai =>
    iteratedDerivWithin ai.2.val (fun w => (coefficient F ζ hζ C R P H U ai.1 ι f w 0).val 0) V s
  have hg : ContinuousOn g K := by
    apply continuousOn_pi.mpr
    intro ai
    exact (coefficient_parameterJet_continuous F ζ hζ C R P H U ai.1 ι f hι hf ai.2.val 0).mono hKV
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn hg
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  intro a s hs i hi
  have hp := norm_le_pi_norm (g s) (a, ⟨i, by omega⟩)
  exact hp.trans ((hc s hs).trans (le_max_left _ _))

theorem parameterScalar_bound (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K,
      ∀ p : KPCuspCharts.Coordinates F, T + 1 ≤ p.2 → B.τ < p.2 → 0 ≤ p.2 →
        ‖parameterScalar F ζ hζ C R P H U a ι B f χ source k s (KPCuspCharts.toArch F p)‖ ≤
          c * (1 + p.2)^k * ‖KPChamberOutgoingL2.outgoingFactor (d F) s p.2‖ := by
  obtain ⟨c,hc,hbound⟩ := coefficient_parameterJet_compact_bound F ζ hζ C R P H U ι f hι hf K hK hKV k
  let M : ℝ := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (2 * (d F : ℝ)) ^ i * c
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i hi => by positivity)
  refine ⟨M,hM,?_⟩
  intro a s hs p ht hb hp
  rw [parameterScalar_expansion F ζ hζ C R P H U a ι B f χ source hι hf k s (hKV hs) p ht hb, norm_mul]
  rw [mul_comm (M * (1+p.2)^k)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), ‖(k.choose i : ℂ) * (-2 * (d F : ℂ) * (p.2 : ℂ)) ^ i *
        iteratedDerivWithin (k-i) (fun w => (coefficient F ζ hζ C R P H U a ι f w 0).val 0) V s‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k+1), ((k.choose i : ℝ) * (2 * (d F : ℝ)) ^ i * c) * (1+p.2)^k := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have htPow : p.2^i ≤ (1+p.2)^k :=
        (pow_le_pow_left₀ hp (by linarith : p.2 ≤ 1+p.2) i).trans
          (pow_le_pow_right₀ (by linarith : 1 ≤ 1+p.2) hik)
      have hn : ‖(-2 * (d F : ℂ) * (p.2 : ℂ))‖ = 2 * (d F : ℝ) * p.2 := by
        simp [norm_mul, hp, abs_of_nonneg hp]
      rw [norm_mul, norm_mul, norm_pow, hn, Complex.norm_natCast, mul_pow]
      calc
        _ ≤ (k.choose i : ℝ) * ((2 * (d F : ℝ))^i * p.2^i) * c := by
          exact mul_le_mul_of_nonneg_left (hbound a s hs (k-i) (by omega)) (by positivity)
        _ ≤ ((k.choose i : ℝ) * (2 * (d F : ℝ))^i * c) * (1+p.2)^k := by
          calc
            _ = ((k.choose i : ℝ) * (2 * (d F : ℝ))^i * c) * p.2^i := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left htPow (by positivity)
    _ = M * (1+p.2)^k := by rw [← Finset.sum_mul]

def radialPolynomial (k : ℕ) (s : ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (k+1), Polynomial.monomial i
    ((k.choose i : ℂ) * (-2 * (d F : ℂ))^i *
      iteratedDerivWithin (k-i) (fun w => (coefficient F ζ hζ C R P H U a ι f w 0).val 0) V s)

def radialModel (k : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (((d F : ℂ) * ((2/3 : ℂ)-2*s)) * (t : ℂ)) *
    (radialPolynomial F ζ hζ C R P H U a ι f k s).eval (t : ℂ)

theorem parameterScalar_radialModel (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V) (p : KPCuspCharts.Coordinates F)
    (ht : T+1 ≤ p.2) (hb : B.τ < p.2) :
    parameterScalar F ζ hζ C R P H U a ι B f χ source k s (KPCuspCharts.toArch F p) =
      radialModel F ζ hζ C R P H U a ι f k s p.2 := by
  rw [parameterScalar_expansion F ζ hζ C R P H U a ι B f χ source hι hf k s hs p ht hb]
  unfold radialModel radialPolynomial KPChamberOutgoingL2.outgoingFactor
  congr 1
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow]
  ring

theorem radialPolynomial_degree (k : ℕ) (s : ℂ) :
    (radialPolynomial F ζ hζ C R P H U a ι f k s).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  unfold radialPolynomial
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Polynomial.coeff_monomial]
  have him : i ≠ m := by have := Finset.mem_range.mp hi; omega
  simp [him]

def radialDerivativePolynomial (j k : ℕ) (s : ℂ) : Polynomial ℂ :=
  ((fun p : Polynomial ℂ => Polynomial.C ((d F : ℂ)*((2/3 : ℂ)-2*s))*p+p.derivative)^[j])
    (radialPolynomial F ζ hζ C R P H U a ι f k s)

theorem radialDerivativePolynomial_degree (j k : ℕ) (s : ℂ) :
    (radialDerivativePolynomial F ζ hζ C R P H U a ι f j k s).natDegree ≤ k := by
  induction j with
  | zero => exact radialPolynomial_degree F ζ hζ C R P H U a ι f k s
  | succ j ih =>
    unfold radialDerivativePolynomial at *
    rw [Function.iterate_succ_apply']
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans ih
    · exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _) |>.trans ih

theorem radialDerivativePolynomial_coeff_continuous (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (j k m : ℕ) :
    ContinuousOn (fun s => (radialDerivativePolynomial F ζ hζ C R P H U a ι f j k s).coeff m) V := by
  induction j generalizing m with
  | zero =>
    change ContinuousOn (fun s => (radialPolynomial F ζ hζ C R P H U a ι f k s).coeff m) V
    unfold radialPolynomial
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    apply continuousOn_finsetSum
    intro i hi
    split_ifs
    · exact (coefficient_parameterJet_continuous F ζ hζ C R P H U a ι f hι hf (k-i) 0).const_mul _
    · exact continuousOn_const
  | succ j ih =>
    unfold radialDerivativePolynomial
    simp only [Function.iterate_succ_apply', Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_derivative]
    exact ((by fun_prop : ContinuousOn (fun s : ℂ => (d F : ℂ)*((2/3 : ℂ)-2*s)) V).mul (ih m)).add
      ((ih (m+1)).mul_const _)

private theorem polynomial_eval_bound (p : Polynomial ℂ) (k : ℕ) (hk : p.natDegree ≤ k)
    (c : ℝ) (hc : 0 ≤ c) (hcoeff : ∀ i ≤ k, ‖p.coeff i‖ ≤ c) (t : ℝ) (ht : 0 ≤ t) :
    ‖p.eval (t : ℂ)‖ ≤ ((k+1 : ℕ) : ℝ)*c*(1+t)^k := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hk)]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), ‖p.coeff i * (t : ℂ)^i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (k+1), c*(1+t)^k := by
      apply Finset.sum_le_sum
      intro i hi
      have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      apply mul_le_mul (hcoeff i hik) _ (pow_nonneg ht _) hc
      exact (pow_le_pow_left₀ ht (by linarith : t ≤ 1+t) i).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1+t) hik)
    _ = _ := by simp [mul_assoc]

theorem radialDerivativePolynomial_compact_bound (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (J k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K, ∀ j ≤ J, ∀ t : ℝ, 0 ≤ t →
      ‖(radialDerivativePolynomial F ζ hζ C R P H U a ι f j k s).eval (t : ℂ)‖ ≤ c*(1+t)^k := by
  let g : ℂ → (Cusps F ζ hζ C R P H U × Fin (J+1) × Fin (k+1) → ℂ) := fun s ai =>
    (radialDerivativePolynomial F ζ hζ C R P H U ai.1 ι f ai.2.1.val k s).coeff ai.2.2.val
  have hg : ContinuousOn g K := continuousOn_pi.mpr (fun ai =>
    (radialDerivativePolynomial_coeff_continuous F ζ hζ C R P H U ai.1 ι f hι hf ai.2.1.val k ai.2.2.val).mono hKV)
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn hg
  refine ⟨((k+1 : ℕ) : ℝ)*max c 0, by positivity, ?_⟩
  intro a s hs j hj t ht
  apply polynomial_eval_bound _ k (radialDerivativePolynomial_degree F ζ hζ C R P H U a ι f j k s) (max c 0)
    (le_max_right _ _) _ t ht
  intro i hi
  exact (norm_le_pi_norm (g s) (a,⟨j,by omega⟩,⟨i,by omega⟩)).trans
    ((hc s hs).trans (le_max_left _ _))

private theorem poly_radial_hasDeriv (q : ℂ) (p : Polynomial ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (q*(t : ℂ)) * p.eval (t : ℂ))
      (Complex.exp (q*(t : ℂ)) * (q*p.eval (t : ℂ) + p.derivative.eval (t : ℂ))) t := by
  have hp : HasDerivAt (fun t : ℝ => p.eval (t : ℂ)) (p.derivative.eval (t : ℂ)) t := by
    convert ((p.hasDerivAt (t : ℂ)).comp_ofReal) using 1 <;> simp
  have he : HasDerivAt (fun t : ℝ => Complex.exp (q*(t : ℂ)))
      (q*Complex.exp (q*(t : ℂ))) t := by
    have h := ((Complex.hasDerivAt_exp (q*(t : ℂ))).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_mul q)).comp_ofReal
    convert h using 1 <;> simp [mul_comm]

  convert he.mul hp using 1 <;> ring
private theorem poly_radial_deriv (q : ℂ) (p : Polynomial ℂ) :
    deriv (fun t : ℝ => Complex.exp (q*(t : ℂ)) * p.eval (t : ℂ)) =
      fun t : ℝ => Complex.exp (q*(t : ℂ)) * (Polynomial.C q * p + p.derivative).eval (t : ℂ) := by
  funext t
  rw [(poly_radial_hasDeriv q p t).deriv]
  simp
private theorem poly_radial_second (q : ℂ) (p : Polynomial ℂ) :
    deriv (deriv (fun t : ℝ => Complex.exp (q*(t : ℂ)) * p.eval (t : ℂ))) =
      fun t : ℝ => Complex.exp (q*(t : ℂ)) *
        (Polynomial.C q * (Polynomial.C q * p + p.derivative) + (Polynomial.C q * p + p.derivative).derivative).eval (t : ℂ) := by
  rw [poly_radial_deriv, poly_radial_deriv]

theorem radialModel_derivatives (k : ℕ) (s : ℂ) :
    let q : ℂ := (d F : ℂ)*((2/3 : ℂ)-2*s)
    let p := radialPolynomial F ζ hζ C R P H U a ι f k s
    Differentiable ℝ (radialModel F ζ hζ C R P H U a ι f k s) ∧
    Differentiable ℝ (deriv (radialModel F ζ hζ C R P H U a ι f k s)) ∧
    (∀ t : ℝ, deriv (radialModel F ζ hζ C R P H U a ι f k s) t =
      Complex.exp (q*(t : ℂ)) * (Polynomial.C q*p+p.derivative).eval (t : ℂ)) ∧
    (∀ t : ℝ, deriv (deriv (radialModel F ζ hζ C R P H U a ι f k s)) t =
      Complex.exp (q*(t : ℂ)) *
        (Polynomial.C q*(Polynomial.C q*p+p.derivative)+(Polynomial.C q*p+p.derivative).derivative).eval (t : ℂ)) := by
  dsimp only
  unfold radialModel
  refine ⟨fun t => (poly_radial_hasDeriv _ _ t).differentiableAt, ?_, ?_, ?_⟩
  · rw [poly_radial_deriv]
    exact fun t => (poly_radial_hasDeriv _ _ t).differentiableAt
  · intro t; rw [poly_radial_deriv]
  · intro t; rw [poly_radial_second]

def frameDerivative (n : ℕ) (v : Fin n × Fin 3) (g : KPArch.Space n → ℂ)
    (z : KPArch.Space n) : ℂ :=
  let q : Fin 3 := if v.2 = 0 then 2 else if v.2 = 1 then 0 else 1
  let weight : ℝ := if v.2 = 0 then 1 else KPArch.height (z v.1)
  (weight : ℂ) * fderiv ℝ g z
    (KPContActualSphericalFlatStage.coordinateDirection n v.1 q)

def hessian (n : ℕ) (g : KPArch.Space n → ℂ) (z : KPArch.Space n)
    (v w : Fin n × Fin 3) : ℂ :=
  frameDerivative n v (fun y => frameDerivative n w g y) z -
    (if v.1 = w.1 ∧ v.2 ≠ 0 ∧ w.2 = v.2 then
      frameDerivative n (v.1, 0) g z else 0) +
    (if v.1 = w.1 ∧ v.2 ≠ 0 ∧ w.2 = 0 then frameDerivative n v g z else 0)

private theorem meanHeight_fderiv (n : ℕ) (z u : KPArch.Space n) :
    fderiv ℝ (KPCuspLogShape.meanHeight n) z u = (n : ℝ)⁻¹ * ∑ i, (u i).2 := by
  have h : HasFDerivAt (KPCuspLogShape.meanHeight n)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.proj i)) z := by
    have heq : KPCuspLogShape.meanHeight n = fun y : KPArch.Space n => (n : ℝ)⁻¹ * ∑ i, (y i).2 := by
      funext y; simp only [KPCuspLogShape.meanHeight]; ring
    rw [heq]
    have hS : HasFDerivAt (fun y : KPArch.Space n => ∑ i, (y i).2)
        (∑ i : Fin n, (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.proj i)) z := by fun_prop
    exact hS.const_mul _
  rw [h.fderiv]
  simp
private theorem meanHeight_differentiable (n : ℕ) : Differentiable ℝ (KPCuspLogShape.meanHeight n) := by
  unfold KPCuspLogShape.meanHeight
  fun_prop

theorem frameDerivative_radial (n : ℕ) (g : ℝ → ℂ) (hg : Differentiable ℝ g)
    (z : KPArch.Space n) (v : Fin n × Fin 3) :
    frameDerivative n v (fun y => g (KPCuspLogShape.meanHeight n y)) z =
      if v.2 = 0 then (n : ℂ)⁻¹ * deriv g (KPCuspLogShape.meanHeight n z) else 0 := by
  unfold frameDerivative
  dsimp only
  change _ * fderiv ℝ (g ∘ KPCuspLogShape.meanHeight n) z _ = _
  rw [fderiv_comp z (hg _) (meanHeight_differentiable n z)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [fderiv_eq_smul_deriv, meanHeight_fderiv]
  simp only [Algebra.smul_def]
  have hdir (q : Fin 3) : ∑ i, (KPContActualSphericalFlatStage.coordinateDirection n v.1 q i).2 =
      if q = 2 then 1 else 0 := by
    rw [Finset.sum_eq_single v.1]
    · fin_cases q <;> simp [KPContActualSphericalFlatStage.coordinateDirection]
    · intro i hi hne
      simp [KPContActualSphericalFlatStage.coordinateDirection, Pi.single_eq_of_ne hne]
    · simp
  rw [hdir]
  by_cases hv : v.2 = 0
  · simp [hv]
  · by_cases hv1 : v.2 = 1 <;> simp [hv, hv1]

theorem hessian_radial (n : ℕ) (g : ℝ → ℂ) (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (z : KPArch.Space n) (v w : Fin n × Fin 3) :
    hessian n (fun y => g (KPCuspLogShape.meanHeight n y)) z v w =
      (if v.2 = 0 ∧ w.2 = 0 then (n : ℂ)⁻¹ ^ 2 * deriv (deriv g) (KPCuspLogShape.meanHeight n z) else 0) -
      (if v.1 = w.1 ∧ v.2 ≠ 0 ∧ w.2 = v.2 then (n : ℂ)⁻¹ * deriv g (KPCuspLogShape.meanHeight n z) else 0) := by
  unfold hessian
  simp_rw [frameDerivative_radial n g hg]
  by_cases hw : w.2 = 0
  · simp only [hw, ite_true]
    have heq : (fun y => (n : ℂ)⁻¹ * deriv g (KPCuspLogShape.meanHeight n y)) =
        fun y => ((fun t => (n : ℂ)⁻¹ * deriv g t) (KPCuspLogShape.meanHeight n y)) := rfl
    rw [heq, frameDerivative_radial n _ ((hg').const_mul _)]
    simp_rw [deriv_const_mul _ (hg' _)]
    by_cases hv : v.2 = 0 <;> simp [hv, hw, pow_two, mul_assoc]
  · simp only [hw, ite_false]
    have hz : frameDerivative n v (fun _ : KPArch.Space n => (0 : ℂ)) z = 0 := by
      simp [frameDerivative]
    rw [hz]
    by_cases hv : v.2 = 0 <;> simp [hv, hw]

theorem parameterScalar_radialModel_germ (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (s : ℂ) (hs : s ∈ V) (z : KPArch.Space (d F))
    (ht : T+1 < KPCuspLogShape.meanHeight (d F) z)
    (hb : B.τ < KPCuspLogShape.meanHeight (d F) z) :
    parameterScalar F ζ hζ C R P H U a ι B f χ source k s =ᶠ[𝓝 z]
      (fun y => radialModel F ζ hζ C R P H U a ι f k s (KPCuspLogShape.meanHeight (d F) y)) := by
  have hcont : Continuous (KPCuspLogShape.meanHeight (d F)) := (meanHeight_differentiable (d F)).continuous
  have hnhds : {y : KPArch.Space (d F) | T+1 < KPCuspLogShape.meanHeight (d F) y ∧
      B.τ < KPCuspLogShape.meanHeight (d F) y} ∈ 𝓝 z :=
    (IsOpen.inter (isOpen_lt continuous_const hcont) (isOpen_lt continuous_const hcont)).mem_nhds ⟨ht,hb⟩
  filter_upwards [hnhds] with y hy
  let h := KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension
  let p := h.symm y
  have hp : KPCuspCharts.toArch F p = y := h.apply_symm_apply y
  have hmean : p.2 = KPCuspLogShape.meanHeight (d F) y := by
    rw [← hp, KPCuspCharts.toArch_meanHeight F (geometry F ζ hζ C R P H U a).positive_dimension]
  rw [← hp]
  rw [parameterScalar_radialModel F ζ hζ C R P H U a ι B f χ source hι hf k s hs p
    (by rw [hmean]; exact hy.1.le) (by rw [hmean]; exact hy.2),
    KPCuspCharts.toArch_meanHeight F (geometry F ζ hζ C R P H U a).positive_dimension]

def covariantNorm (n : ℕ) (j : Fin 3) (g : KPArch.Space n → ℂ)
    (z : KPArch.Space n) : ℝ :=
  if j = 0 then ‖g z‖ else if j = 1 then
    Real.sqrt (∑ v : Fin n × Fin 3, ‖frameDerivative n v g z‖ ^ 2)
  else Real.sqrt (∑ v : Fin n × Fin 3, ∑ w : Fin n × Fin 3, ‖hessian n g z v w‖ ^ 2)

private theorem sqrt_sum_norm_bound {I : Type*} [Fintype I]
    (u : I → ℂ) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ i, ‖u i‖ ≤ B) :
    Real.sqrt (∑ i, ‖u i‖^2) ≤ (Fintype.card I + 1 : ℝ)*B := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hs : (∑ i, ‖u i‖^2) ≤ (Fintype.card I : ℝ)*B^2 := by
    calc
      _ ≤ ∑ _ : I, B^2 := Finset.sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hu i) _)
      _ = _ := by simp
  have hN : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
  nlinarith [sq_nonneg B, sq_nonneg ((Fintype.card I : ℝ)*B)]

theorem covariantNorm_radial_bound (n : ℕ) (hn : 0 < n) (j : Fin 3)
    (g : ℝ → ℂ) (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (z : KPArch.Space n) (B : ℝ) (hB : 0 ≤ B)
    (h0 : ‖g (KPCuspLogShape.meanHeight n z)‖ ≤ B)
    (h1 : ‖deriv g (KPCuspLogShape.meanHeight n z)‖ ≤ B)
    (h2 : ‖deriv (deriv g) (KPCuspLogShape.meanHeight n z)‖ ≤ B) :
    covariantNorm n j (fun y => g (KPCuspLogShape.meanHeight n y)) z ≤
      (2*((3*n : ℕ)^2+1) : ℝ)*B := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : ‖(n : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hnR
  have hframe : ∀ v, ‖frameDerivative n v (fun y => g (KPCuspLogShape.meanHeight n y)) z‖ ≤ B := by
    intro v
    rw [frameDerivative_radial n g hg]
    split_ifs
    · rw [norm_mul]
      exact (mul_le_mul hinv h1 (norm_nonneg _) (by positivity)).trans_eq (one_mul B)
    · simpa using hB
  have hhess : ∀ v w, ‖hessian n (fun y => g (KPCuspLogShape.meanHeight n y)) z v w‖ ≤ 2*B := by
    intro v w
    rw [hessian_radial n g hg hg']
    apply (norm_sub_le _ _).trans
    have ha : ‖if v.2 = 0 ∧ w.2 = 0 then (n : ℂ)⁻¹^2 * deriv (deriv g) (KPCuspLogShape.meanHeight n z) else 0‖ ≤ B := by
      split_ifs
      · rw [norm_mul, norm_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hinv _) h2 (norm_nonneg _) (by positivity)).trans_eq (by simp)
      · simpa using hB
    have hb : ‖if v.1 = w.1 ∧ v.2 ≠ 0 ∧ w.2 = v.2 then (n : ℂ)⁻¹ * deriv g (KPCuspLogShape.meanHeight n z) else 0‖ ≤ B := by
      split_ifs
      · rw [norm_mul]
        exact (mul_le_mul hinv h1 (norm_nonneg _) (by positivity)).trans_eq (one_mul B)
      · simpa using hB
    linarith
  unfold covariantNorm
  split_ifs with hj0 hj1
  · have hM : 1 ≤ (2*((3*n : ℕ)^2+1) : ℝ) := by norm_cast; omega
    exact h0.trans (le_mul_of_one_le_left hB hM)
  · have hs := sqrt_sum_norm_bound _ B hB hframe
    have hM : (Fintype.card (Fin n × Fin 3) + 1 : ℝ) ≤ (2*((3*n : ℕ)^2+1) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      nlinarith [sq_nonneg (3*(n : ℝ)-1)]
    exact hs.trans (mul_le_mul_of_nonneg_right hM hB)
  · have hs := sqrt_sum_norm_bound (fun vw : (Fin n × Fin 3) × (Fin n × Fin 3) =>
        hessian n (fun y => g (KPCuspLogShape.meanHeight n y)) z vw.1 vw.2) (2*B) (by positivity)
        (fun vw => hhess vw.1 vw.2)
    rw [Fintype.sum_prod_type] at hs
    convert hs using 1 <;> simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;> ring

def jetNorm (k : ℕ) (j : Fin 3) (s : ℂ) (p : KPCuspCharts.Coordinates F) : ℝ :=
  covariantNorm (d F) j
    (parameterScalar F ζ hζ C R P H U a ι B f χ source k s) (KPCuspCharts.toArch F p)

private theorem frameDerivative_congr_germ (n : ℕ) (f g : KPArch.Space n → ℂ)
    (z : KPArch.Space n) (h : f =ᶠ[𝓝 z] g) (v : Fin n × Fin 3) :
    frameDerivative n v f =ᶠ[𝓝 z] frameDerivative n v g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  unfold frameDerivative
  rw [hy]

private theorem covariantNorm_congr_germ (n : ℕ) (j : Fin 3) (f g : KPArch.Space n → ℂ)
    (z : KPArch.Space n) (h : f =ᶠ[𝓝 z] g) : covariantNorm n j f z = covariantNorm n j g z := by
  have hf (v : Fin n × Fin 3) := frameDerivative_congr_germ n f g z h v
  have hh (v w : Fin n × Fin 3) : hessian n f z v w = hessian n g z v w := by
    unfold hessian
    rw [(frameDerivative_congr_germ n (frameDerivative n w f) (frameDerivative n w g) z (hf w) v).eq_of_nhds,
      (hf (v.1,0)).eq_of_nhds, (hf v).eq_of_nhds]
  unfold covariantNorm
  simp only [h.eq_of_nhds, fun v => (hf v).eq_of_nhds, hh]

theorem jetNorm_radialModel (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (j : Fin 3) (s : ℂ) (hs : s ∈ V) (p : KPCuspCharts.Coordinates F)
    (ht : T+1 < p.2) (hb : B.τ < p.2) :
    jetNorm F ζ hζ C R P H U a ι B f χ source k j s p =
      covariantNorm (d F) j (fun y => radialModel F ζ hζ C R P H U a ι f k s
        (KPCuspLogShape.meanHeight (d F) y)) (KPCuspCharts.toArch F p) := by
  unfold jetNorm
  apply covariantNorm_congr_germ
  apply parameterScalar_radialModel_germ F ζ hζ C R P H U a ι B f χ source hι hf k s hs
  · rwa [KPCuspCharts.toArch_meanHeight F (geometry F ζ hζ C R P H U a).positive_dimension]
  · rwa [KPCuspCharts.toArch_meanHeight F (geometry F ζ hζ C R P H U a).positive_dimension]

theorem radialModel_compact_bound (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K, ∀ t : ℝ, 0 ≤ t →
      ‖radialModel F ζ hζ C R P H U a ι f k s t‖ ≤ c*(1+t)^k*‖KPChamberOutgoingL2.outgoingFactor (d F) s t‖ ∧
      ‖deriv (radialModel F ζ hζ C R P H U a ι f k s) t‖ ≤ c*(1+t)^k*‖KPChamberOutgoingL2.outgoingFactor (d F) s t‖ ∧
      ‖deriv (deriv (radialModel F ζ hζ C R P H U a ι f k s)) t‖ ≤ c*(1+t)^k*‖KPChamberOutgoingL2.outgoingFactor (d F) s t‖ := by
  obtain ⟨c,hc,hbound⟩ := radialDerivativePolynomial_compact_bound F ζ hζ C R P H U ι f hι hf K hK hKV 2 k
  refine ⟨c,hc,?_⟩
  intro a s hs t ht
  have hd := radialModel_derivatives F ζ hζ C R P H U a ι f k s
  dsimp only at hd
  constructor
  · unfold radialModel
    rw [norm_mul, mul_comm (c*(1+t)^k)]
    exact mul_le_mul_of_nonneg_left (hbound a s hs 0 (by omega) t ht) (norm_nonneg _)
  constructor
  · rw [hd.2.2.1 t, norm_mul, mul_comm (c*(1+t)^k)]
    exact mul_le_mul_of_nonneg_left (hbound a s hs 1 (by omega) t ht) (norm_nonneg _)
  · rw [hd.2.2.2 t, norm_mul, mul_comm (c*(1+t)^k)]
    exact mul_le_mul_of_nonneg_left (hbound a s hs 2 (by omega) t ht) (norm_nonneg _)

theorem uniform_covariant_jets (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) (j : Fin 3) :
    ∃ t₀ c : ℝ, 0 ≤ t₀ ∧ T+1 < t₀ ∧ B.τ < t₀ ∧ 0 ≤ c ∧
      ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K, ∀ p : KPCuspCharts.Coordinates F, t₀ ≤ p.2 →
        Real.exp (-(d F : ℝ)*p.2)*jetNorm F ζ hζ C R P H U a ι B f χ source k j s p ≤
          c*(1+p.2)^k*Real.exp (-(d F : ℝ)*p.2) := by
  obtain ⟨c,hc,hbound⟩ := radialModel_compact_bound F ζ hζ C R P H U ι f hι hf K hK hKV k
  let M : ℝ := (2*((3*d F : ℕ)^2+1) : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let t₀ : ℝ := max 0 (max (T+1) B.τ)+1
  have ht0 : 0 ≤ t₀ := by dsimp [t₀]; have := le_max_left 0 (max (T+1) B.τ); linarith
  have hT : T+1 < t₀ := by dsimp [t₀]; have := le_max_left (T+1) B.τ; have := le_max_right 0 (max (T+1) B.τ); linarith
  have hB : B.τ < t₀ := by dsimp [t₀]; have := le_max_right (T+1) B.τ; have := le_max_right 0 (max (T+1) B.τ); linarith
  refine ⟨t₀,M*c,ht0,hT,hB,mul_nonneg hM hc,?_⟩
  intro a s hs p hp
  have ht : 0 ≤ p.2 := ht0.trans hp
  have hd := radialModel_derivatives F ζ hζ C R P H U a ι f k s
  dsimp only at hd
  obtain ⟨h0,h1,h2⟩ := hbound a s hs p.2 ht
  have hn := covariantNorm_radial_bound (d F) (geometry F ζ hζ C R P H U a).positive_dimension j
    _ hd.1 hd.2.1 (KPCuspCharts.toArch F p)
    (c*(1+p.2)^k*‖KPChamberOutgoingL2.outgoingFactor (d F) s p.2‖) (by positivity)
    (by rwa [KPCuspCharts.toArch_meanHeight F (geometry F ζ hζ C R P H U a).positive_dimension])
    (by rwa [KPCuspCharts.toArch_meanHeight F (geometry F ζ hζ C R P H U a).positive_dimension])
    (by rwa [KPCuspCharts.toArch_meanHeight F (geometry F ζ hζ C R P H U a).positive_dimension])
  rw [jetNorm_radialModel F ζ hζ C R P H U a ι B f χ source hι hf k j s (hKV hs) p (by linarith) (by linarith)]
  calc
    _ ≤ Real.exp (-(d F : ℝ)*p.2)*(M*(c*(1+p.2)^k*‖KPChamberOutgoingL2.outgoingFactor (d F) s p.2‖)) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_nonneg _)
    _ = ((M*c)*(1+p.2)^k)*(Real.exp (-(d F : ℝ)*p.2)*‖KPChamberOutgoingL2.outgoingFactor (d F) s p.2‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exponent_margin F s (hKV hs) p.2 ht) (by positivity)

private theorem radial_covariantNorm_continuous (n : ℕ) (j : Fin 3) (q : ℂ) (p : Polynomial ℂ) :
    Continuous (fun z : KPArch.Space n => covariantNorm n j
      (fun y => Complex.exp (q*(KPCuspLogShape.meanHeight n y : ℂ))*p.eval (KPCuspLogShape.meanHeight n y : ℂ)) z) := by
  let g : ℝ → ℂ := fun t => Complex.exp (q*(t : ℂ))*p.eval (t : ℂ)
  have hg : Differentiable ℝ g := fun t => (poly_radial_hasDeriv q p t).differentiableAt
  have hg' : Differentiable ℝ (deriv g) := by
    dsimp only [g]
    rw [poly_radial_deriv]
    exact fun t => (poly_radial_hasDeriv _ _ t).differentiableAt
  have hc : Continuous (KPCuspLogShape.meanHeight n) := (meanHeight_differentiable n).continuous
  have hc0 : Continuous (fun z => g (KPCuspLogShape.meanHeight n z)) := hg.continuous.comp hc
  have hc1 : Continuous (fun z => deriv g (KPCuspLogShape.meanHeight n z)) := hg'.continuous.comp hc
  have hc2 : Continuous (fun z => deriv (deriv g) (KPCuspLogShape.meanHeight n z)) := by
    dsimp only [g]
    rw [poly_radial_second]
    have hdiff : Differentiable ℝ (fun t : ℝ => Complex.exp (q*(t : ℂ)) *
        (Polynomial.C q*(Polynomial.C q*p+p.derivative)+(Polynomial.C q*p+p.derivative).derivative).eval (t : ℂ)) :=
      fun t => (poly_radial_hasDeriv q _ t).differentiableAt
    exact hdiff.continuous.comp hc
  change Continuous (fun z => covariantNorm n j (fun y => g (KPCuspLogShape.meanHeight n y)) z)
  unfold covariantNorm
  split_ifs
  · exact hc0.norm
  · simp_rw [frameDerivative_radial n g hg]
    apply Continuous.sqrt
    apply continuous_finsetSum
    intro v hv
    split_ifs <;> fun_prop
  · simp_rw [hessian_radial n g hg hg']
    apply Continuous.sqrt
    apply continuous_finsetSum
    intro v hv
    apply continuous_finsetSum
    intro w hw
    split_ifs <;> fun_prop

theorem jetNorm_high_aestronglyMeasurable (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (k : ℕ) (j : Fin 3) (s : ℂ) (hs : s ∈ V) (A : ℝ) (hT : T+1 < A) (hB : B.τ < A) :
    AEStronglyMeasurable (jetNorm F ζ hζ C R P H U a ι B f χ source k j s)
      ((endMeasure F ζ hζ C R P H U a).restrict (tail F A)) := by
  let model : KPCuspCharts.Coordinates F → ℝ := fun p => covariantNorm (d F) j
    (fun y => radialModel F ζ hζ C R P H U a ι f k s (KPCuspLogShape.meanHeight (d F) y))
    (KPCuspCharts.toArch F p)
  have hm : Continuous model := by
    exact (radial_covariantNorm_continuous _ _ _ _).comp (KPCuspCharts.toArch_contDiff F).continuous
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (by exact measurableSet_Ioi.preimage measurable_snd : MeasurableSet (tail F A))] with p hp
  exact (jetNorm_radialModel F ζ hζ C R P H U a ι B f χ source hι hf k j s hs p
    (by change A < p.2 at hp; linarith) (by change A < p.2 at hp; linarith)).symm

private theorem polynomial_square_exp_bound (k : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → (1+t)^(2*k) ≤ M*Real.exp (r*t) := by
  let M : ℝ := ((2*k).factorial : ℝ)*r⁻¹^(2*k)*Real.exp r
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro t ht
  have hx : 0 ≤ r*(1+t) := by positivity
  have h := (Real.pow_div_factorial_le_exp (r*(1+t)) hx (2*k))
  have hf : 0 < ((2*k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hrpow : 0 < r^(2*k) := pow_pos hr _
  rw [div_le_iff₀ hf, mul_pow] at h
  have hp : r⁻¹^(2*k)*r^(2*k) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  calc
    _ = r⁻¹^(2*k)*(r^(2*k)*(1+t)^(2*k)) := by rw [← mul_assoc, hp, one_mul]
    _ ≤ r⁻¹^(2*k)*(Real.exp (r*(1+t))*((2*k).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = M*Real.exp (r*t) := by
      rw [show r*(1+t) = r+r*t by ring, Real.exp_add]
      dsimp [M]
      ring

set_option maxHeartbeats 1200000 in

theorem square_jet_exponential_bound (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) (j : Fin 3) :
    ∃ t₀ M : ℝ, 0 ≤ t₀ ∧ T+1 < t₀ ∧ B.τ < t₀ ∧ 0 ≤ M ∧
      ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K, ∀ p : KPCuspCharts.Coordinates F, t₀ ≤ p.2 →
        jetNorm F ζ hζ C R P H U a ι B f χ source k j s p ^ 2 ≤ M*Real.exp ((d F : ℝ)*p.2) := by
  obtain ⟨t₀,c,h0,hT,hB,hc,hbound⟩ := uniform_covariant_jets F ζ hζ C R P H U ι B f χ source hι hf K hK hKV k j
  have hd : 0 < (d F : ℝ) := by exact_mod_cast KPCuspLogShape.dimension_pos F H.totallyComplex
  obtain ⟨M,hM,hpoly⟩ := polynomial_square_exp_bound k (d F : ℝ) hd
  refine ⟨t₀,c^2*M,h0,hT,hB,by positivity,?_⟩
  intro a s hs p hp
  have hn := hbound a s hs p hp
  have hnon : 0 ≤ jetNorm F ζ hζ C R P H U a ι B f χ source k j s p := by
    unfold jetNorm covariantNorm
    split_ifs <;> positivity
  have hu : jetNorm F ζ hζ C R P H U a ι B f χ source k j s p ≤ c*(1+p.2)^k :=
    (mul_le_mul_iff_left₀ (Real.exp_pos (-(d F : ℝ)*p.2))).mp (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hn)
  calc
    _ ≤ (c*(1+p.2)^k)^2 := pow_le_pow_left₀ hnon hu 2
    _ = c^2*(1+p.2)^(2*k) := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
    _ ≤ c^2*(M*Real.exp ((d F : ℝ)*p.2)) := mul_le_mul_of_nonneg_left (hpoly p.2 (h0.trans hp)) (sq_nonneg _)
    _ = _ := by ring

theorem uniform_value_jets (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) :
    ∃ t₀ c : ℝ, 0 ≤ t₀ ∧ T + 1 < t₀ ∧ B.τ < t₀ ∧ 0 ≤ c ∧
      ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K, ∀ b : KPCuspCharts.Shape F, ∀ t : ℝ, t₀ ≤ t →
        Real.exp (-(d F : ℝ)*t) * jetNorm F ζ hζ C R P H U a ι B f χ source k 0 s ((0,b),t) ≤
          c * (1+t)^k * Real.exp (-(d F : ℝ)*t) := by
  obtain ⟨c,hc,hbound⟩ := parameterScalar_bound F ζ hζ C R P H U ι B f χ source hι hf K hK hKV k
  let t₀ : ℝ := max 0 (max (T+1) B.τ) + 1
  have ht0 : 0 ≤ t₀ := by dsimp [t₀]; have := le_max_left 0 (max (T+1) B.τ); linarith
  have hT : T+1 < t₀ := by
    dsimp [t₀]; have := le_max_left (T+1) B.τ; have := le_max_right 0 (max (T+1) B.τ); linarith
  have hB : B.τ < t₀ := by
    dsimp [t₀]; have := le_max_right (T+1) B.τ; have := le_max_right 0 (max (T+1) B.τ); linarith
  refine ⟨t₀,c,ht0,hT,hB,hc,?_⟩
  intro a s hs b t ht
  have hn := hbound a s hs ((0,b),t) (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
  have hm := exponent_margin F s (hKV hs) t (by linarith)
  simp only [jetNorm, covariantNorm, ite_true] at *
  calc
    _ ≤ Real.exp (-(d F : ℝ)*t) *
        (c*(1+t)^k*‖KPChamberOutgoingL2.outgoingFactor (d F) s t‖) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_nonneg _)
    _ = (c*(1+t)^k) * (Real.exp (-(d F : ℝ)*t) * ‖KPChamberOutgoingL2.outgoingFactor (d F) s t‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (mul_nonneg hc (pow_nonneg (by linarith) _))

def squareTail (k : ℕ) (j : Fin 3) (s : ℂ) (A : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in tail F A,
    ENNReal.ofReal (jetNorm F ζ hζ C R P H U a ι B f χ source k j s p ^ 2)
    ∂endMeasure F ζ hζ C R P H U a

set_option maxHeartbeats 1500000 in

theorem jets_memLp_square_bound (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) (j : Fin 3) :
    ∃ t₀ M : ℝ, 0 ≤ t₀ ∧ T+1 < t₀ ∧ B.τ < t₀ ∧ 0 ≤ M ∧
      ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K,
        MemLp (jetNorm F ζ hζ C R P H U a ι B f χ source k j s) 2
          ((endMeasure F ζ hζ C R P H U a).restrict (tail F t₀)) ∧
        squareTail F ζ hζ C R P H U a ι B f χ source k j s t₀ ≤ ENNReal.ofReal M := by
  obtain ⟨t₀,M,h0,hT,hB,hM,hbound⟩ := square_jet_exponential_bound F ζ hζ C R P H U ι B f χ source hι hf K hK hKV k j
  let mass : Cusps F ζ hζ C R P H U → ℝ≥0∞ := fun a => M.toNNReal •
    (∫⁻ p in tail F t₀, ENNReal.ofReal (Real.exp ((d F : ℝ)*p.2)) ∂endMeasure F ζ hζ C R P H U a)
  have hfin (a : Cusps F ζ hζ C R P H U) : mass a < ⊤ := by
    exact ENNReal.mul_lt_top (by simp) (end_exponential_mass_finite F ζ hζ C R P H U a (d F : ℝ)
      (by
        have hd : 0 < (d F : ℝ) := by exact_mod_cast KPCuspLogShape.dimension_pos F H.totallyComplex
        linarith) t₀)
  have hmass : ∀ a, mass a ≤ ENNReal.ofReal ((mass a).toReal) := fun a => by rw [ENNReal.ofReal_toReal (hfin a).ne]
  let N : ℝ := ∑ a : Cusps F ζ hζ C R P H U, (mass a).toReal
  have hN : 0 ≤ N := Finset.sum_nonneg (fun a ha => ENNReal.toReal_nonneg)
  refine ⟨t₀,N,h0,hT,hB,hN,?_⟩
  intro a s hs
  have hm := jetNorm_high_aestronglyMeasurable F ζ hζ C R P H U a ι B f χ source hι hf k j s (hKV hs) t₀ hT hB
  have hjpos (p) : 0 ≤ jetNorm F ζ hζ C R P H U a ι B f χ source k j s p := by
    unfold jetNorm covariantNorm; split_ifs <;> positivity
  have hsq : squareTail F ζ hζ C R P H U a ι B f χ source k j s t₀ ≤ mass a := by
    unfold squareTail mass
    change (∫⁻ p in tail F t₀, ENNReal.ofReal (jetNorm F ζ hζ C R P H U a ι B f χ source k j s p ^ 2) ∂_) ≤
      ENNReal.ofReal M * (∫⁻ p in tail F t₀, ENNReal.ofReal (Real.exp ((d F : ℝ)*p.2)) ∂_)
    rw [← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (by exact measurableSet_Ioi.preimage measurable_snd : MeasurableSet (tail F t₀))] with p hp
    rw [← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (hbound a s hs p (by exact (show t₀ < p.2 from hp).le))
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hm).mpr
    refine ⟨hm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [squareTail, Real.norm_eq_abs, abs_of_nonneg (hjpos _), abs_pow] using hsq.trans_lt (hfin a)
  · apply hsq.trans
    apply (hmass a).trans
    apply ENNReal.ofReal_le_ofReal
    exact Finset.single_le_sum (fun b hb => ENNReal.toReal_nonneg) (Finset.mem_univ a)

private theorem exponential_tail_tendsto (A₀ : ℝ) :
    Filter.Tendsto (fun A : ℝ => ∫⁻ p in tail F A,
      ENNReal.ofReal (Real.exp ((d F : ℝ)*p.2)) ∂endMeasure F ζ hζ C R P H U a)
      Filter.atTop (𝓝 0) := by
  let ν := (endMeasure F ζ hζ C R P H U a).withDensity
    (fun p => ENNReal.ofReal (Real.exp ((d F : ℝ)*p.2)))
  have hmeas (A : ℝ) : MeasurableSet (tail F A) := measurableSet_Ioi.preimage measurable_snd
  have hanti : Antitone (tail F) := by
    intro A B hAB p hp
    exact lt_of_le_of_lt hAB hp
  have hinter : (⋂ A : ℝ, tail F A) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h := Set.mem_iInter.mp hp (p.2+1)
    change p.2+1 < p.2 at h
    linarith
  have hfin : ν (tail F A₀) ≠ ⊤ := by
    rw [withDensity_apply _ (hmeas A₀)]
    exact (end_exponential_mass_finite F ζ hζ C R P H U a (d F : ℝ)
      (by
        have hd : 0 < (d F : ℝ) := by exact_mod_cast KPCuspLogShape.dimension_pos F H.totallyComplex
        linarith) A₀).ne
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun A => (hmeas A).nullMeasurableSet) hanti ⟨A₀,hfin⟩
  simp only [hinter, measure_empty, Function.comp_apply] at h
  have heq : (⇑ν ∘ tail F) = (fun A : ℝ => ∫⁻ p in tail F A,
      ENNReal.ofReal (Real.exp ((d F : ℝ)*p.2)) ∂endMeasure F ζ hζ C R P H U a) := by
    funext A
    exact withDensity_apply _ (hmeas A)
  rwa [heq] at h

theorem squareTail_uniform_vanishing (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) (j : Fin 3) (t₀ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, t₀ ≤ A ∧ ∀ A' : ℝ, A ≤ A' →
      ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K,
        squareTail F ζ hζ C R P H U a ι B f χ source k j s A' ≤ ENNReal.ofReal ε := by
  obtain ⟨τ,M,hτ,hT,hB,hM,hbound⟩ := square_jet_exponential_bound F ζ hζ C R P H U ι B f χ source hι hf K hK hKV k j
  let mass : ℝ → ℝ≥0∞ := fun A => ENNReal.ofReal M *
    ∑ a : Cusps F ζ hζ C R P H U,
      ∫⁻ p in tail F A, ENNReal.ofReal (Real.exp ((d F : ℝ)*p.2)) ∂endMeasure F ζ hζ C R P H U a
  have hsum : Filter.Tendsto (fun A : ℝ => ∑ a : Cusps F ζ hζ C R P H U,
      ∫⁻ p in tail F A, ENNReal.ofReal (Real.exp ((d F : ℝ)*p.2)) ∂endMeasure F ζ hζ C R P H U a)
      Filter.atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun a ha => exponential_tail_tendsto F ζ hζ C R P H U a τ)
  have hmass : Filter.Tendsto mass Filter.atTop (𝓝 0) := by
    simpa [mass] using ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.ofReal_ne_top)
  intro ε hε
  have hsmall := hmass.eventually_le_const (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨max t₀ (max τ A), le_max_left _ _, ?_⟩
  intro A' hA' a s hs
  have hτA : τ ≤ A' := (le_max_left τ A).trans ((le_max_right t₀ (max τ A)).trans hA')
  have hAA : A ≤ A' := (le_max_right τ A).trans ((le_max_right t₀ (max τ A)).trans hA')
  apply le_trans _ (hA A' hAA)
  unfold squareTail mass
  calc
    _ ≤ ENNReal.ofReal M * (∫⁻ p in tail F A', ENNReal.ofReal (Real.exp ((d F : ℝ)*p.2))
        ∂endMeasure F ζ hζ C R P H U a) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (by exact measurableSet_Ioi.preimage measurable_snd : MeasurableSet (tail F A'))] with p hp
      rw [← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal (hbound a s hs p (hτA.trans (show A' < p.2 from hp).le))
    _ ≤ _ := by
      apply mul_le_mul_right
      exact Finset.single_le_sum (f := fun b : Cusps F ζ hζ C R P H U =>
        ∫⁻ p in tail F A', ENNReal.ofReal (Real.exp ((d F : ℝ)*p.2)) ∂endMeasure F ζ hζ C R P H U b)
        (fun b hb => zero_le) (Finset.mem_univ a)

structure OutgoingConclusions : Prop where
  fiber_probability : ∀ a, IsProbabilityMeasure (fiberMeasure F ζ hζ C R P H U a)

  standard_integrable : ∀ s ∈ V, ∀ a b ε,
    KPGlobalEisensteinData.IntertwinerIntegrable (KPAdditiveHaar.adelicMeasure F)
      (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPCubicCoverConstruction.adelicW F ζ hζ))
      (KPGlobalTorusFunctionData.N F ζ hζ)
      (KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s))
      (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a 0 0 b ε)

  local_system : ∀ s ∈ V, ∀ a,
    coefficient F ζ hζ C R P H U a ι f s ∈ LocalZeroSections F ζ hζ C R P H U a
  unitary : ∀ a u (v : ZeroFiber F ζ hζ C R P H U a),
    ‖((KPContFlatCuspIncomingEvaluation.frequencies F ζ hζ C R P H U a).constantSystem.transport u v).val 0‖ =
      ‖v.val 0‖

  smooth_holomorphic : ∀ a (q : Chart F ζ hζ C R P H U a)
      (n : ℕ) (A : KPContLocalNorm.LocalBall n) (b : KPCuspCharts.Shape F)
      (e : KPContLocalNorm.Space n →L[ℝ] KPCuspCharts.Shape F),
    (∀ x ∈ A.carrier, b + e x ∈ (geometry F ζ hζ C R P H U a).atlas.shapeLift q) →
    KPCutoffSource.ChartSmoothHolomorphicOn A
      (fun s x => (coefficient F ζ hζ C R P H U a ι f s (b + e x)).val 0) V

  fiber_integrable : ∀ s ∈ V, ∀ a t b ε, T + 1 ≤ t → B.τ < t →
    Integrable (fun z : KernelTorus F ζ hζ C R P H U a =>
      correctionSheet F ζ hζ C R P H U a ι B f χ source s t (Quotient.out z) b ε)
      (fiberMeasure F ζ hζ C R P H U a)
  representative_independent : ∀ s ∈ V, ∀ a t b ε, T + 1 ≤ t → B.τ < t →
    ∀ x y : KPCuspCharts.Horizontal F,
      (QuotientAddGroup.mk x : KernelTorus F ζ hζ C R P H U a) = QuotientAddGroup.mk y →
      correctionSheet F ζ hζ C R P H U a ι B f χ source s t x b ε =
        correctionSheet F ζ hζ C R P H U a ι B f χ source s t y b ε

  outgoing_formula : ∀ s ∈ V, ∀ a t b, T + 1 ≤ t → B.τ < t →
    zeroMode F ζ hζ C R P H U a ι B f χ source s t b =
      KPChamberOutgoingL2.outgoingFactor (d F) s t • coefficient F ζ hζ C R P H U a ι f s b

  exponent_margin : ∀ s ∈ V, ∀ t : ℝ, 0 ≤ t →
    Real.exp (-(d F : ℝ) * t) * ‖KPChamberOutgoingL2.outgoingFactor (d F) s t‖ ≤
      Real.exp (-(d F : ℝ) * t)

  uniform_jets : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ k : ℕ, ∀ j : Fin 3,
    ∀ A : ∀ a, Chart F ζ hζ C R P H U a → Set (KPCuspCharts.Shape F),
      (∀ a q, IsCompact (A a q) ∧ A a q ⊆ (geometry F ζ hζ C R P H U a).atlas.shapeLift q) →
      ∃ t₀ c : ℝ, 0 ≤ t₀ ∧ T + 1 < t₀ ∧ B.τ < t₀ ∧ 0 ≤ c ∧
        ∀ a q s, s ∈ K → ∀ b ∈ A a q, ∀ t : ℝ, t₀ ≤ t →
          Real.exp (-(d F : ℝ) * t) *
            jetNorm F ζ hζ C R P H U a ι B f χ source k j s ((0,b),t) ≤
              c * (1 + t) ^ k * Real.exp (-(d F : ℝ) * t)

  l2_tails : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ k : ℕ, ∀ j : Fin 3,
    ∃ t₀ c : ℝ, 0 ≤ t₀ ∧ T + 1 < t₀ ∧ B.τ < t₀ ∧ 0 ≤ c ∧
      (∀ a s, s ∈ K →
        MemLp (jetNorm F ζ hζ C R P H U a ι B f χ source k j s) 2
          ((endMeasure F ζ hζ C R P H U a).restrict (tail F t₀)) ∧
        squareTail F ζ hζ C R P H U a ι B f χ source k j s t₀ ≤ ENNReal.ofReal c) ∧
      ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, t₀ ≤ A ∧ ∀ A' : ℝ, A ≤ A' → ∀ a s, s ∈ K →
        squareTail F ζ hζ C R P H U a ι B f χ source k j s A' ≤ ENNReal.ofReal ε

end DedekindZetaZeroFree.KPContActualChamberOutgoingAdapter

namespace DedekindZetaZeroFree

theorem kp_cont_actual_chamber_outgoing_adapter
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
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B
      KPContinuation.spectralDomain f χ) :
    KPContActualChamberOutgoingAdapter.OutgoingConclusions F ζ hζ C R P H U ι B f χ source := by
  refine {
    fiber_probability := fun a => KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
    standard_integrable := fun s hs a b ε =>
      KPContinuation.ChamberOutgoingSource.actual_standard_integrable F ζ hζ U ι f hι hf s hs
        (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a 0 0 b ε)
    unitary := fun a u v => KPContActualChamberOutgoingAdapter.unitary F ζ hζ C R P H U a u v
    exponent_margin := fun s hs t ht => KPContActualChamberOutgoingAdapter.exponent_margin F s hs t ht
    local_system := fun s hs a =>
      KPContActualChamberOutgoingAdapter.coefficient_local_system
        F ζ hζ C R P H U a ι f hι hf s hs
    smooth_holomorphic := fun a q n A b e _ =>
      KPContActualChamberOutgoingAdapter.coefficient_smooth_holomorphic
        F ζ hζ C R P H U a ι f hι hf n A b e
    fiber_integrable := fun s hs a t b ε _ ht =>
      KPContActualChamberOutgoingAdapter.correctionSheet_kernel_integrable
        F ζ hζ C R P H U a ι B f χ source hι hf s hs t b ε ht
    representative_independent := fun s hs a t b ε _ ht x y hxy =>
      KPContActualChamberOutgoingAdapter.correctionSheet_representative
        F ζ hζ C R P H U a ι B f χ source hι hf s hs t b ε ht x y hxy
    outgoing_formula := fun s hs a t b ht hb =>
      KPContActualChamberOutgoingAdapter.outgoing_formula
        F ζ hζ C R P H U a ι B f χ source hι hf s hs t b ht hb
    uniform_jets := fun K hK hKV k j A hA => by
      obtain ⟨t₀,c,h0,hT,hB,hc,hbound⟩ := KPContActualChamberOutgoingAdapter.uniform_covariant_jets
        F ζ hζ C R P H U ι B f χ source hι hf K hK hKV k j
      exact ⟨t₀,c,h0,hT,hB,hc, fun a q s hs b hb t ht => hbound a s hs ((0,b),t) ht⟩
    l2_tails := fun K hK hKV k j => by
      obtain ⟨t₀,c,h0,hT,hB,hc,hbound⟩ := KPContActualChamberOutgoingAdapter.jets_memLp_square_bound
        F ζ hζ C R P H U ι B f χ source hι hf K hK hKV k j
      exact ⟨t₀,c,h0,hT,hB,hc,hbound,
        KPContActualChamberOutgoingAdapter.squareTail_uniform_vanishing
          F ζ hζ C R P H U ι B f χ source hι hf K hK hKV k j t₀⟩ }

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.AdelicQuotients.CuspEndCoordinates
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualEndHaarTransport
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

theorem actual_end_coordinates_pushforward
    (a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U)
    (A : ℝ)
    (hA : (H.atlas (KPContActualAllCuspSource.level F ζ hζ C R P H U)).threshold < A) :
    Measure.map
      (KPContActualCollarBuffer.chartLift F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H a)
      ((KPContActualChamberOutgoingAdapter.endMeasure F ζ hζ C R P H U a).restrict
        {p : KPCuspCharts.Coordinates F | A < p.2}) =
    (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P
      (KPContActualAllCuspSource.level F ζ hζ C R P H U)).restrict
      (KPContActualCollarBuffer.endSet F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H A a) := by
  let V := KPContActualAllCuspSource.level F ζ hζ C R P H U
  let atlas := H.atlas V
  let G := (atlas.cuspAtlas a.1).geometry a.2
  let Γ := KPCuspGenuineMonodromy.Component F ζ hζ V (atlas.representative a.1)
  let σ := (atlas.cuspAtlas a.1).representative a.2
  let c := KPFiniteCuspAtlas.componentMap F ζ hζ V (atlas.representative a.1)
  let e := KPFiniteCuspAtlas.endSet F Γ σ A
  let E := c '' e
  let μ := ((((volume.prod G.shapeMeasure).prod
    (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))).restrict
    {p : KPCuspCharts.Coordinates F | p.1 ∈ G.fundamentalDomain}).restrict
    {p : KPCuspCharts.Coordinates F | A < p.2})
  let q : KPCuspCharts.Coordinates F → KPCuspSiegel.OrbitQuotient F Γ :=
    fun p => KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F p)
  have hc : Continuous c := by
    have he : c = atlas.components ∘ Sigma.mk a.1 := by
      funext x
      exact (atlas.components_formula a.1 x).symm
    rw [he]
    exact atlas.components.continuous.comp continuous_sigmaMk
  have hci : Function.Injective c := by
    intro x y h
    have hh : atlas.components ⟨a.1,x⟩ = atlas.components ⟨a.1,y⟩ := by
      simpa only [atlas.components_formula] using h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (atlas.components.injective hh)).2
  have hco : IsOpenMap c := by
    have he : c = atlas.components ∘ Sigma.mk a.1 := by
      funext x
      exact (atlas.components_formula a.1 x).symm
    rw [he]
    exact atlas.components.isOpenMap.comp isOpenMap_sigmaMk
  have hE : MeasurableSet E :=
    ((hco _ (KPFiniteAdelicCuspEnds.component_open_end F Γ σ A))).measurableSet
  have hq : Measurable q := measurable_quotient_mk''.comp
    ((KPCuspCharts.projectiveHomeomorph F σ).continuous.measurable.comp
      (KPCuspCharts.toArch_contDiff F).continuous.measurable)
  have hcoordinate : Measure.map q μ =
      (KPFiniteCuspAtlas.quotientVolume F Γ (atlas.cuspAtlas a.1).fundamentalDomain).restrict e := by
    have hv := KPMsFixedHaar.RadialIntegrationSteps.end_volume_at_cutoff atlas a A hA.le
    rw [KPFiniteAdelicCuspEnds.cusp_end_coordinate_volume F H.totallyComplex Γ
      (KPCuspArithmetic.conjugatedStabilizer F Γ ((atlas.cuspAtlas a.1).cusp a.2) σ)
      σ A ((atlas.cuspAtlas a.1).parabolic a.2) G _ (fun _ => rfl)] at hv
    exact hv
  have hchart : KPContActualCollarBuffer.chartLift F ζ hζ V R P H a = c ∘ q := by
    funext p
    rfl
  have hsub : E ⊆ Set.range c := Set.image_subset_range _ _
  have hre : ((KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P V).restrict
      (Set.range c)).restrict E =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P V).restrict E := by
    rw [Measure.restrict_restrict hE, Set.inter_eq_left.mpr hsub]
  change Measure.map (KPContActualCollarBuffer.chartLift F ζ hζ V R P H a)
      (((H.disintegration V).componentWeight a.1 •
        (((volume.prod G.shapeMeasure).prod
          (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))).restrict
            {p : KPCuspCharts.Coordinates F | p.1 ∈ G.fundamentalDomain})).restrict
              {p : KPCuspCharts.Coordinates F | A < p.2}) = _
  rw [Measure.restrict_smul, Measure.map_smul, hchart, ← Measure.map_map hc.measurable hq,
    hcoordinate]
  change _ = (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P V).restrict E
  rw [← hre, (H.disintegration V).component_measure a.1, Measure.restrict_smul,
    Measure.restrict_map hc.measurable hE]
  rw [show c ⁻¹' E = e from Set.preimage_image_eq _ hci]
  rw [hchart]
  exact (hc.measurable.comp hq).aemeasurable
end DedekindZetaZeroFree.KPContActualEndHaarTransport

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ArchimedeanIdeleDilation
section








noncomputable section
open MeasureTheory NumberField
open scoped Classical NumberField ENNReal NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.ArchHaar
variable {F : Type} [Field F] [NumberField F]

private theorem map_arch_mul_full (a : (KPGlobalTorusFunctionData.Adeles F)ˣ)
    (ha : a.val.2 = 1) :
    Measure.map (fun x : KPGlobalTorusFunctionData.Adeles F => a.val * x)
      (KPAdditiveHaar.adelicMeasure F) =
      (ENNReal.ofReal ‖a.val.1‖)⁻¹ • KPAdditiveHaar.adelicMeasure F := by
  let μa := KPAdditiveHaar.archMeasure F
  let μf := KPAdditiveHaar.finiteMeasure F
  let : μa.IsAddHaarMeasure := KPAdditiveHaar.archMeasure_isAddHaarMeasure F
  let : μf.IsAddHaarMeasure := KPAdditiveHaar.finiteMeasure_isAddHaarMeasure F
  let d : (InfiniteAdeleRing F)ˣ := Units.map (RingHom.fst _ _).toMonoidHom a
  let cast : InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F →
    KPGlobalTorusFunctionData.Adeles F := fun x => x
  have hc : Measurable cast := by
    have heq : (MeasurableSpace.prod inferInstance inferInstance :
      MeasurableSpace (InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) =
      borel (KPGlobalTorusFunctionData.Adeles F) := BorelSpace.measurable_eq
    change @Measurable _ _ (MeasurableSpace.prod inferInstance inferInstance) (borel _) _
    rw [heq]
    exact measurable_id
  let : SigmaCompactSpace (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  have hm : Measurable (fun x : KPGlobalTorusFunctionData.Adeles F => a.val * x) := by fun_prop
  have hp : Measurable (Prod.map (fun x : InfiniteAdeleRing F => d.val * x)
      (id : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F → _)) :=
    (continuous_const.mul continuous_id).measurable.prodMap measurable_id
  have harch : Measure.map (fun x : InfiniteAdeleRing F => d.val * x) μa =
      (ENNReal.ofReal ‖d.val‖)⁻¹ • μa := TateSLocalMeasurability.archimedean_map_mul F d
  have hprod : Measure.map (Prod.map (fun x : InfiniteAdeleRing F => d.val * x)
      (id : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F → _)) (μa.prod μf) =
      (ENNReal.ofReal ‖d.val‖)⁻¹ • (μa.prod μf) := by
    rw [← Measure.map_prod_map (f := fun x : InfiniteAdeleRing F => d.val * x) (g := id)
      μa μf (continuous_const.mul continuous_id).measurable measurable_id,
      Measure.map_id, harch, Measure.prod_smul_left]
  change Measure.map _ (Measure.map cast (μa.prod μf)) =
    (ENNReal.ofReal ‖d.val‖)⁻¹ • Measure.map cast (μa.prod μf)
  rw [Measure.map_map hm hc]
  have he : (fun x : KPGlobalTorusFunctionData.Adeles F => a.val * x) ∘ cast =
      cast ∘ Prod.map (fun x : InfiniteAdeleRing F => d.val * x) id := by
    funext x
    exact Prod.ext rfl (by change a.val.2 * x.2 = x.2; rw [ha, one_mul])
  rw [he, ← Measure.map_map hc hp, hprod, Measure.map_smul _ hc.aemeasurable]

theorem arch_idele_intrinsicHaarChar (a : (KPGlobalTorusFunctionData.Adeles F)ˣ)
    (ha : a.val.2 = 1) :
    (addEquivAddHaarChar (ContinuousAddEquiv.mulLeft a) : ℝ) = ‖a.val.1‖ := by
  let μ := KPAdditiveHaar.adelicMeasure F
  let := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  let m := addEquivAddHaarChar (ContinuousAddEquiv.mulLeft a)
  have hm := addEquivAddHaarChar_smul_map μ (ContinuousAddEquiv.mulLeft a)
  change m • Measure.map (fun x => a.val * x) μ = μ at hm
  rw [map_arch_mul_full a ha] at hm
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (0 : KPGlobalTorusFunctionData.Adeles F)
  let k : KPGlobalTorusFunctionData.Adeles F → ℂ := K.indicator (fun _ => 1)
  have hi : (∫ x, k x ∂μ) ≠ 0 := by
    rw [show k = K.indicator (fun _ => (1 : ℂ)) from rfl,
      integral_indicator_const _ hK.measurableSet]
    simpa only [Complex.real_smul, mul_one, Complex.ofReal_ne_zero, measureReal_def] using
      (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μ hKn).ne' hK.measure_ne_top).ne'
  have hn : 0 < ‖a.val.1‖ := by
    rw [InfiniteAdeleRing.norm_def]
    apply Finset.prod_pos
    intro w _
    apply pow_pos
    apply norm_pos_iff.mpr
    have hu := congrArg (fun x : KPGlobalTorusFunctionData.Adeles F => x.1 w) a.val_inv
    change a.val.1 w * a.inv.1 w = 1 at hu
    exact left_ne_zero_of_mul_eq_one hu
  have hh := congrArg (fun ν : Measure (KPGlobalTorusFunctionData.Adeles F) => ∫ x, k x ∂ν) hm
  rw [integral_smul_nnreal_measure, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hn.le] at hh
  have he : (m : ℂ) * (‖a.val.1‖ : ℂ)⁻¹ = 1 := by
    apply mul_right_cancel₀ hi
    simpa [NNReal.smul_def, RCLike.real_smul_eq_coe_mul, mul_assoc, μ] using hh
  have he' : (m : ℂ) = (‖a.val.1‖ : ℂ) := by
    have he'' := congrArg (fun x : ℂ => x * (‖a.val.1‖ : ℂ)) he
    simpa [mul_assoc, Complex.ofReal_ne_zero.mpr hn.ne'] using he''
  exact_mod_cast he'

theorem arch_idele_integral_mul_inv
    (μ : Measure (KPGlobalTorusFunctionData.Adeles F)) [μ.IsAddHaarMeasure]
    (a : (KPGlobalTorusFunctionData.Adeles F)ˣ) (ha : a.val.2 = 1)
    (k : KPGlobalTorusFunctionData.Adeles F → ℂ) (_hi : Integrable k μ) :
    (∫ x, k (x * (↑a⁻¹ : KPGlobalTorusFunctionData.Adeles F)) ∂μ) =
      (‖a.val.1‖ : ℂ) * ∫ x, k x ∂μ := by
  let T := ContinuousAddEquiv.mulLeft a
  let m := addEquivAddHaarChar T
  have hm := addEquivAddHaarChar_smul_map μ T.symm
  rw [addEquivAddHaarChar_symm] at hm
  have hmap : μ.map T.symm = m • μ := by
    have hh := congrArg (fun ν : Measure (KPGlobalTorusFunctionData.Adeles F) => m • ν) hm
    simpa [m, smul_smul, mul_inv_cancel₀ (addEquivAddHaarChar_pos T).ne'] using hh
  have he : ⇑T.symm.toMeasurableEquiv = fun x : KPGlobalTorusFunctionData.Adeles F =>
      x * (↑a⁻¹ : KPGlobalTorusFunctionData.Adeles F) := by
    ext x
    apply T.injective
    change T (T.symm x) = (↑a : KPGlobalTorusFunctionData.Adeles F) * (x * ↑a⁻¹)
    rw [T.apply_symm_apply, mul_left_comm, Units.mul_inv, mul_one]
  have hh := integral_map_equiv (μ := μ) T.symm.toMeasurableEquiv k
  rw [he] at hh
  have heT : ⇑T.symm = fun x : KPGlobalTorusFunctionData.Adeles F => x * ↑a⁻¹ := he
  rw [heT] at hmap
  rw [← hh, hmap, integral_smul_nnreal_measure]
  change ((addEquivAddHaarChar (ContinuousAddEquiv.mulLeft a) : ℝ) : ℂ) * _ = _
  rw [arch_idele_intrinsicHaarChar a ha]
end DedekindZetaZeroFree.CompactPeriodAnalyticity.ArchHaar

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.WeylIntegralWeights
section







noncomputable section
open scoped Classical NumberField
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.WeylIntegral
open KPLiteralRaw ArchValue

private theorem single_arch_norm (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (w : InfinitePlace F) (y : ℂˣ) :
    let a := KPRationalAdelicSplitting.localIdele F (Sum.inl w)
      (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toMonoidHom y)
    ‖a.val.1‖ = ‖(y : ℂ)‖ ^ 2 := by
  dsimp
  rw [InfiniteAdeleRing.norm_def, Finset.prod_eq_single w]
  · simp [KPRationalAdelicSplitting.localIdele]
    rw [(KPHilbert.infinite_isComplex F ζ hζ w).mult_eq_two]
    congr 1
    let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    have he := e.isometry.dist_eq
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm (y : ℂ)) 0
    have he0 : e 0 = 0 := (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).map_zero
    have hey : e ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm (y : ℂ)) = (y : ℂ) :=
      RingEquiv.apply_symm_apply _ _
    simpa only [he0, hey, dist_zero_right] using he.symm
  · intro u _ hu
    simp [KPRationalAdelicSplitting.localIdele, hu]
  · simp

theorem literal_weyl_integral_weight
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K) (s : ℂ)
    (w : InfinitePlace F) (g : G F ζ hζ) (y : ℂˣ)
    (hi : Integrable (fun x : KPAdeles F => f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g))
      (KPAdditiveHaar.adelicMeasure F))
    (_hia : Integrable (fun x : KPAdeles F => f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x *
        (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
          (Function.update (fun _ => (1 : ℂ)) w (y : ℂ)) * g)))
      (KPAdditiveHaar.adelicMeasure F)) :
    (∫ x : KPAdeles F, f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x *
        (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
          (Function.update (fun _ => (1 : ℂ)) w (y : ℂ)) * g))
      ∂KPAdditiveHaar.adelicMeasure F) =
    KPGlobalExceptionalParameter.realLogPower (‖(y : ℂ)‖ ^ 2) (1 / 3 - s) *
      ∫ x : KPAdeles F, f.val s
        (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g)
        ∂KPAdditiveHaar.adelicMeasure F := by
  letI := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  let a := KPRationalAdelicSplitting.localIdele F (Sum.inl w)
    (Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toMonoidHom y)
  have ha : a.val.2 = 1 := by simp [a, KPRationalAdelicSplitting.localIdele]
  have hnorm := single_arch_norm F ζ hζ w y
  have h := ArchHaar.arch_idele_integral_mul_inv
    (KPAdditiveHaar.adelicMeasure F) a ha
    (fun x => f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
      KPGlobalTorusFunctionData.N F ζ hζ x * g)) hi
  rw [hnorm] at h
  simp_rw [literal_single_arch_weyl_value F ζ hζ K f s w y]
  rw [integral_const_mul, h, ← mul_assoc]
  congr 1
  have hp : 0 < ‖(y : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr y.ne_zero) _
  have he : ((‖(y : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      KPGlobalExceptionalParameter.realLogPower (‖(y : ℂ)‖ ^ 2) 1 := by
    unfold KPGlobalExceptionalParameter.realLogPower
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log hp]
  rw [he]
  unfold KPGlobalExceptionalParameter.realLogPower
  rw [← Complex.exp_add]
  congr 1
  ring

theorem completion_weyl_integral_weight
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (K : Subgroup (G F ζ hζ)) (f : Flat F ζ hζ K) (s : ℂ)
    (w : InfinitePlace F) (z : w.Completionˣ) (g : G F ζ hζ)
    (hi : Integrable (fun x : KPAdeles F => f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g))
      (KPAdditiveHaar.adelicMeasure F))
    (hia : Integrable (fun x : KPAdeles F => f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x *
        (KPRationalAdelicSplitting.pglA F ζ hζ
          (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z) * g)))
      (KPAdditiveHaar.adelicMeasure F)) :
    (∫ x : KPAdeles F, f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x *
        (KPRationalAdelicSplitting.pglA F ζ hζ
          (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z) * g))
      ∂KPAdditiveHaar.adelicMeasure F) =
    KPGlobalExceptionalParameter.realLogPower (‖(z : w.Completion)‖ ^ 2) (1 / 3 - s) *
      ∫ x : KPAdeles F, f.val s
        (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x * g)
        ∂KPAdditiveHaar.adelicMeasure F := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)
  let y : ℂˣ := Units.map e.toMonoidHom z
  have hy : Units.map e.symm.toMonoidHom y = z := by
    apply Units.ext
    exact e.symm_apply_apply _
  have ha : KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
      (Function.update (fun _ => (1 : ℂ)) w (y : ℂ)) =
      KPRationalAdelicSplitting.pglA F ζ hζ
        (KPRationalAdelicSplitting.localIdele F (Sum.inl w) z) := by
    rw [actual_arch_single_diagonal F ζ hζ w y]
    change KPRationalAdelicSplitting.pglA F ζ hζ
      (KPRationalAdelicSplitting.localIdele F (Sum.inl w) (Units.map e.symm.toMonoidHom y)) = _
    rw [hy]
  have hnorm : ‖(y : ℂ)‖ = ‖(z : w.Completion)‖ := by
    let ei := InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    have he := ei.isometry.dist_eq (z : w.Completion) 0
    have he' : ei (z : w.Completion) = (y : ℂ) := rfl
    simpa only [dist_zero_right, he', show ei 0 = 0 from e.map_zero] using he
  have hia' : Integrable (fun x : KPAdeles F => f.val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ x *
        (KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ
          (Function.update (fun _ => (1 : ℂ)) w (y : ℂ)) * g)))
      (KPAdditiveHaar.adelicMeasure F) := by
    simpa only [ha] using hia
  have h := literal_weyl_integral_weight F ζ hζ K f s w g y hi hia'
  simpa only [ha, hnorm] using h
end DedekindZetaZeroFree.CompactPeriodAnalyticity.WeylIntegral

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PowerEnvelopes.ComplexIntegrability
section







namespace DedekindZetaZeroFree.ThetaRawSheetEnvelope.WeightedWhittakerSheets
noncomputable section
open MeasureTheory NumberField
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem weighted_archPowerMajorant_integrable (ν : Measure ℂˣ) [ν.IsHaarMeasure]
    (B s : ℝ) (hs : -(1 / 4 : ℝ) < s) (hBs : s < B) :
    Integrable (fun z : ℂˣ => ((‖z.val‖ ^ 2) ^ s) *
      archPowerMajorant B (‖z.val‖ ^ 2)) ν := by
  have hi := SheetPowerMinIntegrability.complex_units_min_powers_integrable
    (2 * (s + 1 / 4)) (2 * (s - B)) (by linarith) (by linarith) ν
  convert hi using 1
  funext z
  have hz : 0 < ‖z.val‖ := norm_pos_iff.mpr z.ne_zero
  have hz2 : 0 < ‖z.val‖ ^ 2 := pow_pos hz 2
  unfold archPowerMajorant
  rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hz2.le _)]
  change min ((‖z.val‖ ^ 2) ^ s * (‖z.val‖ ^ 2) ^ (1 / 4 : ℝ))
    ((‖z.val‖ ^ 2) ^ s * (‖z.val‖ ^ 2) ^ (-B)) = _
  rw [← Real.rpow_add hz2 s (1 / 4 : ℝ), ← Real.rpow_add hz2 s (-B)]
  rw [← Real.rpow_natCast ‖z.val‖ 2, ← Real.rpow_mul hz.le, ← Real.rpow_mul hz.le]
  congr 2 <;> ring

end
end DedekindZetaZeroFree.ThetaRawSheetEnvelope.WeightedWhittakerSheets

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PowerEnvelopes.NonarchimedeanIntegrability
section







namespace DedekindZetaZeroFree.ThetaRawSheetEnvelope.WeightedWhittakerSheets
noncomputable section
open MeasureTheory NumberField
open scoped Topology
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]

theorem weighted_finitePowerMajorant_integrable
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (ν : Measure (v.adicCompletion F)ˣ) [ν.IsHaarMeasure]
    (M s : ℝ) (hM : 0 < M) (hs : -(1 / 4 : ℝ) < s) :
    Integrable (fun z : (v.adicCompletion F)ˣ => (‖z.val‖ ^ s) *
      finitePowerMajorant M ‖z.val‖) ν := by
  classical

  set g : v.adicCompletion F → ℂ := fun x => if ‖x‖ ≤ M then 1 else 0 with hg
  have hglc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    by_cases hx : ‖x‖ ≤ M
    · refine ⟨Metric.ball x M, Metric.isOpen_ball, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_self]
        exact hM
      · intro y hy
        have hy' : ‖y‖ ≤ M := by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          calc ‖y‖ = ‖x + (y - x)‖ := by congr 1; ring
            _ ≤ max ‖x‖ ‖y - x‖ := IsUltrametricDist.norm_add_le_max x (y - x)
            _ ≤ M := max_le hx hy.le
        simp only [hg]
        rw [if_pos hy', if_pos hx]
    · refine ⟨{y | M < ‖y‖}, isOpen_lt continuous_const continuous_norm, ?_, ?_⟩
      · exact not_le.mp hx
      · intro y hy
        simp only [Set.mem_setOf_eq] at hy
        simp only [hg]
        rw [if_neg (not_le.mpr hy), if_neg hx]
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : v.adicCompletion F) M) ?_
    intro x hx
    simp only [hg]
    exact if_neg (by rw [Metric.mem_closedBall, dist_eq_norm] at hx; simpa using hx)
  have hz : 0 < (((s + 1 / 4 : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]; linarith
  have h := DedekindZetaZeroFree.ProbeSheetGlobalIntegrability.finiteUnitsMellin_integrable
    F v g hglc hgc ν (((s + 1 / 4 : ℝ) : ℂ)) hz
  refine h.norm.congr ?_
  filter_upwards with x
  simp only [hg]
  have hnpos : 0 < ‖x.val‖ := norm_pos_iff.mpr (Units.ne_zero x)
  have hnorm : ‖(((‖x.val‖ : ℝ)) : ℂ) ^ ((s + 1 / 4 : ℝ) : ℂ)‖
      = ‖x.val‖ ^ (s + 1 / 4) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re]
  by_cases h : ‖x.val‖ ≤ M
  · rw [if_pos h, one_mul, hnorm, finitePowerMajorant, if_pos h,
      Real.rpow_add hnpos s (1 / 4)]
    rfl
  · rw [if_neg h, zero_mul, norm_zero, finitePowerMajorant, if_neg h, mul_zero]

end
end DedekindZetaZeroFree.ThetaRawSheetEnvelope.WeightedWhittakerSheets

end
