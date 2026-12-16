-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0526
public import DZ436.P0425
public import DZ436.P0481
public import DZ436.P0484
public import DZ436.P0567
public import DZ436.P0572
public import DZ436.P0444
public import DZ436.P0535
public import DZ436.P0506
public import DZ436.P0586
public import DZ436.P0582
public import DZ436.P0583
public import DZ436.P0519
public import DZ436.P0318
public import DZ436.P0575

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspMeasures.StabilizerAveragesAndCoarea
section







noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure

open KPCompactStabilizerHaarSources
attribute [local instance] KPCompactStabilizerHaarSources.groupMeasurableSpace
  KPCompactStabilizerHaarSources.groupBorelSpace
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming archEquiv → archEquiv
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming basepoint_eq → basepoint_eq

set_option backward.isDefEq.respectTransparency false in
private theorem original_full_K (d : ℕ) (μ : Measure (G d)) [μ.IsHaarMeasure] :
    ∃ (e : G d ≃ₜ (X d × K d)) (c : ℝ≥0), 0 < c ∧
      (∀ g, (e g).1 = g • o d) ∧
      (∀ x k, e.symm (x, k) =
        KPArithmeticAction.productProjectiveSection d x * (k : G d)) ∧
      Measure.map e μ =
        (c : ℝ≥0∞) • ((KPArch.hyperbolicVolume d).prod (stabilizerHaar d)) := by
  obtain ⟨e, heOrbit, heFiber⟩ := product_iwasawa_homeomorph d
  obtain ⟨hfinite, hpositive, hinvariant⟩ := hyperbolic_volume_properties d
  let ν : Measure (G d) :=
    Measure.map e.symm ((KPArch.hyperbolicVolume d).prod (stabilizerHaar d))
  have : ν.IsHaarMeasure := compact_fiber_lift_isHaar d e heFiber
    (KPArch.hyperbolicVolume d) hfinite hpositive hinvariant
    (stabilizerHaar d) inferInstance inferInstance
  refine ⟨e, Measure.haarScalarFactor μ ν,
    Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν, heOrbit, heFiber, ?_⟩
  calc
    Measure.map e μ = Measure.map e (Measure.haarScalarFactor μ ν • ν) :=
      congrArg (Measure.map e) (Measure.isMulLeftInvariant_eq_smul μ ν)
    _ = (Measure.haarScalarFactor μ ν : ℝ≥0∞) • Measure.map e ν :=
      Measure.map_smul _ e.measurable.aemeasurable
    _ = _ := by
      congr 1
      dsimp [ν]
      rw [Measure.map_map e.measurable e.symm.measurable]
      simp only [e.apply_symm_apply, Function.comp_def, Measure.map_id']

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

set_option backward.isDefEq.respectTransparency false in
private theorem original_recipe_full_K
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) :
    ∃ (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
        (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
      (c : ℝ≥0), 0 < c ∧
      (∀ g, (e g).1 = KPMsFixedHaarDisintegration.archBasepoint F g) ∧
      (∀ x k i, (e.symm (x, k)) (KPCusp.complexPlace F i) =
        (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
          (k : G (KPCuspLogShape.dimension F))) i) ∧
      Measure.map e R.archHaar = (c : ℝ≥0∞) •
        ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).prod
          (stabilizerHaar (KPCuspLogShape.dimension F))) := by
  let : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  let := R.arch_isHaar
  let a := archEquiv F ζ hζ
  let : (Measure.map a R.archHaar).IsHaarMeasure := a.isHaarMeasure_map R.archHaar
  obtain ⟨e, c, hc, heOrbit, heFiber, he⟩ := original_full_K
    (KPCuspLogShape.dimension F) (Measure.map a R.archHaar)
  refine ⟨a.toHomeomorph.trans e, c, hc, ?_, ?_, ?_⟩
  · intro g
    exact (heOrbit (a g)).trans (basepoint_eq F ζ hζ g).symm
  · intro x k i
    have hf : a ((a.toHomeomorph.trans e).symm (x, k)) =
        KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
          (k : G (KPCuspLogShape.dimension F)) := by
      change a (a.symm (e.symm (x, k))) = _
      rw [a.apply_symm_apply]
      exact heFiber x k
    exact congrFun hf i
  · have ha : Measurable (fun g => a g) := a.continuous.measurable
    rw [Measure.map_map e.measurable ha] at he
    exact he

open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming rationalArch → rationalArch
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming subgroupEquiv → subgroupEquiv
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming rationalArch_equivariant → rationalArch_equivariant
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming basepoint_continuous → basepoint_continuous
open KPActualComponentHaarSources

set_option backward.isDefEq.respectTransparency false in

private theorem actual_atlas_group_domain
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : KPMsFixedHaar.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (i : Fin A.componentCount) :
    IsFundamentalDomain (Ga F ζ hζ hF U A i)
      (KPMsFixedHaarDisintegration.archBasepoint F ⁻¹'
        (A.cuspAtlas i).fundamentalDomain) R.archHaar := by
  obtain ⟨e,c,hc,heBase,heFiber,heMap⟩ := original_recipe_full_K R
  let : IsFiniteMeasureOnCompacts (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) :=
    (hyperbolic_volume_properties (KPCuspLogShape.dimension F)).1
  have hfst : Measure.map (KPMsFixedHaarDisintegration.archBasepoint F) R.archHaar =
      (c : ℝ≥0∞) • KPArch.hyperbolicVolume (KPCuspLogShape.dimension F) := by
    have hfun : KPMsFixedHaarDisintegration.archBasepoint F = Prod.fst ∘ e :=
      funext fun g => (heBase g).symm
    rw [hfun, ← Measure.map_map measurable_fst e.measurable, heMap,
      Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod]
    simp
  have hb := (basepoint_continuous F ζ hζ).measurable
  have hqmp : MeasureTheory.QuasiMeasurePreserving (KPMsFixedHaarDisintegration.archBasepoint F)
      R.archHaar (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) :=
    ⟨hb.aemeasurable, by rw [hfst]; exact Measure.smul_absolutelyContinuous⟩
  exact (A.cuspAtlas i).isFundamentalDomain.preimage_of_equiv hqmp
    (subgroupEquiv F ζ hζ hF U A i).bijective
    (fun γ g => rationalArch_equivariant F ζ hζ γ g)

open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tilingLift → tilingLift
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_arch_m → tiling_arch_m
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_finite_m → tiling_finite_m
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tilingLift_finite → tilingLift_finite
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tiling_preserve_base → tiling_preserve_base

 theorem actual_rational_finite_fiber
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : KPMsFixedHaar.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (i : Fin A.componentCount)
    (γ : Gi F ζ hζ hF U A i)
    (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) [ν.IsHaarMeasure] :
    ∃ d : KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      (∀ a b, tilingLift F ζ hζ γ.val * m F ζ hζ (a,b) =
        m F ζ hζ (rationalArch F ζ hζ γ.val * a, d*b)) ∧
      (fun b => d*b) ⁻¹' B F ζ hζ hF U A i = B F ζ hζ hF U A i ∧
      MeasurePreserving (fun b => d*b)
        (ν.restrict (B F ζ hζ hF U A i)) (ν.restrict (B F ζ hζ hF U A i)) := by
  obtain ⟨e,he⟩ := actual_product_splitting F ζ hζ
  have hem : ∀ p, e p = m F ζ hζ p := fun p => he p.1 p.2
  let d := (e.symm (tilingLift F ζ hζ γ.val)).2
  have ha : (e.symm (tilingLift F ζ hζ γ.val)).1 = rationalArch F ζ hζ γ.val := by
    have hh := congrArg (KPSmoothLocalQuotientCharts.archProjection F ζ hζ)
      (e.apply_symm_apply (tilingLift F ζ hζ γ.val))
    rw [hem, tiling_arch_m] at hh
    exact hh
  have hmul : ∀ a b, tilingLift F ζ hζ γ.val * m F ζ hζ (a,b) =
      m F ζ hζ (rationalArch F ζ hζ γ.val * a,d*b) := by
    intro a b
    rw [← e.apply_symm_apply (tilingLift F ζ hζ γ.val), ← hem (a,b), ← map_mul]
    change e ((e.symm (tilingLift F ζ hζ γ.val)).1 * a, d*b) = _
    rw [ha,hem]
  have hd : KPCuspGenuineMonodromy.finiteBase F ζ hζ d =
      KPFiniteComponents.diagonal F γ.val := by
    have hh := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) (hmul 1 1)
    rw [tiling_finite_m,map_mul,tilingLift_finite,tiling_finite_m] at hh
    simpa only [map_one,mul_one] using hh.symm
  have hpre : (fun b => d*b) ⁻¹' B F ζ hζ hF U A i = B F ζ hζ hF U A i := by
    ext b
    constructor
    · intro hb
      have hh := tiling_preserve_base F ζ hζ U (A.representative i)
        (d*b) b γ⁻¹ hb (by
          simp only [map_mul,map_inv,hd,Subgroup.coe_inv,inv_mul_cancel_left])
      exact hh
    · intro hb
      exact tiling_preserve_base F ζ hζ U (A.representative i) b (d*b) γ hb
        (by rw [map_mul,hd])
  refine ⟨d,hmul,hpre,?_⟩
  have hm := (measurePreserving_mul_left ν d).restrict_preimage_emb
    ((Homeomorph.mulLeft d).measurableEmbedding) (B F ζ hζ hF U A i)
  rwa [hpre] at hm

open _root_.DedekindZetaZeroFree.KPCompactStabilizerHaarSources renaming cocycle → cocycle
open _root_.DedekindZetaZeroFree.KPCompactStabilizerHaarSources renaming cocycle_continuous → cocycle_continuous

 theorem actual_rational_Iwasawa_fiber
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ a, (e a).1 = KPMsFixedHaarDisintegration.archBasepoint F a)
    (heFiber : ∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
      (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
        (k : G (KPCuspLogShape.dimension F))) j)
    (σ : KPCuspArithmetic.PGL2 F) :
    ∃ κ : X (KPCuspLogShape.dimension F) → K (KPCuspLogShape.dimension F),
      Continuous κ ∧
      (∀ x k, e.symm (σ • x,κ x*k) = rationalArch F ζ hζ σ * e.symm (x,k)) ∧
      ∀ x, MeasurePreserving (fun k => κ x*k)
        (stabilizerHaar (KPCuspLogShape.dimension F))
        (stabilizerHaar (KPCuspLogShape.dimension F)) := by
  let a := archEquiv F ζ hζ
  let d := KPCuspLogShape.dimension F
  let : BorelSpace (K d) := stabilizerBorelSpace d
  have he : ∀ y k, a (e.symm (y,k)) = KPArithmeticAction.productProjectiveSection d y *
      (k : G d) := by
    intro y k
    funext j
    exact heFiber y k j
  have hbase : ∀ y k, KPMsFixedHaarDisintegration.archBasepoint F (e.symm (y,k)) = y := by
    intro y k
    rw [← heBase,e.apply_symm_apply]
  have haction : ∀ x : X d, a (rationalArch F ζ hζ σ) • x = σ • x := by
    intro x
    have hb := rationalArch_equivariant F ζ hζ σ (e.symm (x,1))
    rw [basepoint_eq F ζ hζ,map_mul,mul_smul,← basepoint_eq F ζ hζ] at hb
    change a (rationalArch F ζ hζ σ) •
      KPMsFixedHaarDisintegration.archBasepoint F (e.symm (x,1)) =
      σ • KPMsFixedHaarDisintegration.archBasepoint F (e.symm (x,1)) at hb
    simpa only [hbase] using hb
  refine ⟨cocycle d (a (rationalArch F ζ hζ σ)),cocycle_continuous _ _,?_,?_⟩
  · intro x k
    apply a.injective
    rw [map_mul,he,he]
    change KPArithmeticAction.productProjectiveSection d (σ • x) *
      (((KPArithmeticAction.productProjectiveSection d
        (a (rationalArch F ζ hζ σ) • x))⁻¹ * a (rationalArch F ζ hζ σ) *
          KPArithmeticAction.productProjectiveSection d x) * (k : G d)) = _
    rw [haction]
    simp only [mul_assoc,mul_inv_cancel_left]
  · intro x
    set_option backward.isDefEq.respectTransparency false in
      exact measurePreserving_mul_left _ _

 theorem actual_compact_finite_test_covariance
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : KPMsFixedHaar.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U) (i : Fin A.componentCount)
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ a, (e a).1 = KPMsFixedHaarDisintegration.archBasepoint F a)
    (heFiber : ∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
      (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
        (k : G (KPCuspLogShape.dimension F))) j)
    (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) [ν.IsHaarMeasure]
    [SFinite ν]
    (φ : KPSmoothLocalQuotientCharts.X F ζ hζ → ℝ≥0∞) (hφ : Measurable φ)
    (γ : Gi F ζ hζ hF U A i) (x : X (KPCuspLogShape.dimension F)) :
    (∫⁻ p : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      φ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (m F ζ hζ (e.symm (γ • x,p.1),p.2)))
      ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
        (ν.restrict (B F ζ hζ hF U A i))) =
    ∫⁻ p : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      φ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (m F ζ hζ (e.symm (x,p.1),p.2)))
      ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
        (ν.restrict (B F ζ hζ hF U A i)) := by
  let d := KPCuspLogShape.dimension F
  let : BorelSpace (K d) := stabilizerBorelSpace d
  let : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  let := ActualQuotient.actual_cover_secondCountable F ζ hζ
  obtain ⟨ep,hep⟩ := actual_product_splitting F ζ hζ
  let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := ep.toHomeomorph.secondCountableTopology
  let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F) :=
    (isEmbedding_prodMkLeft (1 : KPFiniteCuspAtlas.FiniteCover F ζ hζ)).secondCountableTopology
  let : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isEmbedding_prodMkRight (1 : KPSmoothActualFlowData.GInfinity F)).secondCountableTopology
  let : BorelSpace (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := inferInstance
  obtain ⟨κ,hκ,heTrans,hκMP⟩ := actual_rational_Iwasawa_fiber (ζ := ζ) (hζ := hζ) e heBase heFiber γ.val
  have heTrans' : ∀ k, e.symm (γ • x,κ x*k) = rationalArch F ζ hζ γ.val * e.symm (x,k) :=
    fun k => heTrans x k
  obtain ⟨b,hb,hbB,hbMP⟩ := actual_rational_finite_fiber hF U A i γ ν
  let f : K d × KPFiniteCuspAtlas.FiniteCover F ζ hζ → ℝ≥0∞ := fun p =>
    φ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (m F ζ hζ (e.symm (γ • x,p.1),p.2)))
  have hfm : Measurable f := by
    apply hφ.comp
    exact (continuous_quotient_mk'.comp
      (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
        (e.symm.continuous.comp (continuous_const.prodMk continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd))).measurable
  have hp := (hκMP x).prod hbMP
  have htest : ∀ p : K d × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      f (κ x*p.1,b*p.2) = φ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (m F ζ hζ (e.symm (x,p.1),p.2))) := by
    intro p
    dsimp only [f]
    rw [heTrans',← hb]
    congr 1
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have hγ : tilingLift F ζ hζ γ.val ∈ KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ :=
      ⟨rationalEquiv F γ.val,rfl⟩
    simpa only [mul_inv_rev,mul_assoc,mul_inv_cancel_left] using
      (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).inv_mem hγ
  have hh := hp.lintegral_comp hfm
  change (∫⁻ p : K d × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
    f (κ x*p.1,b*p.2) ∂(stabilizerHaar d).prod (ν.restrict (B F ζ hζ hF U A i))) =
    ∫⁻ p, f p ∂(stabilizerHaar d).prod (ν.restrict (B F ζ hζ hF U A i)) at hh
  simp only [htest] at hh
  exact hh.symm

private theorem actual_component_pinned_domain
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : KPMsFixedHaar.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaar.SphericalTransport F ζ hζ)
    (i : Fin A.componentCount) :
    ∃ ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ), ν.IsHaarMeasure ∧
      Measure.map (m F ζ hζ) (R.archHaar.prod ν) = R.adelicHaar ∧
      MeasurableSet (B F ζ hζ hF U A i) ∧
      0 < ν (B F ζ hζ hF U A i) ∧ ν (B F ζ hζ hF U A i) < ⊤ ∧
      R.quotientHaar.restrict (P.projection U ⁻¹' C F ζ hζ hF U A i) =
        Measure.map (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ∘ m F ζ hζ)
          ((R.archHaar.restrict (KPMsFixedHaarDisintegration.archBasepoint F ⁻¹'
              (A.cuspAtlas i).fundamentalDomain)).prod
            (ν.restrict (B F ζ hζ hF U A i))) := by
  obtain ⟨ν,hν,hproduct,D',hD'm,hD',hBm,hBpositive,hBfinite,hdis⟩ :=
    actual_component_product_disintegration F ζ hζ hF U A R P i
  let := hν
  let := R.arch_isHaar
  let := R.adelic_isHaar
  let D := KPMsFixedHaarDisintegration.archBasepoint F ⁻¹'
    (A.cuspAtlas i).fundamentalDomain
  have hDm : MeasurableSet D :=
    (basepoint_continuous F ζ hζ).measurable (A.cuspAtlas i).measurable_fundamentalDomain
  have hD : IsFundamentalDomain (Ga F ζ hζ hF U A i) D R.archHaar :=
    actual_atlas_group_domain hF U A R i
  obtain ⟨hT,hSm,hSsub,hS⟩ :=
    ProductDisintegration.product_domain_partial_fundamental
      F ζ hζ hF U A R P i ν hproduct D hDm hD
  refine ⟨ν,hν,hproduct,hBm,hBpositive,hBfinite,?_⟩
  let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  let := ActualQuotient.actual_cover_secondCountable F ζ hζ
  let : Countable (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) := by
    have hΓ := ActualQuotient.actual_rational_closed_discrete F ζ hζ
    exact (IsLindelof.countable_of_isDiscrete hΓ.1.isLindelof hΓ.2).to_subtype
  have hq : Measurable (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    (show Continuous (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) from
      continuous_quot_mk).measurable
  have hqi : ∀ (γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) y,
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (γ • y) =
        KPSmoothLocalQuotientCharts.quotientMap F ζ hζ y := by
    intro γ y
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simpa [Subgroup.smul_def, mul_assoc] using γ.property
  have hcompare := ProductDisintegration.quotient_restrict_of_partial_domain
    R.adelicHaar R.domain R.domain_measurable R.domain_fundamental
    (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) hq hqi
    (P.projection U ⁻¹' C F ζ hζ hF U A i) hT
    (m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i)) hSm hSsub hS
  rw [R.quotient_normalization] at hcompare
  rw [hcompare]
  obtain ⟨e, he⟩ := actual_product_splitting F ζ hζ
  let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := e.toHomeomorph.secondCountableTopology
  let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F) :=
    (isEmbedding_prodMkLeft (1 : KPFiniteCuspAtlas.FiniteCover F ζ hζ)).secondCountableTopology
  let : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isEmbedding_prodMkRight (1 : KPSmoothActualFlowData.GInfinity F)).secondCountableTopology
  let : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  let : BorelSpace (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := inferInstance
  let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  let : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    e.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F) :=
    (isOpenQuotientMap_fst (Y := KPFiniteCuspAtlas.FiniteCover F ζ hζ)).locallyCompactSpace
  let : LocallyCompactSpace (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isOpenQuotientMap_snd (X := KPSmoothActualFlowData.GInfinity F)).locallyCompactSpace
  let : SFinite ν := inferInstance
  have hem : MeasurableEmbedding (m F ζ hζ) := by
    have heq : m F ζ hζ = e := by
      funext p
      exact (he p.1 p.2).symm
    rw [heq]
    exact e.toHomeomorph.measurableEmbedding
  have hrestrict : R.adelicHaar.restrict (m F ζ hζ '' (D ×ˢ B F ζ hζ hF U A i)) =
      Measure.map (m F ζ hζ)
        ((R.archHaar.restrict D).prod (ν.restrict (B F ζ hζ hF U A i))) := by
    rw [← hproduct, hem.restrict_map, hem.injective.preimage_image, Measure.prod_restrict]
  rw [hrestrict, Measure.map_map hq hem.measurable]

private theorem actual_component_pinned_full_K
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : KPMsFixedHaar.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaar.SphericalTransport F ζ hζ)
    (i : Fin A.componentCount) :
    ∃ (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
      (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
        (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F))) (c : ℝ≥0),
      ν.IsHaarMeasure ∧ 0 < c ∧
      (∀ g, (e g).1 = KPMsFixedHaarDisintegration.archBasepoint F g) ∧
      (∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
        (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
          (k : G (KPCuspLogShape.dimension F))) j) ∧
      R.quotientHaar.restrict (P.projection U ⁻¹' C F ζ hζ hF U A i) =
        (c : ℝ≥0∞) • Measure.map
          (fun p : (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)) ×
              KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
            KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
              (m F ζ hζ (e.symm p.1,p.2)))
          ((((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict
              (A.cuspAtlas i).fundamentalDomain).prod
              (stabilizerHaar (KPCuspLogShape.dimension F))).prod
            (ν.restrict (B F ζ hζ hF U A i))) := by
  obtain ⟨ν,hν,hproduct,hBm,hBpositive,hBfinite,hdis⟩ :=
    actual_component_pinned_domain hF U A R P i
  obtain ⟨e,c,hc,heBase,heFiber,heMap⟩ := original_recipe_full_K R
  let := hν
  let := R.arch_isHaar
  let := R.adelic_isHaar
  let : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  let : BorelSpace (K (KPCuspLogShape.dimension F)) := stabilizerBorelSpace _
  let : IsFiniteMeasureOnCompacts (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) :=
    (hyperbolic_volume_properties (KPCuspLogShape.dimension F)).1
  let M := ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict
    (A.cuspAtlas i).fundamentalDomain).prod (stabilizerHaar (KPCuspLogShape.dimension F))
  let D := KPMsFixedHaarDisintegration.archBasepoint F ⁻¹'
    (A.cuspAtlas i).fundamentalDomain
  have hpre : D = e ⁻¹' ((A.cuspAtlas i).fundamentalDomain ×ˢ Set.univ) := by
    ext g
    simp only [D, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, heBase]
  have hr : Measure.map e (R.archHaar.restrict D) = (c : ℝ≥0∞) • M := by
    rw [hpre, ← Measure.restrict_map e.measurable
      ((A.cuspAtlas i).measurable_fundamentalDomain.prod MeasurableSet.univ), heMap,
      Measure.restrict_smul, ← Measure.restrict_prod_eq_prod_univ]
  have hri : R.archHaar.restrict D = (c : ℝ≥0∞) • Measure.map e.symm M := by
    have ht := congrArg (Measure.map e.symm) hr
    rw [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_smul _ e.symm.measurable.aemeasurable] at ht
    simpa only [Function.comp_def, e.symm_apply_apply, Measure.map_id'] using ht
  have hms : Measurable (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ ∘ m F ζ hζ) := by
    let := ActualQuotient.actual_cover_secondCountable F ζ hζ
    obtain ⟨ep,hep⟩ := actual_product_splitting F ζ hζ
    let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F ×
        KPFiniteCuspAtlas.FiniteCover F ζ hζ) := ep.toHomeomorph.secondCountableTopology
    let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F) :=
      (isEmbedding_prodMkLeft (1 : KPFiniteCuspAtlas.FiniteCover F ζ hζ)).secondCountableTopology
    let : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
      (isEmbedding_prodMkRight (1 : KPSmoothActualFlowData.GInfinity F)).secondCountableTopology
    let : BorelSpace (KPSmoothActualFlowData.GInfinity F ×
        KPFiniteCuspAtlas.FiniteCover F ζ hζ) := inferInstance
    let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
    exact (continuous_quotient_mk'.comp
      (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
        continuous_fst).mul (continuous_subtype_val.comp continuous_snd))).measurable
  have hνsf : SFinite ν := by
    obtain ⟨ep,hep⟩ := actual_product_splitting F ζ hζ
    let : SecondCountableTopology (KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ) :=
      ActualQuotient.actual_cover_secondCountable F ζ hζ
    let : LocallyCompactSpace (KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ) :=
      (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
    let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F ×
        KPFiniteCuspAtlas.FiniteCover F ζ hζ) := ep.toHomeomorph.secondCountableTopology
    let : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
      (isEmbedding_prodMkRight (1 : KPSmoothActualFlowData.GInfinity F)).secondCountableTopology
    let : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F ×
        KPFiniteCuspAtlas.FiniteCover F ζ hζ) := ep.toHomeomorph.isClosedEmbedding.locallyCompactSpace
    let : LocallyCompactSpace (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
      (isOpenQuotientMap_snd (X := KPSmoothActualFlowData.GInfinity F)).locallyCompactSpace
    infer_instance
  let := hνsf
  refine ⟨ν,e,c,hν,hc,heBase,heFiber,?_⟩
  rw [hdis, hri, Measure.prod_smul_left,
    Measure.map_smul _ hms.aemeasurable]
  congr 1
  have hp := Measure.map_prod_map M (ν.restrict (B F ζ hζ hF U A i))
    e.symm.measurable measurable_id
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map hms (e.symm.measurable.prodMap measurable_id)]
  rfl

private theorem actual_component_fiber_projection
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : KPMsFixedHaar.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (P : KPMsFixedHaar.SphericalTransport F ζ hζ) (i : Fin A.componentCount)
    (a : KPSmoothActualFlowData.GInfinity F)
    (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ) (hb : b ∈ B F ζ hζ hF U A i) :
    P.projection U (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (m F ζ hζ (a,b))) =
      KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)
        (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i)
          (KPMsFixedHaarDisintegration.archBasepoint F a)) := by
  obtain ⟨ε,u,rfl⟩ := hb
  simp only [m,P.formula]
  change Quotient.mk _ (KPMsFixedHaarDisintegration.archBasepoint F a,
    KPCuspGenuineMonodromy.central F ζ hζ ε * A.representative i * u) =
    Quotient.mk _ (KPMsFixedHaarDisintegration.archBasepoint F a,A.representative i)
  apply Eq.symm
  apply Quotient.sound
  exact ⟨1,ε,u,by simp,by simp⟩

private theorem actual_component_test_average
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : KPMsFixedHaar.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaar.SphericalTransport F ζ hζ)
    (i : Fin A.componentCount) :
    ∃ (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
      (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
        (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F))) (c : ℝ≥0),
      ν.IsHaarMeasure ∧ SFinite ν ∧ 0 < c ∧
      (∀ g, (e g).1 = KPMsFixedHaarDisintegration.archBasepoint F g) ∧
      (∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
        (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
          (k : G (KPCuspLogShape.dimension F))) j) ∧
      ∀ (φ : KPSmoothLocalQuotientCharts.X F ζ hζ → ℝ≥0∞), Measurable φ →
      ∃ ψ : KPCuspSiegel.OrbitQuotient F (Gi F ζ hζ hF U A i) → ℝ≥0∞,
        Measurable ψ ∧
        (∀ x, ψ (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) x) =
          ∫⁻ p : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
            φ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
              (m F ζ hζ (e.symm (x,p.1),p.2)))
            ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
              (ν.restrict (B F ζ hζ hF U A i))) ∧
        (∫⁻ y, φ y ∂ R.quotientHaar.restrict (P.projection U ⁻¹' C F ζ hζ hF U A i)) =
          (c : ℝ≥0∞) * ∫⁻ z, ψ z ∂KPFiniteCuspAtlas.quotientVolume F
            (Gi F ζ hζ hF U A i) (A.cuspAtlas i).fundamentalDomain := by
  obtain ⟨ν,e,c,hν,hc,heBase,heFiber,hdis⟩ := actual_component_pinned_full_K hF U A R P i
  let := hν
  let : BorelSpace (K (KPCuspLogShape.dimension F)) := stabilizerBorelSpace _
  let : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  let := ActualQuotient.actual_cover_secondCountable F ζ hζ
  obtain ⟨ep,hep⟩ := actual_product_splitting F ζ hζ
  let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := ep.toHomeomorph.secondCountableTopology
  let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F) :=
    (isEmbedding_prodMkLeft (1 : KPFiniteCuspAtlas.FiniteCover F ζ hζ)).secondCountableTopology
  let : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isEmbedding_prodMkRight (1 : KPSmoothActualFlowData.GInfinity F)).secondCountableTopology
  let : BorelSpace (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := inferInstance
  have hνsf : SFinite ν := by
    let : LocallyCompactSpace (KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ) :=
      (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
    let : LocallyCompactSpace (KPSmoothActualFlowData.GInfinity F ×
        KPFiniteCuspAtlas.FiniteCover F ζ hζ) := ep.toHomeomorph.isClosedEmbedding.locallyCompactSpace
    let : LocallyCompactSpace (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
      (isOpenQuotientMap_snd (X := KPSmoothActualFlowData.GInfinity F)).locallyCompactSpace
    infer_instance
  let := hνsf
  let : IsFiniteMeasureOnCompacts (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) :=
    (hyperbolic_volume_properties (KPCuspLogShape.dimension F)).1
  refine ⟨ν,e,c,hν,hνsf,hc,heBase,heFiber,?_⟩
  intro φ hφ
  let T := K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ
  let μT := (stabilizerHaar (KPCuspLogShape.dimension F)).prod
    (ν.restrict (B F ζ hζ hF U A i))
  let f : X (KPCuspLogShape.dimension F) × T → ℝ≥0∞ := fun p =>
    φ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (m F ζ hζ (e.symm (p.1,p.2.1),p.2.2)))
  have hfm : Measurable f := by
    apply hφ.comp
    exact (continuous_quotient_mk'.comp
      (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
        (e.symm.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).measurable
  let avg : X (KPCuspLogShape.dimension F) → ℝ≥0∞ := fun x => ∫⁻ p, f (x,p) ∂μT
  have hAvg : Measurable avg := hfm.lintegral_prod_right'
  have hAvgInv : ∀ (γ : Gi F ζ hζ hF U A i) x, avg (γ • x) = avg x := by
    intro γ x
    exact actual_compact_finite_test_covariance hF U A i e heBase heFiber ν φ hφ γ x
  let ψ : KPCuspSiegel.OrbitQuotient F (Gi F ζ hζ hF U A i) → ℝ≥0∞ :=
    Quotient.lift avg (by
      intro x y h
      obtain ⟨γ,hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      simpa only [← hγ] using hAvgInv γ y)
  have hψ : Measurable ψ := measurable_from_quotient.mpr hAvg
  refine ⟨ψ,hψ,fun x => rfl,?_⟩
  rw [hdis,lintegral_smul_measure]
  congr 1
  have hq : Measurable (fun p : (X (KPCuspLogShape.dimension F) ×
      K (KPCuspLogShape.dimension F)) × KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (m F ζ hζ (e.symm p.1,p.2))) := by
    exact (continuous_quotient_mk'.comp
      (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
        (e.symm.continuous.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd))).measurable
  rw [lintegral_map hφ hq]
  let μX := (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict
    (A.cuspAtlas i).fundamentalDomain
  have hAssoc := measurePreserving_prodAssoc μX
    (stabilizerHaar (KPCuspLogShape.dimension F)) (ν.restrict (B F ζ hζ hF U A i))
  have hh := hAssoc.lintegral_comp hfm
  change (∫⁻ p, f (MeasurableEquiv.prodAssoc p)
    ∂(μX.prod (stabilizerHaar (KPCuspLogShape.dimension F))).prod
      (ν.restrict (B F ζ hζ hF U A i))) = _
  rw [hh,lintegral_prod f hfm.aemeasurable]
  rw [KPFiniteCuspAtlas.quotientVolume]
  have hproj : Measurable (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i)) :=
    measurable_quotient_mk''
  rw [lintegral_map hψ hproj]
  rfl

open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming actual_finiteOrbit_positive_finite → actual_finiteOrbit_positive_finite

private theorem actual_component_localized_joint_tests
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : KPMsFixedHaar.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaar.SphericalTransport F ζ hζ)
    (i : Fin A.componentCount) :
    ∃ (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
      (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
        (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F))) (c : ℝ≥0),
      ν.IsHaarMeasure ∧ SFinite ν ∧ 0 < c ∧
      (∀ g, (e g).1 = KPMsFixedHaarDisintegration.archBasepoint F g) ∧
      (∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
        (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
          (k : G (KPCuspLogShape.dimension F))) j) ∧
      ∀ (φ : KPSmoothLocalQuotientCharts.X F ζ hζ → ℝ≥0∞), Measurable φ →
      ∃ ψ : KPCuspSiegel.OrbitQuotient F (Gi F ζ hζ hF U A i) → ℝ≥0∞,
        Measurable ψ ∧
        (∀ x, ψ (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) x) =
          ∫⁻ p : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
            φ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
              (m F ζ hζ (e.symm (x,p.1),p.2)))
            ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
              (ν.restrict (B F ζ hζ hF U A i))) ∧
        ∀ V : Set (KPMsFixedHaar.Spherical F ζ hζ U), MeasurableSet V →
          (∫⁻ y in P.projection U ⁻¹' V, φ y
            ∂ R.quotientHaar.restrict (P.projection U ⁻¹' C F ζ hζ hF U A i)) =
          (c : ℝ≥0∞) * ∫⁻ z in
            KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) ⁻¹' V,
            ψ z ∂KPFiniteCuspAtlas.quotientVolume F (Gi F ζ hζ hF U A i)
              (A.cuspAtlas i).fundamentalDomain := by
  obtain ⟨ν,e,c,hν,hνsf,hc,heBase,heFiber,havg⟩ := actual_component_test_average hF U A R P i
  let := hν
  let := hνsf
  let : BorelSpace (K (KPCuspLogShape.dimension F)) := stabilizerBorelSpace _
  refine ⟨ν,e,c,hν,hνsf,hc,heBase,heFiber,?_⟩
  intro φ hφ
  obtain ⟨ψ,hψ,hψfun,hψint⟩ := havg φ hφ
  refine ⟨ψ,hψ,hψfun,?_⟩
  intro V hV
  let comp := KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)
  have hcomp : Measurable comp := by
    have he : comp = A.components ∘ Sigma.mk i := by
      funext x
      exact (A.components_formula i x).symm
    rw [he]
    exact (A.components.continuous.comp continuous_sigmaMk).measurable
  have hVpre := hV.preimage hcomp
  have hVP := hV.preimage (P.continuous U).measurable
  obtain ⟨ψ',hψ',hψ'fun,hψ'int⟩ := havg ((P.projection U ⁻¹' V).indicator φ)
    (hφ.indicator hVP)
  have hBm : MeasurableSet (B F ζ hζ hF U A i) :=
    (actual_finiteOrbit_positive_finite F ζ hζ U (A.representative i) ν).1
  have hbAE : ∀ᵐ p : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ
      ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod (ν.restrict (B F ζ hζ hF U A i)),
      p.2 ∈ B F ζ hζ hF U A i := by
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hBm)
  have heBase' : ∀ x k, KPMsFixedHaarDisintegration.archBasepoint F (e.symm (x,k)) = x := by
    intro x k
    rw [← heBase,e.apply_symm_apply]
  have hψeq : ψ' = (comp ⁻¹' V).indicator ψ := by
    funext z
    induction z using Quotient.inductionOn with
    | h x =>
      change ψ' (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) x) =
        (comp ⁻¹' V).indicator ψ (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) x)
      rw [hψ'fun]
      by_cases hx : comp (KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) x) ∈ V
      · rw [Set.indicator_of_mem (show KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) x ∈ comp ⁻¹' V from hx),hψfun]
        apply lintegral_congr_ae
        filter_upwards [hbAE] with p hp
        have hh := actual_component_fiber_projection hF U A P i (e.symm (x,p.1)) p.2 hp
        rw [heBase'] at hh
        exact Set.indicator_of_mem (by change P.projection U _ ∈ V; rwa [hh]) φ
      · rw [Set.indicator_of_notMem (show KPCuspSiegel.projection F (Gi F ζ hζ hF U A i) x ∉ comp ⁻¹' V from hx)]
        have hh : (∫⁻ p : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
            (P.projection U ⁻¹' V).indicator φ
              (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (m F ζ hζ (e.symm (x,p.1),p.2)))
            ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
              (ν.restrict (B F ζ hζ hF U A i))) = ∫⁻ p : K (KPCuspLogShape.dimension F) ×
                KPFiniteCuspAtlas.FiniteCover F ζ hζ, 0
                  ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
                    (ν.restrict (B F ζ hζ hF U A i)) := by
          apply lintegral_congr_ae
          filter_upwards [hbAE] with p hp
          have hh := actual_component_fiber_projection hF U A P i (e.symm (x,p.1)) p.2 hp
          rw [heBase'] at hh
          exact Set.indicator_of_notMem (by change P.projection U _ ∉ V; rwa [hh]) φ
        exact hh.trans lintegral_zero
  rw [← lintegral_indicator hVP]
  rw [hψ'int,hψeq,lintegral_indicator hVpre]

 theorem actual_high_cusp_joint_coarea
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : KPMsFixedHaar.Level F ζ hζ)
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaar.SphericalTransport F ζ hζ)
    (i : Fin A.componentCount) :
    ∃ (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
      (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
        (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F))) (c : ℝ≥0),
      ν.IsHaarMeasure ∧ SFinite ν ∧ 0 < c ∧
      (∀ g, (e g).1 = KPMsFixedHaarDisintegration.archBasepoint F g) ∧
      (∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
        (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
          (k : G (KPCuspLogShape.dimension F))) j) ∧
      ∀ (a : Fin (A.cuspAtlas i).cuspCount) (T : ℝ), A.threshold ≤ T →
      ∀ (φ : KPSmoothLocalQuotientCharts.X F ζ hζ → ℝ≥0∞), Measurable φ →
        (∫⁻ y in P.projection U ⁻¹'
          (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i) ''
            KPFiniteCuspAtlas.endSet F (Gi F ζ hζ hF U A i)
              ((A.cuspAtlas i).representative a) T), φ y ∂ R.quotientHaar) =
        (c : ℝ≥0∞) * ∫⁻ p : KPCuspCharts.Coordinates F,
          ∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
            φ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
              (m F ζ hζ (e.symm
                (((A.cuspAtlas i).representative a) • KPCuspCharts.toArch F p,z.1),z.2)))
          ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
            (ν.restrict (B F ζ hζ hF U A i))
        ∂((((volume.prod ((A.cuspAtlas i).geometry a).shapeMeasure).prod
          (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))).restrict
            {p : KPCuspCharts.Coordinates F | p.1 ∈ ((A.cuspAtlas i).geometry a).fundamentalDomain}).restrict
              {p : KPCuspCharts.Coordinates F | T < p.2}) := by
  obtain ⟨ν,e,c,hν,hνsf,hc,heBase,heFiber,hloc⟩ :=
    actual_component_localized_joint_tests hF U A R P i
  refine ⟨ν,e,c,hν,hνsf,hc,heBase,heFiber,?_⟩
  intro a T hT φ hφ
  obtain ⟨ψ,hψ,hψfun,hψloc⟩ := hloc φ hφ
  let comp := KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative i)
  let E := KPFiniteCuspAtlas.endSet F (Gi F ζ hζ hF U A i)
    ((A.cuspAtlas i).representative a) T
  have hcFun : comp = A.components ∘ Sigma.mk i := by
    funext x
    exact (A.components_formula i x).symm
  have hcomp : Continuous comp := by
    rw [hcFun]
    exact A.components.continuous.comp continuous_sigmaMk
  have hcompOpen : IsOpenMap comp := by
    rw [hcFun]
    exact A.components.isOpenMap.comp isOpenMap_sigmaMk
  have hcompInj : Function.Injective comp := by
    rw [hcFun]
    exact A.components.injective.comp (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  have hEm : MeasurableSet (comp '' E) :=
    (hcompOpen _ (KPFiniteAdelicCuspEnds.component_open_end F _ _ T)).measurableSet
  have hEsub : P.projection U ⁻¹' (comp '' E) ⊆ P.projection U ⁻¹' C F ζ hζ hF U A i := by
    rintro y ⟨x,hx,he⟩
    exact ⟨x,he⟩
  have heRestrict : (R.quotientHaar.restrict (P.projection U ⁻¹' C F ζ hζ hF U A i)).restrict
      (P.projection U ⁻¹' (comp '' E)) = R.quotientHaar.restrict (P.projection U ⁻¹' (comp '' E)) := by
    rw [Measure.restrict_restrict (hEm.preimage (P.continuous U).measurable),
      Set.inter_eq_left.mpr hEsub]
  have hh := hψloc (comp '' E) hEm
  rw [heRestrict,Set.preimage_image_eq E hcompInj] at hh
  rw [hh]
  congr 1
  have heEnd := KPMsFixedHaar.RadialIntegrationSteps.end_coordinate_lintegral
    A (⟨i,a⟩ : KPMsFixedHaar.CuspIndex A) T hT ψ hψ
  rw [heEnd]
  apply lintegral_congr
  intro p
  exact hψfun _

open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming framedFullAngular_upper_transition → framedFullAngular_upper_transition
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming framedFullAngular → framedFullAngular
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming framedNormOne → framedNormOne
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming framedRadius → framedRadius
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming rational_upper_literal_factorization → rational_upper_literal_factorization

section ActualLift
open KPMsClearedTruncationL2
open KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent
open KPMsResidualTailRestoration.SharpConstantTerm

end ActualLift

open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming toRawTransport → toRawTransport

end DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspMeasures.RadialCoareaDensity
section







noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory

namespace DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure.LocalCuspFactorization

open KPCompactStabilizerHaarSources KPActualComponentHaarSources KPMsClearedTruncationL2
attribute [local instance] KPCompactStabilizerHaarSources.groupMeasurableSpace
  KPCompactStabilizerHaarSources.groupBorelSpace

open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure renaming actual_rational_Iwasawa_fiber → actual_rational_Iwasawa_fiber
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming framedFullAngular → framedFullAngular
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming framedFullAngular_continuous → framedFullAngular_continuous
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming framedRadius → framedRadius
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming framedNormOne → framedNormOne
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming framedFullAngular_upper_transition → framedFullAngular_upper_transition
open KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent
open KPMsResidualTailRestoration.SharpConstantTerm
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming placeEquiv → placeEquiv
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming archEquiv → archEquiv
open _root_.DedekindZetaZeroFree.KPContFlatArchProjectionNorm renaming archDiagonalLift_eq_insertion → archDiagonalLift_eq_insertion
open _root_.DedekindZetaZeroFree.KPContFlatArchProjectionNorm renaming N_eq_insertion → N_eq_insertion
open _root_.DedekindZetaZeroFree.KPContFlatArchProjectionNorm renaming adeleOfArch → adeleOfArch

private theorem sqrt_exp_double (q : ℝ) :
    Real.sqrt (Real.exp (2*q)) = Real.exp q := by
  rw [show 2*q = q+q by ring, Real.exp_add, ← pow_two,
    Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos q)]

 def radialSlotLog (w : NumberField.InfinitePlace F) (t : ℝ) :
    NumberField.InfinitePlace F → ℝ := fun v =>
  if v = w then (KPCuspLogShape.dimension F : ℝ)*t else 0

private theorem radialSection_exponential_insertion
    (w : NumberField.InfinitePlace F) (t : ℝ) :
    KPMsFixedHaarDisintegration.radialSection F ζ hζ w
      ⟨Real.exp (2*(KPCuspLogShape.dimension F : ℝ)*t),Real.exp_pos _⟩ =
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun v => Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ
        (Units.mk0 (Real.exp (radialSlotLog w t v) : ℂ)
          (by exact_mod_cast Real.exp_ne_zero _)) 1)) := by
  unfold KPMsFixedHaarDisintegration.radialSection
  have h : KPMsFixedHaarDisintegration.positiveSlots F w
      ⟨Real.exp (2*(KPCuspLogShape.dimension F : ℝ)*t),Real.exp_pos _⟩ =
      fun v => ((Units.mk0 (Real.exp (radialSlotLog w t v) : ℂ)
        (by exact_mod_cast Real.exp_ne_zero _)) : ℂ) := by
    funext v
    by_cases hv : v = w
    · subst v
      simp only [KPMsFixedHaarDisintegration.positiveSlots, if_pos rfl, radialSlotLog]
      rw [show 2*(KPCuspLogShape.dimension F : ℝ)*t =
        2*((KPCuspLogShape.dimension F : ℝ)*t) by ring, sqrt_exp_double]
      rfl
    · simp [KPMsFixedHaarDisintegration.positiveSlots, radialSlotLog, hv]
  rw [h]
  exact archDiagonalLift_eq_insertion F ζ hζ _

private theorem section_diagonal_inverse (q : ℝ) (z : ℂ) (t : ℝ) :
    (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ
      (Units.mk0 (Real.exp q : ℂ) (by exact_mod_cast Real.exp_ne_zero q)) 1))⁻¹ *
        KPArithmeticAction.hyperbolicProjectiveSection (z,t) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n ℂ ((Real.exp (-q) : ℂ) * z)) *
        KPArithmeticAction.hyperbolicProjectiveSection (0,t-q) := by
  unfold KPArithmeticAction.hyperbolicProjectiveSection
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [show (KubotaRankTwo.d ℂ
    (Units.mk0 (Real.exp q : ℂ) (by exact_mod_cast Real.exp_ne_zero q)) 1)⁻¹ =
    KubotaRankTwo.d ℂ
      (Units.mk0 (Real.exp (-q) : ℂ) (by exact_mod_cast Real.exp_ne_zero (-q))) 1 from ?_]
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPArithmeticAction.hyperbolicGLSection, KPArch.height, KubotaRankTwo.n,
        KubotaRankTwo.d, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_sub,
        Real.exp_neg, Complex.ofReal_mul, Complex.ofReal_inv, mul_comm, div_eq_mul_inv]
  · apply inv_eq_of_mul_eq_one_left
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.d, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_neg,
        Complex.ofReal_inv, Real.exp_ne_zero]

 def radialShapeCorrection (w : NumberField.InfinitePlace F) (t : ℝ) :
    KPCuspCharts.Shape F :=
  ⟨fun i => t - radialSlotLog w t (KPCusp.complexPlace F i), by
    change ∑ i, (t - radialSlotLog w t (KPCusp.complexPlace F i)) = 0
    simp only [radialSlotLog, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hi : ∀ i, KPCusp.complexPlace F i = w ↔ i = placeEquiv F ζ hζ w := by
      intro i
      exact (placeEquiv F ζ hζ).symm_apply_eq
    simp only [hi]
    simp⟩

 theorem radial_inverse_section_source
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heFiber : ∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
      (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
        (k : G (KPCuspLogShape.dimension F))) j)
    (w : NumberField.InfinitePlace F) (p : KPCuspCharts.Cross F) (t : ℝ)
    (k : K (KPCuspLogShape.dimension F)) :
    (KPMsFixedHaarDisintegration.radialSection F ζ hζ w
      ⟨Real.exp (2*(KPCuspLogShape.dimension F : ℝ)*t),Real.exp_pos _⟩)⁻¹ *
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (e.symm (KPCuspCharts.toArch F (p,t),k)) =
    KPGlobalTorusFunctionData.N F ζ hζ
      (adeleOfArch F ζ hζ (fun v =>
        (Real.exp (-radialSlotLog w t v) : ℂ) * p.1 (placeEquiv F ζ hζ v))) *
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (e.symm (KPCuspCharts.toArch F ((0,p.2 + radialShapeCorrection (ζ := ζ) (hζ := hζ) w t),0),k)) := by
  rw [radialSection_exponential_insertion, N_eq_insertion]
  have hinv := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
  let ins : KPSmoothActualFlowData.GInfinity F →* KPMsRationalCompactCrossPairing.G F ζ hζ :=
    { toFun := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ,
      map_one' := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1,
      map_mul' := hinv }
  change (ins _)⁻¹ * ins _ = ins _ * ins _
  rw [← map_inv, ← map_mul, ← map_mul]
  apply congrArg ins
  funext v
  obtain ⟨i,rfl⟩ := (placeEquiv F ζ hζ).symm.surjective v
  change _ * (e.symm (KPCuspCharts.toArch F (p,t),k)) (KPCusp.complexPlace F i) =
    _ * (e.symm (KPCuspCharts.toArch F ((0,p.2 + radialShapeCorrection (ζ := ζ) (hζ := hζ) w t),0),k))
      (KPCusp.complexPlace F i)
  rw [heFiber,heFiber]
  change _ * (KPArithmeticAction.hyperbolicProjectiveSection (p.1 i,t+p.2.val i) * _) = _
  simp only [Pi.inv_apply]
  rw [← mul_assoc, section_diagonal_inverse]
  simp only [Pi.mul_apply, KPCuspCharts.toArch, radialShapeCorrection,
    AddSubgroup.coe_add, Pi.add_apply, Pi.zero_apply, Equiv.apply_symm_apply]
  change (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n ℂ
    ((Real.exp (-radialSlotLog w t (KPCusp.complexPlace F i)) : ℂ) * p.1 i)) *
      KPArithmeticAction.hyperbolicProjectiveSection
        (0,t+p.2.val i-radialSlotLog w t (KPCusp.complexPlace F i))) * (k : G _) i =
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n ℂ
      ((Real.exp (-radialSlotLog w t (KPCusp.complexPlace F i)) : ℂ) * p.1 i)) *
        (KPArithmeticAction.hyperbolicProjectiveSection
          (0,0+(p.2.val i+(t-radialSlotLog w t (KPCusp.complexPlace F i)))) * (k : G _) i)
  have hi : (placeEquiv F ζ hζ) (KPCusp.complexPlace F i) = i :=
    (placeEquiv F ζ hζ).right_inv i
  have ht : t + p.2.val i - radialSlotLog w t (KPCusp.complexPlace F i) =
      0 + (p.2.val i + (t - radialSlotLog w t (KPCusp.complexPlace F i))) := by ring
  rw [ht]
  exact mul_assoc _ _ _

open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming rationalArch → rationalArch
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming rationalArch_equivariant → rationalArch_equivariant

 theorem source_frame_factorization
    (σ : KPCuspArithmetic.PGL2 F)
    (a : KPSmoothActualFlowData.GInfinity F)
    (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    (rationalLift F ζ hζ σ)⁻¹ * m F ζ hζ (rationalArch F ζ hζ σ * a,b) =
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
      ((rationalLift F ζ hζ σ)⁻¹ *
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (rationalArch F ζ hζ σ) * b.val) := by
  let ins := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
  let r := rationalLift F ζ hζ σ
  let s := rationalArch F ζ hζ σ
  have hs : KPSmoothLocalQuotientCharts.archProjection F ζ hζ r = s := by
    change (KPSmoothLocalQuotientCharts.archProjection F ζ hζ) (rationalLift F ζ hζ σ) =
      (KPSmoothLocalQuotientCharts.archProjection F ζ hζ)
        (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ (rationalEquiv F σ))
    congr 1
    induction σ using Matrix.ProjGenLinGroup.induction_on with
    | mk M => rw [rationalLift_mk]; rfl
  have hin : KPSmoothLocalQuotientCharts.archProjection F ζ hζ (r⁻¹ * ins s) = 1 := by
    rw [map_mul,map_inv,hs]
    change s⁻¹ * (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ)
      (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ s) = 1
    rw [PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion,inv_mul_cancel]
  have hfin := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.complex_kernel_mem
    F ζ hζ hin
  have hc := KPMsResidualTailRestoration.SharpConstantTerm.FiberStability.insertion_commutes_cover
    F ζ hζ a ⟨r⁻¹*ins s,hfin⟩
  change r⁻¹ * (ins (s*a) * b.val) = ins a * (r⁻¹*ins s*b.val)
  change r⁻¹ * (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (s*a) * b.val) = _
  rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  have hc' : (r⁻¹*ins s)*ins a = ins a*(r⁻¹*ins s) := hc.eq.symm
  calc
    _ = ((r⁻¹*ins s)*ins a)*b.val := by dsimp only [ins]; group
    _ = _ := by rw [hc']; group

open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tilingLift → tilingLift

open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure renaming actual_rational_finite_fiber → actual_rational_finite_fiber

 theorem full_fiber_test_covariance
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (V : KPMsFixedHaar.Level F ζ hζ)
    (At : KPFiniteCuspAtlas.Atlas F ζ hζ hF V) (i : Fin At.componentCount)
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ a, (e a).1 = KPMsFixedHaarDisintegration.archBasepoint F a)
    (heFiber : ∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
      (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
        (k : G (KPCuspLogShape.dimension F))) j)
    (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) [ν.IsHaarMeasure] [SFinite ν]
    (Ψ : KPMsRationalCompactCrossPairing.G F ζ hζ → ℝ≥0∞) (hΨ : Measurable Ψ)
    (γ : Gi F ζ hζ hF V At i)
    (hγ : ∀ g, Ψ (tilingLift F ζ hζ γ.val * g) = Ψ g)
    (x : X (KPCuspLogShape.dimension F)) :
    (∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      Ψ (m F ζ hζ (e.symm (γ • x,z.1),z.2))
      ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
        (ν.restrict (B F ζ hζ hF V At i))) =
    ∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      Ψ (m F ζ hζ (e.symm (x,z.1),z.2))
      ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
        (ν.restrict (B F ζ hζ hF V At i)) := by
  let d := KPCuspLogShape.dimension F
  let : BorelSpace (K d) := stabilizerBorelSpace d
  let : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  let := ActualQuotient.actual_cover_secondCountable F ζ hζ
  obtain ⟨ep,hep⟩ := actual_product_splitting F ζ hζ
  let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F ×
    KPFiniteCuspAtlas.FiniteCover F ζ hζ) := ep.toHomeomorph.secondCountableTopology
  let : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F) :=
    (isEmbedding_prodMkLeft (1 : KPFiniteCuspAtlas.FiniteCover F ζ hζ)).secondCountableTopology
  let : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isEmbedding_prodMkRight (1 : KPSmoothActualFlowData.GInfinity F)).secondCountableTopology
  obtain ⟨κ,hκ,htrans,hκMP⟩ := actual_rational_Iwasawa_fiber (ζ := ζ) (hζ := hζ) e heBase heFiber γ.val
  obtain ⟨b,hb,hbB,hbMP⟩ := actual_rational_finite_fiber hF V At i γ ν
  let f : K d × KPFiniteCuspAtlas.FiniteCover F ζ hζ → ℝ≥0∞ := fun z =>
    Ψ (m F ζ hζ (e.symm (γ • x,z.1),z.2))
  have hfm : Measurable f := by
    apply hΨ.comp
    exact (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
      (e.symm.continuous.comp (continuous_const.prodMk continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd)).measurable
  have htest : ∀ z : K d × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      f (κ x*z.1,b*z.2) = Ψ (m F ζ hζ (e.symm (x,z.1),z.2)) := by
    intro z
    dsimp only [f]
    have hx : e.symm (γ • x,κ x*z.1) = rationalArch F ζ hζ γ.val * e.symm (x,z.1) := htrans x z.1
    rw [hx,← hb,hγ]
  have hh := ((hκMP x).prod hbMP).lintegral_comp hfm
  change (∫⁻ z : K d × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
    f (κ x*z.1,b*z.2) ∂(stabilizerHaar d).prod (ν.restrict (B F ζ hζ hF V At i))) =
    ∫⁻ z, f z ∂(stabilizerHaar d).prod (ν.restrict (B F ζ hζ hF V At i)) at hh
  simp only [htest] at hh
  exact hh.symm

open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof renaming rational_upper_literal_factorization → rational_upper_literal_factorization

open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming actual_finiteOrbit_positive_finite → actual_finiteOrbit_positive_finite

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open KPCompactStabilizerHaarSources
attribute [local instance] KPCompactStabilizerHaarSources.groupMeasurableSpace
  KPCompactStabilizerHaarSources.groupBorelSpace
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure renaming actual_compact_finite_test_covariance → actual_compact_finite_test_covariance
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure renaming actual_high_cusp_joint_coarea → actual_high_cusp_joint_coarea

open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming toRawTransport → toRawTransport

open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming archEquiv → archEquiv
open _root_.DedekindZetaZeroFree.KPCompactStabilizerHaarSources renaming cocycle → cocycle
open _root_.DedekindZetaZeroFree.KPCompactStabilizerHaarSources renaming cocycle_continuous → cocycle_continuous

end DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure.LocalCuspFactorization

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShapes.FullFrameCoarea
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open scoped Classical NumberField Topology NNReal ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeWeightedShapeSource.NativeCoarea
open KPMsActualAngularSource KPCompactStabilizerHaarSources KPActualComponentHaarSources
attribute [local instance] KPCompactStabilizerHaarSources.groupMeasurableSpace
  KPCompactStabilizerHaarSources.groupBorelSpace
open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming toRawTransport → toRawTransport
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure renaming actual_high_cusp_joint_coarea → actual_high_cusp_joint_coarea

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
variable (S : KPMsAngularSourceRecipe.OffsetSourceRecipe F ζ hζ R P H)
variable (V : KPMsActualAngularSource.Level F ζ hζ)

theorem actual_full_cusp_coarea
    (j : KPMsFixedHaarDisintegration.CuspIndex
      (H.atlas (S.atlasLevel (KPShift81CoherentLevel.level F ζ hζ V)))) :
    ∃ (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
      (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
        (KPArch.Space (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
      (c : ℝ≥0),
      ν.IsHaarMeasure ∧ SFinite ν ∧ 0 < c ∧
      (∀ a, (e a).1 = KPMsFixedHaarDisintegration.archBasepoint F a) ∧
      (∀ x k i, (e.symm (x,k)) (KPCusp.complexPlace F i) =
        (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
          (k : G (KPCuspLogShape.dimension F))) i) ∧
      ∀ Y, KPMsFixedHaarDisintegration.AdmissibleCutoff
          (H.atlas (S.atlasLevel (KPShift81CoherentLevel.level F ζ hζ V))) Y →
      ∀ (φ : KPSmoothLocalQuotientCharts.X F ζ hζ → ℝ≥0∞), Measurable φ →
        (∫⁻ y in KPMsActualCuspSource.cuspEnd (H := H)
          (S.atlasLevel (KPShift81CoherentLevel.level F ζ hζ V)) j Y,
          φ y ∂ R.quotientHaar) =
        (c : ℝ≥0∞) * ∫⁻ p : KPCuspCharts.Coordinates F,
          ∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
            φ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
              (m F ζ hζ (e.symm
                ((((H.atlas (S.atlasLevel (KPShift81CoherentLevel.level F ζ hζ V))).cuspAtlas j.1).representative j.2) • KPCuspCharts.toArch F p,z.1),z.2)))
            ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
              (ν.restrict (B F ζ hζ H.totallyComplex
                (S.atlasLevel (KPShift81CoherentLevel.level F ζ hζ V))
                (H.atlas (S.atlasLevel (KPShift81CoherentLevel.level F ζ hζ V))) j.1))
          ∂((((volume.prod
            (((H.atlas (S.atlasLevel (KPShift81CoherentLevel.level F ζ hζ V))).cuspAtlas j.1).geometry j.2).shapeMeasure).prod
            (KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F))).restrict
              {p : KPCuspCharts.Coordinates F | p.1 ∈
                (((H.atlas (S.atlasLevel (KPShift81CoherentLevel.level F ζ hζ V))).cuspAtlas j.1).geometry j.2).fundamentalDomain}).restrict
                    {p : KPCuspCharts.Coordinates F |
                      KPMsFixedHaarDisintegration.logHeight (F := F) Y < p.2}) := by
  obtain ⟨ν,e,c,hν,hνsf,hc,heBase,heFiber,hcoarea⟩ := actual_high_cusp_joint_coarea
    H.totallyComplex (S.atlasLevel (KPShift81CoherentLevel.level F ζ hζ V))
    (H.atlas (S.atlasLevel (KPShift81CoherentLevel.level F ζ hζ V))) R
    (toRawTransport F ζ hζ P) j.1
  exact ⟨ν,e,c,hν,hνsf,hc,heBase,heFiber,fun Y hY φ hφ =>
    hcoarea j.2 (KPMsFixedHaarDisintegration.logHeight (F := F) Y) hY.2 φ hφ⟩

theorem actual_coarea_frame_radius
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (KPArch.Space (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ a, (e a).1 = KPMsFixedHaarDisintegration.archBasepoint F a)
    (σ : KPCuspArithmetic.PGL2 F) (p : KPCuspCharts.Cross F) (t : ℝ)
    (k : K (KPCuspLogShape.dimension F)) (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    (KPMsActualAngularSource.framedRadius F ζ hζ (KPMsAngularSourceRecipe.D F ζ hζ)
      (KPMsActualCuspSource.rationalLift F ζ hζ σ)
      (m F ζ hζ (e.symm (KPCuspSiegel.action F σ (KPCuspCharts.toArch F (p,t)),k),b))).val =
    (KPMsAngularSourceRecipe.finiteOffset F ζ hζ
      (KPMsActualCuspSource.rationalLift F ζ hζ σ) b.val).val *
        Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
  apply KPMsAngularSourceRecipe.actual_frame_norm_factorization
  rw [← heBase, e.apply_symm_apply]

end DedekindZetaZeroFree.KPMsNativeWeightedShapeSource.NativeCoarea

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.StationaryAngularSlices
section








noncomputable section
open scoped Classical NumberField Topology NNReal ENNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass
open KPMsActualAngularSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (S : NativeRecipe F ζ hζ R P)

namespace ShellCoefficientProof

theorem framedNormalization_radial_mul
    (D : Iwasawa F ζ hζ)
    (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (σ g : G F ζ hζ) (r : KPMsFixedHaarDisintegration.Radius) :
    framedNormalization F ζ hζ D B σ
      (σ * KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r * (σ⁻¹ * g)) =
      framedNormalization F ζ hζ D B σ g := by
  let t := KPGlobalTorusFunctionData.torusArchChart F ζ hζ
    (KPMsFixedHaarDisintegration.positiveSlots F B.slot r)
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have hd : (((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ)) = r.val := by
    change (((KPGlobalTorusFunctionData.ideleAbs F
      (KPGlobalTorusFunctionData.p F ζ hζ t) : ℝ≥0) : ℝ)) = r.val
    rw [B.lift_ratio, B.ell_norm]
  have hr : framedRadius F ζ hζ D σ
      (σ * KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r * (σ⁻¹ * g)) =
      ⟨r.val * (framedRadius F ζ hζ D σ g).val,
        mul_pos r.property (framedRadius F ζ hζ D σ g).property⟩ := by
    apply Subtype.ext
    change (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
      (σ⁻¹ * (σ * KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r * (σ⁻¹ * g))) : ℝ≥0) : ℝ)) = _
    have he : σ⁻¹ * (σ * KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r * (σ⁻¹ * g)) =
        t.val * (σ⁻¹ * g) := by
      change σ⁻¹ * (σ * t.val * (σ⁻¹ * g)) = t.val * (σ⁻¹ * g)
      group
    rw [he]
    have h := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul
      F ζ hζ D t 0 (σ⁻¹ * g)
    rw [hn, mul_one] at h
    rw [h]
    simp only [Units.val_mul, NNReal.coe_mul, hd]
    rfl
  unfold framedNormalization
  rw [hr, B.section_mul]
  group

theorem framedFullAngular_radial_upper_transition
    (D : Iwasawa F ζ hζ)
    (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (σ g h : G F ζ hζ) (r : KPMsFixedHaarDisintegration.Radius)
    (n : KPGlobalTorusFunctionData.Adeles F)
    (he : σ⁻¹ * h = KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r *
      KPGlobalTorusFunctionData.N F ζ hζ n * (σ⁻¹ * g)) :
    KPMsActualAngularDescentSource.framedFullAngular F ζ hζ D B σ h =
      KPMsActualAngularDescentSource.framedFullAngular F ζ hζ D B σ g := by
  let g' := σ * KPGlobalTorusFunctionData.N F ζ hζ n * (σ⁻¹ * g)
  have hh : h = σ * KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r * (σ⁻¹ * g') := by
    dsimp only [g']
    calc
      h = σ * (σ⁻¹ * h) := by group
      _ = _ := by rw [he]; group
  rw [hh]
  have hr : KPMsActualAngularDescentSource.framedFullAngular F ζ hζ D B σ
      (σ * KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r * (σ⁻¹ * g')) =
      KPMsActualAngularDescentSource.framedFullAngular F ζ hζ D B σ g' := by
    unfold KPMsActualAngularDescentSource.framedFullAngular
      KPMsActualAngularDescentSource.framedNormOne
    congr 2
    exact framedNormalization_radial_mul F ζ hζ D B σ g' r
  rw [hr]
  apply KPMsActualAngularDescentSource.framedFullAngular_upper_transition
    F ζ hζ D B σ g g' 1 n
  dsimp only [g']
  simp only [map_one, Subgroup.coe_one, one_mul]
  group

end ShellCoefficientProof

namespace FullTestProof
open KPMsActualAngularDescentSource KPMsActualCuspSource
open KPCompactStabilizerHaarSources KPActualComponentHaarSources
attribute [local instance] KPCompactStabilizerHaarSources.groupMeasurableSpace
  KPCompactStabilizerHaarSources.groupBorelSpace
variable {F ζ hζ}
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance (D : KPMsActualAngularSource.Iwasawa F ζ hζ) :
    BorelSpace (KPMsActualAngularSource.FullOmega F ζ hζ D) := ⟨rfl⟩
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming tilingLift → tilingLift
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming rationalArch → rationalArch
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure.LocalCuspFactorization renaming full_fiber_test_covariance → full_fiber_test_covariance

open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure renaming actual_rational_Iwasawa_fiber → actual_rational_Iwasawa_fiber
theorem full_fiber_parabolic_invariant
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (V : KPMsFixedHaar.Level F ζ hζ)
    (At : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (i : Fin At.componentCount)
    (a : Fin (At.cuspAtlas i).cuspCount)
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ b, (e b).1 = KPMsFixedHaarDisintegration.archBasepoint F b)
    (heFiber : ∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
      (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
        (k : G (KPCuspLogShape.dimension F))) j)
    (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) [ν.IsHaarMeasure] [SFinite ν]
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (B₀ : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (φ : KPMsActualAngularSource.FullOmega F ζ hζ D → ℝ≥0∞) (hφ : Measurable φ)
    (η : KPCuspArithmetic.conjugatedStabilizer F (Gi F ζ hζ hF V At i)
      ((At.cuspAtlas i).cusp a) ((At.cuspAtlas i).representative a))
    (p : KPCuspCharts.Cross F) (t : ℝ) :
    (∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      φ (framedFullAngular F ζ hζ D B₀
          (rationalLift F ζ hζ ((At.cuspAtlas i).representative a))
          (m F ζ hζ (e.symm (((At.cuspAtlas i).representative a) •
            KPCuspCharts.toArch F (((At.cuspAtlas i).geometry a).crossAction η p,t),z.1),z.2)))
      ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
        (ν.restrict (B F ζ hζ hF V At i))) =
    ∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      φ (framedFullAngular F ζ hζ D B₀
          (rationalLift F ζ hζ ((At.cuspAtlas i).representative a))
          (m F ζ hζ (e.symm (((At.cuspAtlas i).representative a) •
            KPCuspCharts.toArch F (p,t),z.1),z.2)))
      ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
        (ν.restrict (B F ζ hζ hF V At i)) := by
  let σ := (At.cuspAtlas i).representative a
  let Γ := Gi F ζ hζ hF V At i
  let γ : Γ := KPCuspGenuineMonodromy.cuspInclusion F Γ
    ((At.cuspAtlas i).cusp a) σ η
  have hγ : (γ : KPCuspArithmetic.PGL2 F) = σ*η*σ⁻¹ :=
    KPCuspGenuineMonodromy.cuspInclusion_formula F Γ _ σ η
  let Ψ : KPMsRationalCompactCrossPairing.G F ζ hζ → ℝ≥0∞ := fun g =>
    φ (framedFullAngular F ζ hζ D B₀ (rationalLift F ζ hζ σ) g)
  let : BorelSpace (KPMsActualAngularSource.FullOmega F ζ hζ D) := ⟨rfl⟩
  have hΨ : Measurable Ψ := hφ.comp
    (framedFullAngular_continuous F ζ hζ D B₀ (rationalLift F ζ hζ σ)).measurable
  have hconj : KPCuspArithmetic.IsUpperTriangular F (σ⁻¹*γ.val*σ) := by
    rw [hγ]
    have h : σ⁻¹ * (σ * η.val * σ⁻¹) * σ = η.val := by group
    rw [h]
    obtain ⟨M,hM,hupper⟩ := ((At.cuspAtlas i).parabolic a).upper η η.property
    exact ⟨M,hM,hupper⟩
  have hinv (g) : Ψ (tilingLift F ζ hζ γ.val*g) = Ψ g := by
    dsimp [Ψ]
    apply congrArg φ
    obtain ⟨y,n,hn⟩ := KPMsActualAngularDescentSource.rational_upper_literal_factorization
      F ζ hζ (σ⁻¹ * γ.val * σ) hconj
    have ht : tilingLift F ζ hζ γ.val = rationalLift F ζ hζ γ.val := by
      change KPRationalAdelicSplitting.rationalPGLHom F ζ hζ (rationalEquiv F γ.val) = _
      induction γ.val using Matrix.ProjGenLinGroup.induction_on with
      | mk M => rw [KPMsActualCuspSource.rationalLift_mk]; rfl
    apply framedFullAngular_upper_transition F ζ hζ D B₀
      (rationalLift F ζ hζ σ) g (tilingLift F ζ hζ γ.val * g) y n
    rw [← hn, KPMsActualAngularTransitionSource.rationalLift_mul,
      KPMsActualAngularTransitionSource.rationalLift_mul,
      KPMsActualAngularTransitionSource.rationalLift_inv, ht]
    group
  have hact : γ.val • (σ • KPCuspCharts.toArch F (p,t)) =
      σ • KPCuspCharts.toArch F (((At.cuspAtlas i).geometry a).crossAction η p,t) := by
    rw [hγ]
    simp only [mul_smul,inv_smul_smul]
    congr 1
    change KPCuspSiegel.action F (η : KPCuspArithmetic.PGL2 F)
      (KPCuspCharts.toArch F (p,t)) = KPCuspCharts.toArch F
        ((((At.cuspAtlas i).geometry a).crossAction η p),t)
    obtain ⟨M,hM,hupper⟩ := ((At.cuspAtlas i).parabolic a).upper η η.property
    rw [((At.cuspAtlas i).geometry a).actual_action η M hM hupper,
      ((At.cuspAtlas i).geometry a).crossAction_formula η M hM hupper]
    rfl
  have hh := full_fiber_test_covariance hF V At i e heBase heFiber ν Ψ hΨ γ hinv
    (σ • KPCuspCharts.toArch F (p,t))
  have hact' : γ • (σ • KPCuspCharts.toArch F (p,t)) =
      σ • KPCuspCharts.toArch F (((At.cuspAtlas i).geometry a).crossAction η p,t) := hact
  rw [hact'] at hh
  exact hh

theorem full_fundamental_shape_shift
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (V : KPMsFixedHaar.Level F ζ hζ)
    (At : KPFiniteCuspAtlas.Atlas F ζ hζ hF V)
    (i : Fin At.componentCount) (a : Fin (At.cuspAtlas i).cuspCount)
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ b, (e b).1 = KPMsFixedHaarDisintegration.archBasepoint F b)
    (heFiber : ∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
      (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
        (k : G (KPCuspLogShape.dimension F))) j)
    (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) [ν.IsHaarMeasure] [SFinite ν]
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (B₀ : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (φ : KPMsActualAngularSource.FullOmega F ζ hζ D → ℝ≥0∞) (hφ : Measurable φ)
    (b : KPCuspCharts.Shape F) (t : ℝ) :
    (∫⁻ p in ((At.cuspAtlas i).geometry a).fundamentalDomain,
      ∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
        φ (framedFullAngular F ζ hζ D B₀
            (rationalLift F ζ hζ ((At.cuspAtlas i).representative a))
            (m F ζ hζ (e.symm (((At.cuspAtlas i).representative a) •
              KPCuspCharts.toArch F ((p.1,p.2+b),t),z.1),z.2)))
        ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
          (ν.restrict (B F ζ hζ hF V At i))
      ∂volume.prod ((At.cuspAtlas i).geometry a).shapeMeasure) =
    ∫⁻ p in ((At.cuspAtlas i).geometry a).fundamentalDomain,
      ∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
        φ (framedFullAngular F ζ hζ D B₀
            (rationalLift F ζ hζ ((At.cuspAtlas i).representative a))
            (m F ζ hζ (e.symm (((At.cuspAtlas i).representative a) •
              KPCuspCharts.toArch F (p,t),z.1),z.2)))
        ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod
          (ν.restrict (B F ζ hζ hF V At i))
      ∂volume.prod ((At.cuspAtlas i).geometry a).shapeMeasure := by
  let f : KPCuspCharts.Cross F → ℝ≥0∞ := fun p =>
    ∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      φ (framedFullAngular F ζ hζ D B₀ (rationalLift F ζ hζ ((At.cuspAtlas i).representative a))
          (m F ζ hζ (e.symm (((At.cuspAtlas i).representative a) • KPCuspCharts.toArch F (p,t),z.1),z.2)))
      ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod (ν.restrict (B F ζ hζ hF V At i))
  change (∫⁻ p in ((At.cuspAtlas i).geometry a).fundamentalDomain, f (p.1,p.2+b)
    ∂volume.prod ((At.cuspAtlas i).geometry a).shapeMeasure) = _
  apply KPMsFixedHaar.RadialIntegrationSteps.shape_shift_fundamental_lintegral At ⟨i,a⟩ b f
  intro η p
  exact full_fiber_parabolic_invariant hF V At i a e heBase heFiber ν D B₀ φ hφ η p t

theorem full_compact_covariance
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ a, (e a).1 = KPMsFixedHaarDisintegration.archBasepoint F a)
    (heFiber : ∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
      (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
        (k : G (KPCuspLogShape.dimension F))) j)
    (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) [SFinite ν]
    (D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ)
    (B₀ : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (σ : KPCuspArithmetic.PGL2 F)
    (φ : KPMsActualAngularSource.FullOmega F ζ hζ D → ℝ≥0∞) (hφ : Measurable φ)
    (x : X (KPCuspLogShape.dimension F)) :
    (∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      φ (framedFullAngular F ζ hζ D B₀ (rationalLift F ζ hζ σ)
          (m F ζ hζ (e.symm (σ • x,z.1),z.2)))
      ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod ν) =
    ∫⁻ z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      φ (framedFullAngular F ζ hζ D B₀ (rationalLift F ζ hζ σ)
          (m F ζ hζ (rationalArch F ζ hζ σ * e.symm (x,z.1),z.2)))
      ∂(stabilizerHaar (KPCuspLogShape.dimension F)).prod ν := by
  let d := KPCuspLogShape.dimension F
  let : BorelSpace (K d) := stabilizerBorelSpace d
  let : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  let : BorelSpace (KPMsActualAngularSource.FullOmega F ζ hζ D) := ⟨rfl⟩
  let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  obtain ⟨κ,hκ,htrans,hκMP⟩ := actual_rational_Iwasawa_fiber (ζ := ζ) (hζ := hζ) e heBase heFiber σ
  let f : K d × KPFiniteCuspAtlas.FiniteCover F ζ hζ → ℝ≥0∞ := fun z =>
    φ (framedFullAngular F ζ hζ D B₀ (rationalLift F ζ hζ σ)
        (m F ζ hζ (e.symm (σ • x,z.1),z.2)))
  have hfm : Measurable f := by
    apply hφ.comp
    apply (framedFullAngular_continuous F ζ hζ D B₀ (rationalLift F ζ hζ σ)).measurable.comp
    exact (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
      (e.symm.continuous.comp (continuous_const.prodMk continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd)).measurable
  have hh := ((hκMP x).prod (MeasurePreserving.id ν)).lintegral_comp hfm
  change (∫⁻ z : K d × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
    f (κ x*z.1,z.2) ∂(stabilizerHaar d).prod ν) =
    ∫⁻ z, f z ∂(stabilizerHaar d).prod ν at hh
  have htest : ∀ z : K d × KPFiniteCuspAtlas.FiniteCover F ζ hζ,
      f (κ x*z.1,z.2) = φ (framedFullAngular F ζ hζ D B₀ (rationalLift F ζ hζ σ)
          (m F ζ hζ (rationalArch F ζ hζ σ * e.symm (x,z.1),z.2))) := by
    intro z
    dsimp only [f]
    rw [htrans]
  simp only [htest] at hh
  exact hh.symm

open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure.LocalCuspFactorization renaming source_frame_factorization → source_frame_factorization
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure.LocalCuspFactorization renaming radial_inverse_section_source → radial_inverse_section_source
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure.LocalCuspFactorization renaming radialShapeCorrection → radialShapeCorrection
open _root_.DedekindZetaZeroFree.FullAngularHaar.Constructor.JointMeasure.LocalCuspFactorization renaming radialSlotLog → radialSlotLog
open _root_.DedekindZetaZeroFree.KPContFlatArchProjectionNorm renaming adeleOfArch → adeleOfArch
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming placeEquiv → placeEquiv

theorem full_angular_shape_normalization
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heFiber : ∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
      (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
        (k : G (KPCuspLogShape.dimension F))) j)
    (D : KPMsActualAngularSource.Iwasawa F ζ hζ)
    (B₀ : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (σ : KPCuspArithmetic.PGL2 F)
    (p : KPCuspCharts.Cross F) (t : ℝ)
    (k : K (KPCuspLogShape.dimension F)) (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    framedFullAngular F ζ hζ D B₀ (rationalLift F ζ hζ σ)
      (m F ζ hζ (rationalArch F ζ hζ σ * e.symm (KPCuspCharts.toArch F (p,t),k),b)) =
    framedFullAngular F ζ hζ D B₀ (rationalLift F ζ hζ σ)
      (m F ζ hζ (rationalArch F ζ hζ σ * e.symm (KPCuspCharts.toArch F
        ((0,p.2 + radialShapeCorrection (ζ := ζ) (hζ := hζ) B₀.slot t),0),k),b)) := by
  apply ShellCoefficientProof.framedFullAngular_radial_upper_transition F ζ hζ D B₀
    (rationalLift F ζ hζ σ) _ _
    ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t), Real.exp_pos _⟩
    (adeleOfArch F ζ hζ (fun v =>
      (Real.exp (-radialSlotLog B₀.slot t v) : ℂ) * p.1 (placeEquiv F ζ hζ v)))
  have hn := radial_inverse_section_source (ζ := ζ) (hζ := hζ) e heFiber B₀.slot p t k
  have hf₁ := source_frame_factorization (F := F) (ζ := ζ) (hζ := hζ) σ
    (e.symm (KPCuspCharts.toArch F (p,t),k)) b
  have hf₂ := source_frame_factorization (F := F) (ζ := ζ) (hζ := hζ) σ
    (e.symm (KPCuspCharts.toArch F
      ((0,p.2 + radialShapeCorrection (ζ := ζ) (hζ := hζ) B₀.slot t),0),k)) b
  simp only [KPMsClearedTruncationL2.rationalLift] at hf₁ hf₂
  rw [hf₁,hf₂]
  calc
    _ = KPMsFixedHaarDisintegration.radialSection F ζ hζ B₀.slot
        ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t), Real.exp_pos _⟩ *
      ((KPMsFixedHaarDisintegration.radialSection F ζ hζ B₀.slot
        ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t), Real.exp_pos _⟩)⁻¹ *
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (e.symm (KPCuspCharts.toArch F (p,t),k))) *
      ((rationalLift F ζ hζ σ)⁻¹ *
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (rationalArch F ζ hζ σ) * b.val) := by group
    _ = _ := by rw [hn]; group

theorem full_angular_slices_stationary
    (S : NativeRecipe F ζ hζ R P) (V : KPMsActualAngularSource.Level F ζ hζ)
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (X (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ a, (e a).1 = KPMsFixedHaarDisintegration.archBasepoint F a)
    (heFiber : ∀ x k j, (e.symm (x,k)) (KPCusp.complexPlace F j) =
      (KPArithmeticAction.productProjectiveSection (KPCuspLogShape.dimension F) x *
        (k : G (KPCuspLogShape.dimension F))) j)
    (ν : Measure (KPFiniteCuspAtlas.FiniteCover F ζ hζ)) [ν.IsHaarMeasure] [SFinite ν]
    (j : NativeCusp F ζ hζ R P S V)
    (φ : FullOmega F ζ hζ (nativeDatum F ζ hζ) → ℝ≥0∞) (hφ : Measurable φ) (t : ℝ) :
    let At := nativeAtlas F ζ hζ R P S V
    let B₀ := (nativeDisintegration F ζ hζ R P S V).radial
    let σ := (At.cuspAtlas j.1).representative j.2
    let μ := (stabilizerHaar (KPCuspLogShape.dimension F)).prod
      (ν.restrict (B F ζ hζ (nativeFamily F ζ hζ R P).totallyComplex
        (S.atlasLevel (cofinalLevel F ζ hζ V)) At j.1))
    let f := fun p t z => φ (framedFullAngular F ζ hζ (nativeDatum F ζ hζ) B₀
      (rationalLift F ζ hζ σ)
      (m F ζ hζ (e.symm (σ • KPCuspCharts.toArch F (p,t),z.1),z.2)))
    (∫⁻ p in ((At.cuspAtlas j.1).geometry j.2).fundamentalDomain, ∫⁻ z, f p t z ∂μ
      ∂volume.prod ((At.cuspAtlas j.1).geometry j.2).shapeMeasure) =
    ∫⁻ p in ((At.cuspAtlas j.1).geometry j.2).fundamentalDomain, ∫⁻ z, f p 0 z ∂μ
      ∂volume.prod ((At.cuspAtlas j.1).geometry j.2).shapeMeasure := by
  dsimp only
  let At := nativeAtlas F ζ hζ R P S V
  let σ := (At.cuspAtlas j.1).representative j.2
  let B₀ := (nativeDisintegration F ζ hζ R P S V).radial
  let μ := (stabilizerHaar (KPCuspLogShape.dimension F)).prod
    (ν.restrict (B F ζ hζ (nativeFamily F ζ hζ R P).totallyComplex
      (S.atlasLevel (cofinalLevel F ζ hζ V)) At j.1))
  let q := radialShapeCorrection (ζ := ζ) (hζ := hζ) B₀.slot t
  let f := fun (p : KPCuspCharts.Cross F) (t : ℝ)
      (z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ) =>
    φ (framedFullAngular F ζ hζ (nativeDatum F ζ hζ) B₀ (rationalLift F ζ hζ σ)
      (m F ζ hζ (e.symm (σ • KPCuspCharts.toArch F (p,t),z.1),z.2)))
  have hcov (p : KPCuspCharts.Cross F) (u : ℝ) :
      (∫⁻ z, f p u z ∂μ) = ∫⁻ z, φ (framedFullAngular F ζ hζ (nativeDatum F ζ hζ) B₀
        (rationalLift F ζ hζ σ) (m F ζ hζ
          (rationalArch F ζ hζ σ * e.symm (KPCuspCharts.toArch F (p,u),z.1),z.2))) ∂μ :=
    full_compact_covariance e heBase heFiber _ (nativeDatum F ζ hζ) B₀ σ φ hφ _
  have hn (p : KPCuspCharts.Cross F) :
      (∫⁻ z, f p t z ∂μ) = ∫⁻ z, f (p.1,p.2+q) 0 z ∂μ := by
    rw [hcov,hcov]
    apply lintegral_congr
    intro z
    congr 1
    rw [full_angular_shape_normalization e heFiber (nativeDatum F ζ hζ) B₀ σ p t z.1 z.2,
      full_angular_shape_normalization e heFiber (nativeDatum F ζ hζ) B₀ σ (p.1,p.2+q) 0 z.1 z.2]
    have hzero : radialShapeCorrection (ζ := ζ) (hζ := hζ) B₀.slot 0 = 0 := by
      apply Subtype.ext
      funext i
      simp [radialShapeCorrection,radialSlotLog]
    rw [hzero,add_zero]
  change (∫⁻ p in ((At.cuspAtlas j.1).geometry j.2).fundamentalDomain,
    ∫⁻ z, f p t z ∂μ ∂volume.prod ((At.cuspAtlas j.1).geometry j.2).shapeMeasure) = _
  simp_rw [hn]
  exact full_fundamental_shape_shift (nativeFamily F ζ hζ R P).totallyComplex
    (S.atlasLevel (cofinalLevel F ζ hζ V)) At j.1 j.2 e heBase heFiber ν
    (nativeDatum F ζ hζ) B₀ φ hφ q 0

end FullTestProof

end DedekindZetaZeroFree.KPMsNativeOffsetMass

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.AngularTestMeasurability
section







noncomputable section
open scoped Classical NumberField Topology NNReal ENNReal BigOperators
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass.ShellTestFrames
open KPMsActualAngularSource KPCompactStabilizerHaarSources
open KPActualComponentHaarSources
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeFullDomain → nativeFullDomain
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeDomainProjects → nativeDomainProjects
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeFrameInvariant → nativeFrameInvariant
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming actualFrame_spec → actualFrame_spec
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.ComponentFiber renaming spherical_fiber_formula → spherical_fiber_formula
open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming toRawTransport → toRawTransport

def point
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (KPArch.Space (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (j : NativeCusp F ζ hζ R P S V) (p : KPCuspCharts.Cross F) (t : ℝ)
    (z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    G F ζ hζ :=
  m F ζ hζ (e.symm
    ((((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2) •
      KPCuspCharts.toArch F (p,t),z.1),z.2)

theorem finite_frame
    (j : NativeCusp F ζ hζ R P S V) (b : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (hb : b ∈ B F ζ hζ (nativeFamily F ζ hζ R P).totallyComplex
      (S.atlasLevel (cofinalLevel F ζ hζ V)) (nativeAtlas F ζ hζ R P S V) j.1) :
    ∃ (ε : rootsOfUnity 3 F)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
      b.val = ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val := by
  obtain ⟨ε,u,rfl⟩ := hb
  have hu : u.val.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V) := by
    rw [S.level_matching (cofinalLevel F ζ hζ V)]
    exact ⟨u.val,u.property,rfl⟩
  refine ⟨ε,⟨u.val.val,hu⟩,?_⟩
  change KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε *
    ((nativeAtlas F ζ hζ R P S V).representative j.1).val * u.val.val = _
  rw [Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩) _]

theorem coordinate_on_point
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (KPArch.Space (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ a, (e a).1 = KPMsFixedHaarDisintegration.archBasepoint F a)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S V Y)
    (p : KPCuspCharts.Cross F) (t : ℝ)
    (ht : KPMsFixedHaarDisintegration.logHeight (F := F)
      (Y / (cuspOffset F ζ hζ R P S V j).val) < t)
    (z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (hz : z.2 ∈ B F ζ hζ (nativeFamily F ζ hζ R P).totallyComplex
      (S.atlasLevel (cofinalLevel F ζ hζ V)) (nativeAtlas F ζ hζ R P S V) j.1) :
    fullCoordinate F ζ hζ R P S V j Y
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (point S V e j p t z)) =
      KPMsActualAngularDescentSource.framedFullAngular F ζ hζ (nativeDatum F ζ hζ)
        (nativeDisintegration F ζ hζ R P S V).radial
        (KPMsActualCuspSource.rationalLift F ζ hζ (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2))
        (point S V e j p t z) := by
  obtain ⟨ε,u,hu⟩ := finite_frame S V j z.2 hz
  have ha : KPMsFixedHaarDisintegration.archBasepoint F
      (e.symm ((((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2) •
        KPCuspCharts.toArch F (p,t),z.1)) =
      (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2) • KPCuspCharts.toArch F (p,t) := by
    rw [← heBase,e.apply_symm_apply]
  have hg : point S V e j p t z ∈
      nativeFullDomain F ζ hζ R P S V j
        (Y / (cuspOffset F ζ hζ R P S V j).val) := by
    refine ⟨_,p,t,ε,u,ht,ha,?_⟩
    change KPSmoothActualFlowData.archimedeanInsertion F ζ hζ _ * z.2.val = _
    rw [hu]
    group
  have hx := nativeDomainProjects F ζ hζ R P S V j _ _ hg
  have hf := actualFrame_spec F ζ hζ R P S V j Y _ hx
  exact nativeFrameInvariant F ζ hζ R P S V j _ (hY j) _ _ hf.2 hg hf.1

open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeDomainImage → nativeDomainImage
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeDomainOpen → nativeDomainOpen
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming fullCoordinate_continuousOn_end → fullCoordinate_continuousOn_end

theorem modulus_on_point
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (KPArch.Space (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ a, (e a).1 = KPMsFixedHaarDisintegration.archBasepoint F a)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S V Y)
    (p : KPCuspCharts.Cross F) (t : ℝ)
    (ht : KPMsFixedHaarDisintegration.logHeight (F := F)
      (Y / (cuspOffset F ζ hζ R P S V j).val) < t)
    (z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (hz : z.2 ∈ B F ζ hζ (nativeFamily F ζ hζ R P).totallyComplex
      (S.atlasLevel (cofinalLevel F ζ hζ V)) (nativeAtlas F ζ hζ R P S V) j.1) :
    (nativeDisintegration F ζ hζ R P S V).modulus
      (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V))
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (point S V e j p t z))) =
      Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
  let d : ℝ := 2 * (KPCuspLogShape.dimension F : ℝ)
  have hd : 0 < d := mul_pos (by norm_num) (Nat.cast_pos.mpr
    (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex))
  let Z := Y / (cuspOffset F ζ hζ R P S V j).val
  have hr : Z < Real.exp (d * t) := by
    have hh : Real.log Z < d * t := by
      simpa only [mul_comm] using (div_lt_iff₀ hd).mp ht
    exact (Real.log_lt_iff_lt_exp (hY j).1).mp hh
  let r : Set.Ioi Z := ⟨Real.exp (d*t),hr⟩
  let D := nativeDisintegration F ζ hζ R P S V
  let q : KPCuspCharts.Cross F := (p.1,p.2 - KPMsFixedHaarDisintegration.sectionShape F
    (nativeFamily F ζ hζ R P).totallyComplex D.radial.slot
      ⟨r.val,lt_trans (hY j).1 r.property⟩)
  have hlog : KPMsFixedHaarDisintegration.logHeight (F := F) r.val = t := by
    change Real.log (Real.exp (d*t)) / d = t
    rw [Real.log_exp,mul_div_cancel_left₀ _ hd.ne']
  have hchart := D.chart_formula Z (hY j) j q r
  simp only [q, hlog, sub_add_cancel] at hchart
  have hproj := spherical_fiber_formula F ζ hζ (toRawTransport F ζ hζ P)
    (S.atlasLevel (cofinalLevel F ζ hζ V))
    ((nativeAtlas F ζ hζ R P S V).representative j.1) z.2 hz
    (e.symm ((((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2) •
      KPCuspCharts.toArch F (p,t),z.1))
  have heBase' : ∀ a, (e a).1 = KPMsFixedHaar.archBasepoint F a := heBase
  rw [← heBase',e.apply_symm_apply] at hproj
  change D.modulus _ = r.val
  change P.projection _ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
    (point S V e j p t z)) = _ at hproj
  rw [hproj,← hchart]
  exact D.chart_modulus Z (hY j) _ r

theorem end_test_measurable
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S V Y)
    (φ : FullOmega F ζ hζ (nativeDatum F ζ hζ) → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable ((KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P)
      (S.atlasLevel (cofinalLevel F ζ hζ V)) j
        (Y / (cuspOffset F ζ hζ R P S V j).val)).indicator
      (fun x => φ (fullCoordinate F ζ hζ R P S V j Y x))) := by
  let E := KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P)
    (S.atlasLevel (cofinalLevel F ζ hζ V)) j (Y / (cuspOffset F ζ hζ R P S V j).val)
  have hE : IsOpen E := by
    dsimp only [E]
    rw [← nativeDomainImage F ζ hζ R P S V j Y]
    letI : IsTopologicalGroup (G F ζ hζ) :=
      (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
    exact isOpenMap_quotient_mk'_mul _ (nativeDomainOpen F ζ hζ R P S V j _)
  letI : BorelSpace (FullOmega F ζ hζ (nativeDatum F ζ hζ)) := ⟨rfl⟩
  have hc := fullCoordinate_continuousOn_end F ζ hζ R P S V j Y hY
  change Measurable (E.indicator (fun x => φ (fullCoordinate F ζ hζ R P S V j Y x)))
  apply measurable_of_restrict_of_restrict_compl hE.measurableSet
  · have hh : Measurable (fun x : E => φ (fullCoordinate F ζ hζ R P S V j Y x)) :=
      hφ.comp hc.domRestrict.measurable
    convert hh using 1
    funext x
    exact Set.indicator_of_mem x.property _
  · have hh : Measurable (fun _ : (Eᶜ : Set (KPSmoothLocalQuotientCharts.X F ζ hζ)) =>
        (0 : ℝ≥0∞)) := measurable_const
    convert hh using 1
    funext x
    exact Set.indicator_of_notMem x.property _

end DedekindZetaZeroFree.KPMsNativeOffsetMass.ShellTestFrames

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.CuspTestCoarea
section







noncomputable section
open scoped Classical NumberField Topology NNReal ENNReal BigOperators
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass.ShellTestCoarea
open KPMsActualAngularSource KPMsActualAngularDescentSource
open KPCompactStabilizerHaarSources KPActualComponentHaarSources
attribute [local instance] KPCompactStabilizerHaarSources.groupMeasurableSpace
  KPCompactStabilizerHaarSources.groupBorelSpace
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
open _root_.DedekindZetaZeroFree.KPActualComponentHaarSources renaming actual_finiteOrbit_positive_finite → actual_finiteOrbit_positive_finite

private theorem point_continuous
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (KPArch.Space (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (j : NativeCusp F ζ hζ R P S V) :
    Continuous (fun w : KPCuspCharts.Coordinates F ×
      (K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ) =>
      ShellTestFrames.point S V e j w.1.1 w.1.2 w.2) := by
  let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  exact ((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
    (e.symm.continuous.comp
      (((KPCuspSiegel.continuous_action F _).comp
        ((KPCuspCharts.toArchHomeomorph F
          (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)).continuous.comp
            continuous_fst)).prodMk continuous_snd.fst))).mul
    (continuous_subtype_val.comp continuous_snd.snd)

private theorem end_on_point
    (e : KPSmoothActualFlowData.GInfinity F ≃ₜ
      (KPArch.Space (KPCuspLogShape.dimension F) × K (KPCuspLogShape.dimension F)))
    (heBase : ∀ a, (e a).1 = KPMsFixedHaarDisintegration.archBasepoint F a)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (p : KPCuspCharts.Cross F) (t : ℝ)
    (ht : KPMsFixedHaarDisintegration.logHeight (F := F)
      (Y / (cuspOffset F ζ hζ R P S V j).val) < t)
    (z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (hz : z.2 ∈ B F ζ hζ (nativeFamily F ζ hζ R P).totallyComplex
      (S.atlasLevel (cofinalLevel F ζ hζ V)) (nativeAtlas F ζ hζ R P S V) j.1) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (ShellTestFrames.point S V e j p t z) ∈
      KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P)
        (S.atlasLevel (cofinalLevel F ζ hζ V)) j
        (Y / (cuspOffset F ζ hζ R P S V j).val) := by
  apply FullSupportGeometry.quotientMap_mem_cuspEnd_of_mem_fullCuspDomain S V j _
  obtain ⟨ε,u,hu⟩ := ShellTestFrames.finite_frame S V j z.2 hz
  refine ⟨e.symm
    ((((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2) •
      KPCuspCharts.toArch F (p,t),z.1),p,t,ε,u,ht,?_,?_⟩
  · rw [← heBase,e.apply_symm_apply]
    rfl
  · change KPSmoothActualFlowData.archimedeanInsertion F ζ hζ _ * z.2.val = _
    rw [hu]
    group

theorem cusp_test_coefficient
    (j : NativeCusp F ζ hζ R P S V)
    (φ : FullOmega F ζ hζ (nativeDatum F ζ hζ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∃ a : ℝ≥0∞, ∀ Y : ℝ, OffsetAdmissible F ζ hζ R P S V Y →
      ENNReal.ofReal (2 * Y) *
        (∫⁻ x in cuspShell F ζ hζ R P S V j Y,
          φ (fullCoordinate F ζ hζ R P S V j Y x) ∂ R.quotientHaar) = a := by
  obtain ⟨ν,e,c,hν,hνsf,hc,heBase,heFiber,hcoarea⟩ :=
    KPMsNativeWeightedShapeSource.NativeCoarea.actual_full_cusp_coarea S V j
  letI := hν
  letI := hνsf
  let Q := (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).geometry j.2)
  letI := Q.haar_shapeMeasure
  let bb := B F ζ hζ (nativeFamily F ζ hζ R P).totallyComplex
    (S.atlasLevel (cofinalLevel F ζ hζ V)) (nativeAtlas F ζ hζ R P S V) j.1
  have hbb : MeasurableSet bb := (actual_finiteOrbit_positive_finite F ζ hζ
    (S.atlasLevel (cofinalLevel F ζ hζ V)) ((nativeAtlas F ζ hζ R P S V).representative j.1) ν).1
  let μ := (stabilizerHaar (KPCuspLogShape.dimension F)).prod (ν.restrict bb)
  let ρ := KPCuspCharts.radialMeasure (KPCuspLogShape.dimension F)
  letI : SFinite ρ := by dsimp [ρ,KPCuspCharts.radialMeasure]; infer_instance
  let μp := (volume.prod Q.shapeMeasure).restrict Q.fundamentalDomain
  letI : BorelSpace (FullOmega F ζ hζ (nativeDatum F ζ hζ)) := ⟨rfl⟩
  letI : BorelSpace (KPSmoothActualFlowData.GInfinity F) := ⟨rfl⟩
  let := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  let := ActualQuotient.actual_cover_secondCountable F ζ hζ
  obtain ⟨ep,hep⟩ := actual_product_splitting F ζ hζ
  letI : SecondCountableTopology (KPSmoothActualFlowData.GInfinity F ×
      KPFiniteCuspAtlas.FiniteCover F ζ hζ) := ep.toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
    (isEmbedding_prodMkRight (1 : KPSmoothActualFlowData.GInfinity F)).secondCountableTopology
  let f := fun (p : KPCuspCharts.Coordinates F)
      (z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ) =>
    φ (framedFullAngular F ζ hζ (nativeDatum F ζ hζ)
      (nativeDisintegration F ζ hζ R P S V).radial
      (KPMsActualCuspSource.rationalLift F ζ hζ
        (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2))
      (ShellTestFrames.point S V e j p.1 p.2 z))
  have hf : Measurable (Function.uncurry f) := hφ.comp
    ((framedFullAngular_continuous F ζ hζ (nativeDatum F ζ hζ) _ _).comp
      (point_continuous S V e j)).measurable
  let avg := fun p : KPCuspCharts.Coordinates F => ∫⁻ z, f p z ∂ μ
  have havg : Measurable avg := hf.lintegral_prod_right'
  let t₀ := -Real.log (cuspOffset F ζ hζ R P S V j).val /
    (2 * (KPCuspLogShape.dimension F : ℝ))
  let a := ∫⁻ p, avg (p,t₀) ∂ μp
  have hstat (t : ℝ) : (∫⁻ p, avg (p,t) ∂ μp) = a :=
    (FullTestProof.full_angular_slices_stationary (R := R) (P := P) S V
      e heBase heFiber ν j φ hφ t).trans
      (FullTestProof.full_angular_slices_stationary (R := R) (P := P) S V
        e heBase heFiber ν j φ hφ t₀).symm
  refine ⟨(c : ℝ≥0∞) * ENNReal.ofReal
    ((cuspOffset F ζ hζ R P S V j).val / (2 * (KPCuspLogShape.dimension F : ℝ))) * a, ?_⟩
  intro Y hY
  let Z := Y / (cuspOffset F ζ hζ R P S V j).val
  let E := KPMsActualCuspSource.cuspEnd (H := nativeFamily F ζ hζ R P)
    (S.atlasLevel (cofinalLevel F ζ hζ V)) j Z
  let W := {x : KPSmoothLocalQuotientCharts.X F ζ hζ |
    Z < (nativeDisintegration F ζ hζ R P S V).modulus
      (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x) ∧
    (nativeDisintegration F ζ hζ R P S V).modulus
      (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x) ≤ 2 * Z}
  have hW : MeasurableSet W :=
    (measurableSet_lt measurable_const ((nativeDisintegration F ζ hζ R P S V).measurable_modulus.comp
      (P.continuous _).measurable)).inter
    (measurableSet_le ((nativeDisintegration F ζ hζ R P S V).measurable_modulus.comp
      (P.continuous _).measurable) measurable_const)
  let T := W.indicator (E.indicator (fun x => φ (fullCoordinate F ζ hζ R P S V j Y x)))
  have hT : Measurable T := (ShellTestFrames.end_test_measurable S V j Y hY φ hφ).indicator hW
  have hi := hcoarea Z (hY j) T hT
  have hleft : (∫⁻ x in E, T x ∂ R.quotientHaar) =
      ∫⁻ x in cuspShell F ζ hζ R P S V j Y,
        φ (fullCoordinate F ζ hζ R P S V j Y x) ∂ R.quotientHaar := by
    dsimp only [T]
    rw [lintegral_indicator hW,Measure.restrict_restrict hW]
    have he : W ∩ E = cuspShell F ζ hζ R P S V j Y := by
      ext x
      simp only [W,E,cuspShell,Z,Set.mem_inter_iff,Set.mem_ofPred_eq]
      rw [mul_div_assoc]
      tauto
    rw [he]
    apply setLIntegral_congr_fun (FullSupportGeometry.cuspShell_measurable S V j Y hY)
    intro x hx
    exact Set.indicator_of_mem hx.1 _
  rw [hleft] at hi
  let g := fun (p : KPCuspCharts.Coordinates F)
      (z : K (KPCuspLogShape.dimension F) × KPFiniteCuspAtlas.FiniteCover F ζ hζ) =>
    T (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (ShellTestFrames.point S V e j p.1 p.2 z))
  have hg : Measurable (Function.uncurry g) := hT.comp
    (continuous_quotient_mk'.comp (point_continuous S V e j)).measurable
  have hinner (p : KPCuspCharts.Cross F) (t : ℝ)
      (ht : KPMsFixedHaarDisintegration.logHeight (F := F) Z < t) :
      (∫⁻ z, g (p,t) z ∂ μ) =
        if (cuspOffset F ζ hζ R P S V j).val *
          Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) ≤ 2 * Y
        then avg (p,t) else 0 := by
    have hmem : ∀ᵐ z ∂ μ, z.2 ∈ bb :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd hbb)).mpr
        (Filter.Eventually.of_forall fun _ => ae_restrict_mem hbb)
    have heq : ∀ᵐ z ∂ μ, g (p,t) z =
        if (cuspOffset F ζ hζ R P S V j).val *
          Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) ≤ 2 * Y
        then f (p,t) z else 0 := by
      filter_upwards [hmem] with z hz
      have hx := end_on_point S V e heBase j Y p t ht z hz
      have hm := ShellTestFrames.modulus_on_point S V e heBase j Y hY p t ht z hz
      have hq := ShellTestFrames.coordinate_on_point S V e heBase j Y hY p t ht z hz
      have hd : 0 < 2 * (KPCuspLogShape.dimension F : ℝ) := by
        have := KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex
        positivity
      have hr : Z < Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
        apply (Real.log_lt_iff_lt_exp (hY j).1).mp
        simpa only [mul_comm] using (div_lt_iff₀ hd).mp ht
      have hu : Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) ≤ 2 * Z ↔
          (cuspOffset F ζ hζ R P S V j).val *
            Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) ≤ 2 * Y := by
        dsimp only [Z]
        rw [← mul_div_assoc,le_div_iff₀ (cuspOffset F ζ hζ R P S V j).property,mul_comm]
      change KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (ShellTestFrames.point S V e j p t z) ∈ E at hx
      simp only [g,T,W,Set.mem_ofPred_eq,hm,hr,true_and,hu,
        Set.indicator_apply,hx,↓reduceIte,hq,f]
    rw [lintegral_congr_ae heq]
    split_ifs <;> simp [avg]
  have hmeasure : ((((volume.prod Q.shapeMeasure).prod ρ).restrict
      {p : KPCuspCharts.Coordinates F | p.1 ∈ Q.fundamentalDomain}).restrict
      {p | KPMsFixedHaarDisintegration.logHeight (F := F) Z < p.2}) =
      μp.prod (ρ.restrict (Set.Ioi (KPMsFixedHaarDisintegration.logHeight (F := F) Z))) := by
    rw [Measure.restrict_restrict (measurableSet_lt measurable_const measurable_snd)]
    have he : {p : KPCuspCharts.Coordinates F | KPMsFixedHaarDisintegration.logHeight (F := F) Z < p.2} ∩
        {p : KPCuspCharts.Coordinates F | p.1 ∈ Q.fundamentalDomain} =
        Q.fundamentalDomain ×ˢ Set.Ioi (KPMsFixedHaarDisintegration.logHeight (F := F) Z) := by
      ext p; simp [and_comm]
    rw [he,← Measure.prod_restrict]
  change (∫⁻ x in cuspShell F ζ hζ R P S V j Y,
    φ (fullCoordinate F ζ hζ R P S V j Y x) ∂ R.quotientHaar) =
    (c : ℝ≥0∞) * ∫⁻ p, ∫⁻ z, g p z ∂ μ
      ∂((((volume.prod Q.shapeMeasure).prod ρ).restrict
        {p : KPCuspCharts.Coordinates F | p.1 ∈ Q.fundamentalDomain}).restrict
        {p | KPMsFixedHaarDisintegration.logHeight (F := F) Z < p.2}) at hi
  have hgg : Measurable (fun p => ∫⁻ z, g p z ∂ μ) := hg.lintegral_prod_right'
  rw [hmeasure,lintegral_prod_symm _ hgg.aemeasurable] at hi
  have hs : (∫⁻ t in Set.Ioi (KPMsFixedHaarDisintegration.logHeight (F := F) Z),
      ∫⁻ p, ∫⁻ z, g (p,t) z ∂ μ ∂ μp ∂ ρ) =
      ∫⁻ t in Set.Ioi (KPMsFixedHaarDisintegration.logHeight (F := F) Z),
        if (cuspOffset F ζ hζ R P S V j).val *
          Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) ≤ 2 * Y then a else 0 ∂ ρ := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp_rw [hinner _ t ht]
    split_ifs <;> simp [hstat]
  rw [hs] at hi
  rw [hi]
  have hpos : 0 < Y := (div_pos_iff.mp (hY j).1).resolve_right
    (fun h => (not_lt_of_gt (cuspOffset F ζ hζ R P S V j).property) h.2) |>.1
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (2 * Y)), mul_assoc]
  dsimp only [Z,ρ,KPMsFixedHaarDisintegration.logHeight]
  rw [offset_shell_lintegral (KPCuspLogShape.dimension F)
    (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)
    (cuspOffset F ζ hζ R P S V j).val (cuspOffset F ζ hζ R P S V j).property Y hpos a]
  exact (mul_assoc _ _ _).symm

end DedekindZetaZeroFree.KPMsNativeOffsetMass.ShellTestCoarea

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.AngularTestCoefficient
section






noncomputable section
open scoped Classical NumberField Topology NNReal ENNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass
open KPMsActualAngularSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (S : NativeRecipe F ζ hζ R P)

namespace CoefficientAssembly
open KPMsActualCuspSource KPMsActualAngularDescentSource
open KPCompactStabilizerHaarSources KPActualComponentHaarSources
attribute [local instance] KPCompactStabilizerHaarSources.groupMeasurableSpace
  KPCompactStabilizerHaarSources.groupBorelSpace
variable {F ζ hζ R P}
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance : BorelSpace (FullOmega F ζ hζ (nativeDatum F ζ hζ)) := ⟨rfl⟩

end CoefficientAssembly

theorem fullShell_test_coefficient
    (V : Level F ζ hζ)
    (φ : FullOmega F ζ hζ (nativeDatum F ζ hζ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∃ a : ℝ≥0∞, ∀ (Y : ℝ), OffsetAdmissible F ζ hζ R P S V Y →
      (∫⁻ ω, φ ω ∂fullShell F ζ hζ R P S V Y) = a := by
  classical
  have hcoeff := fun j => ShellTestCoarea.cusp_test_coefficient S V j φ hφ
  choose a ha using hcoeff
  refine ⟨∑ j, a j, ?_⟩
  intro Y hY
  rw [fullShell, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_smul_measure, lintegral_map' hφ.aemeasurable
    (fullCoordinate_aemeasurable F ζ hζ R P S V j Y hY)]
  exact ha j Y hY

end DedekindZetaZeroFree.KPMsNativeOffsetMass

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.CutoffAndLevelIndependence
section







noncomputable section
open scoped Classical NumberField Topology NNReal ENNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem fullShell_cutoff_and_cofinal_independent
    (S : NativeRecipe F ζ hζ R P)
    (V W : KPMsActualAngularSource.Level F ζ hζ) (Y Z : ℝ)
    (hV : OffsetAdmissible F ζ hζ R P S V Y)
    (hW : OffsetAdmissible F ζ hζ R P S W Z) :
    fullShell F ζ hζ R P S V Y = fullShell F ζ hζ R P S W Z := by
  have hmono (U : KPMsActualAngularSource.Level F ζ hζ) (A B : ℝ)
      (hA : OffsetAdmissible F ζ hζ R P S U A) (hAB : A ≤ B) :
      OffsetAdmissible F ζ hζ R P S U B := by
    intro j
    have hcut : A / (cuspOffset F ζ hζ R P S U j).val ≤
        B / (cuspOffset F ζ hζ R P S U j).val :=
      div_le_div_of_nonneg_right hAB (cuspOffset F ζ hζ R P S U j).property.le
    refine ⟨lt_of_lt_of_le (hA j).1 hcut, (hA j).2.trans ?_⟩
    unfold KPMsFixedHaarDisintegration.logHeight
    exact div_le_div_of_nonneg_right (Real.log_le_log (hA j).1 hcut) (by positivity)
  have hsame (U : KPMsActualAngularSource.Level F ζ hζ) (A B : ℝ)
      (hA : OffsetAdmissible F ζ hζ R P S U A)
      (hB : OffsetAdmissible F ζ hζ R P S U B) :
      fullShell F ζ hζ R P S U A = fullShell F ζ hζ R P S U B := by
    apply Measure.ext_of_lintegral
    intro φ hφ
    obtain ⟨a, ha⟩ := fullShell_test_coefficient F ζ hζ R P S U φ hφ
    exact (ha A hA).trans (ha B hB).symm
  have hVT := hmono V Y (max Y Z) hV (le_max_left Y Z)
  have hWT := hmono W Z (max Y Z) hW (le_max_right Y Z)
  exact (hsame V Y (max Y Z) hV hVT).trans
    ((fullShell_cofinal_independent F ζ hζ R P S V W (max Y Z) hVT hWT).trans
      (hsame W (max Y Z) Z hWT hW))

end DedekindZetaZeroFree.KPMsNativeOffsetMass

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.WeightedShapeProbabilities
section






noncomputable section
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass
open KPMsActualAngularSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)

variable (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)

structure NativeMassFamily where
  full : Measure (FullOmega F ζ hζ (nativeDatum F ζ hζ))
  finite : IsFiniteMeasure full
  positive : 0 < full Set.univ
  open_positive : full.IsOpenPosMeasure
  from_source : ∀ V Y, OffsetAdmissible F ζ hζ R P S V Y →
    full = fullShell F ζ hζ R P S V Y
  weighted_mass : ∀ V, full Set.univ = weightedBeta F ζ hζ R P S V Set.univ

theorem cusp_density_measurable :
    Measurable (fun ω : KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) =>
      ENNReal.ofReal (cuspOffset F ζ hζ R P S V ω.1).val) :=
  KPMsActualNativeWeightedShapeMeasure.cuspDensity_measurable
    (nativeAtlas F ζ hζ R P S V)
    (fun j => ENNReal.ofReal (cuspOffset F ζ hζ R P S V j).val)

theorem weightedBeta_finite : IsFiniteMeasure (weightedBeta F ζ hζ R P S V) := by
  let A := nativeAtlas F ζ hζ R P S V
  let D := nativeDisintegration F ζ hζ R P S V
  letI := D.finite_beta
  let c : NativeCusp F ζ hζ R P S V → ℝ≥0∞ :=
    fun j => ENNReal.ofReal (cuspOffset F ζ hζ R P S V j).val
  let M : ℝ≥0∞ := ∑ j, c j
  have hM : M < ⊤ := by
    exact ENNReal.sum_lt_top.mpr (fun j _ => ENNReal.ofReal_lt_top)
  have hb : (∫⁻ ω : KPMsFixedHaarDisintegration.Omega A, c ω.1 ∂D.beta) ≤
      M * D.beta Set.univ := by
    rw [← lintegral_const]
    apply lintegral_mono
    intro ω
    exact Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ ω.1)
  apply isFiniteMeasure_withDensity
  exact (lt_of_le_of_lt hb (ENNReal.mul_lt_top hM (measure_lt_top D.beta Set.univ))).ne

theorem weightedBeta_positive : 0 < weightedBeta F ζ hζ R P S V Set.univ := by
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  have hz' : (nativeDisintegration F ζ hζ R P S V).beta
      ({ω | ENNReal.ofReal (cuspOffset F ζ hζ R P S V ω.1).val ≠ 0} ∩ Set.univ) = 0 :=
    (withDensity_apply_eq_zero (cusp_density_measurable F ζ hζ R P S V)).mp hz
  have he : {ω : KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) |
      ENNReal.ofReal (cuspOffset F ζ hζ R P S V ω.1).val ≠ 0} = Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact (ENNReal.ofReal_pos.mpr (cuspOffset F ζ hζ R P S V ω.1).property).ne'
  rw [he, Set.univ_inter] at hz'
  exact (nativeDisintegration F ζ hζ R P S V).positive_beta hz'

theorem exists_offset_admissible : ∃ Y : ℝ, 0 < Y ∧ OffsetAdmissible F ζ hζ R P S V Y := by
  let T := (nativeAtlas F ζ hζ R P S V).threshold
  let c : NativeCusp F ζ hζ R P S V → ℝ := fun j => (cuspOffset F ζ hζ R P S V j).val
  let Y : ℝ := 1 + ∑ j, c j * Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * T)
  have hY : 0 < Y := by
    apply add_pos_of_pos_of_nonneg zero_lt_one
    exact Finset.sum_nonneg (fun j _ => (mul_pos (cuspOffset F ζ hζ R P S V j).property
      (Real.exp_pos _)).le)
  refine ⟨Y, hY, ?_⟩
  intro j
  have hc : 0 < c j := (cuspOffset F ζ hζ R P S V j).property
  refine ⟨div_pos hY hc, ?_⟩
  have hd : 0 < 2 * (KPCuspLogShape.dimension F : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F
      (nativeFamily F ζ hζ R P).totallyComplex))
  have hj : c j * Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * T) ≤ Y := by
    apply le_trans (Finset.single_le_sum (fun k _ => (mul_pos
      (cuspOffset F ζ hζ R P S V k).property (Real.exp_pos _)).le) (Finset.mem_univ j))
    dsimp only [Y]
    linarith
  change T ≤ Real.log (Y / c j) / (2 * (KPCuspLogShape.dimension F : ℝ))
  rw [le_div_iff₀ hd]
  have he : Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * T) ≤ Y / c j := by
    rwa [le_div_iff₀ hc, mul_comm]
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hl
  linarith

theorem exists_native_offset_mass_family : Nonempty (NativeMassFamily F ζ hζ R P S) := by
  let V₀ : Level F ζ hζ := KPShift81CoherentLevel.compactBaseLevel F ζ hζ
  obtain ⟨Y₀, _, hY₀⟩ := exists_offset_admissible F ζ hζ R P S V₀
  let μ := fullShell F ζ hζ R P S V₀ Y₀
  have hsource : ∀ V Y, OffsetAdmissible F ζ hζ R P S V Y →
      μ = fullShell F ζ hζ R P S V Y := by
    intro V Y hY
    exact fullShell_cutoff_and_cofinal_independent F ζ hζ R P S V₀ V Y₀ Y hY₀ hY
  have hfinite : IsFiniteMeasure μ := by
    letI := weightedBeta_finite F ζ hζ R P S V₀
    refine ⟨?_⟩
    change fullShell F ζ hζ R P S V₀ Y₀ Set.univ < ⊤
    rw [fullShell_mass F ζ hζ R P S V₀ Y₀ hY₀]
    exact measure_lt_top _ _
  have hpositive : 0 < μ Set.univ := by
    change 0 < fullShell F ζ hζ R P S V₀ Y₀ Set.univ
    rw [fullShell_mass F ζ hζ R P S V₀ Y₀ hY₀]
    exact weightedBeta_positive F ζ hζ R P S V₀
  refine ⟨{
    full := μ
    finite := hfinite
    positive := hpositive
    open_positive := fullShell_support F ζ hζ R P S V₀ Y₀ hY₀
    from_source := hsource
    weighted_mass := ?_ }⟩
  intro V
  obtain ⟨Y, _, hY⟩ := exists_offset_admissible F ζ hζ R P S V
  rw [hsource V Y hY]
  exact fullShell_mass F ζ hζ R P S V Y hY

def fullProbability (M : NativeMassFamily F ζ hζ R P S) :
    Measure (FullOmega F ζ hζ (nativeDatum F ζ hζ)) :=
  (M.full Set.univ)⁻¹ • M.full

def finiteMarginal (M : NativeMassFamily F ζ hζ R P S) :
    Measure (Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)) :=
  Measure.map (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)) M.full

def finiteProbability (M : NativeMassFamily F ζ hζ R P S) :
    Measure (Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)) :=
  Measure.map (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V))
    (fullProbability F ζ hζ R P S M)

theorem finiteMarginal_mass (M : NativeMassFamily F ζ hζ R P S) :
    finiteMarginal F ζ hζ R P S V M Set.univ = M.full Set.univ := by
  rw [finiteMarginal, Measure.map_apply
    (KPMsActualAngularShellSource.fullToLevel_measurable _ _) MeasurableSet.univ,
    Set.preimage_univ]

theorem finiteMarginal_finite (M : NativeMassFamily F ζ hζ R P S) :
    IsFiniteMeasure (finiteMarginal F ζ hζ R P S V M) := by
  letI := M.finite
  exact Measure.isFiniteMeasure_map _ _

theorem finiteMarginal_positive (M : NativeMassFamily F ζ hζ R P S) :
    0 < finiteMarginal F ζ hζ R P S V M Set.univ := by
  rw [finiteMarginal_mass]
  exact M.positive

theorem finiteProbability_eq_normalized (M : NativeMassFamily F ζ hζ R P S) :
    finiteProbability F ζ hζ R P S V M =
      (M.full Set.univ)⁻¹ • finiteMarginal F ζ hζ R P S V M := by
  exact Measure.map_smul _
    (KPMsActualAngularShellSource.fullToLevel_measurable _ _).aemeasurable

theorem finiteProbability_probability (M : NativeMassFamily F ζ hζ R P S) :
    IsProbabilityMeasure (finiteProbability F ζ hζ R P S V M) := by
  rw [finiteProbability_eq_normalized, ← finiteMarginal_mass F ζ hζ R P S V M]
  letI := finiteMarginal_finite F ζ hζ R P S V M
  letI : NeZero (finiteMarginal F ζ hζ R P S V M) :=
    ⟨Measure.measure_univ_pos.mp (finiteMarginal_positive F ζ hζ R P S V M)⟩
  exact isProbabilityMeasureSMul

end DedekindZetaZeroFree.KPMsNativeOffsetMass

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShapes.FrameNormCoherence
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField NNReal
namespace DedekindZetaZeroFree.KPMsNativeWeightedShapeSource.FrameNorm
open KPMsNativeOffsetMass KPMsActualAngularSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private theorem central_right_norm
    (g : KPMsAngularSourceRecipe.G F ζ hζ) (ε : rootsOfUnity 3 F) :
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
      (KPMsAngularSourceRecipe.D F ζ hζ)
      (g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) =
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
      (KPMsAngularSourceRecipe.D F ζ hζ) g := by
  have hπ : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← KPAdelicCoverRestrictedProduct.pglCentralInjection_kernel]
    exact ⟨ε, rfl⟩
  let z : KPGlobalTorusFunctionData.E F ζ hζ :=
    ⟨KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε, by
      change KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ _ ∈
        KPGlobalTorusFunctionData.ordinaryTorus F
      rw [hπ]
      exact one_mem _⟩
  have hp : KPGlobalTorusFunctionData.p F ζ hζ z = 1 := by
    change KPGlobalTorusFunctionData.torusRatio F
      ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ z.val, z.property⟩ = 1
    have hz : (⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ z.val, z.property⟩ :
        KPGlobalTorusFunctionData.ordinaryTorus F) = 1 := by
      apply Subtype.ext
      exact hπ
    rw [hz, map_one]
  have hd : KPGlobalTorusFunctionData.delta F ζ hζ z = 1 := by
    change KPGlobalTorusFunctionData.ideleAbs F (KPGlobalTorusFunctionData.p F ζ hζ z) = 1
    rw [hp, map_one]
  have hc := Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) g
  rw [hc]
  have hn := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul F ζ hζ
    (KPMsAngularSourceRecipe.D F ζ hζ) z 0 g
  have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  simpa only [hN, mul_one, hd, one_mul] using hn

theorem actual_frame_norm_coherent
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V)
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F) (t : ℝ)
    (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F
        (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p,t))) :
    ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
      (nativeDatum F ζ hζ)
      ((KPMsActualCuspSource.rationalLift F ζ hζ
        (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2))⁻¹ *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
            KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)) : ℝ≥0) : ℝ) =
      (cuspOffset F ζ hζ R P S V j).val *
        Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
  have hn := S.height_normalized (cofinalLevel F ζ hζ V) j a p t 1 1 ha
  simp only [map_one, OneMemClass.coe_one, mul_one,
    KPMsAngularSourceRecipe.frame] at hn
  simp only [← mul_assoc]
  rw [KPShift81CoherentLevel.norm_right_level F ζ hζ V]
  rw [central_right_norm F ζ hζ]
  simpa only [mul_assoc, cuspOffset] using hn

end DedekindZetaZeroFree.KPMsNativeWeightedShapeSource.FrameNorm

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShapes.IntrinsicShapeDescent
section









noncomputable section
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField Topology ENNReal NNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeWeightedShapeSource.OffsetShapeDescent
open KPMsActualAngularSource KPMsNativeOffsetMass
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (S : NativeRecipe F ζ hζ R P)
open _root_.DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource renaming radialArch → radialArch
open _root_.DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource renaming archBasepoint_radial_rescale → archBasepoint_radial_rescale
open _root_.DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource renaming radial_conjugation_split → radial_conjugation_split
open _root_.DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource renaming sectionShape_mul → sectionShape_mul

theorem sectionShape_intrinsic_split
    (V : Level F ζ hζ) (j : NativeCusp F ζ hζ R P S V)
    (w : NumberField.InfinitePlace F) (p : KPCuspCharts.Shape F) (t : ℝ) :
    p - KPMsFixedHaarDisintegration.sectionShape F
      (nativeFamily F ζ hζ R P).totallyComplex w
      ⟨(cuspOffset F ζ hζ R P S V j).val *
          Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),
        mul_pos (cuspOffset F ζ hζ R P S V j).property (Real.exp_pos _)⟩ =
    (p - KPMsFixedHaarDisintegration.sectionShape F
      (nativeFamily F ζ hζ R P).totallyComplex w
      ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t), Real.exp_pos _⟩) -
    KPMsFixedHaarDisintegration.sectionShape F
      (nativeFamily F ζ hζ R P).totallyComplex w (cuspOffset F ζ hζ R P S V j) := by
  rw [sectionShape_mul (nativeFamily F ζ hζ R P).totallyComplex w
    (cuspOffset F ζ hζ R P S V j)
    ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t), Real.exp_pos _⟩]
  abel

section Proof

open KPMsActualAngularDomainSource
open KPMsActualAngularDescentSource KPMsActualAngularFixedRadiusRelationSource
open KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent
open KPMsActualAngularRadialShapeSource (radialCross)
open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeFullDomain → nativeFullDomain
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeDomainProjects → nativeDomainProjects
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeDomainOpen → nativeDomainOpen
open _root_.DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource renaming radialArch → radialArch
open _root_.DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource renaming radialArch_insertion → radialArch_insertion
open _root_.DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource renaming radialArch_action → radialArch_action
open _root_.DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource renaming archBasepoint_radial_rescale → archBasepoint_radial_rescale
open _root_.DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource renaming radial_conjugation_split → radial_conjugation_split
open _root_.DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource renaming sectionShape_mul → sectionShape_mul

open _root_.DedekindZetaZeroFree.KPMsResidualTailRestoration.SharpConstantTerm.FiberStability renaming level_frame_algebra → level_frame_algebra
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}

 def representative (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) : G F ζ hζ :=
  KPMsActualCuspSource.rationalLift F ζ hζ
    (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)

 abbrev fullDomain (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ) :=
  nativeFullDomain F ζ hζ R P S V j Y

private theorem chart_projection (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ) (j : NativeCusp F ζ hζ R P S V)
    (a : KPSmoothActualFlowData.GInfinity F) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)) :
    P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)) =
      Quotient.mk _ (KPMsFixedHaarDisintegration.archBasepoint F a,
        (nativeAtlas F ζ hζ R P S V).representative j.1) := by
  have hu := u.property
  simp only [S.level_matching (cofinalLevel F ζ hζ V)] at hu
  obtain ⟨uf, huf, heq⟩ := hu
  let uf' : (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup := ⟨uf, huf⟩
  have heq' : uf'.val.val = u.val := heq
  have hcentre : (KPCuspGenuineMonodromy.central F ζ hζ ε).val =
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε := rfl
  rw [← heq', ← hcentre]
  simp only [mul_assoc]
  rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, P.formula]
  apply Quotient.sound
  change (KPFiniteCuspAtlas.sphericalRelation F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V))).r _ _
  refine ⟨1, ε⁻¹, uf'⁻¹, by simp, ?_⟩
  simp only [map_one, one_mul, mul_assoc]
  have hc : KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
      (nativeAtlas F ζ hζ R P S V).representative j.1 =
      (nativeAtlas F ζ hζ R P S V).representative j.1 *
        KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ := by
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.mp
      (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
        ⟨ε⁻¹, rfl⟩) _).symm
  rw [← mul_assoc (KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹), hc]
  simp [map_inv, mul_assoc]

private theorem spherical_projection_right_level
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ)
    (g : KPMsActualAngularSource.G F ζ hζ)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)) :
    P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (g * u.val)) =
      P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  obtain ⟨e,he⟩ := product_splitting (F := F) (ζ := ζ) (hζ := hζ)
  obtain ⟨⟨a,c⟩,h⟩ := e.surjective g
  rw [he] at h
  rw [← h]
  have hum := u.property
  simp only [S.level_matching (cofinalLevel F ζ hζ V)] at hum
  obtain ⟨uf,huf,hufeq⟩ := hum
  have hu : (uf : KPMsActualAngularSource.G F ζ hζ) = u.val := hufeq
  rw [← hu, mul_assoc, ← Subgroup.coe_mul, P.formula, P.formula]
  apply Quotient.sound
  refine ⟨1,1, (⟨uf,huf⟩ : (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup)⁻¹, ?_, ?_⟩
  · simp
  · simp

private theorem angularProjection_continuous (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ) :
    Continuous (KPMsFixedHaarDisintegration.angularProjection (nativeAtlas F ζ hζ R P S V)) := by
  apply continuous_sigma
  intro j
  exact continuous_sigmaMk.comp
    (KPMsFixedHaarDisintegration.Geometry (nativeAtlas F ζ hζ R P S V) j).atlas.continuous_projection

private theorem pinned_chart_shape (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y) :
    ∃ s : KPMsFixedHaarDisintegration.Spherical F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)) →
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V),
      Measurable s ∧ ContinuousOn s (KPMsFixedHaarDisintegration.cuspEnds (nativeAtlas F ζ hζ R P S V) Y) ∧
      ∀ x r, s ((nativeDisintegration F ζ hζ R P S V).chart Y hY (x,r)) =
        KPMsFixedHaarDisintegration.angularProjection _ x := by
  let A := nativeAtlas F ζ hζ R P S V
  let D := nativeDisintegration F ζ hζ R P S V
  let i : Fin A.componentCount := ⟨0, A.positive_componentCount⟩
  let j : KPMsFixedHaarDisintegration.CuspIndex A := ⟨i, ⟨0, (A.cuspAtlas i).positive_cuspCount⟩⟩
  letI : Nonempty (KPMsFixedHaarDisintegration.CrossSection A) := ⟨⟨j, Quotient.mk _ (0 : KPCuspCharts.Cross F)⟩⟩
  letI : Nonempty (Set.Ioi Y) := ⟨⟨Y+1, by simp⟩⟩
  have hE := KPMsActualNativeWeightedShapeMeasure.sphericalShell_measurable A D Y
  have he : MeasurableSet (KPMsFixedHaarDisintegration.cuspEnds A Y) := by
    apply IsOpen.measurableSet
    apply isOpen_iUnion
    intro j
    have hm : IsOpenMap (KPFiniteCuspAtlas.componentMap F ζ hζ
        (S.atlasLevel (cofinalLevel F ζ hζ V)) (A.representative j.1)) := by
      have heq : KPFiniteCuspAtlas.componentMap F ζ hζ
          (S.atlasLevel (cofinalLevel F ζ hζ V)) (A.representative j.1) =
          A.components ∘ Sigma.mk j.1 := by
        funext x
        exact (A.components_formula j.1 x).symm
      rw [heq]
      exact A.components.isOpenMap.comp isOpenMap_sigmaMk
    exact hm _ (KPFiniteAdelicCuspEnds.component_open_end F _ _ _)
  let emb := (D.chart_embedding Y hY).measurableEmbedding (D.chart_range Y hY ▸ he)
  let s := KPMsFixedHaarDisintegration.angularProjection A ∘ Prod.fst ∘ emb.invFun
  have hs : Measurable s := (angularProjection_continuous S V).measurable.comp
    (measurable_fst.comp emb.measurable_invFun)
  have hsc : ∀ x r, s (D.chart Y hY (x,r)) = KPMsFixedHaarDisintegration.angularProjection A x := by
    intro x r
    simp only [s, Function.comp_apply, emb.leftInverse_invFun (x,r)]
  refine ⟨s,hs,?_,hsc⟩
  rw [← D.chart_range Y hY, ← Set.image_univ]
  apply (D.chart_embedding Y hY).isInducing.continuousOn_image_iff.mpr
  apply ((angularProjection_continuous S V).comp continuous_fst).continuousOn.congr
  rintro ⟨z,r⟩ _
  exact hsc z r

private theorem pinned_shapeCoordinate_on_actual_frame (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (r : Set.Ioi Y) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (s : KPMsFixedHaarDisintegration.Spherical F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hsc : ∀ x r, s ((nativeDisintegration F ζ hζ R P S V).chart Y hY (x,r)) =
      KPMsFixedHaarDisintegration.angularProjection _ x)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p, KPMsFixedHaarDisintegration.logHeight (F := F) r.val))) :
    s
      (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val))) =
      (⟨j, QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F (nativeFamily F ζ hζ R P).totallyComplex
        (nativeDisintegration F ζ hζ R P S V).radial.slot ⟨r.val, lt_trans hY.1 r.property⟩)⟩ :
          KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)) := by
  let b := KPMsFixedHaarDisintegration.sectionShape F (nativeFamily F ζ hζ R P).totallyComplex
    (nativeDisintegration F ζ hζ R P S V).radial.slot ⟨r.val, lt_trans hY.1 r.property⟩
  let p₀ : KPCuspCharts.Cross F := (p.1, p.2 - b)
  have hcross : (p₀.1, p₀.2 + b) = p := by
    apply Prod.ext
    · rfl
    · exact sub_add_cancel _ _
  have hchart : (nativeDisintegration F ζ hζ R P S V).chart Y hY
      (⟨j, Quotient.mk _ p₀⟩,r) = P.projection (S.atlasLevel (cofinalLevel F ζ hζ V))
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
            ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
            KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)) := by
    rw [chart_projection S V j a ε u, ha]
    rw [(nativeDisintegration F ζ hζ R P S V).chart_formula Y hY j p₀ r]
    simp only [KPFiniteCuspAtlas.componentMap, KPCuspSiegel.projection, Quotient.lift_mk]
    change Quotient.mk _ (_, _) = Quotient.mk _ (_, _)
    rw [hcross]
    rfl
  rw [← hchart, hsc]
  dsimp only [KPMsFixedHaarDisintegration.angularProjection]
  rw [(KPMsFixedHaarDisintegration.Geometry (nativeAtlas F ζ hζ R P S V) j).atlas.projection_formula]

private theorem actual_frame_radial_rescale
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V)
    (w : NumberField.InfinitePlace F) (r : KPMsFixedHaarDisintegration.Radius)
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (t : ℝ) (ε : rootsOfUnity 3 F) (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p,t))) :
    ∃ a' : KPSmoothActualFlowData.GInfinity F,
      representative S V j * KPMsFixedHaarDisintegration.radialSection F ζ hζ w r *
        (representative S V j)⁻¹ *
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
            ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
              KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val) =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a' *
          ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
            KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val ∧
      KPMsFixedHaarDisintegration.archBasepoint F a' =
        KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
          (KPCuspCharts.toArch F (radialCross w (nativeFamily F ζ hζ R P).totallyComplex r p,
            t + KPMsFixedHaarDisintegration.logHeight (F := F) r.val)) := by
  let σ := (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
  refine ⟨archRational σ * radialArch w r * (archRational σ)⁻¹ * a, ?_,
    archBasepoint_radial_rescale σ a w (nativeFamily F ζ hζ R P).totallyComplex r p t ha⟩
  rw [show representative S V j = KPMsActualCuspSource.rationalLift F ζ hζ σ from rfl,
    radial_conjugation_split]
  have hmul := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
  simp only [hmul]
  group

private theorem pinned_shape_under_reduced_root
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (r : Set.Ioi Y) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (a₀ : NumberField.InfiniteAdeleRing F)
    (z : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F)
    (v : KPFiniteCuspAtlas.FiniteCover F ζ hζ)
    (hv : representative S V j =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (archRational (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)) * v.val)
    (hz : (((nativeAtlas F ζ hζ R P S V).representative j.1)⁻¹ * v * finiteRoot F ζ hζ z *
      v⁻¹ * ((nativeAtlas F ζ hζ R P S V).representative j.1)) ∈
        (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup)
    (s : KPMsFixedHaarDisintegration.Spherical F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hsc : ∀ x r, s ((nativeDisintegration F ζ hζ R P S V).chart Y hY (x,r)) =
      KPMsFixedHaarDisintegration.angularProjection _ x)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p, KPMsFixedHaarDisintegration.logHeight (F := F) r.val))) :
    s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (representative S V j * KPGlobalTorusFunctionData.N F ζ hζ (a₀,z) *
        (representative S V j)⁻¹ *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
            KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)))) =
    s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val))) := by
  let c := (nativeAtlas F ζ hζ R P S V).representative j.1
  let f := v * finiteRoot F ζ hζ z * v⁻¹
  have hz' : c⁻¹ * f * c ∈ (S.atlasLevel (cofinalLevel F ζ hζ V)).toOpenSubgroup := by
    dsimp only [c,f]
    convert hz using 1 <;> group
  have hu : (c⁻¹ * f * c).val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V) := by
    rw [S.level_matching (cofinalLevel F ζ hζ V)]
    exact ⟨c⁻¹ * f * c, hz', rfl⟩
  let u' : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V) :=
    ⟨(c⁻¹ * f * c).val * u.val,
      (KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)).mul_mem hu u.property⟩
  let σ := archRational (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
  let a' := σ * archRoot (complexParameter F ζ hζ a₀) * σ⁻¹ * a
  have he : ∀ g : KPMsActualAngularSource.G F ζ hζ,
      g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε =
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g :=
    Subgroup.mem_center_iff.mp
      (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩)
  have hsplit := conjugated_root_split F ζ hζ
    (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2) v hv a₀ z
  change representative S V j * _ * (representative S V j)⁻¹ = _ at hsplit
  have halg := level_frame_algebra
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (σ * archRoot (complexParameter F ζ hζ a₀) * σ⁻¹))
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) f.val c.val
    (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) u.val
    (insertion_commutes_cover F ζ hζ a f).symm he
  have hframe : representative S V j * KPGlobalTorusFunctionData.N F ζ hζ (a₀,z) *
      (representative S V j)⁻¹ *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val) =
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a' * c.val *
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u'.val := by
    rw [hsplit]
    change _ * f.val * _ = _
    rw [halg]
    dsimp only [a',u']
    rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
      (σ * archRoot (complexParameter F ζ hζ a₀) * σ⁻¹) a]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have ha' := archBasepoint_rational_conjugated_root
    (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2) a
    (complexParameter F ζ hζ a₀) p (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) ha
  rw [hframe, pinned_shapeCoordinate_on_actual_frame S V j Y hY a'
    (translateCross (complexParameter F ζ hζ a₀) p) r ε u' s hsc ha',
    pinned_shapeCoordinate_on_actual_frame S V j Y hY a p r ε u s hsc ha]
  rfl

private theorem unipotent_fiber_principal_shift
    (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ) (j : NativeCusp F ζ hζ R P S V)
    (g : G F ζ hζ) (a : KPGlobalTorusFunctionData.Adeles F) (b : F) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (representative S V j * KPGlobalTorusFunctionData.N F ζ hζ
        (a + algebraMap F (KPGlobalTorusFunctionData.Adeles F) b) *
        (representative S V j)⁻¹ * g) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (representative S V j * KPGlobalTorusFunctionData.N F ζ hζ a *
          (representative S V j)⁻¹ * g) := by
  rw [add_comm a, KPGlobalTorusFunctionData.N_add]
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  have hr : representative S V j ∈
      KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := by
    unfold representative KPMsActualCuspSource.rationalLift
    exact ⟨KPRationalAdelicSplitting.rationalPGLQuotient F _, rfl⟩
  have hn : KPGlobalTorusFunctionData.N F ζ hζ
      (algebraMap F (KPGlobalTorusFunctionData.Adeles F) b) ∈
        KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := by
    refine ⟨KPRationalAdelicSplitting.rationalPGLQuotient F (KubotaRankTwo.n F b), ?_⟩
    rw [KPRationalAdelicSplitting.rationalPGLHom_mk]
    unfold KPGlobalTorusFunctionData.N
    congr 1
    rw [← KPRationalAdelicSplitting.N_rational F ζ hζ b]
    rfl
  have hmem := (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).mul_mem
    ((KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).mul_mem hr hn)
    ((KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).inv_mem hr)
  convert (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).inv_mem hmem using 1 <;> group

private theorem actual_finite_root_shape_invariant
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (r : Set.Ioi Y) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (n : KPGlobalTorusFunctionData.Adeles F)
    (s : KPMsFixedHaarDisintegration.Spherical F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hsc : ∀ z r, s ((nativeDisintegration F ζ hζ R P S V).chart Y hY (z,r)) =
      KPMsFixedHaarDisintegration.angularProjection _ z)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p, KPMsFixedHaarDisintegration.logHeight (F := F) r.val))) :
    s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (representative S V j * KPGlobalTorusFunctionData.N F ζ hζ n *
        (representative S V j)⁻¹ *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
            KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)))) =
    s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val))) := by
  obtain ⟨v,hv⟩ := rationalLift_split F ζ hζ
    (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
  obtain ⟨b,hb⟩ := canonical_finite_root_reduction F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)) v
    ((nativeAtlas F ζ hζ R P S V).representative j.1) n.2
  have hshift := unipotent_fiber_principal_shift S V j
    (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
      ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)
    (n - algebraMap F (KPGlobalTorusFunctionData.Adeles F) b) b
  simp only [sub_add_cancel] at hshift
  rw [hshift]
  have hn : n - algebraMap F (KPGlobalTorusFunctionData.Adeles F) b =
      ((n - algebraMap F (KPGlobalTorusFunctionData.Adeles F) b).1,
        n.2 - algebraMap F (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers F) F) b) := by
    apply Prod.ext <;> rfl
  rw [hn]
  exact pinned_shape_under_reduced_root S V j Y hY a p r ε u _ _ v hv hb s hsc ha

private theorem pinned_shape_unipotent_actual_domain
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (g : KPMsActualAngularSource.G F ζ hζ)
    (hg : g ∈ fullDomain S V j Y)
    (n : KPGlobalTorusFunctionData.Adeles F)
    (s : KPMsFixedHaarDisintegration.Spherical F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hsc : ∀ z r, s ((nativeDisintegration F ζ hζ R P S V).chart Y hY (z,r)) =
      KPMsFixedHaarDisintegration.angularProjection _ z) :
    s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (representative S V j * KPGlobalTorusFunctionData.N F ζ hζ n *
        (representative S V j)⁻¹ * g))) =
      s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) := by
  obtain ⟨a,p,t,ε,u,ht,ha,rfl⟩ := hg
  have hd : 0 < (2 : ℝ) * (KPCuspLogShape.dimension F : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex))
  have hr : Y < Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
    apply (Real.log_lt_iff_lt_exp hY.1).mp
    simpa only [mul_comm] using (div_lt_iff₀ hd).mp ht
  let r : Set.Ioi Y := ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),hr⟩
  have hlog : KPMsFixedHaarDisintegration.logHeight (F := F) r.val = t := by
    unfold KPMsFixedHaarDisintegration.logHeight
    rw [Real.log_exp, mul_div_cancel_left₀ _ hd.ne']
  apply actual_finite_root_shape_invariant S V j Y hY a p r ε u n s hsc
  rwa [hlog]

 def fixedRadiusDomain
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ) (Y : ℝ)
    (r₀ : KPMsFixedHaarDisintegration.Radius) :
    Set (KPMsActualAngularSource.NormOne F ζ hζ (nativeDatum F ζ hζ)) :=
  ⋃ j : NativeCusp F ζ hζ R P S V,
    {g | representative S V j *
      KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (nativeDisintegration F ζ hζ R P S V).radial.slot r₀ * g.val ∈ fullDomain S V j Y}

private theorem fixedRadiusDomain_isOpen
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ) (Y : ℝ)
    (r₀ : KPMsFixedHaarDisintegration.Radius) : IsOpen (fixedRadiusDomain S V Y r₀) := by
  let : IsTopologicalGroup (KPMsActualAngularSource.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  apply isOpen_iUnion
  intro j
  exact (nativeDomainOpen F ζ hζ R P S V j Y).preimage (show Continuous (fun g :
    KPMsActualAngularSource.NormOne F ζ hζ (nativeDatum F ζ hζ) =>
      representative S V j * KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (nativeDisintegration F ζ hζ R P S V).radial.slot r₀ * g.val) from
          (continuous_const (y := representative S V j *
            KPMsFixedHaarDisintegration.radialSection F ζ hζ
              (nativeDisintegration F ζ hζ R P S V).radial.slot r₀)).mul continuous_subtype_val)

 theorem fixedRadiusDomain_right_level
    (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ) (Y : ℝ)
    (r₀ : KPMsFixedHaarDisintegration.Radius) (g : NormOne F ζ hζ (nativeDatum F ζ hζ))
    (hg : g ∈ fixedRadiusDomain S V Y r₀)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)) :
    ∃ h : NormOne F ζ hζ (nativeDatum F ζ hζ),
      h.val = g.val * u.val ∧ h ∈ fixedRadiusDomain S V Y r₀ := by
  have hn : KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ)
      (g.val * u.val) = 1 := by
    rw [KPShift81CoherentLevel.norm_right_level F ζ hζ V, g.property]
  refine ⟨⟨g.val * u.val,hn⟩,rfl,?_⟩
  obtain ⟨j,a,p,t,ε,v,ht,ha,he⟩ := Set.mem_iUnion.mp hg
  refine Set.mem_iUnion.mpr ⟨j,a,p,t,ε,v*u,ht,ha,?_⟩
  simp only [Subgroup.coe_mul]
  rw [← mul_assoc, he]
  group

 def fixedRadius_right_homeomorph
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ) (Y : ℝ)
    (r₀ : KPMsFixedHaarDisintegration.Radius)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)) :
    fixedRadiusDomain S V Y r₀ ≃ₜ fixedRadiusDomain S V Y r₀ := by
  let : IsTopologicalGroup (KPMsActualAngularSource.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let trans (v : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
      (g : fixedRadiusDomain S V Y r₀) : fixedRadiusDomain S V Y r₀ :=
    ⟨(fixedRadiusDomain_right_level S V Y r₀ g.val g.property v).choose,
      (fixedRadiusDomain_right_level S V Y r₀ g.val g.property v).choose_spec.2⟩
  have hval (v) (g : fixedRadiusDomain S V Y r₀) :
      (trans v g).val.val = g.val.val * v.val :=
    (fixedRadiusDomain_right_level S V Y r₀ g.val g.property v).choose_spec.1
  have hcont (v) : Continuous (trans v) := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun g => (trans v g).val.val)
    simp_rw [hval]
    exact (continuous_subtype_val.comp continuous_subtype_val).mul continuous_const
  exact {
    toFun := trans u
    invFun := trans u⁻¹
    left_inv := fun g => by
      apply Subtype.ext; apply Subtype.ext
      rw [hval,hval]; simp
    right_inv := fun g => by
      apply Subtype.ext; apply Subtype.ext
      rw [hval,hval]; simp
    continuous_toFun := hcont u
    continuous_invFun := hcont u⁻¹ }

private theorem fixedRadius_right_homeomorph_val
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ) (Y : ℝ)
    (r₀ : KPMsFixedHaarDisintegration.Radius)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (g : fixedRadiusDomain S V Y r₀) :
    (fixedRadius_right_homeomorph S V Y r₀ u g).val.val = g.val.val * u.val :=
  (fixedRadiusDomain_right_level S V Y r₀ g.val g.property u).choose_spec.1

 def angular_left_homeomorph
    (D : KPMsActualAngularSource.Iwasawa F ζ hζ)
    (y : Fˣ) (n : KPGlobalTorusFunctionData.Adeles F) :
    KPMsActualAngularSource.NormOne F ζ hζ D ≃ₜ
      KPMsActualAngularSource.NormOne F ζ hζ D := by
  let : IsTopologicalGroup (KPMsActualAngularSource.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  exact (Homeomorph.mulLeft (((KPGlobalTorusFunctionData.s F ζ hζ y).val *
    KPGlobalTorusFunctionData.N F ζ hζ n) : KPMsActualAngularSource.G F ζ hζ)).subtype (by
      intro g
      change _ ↔ KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
        (((KPGlobalTorusFunctionData.s F ζ hζ y).val * KPGlobalTorusFunctionData.N F ζ hζ n) * g) = 1
      rw [KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul,
        KPGlobalTorusBorelTwistCompatibility.delta_rational,one_mul])

private theorem fixedRadius_angular_quotient_open
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ) (Y : ℝ)
    (r₀ : KPMsFixedHaarDisintegration.Radius) :
    IsOpenMap (fun g : fixedRadiusDomain S V Y r₀ =>
      (Quotient.mk _ g.val : KPMsActualAngularSource.Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V))) := by
  let E := fixedRadiusDomain S V Y r₀
  let q : KPMsActualAngularSource.NormOne F ζ hζ (nativeDatum F ζ hζ) →
      KPMsActualAngularSource.Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) := Quotient.mk _
  intro O hO
  apply isOpen_coinduced.mpr
  change IsOpen (q ⁻¹' ((fun g : E => q g.val) '' O))
  have heq : q ⁻¹' ((fun g : E => q g.val) '' O) =
      ⋃ (y : Fˣ) (n : KPGlobalTorusFunctionData.Adeles F)
        (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
      angular_left_homeomorph (nativeDatum F ζ hζ) y n ''
        (Subtype.val '' (fixedRadius_right_homeomorph S V Y r₀ u '' O)) := by
    ext b
    constructor
    · rintro ⟨a,ha,hq⟩
      have hrel := (KPMsActualAngularFixedRadiusDomainSource.angular_eqvgen_iff (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) a.val b).mp (Quotient.exact hq)
      obtain ⟨y,n,u,hb⟩ := hrel
      refine Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨u,?_⟩⟩⟩
      refine ⟨(fixedRadius_right_homeomorph S V Y r₀ u a).val,
        ⟨_,⟨a,ha,rfl⟩,rfl⟩,?_⟩
      apply Subtype.ext
      change ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
        KPGlobalTorusFunctionData.N F ζ hζ n) *
          (fixedRadius_right_homeomorph S V Y r₀ u a).val.val = b.val
      rw [fixedRadius_right_homeomorph_val]
      exact (mul_assoc _ _ _).symm.trans hb.symm
    · rintro hb
      obtain ⟨y,hb⟩ := Set.mem_iUnion.mp hb
      obtain ⟨n,hb⟩ := Set.mem_iUnion.mp hb
      obtain ⟨u,hb⟩ := Set.mem_iUnion.mp hb
      obtain ⟨c,⟨d,⟨a,ha,rfl⟩,rfl⟩,rfl⟩ := hb
      refine ⟨a,ha,Quotient.sound (Relation.EqvGen.rel _ _ ⟨y,n,u,?_⟩)⟩
      change ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
        KPGlobalTorusFunctionData.N F ζ hζ n) *
          (fixedRadius_right_homeomorph S V Y r₀ u a).val.val = _
      rw [fixedRadius_right_homeomorph_val]
      exact (mul_assoc _ _ _).symm
  rw [heq]
  apply isOpen_iUnion
  intro y
  apply isOpen_iUnion
  intro n
  apply isOpen_iUnion
  intro u
  exact (angular_left_homeomorph (nativeDatum F ζ hζ) y n).isOpenMap _
    ((fixedRadiusDomain_isOpen S V Y r₀).isOpenMap_subtype_val _
      ((fixedRadius_right_homeomorph S V Y r₀ u).isOpenMap _ hO))

private theorem fixed_radius_shape_angular_relation
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (r₀ : KPMsFixedHaarDisintegration.Radius)
    (g h : KPMsActualAngularSource.NormOne F ζ hζ (nativeDatum F ζ hζ))
    (hg : representative S V j *
      KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (nativeDisintegration F ζ hζ R P S V).radial.slot r₀ * g.val ∈ fullDomain S V j Y)
    (y : Fˣ) (n : KPGlobalTorusFunctionData.Adeles F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (he : h.val = ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ n) * g.val * u.val)
    (s : KPMsFixedHaarDisintegration.Spherical F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hsc : ∀ z r, s ((nativeDisintegration F ζ hζ R P S V).chart Y hY (z,r)) =
      KPMsFixedHaarDisintegration.angularProjection _ z) :
    s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ
        (nativeDisintegration F ζ hζ R P S V).radial.slot r₀ * h.val))) =
      s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPMsFixedHaarDisintegration.radialSection F ζ hζ
          (nativeDisintegration F ζ hζ R P S V).radial.slot r₀ * g.val))) := by
  let B := (nativeDisintegration F ζ hζ R P S V).radial
  let t := KPGlobalTorusFunctionData.torusArchChart F ζ hζ
    (KPMsFixedHaarDisintegration.positiveSlots F B.slot r₀)
  let n' := (KPGlobalTorusFunctionData.p F ζ hζ t : KPGlobalTorusFunctionData.Adeles F) * n
  have halg : KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r₀ * h.val =
      (KPGlobalTorusFunctionData.s F ζ hζ y).val *
        (KPGlobalTorusFunctionData.N F ζ hζ n' *
          (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r₀ * g.val)) * u.val :=
    by
      have hn := ActualBorelRetraction.torus_conjugates_root F ζ hζ t n
      rw [he]
      dsimp only [n']
      rw [← hn]
      have hc := KPMsActualAngularFixedRadiusRelationSource.radial_s_commute B r₀ y
      change Commute t.val (KPGlobalTorusFunctionData.s F ζ hζ y).val at hc
      change t.val * _ = _
      calc
        _ = t.val * (KPGlobalTorusFunctionData.s F ζ hζ y).val *
            (KPGlobalTorusFunctionData.N F ζ hζ n * g.val * u.val) := by group
        _ = _ := by rw [hc.eq]; change _ = (KPGlobalTorusFunctionData.s F ζ hζ y).val * (t.val * KPGlobalTorusFunctionData.N F ζ hζ n * t.val⁻¹ * (t.val * g.val)) * u.val; group
  change s (P.projection _ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
    (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r₀ * h.val))) = _
  rw [halg, spherical_projection_right_level S V, quotientMap_left_s]
  have hinv := pinned_shape_unipotent_actual_domain S V j Y hY
    (representative S V j *
      KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r₀ * g.val) hg n' s hsc
  have heq : representative S V j * KPGlobalTorusFunctionData.N F ζ hζ n' *
      (representative S V j)⁻¹ *
        (representative S V j *
          KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r₀ * g.val) =
      representative S V j * (KPGlobalTorusFunctionData.N F ζ hζ n' *
        (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r₀ * g.val)) := by group
  rw [heq] at hinv
  simp only [representative, mul_assoc, quotientMap_left_rational] at hinv
  exact hinv

 def correctShape (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ) :
    KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) :=
  fun ω => ⟨ω.1, ω.2 - QuotientAddGroup.mk
    (KPMsFixedHaarDisintegration.sectionShape F (nativeFamily F ζ hζ R P).totallyComplex
      (nativeDisintegration F ζ hζ R P S V).radial.slot (cuspOffset F ζ hζ R P S V ω.1))⟩

private theorem correctShape_continuous (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ) :
    Continuous (correctShape S V) := by
  apply continuous_sigma
  intro j
  change Continuous (fun a => (⟨j, a - QuotientAddGroup.mk
    (KPMsFixedHaarDisintegration.sectionShape F (nativeFamily F ζ hζ R P).totallyComplex
      (nativeDisintegration F ζ hζ R P S V).radial.slot (cuspOffset F ζ hζ R P S V j))⟩ :
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)))
  apply continuous_sigmaMk.comp
  apply continuous_id.sub
  exact continuous_const (y := (QuotientAddGroup.mk
    (KPMsFixedHaarDisintegration.sectionShape F (nativeFamily F ζ hζ R P).totallyComplex
      (nativeDisintegration F ζ hζ R P S V).radial.slot (cuspOffset F ζ hζ R P S V j)) :
        KPCuspCharts.Base F (nativeFamily F ζ hζ R P).totallyComplex
          (KPMsFixedHaarDisintegration.Parabolic (nativeAtlas F ζ hζ R P S V) j).E
          (KPMsFixedHaarDisintegration.Parabolic (nativeAtlas F ζ hζ R P S V) j).integralUnits))

private theorem corrected_chart_formula (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (r : Set.Ioi Y) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (s : KPMsFixedHaarDisintegration.Spherical F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hsc : ∀ x r, s ((nativeDisintegration F ζ hζ R P S V).chart Y hY (x,r)) =
      KPMsFixedHaarDisintegration.angularProjection _ x)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a = KPCuspSiegel.action F
      (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
      (KPCuspCharts.toArch F (p, KPMsFixedHaarDisintegration.logHeight (F := F) r.val))) :
    correctShape S V (s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V))
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
            KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)))) =
      (⟨j, QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F
        (nativeFamily F ζ hζ R P).totallyComplex (nativeDisintegration F ζ hζ R P S V).radial.slot
        ⟨(cuspOffset F ζ hζ R P S V j).val * r.val,
          mul_pos (cuspOffset F ζ hζ R P S V j).property (lt_trans hY.1 r.property)⟩)⟩ :
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)) := by
  rw [pinned_shapeCoordinate_on_actual_frame S V j Y hY a p r ε u s hsc ha]
  simp only [correctShape]
  congr 1
  rw [← QuotientAddGroup.mk_sub]
  congr 1
  have hh := sectionShape_mul (nativeFamily F ζ hζ R P).totallyComplex
    (nativeDisintegration F ζ hζ R P S V).radial.slot
    (cuspOffset F ζ hζ R P S V j) (⟨r.val, lt_trans hY.1 r.property⟩ : KPMsFixedHaarDisintegration.Radius)
  rw [hh]
  abel

private theorem source_recovery
    (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (rb : KPMsFixedHaarDisintegration.Radius)
    (hrb : ∀ j : NativeCusp F ζ hζ R P S V, Y < rb.val / (cuspOffset F ζ hζ R P S V j).val)
    (s : KPMsFixedHaarDisintegration.Spherical F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hsc : ∀ x r, s ((nativeDisintegration F ζ hζ R P S V).chart Y hY (x,r)) =
      KPMsFixedHaarDisintegration.angularProjection _ x)
    (j : NativeCusp F ζ hζ R P S V)
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F) (t : ℝ)
    (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V))
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a = KPCuspSiegel.action F
      (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
      (KPCuspCharts.toArch F (p,t))) :
    let frame := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
      ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val
    let g : NormOne F ζ hζ (nativeDatum F ζ hζ) :=
      ⟨framedNormalization F ζ hζ (nativeDatum F ζ hζ)
        (nativeDisintegration F ζ hζ R P S V).radial (representative S V j) frame,
        (framedNormalization_normOne_continuous F ζ hζ (nativeDatum F ζ hζ)
          (nativeDisintegration F ζ hζ R P S V).radial (representative S V j)).1 _⟩
    g ∈ fixedRadiusDomain S V Y rb ∧
      correctShape S V (s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V))
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
          (KPMsFixedHaarDisintegration.radialSection F ζ hζ
            (nativeDisintegration F ζ hζ R P S V).radial.slot rb * g.val)))) =
      (⟨j, QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F
        (nativeFamily F ζ hζ R P).totallyComplex (nativeDisintegration F ζ hζ R P S V).radial.slot
        ⟨(cuspOffset F ζ hζ R P S V j).val * Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),
          mul_pos (cuspOffset F ζ hζ R P S V j).property (Real.exp_pos _)⟩)⟩ :
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)) := by
  intro frame g
  let B := (nativeDisintegration F ζ hζ R P S V).radial
  let c := cuspOffset F ζ hζ R P S V j
  let ra : KPMsFixedHaarDisintegration.Radius :=
    ⟨c.val * Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t), mul_pos c.property (Real.exp_pos _)⟩
  let d : KPMsFixedHaarDisintegration.Radius := ⟨rb.val / ra.val, div_pos rb.property ra.property⟩
  have hd : (⟨d.val * ra.val, mul_pos d.property ra.property⟩ : KPMsFixedHaarDisintegration.Radius) = rb := by
    apply Subtype.ext
    exact div_mul_cancel₀ _ ra.property.ne'
  have hrad : framedRadius F ζ hζ (nativeDatum F ζ hζ) (representative S V j) frame = ra := by
    apply Subtype.ext
    exact FrameNorm.actual_frame_norm_coherent F ζ hζ R P S V j a p t ε u ha
  have hm : KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot d =
      KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot rb *
        (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot ra)⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    rw [← B.section_mul, hd]
  obtain ⟨a',he,ha'⟩ := actual_frame_radial_rescale S V j B.slot d a p t ε u ha
  have halg : representative S V j * KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot rb * g.val =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a' *
        ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val := by
    dsimp only [g, framedNormalization]
    rw [hrad, ← he, hm]
    dsimp only [frame, B]
    group
  have hdim : 0 < (2 : ℝ) * (KPCuspLogShape.dimension F : ℝ) := by
    exact mul_pos (by norm_num) (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex))
  let r : Set.Ioi Y := ⟨rb.val / c.val,hrb j⟩
  have hlog : t + KPMsFixedHaarDisintegration.logHeight (F := F) d.val =
      KPMsFixedHaarDisintegration.logHeight (F := F) r.val := by
    have h1 : Real.log d.val = Real.log rb.val - Real.log ra.val :=
      Real.log_div rb.property.ne' ra.property.ne'
    have h2 : Real.log ra.val = Real.log c.val + 2 * (KPCuspLogShape.dimension F : ℝ) * t := by
      dsimp only [ra]
      rw [Real.log_mul c.property.ne' (Real.exp_pos _).ne', Real.log_exp]
    unfold KPMsFixedHaarDisintegration.logHeight
    rw [h1,h2]
    change _ = Real.log (rb.val / c.val) / _
    rw [Real.log_div rb.property.ne' c.property.ne']
    apply (eq_div_iff hdim.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hdim.ne']
    ring
  have ht' : KPMsFixedHaarDisintegration.logHeight (F := F) Y <
      t + KPMsFixedHaarDisintegration.logHeight (F := F) d.val := by
    rw [hlog]
    exact div_lt_div_of_pos_right (Real.log_lt_log hY.1 r.property) hdim
  refine ⟨Set.mem_iUnion.mpr ⟨j,?_⟩,?_⟩
  · change representative S V j * KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot rb * g.val ∈ fullDomain S V j Y
    rw [halg]
    exact ⟨a',radialCross B.slot (nativeFamily F ζ hζ R P).totallyComplex d p,
      t + KPMsFixedHaarDisintegration.logHeight (F := F) d.val,ε,u,ht',ha',rfl⟩
  · have hdrop := quotientMap_left_rational
      (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot rb * g.val)
    change KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (representative S V j * _) = _ at hdrop
    have hqa := congrArg (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) halg
    rw [mul_assoc, hdrop] at hqa
    change correctShape S V (s (P.projection _ (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot rb * g.val)))) = _
    rw [hqa]
    rw [hlog] at ha'
    rw [corrected_chart_formula S V j Y hY a' (radialCross B.slot (nativeFamily F ζ hζ R P).totallyComplex d p) r ε u s hsc ha']
    have hcr : (⟨c.val * r.val, mul_pos c.property (lt_trans hY.1 r.property)⟩ : KPMsFixedHaarDisintegration.Radius) = rb := by
      apply Subtype.ext
      exact mul_div_cancel₀ _ c.property.ne'
    change (⟨j, QuotientAddGroup.mk (p.2 + KPMsFixedHaarDisintegration.sectionShape F _ B.slot d -
      KPMsFixedHaarDisintegration.sectionShape F _ B.slot
        ⟨c.val * r.val, mul_pos c.property (lt_trans hY.1 r.property)⟩)⟩ :
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)) = _
    rw [hcr]
    congr 2
    have hh := sectionShape_mul (nativeFamily F ζ hζ R P).totallyComplex B.slot d ra
    rw [hd] at hh
    rw [hh]
    abel

private theorem fixed_shape_continuous
    (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (rb : KPMsFixedHaarDisintegration.Radius)
    (s : KPMsFixedHaarDisintegration.Spherical F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ V)) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hs : ContinuousOn s (KPMsFixedHaarDisintegration.cuspEnds (nativeAtlas F ζ hζ R P S V) Y)) :
    Continuous (fun g : fixedRadiusDomain S V Y rb =>
      correctShape S V (s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V))
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
          (KPMsFixedHaarDisintegration.radialSection F ζ hζ (nativeDisintegration F ζ hζ R P S V).radial.slot rb * g.val.val))))) := by
  apply (correctShape_continuous S V).comp
  change Continuous (Set.domRestrict (fixedRadiusDomain S V Y rb) (fun g : NormOne F ζ hζ (nativeDatum F ζ hζ) =>
    s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ (nativeDisintegration F ζ hζ R P S V).radial.slot rb * g.val)))))
  apply continuousOn_iff_continuous_domRestrict.mp
  apply hs.comp (((P.continuous _).comp continuous_quotient_mk').comp
    (continuous_const.mul continuous_subtype_val)).continuousOn
  intro g hg
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hg
  have hx := nativeDomainProjects F ζ hζ R P S V j Y _ hj
  have hdrop := quotientMap_left_rational
    (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
    (KPMsFixedHaarDisintegration.radialSection F ζ hζ (nativeDisintegration F ζ hζ R P S V).radial.slot rb * g.val)
  change KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (representative S V j * _) = _ at hdrop
  rw [mul_assoc,hdrop] at hx
  exact Set.mem_iUnion.mpr ⟨j,hx⟩

theorem fixed_radius_shape_descent
    (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y)
    (rb : KPMsFixedHaarDisintegration.Radius)
    (hrb : ∀ j : NativeCusp F ζ hζ R P S V, Y < rb.val / (cuspOffset F ζ hζ R P S V j).val) :
    ∃ shape : Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) →
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V),
      Measurable shape ∧
      ∀ (j : NativeCusp F ζ hζ R P S V) (a : KPSmoothActualFlowData.GInfinity F)
        (p : KPCuspCharts.Cross F) (t : ℝ) (ε : rootsOfUnity 3 F)
        (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
      KPMsFixedHaarDisintegration.archBasepoint F a = KPCuspSiegel.action F
        (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2) (KPCuspCharts.toArch F (p,t)) →
      let frame := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val
      shape (Quotient.mk _ (⟨framedNormalization F ζ hζ (nativeDatum F ζ hζ)
        (nativeDisintegration F ζ hζ R P S V).radial (representative S V j) frame,
        (framedNormalization_normOne_continuous F ζ hζ (nativeDatum F ζ hζ)
          (nativeDisintegration F ζ hζ R P S V).radial (representative S V j)).1 _⟩ :
        NormOne F ζ hζ (nativeDatum F ζ hζ))) =
      (⟨j, QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F
        (nativeFamily F ζ hζ R P).totallyComplex (nativeDisintegration F ζ hζ R P S V).radial.slot
        ⟨(cuspOffset F ζ hζ R P S V j).val * Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),
          mul_pos (cuspOffset F ζ hζ R P S V j).property (Real.exp_pos _)⟩)⟩ :
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)) := by
  letI : BorelSpace (Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)) := ⟨rfl⟩
  obtain ⟨s,hs,hscnt,hsc⟩ := pinned_chart_shape S V Y hY
  let E := fixedRadiusDomain S V Y rb
  let q : E → Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) := fun g => Quotient.mk _ g.val
  let f : E → KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) := fun g =>
    correctShape S V (s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPMsFixedHaarDisintegration.radialSection F ζ hζ (nativeDisintegration F ζ hζ R P S V).radial.slot rb * g.val.val))))
  have hfi : ∀ a b : E, q a = q b → f a = f b := by
    intro a b hab
    obtain ⟨y,n,u,he⟩ := (KPMsActualAngularFixedRadiusDomainSource.angular_eqvgen_iff
      (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) a.val b.val).mp (Quotient.exact hab)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp a.property
    exact congrArg (correctShape S V) (fixed_radius_shape_angular_relation S V j Y hY rb a.val b.val hj y n u he s hsc).symm
  have hf : Continuous f := fixed_shape_continuous S V Y hY rb s hscnt
  have hqo : IsOpenMap q := fixedRadius_angular_quotient_open S V Y rb
  let Z := Set.range q
  have hZ : IsOpen Z := by simpa only [Set.image_univ] using hqo Set.univ isOpen_univ
  let qr : E → Z := fun a => ⟨q a,Set.mem_range_self a⟩
  have hqc : Continuous qr := (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
  have hqs : Function.Surjective qr := by rintro ⟨v,a,rfl⟩; exact ⟨a,rfl⟩
  let tr : Z → KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) := fun v => f (Classical.choose v.property)
  have htr : ∀ a, tr (qr a) = f a := fun a => hfi _ a (Classical.choose_spec (qr a).property)
  have hqro : IsOpenMap qr := hqo.codRestrict _
  have htc : Continuous tr := (hqro.isQuotientMap hqc hqs).continuous_iff.mpr (by
    change Continuous (tr ∘ qr)
    have hh : tr ∘ qr = f := funext htr
    rw [hh]
    exact hf)
  let i : Fin (nativeAtlas F ζ hζ R P S V).componentCount := ⟨0,(nativeAtlas F ζ hζ R P S V).positive_componentCount⟩
  let j₀ : NativeCusp F ζ hζ R P S V := ⟨i,⟨0,((nativeAtlas F ζ hζ R P S V).cuspAtlas i).positive_cuspCount⟩⟩
  let ω₀ : KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) := ⟨j₀,QuotientAddGroup.mk 0⟩
  let shape : Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) := fun ω => if h : ω ∈ Z then tr ⟨ω,h⟩ else ω₀
  have hshape : Measurable shape := htc.measurable.dite measurable_const hZ.measurableSet
  refine ⟨shape,hshape,?_⟩
  intro j a p t ε u ha
  have hg := source_recovery S V Y hY rb hrb s hsc j a p t ε u ha
  let frame := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
    ((nativeAtlas F ζ hζ R P S V).representative j.1).val * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val
  let g : NormOne F ζ hζ (nativeDatum F ζ hζ) := ⟨framedNormalization F ζ hζ (nativeDatum F ζ hζ)
    (nativeDisintegration F ζ hζ R P S V).radial (representative S V j) frame,
    (framedNormalization_normOne_continuous F ζ hζ (nativeDatum F ζ hζ)
      (nativeDisintegration F ζ hζ R P S V).radial (representative S V j)).1 _⟩
  let e : E := ⟨g,hg.1⟩
  change (if h : q e ∈ Z then tr ⟨q e,h⟩ else ω₀) = _
  rw [dif_pos (Set.mem_range_self e)]
  exact (htr e).trans hg.2

end Proof

theorem native_shape_descent :
    ∃ shape : ∀ V : Level F ζ hζ,
      Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) →
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V),
      (∀ V, Measurable (shape V)) ∧
      ∀ (V : Level F ζ hζ) (j : NativeCusp F ζ hζ R P S V) (Y : ℝ),
        OffsetAdmissible F ζ hζ R P S V Y →
        ∀ (x : KPSmoothLocalQuotientCharts.X F ζ hζ),
          x ∈ cuspShell F ζ hζ R P S V j Y →
        ∀ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
          (t : ℝ) (ε : rootsOfUnity 3 F)
          (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
          actualFrame F ζ hζ R P S V j Y x =
            KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
              ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
                KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val →
          KPMsFixedHaarDisintegration.archBasepoint F a =
            KPCuspSiegel.action F
              (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
              (KPCuspCharts.toArch F (p,t)) →
          shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)
            (fullCoordinate F ζ hζ R P S V j Y x)) =
              (⟨j, QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F
                (nativeFamily F ζ hζ R P).totallyComplex
                (nativeDisintegration F ζ hζ R P S V).radial.slot
                ⟨(cuspOffset F ζ hζ R P S V j).val *
                    Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),
                  mul_pos (cuspOffset F ζ hζ R P S V j).property (Real.exp_pos _)⟩)⟩ :
                KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)) := by
  have hex : ∀ V : Level F ζ hζ, ∃ shape : Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V),
      Measurable shape ∧ ∀ (j : NativeCusp F ζ hζ R P S V) (Y : ℝ),
        OffsetAdmissible F ζ hζ R P S V Y →
        ∀ (x : KPSmoothLocalQuotientCharts.X F ζ hζ), x ∈ cuspShell F ζ hζ R P S V j Y →
        ∀ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F) (t : ℝ) (ε : rootsOfUnity 3 F)
          (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
          actualFrame F ζ hζ R P S V j Y x = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
            ((nativeAtlas F ζ hζ R P S V).representative j.1).val * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val →
          KPMsFixedHaarDisintegration.archBasepoint F a = KPCuspSiegel.action F
            (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2) (KPCuspCharts.toArch F (p,t)) →
          shape (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) (fullCoordinate F ζ hζ R P S V j Y x)) =
            (⟨j, QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F
              (nativeFamily F ζ hζ R P).totallyComplex (nativeDisintegration F ζ hζ R P S V).radial.slot
              ⟨(cuspOffset F ζ hζ R P S V j).val * Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),
                mul_pos (cuspOffset F ζ hζ R P S V j).property (Real.exp_pos _)⟩)⟩ :
              KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)) := by
    intro V
    let Y := Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * (nativeAtlas F ζ hζ R P S V).threshold)
    have hd : 0 < (2 : ℝ) * (KPCuspLogShape.dimension F : ℝ) := by
      exact mul_pos (by norm_num) (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex))
    have hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S V) Y := by
      refine ⟨Real.exp_pos _,?_⟩
      change _ ≤ Real.log (Real.exp _) / _
      rw [Real.log_exp, mul_div_cancel_left₀ _ hd.ne']
    let rb : KPMsFixedHaarDisintegration.Radius := ⟨1 + ∑ j : NativeCusp F ζ hζ R P S V,
      (cuspOffset F ζ hζ R P S V j).val * Y, by
        apply add_pos_of_pos_of_nonneg zero_lt_one
        exact Finset.sum_nonneg (fun j _ => (mul_pos (cuspOffset F ζ hζ R P S V j).property (Real.exp_pos _)).le)⟩
    have hrb : ∀ j : NativeCusp F ζ hζ R P S V, Y < rb.val / (cuspOffset F ζ hζ R P S V j).val := by
      intro j
      rw [lt_div_iff₀ (cuspOffset F ζ hζ R P S V j).property]
      have hh : (cuspOffset F ζ hζ R P S V j).val * Y ≤
          ∑ k : NativeCusp F ζ hζ R P S V, (cuspOffset F ζ hζ R P S V k).val * Y :=
        Finset.single_le_sum (fun k _ => (mul_pos (cuspOffset F ζ hζ R P S V k).property (Real.exp_pos _)).le) (Finset.mem_univ j)
      dsimp only [rb]
      rw [mul_comm Y]
      linarith
    obtain ⟨shape,hs,hframe⟩ := fixed_radius_shape_descent S V Y hY rb hrb
    refine ⟨shape,hs,?_⟩
    intro j Z hZ x hx a p t ε u he ha
    have hh := hframe j a p t ε u ha
    change shape (Quotient.mk _ _) = _
    simpa only [fullCoordinate, fullToLevel_mk, representative, he] using hh
  choose shape hs hframe using hex
  exact ⟨shape,hs,hframe⟩

structure NativeShapeData where
  shape : ∀ V : Level F ζ hζ,
      Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) →
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)
  specification :
    (∀ V, Measurable (shape V)) ∧
    ∀ (V : Level F ζ hζ) (j : NativeCusp F ζ hζ R P S V) (Y : ℝ),
      OffsetAdmissible F ζ hζ R P S V Y →
      ∀ (x : KPSmoothLocalQuotientCharts.X F ζ hζ),
        x ∈ cuspShell F ζ hζ R P S V j Y →
      ∀ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
        (t : ℝ) (ε : rootsOfUnity 3 F)
        (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
        actualFrame F ζ hζ R P S V j Y x =
          KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
            ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
              KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val →
        KPMsFixedHaarDisintegration.archBasepoint F a =
          KPCuspSiegel.action F
            (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
            (KPCuspCharts.toArch F (p,t)) →
        shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)
          (fullCoordinate F ζ hζ R P S V j Y x)) =
            (⟨j, QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F
              (nativeFamily F ζ hζ R P).totallyComplex
              (nativeDisintegration F ζ hζ R P S V).radial.slot
              ⟨(cuspOffset F ζ hζ R P S V j).val *
                  Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),
                mul_pos (cuspOffset F ζ hζ R P S V j).property (Real.exp_pos _)⟩)⟩ :
              KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))

end DedekindZetaZeroFree.KPMsNativeWeightedShapeSource.OffsetShapeDescent

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.PGLContinuity
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitExpansion
open NumberField IsDedekindDomain KPAdelicCoverRestrictedProduct
open scoped NumberField Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology
  KPAdelicCoverRestrictedProduct.pglLocalTopology
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming good_A → good_A
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming integral_iff → integral_iff
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
variable {F : Type} [Field F] [NumberField F]

private theorem restricted_coordinates_continuous
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    {X : Type*} [TopologicalSpace X]
    (f : X → RestrictedCover F ζ hζ)
    (hc : ∀ v, Continuous (fun x => f x v))
    (hu : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ S : Set (KPHilbert.Place F), Filter.cofinite ≤ Filter.principal S ∧
        ∀ y ∈ U, ∀ v ∈ S, f y v ∈ compact F ζ hζ v) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hU, hx, S, hS, hm⟩ := hu x
  let r : U → RestrictedProduct (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v)
      (fun v => (compact F ζ hζ v : Set _)) (Filter.principal S) :=
    fun y => ⟨fun v => f y.val v, hm y.val y.property⟩
  have hr : Continuous r := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi (fun v => (hc v).comp continuous_subtype_val))
  have hi := (RestrictedProduct.continuous_inclusion hS).comp hr
  have he : (fun y : U => f y.val) = fun y =>
      RestrictedProduct.inclusion _ _ hS (r y) := by
    funext y
    apply RestrictedProduct.ext
    intro v
    rfl
  change Continuous (fun y : U => RestrictedProduct.inclusion _ _ hS (r y)) at hi
  rw [← he] at hi
  exact (continuousOn_iff_continuous_domRestrict.mpr hi).continuousAt (hU.mem_nhds hx)

theorem pglA_continuous (A : SArithmeticData F) :
    Continuous (KPRationalAdelicSplitting.pglA F A.zeta12 A.primitive_zeta12) := by
  have hc (v : KPHilbert.Place F) :
      Continuous (fun y : (KPAdeles F)ˣ => KPRationalAdelicSplitting.ATuple
        F A.zeta12 A.primitive_zeta12 y v) := by
    cases v with
    | inl w =>
      exact (KPStandardLocalRootLifts.complex_A_continuous
        F A.zeta12 A.primitive_zeta12 w).comp
        (((continuous_apply w).comp continuous_fst).units_map _)
    | inr q =>
      exact (KPStandardLocalRootLifts.finite_A_continuous
        F A.zeta12 A.primitive_zeta12 q _
          (depth_admissible F A.zeta12 A.primitive_zeta12 q)).comp
        (((RestrictedProduct.continuous_eval q).comp continuous_snd).units_map _)
  have ht : Continuous (KPRationalAdelicSplitting.ATuple
      F A.zeta12 A.primitive_zeta12) := by
    apply restricted_coordinates_continuous A.zeta12 A.primitive_zeta12 _ hc
    intro x
    let p : KPFinitePlace F → Prop := fun q => ¬ Bad F q ∧
      (x : KPAdeles F).2 q ∈ q.adicCompletionIntegers F ∧
      (↑x⁻¹ : KPAdeles F).2 q ∈ q.adicCompletionIntegers F
    let S : Set (KPHilbert.Place F) := {v | match v with
      | Sum.inl _ => True | Sum.inr q => p q}
    have hp : ∀ᶠ q in Filter.cofinite, p q :=
      (show ∀ᶠ q in Filter.cofinite, ¬ Bad F q from
        Filter.eventually_cofinite.mpr (by simpa using bad_finite F)).and
        ((x : KPAdeles F).2.property.and (↑x⁻¹ : KPAdeles F).2.property)
    have hS : Filter.cofinite ≤ Filter.principal S := by
      rw [Filter.le_principal_iff]
      change ∀ᶠ v in Filter.cofinite, v ∈ S
      rw [Filter.eventually_cofinite, ← Set.finite_preimage_inl_and_inr]
      exact ⟨Set.toFinite _, by simpa [S] using Filter.eventually_cofinite.mp hp⟩
    let O : Set (KPAdeles F) := {y | ∀ q, p q → y.2 q ∈ q.adicCompletionIntegers F}
    have hO : IsOpen O :=
      (RestrictedProduct.isOpen_forall_imp_mem
        (fun q : KPFinitePlace F => Valued.isOpen_valuationSubring
          (q.adicCompletion F))).preimage continuous_snd
    let U : Set ((KPAdeles F)ˣ) := {y | (y : KPAdeles F) ∈ O ∧ (↑y⁻¹ : KPAdeles F) ∈ O}
    have hU : IsOpen U := (hO.preimage Units.continuous_val).inter
      (hO.preimage (Units.continuous_val.comp continuous_inv))
    refine ⟨U, hU, ⟨fun q hq => hq.2.1, fun q hq => hq.2.2⟩, S, hS, ?_⟩
    intro y hy v hv
    cases v with
    | inl w => exact Subgroup.mem_top _
    | inr q =>
      let u : (KPTameCompact.O F q)ˣ := {
        val := ⟨(y : KPAdeles F).2 q, (integral_iff F q _).mpr (hy.1 q hv)⟩
        inv := ⟨(↑y⁻¹ : KPAdeles F).2 q, (integral_iff F q _).mpr (hy.2 q hv)⟩
        val_inv := by apply Subtype.ext; exact congrArg (fun z : KPAdeles F => z.2 q) y.val_inv
        inv_val := by apply Subtype.ext; exact congrArg (fun z : KPAdeles F => z.2 q) y.inv_val }
      have he : Units.map (KPTameCompact.O F q).subtype u =
          Units.map (adeleEval F (Sum.inr q)).toMonoidHom y := by
        apply Units.ext
        rfl
      have hh := good_A F A.zeta12 A.primitive_zeta12 q hv.1 u
      rw [he] at hh
      exact hh
  exact QuotientGroup.continuous_mk.comp (QuotientGroup.continuous_mk.comp ht)

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShapes.SphericalCoordinateFormula
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeWeightedShapeSource.OffsetShapeFramePin
open KPMsActualAngularSource KPMsNativeOffsetMass

theorem shaped_fullCoordinate_on_cuspShell
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (S : NativeRecipe F ζ hζ R P)
    (shape : ∀ V : Level F ζ hζ,
      Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) →
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hshape : ∀ V, Measurable (shape V))
    (hframe : ∀ (V : Level F ζ hζ) (j : NativeCusp F ζ hζ R P S V) (Y : ℝ),
      OffsetAdmissible F ζ hζ R P S V Y →
      ∀ (x : KPSmoothLocalQuotientCharts.X F ζ hζ),
        x ∈ cuspShell F ζ hζ R P S V j Y →
      ∀ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
        (t : ℝ) (ε : rootsOfUnity 3 F)
        (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
        actualFrame F ζ hζ R P S V j Y x =
          KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
            ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
              KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val →
        KPMsFixedHaarDisintegration.archBasepoint F a =
          KPCuspSiegel.action F
            (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
            (KPCuspCharts.toArch F (p,t)) →
        shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)
          (fullCoordinate F ζ hζ R P S V j Y x)) =
          (⟨j, QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F
            (nativeFamily F ζ hζ R P).totallyComplex
            (nativeDisintegration F ζ hζ R P S V).radial.slot
            ⟨(cuspOffset F ζ hζ R P S V j).val *
                Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),
              mul_pos (cuspOffset F ζ hζ R P S V j).property (Real.exp_pos _)⟩)⟩ :
            KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)))
    (V : Level F ζ hζ) (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S V Y)
    (s : KPMsFixedHaarDisintegration.Spherical F ζ hζ
      (S.atlasLevel (cofinalLevel F ζ hζ V)) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hsc : ∀ z r, s ((nativeDisintegration F ζ hζ R P S V).chart
      (Y / (cuspOffset F ζ hζ R P S V j).val) (hY j) (z,r)) =
      KPMsFixedHaarDisintegration.angularProjection (nativeAtlas F ζ hζ R P S V) z)
    (x : KPSmoothLocalQuotientCharts.X F ζ hζ)
    (hx : x ∈ cuspShell F ζ hζ R P S V j Y) :
    ∃ b : KPCuspCharts.Base F (nativeFamily F ζ hζ R P).totallyComplex
      (KPMsFixedHaarDisintegration.Parabolic (nativeAtlas F ζ hζ R P S V) j).E
      (KPMsFixedHaarDisintegration.Parabolic (nativeAtlas F ζ hζ R P S V) j).integralUnits,
      s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x) = ⟨j,b⟩ ∧
      shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)
        (fullCoordinate F ζ hζ R P S V j Y x)) =
      ⟨j, b - QuotientAddGroup.mk (KPMsFixedHaarDisintegration.sectionShape F
        (nativeFamily F ζ hζ R P).totallyComplex
        (nativeDisintegration F ζ hζ R P S V).radial.slot
        (cuspOffset F ζ hζ R P S V j))⟩ := by
  have hg : KPMsActualCuspSource.AdmissibleFrame
      (H := nativeFamily F ζ hζ R P) (U := cofinalLevel F ζ hζ V)
      (S.atlasLevel (cofinalLevel F ζ hζ V)) j
      (Y / (cuspOffset F ζ hζ R P S V j).val) x
      (actualFrame F ζ hζ R P S V j Y x) := by
    rw [actualFrame, dif_pos hx.1]
    exact (Classical.choose_spec (KPMsActualCuspSource.cusp_lift_exists
      (H := nativeFamily F ζ hζ R P)
      (S.atlasLevel (cofinalLevel F ζ hζ V))
      (S.level_matching (cofinalLevel F ζ hζ V)) j _ x hx.1)).2
  obtain ⟨hq,a,p,t,ε,u,ht,ha,he⟩ := hg
  have hd : 0 < 2 * (KPCuspLogShape.dimension F : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F
      (nativeFamily F ζ hζ R P).totallyComplex))
  have hr : Y / (cuspOffset F ζ hζ R P S V j).val <
      Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
    apply (Real.log_lt_iff_lt_exp (hY j).1).mp
    exact (mul_comm t _ ▸ (div_lt_iff₀ hd).mp ht)
  let r : Set.Ioi (Y / (cuspOffset F ζ hζ R P S V j).val) :=
    ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),hr⟩
  have hl : KPMsFixedHaarDisintegration.logHeight (F := F) r.val = t := by
    change Real.log (Real.exp _) / _ = _
    rw [Real.log_exp, mul_div_cancel_left₀ _ hd.ne']
  let B := KPMsFixedHaarDisintegration.sectionShape F
    (nativeFamily F ζ hζ R P).totallyComplex
    (nativeDisintegration F ζ hζ R P S V).radial.slot
    ⟨r.val, lt_trans (hY j).1 r.property⟩
  let p₀ : KPCuspCharts.Cross F := (p.1, p.2 - B)
  have hcross : (p₀.1, p₀.2 + B) = p := by
    apply Prod.ext
    · rfl
    · exact sub_add_cancel _ _
  have hproj := FullSupportGeometry.chart_projection S V j a ε u
  rw [← he, hq] at hproj
  have hchart : (nativeDisintegration F ζ hζ R P S V).chart
      (Y / (cuspOffset F ζ hζ R P S V j).val) (hY j)
      (⟨j, Quotient.mk _ p₀⟩,r) =
      P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x := by
    rw [hproj, ha]
    rw [(nativeDisintegration F ζ hζ R P S V).chart_formula _ (hY j) j p₀ r]
    simp only [KPFiniteCuspAtlas.componentMap, KPCuspSiegel.projection, Quotient.lift_mk]
    change Quotient.mk _ (_, _) = Quotient.mk _ (_, _)
    rw [hl, hcross]
    rfl
  have hs : s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x) =
      (⟨j, QuotientAddGroup.mk (p.2 - B)⟩ :
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)) := by
    rw [← hchart, hsc]
    change (⟨j, (KPMsFixedHaarDisintegration.Geometry
      (nativeAtlas F ζ hζ R P S V) j).atlas.projection (Quotient.mk _ p₀)⟩ :
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)) = _
    rw [(KPMsFixedHaarDisintegration.Geometry
      (nativeAtlas F ζ hζ R P S V) j).atlas.projection_formula]
  refine ⟨QuotientAddGroup.mk (p.2 - B), hs, ?_⟩
  rw [hframe V j Y hY x hx a p t ε u he ha]
  have hsplit := OffsetShapeDescent.sectionShape_intrinsic_split F ζ hζ R P S V j
    (nativeDisintegration F ζ hζ R P S V).radial.slot p.2 t
  apply congrArg (fun b => (⟨j,b⟩ :
    KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)))
  change QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F
    (nativeFamily F ζ hζ R P).totallyComplex
    (nativeDisintegration F ζ hζ R P S V).radial.slot _) = _
  rw [hsplit]
  exact map_sub (QuotientAddGroup.mk' _) _ _

end DedekindZetaZeroFree.KPMsNativeWeightedShapeSource.OffsetShapeFramePin

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShapes.OffsetWeightedCoarea
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology NNReal ENNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeWeightedShapeSource.OffsetShapeCoarea

open KPMsActualAngularSource KPMsNativeOffsetMass

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming component → component
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming ends → ends
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming end_measurable → end_measurable
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass renaming pinned_cusp_lintegral → pinned_cusp_lintegral
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass renaming forward_offset_factor → forward_offset_factor
open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming toRawTransport → toRawTransport

section
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming component → component
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming ends → ends
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming end_measurable → end_measurable
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass renaming pinned_cusp_lintegral → pinned_cusp_lintegral
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass renaming forward_offset_factor → forward_offset_factor
open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming fromRawDisintegration → fromRawDisintegration
open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming toRawTransport → toRawTransport
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming actualFrame_spec → actualFrame_spec
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeFullDomain → nativeFullDomain

 def offsetTranslation (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ) :
    KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) :=
  fun ω => ⟨ω.1, ω.2 - QuotientAddGroup.mk
    (KPMsFixedHaarDisintegration.sectionShape F (nativeFamily F ζ hζ R P).totallyComplex
      (nativeDisintegration F ζ hζ R P S V).radial.slot
      (cuspOffset F ζ hζ R P S V ω.1))⟩

private theorem offsetTranslation_measurable (S : NativeRecipe F ζ hζ R P)
    (V : Level F ζ hζ) : Measurable (offsetTranslation F ζ hζ R P S V) := by
  apply Continuous.measurable
  apply continuous_sigma
  intro j
  change Continuous (fun x => (⟨j, x - QuotientAddGroup.mk
    (KPMsFixedHaarDisintegration.sectionShape F (nativeFamily F ζ hζ R P).totallyComplex
      (nativeDisintegration F ζ hζ R P S V).radial.slot
      (cuspOffset F ζ hζ R P S V j))⟩ : KPMsFixedHaarDisintegration.Omega _))
  apply continuous_sigmaMk.comp
  exact continuous_id.sub (continuous_const (y := QuotientAddGroup.mk _))

private theorem offsetTranslation_section (S : NativeRecipe F ζ hζ R P)
    (V : Level F ζ hζ) (j : NativeCusp F ζ hζ R P S V)
    (φ : KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) → ℝ≥0∞)
    (hφ : Measurable φ) :
    (∫⁻ p, φ (offsetTranslation F ζ hζ R P S V
      (KPMsFixedHaarDisintegration.angularProjection (nativeAtlas F ζ hζ R P S V) ⟨j,p⟩))
      ∂(KPMsFixedHaarDisintegration.Geometry (nativeAtlas F ζ hζ R P S V) j).sectionMeasure) =
    ∫⁻ p, φ (KPMsFixedHaarDisintegration.angularProjection (nativeAtlas F ζ hζ R P S V)
      ⟨j,p⟩) ∂(KPMsFixedHaarDisintegration.Geometry (nativeAtlas F ζ hζ R P S V) j).sectionMeasure := by
  let A := nativeAtlas F ζ hζ R P S V
  let b := KPMsFixedHaarDisintegration.sectionShape F (nativeFamily F ζ hζ R P).totallyComplex
    (nativeDisintegration F ζ hζ R P S V).radial.slot (cuspOffset F ζ hζ R P S V j)
  have hm : Measurable (fun p => φ (offsetTranslation F ζ hζ R P S V
      (KPMsFixedHaarDisintegration.angularProjection A ⟨j,p⟩))) :=
    (hφ.comp (offsetTranslation_measurable F ζ hζ R P S V)).comp
      ((KPMsActualNativeWeightedShapeMeasure.angularProjection_measurable A).comp
        continuous_sigmaMk.measurable)
  conv_lhs => rw [(KPMsFixedHaarDisintegration.Geometry A j).sectionMeasure_formula,
    lintegral_map hm measurable_quotient_mk'']
  have ht := KPMsFixedHaar.RadialIntegrationSteps.shape_shift_section_lintegral A j (-b)
    (fun p => φ (KPMsFixedHaarDisintegration.angularProjection A ⟨j,p⟩))
    (hφ.comp ((KPMsActualNativeWeightedShapeMeasure.angularProjection_measurable A).comp
      continuous_sigmaMk.measurable))
  simpa only [offsetTranslation, KPMsFixedHaarDisintegration.angularProjection,
    (KPMsFixedHaarDisintegration.Geometry A j).atlas.projection_formula,
    QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, sub_eq_add_neg, b] using ht

private theorem spherical_cusp_test (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S V Y)
    (s : KPMsFixedHaarDisintegration.Spherical F ζ hζ
      (S.atlasLevel (cofinalLevel F ζ hζ V)) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hs : Measurable s)
    (hsc : ∀ z r, s ((nativeDisintegration F ζ hζ R P S V).chart
      (Y / (cuspOffset F ζ hζ R P S V j).val) (hY j) (z,r)) =
      KPMsFixedHaarDisintegration.angularProjection (nativeAtlas F ζ hζ R P S V) z)
    (f : KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V) → ℝ≥0∞)
    (hf : Measurable f) :
    ENNReal.ofReal (2 * Y) *
      (∫⁻ x in cuspShell F ζ hζ R P S V j Y,
        f (offsetTranslation F ζ hζ R P S V
          (s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x))) ∂ R.quotientHaar) =
    (ENNReal.ofReal (cuspOffset F ζ hζ R P S V j).val *
      ((nativeDisintegration F ζ hζ R P S V).componentWeight j.1 /
        ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ)))) *
      ∫⁻ p, f (KPMsFixedHaarDisintegration.angularProjection (nativeAtlas F ζ hζ R P S V)
        ⟨j,p⟩) ∂(KPMsFixedHaarDisintegration.Geometry (nativeAtlas F ζ hζ R P S V) j).sectionMeasure := by
  let A := nativeAtlas F ζ hζ R P S V
  let U := S.atlasLevel (cofinalLevel F ζ hζ V)
  let D := (KPMsActualNativeHaarFamily.rawFamily F ζ hζ R P).disintegration U
  let Z := Y / (cuspOffset F ζ hζ R P S V j).val
  let E := {x : KPMsFixedHaar.Spherical F ζ hζ U | Z < D.modulus x ∧ D.modulus x ≤ 2 * Z}
  let B := component A j.1 '' ends A j (KPMsFixedHaar.logHeight (F := F) Z)
  let g := f ∘ offsetTranslation F ζ hζ R P S V ∘ s
  have hg : Measurable g := (hf.comp (offsetTranslation_measurable F ζ hζ R P S V)).comp hs
  have hE : MeasurableSet E := (measurableSet_lt measurable_const D.measurable_modulus).inter
    (measurableSet_le D.measurable_modulus measurable_const)
  have hB : MeasurableSet B := end_measurable A j _
  have heq : cuspShell F ζ hζ R P S V j Y = P.projection U ⁻¹' (B ∩ E) := by
    simp only [cuspShell, KPMsActualCuspSource.cuspEnd, Set.preimage_inter,
      Set.preimage_ofPred_eq, E, B, Z, A, U, D, nativeDisintegration, nativeAtlas,
      nativeFamily, KPMsActualNativeHaarFamily.family]
    congr 1
    ext x
    rw [mul_div_assoc]
    rfl
  have hi := pinned_cusp_lintegral A R (toRawTransport F ζ hζ P) D j Z (hY j)
    (E.indicator g) (hg.indicator hE)
  rw [lintegral_indicator hE, Measure.restrict_restrict hE, Set.inter_comm] at hi
  have hinner (r : Set.Ioi Z) :
      (∫⁻ p, E.indicator g (D.chart Z (hY j) (⟨j,p⟩,r))
        ∂(KPMsFixedHaar.Geometry A j).sectionMeasure) =
      (Set.Iic (2 * Z)).indicator (fun _ =>
        ∫⁻ p, f (KPMsFixedHaarDisintegration.angularProjection A ⟨j,p⟩)
          ∂(KPMsFixedHaarDisintegration.Geometry A j).sectionMeasure) r.val := by
    by_cases hr : r.val ≤ 2 * Z
    · simp only [Set.indicator_of_mem (show r.val ∈ Set.Iic (2 * Z) from hr)]
      have hmem : ∀ p, D.chart Z (hY j) (⟨j,p⟩,r) ∈ E := by
        intro p
        simpa only [E, Set.mem_ofPred_eq, D.chart_modulus, Set.mem_Ioi] using And.intro r.property hr
      simp_rw [Set.indicator_of_mem (hmem _)]
      change (∫⁻ p, f (offsetTranslation F ζ hζ R P S V
        (s ((nativeDisintegration F ζ hζ R P S V).chart Z (hY j) (⟨j,p⟩,r))))
        ∂(KPMsFixedHaarDisintegration.Geometry A j).sectionMeasure) = _
      have he (p) := hsc (⟨j,p⟩ : KPMsFixedHaarDisintegration.CrossSection A) r
      dsimp only [Z] at *
      simp_rw [he]
      exact offsetTranslation_section F ζ hζ R P S V j f hf
    · have hmem : ∀ p, D.chart Z (hY j) (⟨j,p⟩,r) ∉ E := by
        intro p
        simp only [E, Set.mem_setOf_eq, D.chart_modulus, not_and_or]
        exact Or.inr hr
      simp only [Set.indicator_of_notMem (show r.val ∉ Set.Iic (2 * Z) from hr)]
      simp_rw [Set.indicator_of_notMem (hmem _)]
      exact lintegral_zero
  simp_rw [hinner] at hi
  rw [lintegral_subtype_comap measurableSet_Ioi, lintegral_indicator measurableSet_Iic,
    lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iic] at hi
  have hI : Set.Iic (2 * Z) ∩ Set.Ioi Z = Set.Ioc Z (2 * Z) := by ext r; simp [and_comm]
  rw [hI, KPMsFixedHaar.RadialIntegrationSteps.radial_shell Z (hY j).1] at hi
  have ht : 0 < 2 * Z := mul_pos (by norm_num) (hY j).1
  rw [ENNReal.ofReal_inv_of_pos ht] at hi
  have hpush : Measure.map (P.projection U) (R.quotientHaar.restrict (cuspShell F ζ hζ R P S V j Y)) =
      (KPMsFixedHaar.sphericalMeasure F ζ hζ R (toRawTransport F ζ hζ P) U).restrict (B ∩ E) := by
    rw [heq, ← Measure.restrict_map (P.continuous U).measurable (hB.inter hE)]
    rfl
  change ENNReal.ofReal (2 * Y) * (∫⁻ x, g (P.projection U x)
    ∂ R.quotientHaar.restrict (cuspShell F ζ hζ R P S V j Y)) = _
  rw [← lintegral_map hg (P.continuous U).measurable, hpush, hi]
  have hpos : 0 < Y := (div_pos_iff.mp (hY j).1).resolve_right
    (fun h => (not_lt_of_gt (cuspOffset F ζ hζ R P S V j).property) h.2) |>.1
  have hc := forward_offset_factor Y (cuspOffset F ζ hζ R P S V j).val hpos
    (cuspOffset F ζ hζ R P S V j).property
  rw [show 2 * Z = 2 * Y / (cuspOffset F ζ hζ R P S V j).val by dsimp [Z]; ring]
  rw [← hc]
  change ENNReal.ofReal (2 * Y) * ((_ / _) * (_ * _)) = (_ * _) * _
  dsimp only [D, A, U, nativeDisintegration, nativeFamily, KPMsActualNativeHaarFamily.family, fromRawDisintegration]
  ring

end

theorem native_shape_measure
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (S : NativeRecipe F ζ hζ R P)
    (shape : ∀ V : Level F ζ hζ,
      Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) →
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))
    (hshape : ∀ V, Measurable (shape V))
    (hframe : ∀ (V : Level F ζ hζ) (j : NativeCusp F ζ hζ R P S V) (Y : ℝ),
      OffsetAdmissible F ζ hζ R P S V Y →
      ∀ (x : KPSmoothLocalQuotientCharts.X F ζ hζ),
        x ∈ cuspShell F ζ hζ R P S V j Y →
      ∀ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
        (t : ℝ) (ε : rootsOfUnity 3 F)
        (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
        actualFrame F ζ hζ R P S V j Y x =
          KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
            ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
              KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val →
        KPMsFixedHaarDisintegration.archBasepoint F a =
          KPCuspSiegel.action F
            (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
            (KPCuspCharts.toArch F (p,t)) →
        shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)
          (fullCoordinate F ζ hζ R P S V j Y x)) =
          (⟨j, QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F
            (nativeFamily F ζ hζ R P).totallyComplex
            (nativeDisintegration F ζ hζ R P S V).radial.slot
            ⟨(cuspOffset F ζ hζ R P S V j).val *
                Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),
              mul_pos (cuspOffset F ζ hζ R P S V j).property (Real.exp_pos _)⟩)⟩ :
            KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)))
    (V : Level F ζ hζ) (Y : ℝ) (hY : OffsetAdmissible F ζ hζ R P S V Y) :
    Measure.map (shape V ∘ fullToLevel F ζ hζ (nativeDatum F ζ hζ)
      (cofinalLevel F ζ hζ V)) (fullShell F ζ hζ R P S V Y) =
      weightedBeta F ζ hζ R P S V := by
  let A := nativeAtlas F ζ hζ R P S V
  let D := nativeDisintegration F ζ hζ R P S V
  let c : NativeCusp F ζ hζ R P S V → ℝ≥0∞ :=
    fun j => ENNReal.ofReal (cuspOffset F ζ hζ R P S V j).val
  let q := shape V ∘ fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)
  have hq : Measurable q := (hshape V).comp
    (KPMsActualAngularShellSource.fullToLevel_measurable (nativeDatum F ζ hζ) _)
  have hw := KPMsActualNativeWeightedShapeMeasure.cusp_section_shape_measure A D c
  change Measure.map q (fullShell F ζ hζ R P S V Y) = D.beta.withDensity (fun ω => c ω.1)
  rw [← hw]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hq,
    lintegral_map hf (KPMsActualNativeWeightedShapeMeasure.angularProjection_measurable A)]
  simp only [fullShell, KPMsActualNativeWeightedShapeMeasure.cuspWeightedSection,
    lintegral_finsetSum_measure, lintegral_smul_measure]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_map' (f := fun a => f (q a)) (hf.comp hq).aemeasurable
      (fullCoordinate_aemeasurable F ζ hζ R P S V j Y hY),
    lintegral_map (f := fun a => f (KPMsFixedHaarDisintegration.angularProjection A a))
      (hf.comp (KPMsActualNativeWeightedShapeMeasure.angularProjection_measurable A))
      (continuous_sigmaMk.measurable)]
  obtain ⟨s,hs,hsc,_⟩ := KPMsActualNativeWeightedShapeMeasure.spherical_shell_shape_measure A D
    (Y / (cuspOffset F ζ hζ R P S V j).val) (hY j)
  have hpoint : ∀ x ∈ cuspShell F ζ hζ R P S V j Y,
      q (fullCoordinate F ζ hζ R P S V j Y x) =
      offsetTranslation F ζ hζ R P S V
        (s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x)) := by
    intro x hx
    obtain ⟨b,hb,hpin⟩ := OffsetShapeFramePin.shaped_fullCoordinate_on_cuspShell
      F ζ hζ R P S shape hshape hframe V j Y hY s hsc x hx
    change shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)
      (fullCoordinate F ζ hζ R P S V j Y x)) = _
    rw [hb]
    exact hpin
  have hae : (fun x => f (q (fullCoordinate F ζ hζ R P S V j Y x))) =ᵐ[
      R.quotientHaar.restrict (cuspShell F ζ hζ R P S V j Y)]
      fun x => f (offsetTranslation F ζ hζ R P S V
        (s (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x))) := by
    exact ae_restrict_of_forall_mem
      (KPMsNativeOffsetMass.FullSupportGeometry.cuspShell_measurable S V j Y hY)
      (fun x hx => congrArg f (hpoint x hx))
  rw [lintegral_congr_ae hae]
  exact spherical_cusp_test F ζ hζ R P S V j Y hY s hs hsc f hf

end DedekindZetaZeroFree.KPMsNativeWeightedShapeSource.OffsetShapeCoarea

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShapes.WeightedHaarDisintegration
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField ENNReal NNReal Topology
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeWeightedShape.Source
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)

abbrev nativeFamily := KPMsActualNativeHaarFamily.family F ζ hζ R P

open _root_.DedekindZetaZeroFree.KPMsFixedHaar renaming weighted_section_finite → weighted_section_finite

end DedekindZetaZeroFree.KPMsNativeWeightedShape.Source
namespace DedekindZetaZeroFree.KPMsNativeWeightedShapeSource

open KPMsActualAngularSource KPMsNativeOffsetMass

structure NativeAngularHaarData
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (S : NativeRecipe F ζ hζ R P) extends NativeMassFamily F ζ hζ R P S where

  shape : ∀ V : Level F ζ hζ,
    Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) →
      KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V)
  shape_measurable : ∀ V, Measurable (shape V)

  shape_measure : ∀ V,
    Measure.map (shape V) (finiteMarginal F ζ hζ R P S V toNativeMassFamily) =
      weightedBeta F ζ hζ R P S V

  shape_on_source_frame : ∀ (V : Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ),
    OffsetAdmissible F ζ hζ R P S V Y →
    ∀ (x : KPSmoothLocalQuotientCharts.X F ζ hζ),
    x ∈ cuspShell F ζ hζ R P S V j Y →
    ∀ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
      (t : ℝ) (ε : rootsOfUnity 3 F)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
    actualFrame F ζ hζ R P S V j Y x =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        ((nativeAtlas F ζ hζ R P S V).representative j.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val →
    KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F
        (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p,t)) →
    shape V (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)
      (fullCoordinate F ζ hζ R P S V j Y x)) =
      (⟨j, QuotientAddGroup.mk (p.2 - KPMsFixedHaarDisintegration.sectionShape F
        (nativeFamily F ζ hζ R P).totallyComplex
        (nativeDisintegration F ζ hζ R P S V).radial.slot
        ⟨(cuspOffset F ζ hζ R P S V j).val *
            Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t),
          mul_pos (cuspOffset F ζ hζ R P S V j).property (Real.exp_pos _)⟩)⟩ :
        KPMsFixedHaarDisintegration.Omega (nativeAtlas F ζ hζ R P S V))

theorem actual_native_weighted_shape
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ) :
    Nonempty (NativeAngularHaarData F ζ hζ R P (nativeRecipe F ζ hζ R P)) := by
  obtain ⟨M⟩ := exists_native_offset_mass_family F ζ hζ R P (nativeRecipe F ζ hζ R P)
  obtain ⟨shape, hshape, hframe⟩ := OffsetShapeDescent.native_shape_descent
    F ζ hζ R P (nativeRecipe F ζ hζ R P)
  refine ⟨{
    toNativeMassFamily := M
    shape := shape
    shape_measurable := hshape
    shape_on_source_frame := hframe
    shape_measure := ?_ }⟩
  intro V
  obtain ⟨Y, _, hY⟩ := exists_offset_admissible F ζ hζ R P (nativeRecipe F ζ hζ R P) V
  rw [finiteMarginal, M.from_source V Y hY,
    Measure.map_map (hshape V)
      (KPMsActualAngularShellSource.fullToLevel_measurable _ _)]
  exact OffsetShapeCoarea.native_shape_measure F ζ hζ R P
    (nativeRecipe F ζ hζ R P) shape hshape hframe V Y hY

end DedekindZetaZeroFree.KPMsNativeWeightedShapeSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Angular.ShellProbabilityMeasures
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeOffsetComparison
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeWeightedShapeSource

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)

structure NativeMeasuredSource extends
    NativeAngularHaarData F ζ hζ R P (nativeRecipe F ζ hζ R P)

theorem exists_native_measured_source : Nonempty (NativeMeasuredSource F ζ hζ R P) := by
  obtain ⟨M⟩ := actual_native_weighted_shape F ζ hζ R P
  exact ⟨⟨M⟩⟩

variable {F ζ hζ R P}

def fullMass (M : NativeMeasuredSource F ζ hζ R P) : ℝ≥0∞ := M.full Set.univ

def fullNu (M : NativeMeasuredSource F ζ hζ R P) :
    Measure (FullOmega F ζ hζ (nativeDatum F ζ hζ)) :=
  fullProbability F ζ hζ R P (nativeRecipe F ζ hζ R P) M.toNativeMassFamily

def nu (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ) :
    Measure (Omega F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V)) :=
  finiteProbability F ζ hζ R P (nativeRecipe F ζ hζ R P) V M.toNativeMassFamily

def normalizedShapeBeta (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ) :
    Measure (KPMsFixedHaarDisintegration.Omega
      (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V)) :=
  (fullMass M)⁻¹ • weightedBeta F ζ hζ R P (nativeRecipe F ζ hζ R P) V

theorem fullMass_pos (M : NativeMeasuredSource F ζ hζ R P) : 0 < fullMass M := M.positive

theorem fullMass_ne_top (M : NativeMeasuredSource F ζ hζ R P) : fullMass M ≠ ⊤ := by
  letI := M.finite
  exact measure_ne_top M.full Set.univ

theorem nu_probability (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ) :
    IsProbabilityMeasure (nu M V) :=
  finiteProbability_probability F ζ hζ R P (nativeRecipe F ζ hζ R P) V M.toNativeMassFamily

theorem nu_from_full (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ) :
    Measure.map (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V))
      (fullNu M) = nu M V := rfl

theorem shape_measure (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ) :
    Measure.map (M.shape V) (nu M V) = normalizedShapeBeta M V := by
  rw [nu, finiteProbability_eq_normalized,
    Measure.map_smul _ (M.shape_measurable V).aemeasurable, M.shape_measure]
  rfl

theorem normalizedShapeBeta_probability
    (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ) :
    IsProbabilityMeasure (normalizedShapeBeta M V) := by
  rw [← shape_measure M V]
  letI := nu_probability M V
  infer_instance

theorem full_from_source (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ)
    (Y : ℝ) (hY : OffsetAdmissible F ζ hζ R P (nativeRecipe F ζ hζ R P) V Y) :
    M.full = fullShell F ζ hζ R P (nativeRecipe F ζ hζ R P) V Y :=
  M.from_source V Y hY

end DedekindZetaZeroFree.KPMsNativeOffsetComparison

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Cusps.ShapeMeasureTransport
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.CurrentBoundaryShapeTransport
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable (M : NativeMeasuredSource F ζ hζ R P) (V : Level F ζ hζ)

private theorem full_shape_measurable :
    Measurable (M.shape V ∘ fullToLevel F ζ hζ (nativeDatum F ζ hζ)
      (cofinalLevel F ζ hζ V)) :=
  (M.shape_measurable V).comp (KPMsActualAngularShellSource.fullToLevel_measurable _ _)

private theorem full_shape_map :
    Measure.map (M.shape V ∘ fullToLevel F ζ hζ (nativeDatum F ζ hζ)
      (cofinalLevel F ζ hζ V)) (fullNu M) = normalizedShapeBeta M V := by
  rw [← Measure.map_map (M.shape_measurable V)
    (KPMsActualAngularShellSource.fullToLevel_measurable _ _),
    nu_from_full, shape_measure]

theorem averaged_shape_integral
    (dk : Measure (KPMsGreenFlux.K F)) [SFinite dk]
    (Ψ : KPMsFixedHaarDisintegration.Omega
      (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V) ×
        KPMsGreenFlux.K F → ℂ)
    (hΨ : Integrable Ψ ((normalizedShapeBeta M V).prod dk)) :
    (∫ ω, ∫ k, Ψ (M.shape V
      (fullToLevel F ζ hζ (nativeDatum F ζ hζ) (cofinalLevel F ζ hζ V) ω), k)
        ∂dk ∂fullNu M) =
      ∫ η, ∫ k, Ψ (η,k) ∂dk ∂normalizedShapeBeta M V := by
  have hm := full_shape_map M V
  have ha := hΨ.integral_prod_left.aestronglyMeasurable
  rw [← hm] at ha ⊢
  exact (integral_map (full_shape_measurable M V).aemeasurable ha).symm

theorem ae_fullNu_of_shells
    (Y : ℝ) (hY : OffsetAdmissible F ζ hζ R P (nativeRecipe F ζ hζ R P) V Y)
    (q : FullOmega F ζ hζ (nativeDatum F ζ hζ) → Prop)
    (hq : MeasurableSet {ω | q ω})
    (hshell : ∀ j : NativeCusp F ζ hζ R P (nativeRecipe F ζ hζ R P) V,
      ∀ᵐ x ∂ R.quotientHaar.restrict
        (cuspShell F ζ hζ R P (nativeRecipe F ζ hζ R P) V j Y),
          q (fullCoordinate F ζ hζ R P (nativeRecipe F ζ hζ R P) V j Y x)) :
    ∀ᵐ ω ∂fullNu M, q ω := by
  change ∀ᵐ ω ∂(fullMass M)⁻¹ • M.full, q ω
  apply Measure.ae_smul_measure
  rw [full_from_source M V Y hY]
  apply ae_finsetSum_measure_iff.mpr
  intro j hj
  apply Measure.ae_smul_measure
  exact (ae_map_iff (fullCoordinate_aemeasurable F ζ hζ R P
    (nativeRecipe F ζ hζ R P) V j Y hY) hq).mpr (hshell j)

end DedekindZetaZeroFree.CurrentBoundaryShapeTransport

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RegularLocusJointContinuity
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion.SelectedPoleSet
open MomentSources EisensteinSmoothGerms
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
variable {B : JointRootAlignedSources R N} {v : R.A.UnitQuotient}

theorem exists_ball_subset_regularLocus
    (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain \ P.poles) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball s r ⊆ KPContinuation.spectralDomain \ P.poles := by
  obtain ⟨r, hr, hdom, hiso⟩ := P.isolated s hs.1
  refine ⟨r, hr, fun z hz => ⟨hdom hz, ?_⟩⟩
  intro hp
  exact hs.2 ((hiso z hz hp) ▸ hp)

theorem isOpen_regularLocus (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D) :
    IsOpen (KPContinuation.spectralDomain \ P.poles) := by
  rw [Metric.isOpen_iff]
  intro s hs
  exact exists_ball_subset_regularLocus D P s hs

private theorem continuousOn_iff_continuousAt
    (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D) :
    ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ) ↔
    ∀ s ∈ KPContinuation.spectralDomain \ P.poles, ∀ g : Group R,
      ContinuousAt (fun p : ℂ × Group R => D.E p.1 p.2) (s, g) := by
  constructor
  · intro h s hs g
    exact h.continuousAt (((isOpen_regularLocus D P).prod isOpen_univ).mem_nhds
      ⟨hs, Set.mem_univ g⟩)
  · intro h p hp
    exact (h p.1 hp.1 p.2).continuousWithinAt

private theorem continuousAt_of_continuous_sphere
    (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (s : ℂ) (t : ℝ) (ht : 0 < t)
    (hclosed : Metric.closedBall s t ⊆ KPContinuation.spectralDomain \ P.poles)
    (hc : Continuous (fun p : Metric.sphere s t × Group R => D.E p.1 p.2))
    (g : Group R) : ContinuousAt (fun p : ℂ × Group R => D.E p.1 p.2) (s, g) := by
  have hf : ∀ x, DifferentiableOn ℂ (fun z => D.E z x) (Metric.closedBall s t) := by
    intro x z hz
    exact (P.regular z (hclosed hz).1 (hclosed hz).2 x).differentiableAt.differentiableWithinAt
  have hj := ComplexAnalysis.continuousOn_ball_of_continuous_sphere
    (fun z g => D.E z g) s t ht hf hc
  exact hj.continuousAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
    ⟨Metric.mem_ball_self ht, Set.mem_univ g⟩)

private theorem continuousAt_of_continuousOn_punctured_ball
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
  exact continuousAt_of_continuous_sphere D P s (r / 2) ht
    ((Metric.closedBall_subset_ball htr).trans hball) hc g

theorem continuousOn_of_locally_continuousOn_punctured_ball
    (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (hlocal : ∀ s ∈ KPContinuation.spectralDomain \ P.poles,
      ∃ r : ℝ, 0 < r ∧ Metric.ball s r ⊆ KPContinuation.spectralDomain \ P.poles ∧
        ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
          ((Metric.ball s r \ {s}) ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ) := by
  apply (continuousOn_iff_continuousAt D P).mpr
  intro s hs g
  obtain ⟨r, hr, hb, hj⟩ := hlocal s hs
  exact continuousAt_of_continuousOn_punctured_ball D P s r hr hb hj g

end DedekindZetaZeroFree.ThetaExpansion.SelectedPoleSet

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.JointContinuityAtRegularParameters
section







namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_scalar_branch_joint_continuous_on
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R} (B : JointRootAlignedSources R N)
    (v : R.A.UnitQuotient) (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D) :
    ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ) := by
  exact ResidueContinuity.ScalarSourceJointContinuity.selected_regular_joint R B v D P

theorem selected_regular_continuous
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} {D : SelectedScalarBranch R B v} {P : SelectedPoleSet D}
    (h : ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ))
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (hp : s ∉ P.poles) :
    Continuous (D.E s) := by
  apply continuousOn_univ.mp
  exact h.comp (continuousOn_const.prodMk continuousOn_id)
    (fun g _ => ⟨⟨hs, hp⟩, Set.mem_univ g⟩)

end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScalarLaurentNumerator
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms Filter
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def selectedScalarNumerator
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) (r : ℝ) : ℂ → Functions R :=
  fun s g => toMeromorphicNFOn (fun z => z * D.E z g) (Metric.ball (0 : ℂ) r) s

theorem selectedScalarNumerator_analytic
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) (r : ℝ)
    (hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain)
    (hregular : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 →
      ∀ g, AnalyticAt ℂ (fun z => D.E z g) s)
    (horder : ∀ g, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s => D.E s g) 0) :
    ∀ g, AnalyticOnNhd ℂ (fun s => selectedScalarNumerator D r s g)
      (Metric.ball (0 : ℂ) r) := by
  intro g s hs
  have hm : MeromorphicOn (fun z => z * D.E z g) (Metric.ball (0 : ℂ) r) := by
    intro z hz
    exact analyticAt_id.meromorphicAt.mul ((D.normal g (hb hz)).meromorphicAt)
  apply (meromorphicNFOn_toMeromorphicNFOn (fun z => z * D.E z g) _ hs).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [meromorphicOrderAt_toMeromorphicNFOn hm hs]
  by_cases hs0 : s = 0
  · subst s
    change 0 ≤ meromorphicOrderAt (id * (fun z => D.E z g)) 0
    rw [meromorphicOrderAt_mul analyticAt_id.meromorphicAt
      (D.normal g (hb hs)).meromorphicAt, meromorphicOrderAt_id]
    have h := add_le_add_left (horder g) (1 : WithTop ℤ)
    norm_num at h ⊢
    simpa only [add_comm] using h
  · exact (analyticAt_id.mul (hregular s hs hs0 g)).meromorphicOrderAt_nonneg

theorem selectedScalarNumerator_clears
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) (r : ℝ)
    (hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain)
    (hregular : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 →
      ∀ g, AnalyticAt ℂ (fun z => D.E z g) s)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) r) (hs0 : s ≠ 0) :
    selectedScalarNumerator D r s = s • D.E s := by
  funext g
  have hm : MeromorphicOn (fun z => z * D.E z g) (Metric.ball (0 : ℂ) r) := by
    intro z hz
    exact analyticAt_id.meromorphicAt.mul ((D.normal g (hb hz)).meromorphicAt)
  unfold selectedScalarNumerator
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm hs]
  exact congrFun (toMeromorphicNFAt_eq_self.mpr
    (analyticAt_id.mul (hregular s hs hs0 g)).meromorphicNFAt) s

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.UniformDiskSpatialContinuity
section






noncomputable section
open scoped Topology
namespace DedekindZetaZeroFree.ResidueContinuity
open MomentSources ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_numerator_circle_continuous
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (hjoint : ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ))
    (r t : ℝ) (ht : 0 < t) (htr : t < r)
    (hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain)
    (hp : ∀ s ∈ Metric.ball (0 : ℂ) r, s ∈ P.poles → s = 0) :
    Continuous (fun p : Metric.sphere (0 : ℂ) t × Group R =>
      selectedScalarNumerator D r p.1 p.2) := by
  have hball (z : Metric.sphere (0 : ℂ) t) : (z : ℂ) ∈ Metric.ball 0 r :=
    Metric.closedBall_subset_ball htr (Metric.sphere_subset_closedBall z.property)
  have hne (z : Metric.sphere (0 : ℂ) t) : (z : ℂ) ≠ 0 := by
    intro hz
    have he := z.property
    rw [hz] at he
    exact ht.ne' (by simpa using he.symm)
  have hnot (z : Metric.sphere (0 : ℂ) t) : (z : ℂ) ∉ P.poles :=
    fun hz => hne z (hp z (hball z) hz)
  have hreg : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 →
      ∀ g, AnalyticAt ℂ (fun z => D.E z g) s := by
    intro s hs hs0
    exact P.regular s (hb hs) (fun h => hs0 (hp s hs h))
  have hE : Continuous (fun p : Metric.sphere (0 : ℂ) t × Group R =>
      D.E p.1 p.2) := by
    apply continuousOn_univ.mp
    exact hjoint.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn (fun p _ =>
        ⟨⟨hb (hball p.1), hnot p.1⟩, Set.mem_univ p.2⟩)
  apply ((continuous_subtype_val.comp continuous_fst).mul hE).congr
  intro p
  exact (congrFun (selectedScalarNumerator_clears D r hb hreg p.1
    (hball p.1) (hne p.1)) p.2).symm

theorem selected_residue_continuous
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (hjoint : ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ))
    (horder : ∀ g, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s => D.E s g) 0)
    (r : ℝ) (hr : 0 < r)
    (hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain)
    (hp : ∀ s ∈ Metric.ball (0 : ℂ) r, s ∈ P.poles → s = 0) :
    Continuous (selectedScalarNumerator D r 0) := by
  have ht : 0 < r / 2 := by positivity
  have htr : r / 2 < r := by linarith
  have hreg : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 →
      ∀ g, AnalyticAt ℂ (fun z => D.E z g) s := by
    intro s hs hs0
    exact P.regular s (hb hs) (fun h => hs0 (hp s hs h))
  exact continuous_center_of_continuous_circle (selectedScalarNumerator D r) r
    (r / 2) ht htr (selectedScalarNumerator_analytic D r hb hreg horder)
    (selected_numerator_circle_continuous D P hjoint r (r / 2) ht htr hb hp)

end DedekindZetaZeroFree.ResidueContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.GroupVariableContinuity
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms Filter
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_scalar_numerator_zero_continuous
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R} (B : JointRootAlignedSources R N)
    (v : R.A.UnitQuotient) (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (hjoint : ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ))
    (horder : ∀ g, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s => D.E s g) 0)
    (r : ℝ) (hr : 0 < r)
    (hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain)
    (hp : ∀ s ∈ Metric.ball (0 : ℂ) r, s ∈ P.poles → s = 0) :
    Continuous (selectedScalarNumerator D r 0) := by
  exact ResidueContinuity.selected_residue_continuous D P hjoint horder r hr hb hp

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScalarMeromorphicFamilies
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms Filter
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def selectedContinuousBranch
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (hj : ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ))
    (s : ℂ) : C(Group R, ℂ) := by
  classical
  exact if h : s ∈ KPContinuation.spectralDomain ∧ s ∉ P.poles then
    ⟨D.E s, selected_regular_continuous hj s h.1 h.2⟩ else 0

theorem selectedContinuousBranch_regular
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (hj : ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ))
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (hp : s ∉ P.poles) :
    (selectedContinuousBranch D P hj s : Functions R) = D.E s := by
  simp [selectedContinuousBranch, hs, hp]

theorem selectedContinuousBranch_meromorphic
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (hj : ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ)) (g : Group R) :
    MeromorphicOn (fun s => selectedContinuousBranch D P hj s g)
      KPContinuation.spectralDomain := by
  intro z hz
  obtain ⟨r, hr, hb, hp⟩ := P.isolated z hz
  apply (D.normal g hz).meromorphicAt.congr
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr),
    self_mem_nhdsWithin] with s hs hn
  have hsne : s ≠ z := by simpa using hn
  have hsp : s ∉ P.poles := fun h => hsne (hp s hs h)
  exact (congrFun (selectedContinuousBranch_regular D P hj s (hb hs) hsp) g).symm

def selectedContinuousNumerator
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (hj : ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ))
    (r : ℝ) (hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain)
    (hp : ∀ s ∈ Metric.ball (0 : ℂ) r, s ∈ P.poles → s = 0)
    (hres : Continuous (selectedScalarNumerator D r 0))
    (s : ℂ) : C(Group R, ℂ) := by
  classical
  refine if hs : s ∈ Metric.ball (0 : ℂ) r then ⟨selectedScalarNumerator D r s, ?_⟩ else 0
  by_cases h0 : s = 0
  · subst s; exact hres
  · have hn : s ∉ P.poles := fun h => h0 (hp s hs h)
    have hreg : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 →
        ∀ g, AnalyticAt ℂ (fun t => D.E t g) z := by
      intro z hz hz0
      exact P.regular z (hb hz) (fun h => hz0 (hp z hz h))
    rw [selectedScalarNumerator_clears D r hb hreg s hs h0]
    exact continuous_const.smul (selected_regular_continuous hj s (hb hs) hn)

theorem selectedContinuousNumerator_eq
    {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
    {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) (P : SelectedPoleSet D)
    (hj : ContinuousOn (fun p : ℂ × Group R => D.E p.1 p.2)
      ((KPContinuation.spectralDomain \ P.poles) ×ˢ Set.univ))
    (r : ℝ) (hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain)
    (hp : ∀ s ∈ Metric.ball (0 : ℂ) r, s ∈ P.poles → s = 0)
    (hres : Continuous (selectedScalarNumerator D r 0))
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) r) :
    (selectedContinuousNumerator D P hj r hb hp hres s : Functions R) =
      selectedScalarNumerator D r s := by
  simp [selectedContinuousNumerator, hs]

theorem selectedScalarSource_assemble
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R} (B : JointRootAlignedSources R N)
    (D : ∀ v, SelectedScalarBranch R B v) (P : ∀ v, SelectedPoleSet (D v))
    (hj : ∀ v, ContinuousOn (fun p : ℂ × Group R => (D v).E p.1 p.2)
      ((KPContinuation.spectralDomain \ (P v).poles) ×ˢ Set.univ))
    (ho : ∀ v g, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s => (D v).E s g) 0)
    (hres : ∀ v (r : ℝ), 0 < r →
      Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain →
      (∀ s ∈ Metric.ball (0 : ℂ) r, s ∈ (P v).poles → s = 0) →
      Continuous (selectedScalarNumerator (D v) r 0)) :
    ∃ C : ScalarContinuation R B.sources,
      Nonempty (∀ v : R.A.UnitQuotient, ScalarGerm C v) := by
  classical
  let C : ScalarContinuation R B.sources := {
    E := fun v => selectedContinuousBranch (D v) (P v) (hj v)
    meromorphic := fun v g => selectedContinuousBranch_meromorphic (D v) (P v) (hj v) g
    chamber := by
      intro v s hs g
      have hΩ := KPContinuation.convergenceHalfPlane_subset_spectralDomain hs
      rw [show selectedContinuousBranch (D v) (P v) (hj v) s g = (D v).E s g from
        congrFun (selectedContinuousBranch_regular (D v) (P v) (hj v) s hΩ
          ((P v).chamber_disjoint s hs)) g]
      exact (D v).chamber s hs g }
  refine ⟨C, ?_⟩
  suffices h : ∀ v, Nonempty (ScalarGerm C v) from ⟨fun v => Classical.choice (h v)⟩
  intro v
  obtain ⟨r, hr, hb, hp⟩ := (P v).isolated 0 (by norm_num [KPContinuation.spectralDomain])
  have hreg : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 →
      ∀ g, AnalyticAt ℂ (fun z => (D v).E z g) s := by
    intro s hs hs0
    exact (P v).regular s (hb hs) (fun h => hs0 (hp s hs h))
  have hc := hres v r hr hb hp
  refine ⟨{
    radius := r
    radius_pos := hr
    cleared := selectedContinuousNumerator (D v) (P v) (hj v) r hb hp hc
    clears := ?_
    analytic := ?_ }⟩
  · intro s hs hs0
    rw [selectedContinuousNumerator_eq (D v) (P v) (hj v) r hb hp hc s hs,
      selectedScalarNumerator_clears (D v) r hb hreg s hs hs0]
    change s • (D v).E s = s • (selectedContinuousBranch (D v) (P v) (hj v) s : Functions R)
    rw [selectedContinuousBranch_regular (D v) (P v) (hj v) s (hb hs)
      (fun h => hs0 (hp s hs h))]
  · intro g s hs
    apply (selectedScalarNumerator_analytic (D v) r hb hreg (ho v) g s hs).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds hs] with z hz
    exact (congrFun (selectedContinuousNumerator_eq (D v) (P v) (hj v) r hb hp hc z hz) g).symm

theorem selected_scalar_source_exists
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R} (B : JointRootAlignedSources R N) :
    ∃ C : ScalarContinuation R B.sources,
      Nonempty (∀ v : R.A.UnitQuotient, ScalarGerm C v) := by
  classical
  have hex (v : R.A.UnitQuotient) := selected_scalar_branch_exists R B v
  let D := fun v => Classical.choice (hex v)
  let P := fun v => Classical.choice (selected_scalar_pole_set_exists R B v (D v))
  have hj := fun v => selected_scalar_branch_joint_continuous_on R B v (D v) (P v)
  have ho := fun v => selected_scalar_order_at_zero_ge_neg_one R B v (D v)
  exact selectedScalarSource_assemble R B D P hj ho
    (fun v => selected_scalar_numerator_zero_continuous R B v (D v) (P v) (hj v) (ho v))
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothLaurentCoefficients
section









namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_source_smooth_germ_of_scalar_germ
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R} (B : JointRootAlignedSources R N)
    (C : ScalarContinuation R B.sources) (v : R.A.UnitQuotient) (H : ScalarGerm C v) :
    ∃ G : IndividualSmoothGerm C v,
      G.radius ≤ H.radius ∧ ∀ s, s ∈ Metric.ball (0 : ℂ) G.radius →
        G.cleared s = (H.cleared s : Functions R) := by
  exact SmoothSource.selected_smooth_upgrade H
end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FiniteSourceImage
section







noncomputable section
open scoped Classical Topology
namespace DedekindZetaZeroFree.SharedSource
open MomentSources EisensteinSmoothGerms
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_zero → smooth_zero
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_smul → smooth_smul
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming kfinite_fullCompact → kfinite_fullCompact
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion renaming kfinite_add → kfinite_add
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ActualProjectedFlatExpansion renaming kfinite_smul → kfinite_smul
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
variable {C : ScalarContinuation R Q}

def scalarResidualStage (H : ∀ v, ScalarGerm C v) : Submodule ℂ (Functions R) :=
  Submodule.span ℂ (Set.range (fun v => ((H v).cleared 0 : Functions R)))

theorem finiteSourceResidue_range_stage (H : ∀ v, ScalarGerm C v) :
    (finiteSourceResidue H).range = scalarResidualStage H :=
  finiteSourceResidue_range H

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RealizationAndPeriods
section







noncomputable section
open scoped Classical Topology
namespace DedekindZetaZeroFree.SharedSource
open MomentSources EisensteinSmoothGerms
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

def realizationScalarContinuation (T : Realization R Q) : ScalarContinuation R Q :=
  ⟨T.E, T.meromorphic, T.chamber⟩

def realizationScalarGerm (T : Realization R Q) (v : R.A.UnitQuotient) :
    ScalarGerm (realizationScalarContinuation T) v where
  radius := T.radius
  radius_pos := T.radius_pos
  cleared := fun s => if hs : s ∈ Metric.ball (0 : ℂ) T.radius then
    ⟨T.cleared v s, (T.smooth v s hs).1⟩ else 0
  clears := by
    intro s hs hn
    simpa only [dif_pos hs, ContinuousMap.coe_mk, realizationScalarContinuation] using
      T.clears v s hs hn
  analytic := by
    intro g
    apply (T.analytic v g).congr Metric.isOpen_ball
    intro s hs
    simp only [dif_pos hs, ContinuousMap.coe_mk]

theorem realizationScalarGerm_cleared (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) :
    ((realizationScalarGerm T v).cleared s : Functions R) = T.cleared v s := by
  simp only [realizationScalarGerm, dif_pos hs, ContinuousMap.coe_mk]

theorem realized_residual_stage (T : Realization R Q) :
    scalarResidualStage (realizationScalarGerm T) =
      Submodule.span ℂ (Set.range T.theta) := by
  unfold scalarResidualStage
  congr 1
  have he : (fun v => ((realizationScalarGerm T v).cleared 0 : Functions R)) = T.theta := by
    funext v
    exact realizationScalarGerm_cleared T v 0 (Metric.mem_ball_self T.radius_pos)
  rw [he]

theorem realized_residual_stage_le_translateSpan (T : Realization R Q) :
    scalarResidualStage (realizationScalarGerm T) ≤ FourierContinuation.translateSpan T := by
  rw [realized_residual_stage]
  apply Submodule.span_le.mpr
  rintro f ⟨v, rfl⟩
  apply Submodule.subset_span
  exact ⟨v, 1, by simp⟩

def realizedSourceResidue (T : Realization R Q) :
    flatScalarStage Q →ₗ[ℂ] FourierContinuation.translateSpan T :=
  (finiteSourceResidue (realizationScalarGerm T)).codRestrict _ (fun x =>
    realized_residual_stage_le_translateSpan T
      (finiteSourceResidue_range_stage (realizationScalarGerm T) ▸
        LinearMap.mem_range_self (finiteSourceResidue (realizationScalarGerm T)) x))

theorem realizedSourceResidue_companion (T : Realization R Q) (v : R.A.UnitQuotient) :
    ((realizedSourceResidue T
      ⟨(Q.flat v).val 0, Submodule.subset_span ⟨v, rfl⟩⟩ : FourierContinuation.translateSpan T) : Functions R) =
      T.theta v := by
  change finiteSourceResidue (realizationScalarGerm T)
    ⟨(Q.flat v).val 0, _⟩ = T.theta v
  rw [finiteSourceResidue_companion]
  exact realizationScalarGerm_cleared T v 0 (Metric.mem_ball_self T.radius_pos)

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.TensorProducts.ResidueFamiliesAndPeriods
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.FourierContinuation.TensorActionSource
open MomentSources KPLiteralRaw
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {K : Subgroup (G F ζ hζ)}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

structure LiteralResidueFamily (hK : IwasawaCompact F ζ hζ K) where
  E : Flat F ζ hζ K → ℂ → Functions F ζ hζ
  cleared : Flat F ζ hζ K → ℂ → Functions F ζ hζ
  germ : ExceptionalGerm F ζ hζ K E cleared
  normal : ∀ f g, MeromorphicNFOn (fun z => E f z g) KPContinuation.spectralDomain

def ownedLiteralResidueFamily (hK : IwasawaCompact F ζ hζ K) : LiteralResidueFamily hK := by
  let h := SharedSource.literal_exceptional_germ_exists K hK
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2⟩

def LiteralResidueFamily.residue {hK : IwasawaCompact F ζ hζ K}
    (A : LiteralResidueFamily hK) : literalZeroProfiles K →ₗ[ℂ] Functions F ζ hζ :=
  literalZeroProfileResidue hK A.E A.cleared A.germ (fun f g => (A.normal f g).meromorphicOn)

@[simp] theorem LiteralResidueFamily.residue_flat {hK : IwasawaCompact F ζ hζ K}
    (A : LiteralResidueFamily hK) (f : literalFlatModule K) :
    A.residue (literalZeroProfileEquiv hK f) = A.cleared (asLiteralFlat f) 0 :=
  literalZeroProfileResidue_flat hK A.E A.cleared A.germ
    (fun f g => (A.normal f g).meromorphicOn) f

theorem LiteralResidueFamily.residue_finite {hK : IwasawaCompact F ζ hζ K}
    (A : LiteralResidueFamily hK) (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (f : literalZeroProfiles K) (g : G F ζ hζ) :
    A.residue (literalZeroProfileFinite hK q a f) g =
      A.residue f (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)) :=
  literalZeroProfileResidue_finite hK A.E A.cleared A.germ
    (fun f g => (A.normal f g).meromorphicOn) q a f g

section Selected
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

def selectedZeroProfile (Q : AdmissibleFlatSources R) (v : R.A.UnitQuotient) :
    literalZeroProfiles Q.K :=
  literalZeroProfileEquiv Q.iwasawa (Q.flat v : literalFlatModule Q.K)

@[simp] theorem selectedZeroProfile_val (v : R.A.UnitQuotient) :
    (selectedZeroProfile Q v).val = (Q.flat v).val 0 := rfl

theorem LiteralResidueFamily.residue_selected
    (A : LiteralResidueFamily Q.iwasawa) (T : Realization R Q) (v : R.A.UnitQuotient) :
    A.residue (selectedZeroProfile Q v) = T.theta v := by
  rw [selectedZeroProfile, A.residue_flat]
  exact (SharedSource.realizationScalarGerm_cleared T v 0
    (Metric.mem_ball_self T.radius_pos)).symm.trans
    (SharedSource.scalar_residue_eq_literal_ancestor A.E A.cleared A.germ A.normal
      (SharedSource.realizationScalarGerm T v)) |>.symm

end Selected
end DedekindZetaZeroFree.FourierContinuation.TensorActionSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.QuotientRealizations.RestrictedTensorDescent
section








noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.DetectedDictionary
open MomentSources TensorActionSource
open _root_.DedekindZetaZeroFree.KPLiteralResidueKernelTests renaming tensor_kernel_le_span → tensor_kernel_le_span
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (M : ∀ q, LocalImageData R q)

theorem sourceStage_kernel_test
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset (KPHilbert.Place F))
    (L : RestrictedTensorSimple.Stage (plusLocal R M) s →ₗ[ℂ] V)
    (hlocal : ∀ (x : ∀ p : s, plusLocal R M p) (p : s),
      sourceQuotient R M p (x p) = 0 → L (PiTensorProduct.tprod ℂ x) = 0) :
    LinearMap.ker (sourceStageQuotient R M s) ≤ LinearMap.ker L := by
  have hk := tensor_kernel_le_span (fun p : s => sourceQuotient R M p)
    (fun p => sourceQuotient_surjective R M p)
  apply hk.trans
  apply Submodule.span_le.mpr
  rintro y ⟨x, ⟨p, hp⟩, rfl⟩
  exact hlocal x p hp

theorem sourceStage_descent
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset (KPHilbert.Place F))
    (L : RestrictedTensorSimple.Stage (plusLocal R M) s →ₗ[ℂ] V)
    (hlocal : ∀ (x : ∀ p : s, plusLocal R M p) (p : s),
      sourceQuotient R M p (x p) = 0 → L (PiTensorProduct.tprod ℂ x) = 0) :
    ∃! B : RestrictedTensorSimple.Stage (actualLocal R M) s →ₗ[ℂ] V,
      ∀ x, B (sourceStageQuotient R M s x) = L x := by
  obtain ⟨B, hB⟩ := KPLiteralResidueDescent.factor_through_surjection
    (sourceStageQuotient R M s) (sourceStageQuotient_surjective R M s) L
    (fun x hx => sourceStage_kernel_test R M s L hlocal hx)
  refine ⟨B, hB, ?_⟩
  intro C hC
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := sourceStageQuotient_surjective R M s y
  rw [hC, hB]

theorem sourceStageQuotient_transition
    (e : ∀ p, plusLocal R M p) (bad : Finset (KPHilbert.Place F))
    (s t : RestrictedTensorSimple.Level bad) (hst : s ≤ t) :
    (sourceStageQuotient R M t.val).comp
        (RestrictedTensorSimple.transition (plusLocal R M) e bad s t hst) =
      (RestrictedTensorSimple.transition (actualLocal R M)
          (fun p => sourceQuotient R M p (e p)) bad s t hst).comp
        (sourceStageQuotient R M s.val) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    RestrictedTensorSimple.transition, RestrictedTensorSimple.insert_pure,
    sourceStageQuotient, PiTensorProduct.map_tprod]
  congr 1
  funext p
  split_ifs <;> rfl

theorem descendedStage_compatible
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : ∀ p, plusLocal R M p) (bad : Finset (KPHilbert.Place F))
    (L : ∀ s : RestrictedTensorSimple.Level bad,
      RestrictedTensorSimple.Stage (plusLocal R M) s.val →ₗ[ℂ] V)
    (hL : ∀ s t (hst : s ≤ t) x,
      L t (RestrictedTensorSimple.transition (plusLocal R M) e bad s t hst x) = L s x)
    (B : ∀ s : RestrictedTensorSimple.Level bad,
      RestrictedTensorSimple.Stage (actualLocal R M) s.val →ₗ[ℂ] V)
    (hB : ∀ s x, B s (sourceStageQuotient R M s.val x) = L s x) :
    ∀ s t (hst : s ≤ t) x,
      B t (RestrictedTensorSimple.transition (actualLocal R M)
        (fun p => sourceQuotient R M p (e p)) bad s t hst x) = B s x := by
  intro s t hst y
  obtain ⟨x, rfl⟩ := sourceStageQuotient_surjective R M s.val y
  have he := LinearMap.congr_fun (sourceStageQuotient_transition R M e bad s t hst) x
  change sourceStageQuotient R M t.val
      (RestrictedTensorSimple.transition (plusLocal R M) e bad s t hst x) =
    RestrictedTensorSimple.transition (actualLocal R M)
      (fun p => sourceQuotient R M p (e p)) bad s t hst
      (sourceStageQuotient R M s.val x) at he
  rw [← he, hB, hL, hB]

theorem sourceCore_descent
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : ∀ p, plusLocal R M p) (bad : Finset (KPHilbert.Place F))
    (L : ∀ s : RestrictedTensorSimple.Level bad,
      RestrictedTensorSimple.Stage (plusLocal R M) s.val →ₗ[ℂ] V)
    (hL : ∀ s t (hst : s ≤ t) x,
      L t (RestrictedTensorSimple.transition (plusLocal R M) e bad s t hst x) = L s x)
    (hlocal : ∀ (s : RestrictedTensorSimple.Level bad)
      (x : ∀ p : s.val, plusLocal R M p) (p : s.val),
      sourceQuotient R M p (x p) = 0 → L s (PiTensorProduct.tprod ℂ x) = 0) :
    ∃! B : RestrictedTensorSimple.Core (actualLocal R M)
        (fun p => sourceQuotient R M p (e p)) bad →ₗ[ℂ] V,
      ∀ s x, B (RestrictedTensorSimple.stageInclusion (actualLocal R M)
        (fun p => sourceQuotient R M p (e p)) bad s
          (sourceStageQuotient R M s.val x)) = L s x := by
  have hd (s : RestrictedTensorSimple.Level bad) :=
    sourceStage_descent R M s.val (L s) (hlocal s)
  choose B hB huniq using hd
  have hcompat := descendedStage_compatible R M e bad L hL B hB
  let b : RestrictedTensorSimple.Core (actualLocal R M)
      (fun p => sourceQuotient R M p (e p)) bad →ₗ[ℂ] V :=
    Module.DirectLimit.lift ℂ (RestrictedTensorSimple.Level bad)
      (fun s => RestrictedTensorSimple.Stage (actualLocal R M) s.val)
      (RestrictedTensorSimple.transition (actualLocal R M)
        (fun p => sourceQuotient R M p (e p)) bad) B hcompat
  have hb (s : RestrictedTensorSimple.Level bad) x :
      b (RestrictedTensorSimple.stageInclusion (actualLocal R M)
        (fun p => sourceQuotient R M p (e p)) bad s x) = B s x :=
    Module.DirectLimit.lift_of B hcompat x
  refine ⟨b, fun s x => (hb s _).trans (hB s x), ?_⟩
  intro C hC
  apply LinearMap.ext
  intro y
  letI : Nonempty (RestrictedTensorSimple.Level bad) := ⟨⟨bad, le_rfl⟩⟩
  obtain ⟨s, x, rfl⟩ := Module.DirectLimit.exists_of y
  obtain ⟨z, rfl⟩ := sourceStageQuotient_surjective R M s.val x
  exact (hC s z).trans ((hb s _).trans (hB s z)).symm

end DedekindZetaZeroFree.FourierContinuation.DetectedDictionary

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.NondegenerateCovariantTensorSource
section








noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField Filter MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation.NonDegenerate
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

structure PeriodSource extends JointRealizedFlatSources R N where
  probe : R.A.UnitQuotient
  coefficient : ℂ
  coefficient_ne : coefficient ≠ 0
  period_limit : Tendsto (fun z : ℂ => z * fourier R sources.dq
    (realization.E probe z) 1) (nhdsWithin 0 {0}ᶜ) (nhds coefficient)

namespace PeriodSource
variable {R N}

theorem period_eq (D : PeriodSource R N) :
    fourier R D.sources.dq (D.realization.theta D.probe) 1 = D.coefficient := by
  exact tendsto_nhds_unique (fourier_residue_tendsto D.realization D.probe 1) D.period_limit

theorem detected (D : PeriodSource R N) :
    fourier R D.sources.dq (D.realization.theta D.probe) 1 ≠ 0 := by
  rw [D.period_eq]
  exact D.coefficient_ne

theorem residue_ne (D : PeriodSource R N) : D.realization.theta D.probe ≠ 0 := by
  intro hz
  apply D.detected
  simp [hz, MomentSources.fourier]

theorem flat_ne (D : PeriodSource R N) : (D.sources.flat D.probe).val 0 ≠ 0 := by
  intro hz
  have hx : (⟨(D.sources.flat D.probe).val 0,
      Submodule.subset_span ⟨D.probe, rfl⟩⟩ : SharedSource.flatScalarStage D.sources) = 0 :=
    Subtype.ext hz
  have h := SharedSource.realizedSourceResidue_companion D.realization D.probe
  rw [hx, map_zero] at h
  exact D.residue_ne h.symm

theorem integrable (D : PeriodSource R N) (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => D.realization.theta D.probe
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (Quotient.out q) * g) * star (adelicTraceQuotientCharacter F q : ℂ)) D.sources.dq :=
  theta_period_integrable D.realization D.probe g
end PeriodSource

structure Dictionary extends PeriodSource R N where
  finiteData : ∀ q, LocalImageData R q
  references : ∀ p, actualLocal R finiteData p
  bad : Finset (KPHilbert.Place F)
  bad_exact : ∀ p, p ∈ bad ↔ (∃ w : InfinitePlace F, p = Sum.inl w) ∨
    (∃ q : KPFinitePlace F, p = Sum.inr q ∧ q ∈ R.A.Sf)
  scalarSlot : R.A.Sf
  coreMap : RestrictedTensorSimple.Core (actualLocal R finiteData) references bad →ₗ[ℂ] Functions R
  selected : R.A.UnitQuotient → RestrictedTensorSimple.Core (actualLocal R finiteData) references bad
  selected_eq : ∀ v, coreMap (selected v) = realization.theta v
  selected_frozen_stage : ∀ v, ∃ (s : RestrictedTensorSimple.Level bad)
    (x : ∀ p : s.val, actualLocal R finiteData p), s.val = bad ∧
      selected v = RestrictedTensorSimple.stageInclusion _ references bad s (PiTensorProduct.tprod ℂ x)

namespace Dictionary
variable {R N}
theorem image_ne (D : Dictionary R N) : D.coreMap (D.selected D.probe) ≠ 0 := by
  rw [D.selected_eq]
  exact D.toPeriodSource.residue_ne

theorem selected_ne (D : Dictionary R N) : D.selected D.probe ≠ 0 := by
  intro hz
  exact D.image_ne (by rw [hz, map_zero])

theorem core_not_subsingleton (D : Dictionary R N) :
    ¬ Subsingleton (RestrictedTensorSimple.Core (actualLocal R D.finiteData) D.references D.bad) := by
  intro h
  exact D.selected_ne (@Subsingleton.elim _ h _ _)

theorem reference_ne_zero (D : Dictionary R N) (p : KPHilbert.Place F)
    (hp : p ∉ D.bad) : D.references p ≠ 0 := by
  obtain ⟨s, x, hs, hx⟩ := D.selected_frozen_stage D.probe
  have hps : p ∉ s.val := by rwa [hs]
  let t : RestrictedTensorSimple.Level D.bad :=
    ⟨insert p s.val, s.property.trans (Finset.subset_insert _ _)⟩
  let y : ∀ j : t.val, actualLocal R D.finiteData j :=
    fun j => if h : j.val ∈ s.val then x ⟨j.val, h⟩ else D.references j
  have htrans : RestrictedTensorSimple.stageInclusion _ D.references D.bad t
      (PiTensorProduct.tprod ℂ y) = D.selected D.probe := by
    rw [hx, ← RestrictedTensorSimple.insert_pure (actualLocal R D.finiteData)
      D.references s.val t.val (Finset.subset_insert p s.val) x]
    exact Module.DirectLimit.of_f
  intro hz
  have hy : y ⟨p, Finset.mem_insert_self _ _⟩ = 0 := by simp [y, hps, hz]
  have hzero : PiTensorProduct.tprod ℂ y = 0 :=
    (PiTensorProduct.tprod ℂ).map_coord_zero ⟨p, Finset.mem_insert_self _ _⟩ hy
  exact D.selected_ne (by rw [← htrans, hzero, map_zero])

theorem initial_pure_nonzero (D : Dictionary R N) :
    ∃ (s : RestrictedTensorSimple.Level D.bad)
      (x : ∀ p : s.val, actualLocal R D.finiteData p),
      s.val = D.bad ∧
      D.selected D.probe = RestrictedTensorSimple.stageInclusion _ D.references D.bad s
        (PiTensorProduct.tprod ℂ x) ∧
      PiTensorProduct.tprod ℂ x ≠ 0 ∧ ∀ p, x p ≠ 0 := by
  obtain ⟨s, x, hs, hx⟩ := D.selected_frozen_stage D.probe
  have hn : PiTensorProduct.tprod ℂ x ≠ 0 := by
    intro hz
    exact D.selected_ne (by rw [hx, hz, map_zero])
  refine ⟨s, x, hs, hx, hn, ?_⟩
  intro p hp
  exact hn ((PiTensorProduct.tprod ℂ).map_coord_zero p hp)
end Dictionary

structure Faithful extends Dictionary R N where
  core_injective : Function.Injective coreMap
  regular : ∀ x, coreMap x ∈ regularResidualFunctions R

structure Generated extends Faithful R N where
  generated : ∀ x, coreMap x ∈ hcHeckeSpan realization

namespace Generated
variable {R N}
def tensorHC (D : Generated R N) : TensorHC R N where
  toJointRealizedFlatSources := D.toJointRealizedFlatSources
  finiteData := D.finiteData
  references := D.references
  bad := D.bad
  bad_exact := D.bad_exact
  scalarSlot := D.scalarSlot
  coreMap := D.coreMap
  selected := D.selected
  selected_eq := D.selected_eq
  selected_frozen_stage := D.selected_frozen_stage
  core_injective := D.core_injective
  regular := D.regular
  generated := D.generated

theorem same_residue (D : Generated R N) (x) :
    D.coreMap x ∈ sameResidueModule D.realization :=
  ⟨D.generated x, D.regular x⟩

theorem integrable (D : Generated R N) (x) (g : Group R) :
    Integrable (fun q : KPAdditiveQuotient F => D.coreMap x
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (Quotient.out q) * g) * star (adelicTraceQuotientCharacter F q : ℂ)) D.sources.dq :=
  sameResidue_period_integrable D.realization (D.same_residue x) g
end Generated

structure FiniteCovariant extends Generated R N where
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

structure ComplexCovariant extends FiniteCovariant R N where
  complex_intertwining : ∀ (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
    (s : RestrictedTensorSimple.Level bad) (hw : Sum.inl w ∈ s.val)
    (x : ∀ p : s.val, actualLocal R finiteData p) g,
    coreMap (RestrictedTensorSimple.stageInclusion _ references bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w, hw⟩
        (KPGlobalResidualConstruction.complexCoreSU2Action k (x ⟨Sum.inl w, hw⟩))))) g =
    coreMap (RestrictedTensorSimple.stageInclusion _ references bad s (PiTensorProduct.tprod ℂ x))
      (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k)

def ComplexCovariant.tensorDetected (D : ComplexCovariant R N) : TensorDetected R N where
  toTensorHC := D.toGenerated.tensorHC
  finite_intertwining := D.finite_intertwining
  complex_intertwining := D.complex_intertwining
  detected := ⟨D.probe, D.toPeriodSource.detected⟩

end DedekindZetaZeroFree.FourierContinuation.NonDegenerate

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.QuotientRealizations.FiniteTensorMaps
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.DetectedDictionary
open MomentSources TensorActionSource NonDegenerate
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem dictionary_of_source_stages
    (D : PeriodSource R N) (M : ∀ q, LocalImageData R q)
    (e : ∀ p, plusLocal R M p) (bad : Finset (KPHilbert.Place F))
    (hbad : ∀ p, p ∈ bad ↔ (∃ w : InfinitePlace F, p = Sum.inl w) ∨
      (∃ q : KPFinitePlace F, p = Sum.inr q ∧ q ∈ R.A.Sf))
    (slot : R.A.Sf)
    (L : ∀ s : RestrictedTensorSimple.Level bad,
      RestrictedTensorSimple.Stage (plusLocal R M) s.val →ₗ[ℂ] Functions R)
    (hL : ∀ s t (hst : s ≤ t) x,
      L t (RestrictedTensorSimple.transition (plusLocal R M) e bad s t hst x) = L s x)
    (hlocal : ∀ (s : RestrictedTensorSimple.Level bad)
      (x : ∀ p : s.val, plusLocal R M p) (p : s.val),
      sourceQuotient R M p (x p) = 0 → L s (PiTensorProduct.tprod ℂ x) = 0)
    (a : R.A.UnitQuotient → ∀ p : bad, plusLocal R M p)
    (ha : ∀ v, L ⟨bad, le_rfl⟩ (PiTensorProduct.tprod ℂ (a v)) =
      D.realization.theta v) :
    ∃ B : Dictionary R N, B.toPeriodSource = D ∧
      B.coreMap (B.selected B.probe) ≠ 0 := by
  obtain ⟨b, hb, _⟩ := sourceCore_descent R M e bad L hL hlocal
  let references := fun p => sourceQuotient R M p (e p)
  let s : RestrictedTensorSimple.Level bad := ⟨bad, le_rfl⟩
  let selected := fun v => RestrictedTensorSimple.stageInclusion (actualLocal R M)
    references bad s (sourceStageQuotient R M bad (PiTensorProduct.tprod ℂ (a v)))
  have hs (v) : b (selected v) = D.realization.theta v :=
    (hb s (PiTensorProduct.tprod ℂ (a v))).trans (ha v)
  let B : Dictionary R N := {
    toPeriodSource := D
    finiteData := M
    references := references
    bad := bad
    bad_exact := hbad
    scalarSlot := slot
    coreMap := b
    selected := selected
    selected_eq := hs
    selected_frozen_stage := by
      intro v
      refine ⟨s, fun p => sourceQuotient R M p (a v p), rfl, ?_⟩
      simp only [selected, sourceStageQuotient, PiTensorProduct.map_tprod]
      rfl }
  exact ⟨B, rfl, B.image_ne⟩

theorem dictionary_of_realized_source_stages
    (D : PeriodSource R N) (M : ∀ q, LocalImageData R q)
    (e : ∀ p, plusLocal R M p) (bad : Finset (KPHilbert.Place F))
    (hbad : ∀ p, p ∈ bad ↔ (∃ w : InfinitePlace F, p = Sum.inl w) ∨
      (∃ q : KPFinitePlace F, p = Sum.inr q ∧ q ∈ R.A.Sf))
    (slot : R.A.Sf)
    (A : ∀ s : RestrictedTensorSimple.Level bad,
      RestrictedTensorSimple.Stage (plusLocal R M) s.val →ₗ[ℂ]
        SharedSource.flatScalarStage D.sources)
    (hA : ∀ s t (hst : s ≤ t) x,
      A t (RestrictedTensorSimple.transition (plusLocal R M) e bad s t hst x) = A s x)
    (hlocal : ∀ (s : RestrictedTensorSimple.Level bad)
      (x : ∀ p : s.val, plusLocal R M p) (p : s.val),
      sourceQuotient R M p (x p) = 0 →
        (SharedSource.realizedSourceResidue D.realization (A s (PiTensorProduct.tprod ℂ x))).val = 0)
    (a : R.A.UnitQuotient → ∀ p : bad, plusLocal R M p)
    (ha : ∀ v, A ⟨bad, le_rfl⟩ (PiTensorProduct.tprod ℂ (a v)) =
      ⟨(D.sources.flat v).val 0, Submodule.subset_span ⟨v, rfl⟩⟩) :
    ∃ B : Dictionary R N, B.toPeriodSource = D ∧
      B.coreMap (B.selected B.probe) ≠ 0 := by
  let L := fun s => (FourierContinuation.translateSpan D.realization).subtype.comp
    ((SharedSource.realizedSourceResidue D.realization).comp (A s))
  refine dictionary_of_source_stages D M e bad hbad slot L ?_ hlocal a ?_
  · intro s t hst x
    change (SharedSource.realizedSourceResidue D.realization
      (A t (RestrictedTensorSimple.transition (plusLocal R M) e bad s t hst x))).val = _
    rw [hA]
    rfl
  · intro v
    change (SharedSource.realizedSourceResidue D.realization
      (A ⟨bad, le_rfl⟩ (PiTensorProduct.tprod ℂ (a v)))).val = _
    rw [ha]
    exact SharedSource.realizedSourceResidue_companion D.realization v

end DedekindZetaZeroFree.FourierContinuation.DetectedDictionary

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.LocalCyclicity
section







noncomputable section
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open KPGlobalResidualConstruction

abbrev ComplexGenerator := KPCplxCharacterHaar.ComplexSU2 ⊕ Fin 6

def complexGenerator : ComplexGenerator → Module.End ℂ complexCore
  | Sum.inl k => complexCoreCompactLinearMap k
  | Sum.inr i => NativeComplexHCOperators.operators i

def complexWord : List ComplexGenerator → Module.End ℂ complexCore
  | [] => LinearMap.id
  | a :: w => (complexGenerator a).comp (complexWord w)

def complexWordSpan (v : complexCore) : Submodule ℂ complexCore :=
  Submodule.span ℂ (Set.range (fun w => complexWord w v))

theorem complexWordSpan_generator (v : complexCore) (a : ComplexGenerator)
    (x : complexCore) (hx : x ∈ complexWordSpan v) :
    complexGenerator a x ∈ complexWordSpan v := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact Submodule.subset_span ⟨a :: w, rfl⟩
  | zero => simpa using (complexWordSpan v).zero_mem
  | add x y hx hy ihx ihy =>
    simpa using (complexWordSpan v).add_mem ihx ihy
  | smul c x hx ih =>
    simpa using (complexWordSpan v).smul_mem c ih

private theorem complexWordSpan_algebra (v : complexCore)
    (a : NativeComplexHCSource.algebra NativeComplexHCOperators.operators)
    (x : complexCore) (hx : x ∈ complexWordSpan v) :
    a.val x ∈ complexWordSpan v := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction generalizing x with
  | mem a ha =>
    rcases ha with ⟨k, rfl⟩ | ⟨i, rfl⟩
    · exact complexWordSpan_generator v (Sum.inl k) x hx
    · exact complexWordSpan_generator v (Sum.inr i) x hx
  | algebraMap c => exact (complexWordSpan v).smul_mem c hx
  | add a b ha hb iha ihb =>
    exact (complexWordSpan v).add_mem (iha x hx) (ihb x hx)
  | mul a b ha hb iha ihb => exact iha _ (ihb x hx)

theorem complexWordSpan_eq_top (v : complexCore) (hv : v ≠ 0) :
    complexWordSpan v = ⊤ := by
  letI := NativeComplexHCAlgebraic.native_operators_simple
  let W : Submodule (NativeComplexHCSource.algebra NativeComplexHCOperators.operators)
      complexCore := {
    carrier := complexWordSpan v
    zero_mem' := (complexWordSpan v).zero_mem
    add_mem' := (complexWordSpan v).add_mem
    smul_mem' := fun a x hx => complexWordSpan_algebra v a x hx }
  have hvW : v ∈ W := Submodule.subset_span ⟨[], rfl⟩
  have hW : W ≠ ⊥ := by
    intro h
    exact hv (show v ∈ (⊥ : Submodule _ complexCore) from h ▸ hvW)
  have ht : W = ⊤ := (eq_bot_or_eq_top W).resolve_left hW
  apply Submodule.eq_top_iff'.mpr
  intro x
  exact show x ∈ W from ht ▸ Submodule.mem_top

theorem irreducible_orbit_span {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) (v : V) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range (fun g : G => ρ g v)) = ⊤ := by
  letI := hρ
  let W : Subrepresentation ρ := {
    toSubmodule := Submodule.span ℂ (Set.range (fun g : G => ρ g v))
    apply_mem_toSubmodule := by
      intro g x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact Submodule.subset_span ⟨g * k, by simp [map_mul]⟩
      | zero => simp
      | add x y hx hy ihx ihy => simpa using Submodule.add_mem _ ihx ihy
      | smul c x hx ih => simpa using Submodule.smul_mem _ c ih }
  have hvW : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
  have hW : W = ⊤ := (eq_bot_or_eq_top W).resolve_left (by
    intro h
    exact hv (show v ∈ (⊥ : Subrepresentation ρ) from h ▸ hvW))
  exact congrArg Subrepresentation.toSubmodule hW

open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (M : ∀ q, LocalImageData R q)

theorem finite_orbit_span (q : KPFinitePlace F)
    (v : actualLocal R M (Sum.inr q)) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range (fun a =>
      KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12
        R.A.primitive_zeta12 q (M q).inducing (M q).inducing.polarization
        (M q).haar (M q).haar_integer a v)) = ⊤ := by
  apply irreducible_orbit_span _ _ v hv
  exact (KPRankOneShellRepair.ActualSourcePredicates.actual_images_irreducible_of_length
    F R.A.zeta12 R.A.primitive_zeta12 q (M q).inducing
    (M q).inducing.polarization (M q).haar (M q).haar_integer).1.2

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end
