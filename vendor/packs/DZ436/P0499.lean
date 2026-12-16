-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0453
public import DZ436.P0483
public import DZ436.P0352
public import DZ436.P0427
public import DZ436.P0468
public import DZ436.P0425
public import DZ436.P0456
public import DZ436.P0485
public import DZ436.P0479
public import DZ436.P0489
public import Mathlib

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.SectionSpaces.CompactTailTruncation
section






section

noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.RepresentationTheory.ActualSectorTestDensity.CompactTailSources

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualCotangentMeasurableFamilies
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem continuous_labeledA_placeEquiv :
    Continuous (labeledA (placeEquiv F ζ hζ)) := by
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous

private theorem measurable_q (a : Chart (U := U) (H := H)) :
    Measurable (KPContCotangentOverlapRationalBranches.q a) := by
  have hcm : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
    have he : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) =
        (H.atlas U).components ∘ Sigma.mk a.component := by
      funext x; exact ((H.atlas U).components_formula a.component x).symm
    rw [he]
    exact ((H.atlas U).components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk).continuous
  have hproj : Measurable (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) :=
    measurable_quotient_mk''
  have hcomp : KPContCotangentOverlapRationalBranches.q a =
      KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      ∘ KPCuspSiegel.projection F
          (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
      ∘ labeledA (placeEquiv F ζ hζ) := rfl
  rw [hcomp]
  exact hcm.measurable.comp (hproj.comp continuous_labeledA_placeEquiv.measurable)

private theorem q_isotropyArrow (a : Chart (U := U) (H := H)) (γ : Gamma a) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ omega a) :
    KPContCotangentOverlapRationalBranches.q a ((isotropyArrow a γ).psi x) =
      KPContCotangentOverlapRationalBranches.q a x := by
  simp only [KPContCotangentOverlapRationalBranches.q]
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U
    ((H.atlas U).representative a.component))
  simp only [Arrow.psi, coordinateMap, isotropyArrow, isotropyChart,
    ChartKind.representative, inv_one, one_mul, mul_one]
  have hh (z : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    funext k; simp [labeledA, labeledAInv]
  rw [hh]
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  exact MulAction.mem_orbit_iff.mpr ⟨γ.val.1.val, rfl⟩

private theorem q_actualBranch {a b : Chart (U := U) (H := H)} (e : ActualBranch a b)
    (x : KPContCotangentActualOverlap.M F) :
    KPContCotangentOverlapRationalBranches.q b (e.arrow.psi x) =
      KPContCotangentOverlapRationalBranches.q a x := by
  rcases a with ⟨i, ca, oa, da, dao, dac, das, dai⟩
  rcases b with ⟨j, cb, ob, db, dbo, dbc, dbs, dbi⟩
  rcases e with ⟨h, e, hs, ht, hl⟩
  dsimp at h
  subst j
  simp only [KPContCotangentOverlapRationalBranches.q]
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U
    ((H.atlas U).representative i))
  simp only [Arrow.psi, coordinateMap, targetChart, isotropyChart,
    ChartKind.representative, inv_one, one_mul, mul_one]
  have ha (v : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) v) = v := by
    funext k; simp [labeledA, labeledAInv]
  rw [ha]
  apply Quotient.sound
  exact ⟨e.gamma, rfl⟩

private theorem sectionNorm_indicator_of_coeff
    (s u : Sections F ζ hζ U R P H) (D : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (h : ∀ i x, (u i).val x =
      (if Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
          (x, (H.atlas U).representative i) ∈ D then (s i).val x else 0)) :
    sectionNorm F ζ hζ U R P H u = D.indicator (sectionNorm F ζ hζ U R P H s) := by
  funext b
  obtain ⟨⟨i, y⟩, rfl⟩ := (H.atlas U).components.surjective b
  refine Quotient.inductionOn y (fun x => ?_)
  have hbc : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ =
      Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
        (x, (H.atlas U).representative i) := by
    rw [(H.atlas U).components_formula]
    rfl
  rw [sectionNorm_component, hbc]
  by_cases hx : Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
      (x, (H.atlas U).representative i) ∈ D
  · rw [Set.indicator_of_mem hx, h i x, if_pos hx, ← hbc, sectionNorm_component]
  · rw [Set.indicator_of_notMem hx, h i x, if_neg hx]
    simp

private theorem sectionNorm_indicator_of_coeff_neg
    (s u : Sections F ζ hζ U R P H) (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (h : ∀ i x, (u i).val x =
      (if Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
          (x, (H.atlas U).representative i) ∈ E then 0 else (s i).val x)) :
    sectionNorm F ζ hζ U R P H u = Eᶜ.indicator (sectionNorm F ζ hζ U R P H s) := by
  funext b
  obtain ⟨⟨i, y⟩, rfl⟩ := (H.atlas U).components.surjective b
  refine Quotient.inductionOn y (fun x => ?_)
  have hbc : (H.atlas U).components ⟨i, Quotient.mk _ x⟩ =
      Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
        (x, (H.atlas U).representative i) := by
    rw [(H.atlas U).components_formula]
    rfl
  rw [sectionNorm_component, hbc]
  by_cases hx : Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
      (x, (H.atlas U).representative i) ∈ E
  · rw [Set.indicator_of_notMem (by simp [Set.mem_compl_iff, hx]), h i x, if_pos hx]
    simp
  · rw [Set.indicator_of_mem (by simp [Set.mem_compl_iff, hx]), h i x, if_neg hx,
      ← hbc, sectionNorm_component]

private theorem sectionNorm_nonneg' (s : Sections F ζ hζ U R P H)
    (b : KPMsFixedHaarDisintegration.Spherical F ζ hζ U) :
    0 ≤ sectionNorm F ζ hζ U R P H s b := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (H.atlas U).components.surjective b
  refine Quotient.inductionOn y (fun x => ?_)
  rw [sectionNorm_component]
  exact norm_nonneg _

private theorem squaredNorm_indicator_of_sectionNorm
    {u w : Sections F ζ hζ U R P H} {D : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)}
    (h : sectionNorm F ζ hζ U R P H u =
      D.indicator (sectionNorm F ζ hζ U R P H w)) :
    squaredNorm F ζ hζ U R P H u = D.indicator (squaredNorm F ζ hζ U R P H w) := by
  funext b
  have hb := congrFun h b
  by_cases hD : b ∈ D
  · rw [Set.indicator_of_mem hD] at hb
    simp only [squaredNorm, hb, Set.indicator_of_mem hD]
  · rw [Set.indicator_of_notMem hD] at hb
    simp only [squaredNorm, hb, Set.indicator_of_notMem hD]
    simp

structure ScalarIndicatorSpec (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (s t : BorelL2Sections F ζ hζ U R P H) : Prop where
  coefficients : ∀ (i : Fin (H.atlas U).componentCount) (x : KPFiniteCuspAtlas.SymmetricSpace F),
    (t.val i).val x =
      (if Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
          (x, (H.atlas U).representative i) ∈ E then (s.val i).val x else 0)
  norm : sectionNorm F ζ hζ U R P H t.val =
    E.indicator (sectionNorm F ζ hζ U R P H s.val)
  error : squaredNorm F ζ hζ U R P H (s.val - t.val) =
    Eᶜ.indicator (squaredNorm F ζ hζ U R P H s.val)
  integral_le : normIntegral F ζ hζ U R P H t.val ≤ normIntegral F ζ hζ U R P H s.val

structure CotangentIndicatorSpec (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (r t : Family (U := U) (H := H)) : Prop where
  coefficients : ∀ (a : Chart (U := U) (H := H))
      (x : KPContCotangentOverlapRationalBranches.omega a),
    coefficient t a x =
      (if KPContCotangentOverlapRationalBranches.q a x.val ∈ E
        then coefficient r a x else 0)
  norm : normSquare t = E.indicator (normSquare r)
  error : normSquare (r - t) = Eᶜ.indicator (normSquare r)
  integral_le :
    (∫⁻ b, ENNReal.ofReal (normSquare t b : ℝ) ∂baseMeasure (U := U) (R := R) (P := P)) ≤
      ∫⁻ b, ENNReal.ofReal (normSquare r b : ℝ) ∂baseMeasure (U := U) (R := R) (P := P)

theorem indicator_truncation (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hE : MeasurableSet E) :
    (∀ s : BorelL2Sections F ζ hζ U R P H,
      ∃ t : BorelL2Sections F ζ hζ U R P H, ScalarIndicatorSpec E s t) ∧
    (∀ r : Family (U := U) (H := H),
      ∃ t : Family (U := U) (H := H), CotangentIndicatorSpec E r t) := by
  classical
  constructor
  · intro s
    let tSec : Sections F ζ hζ U R P H := fun i =>
      ⟨fun x => if Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
          (x, (H.atlas U).representative i) ∈ E then (s.val i).val x else 0, by
        refine ⟨?_, ?_⟩
        · intro x
          by_cases hx : Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
              (x, (H.atlas U).representative i) ∈ E
          · dsimp only; rw [if_pos hx]; exact (s.val i).property.1 x
          · dsimp only; rw [if_neg hx]; exact (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).zero_mem
        · intro γ x
          have hq : Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
              ((γ : KPCuspArithmetic.PGL2 F) • x, (H.atlas U).representative i) =
              Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
                (x, (H.atlas U).representative i) := by
            obtain ⟨ε, u, hu⟩ := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ U
              ((H.atlas U).representative i) γ
            refine Quotient.sound ⟨γ⁻¹, ε, u, by simp, ?_⟩
            calc (H.atlas U).representative i
                = (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)⁻¹ *
                    (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
                      (H.atlas U).representative i) := by group
              _ = (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)⁻¹ *
                    (KPCuspGenuineMonodromy.central F ζ hζ ε *
                      (H.atlas U).representative i * u) := by rw [hu]
              _ = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ⁻¹ *
                    KPCuspGenuineMonodromy.central F ζ hζ ε *
                      (H.atlas U).representative i * u := by
                    rw [map_inv]; group
          by_cases hx : Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
              (x, (H.atlas U).representative i) ∈ E
          · dsimp only; rw [if_pos (hq ▸ hx), if_pos hx, (s.val i).property.2 γ x]
          · dsimp only; rw [if_neg (hq ▸ hx), if_neg hx, mul_zero]
      ⟩
    have hnorm : sectionNorm F ζ hζ U R P H tSec =
        E.indicator (sectionNorm F ζ hζ U R P H s.val) :=
      sectionNorm_indicator_of_coeff s.val tSec E (fun i x => rfl)
    have hmeas : ∀ i, Measurable (tSec i).val := by
      intro i
      have hcond : MeasurableSet {x : KPCuspGenuineMonodromy.SymmetricSpace F |
          Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
            (x, (H.atlas U).representative i) ∈ E} := by
        apply hE.preimage
        exact (continuous_quotient_mk'.comp
          (continuous_id.prodMk continuous_const)).measurable
      simpa only [tSec, Set.mem_setOf_eq] using
        Measurable.ite hcond (s.property.1 i) measurable_const
    have hle : ∀ b, squaredNorm F ζ hζ U R P H tSec b ≤
        squaredNorm F ζ hζ U R P H s.val b := by
      intro b
      have hL : E.indicator (sectionNorm F ζ hζ U R P H s.val) b ≤
          sectionNorm F ζ hζ U R P H s.val b := by
        by_cases h : b ∈ E
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact sectionNorm_nonneg' s.val b
      have hL0 : 0 ≤ E.indicator (sectionNorm F ζ hζ U R P H s.val) b := by
        by_cases h : b ∈ E
        · rw [Set.indicator_of_mem h]; exact sectionNorm_nonneg' s.val b
        · rw [Set.indicator_of_notMem h]
      have h2 : (E.indicator (sectionNorm F ζ hζ U R P H s.val) b) ^ 2 ≤
          (sectionNorm F ζ hζ U R P H s.val b) ^ 2 := pow_le_pow_left₀ hL0 hL 2
      simp only [squaredNorm]
      rw [hnorm]
      exact ENNReal.ofReal_le_ofReal h2
    have hfin : normIntegral F ζ hζ U R P H tSec < ⊤ := by
      refine lt_of_le_of_lt ?_ s.property.2
      simp only [normIntegral]
      exact lintegral_mono hle
    refine ⟨⟨tSec, ⟨hmeas, hfin⟩⟩, ?_⟩
    refine ⟨fun i x => rfl, hnorm, ?_, ?_⟩
    ·
      have hcoeff : ∀ i x, ((s.val - tSec) i).val x =
          (if Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
              (x, (H.atlas U).representative i) ∈ E then 0 else (s.val i).val x) := by
        intro i x
        simp only [Pi.sub_apply, Submodule.coe_sub]
        by_cases h : Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
            (x, (H.atlas U).representative i) ∈ E
        · have ht : (tSec i).val x = (s.val i).val x := by
            simp only [tSec]; rw [if_pos h]
          rw [ht, sub_self, if_pos h]
        · have ht : (tSec i).val x = 0 := by
            simp only [tSec]; rw [if_neg h]
          rw [ht, sub_zero, if_neg h]
      exact squaredNorm_indicator_of_sectionNorm
        (sectionNorm_indicator_of_coeff_neg s.val (s.val - tSec) E hcoeff)
    · simp only [normIntegral]
      exact lintegral_mono hle
  · intro r
    let tFun : ChartFields F ζ hζ U R P H := fun a x =>
      if KPContCotangentOverlapRationalBranches.q a x.val ∈ E then r.val a x else 0
    have hisMeas : IsMeasurableCotangentFamily tFun := by
      refine ⟨?_, ?_, ?_⟩
      · intro a
        have hcond : MeasurableSet
            {x : KPContCotangentOverlapRationalBranches.omega a |
              KPContCotangentOverlapRationalBranches.q a x.val ∈ E} :=
          hE.preimage ((measurable_q a).comp measurable_subtype_coe)
        simpa only [tFun] using Measurable.ite hcond (r.property.1 a) measurable_const
      · intro a γ x hx
        have hq := q_isotropyArrow a γ x hx
        have hrc := r.property.2.1 a γ x hx
        by_cases hc : KPContCotangentOverlapRationalBranches.q a x ∈ E
        · have h1 : tFun a ⟨(isotropyArrow a γ).psi x, isotropy_mem a γ x hx⟩ =
              r.val a ⟨(isotropyArrow a γ).psi x, isotropy_mem a γ x hx⟩ := by
            simp only [tFun]; rw [if_pos (hq ▸ hc)]
          have h2 : tFun a ⟨x, hx⟩ = r.val a ⟨x, hx⟩ := by
            simp only [tFun]; rw [if_pos hc]
          rw [h1, h2, hrc]
        · have h1 : tFun a ⟨(isotropyArrow a γ).psi x, isotropy_mem a γ x hx⟩ = 0 := by
            simp only [tFun]; rw [if_neg (by rw [hq]; exact hc)]
          have h2 : tFun a ⟨x, hx⟩ = 0 := by
            simp only [tFun]; rw [if_neg hc]
          rw [h1, h2, map_zero]
      · intro a b e x hx
        have hq := q_actualBranch e x
        have hrc := r.property.2.2 a b e x hx
        by_cases hc : KPContCotangentOverlapRationalBranches.q a x ∈ E
        · have h1 : tFun b ⟨e.arrow.psi x, e.target_shrinking hx⟩ =
              r.val b ⟨e.arrow.psi x, e.target_shrinking hx⟩ := by
            simp only [tFun]; rw [if_pos (hq ▸ hc)]
          have h2 : tFun a ⟨x, e.source_shrinking hx⟩ =
              r.val a ⟨x, e.source_shrinking hx⟩ := by
            simp only [tFun]; rw [if_pos hc]
          rw [h1, h2, hrc]
        · have h1 : tFun b ⟨e.arrow.psi x, e.target_shrinking hx⟩ = 0 := by
            simp only [tFun]; rw [if_neg (by rw [hq]; exact hc)]
          have h2 : tFun a ⟨x, e.source_shrinking hx⟩ = 0 := by
            simp only [tFun]; rw [if_neg hc]
          rw [h1, h2, map_zero]
    let t : Family (U := U) (H := H) := ⟨tFun, hisMeas⟩
    have hnorm_sq : normSquare t = E.indicator (normSquare r) := by
      have huniq := (Classical.choose_spec (normSquare_descends t)).2
      exact (huniq _ (by
        refine ⟨(measurable_normSquare r).indicator hE, ?_⟩
        intro a x
        by_cases hc : KPContCotangentOverlapRationalBranches.q a x.val ∈ E
        · have ht : coefficient t a x = coefficient r a x := by
            simp only [coefficient, t, tFun]; rw [if_pos hc]
          rw [Set.indicator_of_mem hc, normSquare_chart r a x, ht]
        · have ht : coefficient t a x = 0 := by
            simp only [coefficient, t, tFun]; rw [if_neg hc]
          rw [Set.indicator_of_notMem hc, ht]; simp)).symm
    refine ⟨t, ?_⟩
    refine ⟨fun a x => rfl, hnorm_sq, ?_, ?_⟩
    · have huniq := (Classical.choose_spec (normSquare_descends (r - t))).2
      exact (huniq _ (by
        refine ⟨(measurable_normSquare r).indicator hE.compl, ?_⟩
        intro a x
        by_cases hc : KPContCotangentOverlapRationalBranches.q a x.val ∈ E
        · have ht : coefficient (r - t) a x = 0 := by
            have h2 : coefficient t a x = coefficient r a x := by
              simp only [coefficient, t, tFun]; rw [if_pos hc]
            simp only [coefficient, Pi.sub_apply, Submodule.coe_sub] at h2 ⊢
            rw [h2, sub_self]
          rw [Set.indicator_of_notMem (by simp [Set.mem_compl_iff, hc]), ht]; simp
        · have ht : coefficient (r - t) a x = coefficient r a x := by
            have h2 : coefficient t a x = 0 := by
              simp only [coefficient, t, tFun]; rw [if_neg hc]
            simp only [coefficient, Pi.sub_apply, Submodule.coe_sub] at h2 ⊢
            rw [h2, sub_zero]
          rw [Set.indicator_of_mem (by simp [Set.mem_compl_iff, hc]),
            normSquare_chart r a x, ht])).symm
    · apply lintegral_mono
      intro b
      apply ENNReal.ofReal_le_ofReal
      rw [hnorm_sq]
      by_cases h : b ∈ E
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; simp

def scalarIndicator (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hE : MeasurableSet E) (s : BorelL2Sections F ζ hζ U R P H) :
    BorelL2Sections F ζ hζ U R P H :=
  Classical.choose ((indicator_truncation E hE).1 s)

def cotangentBorelIndicator (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hE : MeasurableSet E) (r : Family (U := U) (H := H)) :
    Family (U := U) (H := H) :=
  Classical.choose ((indicator_truncation E hE).2 r)

theorem cotangentBorelIndicator_spec (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hE : MeasurableSet E) (r : Family (U := U) (H := H)) :
    CotangentIndicatorSpec E r (cotangentBorelIndicator E hE r) :=
  Classical.choose_spec ((indicator_truncation E hE).2 r)

def cotangentIndicator (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hE : MeasurableSet E) (r : SquareFiniteFamily (U := U) (H := H)) :
    SquareFiniteFamily (U := U) (H := H) :=
  ⟨cotangentBorelIndicator E hE r.val, by
    exact lt_of_le_of_lt (cotangentBorelIndicator_spec E hE r.val).integral_le r.property⟩

theorem scalarIndicator_spec (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hE : MeasurableSet E) (s : BorelL2Sections F ζ hζ U R P H) :
    ScalarIndicatorSpec E s (scalarIndicator E hE s) :=
  Classical.choose_spec ((indicator_truncation E hE).1 s)

theorem cotangentIndicator_spec (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hE : MeasurableSet E) (r : SquareFiniteFamily (U := U) (H := H)) :
    CotangentIndicatorSpec E r.val (cotangentIndicator E hE r).val :=
  cotangentBorelIndicator_spec E hE r.val

end DedekindZetaZeroFree.RepresentationTheory.ActualSectorTestDensity.CompactTailSources

end

end

section

noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory Topology Filter

namespace DedekindZetaZeroFree.RepresentationTheory.ActualSectorTestDensity

namespace CompactTailSources

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualCotangentMeasurableFamilies

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

noncomputable def compactExhaustion :
    ℕ → Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  compactCovering (KPFiniteCuspAtlas.rawXU F ζ hζ U)

theorem compactExhaustion_isCompact (n : ℕ) :
    IsCompact (compactExhaustion F ζ hζ U n) :=
  isCompact_compactCovering (KPFiniteCuspAtlas.rawXU F ζ hζ U) n

theorem compactExhaustion_measurable (n : ℕ) :
    MeasurableSet (compactExhaustion F ζ hζ U n) :=
  (compactExhaustion_isCompact F ζ hζ U n).isClosed.measurableSet

theorem compactExhaustion_monotone :
    Monotone (compactExhaustion F ζ hζ U) :=
  fun _ _ h => compactCovering_subset (KPFiniteCuspAtlas.rawXU F ζ hζ U) h

theorem compactExhaustion_covers :
    ⋃ n, compactExhaustion F ζ hζ U n = Set.univ :=
  iUnion_compactCovering (KPFiniteCuspAtlas.rawXU F ζ hζ U)

private theorem tendsto_indicator_compl_zero {α : Type*} (f : α → ℝ) (E : ℕ → Set α)
    (hmono : Monotone E) (hcov : ⋃ n, E n = Set.univ) (x : α) :
    Tendsto (fun n => (E n)ᶜ.indicator f x) atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (by rw [hcov]; exact Set.mem_univ x)
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_atTop.mpr ⟨N, fun n hn => hmono hn hN⟩] with n hn
  exact (Set.indicator_of_notMem (s := (E n)ᶜ) (f := f) (show x ∉ (E n)ᶜ from fun h => h hn)).symm

private theorem antitone_indicator_compl {α : Type*} (f : α → ℝ) (hf0 : ∀ y, 0 ≤ f y)
    (E : ℕ → Set α) (hmono : Monotone E) (x : α) :
    Antitone fun n => (E n)ᶜ.indicator f x :=
  antitone_nat_of_succ_le fun n => by
    by_cases hx : x ∈ (E (n + 1))ᶜ
    · have hx' : x ∈ (E n)ᶜ := fun h => hx (hmono (Nat.le_succ n) h)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · rw [Set.indicator_of_notMem hx]
      exact Set.indicator_nonneg (fun y _ => hf0 y) x

private theorem tendsto_setLIntegral_compl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ≥0∞) (hf : AEMeasurable f μ) (E : ℕ → Set α)
    (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hcov : ⋃ n, E n = Set.univ) (hfin : ∫⁻ a, f a ∂μ ≠ ∞) :
    Tendsto (fun n => ∫⁻ a, (E n)ᶜ.indicator f a ∂μ) atTop (𝓝 0) := by
  have hmeas : ∀ n, AEMeasurable (fun a => (E n)ᶜ.indicator f a) μ :=
    fun n => hf.indicator (hE n).compl
  have hanti : ∀ᵐ x ∂μ, Antitone fun n => (E n)ᶜ.indicator f x :=
    Filter.Eventually.of_forall fun x => antitone_nat_of_succ_le fun n => by
      by_cases hx : x ∈ (E (n + 1))ᶜ
      · have hx' : x ∈ (E n)ᶜ := fun h => hx (hmono (Nat.le_succ n) h)
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
  have h0 : ∫⁻ a, (E 0)ᶜ.indicator f a ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono fun a => Set.indicator_le_self _ _ a)
  have htend : ∀ᵐ x ∂μ, Tendsto (fun n => (E n)ᶜ.indicator f x) atTop (𝓝 0) :=
    Filter.Eventually.of_forall fun x => by
      obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (by rw [hcov]; exact Set.mem_univ x)
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_atTop.mpr ⟨N, fun n hn => hmono hn hN⟩] with n hn
      exact (Set.indicator_of_notMem (s := (E n)ᶜ) (f := f) (show x ∉ (E n)ᶜ from fun h => h hn)).symm
  have := lintegral_tendsto_of_tendsto_of_antitone hmeas hanti h0 htend
  simpa using this

private theorem tendsto_setIntegral_compl {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (hg : Integrable g μ) (hg0 : ∀ y, 0 ≤ g y) (E : ℕ → Set α)
    (hE : ∀ n, MeasurableSet (E n)) (hmono : Monotone E)
    (hcov : ⋃ n, E n = Set.univ) :
    Tendsto (fun n => ∫ a, (E n)ᶜ.indicator g a ∂μ) atTop (𝓝 0) := by
  have hf : ∀ n, Integrable (fun a => (E n)ᶜ.indicator g a) μ :=
    fun n => hg.indicator (hE n).compl
  have hanti : ∀ᵐ x ∂μ, Antitone fun n => (E n)ᶜ.indicator g x :=
    Filter.Eventually.of_forall fun x => antitone_indicator_compl g hg0 E hmono x
  have htend : ∀ᵐ x ∂μ, Tendsto (fun n => (E n)ᶜ.indicator g x) atTop (𝓝 0) :=
    Filter.Eventually.of_forall fun x => tendsto_indicator_compl_zero g E hmono hcov x
  have := integral_tendsto_of_tendsto_of_antitone hf (integrable_zero α ℝ μ) hanti htend
  simpa using this

private theorem norm_eq_sqrt_of_sq_eq {E : Type*} [NormedAddCommGroup E] {x : E} {A : ℝ}
    (h : ‖x‖ ^ 2 = A) : ‖x‖ = Real.sqrt A := by
  rw [← h, Real.sqrt_sq (norm_nonneg x)]

private theorem toSector_norm_sq (s : BorelL2Sections F ζ hζ U R P H) :
    ‖toSector F ζ hζ U R P H s‖ ^ 2 =
      (normIntegral F ζ hζ U R P H s.val).toReal := by
  rw [← KPContSectorLineL2Isometry.norm_sq F ζ hζ U R P H s]
  rfl

private theorem ofFamily_norm_sq (r : SquareFiniteFamily (U := U) (H := H)) :
    ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r‖ ^ 2 =
      ∫ x, (normSquare r.val x : ℝ)
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U :=
  KPContActualCotangentIntrinsicHilbertIntegral.norm_sq_eq_integral
    (KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H)
    (KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r) r rfl

private theorem coe_indicator (s : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (f : KPFiniteCuspAtlas.rawXU F ζ hζ U → NNReal)
    (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ((s.indicator f x : NNReal) : ℝ) = s.indicator (fun y => (f y : ℝ)) x := by
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp

theorem compact_indicator_norm_tendsto :
    (∀ s : BorelL2Sections F ζ hζ U R P H,
      Tendsto (fun n => ‖toSector F ζ hζ U R P H s -
        toSector F ζ hζ U R P H
          (scalarIndicator (compactExhaustion F ζ hζ U n)
            (compactExhaustion_measurable F ζ hζ U n) s)‖) atTop (𝓝 0)) ∧
    (∀ r : SquareFiniteFamily (U := U) (H := H),
      Tendsto (fun n => ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r -
        KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H
          (cotangentIndicator (compactExhaustion F ζ hζ U n)
            (compactExhaustion_measurable F ζ hζ U n) r)‖) atTop (𝓝 0)) := by
  constructor
  · intro s
    have hspec : ∀ n, ScalarIndicatorSpec (compactExhaustion F ζ hζ U n) s
        (scalarIndicator (compactExhaustion F ζ hζ U n)
          (compactExhaustion_measurable F ζ hζ U n) s) :=
      fun n => scalarIndicator_spec _ _ _
    have hconv : Tendsto (fun n => ∫⁻ b,
        ((compactExhaustion F ζ hζ U n)ᶜ).indicator
          (squaredNorm F ζ hζ U R P H s.val) b
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) atTop (𝓝 0) :=
      tendsto_setLIntegral_compl _ _
        (squaredNorm_measurable F ζ hζ U R P H s.val s.property.1).aemeasurable
        (compactExhaustion F ζ hζ U) (compactExhaustion_measurable F ζ hζ U)
        (compactExhaustion_monotone F ζ hζ U) (compactExhaustion_covers F ζ hζ U)
        (ne_of_lt s.property.2)
    have ha : Tendsto (fun n => normIntegral F ζ hζ U R P H
        (s - scalarIndicator (compactExhaustion F ζ hζ U n)
          (compactExhaustion_measurable F ζ hζ U n) s).val) atTop (𝓝 0) := by
      refine hconv.congr' ?_
      filter_upwards with n
      simp only [normIntegral]
      rw [Submodule.coe_sub, ← (hspec n).error]
    have haR : Tendsto (fun n => (normIntegral F ζ hζ U R P H
        (s - scalarIndicator (compactExhaustion F ζ hζ U n)
          (compactExhaustion_measurable F ζ hζ U n) s).val).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff
        (fun n => ne_of_lt (s - scalarIndicator (compactExhaustion F ζ hζ U n)
          (compactExhaustion_measurable F ζ hζ U n) s).property.2)).mpr ha
    have hnorm : ∀ n, ‖toSector F ζ hζ U R P H s -
        toSector F ζ hζ U R P H
          (scalarIndicator (compactExhaustion F ζ hζ U n)
            (compactExhaustion_measurable F ζ hζ U n) s)‖ =
        Real.sqrt ((normIntegral F ζ hζ U R P H
          (s - scalarIndicator (compactExhaustion F ζ hζ U n)
            (compactExhaustion_measurable F ζ hζ U n) s).val).toReal) := by
      intro n
      have hlin : toSector F ζ hζ U R P H s -
          toSector F ζ hζ U R P H
            (scalarIndicator (compactExhaustion F ζ hζ U n)
              (compactExhaustion_measurable F ζ hζ U n) s) =
          toSector F ζ hζ U R P H (s - scalarIndicator (compactExhaustion F ζ hζ U n)
            (compactExhaustion_measurable F ζ hζ U n) s) :=
        (map_sub (toSector F ζ hζ U R P H) s _).symm
      rw [hlin]
      exact norm_eq_sqrt_of_sq_eq (toSector_norm_sq F ζ hζ U R P H _)
    have := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp haR
    simpa only [Real.sqrt_zero, Function.comp_def, hnorm] using this
  · intro r
    have hspec : ∀ n, CotangentIndicatorSpec (compactExhaustion F ζ hζ U n) r.val
        (cotangentIndicator (compactExhaustion F ζ hζ U n)
          (compactExhaustion_measurable F ζ hζ U n) r).val :=
      fun n => cotangentIndicator_spec _ _ _
    have hconv : Tendsto (fun n => ∫ x,
        ((compactExhaustion F ζ hζ U n)ᶜ).indicator
          (fun b => (normSquare r.val b : ℝ)) x
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) atTop (𝓝 0) :=
      tendsto_setIntegral_compl _ _
        (KPContActualCotangentIntrinsicHilbertIntegral.integrable_normSquare r)
        (fun b => NNReal.coe_nonneg _)
        (compactExhaustion F ζ hζ U) (compactExhaustion_measurable F ζ hζ U)
        (compactExhaustion_monotone F ζ hζ U) (compactExhaustion_covers F ζ hζ U)
    have ha : Tendsto (fun n => ∫ x,
        (normSquare (r - cotangentIndicator (compactExhaustion F ζ hζ U n)
          (compactExhaustion_measurable F ζ hζ U n) r).val x : ℝ)
        ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) atTop (𝓝 0) := by
      refine hconv.congr' ?_
      filter_upwards with n
      apply integral_congr_ae
      filter_upwards with x
      rw [← coe_indicator F ζ hζ U ((compactExhaustion F ζ hζ U n)ᶜ) (normSquare r.val) x]
      rw [Submodule.coe_sub]
      exact congrArg (fun v : NNReal => (v : ℝ)) (congrFun (hspec n).error x).symm
    have hnorm : ∀ n, ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r -
        KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H
          (cotangentIndicator (compactExhaustion F ζ hζ U n)
            (compactExhaustion_measurable F ζ hζ U n) r)‖ =
        Real.sqrt (∫ x, (normSquare
          (r - cotangentIndicator (compactExhaustion F ζ hζ U n)
            (compactExhaustion_measurable F ζ hζ U n) r).val x : ℝ)
          ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) := by
      intro n
      have hlin : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r -
          KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H
            (cotangentIndicator (compactExhaustion F ζ hζ U n)
              (compactExhaustion_measurable F ζ hζ U n) r) =
          KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H
            (r - cotangentIndicator (compactExhaustion F ζ hζ U n)
              (compactExhaustion_measurable F ζ hζ U n) r) :=
        (map_sub (KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H) r _).symm
      rw [hlin]
      exact norm_eq_sqrt_of_sq_eq (ofFamily_norm_sq F ζ hζ U R P H _)
    have := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp ha
    simpa only [Real.sqrt_zero, Function.comp_def, hnorm] using this

end CompactTailSources

end DedekindZetaZeroFree.RepresentationTheory.ActualSectorTestDensity

end

end

section

noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.RepresentationTheory.ActualSectorTestDensity

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualCotangentMeasurableFamilies

theorem compact_tail
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)),
      IsCompact K ∧ MeasurableSet K ∧
      ∃ (s : BorelL2Sections F ζ hζ U R P H)
        (r : SquareFiniteFamily (U := U) (H := H)),
        (∀ᵐ b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U,
          b ∉ K → sectionNorm F ζ hζ U R P H s.val b = 0) ∧
        (∀ᵐ b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U,
          b ∉ K → normSquare r.val b = 0) ∧
        ‖u - toSector F ζ hζ U R P H s‖ < ε ∧
        ‖v - KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r‖ < ε := by
  classical

  obtain ⟨g, hg, hgLp, hgu, f, hf, hfLp, hfg, hfu, hfeq, _⟩ :=
    KPContSectorExactBorelRepresentatives.exists_exact_borel_representative F ζ hζ R U u
  let f₀ : KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ U := ⟨f, hfeq⟩
  let f₁ : BorelL2Scalars F ζ hζ U R := ⟨f₀, hf, hfLp⟩
  let s₀ := borelS F ζ hζ U R P H f₁
  have hsu : toSector F ζ hζ U R P H s₀ = u := by
    apply Subtype.ext
    exact (scalarEmbedding_coe F ζ hζ U R P H f₁).trans hfu
  obtain ⟨r₀, hrv⟩ := KPContActualSectorCotangentL2.ofFamily_surjective F ζ hζ U R P H v
  obtain ⟨hs, hr⟩ := CompactTailSources.compact_indicator_norm_tendsto F ζ hζ U R P H
  have hsε := (hs s₀).eventually_lt_const hε
  have hrε := (hr r₀).eventually_lt_const hε
  obtain ⟨n, hsn, hrn⟩ := (hsε.and hrε).exists
  let K := CompactTailSources.compactExhaustion F ζ hζ U n
  have hK : MeasurableSet K := CompactTailSources.compactExhaustion_measurable F ζ hζ U n
  let s := CompactTailSources.scalarIndicator K hK s₀
  let r := CompactTailSources.cotangentIndicator K hK r₀
  refine ⟨K, CompactTailSources.compactExhaustion_isCompact F ζ hζ U n, hK, s, r,
    ?_, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun b hb => by
      rw [(CompactTailSources.scalarIndicator_spec K hK s₀).norm]
      exact Set.indicator_of_notMem hb _)
  · exact Filter.Eventually.of_forall (fun b hb => by
      rw [(CompactTailSources.cotangentIndicator_spec K hK r₀).norm]
      exact Set.indicator_of_notMem hb _)
  · simpa only [hsu] using hsn
  · simpa only [hrv] using hrn

end DedekindZetaZeroFree.RepresentationTheory.ActualSectorTestDensity

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.GenuineSector.SmoothTestDensity
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree

open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings

theorem kp_cont_actual_sector_test_density
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    (∀ (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) (ε : ℝ), 0 < ε →
      ∃ φ : S_U F ζ hζ U R P H, ‖u - iota φ‖ < ε) ∧
    (∀ (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H) (ε : ℝ), 0 < ε →
      ∃ W : T_U F ζ hζ U R P H, ‖v - j W‖ < ε) ∧
    DenseRange (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) ∧
    DenseRange (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) := by
  have approximate :
      ∀ (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
        (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H) (ε : ℝ), 0 < ε →
        ∃ (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H),
          ‖u - iota φ‖ < ε ∧ ‖v - j W‖ < ε := by
    intro u v ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    obtain ⟨K, hK, hKm, s, r, hs, hr, hu, hv⟩ :=
      RepresentationTheory.ActualSectorTestDensity.compact_tail F ζ hζ μG hμG U R hR P H
        realization u v (ε / 2) hhalf
    obtain ⟨n, C, _, _, ⟨partition⟩⟩ :=
      kp_cont_actual_sector_finite_support_partition F ζ hζ U R P H K Set.univ
        hK isOpen_univ (Set.subset_univ K)
    obtain ⟨f, w, hf, hw⟩ :=
      RepresentationTheory.ActualSectorTestDensity.finite_chart_approximation F ζ hζ μG hμG U R hR P H
        realization K Set.univ hK hKm isOpen_univ n C partition s r hs hr (ε / 2) hhalf
    refine ⟨∑ i, scalarZeroExtension (C i) (f i),
      ∑ i, cotangentZeroExtension (C i) (w i), ?_, ?_⟩
    · calc
        ‖u - iota (∑ i, scalarZeroExtension (C i) (f i))‖ ≤
            ‖u - KPContSectorLineL2Isometry.toSector F ζ hζ U R P H s‖ +
            ‖KPContSectorLineL2Isometry.toSector F ζ hζ U R P H s -
              iota (∑ i, scalarZeroExtension (C i) (f i))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hu hf
        _ = ε := add_halves ε
    · calc
        ‖v - j (∑ i, cotangentZeroExtension (C i) (w i))‖ ≤
            ‖v - KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r‖ +
            ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r -
              j (∑ i, cotangentZeroExtension (C i) (w i))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hv hw
        _ = ε := add_halves ε
  have scalarApprox :
      ∀ (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) (ε : ℝ), 0 < ε →
        ∃ φ : S_U F ζ hζ U R P H, ‖u - iota φ‖ < ε := by
    intro u ε hε
    obtain ⟨φ, _, hφ, _⟩ := approximate u 0 ε hε
    exact ⟨φ, hφ⟩
  have cotangentApprox :
      ∀ (v : KPContActualSectorCotangentL2.V F ζ hζ U R P H) (ε : ℝ), 0 < ε →
        ∃ W : T_U F ζ hζ U R P H, ‖v - j W‖ < ε := by
    intro v ε hε
    obtain ⟨_, W, _, hW⟩ := approximate 0 v ε hε
    exact ⟨W, hW⟩
  refine ⟨scalarApprox, cotangentApprox, ?_, ?_⟩
  · exact Metric.denseRange_iff.mpr (by simpa only [dist_eq_norm] using scalarApprox)
  · exact Metric.denseRange_iff.mpr (by simpa only [dist_eq_norm] using cotangentApprox)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.MeanHeightDescent
section






noncomputable section
open scoped Classical NumberField ContDiff
open Topology

namespace DedekindZetaZeroFree.KPActualCollarBuffer

private theorem central_comm
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (ε : rootsOfUnity 3 F) (c : KPCuspGenuineMonodromy.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
      ⟨ε, rfl⟩) c).symm

theorem actual_height_descent
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (τ : ℝ) (hτ : A.threshold ≤ τ) :
    let I := Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount
    let S := fun a : I => KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
      ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2)
    let L := fun (a : I) (z : KPCuspCharts.Coordinates F) =>
      Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
        (((A.cuspAtlas a.1).representative a.2 • KPCuspCharts.toArch F z),
          A.representative a.1)
    let E := fun a : I =>
      KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) ''
        KPFiniteCuspAtlas.endSet F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).representative a.2) τ
    let t := fun (a : I) (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) =>
      if h : ∃ z : KPCuspCharts.Coordinates F, τ < z.2 ∧ L a z = x
      then (Classical.choose h).2 else 0
    (∀ a, L a '' {z : KPCuspCharts.Coordinates F | τ < z.2} = E a) ∧
    (∀ a (z : KPCuspCharts.Coordinates F), τ < z.2 → t a (L a z) = z.2) ∧
    (∀ a, ContinuousOn (t a) (E a)) ∧
    (∀ a, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : KPCuspCharts.Coordinates F => t a (L a z)) {z | τ < z.2}) ∧
    (∀ a (g : S a) (z : KPCuspCharts.Coordinates F), τ < z.2 →
      t a (L a (((A.cuspAtlas a.1).geometry a.2).crossAction g z.1, z.2)) =
        t a (L a z)) ∧
    (∀ a (g : S a) (B : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk B = (g : KPCuspArithmetic.PGL2 F) → B 1 0 = 0 →
      ∀ (z : KPCuspCharts.Coordinates F), τ < z.2 →
        let D := (A.cuspAtlas a.1).parabolic a.2
        let z' := KPCuspCharts.affine F hF D.E D.integralUnits
          (D.ratio g) (B 0 1 / B 1 1) z
        L a z' = L a z ∧ t a (L a z') = t a (L a z)) := by
  let I := Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount
  let S := fun a : I => KPCuspArithmetic.conjugatedStabilizer F
    (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
    ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2)
  let L := fun (a : I) (z : KPCuspCharts.Coordinates F) =>
    Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
      (((A.cuspAtlas a.1).representative a.2 • KPCuspCharts.toArch F z), A.representative a.1)
  let E := fun a : I =>
    KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) ''
      KPFiniteCuspAtlas.endSet F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
        ((A.cuspAtlas a.1).representative a.2) τ
  let t := fun (a : I) (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) =>
    if h : ∃ z : KPCuspCharts.Coordinates F, τ < z.2 ∧ L a z = x
    then (Classical.choose h).2 else 0
  change (∀ a : I, L a '' {z : KPCuspCharts.Coordinates F | τ < z.2} = E a) ∧
    (∀ (a : I) (z : KPCuspCharts.Coordinates F), τ < z.2 → t a (L a z) = z.2) ∧
    (∀ a : I, ContinuousOn (t a) (E a)) ∧
    (∀ a : I, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : KPCuspCharts.Coordinates F => t a (L a z)) {z | τ < z.2}) ∧
    (∀ (a : I) (g : S a) (z : KPCuspCharts.Coordinates F), τ < z.2 →
      t a (L a (((A.cuspAtlas a.1).geometry a.2).crossAction g z.1, z.2)) = t a (L a z)) ∧
    (∀ (a : I) (g : S a) (B : Matrix.GeneralLinearGroup (Fin 2) F),
      Matrix.ProjGenLinGroup.mk B = (g : KPCuspArithmetic.PGL2 F) → B 1 0 = 0 →
      ∀ (z : KPCuspCharts.Coordinates F), τ < z.2 →
        let D := (A.cuspAtlas a.1).parabolic a.2
        let z' := KPCuspCharts.affine F hF D.E D.integralUnits (D.ratio g) (B 0 1 / B 1 1) z
        L a z' = L a z ∧ t a (L a z') = t a (L a z))

  have key : ∀ (a : I) (z z' : KPCuspCharts.Coordinates F), τ < z.2 → τ < z'.2 →
      L a z = L a z' → z.2 = z'.2 := by
    intro a z z' hz hz' hL
    have hthr : (A.cuspAtlas a.1).threshold = A.threshold := A.common_threshold a.1
    have hzt : (A.cuspAtlas a.1).threshold < z.2 :=
      lt_of_le_of_lt (by rw [hthr]; exact hτ) hz
    have hzt' : (A.cuspAtlas a.1).threshold < z'.2 :=
      lt_of_le_of_lt (by rw [hthr]; exact hτ) hz'
    have e1 : L a z = KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1)
        (KPFiniteCuspAtlas.endMap F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) τ
          (Quotient.mk _ (⟨z, hz⟩ : {p : KPCuspCharts.Coordinates F // τ < p.2}))) := rfl
    have e2 : L a z' = KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1)
        (KPFiniteCuspAtlas.endMap F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) τ
          (Quotient.mk _ (⟨z', hz'⟩ : {p : KPCuspCharts.Coordinates F // τ < p.2}))) := rfl
    have hcomp : Function.Injective (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1)) := by
      intro x y hxy
      have h1 : A.components ⟨a.1, x⟩ = A.components ⟨a.1, y⟩ := by
        rw [A.components_formula, A.components_formula]; exact hxy
      have h2 : (⟨a.1, x⟩ : (i : Fin A.componentCount) ×
          KPCuspSiegel.OrbitQuotient F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative i)))
          = ⟨a.1, y⟩ := A.components.injective h1
      exact (by cases h2; rfl : x = y)
    have hEmap : KPFiniteCuspAtlas.endMap F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) τ
          (Quotient.mk _ (⟨z, hz⟩ : {p : KPCuspCharts.Coordinates F // τ < p.2}))
        = KPFiniteCuspAtlas.endMap F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) τ
          (Quotient.mk _ (⟨z', hz'⟩ : {p : KPCuspCharts.Coordinates F // τ < p.2})) :=
      hcomp (e1.symm.trans (hL.trans e2))
    have hp : KPCuspSiegel.projection F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          (KPCuspSiegel.action F ((A.cuspAtlas a.1).representative a.2) (KPCuspCharts.toArch F z))
        = KPCuspSiegel.projection F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          (KPCuspSiegel.action F ((A.cuspAtlas a.1).representative a.2) (KPCuspCharts.toArch F z')) := by
      simpa only [KPFiniteCuspAtlas.endMap, Quotient.lift_mk] using hEmap
    have hp0 : KPFiniteCuspAtlas.endMap F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) (A.cuspAtlas a.1).threshold
          (Quotient.mk _ (⟨z, hzt⟩ : {p : KPCuspCharts.Coordinates F // (A.cuspAtlas a.1).threshold < p.2}))
        = KPFiniteCuspAtlas.endMap F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) (A.cuspAtlas a.1).threshold
          (Quotient.mk _ (⟨z', hzt'⟩ : {p : KPCuspCharts.Coordinates F // (A.cuspAtlas a.1).threshold < p.2})) := by
      simpa only [KPFiniteCuspAtlas.endMap, Quotient.lift_mk] using hp
    have hcls : Quotient.mk _ (⟨z, hzt⟩ : {p : KPCuspCharts.Coordinates F // (A.cuspAtlas a.1).threshold < p.2})
        = Quotient.mk _ (⟨z', hzt'⟩ : {p : KPCuspCharts.Coordinates F // (A.cuspAtlas a.1).threshold < p.2}) :=
      (A.cuspAtlas a.1).end_embedding a.2 |>.injective hp0
    let G := (A.cuspAtlas a.1).geometry a.2
    have hpair := congrArg (G.highPresentation (A.cuspAtlas a.1).threshold).symm hcls
    have hz1 : (G.highPresentation (A.cuspAtlas a.1).threshold).symm
          (Quotient.mk _ (⟨z, hzt⟩ : {p : KPCuspCharts.Coordinates F // (A.cuspAtlas a.1).threshold < p.2}))
        = (Quotient.mk _ z.1, (⟨z.2, hzt⟩ : Set.Ioi (A.cuspAtlas a.1).threshold)) := by
      conv_lhs => rw [← KPCuspCharts.ChartOutput.highPresentation_formula G (A.cuspAtlas a.1).threshold z.1
        (⟨z.2, hzt⟩ : Set.Ioi (A.cuspAtlas a.1).threshold)]
      exact (G.highPresentation (A.cuspAtlas a.1).threshold).symm_apply_apply _
    have hz1' : (G.highPresentation (A.cuspAtlas a.1).threshold).symm
          (Quotient.mk _ (⟨z', hzt'⟩ : {p : KPCuspCharts.Coordinates F // (A.cuspAtlas a.1).threshold < p.2}))
        = (Quotient.mk _ z'.1, (⟨z'.2, hzt'⟩ : Set.Ioi (A.cuspAtlas a.1).threshold)) := by
      conv_lhs => rw [← KPCuspCharts.ChartOutput.highPresentation_formula G (A.cuspAtlas a.1).threshold z'.1
        (⟨z'.2, hzt'⟩ : Set.Ioi (A.cuspAtlas a.1).threshold)]
      exact (G.highPresentation (A.cuspAtlas a.1).threshold).symm_apply_apply _
    have h2 := (Prod.mk.injEq _ _ _ _).mp (hz1.symm.trans (hpair.trans hz1'))
    exact congrArg Subtype.val h2.2
  have h2 : ∀ (a : I) (z : KPCuspCharts.Coordinates F), τ < z.2 → t a (L a z) = z.2 := by
    intro a z hz
    have hmem : ∃ z' : KPCuspCharts.Coordinates F, τ < z'.2 ∧ L a z' = L a z := ⟨z, hz, rfl⟩
    change (if h : ∃ z' : KPCuspCharts.Coordinates F, τ < z'.2 ∧ L a z' = L a z
      then (Classical.choose h).2 else 0) = z.2
    rw [dif_pos hmem]
    exact key a (Classical.choose hmem) z (Classical.choose_spec hmem).1 hz (Classical.choose_spec hmem).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro a
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨KPCuspSiegel.projection F (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          (((A.cuspAtlas a.1).representative a.2) • KPCuspCharts.toArch F z), ?_, ?_⟩
      · refine ⟨((A.cuspAtlas a.1).representative a.2) • KPCuspCharts.toArch F z, ?_, rfl⟩
        refine ⟨KPCuspCharts.toArch F z, ?_, rfl⟩
        simpa only [Set.mem_setOf_eq,
          KPCuspCharts.toArch_meanHeight F ((A.cuspAtlas a.1).geometry a.2).positive_dimension] using hz
      · rfl
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hy
      obtain ⟨u, hu, rfl⟩ := hw
      refine ⟨(KPCuspCharts.toArchHomeomorph F ((A.cuspAtlas a.1).geometry a.2).positive_dimension).symm u, ?_, ?_⟩
      · have hto : KPCuspCharts.toArch F
            ((KPCuspCharts.toArchHomeomorph F ((A.cuspAtlas a.1).geometry a.2).positive_dimension).symm u) = u :=
          (KPCuspCharts.toArchHomeomorph F ((A.cuspAtlas a.1).geometry a.2).positive_dimension).apply_symm_apply u
        have hh := KPCuspCharts.toArch_meanHeight F ((A.cuspAtlas a.1).geometry a.2).positive_dimension
            ((KPCuspCharts.toArchHomeomorph F ((A.cuspAtlas a.1).geometry a.2).positive_dimension).symm u)
        rw [hto] at hh
        simp only [Set.mem_setOf_eq]
        rw [← hh]
        simpa only [Set.mem_setOf_eq] using hu
      · have hto : KPCuspCharts.toArch F
            ((KPCuspCharts.toArchHomeomorph F ((A.cuspAtlas a.1).geometry a.2).positive_dimension).symm u) = u :=
          (KPCuspCharts.toArchHomeomorph F ((A.cuspAtlas a.1).geometry a.2).positive_dimension).apply_symm_apply u
        simp only [L, hto]
        rfl
  · exact h2
  ·
    intro a
    let C := A.cuspAtlas a.1
    let g := A.representative a.1
    let σ := C.representative a.2
    let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U g
    let G := C.geometry a.2
    have hcm : Topology.IsEmbedding (KPFiniteCuspAtlas.componentMap F ζ hζ U g) := by
      have h1 : KPFiniteCuspAtlas.componentMap F ζ hζ U g = ⇑A.components ∘ (Sigma.mk a.1) := by
        funext x; rw [Function.comp_apply, A.components_formula]
      rw [h1]
      exact A.components.isEmbedding.comp (Topology.IsEmbedding.sigmaMk)
    have hend : Topology.IsEmbedding (KPFiniteCuspAtlas.endMap F Γ (C.cusp a.2) σ τ) := by
      let eT := KPFiniteCuspAtlas.endMap F Γ (C.cusp a.2) σ τ
      let e₀ := KPFiniteCuspAtlas.endMap F Γ (C.cusp a.2) σ C.threshold
      let inc : Set.Ioi τ → Set.Ioi C.threshold := fun t =>
        ⟨t.val, lt_of_le_of_lt (show C.threshold ≤ τ from by
          rw [A.common_threshold a.1]; exact hτ) t.property⟩
      have hinc : Topology.IsEmbedding inc := by
        apply Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
        exact Topology.IsEmbedding.subtypeVal
      have heq : eT ∘ G.highPresentation τ =
          e₀ ∘ G.highPresentation C.threshold ∘ Prod.map id inc := by
        funext x
        rcases x with ⟨p, t⟩
        induction p using Quotient.inductionOn with
        | h p => simp only [Function.comp_apply, Prod.map_apply, id_eq,
            KPCuspCharts.ChartOutput.highPresentation_formula]; rfl
      have hcomp : Topology.IsEmbedding (eT ∘ G.highPresentation τ) := by
        rw [heq]
        exact (C.end_embedding a.2).comp ((G.highPresentation C.threshold).isEmbedding.comp
          (Topology.IsEmbedding.id.prodMap hinc))
      have hfinal := hcomp.comp (G.highPresentation τ).symm.isEmbedding
      have heq' : (eT ∘ G.highPresentation τ) ∘ (G.highPresentation τ).symm = eT := by
        funext x; simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
      rwa [heq'] at hfinal
    let Ψ : KPCuspCharts.CrossQuotient F (S a) × Set.Ioi τ → KPFiniteCuspAtlas.rawXU F ζ hζ U :=
      fun y => KPFiniteCuspAtlas.componentMap F ζ hζ U g
        (KPFiniteCuspAtlas.endMap F Γ (C.cusp a.2) σ τ (G.highPresentation τ y))
    have hΨ : Topology.IsEmbedding Ψ := hcm.comp (hend.comp (G.highPresentation τ).isEmbedding)
    have hrange : Set.range Ψ = E a := by
      have h1 : Set.range Ψ = KPFiniteCuspAtlas.componentMap F ζ hζ U g ''
          Set.range (KPFiniteCuspAtlas.endMap F Γ (C.cusp a.2) σ τ) := by
        rw [show Ψ = KPFiniteCuspAtlas.componentMap F ζ hζ U g ∘
              ((KPFiniteCuspAtlas.endMap F Γ (C.cusp a.2) σ τ) ∘ (G.highPresentation τ)) from rfl]
        rw [Set.range_comp, Set.range_comp, Set.range_eq_univ.mpr (G.highPresentation τ).surjective]
        simp
      rw [h1, KPFiniteCuspAtlas.endMap_range F G.positive_dimension Γ (C.cusp a.2) σ τ]
    rw [continuousOn_iff_continuous_restrict]
    let Ψ' : KPCuspCharts.CrossQuotient F (S a) × Set.Ioi τ ≃ₜ E a :=
      hΨ.toHomeomorph.trans (Homeomorph.setCongr hrange)
    have key2 : ∀ y, t a (Ψ y) = (y.2 : ℝ) := by
      rintro ⟨p, t'⟩
      induction p using Quotient.inductionOn with
      | h p =>
        have h1 : Ψ (Quotient.mk _ p, t') = L a (p, t'.val) := by
          show KPFiniteCuspAtlas.componentMap F ζ hζ U g
            (KPFiniteCuspAtlas.endMap F Γ (C.cusp a.2) σ τ
              ((G.highPresentation τ) (Quotient.mk _ p, t'))) = L a (p, t'.val)
          rw [KPCuspCharts.ChartOutput.highPresentation_formula]
          rfl
        rw [h1]
        exact h2 a (p, t'.val) t'.property
    have hx : ∀ x : E a, Ψ (Ψ'.symm x) = x.val := by
      intro x
      exact congrArg Subtype.val (Ψ'.apply_symm_apply x)
    have heq : (E a).domRestrict (t a) =
        (fun y : KPCuspCharts.CrossQuotient F (S a) × Set.Ioi τ => (y.2 : ℝ)) ∘ Ψ'.symm := by
      funext x
      simp only [Set.domRestrict, Function.comp_apply]
      rw [← hx x, key2]
    rw [heq]
    exact (continuous_subtype_val.comp continuous_snd).comp Ψ'.symm.continuous
  ·
    intro a
    refine (contDiff_snd (𝕜 := ℝ) (E := KPCuspCharts.Cross F) (F := ℝ)).contDiffOn.congr ?_
    intro z hz
    exact h2 a z hz
  ·
    intro a g z hz
    rw [h2 a (((A.cuspAtlas a.1).geometry a.2).crossAction g z.1, z.2) hz, h2 a z hz]
  ·
    intro a g B hB hB10 z hz
    let C := A.cuspAtlas a.1
    let g' := A.representative a.1
    let σ := C.representative a.2
    let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U g'
    let D := C.parabolic a.2
    let z' := KPCuspCharts.affine F hF D.E D.integralUnits (D.ratio g) (B 0 1 / B 1 1) z
    change L a z' = L a z ∧ t a (L a z') = t a (L a z)
    constructor
    · let γ := KPCuspGenuineMonodromy.cuspInclusion F Γ (C.cusp a.2) σ g
      have hγ : (↑γ : KPCuspArithmetic.PGL2 F) = σ * (g : KPCuspArithmetic.PGL2 F) * σ⁻¹ :=
        KPCuspGenuineMonodromy.cuspInclusion_formula F Γ (C.cusp a.2) σ g
      have hact := (C.geometry a.2).actual_action g B hB hB10 z
      have h1 : σ • KPCuspCharts.toArch F z' = (↑γ : KPCuspArithmetic.PGL2 F) • (σ • KPCuspCharts.toArch F z) := by
        rw [hγ]
        simp only [mul_smul, inv_smul_smul]
        rw [show KPCuspCharts.toArch F z' = KPCuspSiegel.action F (g : KPCuspArithmetic.PGL2 F)
            (KPCuspCharts.toArch F z) from hact.symm]
        rfl
      obtain ⟨ε, u, hu⟩ := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ U g' γ
      have hstep : KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
            KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (↑γ : KPCuspArithmetic.PGL2 F) * g'
          = g' * ↑u := by
        calc KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
              KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (↑γ : KPCuspArithmetic.PGL2 F) * g'
            = KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
                (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (↑γ : KPCuspArithmetic.PGL2 F) * g') := by
              rw [mul_assoc]
          _ = KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
                (KPCuspGenuineMonodromy.central F ζ hζ ε * g' * ↑u) := by rw [hu]
          _ = g' * ↑u := by rw [← mul_assoc, ← mul_assoc, map_inv, inv_mul_cancel, one_mul]
      have hrel : g' = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (↑γ : KPCuspArithmetic.PGL2 F) *
          KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ * g' * (↑u)⁻¹ := by
        rw [show KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (↑γ : KPCuspArithmetic.PGL2 F) *
              KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹
            = KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
              KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ (↑γ : KPCuspArithmetic.PGL2 F)
            from (central_comm F ζ hζ ε⁻¹ _).symm]
        rw [hstep]
        group
      exact (Quotient.sound (s := KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
        ⟨(↑γ : KPCuspArithmetic.PGL2 F), ε⁻¹, u⁻¹, h1, hrel⟩).symm
    · have hz' : τ < z'.2 := lt_of_lt_of_eq hz
          (KPCuspCharts.affine_radial F hF D.E D.integralUnits (D.ratio g) (B 0 1 / B 1 1) z).symm
      rw [h2 a z' hz', h2 a z hz]
      exact KPCuspCharts.affine_radial F hF D.E D.integralUnits (D.ratio g) (B 0 1 / B 1 1) z

end DedekindZetaZeroFree.KPActualCollarBuffer

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Cusps.EmbeddedEndsAndCompactCollars
section








noncomputable section
open scoped Classical NumberField ENNReal ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPActualCollarBuffer

private theorem endSet_antitone
    (F : Type) [Field F] [NumberField F]
    (Γ : Subgroup (KPCuspArithmetic.PGL2 F)) (σ : KPCuspArithmetic.PGL2 F)
    {T₀ T : ℝ} (hT : T₀ ≤ T) :
    KPFiniteCuspAtlas.endSet F Γ σ T ⊆ KPFiniteCuspAtlas.endSet F Γ σ T₀ := by
  apply Set.image_mono
  apply Set.image_mono
  intro z hz
  exact lt_of_le_of_lt hT hz

theorem actual_end_charts_compact_collars
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (τ T : ℝ) (hτ : A.threshold ≤ τ) (hT : τ < T) :
    let I := Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount
    let L := fun (a : I) (z : KPCuspCharts.Coordinates F) =>
      Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
        (((A.cuspAtlas a.1).representative a.2 • KPCuspCharts.toArch F z),
          A.representative a.1)
    let E := fun a : I =>
      KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) ''
        KPFiniteCuspAtlas.endSet F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).representative a.2) τ
    let t := fun (a : I) (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) =>
      if h : ∃ z : KPCuspCharts.Coordinates F, τ < z.2 ∧ L a z = x
      then (Classical.choose h).2 else 0
    let C := fun a : I =>
      KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) ∘
        KPFiniteCuspAtlas.endMap F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) τ
    (∀ a, IsOpen (E a)) ∧
    Pairwise (fun a b => Disjoint (E a) (E b)) ∧
    (∀ a, Topology.IsEmbedding (C a)) ∧
    (∀ a, Set.range (C a) = E a) ∧
    (∀ a, IsCompact (closure {x | x ∈ E a ∧ t a x ∈ Set.Icc T (T + 1)})) ∧
    (∀ a, closure {x | x ∈ E a ∧ t a x ∈ Set.Icc T (T + 1)} ⊆ interior (E a)) ∧
    IsCompact (KPCutoffSource.closedCollars E t T) := by
  classical
  obtain ⟨hLrange, hLval, -, -, -, -⟩ := actual_height_descent F ζ hζ hF U A τ hτ
  dsimp only
  letI : T2Space (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
    CoreChartLocalizers.quotient_hausdorff F ζ hζ hF U A
  let L : (Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount) →
      KPCuspCharts.Coordinates F → KPFiniteCuspAtlas.rawXU F ζ hζ U :=
    fun a z => Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
      (((A.cuspAtlas a.1).representative a.2 • KPCuspCharts.toArch F z), A.representative a.1)
  let E : (Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount) →
      Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
    fun a => KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) ''
      KPFiniteCuspAtlas.endSet F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
        ((A.cuspAtlas a.1).representative a.2) τ
  let t : (Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount) →
      KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ :=
    fun a x => if h : ∃ z : KPCuspCharts.Coordinates F, τ < z.2 ∧ L a z = x
      then (Classical.choose h).2 else 0
  let C := fun a : (Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount) =>
      KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) ∘
        KPFiniteCuspAtlas.endMap F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) τ
  have hLrange' : ∀ a, L a '' {z : KPCuspCharts.Coordinates F | τ < z.2} = E a :=
    fun a => hLrange a
  have hLval' : ∀ a (z : KPCuspCharts.Coordinates F), τ < z.2 → t a (L a z) = z.2 :=
    fun a z hz => hLval a z hz
  have hopen : ∀ a, IsOpen (E a) := by
    intro a
    have hop : IsOpenMap
        (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1)) := by
      have he := A.components.isOpenMap.comp (isOpenMap_sigmaMk (i := a.1))
      simpa only [Function.comp_def, A.components_formula] using he
    exact hop _ (KPFiniteAdelicCuspEnds.component_open_end F _ _ τ)
  have hdisj : Pairwise (fun a b : (Σ i : Fin A.componentCount,
      Fin (A.cuspAtlas i).cuspCount) => Disjoint (E a) (E b)) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun z hza hzb => ?_
    obtain ⟨x, hx, rfl⟩ := hza
    obtain ⟨y, hy, he⟩ := hzb
    have he' : A.components ⟨b.1, y⟩ = A.components ⟨a.1, x⟩ := by
      rw [A.components_formula, A.components_formula]
      exact he
    obtain ⟨hij, hyx⟩ := Sigma.mk.inj_iff.mp (A.components.injective he')
    rcases a with ⟨i, ai⟩
    rcases b with ⟨j, bj⟩
    simp only at hij
    subst j
    have hyx' : y = x := eq_of_heq hyx
    subst y
    have hne : ai ≠ bj := fun h => hab (by rw [h])
    have hd := (A.cuspAtlas i).disjoint_ends hne
    exact Set.disjoint_left.mp hd
      (endSet_antitone F _ _ (by rw [A.common_threshold]; exact hτ) hx)
      (endSet_antitone F _ _ (by rw [A.common_threshold]; exact hτ) hy)
  have hemb : ∀ a, Topology.IsEmbedding (C a) := by
    intro a
    have hcm : Topology.IsEmbedding
        (KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1)) := by
      have he : KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) =
          A.components ∘ Sigma.mk a.1 := by
        funext x
        exact (A.components_formula a.1 x).symm
      rw [he]
      exact A.components.isEmbedding.comp Topology.IsEmbedding.sigmaMk
    have hend : Topology.IsEmbedding (KPFiniteCuspAtlas.endMap F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
        ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) τ) := by
      let G := (A.cuspAtlas a.1).geometry a.2
      let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1)
      let eT := KPFiniteCuspAtlas.endMap F Γ ((A.cuspAtlas a.1).cusp a.2)
        ((A.cuspAtlas a.1).representative a.2) τ
      let e₀ := KPFiniteCuspAtlas.endMap F Γ ((A.cuspAtlas a.1).cusp a.2)
        ((A.cuspAtlas a.1).representative a.2) (A.cuspAtlas a.1).threshold
      let inc : Set.Ioi τ → Set.Ioi (A.cuspAtlas a.1).threshold := fun s =>
        ⟨s.val, by
          change (A.cuspAtlas a.1).threshold < s.val
          rw [show (A.cuspAtlas a.1).threshold = A.threshold from A.common_threshold a.1]
          exact lt_of_le_of_lt hτ s.property⟩
      have hinc : Topology.IsEmbedding inc := by
        apply Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
          continuous_subtype_val
        exact Topology.IsEmbedding.subtypeVal
      have heq : eT ∘ G.highPresentation τ =
          e₀ ∘ G.highPresentation (A.cuspAtlas a.1).threshold ∘ Prod.map id inc := by
        funext x
        rcases x with ⟨p, s⟩
        induction p using Quotient.inductionOn with
        | h p =>
          simp only [Function.comp_apply, Prod.map_apply, id_eq, G.highPresentation_formula]
          rfl
      have hcomp : Topology.IsEmbedding (eT ∘ G.highPresentation τ) := by
        rw [heq]
        exact ((A.cuspAtlas a.1).end_embedding a.2).comp
          ((G.highPresentation (A.cuspAtlas a.1).threshold).isEmbedding.comp
            (Topology.IsEmbedding.id.prodMap hinc))
      have hfinal := hcomp.comp (G.highPresentation τ).symm.isEmbedding
      have heq' : (eT ∘ G.highPresentation τ) ∘ (G.highPresentation τ).symm = eT := by
        funext x
        simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
      rw [heq'] at hfinal
      exact hfinal
    have hCe : C a = KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) ∘
        KPFiniteCuspAtlas.endMap F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) τ := rfl
    rw [hCe]
    exact hcm.comp hend
  have hrange : ∀ a, Set.range (C a) = E a := by
    intro a
    have hCe : C a = KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) ∘
        KPFiniteCuspAtlas.endMap F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) τ := rfl
    rw [hCe, Set.range_comp]
    rw [KPFiniteAdelicCuspEnds.component_transport_range F
      ((A.cuspAtlas a.1).geometry a.2).positive_dimension
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
      ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2) τ _ (fun _ => rfl)]
    rfl
  have hcollar : ∀ a : (Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount),
      IsCompact {x : KPFiniteCuspAtlas.rawXU F ζ hζ U |
        x ∈ E a ∧ t a x ∈ Set.Icc T (T + 1)} := by
    intro a
    let S := KPCuspArithmetic.conjugatedStabilizer F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
      ((A.cuspAtlas a.1).cusp a.2) ((A.cuspAtlas a.1).representative a.2)
    let G := (A.cuspAtlas a.1).geometry a.2
    haveI : CompactSpace (KPCuspCharts.CrossQuotient F S) := G.compact_cross
    have hIcc : IsCompact {s : Set.Ioi τ | (s : ℝ) ∈ Set.Icc T (T + 1)} := by
      have hsub : Set.Icc T (T + 1) ⊆ Set.Ioi τ := fun s hs => lt_of_lt_of_le hT hs.1
      have hEq : {s : Set.Ioi τ | (s : ℝ) ∈ Set.Icc T (T + 1)} =
          Set.range (fun s : Set.Icc T (T + 1) =>
            (⟨(s : ℝ), hsub s.property⟩ : Set.Ioi τ)) := by
        ext s
        constructor
        · intro hs
          exact ⟨⟨(s : ℝ), hs⟩, Subtype.ext rfl⟩
        · rintro ⟨s, rfl⟩
          exact s.property
      rw [hEq]
      haveI : CompactSpace (Set.Icc T (T + 1)) := isCompact_iff_compactSpace.mp isCompact_Icc
      exact isCompact_range (by fun_prop)
    have hK : IsCompact (Set.univ ×ˢ {s : Set.Ioi τ | (s : ℝ) ∈ Set.Icc T (T + 1)} :
        Set (KPCuspCharts.CrossQuotient F S × Set.Ioi τ)) := by
      simpa only [Set.univ_prod] using (isCompact_univ.prod hIcc)
    have hcont : Continuous (fun x : KPCuspCharts.CrossQuotient F S × Set.Ioi τ =>
        C a (G.highPresentation τ x)) :=
      (hemb a).continuous.comp (G.highPresentation τ).continuous
    have hset : (fun x : KPCuspCharts.CrossQuotient F S × Set.Ioi τ =>
          C a (G.highPresentation τ x)) ''
          (Set.univ ×ˢ {s : Set.Ioi τ | (s : ℝ) ∈ Set.Icc T (T + 1)}) =
        {x : KPFiniteCuspAtlas.rawXU F ζ hζ U |
          x ∈ E a ∧ t a x ∈ Set.Icc T (T + 1)} := by
      ext x
      constructor
      · rintro ⟨⟨q, s⟩, ⟨-, hs⟩, rfl⟩
        obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
        change C a (G.highPresentation τ (Quotient.mk _ p, s)) ∈
          {x : KPFiniteCuspAtlas.rawXU F ζ hζ U |
            x ∈ E a ∧ t a x ∈ Set.Icc T (T + 1)}
        rw [G.highPresentation_formula]
        have hval : C a (Quotient.mk _ (⟨(p, (s : ℝ)), s.property⟩ :
            {p : KPCuspCharts.Coordinates F // τ < p.2})) = L a (p, (s : ℝ)) := rfl
        rw [hval]
        constructor
        · rw [← hLrange' a]
          exact ⟨(p, (s : ℝ)), s.property, rfl⟩
        · rw [hLval' a (p, (s : ℝ)) s.property]
          exact hs
      · rintro ⟨hxE, hxt⟩
        rw [← hLrange' a] at hxE
        obtain ⟨z, hz, rfl⟩ := hxE
        have hzτ : τ < z.2 := hz
        refine ⟨(Quotient.mk _ z.1, ⟨z.2, hzτ⟩), ⟨Set.mem_univ _, ?_⟩, ?_⟩
        · rw [hLval' a z hzτ] at hxt
          exact hxt
        · show C a (G.highPresentation τ (Quotient.mk _ z.1, ⟨z.2, hzτ⟩)) = L a z
          rw [G.highPresentation_formula]
          rfl
    rw [← hset]
    exact hK.image hcont
  have h5 : ∀ a, IsCompact (closure {x | x ∈ E a ∧ t a x ∈ Set.Icc T (T + 1)}) := by
    intro a
    rw [(hcollar a).isClosed.closure_eq]
    exact hcollar a
  have h6 : ∀ a, closure {x | x ∈ E a ∧ t a x ∈ Set.Icc T (T + 1)} ⊆ interior (E a) := by
    intro a
    rw [(hcollar a).isClosed.closure_eq, (hopen a).interior_eq]
    exact fun x hx => hx.1
  have h7 : IsCompact (KPCutoffSource.closedCollars E t T) := by
    rw [KPCutoffSource.closedCollars]
    exact isCompact_iUnion fun a => h5 a
  exact ⟨hopen, hdisj, hemb, hrange, h5, h6, h7⟩

end DedekindZetaZeroFree.KPActualCollarBuffer

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspCutoffBoundaryVanishing
section







noncomputable section
open scoped Classical NumberField ENNReal ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPActualCollarBuffer

 def rowDen (r : ℂ × ℂ) (z : KPArch.H3) : ℝ :=
  ‖r.1 * z.1 + r.2‖ ^ 2 + ‖r.1‖ ^ 2 * (Real.exp z.2) ^ 2
private lemma rowDen_pos (r : ℂ × ℂ) (hr : r ≠ 0) (z : KPArch.H3) :
    0 < rowDen r z := by
  by_cases hc : r.1 = 0
  · have hd : r.2 ≠ 0 := by
      intro hd
      exact hr (Prod.ext hc hd)
    simpa [rowDen, hc] using sq_pos_of_pos (norm_pos_iff.mpr hd)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc)) (sq_pos_of_pos (Real.exp_pos _)))
private lemma rowDen_cont : Continuous (fun p : KPArch.H3 × (ℂ × ℂ) => rowDen p.2 p.1) := by
  unfold rowDen
  fun_prop
private lemma rowDen_smul (s : ℝ) (r : ℂ × ℂ) (z : KPArch.H3) :
    rowDen (s • r) z = ‖s‖ ^ 2 * rowDen r z := by
  simp only [rowDen, Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, ← smul_add,
    norm_smul, Real.norm_eq_abs]
  ring
 def rowBusemann (z : KPArch.H3) (r : ℂ × ℂ) : ℝ := z.2 - Real.log (rowDen r z)
private lemma uniform_local_busemann (z : KPArch.H3) (ε : ℝ) (hε : 0 < ε) :
    ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∀ r : ℂ × ℂ, ‖r‖ = 1 →
      |rowBusemann w r - rowBusemann z r| < ε := by
  have hc : IsCompact (Metric.sphere (0 : ℂ × ℂ) 1) := isCompact_sphere _ _
  have hf : ContinuousOn (Function.uncurry rowBusemann)
      (Set.univ ×ˢ Metric.sphere (0 : ℂ × ℂ) 1) := by
    change ContinuousOn (fun p : KPArch.H3 × (ℂ × ℂ) => p.1.2 - Real.log (rowDen p.2 p.1)) _
    apply ContinuousOn.sub continuous_fst.snd.continuousOn
    apply rowDen_cont.continuousOn.log
    rintro ⟨w, r⟩ ⟨_, hr⟩
    apply (rowDen_pos r ?_ w).ne'
    have hr1 : ‖r‖ = 1 := by simpa using hr
    intro h
    simpa [h] using hr1
  have hu : {p : ℝ × ℝ | |p.1 - p.2| < ε} ∈ uniformity ℝ := by
    convert Metric.dist_mem_uniformity (α := ℝ) hε using 1
  obtain ⟨V, hV, hv⟩ := hc.mem_uniformity_of_prod hf (Set.mem_univ z) hu
  refine ⟨V, by simpa using hV, ?_⟩
  intro w hw r hr
  exact hv w hw r (by simpa using hr)
private lemma uniform_local_action_height (z : KPArch.H3) (ε : ℝ) (hε : 0 < ε) :
    ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∀ g : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      |(KPArch.action g w).2 - (KPArch.action g z).2| < ε := by
  obtain ⟨V, hV, hv⟩ := uniform_local_busemann z ε hε
  refine ⟨V, hV, ?_⟩
  intro w hw g
  let r : ℂ × ℂ := (g 1 0, g 1 1)
  have hr : r ≠ 0 := by
    intro h
    have hc : g 1 0 = 0 := congrArg Prod.fst h
    have hd : g 1 1 = 0 := congrArg Prod.snd h
    exact g.det_ne_zero (by simp [Matrix.det_fin_two, hc, hd])
  have hn : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hs : 0 < ‖r‖⁻¹ := inv_pos.mpr hn
  have hrn : ‖(‖r‖⁻¹ : ℝ) • r‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel₀ hn.ne']
  have he := hv w hw ((‖r‖⁻¹ : ℝ) • r) hrn
  have hlog (q : KPArch.H3) :
      rowBusemann q ((‖r‖⁻¹ : ℝ) • r) =
        rowBusemann q r - Real.log (‖(‖r‖⁻¹ : ℝ)‖ ^ 2) := by
    rw [rowBusemann, rowDen_smul, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hs.ne'))
      (rowDen_pos r hr q).ne']
    unfold rowBusemann
    ring
  have hact (q : KPArch.H3) :
      (KPArch.action g q).2 = Real.log ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ + rowBusemann q r := by
    change Real.log (‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ * Real.exp q.2 / rowDen r q) = _
    rw [Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr g.det_ne_zero) (Real.exp_ne_zero _))
      (rowDen_pos r hr q).ne', Real.log_mul (norm_ne_zero_iff.mpr g.det_ne_zero)
      (Real.exp_ne_zero _), Real.log_exp]
    unfold rowBusemann
    ring
  rw [hlog w, hlog z] at he
  rw [hact w, hact z]
  convert he using 1 <;> congr 1 <;> ring
private lemma uniform_local_mean_height (F : Type*) [Field F] [NumberField F]
    (z : KPArch.Space (KPCuspLogShape.dimension F)) (ε : ℝ) (hε : 0 < ε) :
    ∃ V ∈ 𝓝 z, ∀ w ∈ V, ∀ g : KPCuspArithmetic.PGL2 F,
      |KPCuspLogShape.meanHeight _ (g • w) - KPCuspLogShape.meanHeight _ (g • z)| < ε := by
  let d := KPCuspLogShape.dimension F
  have hp (i : Fin d) := uniform_local_action_height (z i) (ε / (d + 1)) (by positivity)
  choose V hV hv using hp
  let W : Set (KPArch.Space d) := {w | ∀ i, w i ∈ V i}
  have hW : W ∈ 𝓝 z := by
    exact Filter.mem_of_superset (Filter.iInter_mem.mpr (fun i => (continuous_apply i).continuousAt.preimage_mem_nhds (hV i)))
      (by intro w hw; exact Set.mem_iInter.mp hw)
  refine ⟨W, hW, ?_⟩
  intro w hw g
  obtain ⟨G, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  simp only [show (Matrix.ProjGenLinGroup.mk G) • w = KPCuspSiegel.glAction F G w from KPCuspSiegel.action_mk F G w,
    show (Matrix.ProjGenLinGroup.mk G) • z = KPCuspSiegel.glAction F G z from KPCuspSiegel.action_mk F G z]
  change |(∑ i, (KPArch.action _ (w i)).2) / d - (∑ i, (KPArch.action _ (z i)).2) / d| < ε
  by_cases hd : d = 0
  · simp [hd, hε]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  rw [← sub_div, abs_div, abs_of_pos hdpos]
  apply (div_lt_iff₀ hdpos).mpr
  calc
    |(∑ i, (KPArch.action _ (w i)).2) - ∑ i, (KPArch.action _ (z i)).2| =
        |∑ i, ((KPArch.action _ (w i)).2 - (KPArch.action _ (z i)).2)| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i, |(KPArch.action _ (w i)).2 - (KPArch.action _ (z i)).2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ε / (d + 1) := Finset.sum_le_sum (fun i _ => (hv i (w i) (hw i) _).le)
    _ < ε * d := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : ε / ((d : ℝ) + 1) < ε := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      nlinarith

private theorem cutoff_two_jets_zero {T r : ℝ}
    (χ : KPCutoffSource.SmoothCuspCutoff T) (hr : r < T) :
    χ.toFun r = 0 ∧ deriv χ.toFun r = 0 ∧ deriv (deriv χ.toFun) r = 0 := by
  have heq : χ.toFun =ᶠ[𝓝 r] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hr] with q hq
    exact χ.zero_below q (le_of_lt hq)
  have hd : deriv χ.toFun =ᶠ[𝓝 r] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [heq.deriv] with q hq
    simpa only [deriv_const] using hq
  exact ⟨χ.zero_below r (le_of_lt hr), by simpa using heq.deriv_eq,
    by simpa using hd.deriv_eq⟩

theorem actual_boundary_zero_buffer
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (τ T : ℝ) (hτ : A.threshold ≤ τ) (hT : τ < T) :
    let I := Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount
    let L := fun (a : I) (z : KPCuspCharts.Coordinates F) =>
      Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
        (((A.cuspAtlas a.1).representative a.2 • KPCuspCharts.toArch F z),
          A.representative a.1)
    let E := fun a : I =>
      KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) ''
        KPFiniteCuspAtlas.endSet F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
          ((A.cuspAtlas a.1).representative a.2) τ
    let t := fun (a : I) (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) =>
      if h : ∃ z : KPCuspCharts.Coordinates F, τ < z.2 ∧ L a z = x
      then (Classical.choose h).2 else 0
    (∀ a x, x ∈ frontier (E a) →
      ∃ V : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), IsOpen V ∧ x ∈ V ∧
        ∀ y ∈ V, y ∈ E a → t a y < T) ∧
    (∀ a x, x ∈ frontier (E a) →
      ∃ V : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), IsOpen V ∧ x ∈ V ∧
        ∀ (χ : KPCutoffSource.SmoothCuspCutoff T) y, y ∈ V →
          (E a).indicator (fun y => χ.toFun (t a y)) y = 0 ∧
          (E a).indicator (fun y => deriv χ.toFun (t a y)) y = 0 ∧
          (E a).indicator (fun y => deriv (deriv χ.toFun) (t a y)) y = 0) := by
  dsimp only
  let I := Σ i : Fin A.componentCount, Fin (A.cuspAtlas i).cuspCount
  let L := fun (a : I) (z : KPCuspCharts.Coordinates F) =>
    Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
      (((A.cuspAtlas a.1).representative a.2 • KPCuspCharts.toArch F z), A.representative a.1)
  let E := fun a : I => KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1) ''
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1))
      ((A.cuspAtlas a.1).representative a.2) τ
  let t := fun (a : I) (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) =>
    if h : ∃ z : KPCuspCharts.Coordinates F, τ < z.2 ∧ L a z = x
    then (Classical.choose h).2 else 0
  obtain ⟨hrange, hcoord, -, -, -, -⟩ := actual_height_descent F ζ hζ hF U A τ hτ
  have hd := KPCuspCharts.positive_dimension F hF
  have hbuffer : ∀ (a : I) x, x ∈ frontier (E a) →
      ∃ V : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), IsOpen V ∧ x ∈ V ∧
        ∀ y ∈ V, y ∈ E a → t a y < T := by
    intro a x hx
    let Γ := KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative a.1)
    let σ := (A.cuspAtlas a.1).representative a.2
    let c := KPFiniteCuspAtlas.componentMap F ζ hζ U (A.representative a.1)
    have hopenc : IsOpenMap c := by
      have he := A.components.isOpenMap.comp (isOpenMap_sigmaMk (i := a.1))
      simpa only [c, Function.comp_def, A.components_formula] using he
    have hclosedc : IsClosed (Set.range c) := by
      have he := A.components.isClosedMap.comp (isClosedMap_sigmaMk (i := a.1))
      have he' : IsClosedMap c := by
        simpa only [c, Function.comp_def, A.components_formula] using he
      exact he'.isClosed_range
    have hinj : Function.Injective c := by
      intro p q hpq
      have he : A.components ⟨a.1, p⟩ = A.components ⟨a.1, q⟩ := by
        simpa only [A.components_formula] using hpq
      cases A.components.injective he
      rfl
    have hopenE : IsOpen (E a) := hopenc _ (KPFiniteAdelicCuspEnds.component_open_end F Γ σ τ)
    have hxnot : x ∉ E a := by
      simpa only [hopenE.interior_eq] using hx.2
    have hxrange : x ∈ Set.range c :=
      (closure_minimal (by rintro y ⟨p, _, rfl⟩; exact ⟨p, rfl⟩) hclosedc) hx.1
    obtain ⟨p, hp⟩ := hxrange
    obtain ⟨z, hz⟩ := Quotient.mk_surjective p
    have hxz : c (KPCuspSiegel.projection F Γ z) = x := (congrArg c hz).trans hp
    have hbelow : ∀ g : KPCuspArithmetic.PGL2 F,
        (∃ γ : Γ, g = σ⁻¹ * γ.val) → KPCuspLogShape.meanHeight _ (g • z) ≤ τ := by
      rintro g ⟨γ, rfl⟩
      by_contra hb
      apply hxnot
      refine ⟨KPCuspSiegel.projection F Γ z, ?_, hxz⟩
      refine ⟨γ.val • z, ?_, ?_⟩
      · change γ.val • z ∈ KPCuspSiegel.highCusp F σ τ
        refine ⟨σ⁻¹ • (γ.val • z), ?_, ?_⟩
        · change τ < KPCuspLogShape.meanHeight _ (σ⁻¹ • (γ.val • z))
          simpa only [mul_smul] using lt_of_not_ge hb
        · change σ • (σ⁻¹ • (γ.val • z)) = γ.val • z
          simp
      · apply Quotient.sound
        apply MulAction.orbitRel_apply.mpr
        apply MulAction.mem_orbit_iff.mpr
        exact ⟨γ, rfl⟩
    obtain ⟨W, hW, hWbound⟩ := uniform_local_mean_height F z (T - τ) (sub_pos.mpr hT)
    obtain ⟨W₀, hsub, hopenW, hzW⟩ := mem_nhds_iff.mp hW
    refine ⟨c '' (KPCuspSiegel.projection F Γ '' W₀),
      hopenc _ (KPCuspSiegel.isOpenMap_projection F Γ _ hopenW),
      ⟨_, ⟨z, hzW, rfl⟩, hxz⟩, ?_⟩
    intro y hy hye
    obtain ⟨p', ⟨w, hw, hwp⟩, hpy⟩ := hy
    obtain ⟨q, hq, hqy⟩ := (show y ∈ L a '' {q | τ < q.2} from (hrange a).symm ▸ hye)
    have hval : t a y = q.2 := hqy ▸ hcoord a q hq
    rw [hval]
    have he : KPCuspSiegel.projection F Γ (σ • KPCuspCharts.toArch F q) =
        KPCuspSiegel.projection F Γ w := by
      apply hinj
      change L a q = c (KPCuspSiegel.projection F Γ w)
      exact hqy.trans ((congrArg c hwp).trans hpy).symm
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact he))
    have heq : (σ⁻¹ * γ.val) • w = KPCuspCharts.toArch F q := by
      rw [mul_smul]
      change σ⁻¹ • (γ • w) = _
      rw [hγ]
      simp
    have hb := hbelow (σ⁻¹ * γ.val) ⟨γ, rfl⟩
    have hb' := hWbound w (hsub hw) (σ⁻¹ * γ.val)
    rw [heq, KPCuspCharts.toArch_meanHeight F hd] at hb'
    have := (abs_lt.mp hb').2
    linarith
  refine ⟨hbuffer, ?_⟩
  intro a x hx
  obtain ⟨V, hV, hxV, hbelow⟩ := hbuffer a x hx
  refine ⟨V, hV, hxV, ?_⟩
  intro χ y hy
  change (E a).indicator (fun y => χ.toFun (t a y)) y = 0 ∧
    (E a).indicator (fun y => deriv χ.toFun (t a y)) y = 0 ∧
    (E a).indicator (fun y => deriv (deriv χ.toFun) (t a y)) y = 0
  by_cases hE : y ∈ E a
  · obtain ⟨h0, h1, h2⟩ := cutoff_two_jets_zero χ (hbelow y hy hE)
    simpa only [Set.indicator_of_mem hE] using And.intro h0 (And.intro h1 h2)
  · simp only [Set.indicator_of_notMem hE, and_self]

end DedekindZetaZeroFree.KPActualCollarBuffer

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspGeometry.BufferedCollars
section








noncomputable section
open scoped Classical NumberField ENNReal ContDiff
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCollarBuffer

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

abbrev Base := KPFiniteCuspAtlas.rawXU F ζ hζ U

abbrev Covered := KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U

abbrev CuspIndex := Σ i : Fin (H.atlas U).componentCount,
  Fin ((H.atlas U).cuspAtlas i).cuspCount

abbrev Stabilizer (a : CuspIndex F ζ hζ U R P H) :=
  KPCuspArithmetic.conjugatedStabilizer F
    (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.1))
    (((H.atlas U).cuspAtlas a.1).cusp a.2)
    (((H.atlas U).cuspAtlas a.1).representative a.2)

def chartLift (a : CuspIndex F ζ hζ U R P H)
    (z : KPCuspCharts.Coordinates F) : Base F ζ hζ U :=
  Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
    ((((H.atlas U).cuspAtlas a.1).representative a.2 • KPCuspCharts.toArch F z),
      (H.atlas U).representative a.1)

def endSet (τ : ℝ) (a : CuspIndex F ζ hζ U R P H) : Set (Base F ζ hζ U) :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.1) ''
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.1))
      (((H.atlas U).cuspAtlas a.1).representative a.2) τ

def endChart (τ : ℝ) (a : CuspIndex F ζ hζ U R P H) :
    KPCuspCharts.HighQuotient F (Stabilizer F ζ hζ U R P H a) τ → Base F ζ hζ U :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.1) ∘
    KPFiniteCuspAtlas.endMap F
      (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative a.1))
      (((H.atlas U).cuspAtlas a.1).cusp a.2)
      (((H.atlas U).cuspAtlas a.1).representative a.2) τ

def height (τ : ℝ) (a : CuspIndex F ζ hζ U R P H)
    (x : Base F ζ hζ U) : ℝ :=
  if h : ∃ z : KPCuspCharts.Coordinates F,
      τ < z.2 ∧ chartLift F ζ hζ U R P H a z = x
  then (Classical.choose h).2 else 0

def zeroExtension (τ : ℝ) (a : CuspIndex F ζ hζ U R P H)
    (f : ℝ → ℝ) : Base F ζ hζ U → ℝ :=
  (endSet F ζ hζ U R P H τ a).indicator
    (fun x => f (height F ζ hζ U R P H τ a x))

def collars (τ T : ℝ) : Set (Base F ζ hζ U) :=
  KPCutoffSource.closedCollars (endSet F ζ hζ U R P H τ)
    (height F ζ hζ U R P H τ) T

def coveredCollars (τ T : ℝ) : Set (Covered F ζ hζ U) :=
  KPContSectorCoveredQuotientVocabulary.q F ζ hζ U ⁻¹' collars F ζ hζ U R P H τ T

structure CollarBuffer (T : ℝ) where
  τ : ℝ
  chart_threshold_le : (H.atlas U).threshold ≤ τ
  below_cutoff : τ < T
  dimension_formula : KPCuspLogShape.dimension F = Module.finrank ℚ F / 2
  positive_dimension : 0 < KPCuspLogShape.dimension F
  open_ends : ∀ a, IsOpen (endSet F ζ hζ U R P H τ a)
  disjoint_ends : Pairwise (fun a b => Disjoint
    (endSet F ζ hζ U R P H τ a) (endSet F ζ hζ U R P H τ b))
  chart_embedding : ∀ a, Topology.IsEmbedding (endChart F ζ hζ U R P H τ a)
  chart_range : ∀ a, Set.range (endChart F ζ hζ U R P H τ a) =
    endSet F ζ hζ U R P H τ a
  lift_range : ∀ a, chartLift F ζ hζ U R P H a ''
    {z : KPCuspCharts.Coordinates F | τ < z.2} = endSet F ζ hζ U R P H τ a

  height_coordinates : ∀ a (z : KPCuspCharts.Coordinates F), τ < z.2 →
    height F ζ hζ U R P H τ a (chartLift F ζ hζ U R P H a z) = z.2
  height_continuous : ∀ a,
    ContinuousOn (height F ζ hζ U R P H τ a) (endSet F ζ hζ U R P H τ a)
  height_smooth : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun z : KPCuspCharts.Coordinates F =>
      height F ζ hζ U R P H τ a (chartLift F ζ hζ U R P H a z))
    {z | τ < z.2}

  height_stabilizer : ∀ a (g : Stabilizer F ζ hζ U R P H a)
      (z : KPCuspCharts.Coordinates F), τ < z.2 →
    height F ζ hζ U R P H τ a (chartLift F ζ hζ U R P H a
      ((((H.atlas U).cuspAtlas a.1).geometry a.2).crossAction g z.1, z.2)) =
      height F ζ hζ U R P H τ a (chartLift F ζ hζ U R P H a z)

  height_transitions : ∀ a (g : Stabilizer F ζ hζ U R P H a)
      (A : Matrix.GeneralLinearGroup (Fin 2) F),
    Matrix.ProjGenLinGroup.mk A = (g : KPCuspArithmetic.PGL2 F) → A 1 0 = 0 →
    ∀ (z : KPCuspCharts.Coordinates F), τ < z.2 →
      let D := ((H.atlas U).cuspAtlas a.1).parabolic a.2
      let z' := KPCuspCharts.affine F H.totallyComplex D.E D.integralUnits
        (D.ratio g) (A 0 1 / A 1 1) z
      chartLift F ζ hζ U R P H a z' = chartLift F ζ hζ U R P H a z ∧
      height F ζ hζ U R P H τ a (chartLift F ζ hζ U R P H a z') =
        height F ζ hζ U R P H τ a (chartLift F ζ hζ U R P H a z)
  compact_each_collar : ∀ a, IsCompact (closure
    {x | x ∈ endSet F ζ hζ U R P H τ a ∧
      height F ζ hζ U R P H τ a x ∈ Set.Icc T (T + 1)})
  collar_in_chart_interior : ∀ a, closure
    {x | x ∈ endSet F ζ hζ U R P H τ a ∧
      height F ζ hζ U R P H τ a x ∈ Set.Icc T (T + 1)} ⊆
        interior (endSet F ζ hζ U R P H τ a)
  compact_collars : IsCompact (collars F ζ hζ U R P H τ T)
  compact_covered_collars : IsCompact (coveredCollars F ζ hζ U R P H τ T)
  finite_covered_measure :
    KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U
      (coveredCollars F ζ hζ U R P H τ T) < (⊤ : ℝ≥0∞)

  boundary_height_buffer : ∀ a x, x ∈ frontier (endSet F ζ hζ U R P H τ a) →
    ∃ V : Set (Base F ζ hζ U), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, y ∈ endSet F ζ hζ U R P H τ a →
        height F ζ hζ U R P H τ a y < T

  boundary_zero_extension : ∀ a x,
    x ∈ frontier (endSet F ζ hζ U R P H τ a) →
    ∃ V : Set (Base F ζ hζ U), IsOpen V ∧ x ∈ V ∧
      ∀ (χ : KPCutoffSource.SmoothCuspCutoff T) y, y ∈ V →
        zeroExtension F ζ hζ U R P H τ a χ.toFun y = 0 ∧
        zeroExtension F ζ hζ U R P H τ a (deriv χ.toFun) y = 0 ∧
        zeroExtension F ζ hζ U R P H τ a (deriv (deriv χ.toFun)) y = 0

end DedekindZetaZeroFree.KPContActualCollarBuffer

namespace DedekindZetaZeroFree

theorem kp_cont_actual_collar_buffer
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (_hR : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (T : ℝ) (hT : (H.atlas U).threshold < T) :
    Nonempty (KPContActualCollarBuffer.CollarBuffer F ζ hζ U R P H T) := by
  let τ := ((H.atlas U).threshold + T) / 2
  have hτ : (H.atlas U).threshold ≤ τ := by dsimp [τ]; linarith
  have hτT : τ < T := by dsimp [τ]; linarith
  obtain ⟨hlift, hcoord, hcont, hsmooth, hstab, htrans⟩ :=
    KPActualCollarBuffer.actual_height_descent F ζ hζ H.totallyComplex U
      (H.atlas U) τ hτ
  obtain ⟨hopen, hdisj, hemb, hrange, heach, hinterior, hcompact⟩ :=
    KPActualCollarBuffer.actual_end_charts_compact_collars F ζ hζ
      H.totallyComplex U (H.atlas U) τ T hτ hτT
  obtain ⟨hbuffer, hzero⟩ :=
    KPActualCollarBuffer.actual_boundary_zero_buffer F ζ hζ
      H.totallyComplex U (H.atlas U) τ T hτ hτT
  have hc : IsCompact (KPContActualCollarBuffer.collars F ζ hζ U R P H τ T) := by
    exact hcompact
  have hcovered : IsCompact
      (KPContActualCollarBuffer.coveredCollars F ζ hζ U R P H τ T) :=
    (KPContSectorSmoothFramesSupport.q_closed_and_proper F ζ hζ U).2 _ hc
  have hmeasure : KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U
      (KPContActualCollarBuffer.coveredCollars F ζ hζ U R P H τ T) < (⊤ : ℝ≥0∞) := by
    letI := KPContSectorFixedMeasureLocalFiniteness.coveredMeasure_finiteOnCompacts
      F ζ hζ R U
    exact hcovered.measure_lt_top
  have hdim : KPCuspLogShape.dimension F = Module.finrank ℚ F / 2 :=
    (kp_cont_finite_cusp_atlas F ζ hζ U).choose_spec.1
  refine ⟨{ τ := τ
            chart_threshold_le := hτ
            below_cutoff := hτT
            dimension_formula := hdim
            positive_dimension := KPCuspCharts.positive_dimension F H.totallyComplex
            open_ends := ?_
            disjoint_ends := ?_
            chart_embedding := ?_
            chart_range := ?_
            lift_range := ?_
            height_coordinates := ?_
            height_continuous := ?_
            height_smooth := ?_
            height_stabilizer := ?_
            height_transitions := ?_
            compact_each_collar := ?_
            collar_in_chart_interior := ?_
            compact_collars := hc
            compact_covered_collars := hcovered
            finite_covered_measure := hmeasure
            boundary_height_buffer := ?_
            boundary_zero_extension := ?_ }⟩
  all_goals
    dsimp only [KPContActualCollarBuffer.zeroExtension, KPContActualCollarBuffer.height,
      KPContActualCollarBuffer.chartLift, KPContActualCollarBuffer.endSet,
      KPContActualCollarBuffer.endChart]
  · exact hopen
  · exact hdisj
  · exact hemb
  · exact hrange
  · exact hlift
  · exact hcoord
  · exact hcont
  · exact hsmooth
  · exact hstab
  · exact htrans
  · exact heach
  · exact hinterior
  · exact hbuffer
  · exact hzero

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.CompactHeightSublevels
section







noncomputable section
open scoped Classical NumberField ContDiff
open Topology
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.GenericZeroExtension
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)}
variable (a : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
 abbrev S := KPFiniteCuspAtlas.SymmetricSpace F
 abbrev I := Σ i : Fin a.componentCount, Fin (a.cuspAtlas i).cuspCount
 def Q (i : Fin a.componentCount) (x : S (F := F)) : KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i) (KPCuspSiegel.projection F _ x)
 def L (c : I a) (z : KPCuspCharts.Coordinates F) :=
  Q a c.1 (((a.cuspAtlas c.1).representative c.2) • KPCuspCharts.toArch F z)
 def E (τ : ℝ) (c : I a) :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative c.1) ''
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative c.1))
      ((a.cuspAtlas c.1).representative c.2) τ
 def t (τ : ℝ) (c : I a) (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) : ℝ :=
  if h : ∃ z : KPCuspCharts.Coordinates F, τ < z.2 ∧ L a c z = x
  then (Classical.choose h).2 else 0
 def zeroExtension (τ : ℝ) (c : I a) (φ : ℝ → ℝ) :=
  (E a τ c).indicator (fun x => φ (t a τ c x))
private theorem Q_cont (i : Fin a.componentCount) : Continuous (Q a i) :=
  continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
private theorem Q_invariant (i : Fin a.componentCount)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i)) (x : S (F := F)) :
    Q a i (g.val • x) = Q a i x := by
  unfold Q
  congr 1
  exact KPCuspSiegel.projection_action F _ g x
private theorem component_injective (i : Fin a.componentCount) :
    Function.Injective (KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)) := by
  intro x y he
  have hh : a.components ⟨i,x⟩ = a.components ⟨i,y⟩ := by
    simpa only [a.components_formula] using he
  exact eq_of_heq (Sigma.mk.inj (a.components.injective hh)).2
private theorem same_component (i : Fin a.componentCount) (c : I a)
    (x : S (F := F)) (z : KPCuspCharts.Coordinates F)
    (he : Q a i x = L a c z) : i = c.1 := by
  have hh : a.components ⟨i, KPCuspSiegel.projection F _ x⟩ =
      a.components ⟨c.1, KPCuspSiegel.projection F _
        (((a.cuspAtlas c.1).representative c.2) • KPCuspCharts.toArch F z)⟩ := by
    simpa only [a.components_formula, Q, L] using he
  exact congrArg Sigma.fst (a.components.injective hh)
 def localHeight (γ : KPCuspArithmetic.PGL2 F) (x : S (F := F)) : ℝ :=
  KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (γ • x)
private theorem localHeight_smooth (γ : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (localHeight γ) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞)
      (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)) := by
    unfold KPCuspLogShape.meanHeight
    fun_prop
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun x : S (F := F) => γ • x) := by
    change ContDiff ℝ (⊤ : ℕ∞) (KPCuspSiegel.action F γ)
    unfold KPCuspSiegel.action KPCuspSiegel.glAction
    exact (KPArch.productAction_contDiff _ _).of_le (by simp)
  exact ht.comp ha
private theorem local_lift (c : I a) (hd : 0 < KPCuspLogShape.dimension F)
    (g : KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative c.1))
    (y : S (F := F)) :
    L a c ((KPCuspCharts.toArchHomeomorph F hd).symm
      ((((a.cuspAtlas c.1).representative c.2)⁻¹) • g.val⁻¹ • y)) = Q a c.1 y := by
  change Q a c.1 (((a.cuspAtlas c.1).representative c.2) •
    (KPCuspCharts.toArchHomeomorph F hd) ((KPCuspCharts.toArchHomeomorph F hd).symm _)) = _
  rw [Homeomorph.apply_symm_apply, smul_inv_smul]
  simpa only [Subgroup.coe_inv] using Q_invariant a c.1 g⁻¹ y
private theorem end_open (τ : ℝ) (c : I a) : IsOpen (E a τ c) := by
  have hc : IsOpenMap (KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative c.1)) := by
    have he := a.components.isOpenMap.comp (isOpenMap_sigmaMk (i := c.1))
    simpa only [Function.comp_def, a.components_formula] using he
  exact hc _ (KPFiniteAdelicCuspEnds.component_open_end F _ _ τ)
private theorem lift_range (τ : ℝ) (hτ : a.threshold ≤ τ) (c : I a) :
    L a c '' {z : KPCuspCharts.Coordinates F | τ < z.2} = E a τ c := by
  exact (KPActualCollarBuffer.actual_height_descent F ζ hζ hF U a τ hτ).1 c
private theorem height_coordinates (τ : ℝ) (hτ : a.threshold ≤ τ)
    (c : I a) (z : KPCuspCharts.Coordinates F) (hz : τ < z.2) : t a τ c (L a c z) = z.2 := by
  exact (KPActualCollarBuffer.actual_height_descent F ζ hζ hF U a τ hτ).2.1 c z hz
private theorem interior_height (τ : ℝ) (hτ : a.threshold ≤ τ) (c : I a)
    (x : S (F := F)) (hx : Q a c.1 x ∈ E a τ c) :
    ∃ γ : KPCuspArithmetic.PGL2 F, τ < localHeight γ x ∧
      (fun y => t a τ c (Q a c.1 y)) =ᶠ[𝓝 x] localHeight γ := by
  rw [← lift_range a τ hτ c] at hx
  obtain ⟨z,hz,he⟩ := hx
  have he' : KPCuspSiegel.projection F _
      (((a.cuspAtlas c.1).representative c.2) • KPCuspCharts.toArch F z) =
      KPCuspSiegel.projection F _ x := component_injective a c.1 he
  obtain ⟨g,hg⟩ := Quotient.exact he'.symm
  change g.val • (((a.cuspAtlas c.1).representative c.2) • KPCuspCharts.toArch F z) = x at hg
  let γ := ((a.cuspAtlas c.1).representative c.2)⁻¹ * g.val⁻¹
  have hd := KPCuspCharts.positive_dimension F hF
  have ht : localHeight γ x = z.2 := by
    dsimp [localHeight, γ]
    rw [mul_smul, ← hg, inv_smul_smul, inv_smul_smul]
    exact KPCuspCharts.toArch_meanHeight F hd z
  refine ⟨γ, ht ▸ hz, ?_⟩
  have hopen : IsOpen {y : S (F := F) | τ < localHeight γ y} :=
    isOpen_lt continuous_const (localHeight_smooth γ).continuous
  have htx : x ∈ {y : S (F := F) | τ < localHeight γ y} := by
    change τ < localHeight γ x
    rw [ht]; exact hz
  filter_upwards [hopen.mem_nhds htx] with y hy
  let w := (KPCuspCharts.toArchHomeomorph F hd).symm (γ • y)
  have hw : w.2 = localHeight γ y := rfl
  have hl : L a c w = Q a c.1 y := by
    dsimp only [w, γ]
    rw [mul_smul]
    exact local_lift a c hd g y
  rw [← hl, height_coordinates a τ hτ c w (hw ▸ hy), hw]
private theorem zero_germ (τ T : ℝ) (hτ : a.threshold ≤ τ) (hT : τ < T)
    (c : I a) (φ : ℝ → ℝ) (hzero : ∀ u, u ≤ T → φ u = 0)
    (p : KPFiniteCuspAtlas.rawXU F ζ hζ U) (hp : p ∉ E a τ c) :
    zeroExtension a τ c φ =ᶠ[𝓝 p] 0 := by
  by_cases hc : p ∈ closure (E a τ c)
  · have hf : p ∈ frontier (E a τ c) := by
      rw [frontier, (end_open a τ c).interior_eq]
      exact ⟨hc,hp⟩
    obtain ⟨V,hV,hpV,hbound⟩ :=
      (KPActualCollarBuffer.actual_boundary_zero_buffer F ζ hζ hF U a τ T hτ hT).1 c p hf
    filter_upwards [hV.mem_nhds hpV] with y hy
    by_cases he : y ∈ E a τ c
    · simp only [zeroExtension, Set.indicator_of_mem he, Pi.zero_apply]
      exact hzero _ (le_of_lt (hbound y hy he))
    · simp [zeroExtension, he]
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
    have he : y ∉ E a τ c := fun he => hy (subset_closure he)
    simp [zeroExtension, he]
private theorem zeroExtension_smooth (τ T : ℝ) (hτ : a.threshold ≤ τ) (hT : τ < T)
    (c : I a) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hzero : ∀ u, u ≤ T → φ u = 0) (i : Fin a.componentCount) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : S (F := F) => zeroExtension a τ c φ (Q a i x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Q a i x ∈ E a τ c
  · have hi : i = c.1 := by
      have hh := hx
      rw [← lift_range a τ hτ c] at hh
      obtain ⟨z,hz,he⟩ := hh
      exact same_component a i c x z he.symm
    subst i
    obtain ⟨γ,hγ,he⟩ := interior_height a τ hτ c x hx
    have hf : (fun y : S (F := F) => zeroExtension a τ c φ (Q a c.1 y)) =ᶠ[𝓝 x]
        (fun y => φ (localHeight γ y)) := by
      filter_upwards [he, ((end_open a τ c).preimage (Q_cont a c.1)).mem_nhds hx] with y hy hmem
      change Q a c.1 y ∈ E a τ c at hmem
      simp only [zeroExtension, Set.indicator_of_mem hmem, hy]
    exact ((hφ.comp (localHeight_smooth γ)).contDiffAt).congr_of_eventuallyEq hf
  · have he := (zero_germ a τ T hτ hT c φ hzero (Q a i x) hx).comp_tendsto
      (Q_cont a i).continuousAt
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he
private theorem zeroExtension_continuous (τ T : ℝ) (hτ : a.threshold ≤ τ) (hT : τ < T)
    (c : I a) (φ : ℝ → ℝ) (hφ : Continuous φ) (hzero : ∀ u, u ≤ T → φ u = 0) :
    Continuous (zeroExtension a τ c φ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ E a τ c
  · have he : zeroExtension a τ c φ =ᶠ[𝓝 x] (fun y => φ (t a τ c y)) := by
      filter_upwards [(end_open a τ c).mem_nhds hx] with y hy
      exact Set.indicator_of_mem hy _
    have ht := (KPActualCollarBuffer.actual_height_descent F ζ hζ hF U a τ hτ).2.2.1 c
    have hf : ContinuousAt (fun y => φ (t a τ c y)) x :=
      hφ.continuousAt.comp ((ht x hx).continuousAt ((end_open a τ c).mem_nhds hx))
    exact hf.congr he.symm
  · exact continuousAt_const.congr (zero_germ a τ T hτ hT c φ hzero x hx).symm

theorem scalar_zeroExtension_smooth_continuous
    (τ T : ℝ) (hτ : a.threshold ≤ τ) (hT : τ < T)
    (c : Σ i : Fin a.componentCount, Fin (a.cuspAtlas i).cuspCount)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hzero : ∀ u, u ≤ T → φ u = 0) :
    let lift := fun z : KPCuspCharts.Coordinates F =>
      Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
        (((a.cuspAtlas c.1).representative c.2 • KPCuspCharts.toArch F z),
          a.representative c.1)
    let endRegion := KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative c.1) ''
      KPFiniteCuspAtlas.endSet F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative c.1))
        ((a.cuspAtlas c.1).representative c.2) τ
    let height := fun x : KPFiniteCuspAtlas.rawXU F ζ hζ U =>
      if h : ∃ z : KPCuspCharts.Coordinates F, τ < z.2 ∧ lift z = x
      then (Classical.choose h).2 else 0
    let η := endRegion.indicator (fun x => φ (height x))
    (∀ i : Fin a.componentCount, ContDiff ℝ (⊤ : ℕ∞)
      (fun x : KPFiniteCuspAtlas.SymmetricSpace F => η
        (KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)
          (KPCuspSiegel.projection F _ x)))) ∧ Continuous η := by
  exact ⟨zeroExtension_smooth a τ T hτ hT c φ hφ hzero,
    zeroExtension_continuous a τ T hτ hT c φ hφ.continuous hzero⟩

theorem scalar_zeroExtension_local_model
    (τ T : ℝ) (hτ : a.threshold ≤ τ) (hT : τ < T)
    (c : Σ i : Fin a.componentCount, Fin (a.cuspAtlas i).cuspCount)
    (φ : ℝ → ℝ) (hzero : ∀ u, u ≤ T → φ u = 0) :
    let lift := fun z : KPCuspCharts.Coordinates F =>
      Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
        (((a.cuspAtlas c.1).representative c.2 • KPCuspCharts.toArch F z),
          a.representative c.1)
    let endRegion := KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative c.1) ''
      KPFiniteCuspAtlas.endSet F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative c.1))
        ((a.cuspAtlas c.1).representative c.2) τ
    let height := fun x : KPFiniteCuspAtlas.rawXU F ζ hζ U =>
      if h : ∃ z : KPCuspCharts.Coordinates F, τ < z.2 ∧ lift z = x
      then (Classical.choose h).2 else 0
    let η := endRegion.indicator (fun x => φ (height x))
    ∀ (i : Fin a.componentCount) (x : KPFiniteCuspAtlas.SymmetricSpace F),
      (fun y => η (KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)
        (KPCuspSiegel.projection F _ y))) =ᶠ[𝓝 x] 0 ∨
      ∃ γ : KPCuspArithmetic.PGL2 F,
        (fun y => η (KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)
          (KPCuspSiegel.projection F _ y))) =ᶠ[𝓝 x]
        (fun y => φ (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (γ • y))) := by
  change ∀ i x, (fun y => zeroExtension a τ c φ (Q a i y)) =ᶠ[𝓝 x] 0 ∨
    ∃ γ : KPCuspArithmetic.PGL2 F,
      (fun y => zeroExtension a τ c φ (Q a i y)) =ᶠ[𝓝 x]
        (fun y => φ (localHeight γ y))
  intro i x
  by_cases hx : Q a i x ∈ E a τ c
  · have hi : i = c.1 := by
      rw [← lift_range a τ hτ c] at hx
      obtain ⟨z,hz,he⟩ := hx
      exact same_component a i c x z he.symm
    subst i
    obtain ⟨γ,hγ,he⟩ := interior_height a τ hτ c x hx
    refine Or.inr ⟨γ, ?_⟩
    filter_upwards [he, ((end_open a τ c).preimage (Q_cont a c.1)).mem_nhds hx]
      with y hy hmem
    change Q a c.1 y ∈ E a τ c at hmem
    simp only [zeroExtension, Set.indicator_of_mem hmem, hy]
  · exact Or.inl ((zero_germ a τ T hτ hT c φ hzero (Q a i x) hx).comp_tendsto
      (Q_cont a i).continuousAt)

 abbrev stabilizer (c : I a) := KPCuspArithmetic.conjugatedStabilizer F
  (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative c.1))
  ((a.cuspAtlas c.1).cusp c.2) ((a.cuspAtlas c.1).representative c.2)
 def totalEndMap (c : I a) : KPCuspCharts.TotalQuotient F (stabilizer a c) →
    KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  Quotient.lift (L a c) (by
    intro z w h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    unfold L Q
    congr 1
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨KPCuspGenuineMonodromy.cuspInclusion F _ _ _ g, ?_⟩
    change (KPCuspGenuineMonodromy.cuspInclusion F _ _ _ g : KPCuspArithmetic.PGL2 F) •
      (((a.cuspAtlas c.1).representative c.2) • KPCuspCharts.toArch F w) =
      ((a.cuspAtlas c.1).representative c.2) • KPCuspCharts.toArch F z
    rw [KPCuspGenuineMonodromy.cuspInclusion_formula]
    simp only [mul_smul, inv_smul_smul]
    exact congrArg (fun x => ((a.cuspAtlas c.1).representative c.2) • x) hg)
private theorem totalEndMap_continuous (c : I a) : Continuous (totalEndMap a c) := by
  apply continuous_quot_lift
  exact (Q_cont a c.1).comp
    ((KPCuspSiegel.continuous_action F _).comp (KPCuspCharts.toArchHomeomorph F ((a.cuspAtlas c.1).geometry c.2).positive_dimension).continuous)
 def boundedStrip (T : ℝ) (c : I a) : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  (totalEndMap a c ∘ ((a.cuspAtlas c.1).geometry c.2).radialPresentation) ''
    (Set.univ ×ˢ Set.Icc a.threshold T)
private theorem boundedStrip_compact (T : ℝ) (c : I a) : IsCompact (boundedStrip a T c) := by
  letI := ((a.cuspAtlas c.1).geometry c.2).compact_cross
  exact (isCompact_univ.prod isCompact_Icc).image
    ((totalEndMap_continuous a c).comp ((a.cuspAtlas c.1).geometry c.2).radialPresentation.continuous)
private theorem compact_sublevel (T : ℝ) :
    IsCompact ((⋃ c : I a, E a T c)ᶜ) := by
  letI := CoreChartLocalizers.quotient_hausdorff F ζ hζ hF U a
  have hcore : IsCompact ((⋃ c : I a, E a a.threshold c)ᶜ) := by
    simpa only [Set.iUnion_sigma, E, Set.compl_eq_univ_sdiff] using a.compact_core
  have hK : IsCompact (((⋃ c : I a, E a a.threshold c)ᶜ) ∪
      ⋃ c : I a, boundedStrip a T c) := hcore.union
    (isCompact_iUnion (boundedStrip_compact a T))
  apply hK.of_isClosed_subset
  · exact (isOpen_iUnion (end_open a T)).isClosed_compl
  · intro x hx
    by_cases he : x ∈ ⋃ c : I a, E a a.threshold c
    · right
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp he
      rw [← lift_range a a.threshold le_rfl c] at hc
      obtain ⟨z,hz,rfl⟩ := hc
      have hzT : z.2 ≤ T := by
        by_contra hn
        apply hx
        apply Set.mem_iUnion.mpr
        refine ⟨c, ?_⟩

        exact ⟨KPCuspSiegel.projection F _
          (((a.cuspAtlas c.1).representative c.2) • KPCuspCharts.toArch F z),
          ⟨_, ⟨_, by
            change T < KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F z)
            rw [KPCuspCharts.toArch_meanHeight F (KPCuspCharts.positive_dimension F hF)]
            exact lt_of_not_ge hn, rfl⟩, rfl⟩, rfl⟩
      apply Set.mem_iUnion.mpr
      refine ⟨c, ?_⟩
      refine ⟨(Quotient.mk _ z.1, z.2), ⟨Set.mem_univ _, hz.le, hzT⟩, ?_⟩
      change totalEndMap a c (((a.cuspAtlas c.1).geometry c.2).radialPresentation
        (Quotient.mk _ z.1, z.2)) = L a c z
      rw [((a.cuspAtlas c.1).geometry c.2).radialPresentation_formula]
      rfl
    · exact Or.inl he

theorem height_sublevel_isCompact (T : ℝ) :
    IsCompact ((Set.univ : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) \
      (⋃ i : Fin a.componentCount, ⋃ c : Fin (a.cuspAtlas i).cuspCount,
        KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i) ''
          KPFiniteCuspAtlas.endSet F
            (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i))
            ((a.cuspAtlas i).representative c) T)) := by
  simpa only [Set.iUnion_sigma, E, Set.compl_eq_univ_sdiff] using compact_sublevel a T
end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.GenericZeroExtension

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticRegularity.LocalH1EnergyEstimates
section











noncomputable section

set_option maxHeartbeats 800000

namespace DedekindZetaZeroFree.KPContLocalEnergy

open MeasureTheory
open KPContLocalNorm

def zeroIndex (n k : ℕ) : MultiIndex n k := ⟨fun _ => 0, by simp⟩

def firstIndex {n : ℕ} (i : Fin n) : MultiIndex n 1 :=
  ⟨fun j => if j = i then 1 else 0, by
    simp only [apply_ite Fin.val, Fin.val_one, Fin.val_zero]
    simp⟩

def value {n k : ℕ} {B : LocalBall n} (u : IntegerSobolev B k) : BallL2 B :=
  u.derivatives (zeroIndex n k)

def gradient {n : ℕ} {B : LocalBall n} (u : IntegerSobolev B 1)
    (i : Fin n) : BallL2 B :=
  u.derivatives (firstIndex i)

structure Coefficients {n : ℕ} (B : LocalBall n) (cρ Cρ κ Λ : ℝ) where
  density : Space n → ℝ
  matrix : Space n → Matrix (Fin n) (Fin n) ℝ
  density_smooth : ContDiffOn ℝ (⊤ : ℕ∞) density B.carrier
  matrix_smooth : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => matrix x i j) B.carrier
  density_bounds : ∀ x ∈ B.carrier, cρ ≤ density x ∧ density x ≤ Cρ
  symmetric : ∀ x ∈ B.carrier, ∀ i j, matrix x i j = matrix x j i
  ellipticity : ∀ x ∈ B.carrier, ∀ ξ : Space n,
    κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, matrix x i j * ξ i * ξ j
  upper_bound : ∀ x ∈ B.carrier, ∀ ξ : Space n,
    (∑ i, ∑ j, matrix x i j * ξ i * ξ j) ≤ Λ * ‖ξ‖ ^ 2

def divergenceOperator {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (u : Space n → ℂ) : Space n → ℂ :=
  fun x => -(D.density x : ℂ)⁻¹ * ∑ i,
    fderiv ℝ (fun y => (D.density y : ℂ) *
      ∑ j, (D.matrix y i j : ℂ) * coordinateDerivativeList [j] u y) x
        (EuclideanSpace.single i 1)

def WeakEquation {n : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (z : ℂ)
    (u : IntegerSobolev B 1) (h : BallL2 B) : Prop :=
  ∀ φ : TestFunction B.toOpens ℂ ⊤,
    (∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) -
      z * (∫ x in B.carrier, (D.density x : ℂ) * value u x * star (φ x)) =
        ∫ x in B.carrier, (D.density x : ℂ) * h x * star (φ x)

def Represents {n k : ℕ} {B : LocalBall n} (u : IntegerSobolev B k)
    (f : Space n → ℂ) : Prop :=
  ∀ᵐ x ∂volume.restrict B.carrier, value u x = f x

def RepresentsClassicalDerivatives {n k : ℕ} {B : LocalBall n}
    (u : IntegerSobolev B k) (f : Space n → ℂ) : Prop :=
  ∀ α : MultiIndex n k,
    ∀ᵐ x ∂volume.restrict B.carrier, u.derivatives α x = coordinateDerivative α f x

def functionL2Norm {n : ℕ} (B : LocalBall n) (f : Space n → ℂ) : ℝ :=
  Real.sqrt (∫ x in B.carrier, ‖f x‖ ^ 2)

def WeakEnergyEstimate {n : ℕ} (inner outer : LocalBall n)
    {cρ Cρ κ Λ : ℝ} (D : Coefficients outer cρ Cρ κ Λ) (M C : ℝ) : Prop :=
  ∀ (z : ℂ), ‖z‖ ≤ M → ∀ (u : IntegerSobolev outer 1) (h : BallL2 outer),
    WeakEquation D z u h → ∃ v : IntegerSobolev inner 1,
      Represents v (fun x => value u x) ∧
      v.sobolevNorm ≤ C * (‖value u‖ + ‖h‖)

def SmoothEnergyEstimate {n : ℕ} (inner outer : LocalBall n)
    {cρ Cρ κ Λ : ℝ} (D : Coefficients outer cρ Cρ κ Λ) (M C : ℝ) : Prop :=
  ∀ (z : ℂ), ‖z‖ ≤ M → ∀ (u : Space n → ℂ) (h : BallL2 outer)
    (U : Set (Space n)), IsOpen U →
    Metric.closedBall outer.center outer.radius ⊆ U → ContDiffOn ℝ (⊤ : ℕ∞) u U →
    (∀ᵐ x ∂volume.restrict outer.carrier,
      divergenceOperator D u x - z * u x = h x) →
    ∃ v : IntegerSobolev inner 1, RepresentsClassicalDerivatives v u ∧
      v.sobolevNorm ≤ C * (functionL2Norm outer u + ‖h‖)

end DedekindZetaZeroFree.KPContLocalEnergy

namespace DedekindZetaZeroFree

open MeasureTheory KPContLocalNorm KPContLocalEnergy KPContLocalEnergy.SobolevEnergyEstimates

theorem kp_cont_local_energy_h1 (n : ℕ) (hn : 0 < n)
    (r R cρ Cρ κ Λ M : ℝ) (hr : 0 < r) (hrR : r < R)
    (hcρ : 0 < cρ) (hκ : 0 < κ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (inner outer : LocalBall n),
      inner.center = outer.center → inner.radius = r → outer.radius = R →
      ∀ D : Coefficients outer cρ Cρ κ Λ,
        WeakEnergyEstimate inner outer D M C ∧ SmoothEnergyEstimate inner outer D M C := by
  obtain ⟨C, hC, hcutoff⟩ :=
    cutoff_quadratic_form_bound n hn r R cρ Cρ κ Λ M hr hrR hcρ hκ hM
  refine ⟨C, hC, ?_⟩
  intro inner outer hcenter hir hor D
  have hsub : inner.carrier ⊆ outer.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hcenter, hir, hor]
    exact Metric.ball_subset_ball hrR.le
  obtain ⟨η, _hηone, hηenergy⟩ := hcutoff inner outer hcenter hir hor
  let Dr : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients outer cρ Cρ κ Λ :=
    { density := D.density
      matrix := D.matrix
      density_smooth := D.density_smooth
      matrix_smooth := D.matrix_smooth
      density_bounds := D.density_bounds
      symmetric := D.symmetric
      ellipticity := D.ellipticity
      upper_bound := D.upper_bound }
  have estimate : ∀ (z : ℂ), ‖z‖ ≤ M →
      ∀ (u : IntegerSobolev outer 1) (h : BallL2 outer), WeakEquation D z u h →
      ∃ v : IntegerSobolev inner 1,
        (∀ α : MultiIndex n 1, ∀ᵐ x ∂volume.restrict inner.carrier,
          v.derivatives α x = u.derivatives α x) ∧
        v.sobolevNorm ≤ C * (‖value u‖ + ‖h‖) := by
    intro z hz u h heq
    obtain ⟨w, hwvalue, hwgradient⟩ := multiply_smooth_compact outer η u
    have hwsupport : ∀ᵐ x ∂volume.restrict outer.carrier,
        x ∉ tsupport (fun y => η y) → value w x = 0 := by
      filter_upwards [hwvalue] with x hx
      intro hnot
      change KPContLocalEnergy.SobolevEnergyEstimates.Raw.value w x = 0
      rw [hx, image_eq_zero_of_notMem_tsupport hnot]
      simp
    obtain ⟨φ, hφ⟩ := approximate_compact_integerSobolev outer w
      (tsupport (fun y => η y)) η.hasCompactSupport η.tsupport_subset hwsupport
    have htest := weakEquation_of_test_limit outer cρ Cρ κ Λ hcρ hκ Dr z u h heq w φ hφ
    have hbound := hηenergy Dr z hz u h w hwvalue hwgradient htest
    obtain ⟨v, hvderivatives, hvnorm⟩ := restrict_integerSobolev inner outer hsub u
    refine ⟨v, hvderivatives, ?_⟩
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC.le (by positivity))).mp
    change v.sobolevNorm ^ 2 ≤ (C * (‖value u‖ + ‖h‖)) ^ 2
    rw [v.sobolevNorm_sq, hvnorm]
    exact hbound
  constructor
  · intro z hz u h heq
    obtain ⟨v, hv, hnorm⟩ := estimate z hz u h heq
    exact ⟨v, hv (zeroIndex n 1), hnorm⟩
  · intro z hz u h U hU hclosed hu heq
    obtain ⟨w, hwclassical, hweq, hwnorm⟩ :=
      smooth_solution_to_weak outer hcρ Dr z u h U hU hclosed hu heq
    obtain ⟨v, hv, hnorm⟩ := estimate z hz w h hweq
    refine ⟨v, ?_, ?_⟩
    · intro α
      have hwα := ae_restrict_of_ae_restrict_of_subset hsub (hwclassical α)
      filter_upwards [hv α, hwα] with x hxv hxw
      exact hxv.trans hxw
    · change ‖value w‖ = functionL2Norm outer u at hwnorm
      simpa only [hwnorm] using hnorm

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Restriction.BallNormMonotonicity
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalEnergy

open KPContLocalNorm MeasureTheory

theorem coordinateDerivativeList_tsupport_subset {n : ℕ} (l : List (Fin n))
    (f : Space n → ℂ) : tsupport (coordinateDerivativeList l f) ⊆ tsupport f := by
  induction l with
  | nil => exact Set.Subset.rfl
  | cons i l ih =>
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans ih

def restrictBallL2 {n : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (f : BallL2 outer) : BallL2 inner :=
  ((Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp f

theorem restrictBallL2_ae {n : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (f : BallL2 outer) :
    ∀ᵐ x ∂volume.restrict inner.carrier, restrictBallL2 hsub f x = f x :=
  MemLp.coeFn_toLp _

theorem norm_restrictBallL2_le {n : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (f : BallL2 outer) :
    ‖restrictBallL2 hsub f‖ ≤ ‖f‖ := by
  rw [restrictBallL2, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))

private theorem integral_mul_test_restrict {n : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (f : Space n → ℂ)
    (φ : TestFunction inner.toOpens ℂ ⊤) (l : List (Fin n)) :
    (∫ x in outer.carrier, f x * coordinateDerivativeList l (fun y => φ y) x) =
      ∫ x in inner.carrier, f x * coordinateDerivativeList l (fun y => φ y) x := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hsub
  intro x hx
  have hnot : x ∉ tsupport (coordinateDerivativeList l (fun y => φ y)) := by
    intro hx'
    exact hx.2 (φ.tsupport_subset (coordinateDerivativeList_tsupport_subset l _ hx'))
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

theorem isWeakDerivative_restrict {n k : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (α : MultiIndex n k)
    (f g : BallL2 outer) (hfg : IsWeakDerivative outer α f g) :
    IsWeakDerivative inner α (restrictBallL2 hsub f) (restrictBallL2 hsub g) := by
  intro φ
  let ψ : TestFunction outer.toOpens ℂ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hsub⟩
  have heq := hfg ψ
  change (∫ x in inner.carrier, restrictBallL2 hsub f x * coordinateDerivative α (fun y => φ y) x) =
    (-1 : ℂ) ^ α.degree * (∫ x in inner.carrier, restrictBallL2 hsub g x * φ x)
  have hleft : (∫ x in inner.carrier, restrictBallL2 hsub f x * coordinateDerivative α (fun y => φ y) x) =
      ∫ x in inner.carrier, f x * coordinateDerivative α (fun y => φ y) x := by
    apply integral_congr_ae
    filter_upwards [restrictBallL2_ae hsub f] with x hx
    rw [hx]
  have hright : (∫ x in inner.carrier, restrictBallL2 hsub g x * φ x) =
      ∫ x in inner.carrier, g x * φ x := by
    apply integral_congr_ae
    filter_upwards [restrictBallL2_ae hsub g] with x hx
    rw [hx]
  rw [hleft, hright]
  change (∫ x in outer.carrier, f x * coordinateDerivative α (fun y => φ y) x) =
    (-1 : ℂ) ^ α.degree * (∫ x in outer.carrier, g x * φ x) at heq
  rw [coordinateDerivative, integral_mul_test_restrict hsub f φ α.directions,
    ← coordinateDerivative] at heq
  have hzero := integral_mul_test_restrict hsub g φ []
  simp only [coordinateDerivativeList] at hzero
  rw [hzero] at heq
  exact heq

def restrictSobolev {n k : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (u : IntegerSobolev outer k) :
    IntegerSobolev inner k where
  derivatives α := restrictBallL2 hsub (u.derivatives α)
  weak_derivatives α := isWeakDerivative_restrict hsub α _ _ (u.weak_derivatives α)

theorem restrictSobolev_represents {n k : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (u : IntegerSobolev outer k) :
    Represents (restrictSobolev hsub u) (fun x => value u x) :=
  restrictBallL2_ae hsub _

theorem sobolevNorm_restrictSobolev_le {n k : ℕ} {inner outer : LocalBall n}
    (hsub : inner.carrier ⊆ outer.carrier) (u : IntegerSobolev outer k) :
    (restrictSobolev hsub u).sobolevNorm ≤ u.sobolevNorm := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro α _
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_restrictBallL2_le hsub _) 2

end DedekindZetaZeroFree.KPContLocalEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.WeakDerivatives.InteriorBallLocality
section







noncomputable section

namespace DedekindZetaZeroFree

open MeasureTheory Topology
open scoped Classical
open KPContLocalNorm KPContLocalEnergy

private theorem interior_ball {n : ℕ} (hn : 0 < n) (Ω : TopologicalSpace.Opens (Space n))
    (x : Space n) (hx : x ∈ Ω) :
    ∃ B : LocalBall n, x ∈ B.carrier ∧ closure B.carrier ⊆ (Ω : Set (Space n)) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  refine ⟨⟨hn, x, r / 2, half_pos hr⟩, ?_, ?_⟩
  · exact Metric.mem_ball_self (half_pos hr)
  · rw [LocalBall.carrier, closure_ball _ (ne_of_gt (half_pos hr))]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hsub

private theorem compact_memLp {n : ℕ} (hn : 0 < n) (Ω : TopologicalSpace.Opens (Space n))
    (f : Space n → ℂ) (hf : Measurable f)
    (hl : ∀ B : LocalBall n, closure B.carrier ⊆ (Ω : Set (Space n)) →
      MemLp f 2 (volume.restrict B.carrier))
    (K : Set (Space n)) (hK : IsCompact K) (hKO : K ⊆ Ω) :
    MemLp f 2 (volume.restrict K) := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  have hloc : LocallyIntegrableOn (fun x => ‖f x‖ ^ 2) (Ω : Set (Space n)) := by
    intro x hx
    obtain ⟨B, hxB, hBO⟩ := interior_ball hn Ω x hx
    refine ⟨B.carrier, ?_, ?_⟩
    · exact mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hxB)
    · exact (memLp_two_iff_integrable_sq_norm (hl B hBO).aestronglyMeasurable).mp (hl B hBO)
  exact hloc.integrableOn_compact_subset hKO hK

 def derivativeTest {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    (φ : TestFunction Ω ℂ ⊤) (j : Fin n) : TestFunction Ω ℂ ⊤ :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1) φ

private theorem derivativeTest_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}
    (φ : TestFunction Ω ℂ ⊤) (j : Fin n) :
    (fun x => derivativeTest φ j x) = KPCompactInteriorH1.coordinatePartial j (fun x => φ x) := by
  funext x
  rw [derivativeTest, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp)]
  rfl

private theorem test_mul_integrable {n : ℕ} (B : LocalBall n) (f : Space n → ℂ)
    (hf : MemLp f 2 (volume.restrict B.carrier)) (φ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => f x * φ x) volume := by
  apply (integrableOn_iff_integrable_of_support_subset (s := B.carrier) ?_).mp
  · exact hf.integrable_mul
      (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)
  · intro x hx
    apply φ.tsupport_subset
    apply subset_tsupport
    intro h
    apply hx
    simp [h]

private theorem ball_IBP {n : ℕ} (B : LocalBall n) (f : Space n → ℂ)
    (g : Fin n → Space n → ℂ) (h : IntegerSobolev B 1)
    (h0 : (fun x => value h x) =ᵐ[volume.restrict B.carrier] f)
    (h1 : ∀ j, (fun x => gradient h j x) =ᵐ[volume.restrict B.carrier] g j)
    (φ : TestFunction B.toOpens ℂ ⊤) (j : Fin n) :
    (∫ x, f x * KPCompactInteriorH1.coordinatePartial j (fun x => φ x) x) =
      -(∫ x, g j x * φ x) := by
  have hw := h.weak_derivatives (firstIndex j) φ
  have hd : (firstIndex j).directions = [j] := KPContLocalEnergy.SobolevEnergyEstimates.firstIndex_directions j
  have hdeg : (firstIndex j).degree = 1 := by
    simp only [MultiIndex.degree, firstIndex, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
    simp
  change (∫ x in B.carrier, value h x * coordinateDerivative (firstIndex j) (fun x => φ x) x) =
    (-1 : ℂ) ^ (firstIndex j).degree * (∫ x in B.carrier, gradient h j x * φ x) at hw
  simp only [coordinateDerivative, hd, coordinateDerivativeList, hdeg, pow_one, neg_one_mul] at hw
  have hL : (∫ x in B.carrier, f x * KPCompactInteriorH1.coordinatePartial j (fun x => φ x) x) =
      ∫ x, f x * KPCompactInteriorH1.coordinatePartial j (fun x => φ x) x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [← derivativeTest_eq φ j]
    simpa only [Pi.zero_apply, mul_zero] using congrArg (fun z : ℂ => f x * z)
      ((derivativeTest φ j).zero_on_compl hx)
  have hR : (∫ x in B.carrier, g j x * φ x) = ∫ x, g j x * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simpa only [Pi.zero_apply, mul_zero] using congrArg (fun z : ℂ => g j x * z) (φ.zero_on_compl hx)
  rw [← hL, ← hR]
  calc
    _ = ∫ x in B.carrier, value h x * KPCompactInteriorH1.coordinatePartial j (fun x => φ x) x := by
      apply integral_congr_ae
      filter_upwards [h0] with x hx
      rw [hx]
    _ = -(∫ x in B.carrier, gradient h j x * φ x) := hw
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [h1 j] with x hx
      rw [hx]

private theorem finite_test_decomposition {n : ℕ} (hn : 0 < n)
    (Ω : TopologicalSpace.Opens (Space n)) (ψ : TestFunction Ω ℂ ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → LocalBall n),
      (∀ i, closure (B i).carrier ⊆ (Ω : Set (Space n))) ∧
      ∃ φ : ∀ i, TestFunction (B i).toOpens ℂ ⊤,
        (fun x => ∑ i, φ i x) = fun x => ψ x := by
  let I := {B : LocalBall n // closure B.carrier ⊆ (Ω : Set (Space n))}
  have hcover : tsupport ψ ⊆ ⋃ i : I, i.val.carrier := by
    intro x hx
    obtain ⟨B, hxB, hBO⟩ := interior_ball hn Ω x (ψ.tsupport_subset hx)
    exact Set.mem_iUnion.mpr ⟨⟨B, hBO⟩, hxB⟩
  obtain ⟨S, hS⟩ := ψ.hasCompactSupport.elim_finite_subcover
    (fun i : I => i.val.carrier) (fun _ => Metric.isOpen_ball) hcover
  let ι := ↥S
  letI : Fintype ι := inferInstance
  let B : ι → LocalBall n := fun i => i.val.val
  have hcover' : tsupport ψ ⊆ ⋃ i : ι, (B i).carrier := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hS hx)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (Space n)) (isClosed_tsupport ψ)
    (fun i : ι => (B i).carrier) (fun _ => Metric.isOpen_ball) hcover'
  have hρdiff i : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ρ i x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp (ρ i).contMDiff)
  let φ : ∀ i : ι, TestFunction (B i).toOpens ℂ ⊤ := fun i =>
    ⟨fun x => (ρ i x : ℂ) * ψ x, (hρdiff i).mul ψ.contDiff,
      ψ.hasCompactSupport.mul_left,
      (tsupport_mul_subset_left.trans (tsupport_comp_subset Complex.ofReal_zero (ρ i))).trans (hρ i)⟩
  refine ⟨ι, inferInstance, B, fun i => i.val.property, φ, ?_⟩
  funext x
  change (∑ i : ι, (ρ i x : ℂ) * ψ x) = ψ x
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases hx : x ∈ tsupport ψ
  · have hsum := ρ.sum_eq_one hx
    rw [finsum_eq_sum_of_fintype] at hsum
    simp [hsum]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem global_IBP {n : ℕ} (hn : 0 < n) (Ω : TopologicalSpace.Opens (Space n))
    (f : Space n → ℂ) (g : Fin n → Space n → ℂ)
    (hlocal : ∀ B : LocalBall n, closure B.carrier ⊆ (Ω : Set (Space n)) →
      ∃ h : IntegerSobolev B 1,
        (fun x => value h x) =ᵐ[volume.restrict B.carrier] f ∧
        ∀ j, (fun x => gradient h j x) =ᵐ[volume.restrict B.carrier] g j)
    (ψ : TestFunction Ω ℂ ⊤) (j : Fin n) :
    (∫ x, f x * KPCompactInteriorH1.coordinatePartial j (fun x => ψ x) x) =
      -(∫ x, g j x * ψ x) := by
  obtain ⟨ι, hι, B, hBO, φ, hsum⟩ := finite_test_decomposition hn Ω ψ
  letI : Fintype ι := hι
  have hlocal' i := hlocal (B i) (hBO i)
  choose h h0 h1 using hlocal'
  have hflp i : MemLp f 2 (volume.restrict (B i).carrier) :=
    (Lp.memLp (value (h i))).ae_eq (h0 i)
  have hglp i : MemLp (g j) 2 (volume.restrict (B i).carrier) :=
    (Lp.memLp (gradient (h i) j)).ae_eq (h1 i j)
  have hdsum : (fun x => ∑ i, KPCompactInteriorH1.coordinatePartial j (fun x => φ i x) x) =
      KPCompactInteriorH1.coordinatePartial j (fun x => ψ x) := by
    funext x
    unfold KPCompactInteriorH1.coordinatePartial
    have hd := fderiv_sum (fun i (_ : i ∈ Finset.univ) =>
      (φ i).contDiff.differentiable (by simp) |>.differentiableAt (x := x))
    have he : (∑ i, fun x => φ i x) = (fun x => ψ x) := by
      funext x
      simpa only [Finset.sum_apply] using congrFun hsum x
    rw [he] at hd
    rw [hd]
    simp
  calc
    _ = ∫ x, ∑ i, f x * KPCompactInteriorH1.coordinatePartial j (fun x => φ i x) x := by
      congr 1
      funext x
      rw [← Finset.mul_sum, congrFun hdsum x]
    _ = ∑ i, ∫ x, f x * KPCompactInteriorH1.coordinatePartial j (fun x => φ i x) x := by
      apply integral_finsetSum
      intro i hi
      rw [← derivativeTest_eq (φ i) j]
      exact test_mul_integrable (B i) f (hflp i) (derivativeTest (φ i) j)
    _ = ∑ i, -(∫ x, g j x * φ i x) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact ball_IBP (B i) f g (h i) (h0 i) (h1 i) (φ i) j
    _ = -(∫ x, ∑ i, g j x * φ i x) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      rw [integral_finsetSum]
      intro i hi
      exact test_mul_integrable (B i) (g j) (hglp i) (φ i)
    _ = _ := by
      congr 1
      congr 1
      funext x
      rw [← Finset.mul_sum, congrFun hsum x]

private theorem scalar_lift_memLp {n : ℕ} (f : Space n → ℂ) (hf : Measurable f)
    (K : Set (Space n)) (hlp : MemLp f 2 (volume.restrict K)) :
    MemLp (fun x => WithLp.toLp 2 (fun _ : Fin 1 => f x)) 2 (volume.restrict K) := by
  have hm : Measurable (fun x => WithLp.toLp 2 (fun _ : Fin 1 => f x)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℂ)).measurable.comp (measurable_pi_iff.mpr (fun _ => hf))
  apply hlp.of_le_mul hm.aestronglyMeasurable (c := 1)
  apply Filter.Eventually.of_forall
  intro x
  rw [one_mul, EuclideanSpace.norm_eq]
  simp

theorem weakFirst_of_all_interior_balls (n : ℕ) (hn : 0 < n)
    (Ω : TopologicalSpace.Opens (Space n))
    (f : Space n → ℂ) (g : Fin n → Space n → ℂ)
    (hf : Measurable f) (hg : ∀ j, Measurable (g j))
    (hlocal : ∀ B : LocalBall n, closure B.carrier ⊆ (Ω : Set (Space n)) →
      ∃ h : IntegerSobolev B 1,
        (fun x => value h x) =ᵐ[volume.restrict B.carrier] f ∧
        ∀ j, (fun x => gradient h j x) =ᵐ[volume.restrict B.carrier] g j) :
    KPCompactInteriorH1.WeakFirst Ω
      (fun x => WithLp.toLp 2 (fun _ : Fin 1 => f x))
      (fun j x => WithLp.toLp 2 (fun _ : Fin 1 => g j x)) := by
  have hflp : ∀ B : LocalBall n, closure B.carrier ⊆ (Ω : Set (Space n)) →
      MemLp f 2 (volume.restrict B.carrier) := by
    intro B hB
    obtain ⟨h, h0, h1⟩ := hlocal B hB
    exact (Lp.memLp (value h)).ae_eq h0
  have hglp : ∀ j, ∀ B : LocalBall n, closure B.carrier ⊆ (Ω : Set (Space n)) →
      MemLp (g j) 2 (volume.restrict B.carrier) := by
    intro j B hB
    obtain ⟨h, h0, h1⟩ := hlocal B hB
    exact (Lp.memLp (gradient h j)).ae_eq (h1 j)
  have hlift (f : Space n → ℂ) (hf : Measurable f)
      (hl : ∀ B : LocalBall n, closure B.carrier ⊆ (Ω : Set (Space n)) →
        MemLp f 2 (volume.restrict B.carrier)) :
      KPCompactInteriorH1.LocallyL2 Ω (fun x => WithLp.toLp 2 (fun _ : Fin 1 => f x)) := by
    constructor
    · exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℂ)).measurable.comp
        (measurable_pi_iff.mpr (fun _ => hf))).aestronglyMeasurable
    · intro K hK hKO
      exact scalar_lift_memLp f hf K (compact_memLp hn Ω f hf hl K hK hKO)
  refine ⟨hlift f hf hflp, fun j => hlift (g j) (hg j) (hglp j), ?_⟩
  intro j ψ a
  change (∫ x in (Ω : Set (Space n)), f x *
      KPCompactInteriorH1.coordinatePartial j (fun x => ψ x) x) = -(∫ x in (Ω : Set (Space n)), g j x * ψ x)
  have hL : (∫ x in (Ω : Set (Space n)), f x * KPCompactInteriorH1.coordinatePartial j (fun x => ψ x) x) =
      ∫ x, f x * KPCompactInteriorH1.coordinatePartial j (fun x => ψ x) x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [← derivativeTest_eq ψ j]
    simpa only [Pi.zero_apply, mul_zero] using congrArg (fun z : ℂ => f x * z)
      ((derivativeTest ψ j).zero_on_compl hx)
  have hR : (∫ x in (Ω : Set (Space n)), g j x * ψ x) = ∫ x, g j x * ψ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simpa only [Pi.zero_apply, mul_zero] using congrArg (fun z : ℂ => g j x * z) (ψ.zero_on_compl hx)
  rw [hL, hR]
  exact global_IBP hn Ω f g hlocal ψ j

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.WeightedCovariant.CompactMetricBounds
section






noncomputable section

namespace DedekindZetaZeroFree

namespace KPCompactInteriorH1

open MeasureTheory TopologicalSpace
open scoped ContDiff InnerProductSpace

private lemma inner_re_eq {r : ℕ} (v w : V r) :
    Complex.re ⟪v, w⟫_ℂ = ∑ a, ((v a).re * (w a).re + (v a).im * (w a).im) := by
  rw [PiLp.inner_apply]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [RCLike.inner_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma quadratic_eq {n r : ℕ} {Ω : Opens (E n)} (Q : InverseMetric Ω)
    (x : E n) (v : Fin n → V r) :
    Q.quadratic x v =
      ∑ a : Fin r,
        ((∑ j, (v j a).re * (∑ k, Q.Q x j k * (v k a).re)) +
         (∑ j, (v j a).im * (∑ k, Q.Q x j k * (v k a).im))) := by
  unfold InverseMetric.quadratic
  simp_rw [inner_re_eq]
  simp_rw [Finset.mul_sum]
  have hcomm : (∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin r,
      Q.Q x j k * ((v j a).re * (v k a).re + (v j a).im * (v k a).im))
      = ∑ a : Fin r, ∑ j : Fin n, ∑ k : Fin n,
      Q.Q x j k * ((v j a).re * (v k a).re + (v j a).im * (v k a).im) := by
    calc (∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin r,
          Q.Q x j k * ((v j a).re * (v k a).re + (v j a).im * (v k a).im))
        = ∑ j : Fin n, ∑ a : Fin r, ∑ k : Fin n,
          Q.Q x j k * ((v j a).re * (v k a).re + (v j a).im * (v k a).im) := by
          apply Finset.sum_congr rfl; intro j _
          exact Finset.sum_comm
      _ = ∑ a : Fin r, ∑ j : Fin n, ∑ k : Fin n,
          Q.Q x j k * ((v j a).re * (v k a).re + (v j a).im * (v k a).im) :=
          Finset.sum_comm
  rw [hcomm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _; ring
  · apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _; ring

private lemma quadratic_smul {n r : ℕ} {Ω : Opens (E n)} (Q : InverseMetric Ω)
    (x : E n) (c : ℝ) (v : Fin n → V r) :
    Q.quadratic x (c • v) = c ^ 2 * Q.quadratic x v := by
  rw [quadratic_eq, quadratic_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hre : ∀ j, ((c • v) j a).re = c * (v j a).re := fun j => by
    simp only [Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him : ∀ j, ((c • v) j a).im = c * (v j a).im := fun j => by
    simp only [Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_mul, add_zero]
  simp only [hre, him, Finset.mul_sum]
  rw [mul_add]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring

private lemma quadratic_pos {n r : ℕ} {Ω : Opens (E n)} (Q : InverseMetric Ω)
    (x : E n) (hx : x ∈ (Ω : Set (E n))) {v : Fin n → V r} (hv : v ≠ 0) :
    0 < Q.quadratic x v := by
  rw [quadratic_eq]
  have hpd : (Q.Q x).PosDef := Q.positive_definite x hx
  have hpsd : (Q.Q x).PosSemidef := hpd.posSemidef
  have hnonneg : ∀ (u : Fin n → ℝ), 0 ≤ ∑ j, u j * (∑ k, Q.Q x j k * u k) := by
    intro u
    have := Matrix.PosSemidef.dotProduct_mulVec_nonneg hpsd u
    simpa [dotProduct, Matrix.mulVec] using this
  have hpos : ∀ (u : Fin n → ℝ), u ≠ 0 → 0 < ∑ j, u j * (∑ k, Q.Q x j k * u k) := by
    intro u hu
    have := Matrix.PosDef.dotProduct_mulVec_pos hpd hu
    simpa [dotProduct, Matrix.mulVec] using this
  have hex : ∃ a : Fin r, ∃ j : Fin n, v j a ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun j => by ext a; exact h a j)
  obtain ⟨a0, j0, ha0⟩ := hex
  have hnn : ∀ a : Fin r,
      0 ≤ ∑ j, (v j a).re * (∑ k, Q.Q x j k * (v k a).re) +
          ∑ j, (v j a).im * (∑ k, Q.Q x j k * (v k a).im) := by
    intro a
    have h1 := hnonneg (fun j => (v j a).re)
    have h2 := hnonneg (fun j => (v j a).im)
    linarith
  refine Finset.sum_pos' (fun a _ => hnn a) ⟨a0, Finset.mem_univ _, ?_⟩
  have hcase : (v j0 a0).re ≠ 0 ∨ (v j0 a0).im ≠ 0 := by
    by_cases hre : (v j0 a0).re = 0
    · right
      intro him
      exact ha0 (Complex.ext (by simpa using hre) (by simpa using him))
    · left; exact hre
  rcases hcase with hre | him
  · have hA : 0 < ∑ j, (v j a0).re * (∑ k, Q.Q x j k * (v k a0).re) :=
      hpos _ (by intro hh; exact hre (by simpa using congrFun hh j0))
    have h2 := hnonneg (fun j => (v j a0).im)
    linarith
  · have hA : 0 < ∑ j, (v j a0).im * (∑ k, Q.Q x j k * (v k a0).im) :=
      hpos _ (by intro hh; exact him (by simpa using congrFun hh j0))
    have h1 := hnonneg (fun j => (v j a0).re)
    linarith

private lemma exists_ellipticity {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (Q : InverseMetric Ω) :
    ∃ κ Λ : ℝ, 0 < κ ∧ 0 < Λ ∧
      ∀ x ∈ C, ∀ v : Fin n → V r,
        κ * (∑ j, ‖v j‖ ^ (2:ℕ)) ≤ Q.quadratic x v ∧
        Q.quadratic x v ≤ Λ * (∑ j, ‖v j‖ ^ (2:ℕ)) := by
  set S : Set (Fin n → V r) := {v | ∑ j, ‖v j‖ ^ (2:ℕ) = 1} with hSdef
  have hSclosed : IsClosed S := by
    rw [hSdef]
    have hcont : Continuous (fun v : Fin n → V r => ∑ j, ‖v j‖ ^ (2:ℕ)) :=
      continuous_finsetSum Finset.univ
        (fun j _ => ((continuous_apply j).norm).pow 2)
    exact isClosed_eq hcont continuous_const
  have hScomp : IsCompact S := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [hSdef]
      convert isCompact_empty using 1
      ext v
      simp [Finset.univ_eq_empty]
    · have hSsub : S ⊆ Metric.closedBall 0 1 := by
        intro v hv
        rw [Metric.mem_closedBall, dist_zero_right,
          pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
        intro j
        have h1 : ‖v j‖ ^ (2:ℕ) ≤ ∑ k, ‖v k‖ ^ (2:ℕ) :=
          Finset.single_le_sum (f := fun k => ‖v k‖ ^ (2:ℕ))
            (fun k _ => by positivity) (Finset.mem_univ j)
        rw [hv] at h1
        nlinarith [norm_nonneg (v j)]
      exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) hSclosed hSsub
  have hφcont : ContinuousOn (fun p : E n × (Fin n → V r) => Q.quadratic p.1 p.2)
      (C ×ˢ S) := by
    unfold InverseMetric.quadratic
    apply continuousOn_finsetSum Finset.univ
    intro j _
    apply continuousOn_finsetSum Finset.univ
    intro k _
    apply ContinuousOn.mul
    · exact (Q.smooth j k).continuousOn.comp continuous_fst.continuousOn
        (fun p hp => hCΩ hp.1)
    · have h1 : Continuous (fun p : E n × (Fin n → V r) => p.2 j) :=
        (continuous_apply j).comp continuous_snd
      have h2 : Continuous (fun p : E n × (Fin n → V r) => p.2 k) :=
        (continuous_apply k).comp continuous_snd
      exact ((Complex.continuous_re.comp continuous_inner).comp
        (h1.prodMk h2)).continuousOn
  have hKS : IsCompact (C ×ˢ S) := hC.prod hScomp
  have hpos : ∀ p ∈ C ×ˢ S, 0 < Q.quadratic p.1 p.2 := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    have hu1 : ∑ j, ‖u j‖ ^ (2:ℕ) = 1 := hu
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu1
      simp at hu1
    exact quadratic_pos Q x (hCΩ hx) hu0
  obtain ⟨κ, hκ, hκle⟩ := hKS.exists_forall_le' hφcont hpos
  set T : Set ℝ := (fun p : E n × (Fin n → V r) => Q.quadratic p.1 p.2) '' (C ×ˢ S) with hT
  have hbdd : BddAbove T := by
    rw [hT]; exact hKS.bddAbove_image hφcont
  refine ⟨κ, max 1 (sSup T), hκ, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx v
  have hκu : ∀ u ∈ S, κ ≤ Q.quadratic x u := fun u hu => hκle (x, u) ⟨hx, hu⟩
  have hΛu : ∀ u ∈ S, Q.quadratic x u ≤ max 1 (sSup T) := by
    intro u hu
    have hmem : Q.quadratic x u ∈ T := by
      rw [hT]
      exact Set.mem_image_of_mem (fun p : E n × (Fin n → V r) => Q.quadratic p.1 p.2)
        (show (x, u) ∈ C ×ˢ S from ⟨hx, hu⟩)
    exact le_trans (le_csSup hbdd hmem) (le_max_right _ _)
  by_cases hv : v = 0
  · subst hv
    constructor <;> simp [InverseMetric.quadratic]
  · set s := Real.sqrt (∑ j, ‖v j‖ ^ (2:ℕ)) with hs
    have hsum_pos : 0 < ∑ j, ‖v j‖ ^ (2:ℕ) := by
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra h; push Not at h; exact hv (funext h)
      have hle : ‖v j‖ ^ (2:ℕ) ≤ ∑ k, ‖v k‖ ^ (2:ℕ) :=
        Finset.single_le_sum (f := fun k => ‖v k‖ ^ (2:ℕ))
          (fun k _ => by positivity) (Finset.mem_univ j)
      exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hj) 2) hle
    have hspos : 0 < s := Real.sqrt_pos.mpr hsum_pos
    have hs2 : s ^ 2 = ∑ j, ‖v j‖ ^ (2:ℕ) := Real.sq_sqrt hsum_pos.le
    set u : Fin n → V r := fun j => (s⁻¹ : ℝ) • v j with hu
    have hu_smul : u = (s⁻¹ : ℝ) • v := by funext j; rfl
    have husum : ∑ j, ‖u j‖ ^ (2:ℕ) = 1 := by
      have hterm : ∀ j, ‖u j‖ ^ (2:ℕ) = (s⁻¹) ^ 2 * ‖v j‖ ^ (2:ℕ) := by
        intro j
        simp only [hu, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hspos), mul_pow]
      simp only [hterm, ← Finset.mul_sum]
      rw [← hs2, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hspos), one_pow]
    have huS : u ∈ S := husum
    have hq : Q.quadratic x v = s ^ 2 * Q.quadratic x u := by
      have h1 : Q.quadratic x u = (s⁻¹) ^ 2 * Q.quadratic x v := by
        rw [hu_smul, quadratic_smul]
      rw [h1, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hspos), one_pow, one_mul]
    constructor
    · rw [hq, ← hs2]
      calc κ * s ^ 2 ≤ Q.quadratic x u * s ^ 2 :=
            mul_le_mul_of_nonneg_right (hκu u huS) (sq_nonneg s)
        _ = s ^ 2 * Q.quadratic x u := by ring
    · rw [hq, ← hs2]
      calc s ^ 2 * Q.quadratic x u ≤ s ^ 2 * max 1 (sSup T) :=
            mul_le_mul_of_nonneg_left (hΛu u huS) (sq_nonneg s)
        _ = max 1 (sSup T) * s ^ 2 := by ring

theorem exists_compact_metric_bounds {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (w : E n → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x)
    (Q : InverseMetric Ω) (A : Connection (r := r) Ω) :
    ∃ c_w C_w κ Λ M : ℝ,
      0 < c_w ∧ 0 < C_w ∧ 0 < κ ∧ 0 < Λ ∧ 0 ≤ M ∧
      ∀ x ∈ C,
        (c_w ≤ w x ∧ w x ≤ C_w) ∧
        (∀ v : Fin n → V r,
          κ * (∑ j, ‖v j‖ ^ (2 : ℕ)) ≤ Q.quadratic x v ∧
          Q.quadratic x v ≤ Λ * (∑ j, ‖v j‖ ^ (2 : ℕ))) ∧
        (∀ j : Fin n, ‖A.A j x‖ ≤ M) := by
  have hwC : ContinuousOn w C := hw.continuousOn.mono hCΩ
  obtain ⟨c_w, hc_w, hc_wle⟩ := hC.exists_forall_le' hwC (fun b hb => hwpos b (hCΩ hb))
  have hbddw : BddAbove (w '' C) := hC.bddAbove_image hwC
  obtain ⟨κ, Λ, hκ, hΛ, hell⟩ := exists_ellipticity Ω C hC hCΩ Q
  have hAcont : ∀ j : Fin n, ContinuousOn (fun x => ‖A.A j x‖) C :=
    fun j => ((A.smooth j).continuousOn.norm).mono hCΩ
  have hbddA : ∀ j : Fin n, BddAbove ((fun x => ‖A.A j x‖) '' C) :=
    fun j => hC.bddAbove_image (hAcont j)
  set M : ℝ := max 0 (sSup (Set.range fun j : Fin n => sSup ((fun x => ‖A.A j x‖) '' C)))
    with hM
  refine ⟨c_w, max 1 (sSup (w '' C)), κ, Λ, M, hc_w,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), hκ, hΛ, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨⟨hc_wle x hx, ?_⟩, hell x hx, ?_⟩
  · exact le_trans (le_csSup hbddw (Set.mem_image_of_mem w hx)) (le_max_right _ _)
  · intro j
    have h1 : ‖A.A j x‖ ≤ sSup ((fun x => ‖A.A j x‖) '' C) :=
      le_csSup (hbddA j) (Set.mem_image_of_mem _ hx)
    have h2 : sSup ((fun x => ‖A.A j x‖) '' C) ≤
        sSup (Set.range fun j : Fin n => sSup ((fun x => ‖A.A j x‖) '' C)) := by
      apply le_csSup
      · exact (Set.finite_range _).bddAbove
      · exact Set.mem_range_self j
    exact le_trans h1 (le_trans h2 (le_max_right _ _))

theorem weightedMeasure_mutually_absolutelyContinuous {n : ℕ}
    (Ω : Opens (E n)) (w : E n → ℝ)
    (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x) :
    KPChartL2.weightedMeasure n (Ω : Set (E n)) w ≪
        volume.restrict (Ω : Set (E n)) ∧
      volume.restrict (Ω : Set (E n)) ≪
        KPChartL2.weightedMeasure n (Ω : Set (E n)) w := by
  have hΩ : MeasurableSet (Ω : Set (E n)) := Ω.isOpen.measurableSet
  have hcont : ContinuousOn w (Ω : Set (E n)) := hw.continuousOn
  have hwae : AEMeasurable w (volume.restrict (Ω : Set (E n))) := hcont.aemeasurable hΩ
  refine ⟨?_, ?_⟩
  · rw [KPChartL2.weightedMeasure]
    exact withDensity_absolutelyContinuous _ _
  · rw [KPChartL2.weightedMeasure]
    refine withDensity_absolutelyContinuous' ?_ ?_
    · exact ENNReal.measurable_ofReal.comp_aemeasurable hwae
    · filter_upwards [self_mem_ae_restrict hΩ] with x hx
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (hwpos x hx))

private theorem weight_bounds {n : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (w : E n → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x) :
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ x ∈ C, c ≤ w x ∧ w x ≤ b := by
  by_cases hne : C.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hC.exists_isMinOn hne (hw.continuousOn.mono hCΩ)
    obtain ⟨b, hb⟩ := hC.bddAbove_image (hw.continuousOn.mono hCΩ)
    refine ⟨w x, max b 1, hwpos x (hCΩ hx), lt_max_of_lt_right zero_lt_one, ?_⟩
    intro y hy
    exact ⟨hmin hy, (hb (Set.mem_image_of_mem w hy)).trans (le_max_left _ _)⟩
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

private theorem weight_measure_bounds {n : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (w : E n → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x) :
    ∃ c b : ENNReal, c ≠ ⊤ ∧ b ≠ ⊤ ∧
      volume.restrict C ≤ c • (KPChartL2.weightedMeasure n (Ω : Set (E n)) w).restrict C ∧
      (KPChartL2.weightedMeasure n (Ω : Set (E n)) w).restrict C ≤ b • volume.restrict C := by
  obtain ⟨a, b, ha, hb, hab⟩ := weight_bounds Ω C hC hCΩ w hw hwpos
  have heq : (KPChartL2.weightedMeasure n (Ω : Set (E n)) w).restrict C =
      (volume.restrict C).withDensity (fun x => ENNReal.ofReal (w x)) := by
    rw [KPChartL2.weightedMeasure, restrict_withDensity hC.measurableSet,
      Measure.restrict_restrict_of_subset hCΩ]
  have hd : AEMeasurable (fun x => ENNReal.ofReal (w x)) (volume.restrict C) :=
    ((hw.continuousOn.mono hCΩ).aemeasurable hC.measurableSet).ennreal_ofReal
  have hn : ∀ᵐ x ∂volume.restrict C, ENNReal.ofReal (w x) ≠ 0 := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hwpos x (hCΩ hx)))
  have hi : ((volume.restrict C).withDensity (fun x => ENNReal.ofReal (w x))).withDensity
      (fun x => (ENNReal.ofReal (w x))⁻¹) = volume.restrict C :=
    withDensity_inv_same₀ hd hn (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  refine ⟨(ENNReal.ofReal a)⁻¹, ENNReal.ofReal b,
    ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr ha)), ENNReal.ofReal_ne_top, ?_, ?_⟩
  · rw [heq]
    calc
      volume.restrict C = ((volume.restrict C).withDensity (fun x => ENNReal.ofReal (w x))).withDensity
          (fun x => (ENNReal.ofReal (w x))⁻¹) := hi.symm
      _ ≤ ((volume.restrict C).withDensity (fun x => ENNReal.ofReal (w x))).withDensity
          (fun _ => (ENNReal.ofReal a)⁻¹) := by
        apply withDensity_mono
        apply (withDensity_absolutelyContinuous _ _).ae_le
        filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
        exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hab x hx).1)
      _ = _ := withDensity_const _
  · rw [heq, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hab x hx).2

private theorem supported_restrict_iff {n r : ℕ} (C : Set (E n))
    (hC : MeasurableSet C) (μ : Measure (E n)) (f : E n → V r)
    (hfsupp : ∀ᵐ x ∂μ, x ∉ C → f x = 0) :
    MemLp f 2 μ ↔ MemLp f 2 (μ.restrict C) := by
  refine ⟨fun hf => hf.restrict C, fun hf => ?_⟩
  have heq : C.indicator f =ᵐ[μ] f := by
    filter_upwards [hfsupp] with x hx
    by_cases h : x ∈ C
    · simp [h]
    · simp [h, hx h]
  exact ((memLp_indicator_iff_restrict hC.nullMeasurableSet).mpr hf).ae_eq heq

private theorem connection_term_memLp {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (A : Connection (r := r) Ω) (f : E n → V r)
    (hf : MemLp f 2 (volume.restrict (Ω : Set (E n))))
    (hfsupp : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → f x = 0)
    (j : Fin n) : MemLp (fun x => A.A j x (f x)) 2
      (volume.restrict (Ω : Set (E n))) := by
  obtain ⟨b, hb⟩ := hC.bddAbove_image ((A.smooth j).continuousOn.norm.mono hCΩ)
  have hmeas : AEStronglyMeasurable (fun x => A.A j x (f x))
      (volume.restrict (Ω : Set (E n))) :=
    (ContinuousLinearMap.apply ℂ (V r)).aestronglyMeasurable_comp₂
      hf.aestronglyMeasurable
      ((A.smooth j).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
  apply (hf.norm.const_smul (max b 0)).mono hmeas
  filter_upwards [hfsupp] with x hx
  by_cases hxC : x ∈ C
  · calc
      ‖A.A j x (f x)‖ ≤ ‖A.A j x‖ * ‖f x‖ := (A.A j x).le_opNorm _
      _ ≤ max b 0 * ‖f x‖ := mul_le_mul_of_nonneg_right
        ((hb (Set.mem_image_of_mem _ hxC)).trans (le_max_left _ _)) (norm_nonneg _)
      _ = ‖((max b 0) • (fun x => ‖f x‖)) x‖ := by simp [abs_of_nonneg (le_max_right b 0)]
  · simp [hx hxC]
private theorem compact_section_memLp_iff {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (w : E n → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x)
    (f : E n → V r)
    (hfsupp : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → f x = 0) :
    MemLp f 2 (volume.restrict (Ω : Set (E n))) ↔
      MemLp f 2 (KPChartL2.weightedMeasure n (Ω : Set (E n)) w) := by
  obtain ⟨c, b, hc, hb, hlo, hhi⟩ := weight_measure_bounds Ω C hC hCΩ w hw hwpos
  have hwfsupp : ∀ᵐ x ∂KPChartL2.weightedMeasure n (Ω : Set (E n)) w,
      x ∉ C → f x = 0 := (withDensity_absolutelyContinuous
    (volume.restrict (Ω : Set (E n))) (fun x => ENNReal.ofReal (w x))).ae_le hfsupp
  rw [supported_restrict_iff C hC.measurableSet _ f hfsupp,
    supported_restrict_iff C hC.measurableSet _ f hwfsupp,
    Measure.restrict_restrict_of_subset hCΩ]
  exact ⟨fun hf => hf.of_measure_le_smul hb hhi, fun hf => hf.of_measure_le_smul hc hlo⟩

private theorem energy_meas {n r : ℕ} (Ω : Opens (E n))
    (w : E n → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (Q : InverseMetric Ω) (d : Fin n → E n → V r)
    (hd : ∀ j, AEStronglyMeasurable (d j) (volume.restrict (Ω : Set (E n)))) :
    AEStronglyMeasurable (fun x => w x * Q.quadratic x (fun j => d j x))
      (volume.restrict (Ω : Set (E n))) := by
  apply (hw.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet).mul
  unfold InverseMetric.quadratic
  have hh : ∀ j k, AEStronglyMeasurable (fun x => Q.Q x j k * Complex.re ⟪d j x, d k x⟫_ℂ)
      (volume.restrict (Ω : Set (E n))) := fun j k =>
    ((Q.smooth j k).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet).mul
      (Complex.continuous_re.comp_aestronglyMeasurable ((hd j).inner (hd k)))
  convert Finset.aestronglyMeasurable_sum Finset.univ (fun j _ =>
      Finset.aestronglyMeasurable_sum Finset.univ (fun k _ => hh j k)) using 1
  funext x
  simp
private theorem compact_energy_iff {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (w : E n → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x)
    (Q : InverseMetric Ω) (A : Connection (r := r) Ω)
    (d : Fin n → E n → V r)
    (hd : ∀ j, AEStronglyMeasurable (d j) (volume.restrict (Ω : Set (E n))))
    (hsupp : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → d j x = 0) :
    (∀ j, MemLp (d j) 2 (volume.restrict (Ω : Set (E n)))) ↔
      Integrable (fun x => w x * Q.quadratic x (fun j => d j x))
        (volume.restrict (Ω : Set (E n))) := by
  obtain ⟨a, b, κ, Λ, M, ha, hb, hk, hl, hM, hbound⟩ :=
    exists_compact_metric_bounds Ω C hC hCΩ w hw hwpos Q A
  have hzero : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → ∀ j, d j x = 0 := by
    have hall : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), ∀ j, x ∉ C → d j x = 0 :=
      (Filter.eventually_all.mpr hsupp)
    exact hall.mono fun x hx hxC j => hx j hxC
  have hpoint : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      a * κ * (∑ j, ‖d j x‖ ^ 2) ≤ w x * Q.quadratic x (fun j => d j x) ∧
      w x * Q.quadratic x (fun j => d j x) ≤ b * Λ * (∑ j, ‖d j x‖ ^ 2) := by
    filter_upwards [hzero] with x hx
    by_cases hxC : x ∈ C
    · obtain ⟨hwx, hqx, hax⟩ := hbound x hxC
      have hs : 0 ≤ ∑ j, ‖d j x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hqn : 0 ≤ Q.quadratic x (fun j => d j x) :=
        (mul_nonneg hk.le hs).trans (hqx _).1
      constructor
      · calc
          a * κ * (∑ j, ‖d j x‖ ^ 2) = a * (κ * (∑ j, ‖d j x‖ ^ 2)) := by ring
          _ ≤ a * Q.quadratic x (fun j => d j x) := mul_le_mul_of_nonneg_left (hqx _).1 ha.le
          _ ≤ w x * Q.quadratic x (fun j => d j x) := mul_le_mul_of_nonneg_right hwx.1 hqn
      · calc
          w x * Q.quadratic x (fun j => d j x) ≤ b * Q.quadratic x (fun j => d j x) :=
            mul_le_mul_of_nonneg_right hwx.2 hqn
          _ ≤ b * (Λ * (∑ j, ‖d j x‖ ^ 2)) := mul_le_mul_of_nonneg_left (hqx _).2 hb.le
          _ = b * Λ * (∑ j, ‖d j x‖ ^ 2) := by ring
    · simp [hx hxC, InverseMetric.quadratic]
  have hnonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      0 ≤ w x * Q.quadratic x (fun j => d j x) := hpoint.mono fun x hx =>
    (mul_nonneg (mul_nonneg ha.le hk.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hx.1
  constructor
  · intro hdLp
    have hi : Integrable (fun x => ∑ j, ‖d j x‖ ^ 2)
        (volume.restrict (Ω : Set (E n))) :=
      integrable_finsetSum _ (fun j _ => (hdLp j).integrable_norm_pow (by norm_num))
    apply (hi.const_mul (b * Λ)).mono' (energy_meas Ω w hw Q d hd)
    filter_upwards [hpoint, hnonneg] with x hx hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hx.2
  · intro hi j
    apply (memLp_two_iff_integrable_sq_norm (hd j)).mpr
    apply (hi.const_mul ((a * κ)⁻¹)).mono' ((hd j).norm.pow 2)
    filter_upwards [hpoint] with x hx
    have hsum : ‖d j x‖ ^ 2 ≤ ∑ k, ‖d k x‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖d k x‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have hp : 0 < a * κ := mul_pos ha hk
    have hh : a * κ * ‖d j x‖ ^ 2 ≤ w x * Q.quadratic x (fun j => d j x) :=
      (mul_le_mul_of_nonneg_left hsum hp.le).trans hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (le_inv_mul_iff₀ hp).mpr hh

theorem compact_finiteH0_iff_finiteHw {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (w : E n → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x)
    (Q : InverseMetric Ω) (A : Connection (r := r) Ω)
    (f : E n → V r) (g : Fin n → E n → V r)
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ω : Set (E n))))
    (hgmeas : ∀ j, AEStronglyMeasurable (g j) (volume.restrict (Ω : Set (E n))))
    (hfsupp : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → f x = 0)
    (hgsupp : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → g j x = 0) :
    FiniteH0 (Ω : Set (E n)) f g ↔
      FiniteHw (Ω : Set (E n)) w Q A f g := by
  have hdf : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∉ C → covariantFirst A f g j x = 0 := by
    intro j
    filter_upwards [hfsupp, hgsupp j] with x hx hy
    intro hxC
    simp [covariantFirst, hx hxC, hy hxC]
  have hdmeas : ∀ j, AEStronglyMeasurable (covariantFirst A f g j)
      (volume.restrict (Ω : Set (E n))) := by
    intro j
    exact (hgmeas j).add ((ContinuousLinearMap.apply ℂ (V r)).aestronglyMeasurable_comp₂
      hfmeas ((A.smooth j).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet))
  have he := compact_energy_iff Ω C hC hCΩ w hw hwpos Q A
    (fun j => covariantFirst A f g j) hdmeas hdf
  have hfe := compact_section_memLp_iff Ω C hC hCΩ w hw hwpos f hfsupp
  constructor
  · rintro ⟨hf, hg⟩
    refine ⟨hfe.mp hf, he.mp (fun j => ?_)⟩
    exact (hg j).add (connection_term_memLp Ω C hC hCΩ A f hf hfsupp j)
  · rintro ⟨hf, hi⟩
    have hf0 := hfe.mpr hf
    have hd := he.mpr hi
    refine ⟨hf0, fun j => ?_⟩
    have hg := (hd j).sub (connection_term_memLp Ω C hC hCΩ A f hf0 hfsupp j)
    convert hg using 1
    funext x
    simp [covariantFirst]

theorem compact_finiteH0_iff_weighted_covariant_memLp {n r : ℕ}
    (Ω : Opens (E n)) (C : Set (E n)) (hC : IsCompact C)
    (hCΩ : C ⊆ (Ω : Set (E n))) (w : E n → ℝ)
    (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x)
    (A : Connection (r := r) Ω)
    (f : E n → V r) (g : Fin n → E n → V r)
    (hfmeas : AEStronglyMeasurable f (volume.restrict (Ω : Set (E n))))
    (hgmeas : ∀ j, AEStronglyMeasurable (g j) (volume.restrict (Ω : Set (E n))))
    (hfsupp : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → f x = 0)
    (hgsupp : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → g j x = 0) :
    FiniteH0 (Ω : Set (E n)) f g ↔
      (MemLp f 2 (KPChartL2.weightedMeasure n (Ω : Set (E n)) w) ∧
        ∀ j, MemLp (covariantFirst A f g j) 2
          (KPChartL2.weightedMeasure n (Ω : Set (E n)) w)) := by
  have hdf : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      x ∉ C → covariantFirst A f g j x = 0 := by
    intro j
    filter_upwards [hfsupp, hgsupp j] with x hx hy
    intro hxC
    simp [covariantFirst, hx hxC, hy hxC]
  have hfe := compact_section_memLp_iff Ω C hC hCΩ w hw hwpos f hfsupp
  have hde := fun j => compact_section_memLp_iff Ω C hC hCΩ w hw hwpos
    (covariantFirst A f g j) (hdf j)
  constructor
  · rintro ⟨hf, hg⟩
    refine ⟨hfe.mp hf, fun j => (hde j).mp ?_⟩
    exact (hg j).add (connection_term_memLp Ω C hC hCΩ A f hf hfsupp j)
  · rintro ⟨hf, hd⟩
    have hf0 := hfe.mpr hf
    refine ⟨hf0, fun j => ?_⟩
    have hg := ((hde j).mpr (hd j)).sub
      (connection_term_memLp Ω C hC hCΩ A f hf0 hfsupp j)
    convert hg using 1
    funext x
    simp [covariantFirst]

private theorem weighted_sq_integral {n r : ℕ} (Ω : Opens (E n)) (w : E n → ℝ)
    (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x) (f : E n → V r) :
    (∫ x, ‖f x‖ ^ 2 ∂KPChartL2.weightedMeasure n (Ω : Set (E n)) w) =
      ∫ x in (Ω : Set (E n)), w x * ‖f x‖ ^ 2 := by
  rw [KPChartL2.weightedMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (hw.continuousOn.aemeasurable Ω.isOpen.measurableSet).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simp [ENNReal.toReal_ofReal (hwpos x hx).le]

private theorem density_bounds {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (w : E n → ℝ) (Q : InverseMetric Ω)
    (A : Connection (r := r) Ω) (a b κ Λ M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < κ) (hl : 0 < Λ) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ C,
      (a ≤ w x ∧ w x ≤ b) ∧
      (∀ v : Fin n → V r, κ * (∑ j, ‖v j‖ ^ 2) ≤ Q.quadratic x v ∧
        Q.quadratic x v ≤ Λ * (∑ j, ‖v j‖ ^ 2)) ∧
      (∀ j, ‖A.A j x‖ ≤ M))
    (f : E n → V r) (g : Fin n → E n → V r)
    (hfsupp : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → f x = 0)
    (hgsupp : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → g j x = 0) :
    let B := b + 2 * b * Λ + 2 * b * Λ * n * M ^ 2
    let D := a⁻¹ + 2 * (a * κ)⁻¹ + 2 * n * M ^ 2 * a⁻¹
    ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      0 ≤ w x * Q.quadratic x (fun j => covariantFirst A f g j x) ∧
      w x * ‖f x‖ ^ 2 + w x * Q.quadratic x (fun j => covariantFirst A f g j x) ≤
        B * (‖f x‖ ^ 2 + ∑ j, ‖g j x‖ ^ 2) ∧
      ‖f x‖ ^ 2 + ∑ j, ‖g j x‖ ^ 2 ≤
        D * (w x * ‖f x‖ ^ 2 + w x * Q.quadratic x (fun j => covariantFirst A f g j x)) := by
  dsimp only
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), ∀ j, x ∉ C → g j x = 0 :=
    Filter.eventually_all.mpr hgsupp
  filter_upwards [hfsupp, hall] with x hfx hgx
  by_cases hxC : x ∈ C
  · obtain ⟨hwx, hqx, hax⟩ := hbound x hxC
    let F := ‖f x‖ ^ 2
    let G := ∑ j, ‖g j x‖ ^ 2
    let d := fun j => covariantFirst A f g j x
    let J := ∑ j, ‖d j‖ ^ 2
    have hF : 0 ≤ F := sq_nonneg _
    have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hconn : ∀ j, ‖A.A j x (f x)‖ ≤ M * ‖f x‖ := fun j =>
      ((A.A j x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hax j) (norm_nonneg _))
    have hdg : ∀ j, ‖d j‖ ^ 2 ≤ 2 * ‖g j x‖ ^ 2 + 2 * M ^ 2 * F := by
      intro j
      have hh : ‖d j‖ ≤ ‖g j x‖ + M * ‖f x‖ := (norm_add_le _ _).trans
        (add_le_add_right (hconn j) _)
      dsimp [F]
      nlinarith [norm_nonneg (d j), norm_nonneg (g j x), norm_nonneg (f x),
        mul_nonneg hM (norm_nonneg (f x)), sq_nonneg (‖g j x‖ - M * ‖f x‖)]
    have hgd : ∀ j, ‖g j x‖ ^ 2 ≤ 2 * ‖d j‖ ^ 2 + 2 * M ^ 2 * F := by
      intro j
      have hh : ‖g j x‖ ≤ ‖d j‖ + M * ‖f x‖ := by
        have heq : g j x = d j - A.A j x (f x) := by simp [d, covariantFirst]
        rw [heq]
        exact (norm_sub_le _ _).trans (add_le_add_right (hconn j) _)
      dsimp [F]
      nlinarith [norm_nonneg (d j), norm_nonneg (g j x), norm_nonneg (f x),
        mul_nonneg hM (norm_nonneg (f x)), sq_nonneg (‖d j‖ - M * ‖f x‖)]
    have hJG : J ≤ 2 * G + 2 * n * M ^ 2 * F := by
      have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hdg j)
      simpa [J, G, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hh
    have hGJ : G ≤ 2 * J + 2 * n * M ^ 2 * F := by
      have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hgd j)
      simpa [J, G, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hh
    have hqlo : κ * J ≤ Q.quadratic x d := (hqx d).1
    have hqhi : Q.quadratic x d ≤ Λ * J := (hqx d).2
    have hqn : 0 ≤ Q.quadratic x d := (mul_nonneg hk.le hJ).trans hqlo
    have hwqn : 0 ≤ w x * Q.quadratic x d := mul_nonneg (ha.le.trans hwx.1) hqn
    have hWF : w x * F ≤ b * F := mul_le_mul_of_nonneg_right hwx.2 hF
    have hWJ : w x * Q.quadratic x d ≤ b * Λ * J := by
      calc w x * Q.quadratic x d ≤ b * Q.quadratic x d := mul_le_mul_of_nonneg_right hwx.2 hqn
           _ ≤ b * (Λ * J) := mul_le_mul_of_nonneg_left hqhi hb.le
           _ = b * Λ * J := by ring
    have hFrev : F ≤ a⁻¹ * (w x * F) := (le_inv_mul_iff₀ ha).mpr
      (mul_le_mul_of_nonneg_right hwx.1 hF)
    have hJrev : J ≤ (a * κ)⁻¹ * (w x * Q.quadratic x d) := by
      apply (le_inv_mul_iff₀ (mul_pos ha hk)).mpr
      calc a * κ * J = a * (κ * J) := by ring
           _ ≤ a * Q.quadratic x d := mul_le_mul_of_nonneg_left hqlo ha.le
           _ ≤ w x * Q.quadratic x d := mul_le_mul_of_nonneg_right hwx.1 hqn
    have hJG' := mul_le_mul_of_nonneg_left hJG (mul_pos hb hl).le
    have hFrev' := mul_le_mul_of_nonneg_left hFrev
      (by positivity : 0 ≤ 2 * (n : ℝ) * M ^ 2)
    have hJrev' := mul_le_mul_of_nonneg_left hJrev (by norm_num : (0 : ℝ) ≤ 2)
    change 0 ≤ w x * Q.quadratic x d ∧
      w x * F + w x * Q.quadratic x d ≤
        (b + 2*b*Λ + 2*b*Λ*n*M^2) * (F+G) ∧
      F+G ≤ (a⁻¹ + 2*(a*κ)⁻¹ + 2*n*M^2*a⁻¹) * (w x*F + w x*Q.quadratic x d)
    refine ⟨hwqn, ?_, ?_⟩
    · have ht : 0 ≤ b * G + 2*b*Λ*F + 2*b*Λ*n*M^2*G :=
        add_nonneg (add_nonneg (mul_nonneg hb.le hG)
          (mul_nonneg (by positivity) hF)) (mul_nonneg (by positivity) hG)
      nlinarith only [hWF, hWJ, hJG', ht]
    · have hWFpos : 0 ≤ w x * F := mul_nonneg (ha.le.trans hwx.1) hF
      have ht : 0 ≤ a⁻¹*(w x*Q.quadratic x d) + 2*(a*κ)⁻¹*(w x*F) +
          2*n*M^2*a⁻¹*(w x*Q.quadratic x d) :=
        add_nonneg (add_nonneg (mul_nonneg (inv_nonneg.mpr ha.le) hwqn)
          (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (mul_pos ha hk).le)) hWFpos))
          (mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr ha.le)) hwqn)
      nlinarith
  · simp [hfx hxC, hgx, hxC, covariantFirst, InverseMetric.quadratic]

private theorem sqrt_sum_bounds (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a + Real.sqrt b ∧
    Real.sqrt a + Real.sqrt b ≤ 2 * Real.sqrt (a+b) := by
  have hA := Real.sq_sqrt ha
  have hB := Real.sq_sqrt hb
  have hC := Real.sq_sqrt (add_nonneg ha hb)
  have hnA := Real.sqrt_nonneg a
  have hnB := Real.sqrt_nonneg b
  have hnC := Real.sqrt_nonneg (a+b)
  constructor <;> nlinarith [mul_nonneg hnA hnB, sq_nonneg (Real.sqrt a - Real.sqrt b)]

private theorem weighted_sq_integrable {n r : ℕ} (Ω : Opens (E n))
    (w : E n → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x) (f : E n → V r)
    (hf : MemLp f 2 (KPChartL2.weightedMeasure n (Ω : Set (E n)) w)) :
    Integrable (fun x => w x * ‖f x‖ ^ 2) (volume.restrict (Ω : Set (E n))) := by
  have hd : AEMeasurable (fun x => ENNReal.ofReal (w x)) (volume.restrict (Ω : Set (E n))) :=
    (hw.continuousOn.aemeasurable Ω.isOpen.measurableSet).ennreal_ofReal
  have hh := (integrable_withDensity_iff_integrable_smul₀' hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp
    (hf.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0))
  convert hh.congr (show (fun x => (ENNReal.ofReal (w x)).toReal • ‖f x‖ ^ 2) =ᵐ[
      volume.restrict (Ω : Set (E n))] (fun x => w x * ‖f x‖ ^ 2) from ?_)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simp [ENNReal.toReal_ofReal (hwpos x hx).le]

end KPCompactInteriorH1

open KPCompactInteriorH1 MeasureTheory TopologicalSpace
open scoped ContDiff

theorem kp_cont_compact_h1_metric_bounds {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (w : E n → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (hwpos : ∀ x ∈ (Ω : Set (E n)), 0 < w x)
    (Q : InverseMetric Ω) (A : Connection (r := r) Ω) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧
      ∀ (f : E n → V r) (g : Fin n → E n → V r)
        (hfsupp : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → f x = 0)
        (hgsupp : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), x ∉ C → g j x = 0)
        (h0 : FiniteH0 (Ω : Set (E n)) f g),
        let hW := (compact_finiteH0_iff_finiteHw Ω C hC hCΩ w hw hwpos Q A f g
          h0.1.aestronglyMeasurable (fun j => (h0.2 j).aestronglyMeasurable)
          hfsupp hgsupp).mp h0
        c * H0 (Ω : Set (E n)) f g h0 ≤ Hw (Ω : Set (E n)) w Q A f g hW ∧
          Hw (Ω : Set (E n)) w Q A f g hW ≤ C' * H0 (Ω : Set (E n)) f g h0 := by
  obtain ⟨a, b, κ, Λ, M, ha, hb, hk, hl, hM, hbound⟩ :=
    exists_compact_metric_bounds Ω C hC hCΩ w hw hwpos Q A
  let B := b + 2 * b * Λ + 2 * b * Λ * n * M ^ 2
  let D := a⁻¹ + 2 * (a * κ)⁻¹ + 2 * n * M ^ 2 * a⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(2 * Real.sqrt D)⁻¹, 2 * Real.sqrt B,
    inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr hD)),
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hB), ?_⟩
  intro f g hfsupp hgsupp h0
  dsimp only
  let hW := (compact_finiteH0_iff_finiteHw Ω C hC hCΩ w hw hwpos Q A f g
    h0.1.aestronglyMeasurable (fun j => (h0.2 j).aestronglyMeasurable)
    hfsupp hgsupp).mp h0
  let μ := volume.restrict (Ω : Set (E n))
  let F := ∫ x, ‖f x‖ ^ 2 ∂μ
  let G := ∫ x, (∑ j, ‖g j x‖ ^ 2) ∂μ
  let U := ∫ x, w x * ‖f x‖ ^ 2 ∂μ
  let T := ∫ x, w x * Q.quadratic x (fun j => covariantFirst A f g j x) ∂μ
  have hfI : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    h0.1.integrable_norm_pow (by norm_num)
  have hgI : ∀ j, Integrable (fun x => ‖g j x‖ ^ 2) μ := fun j =>
    (h0.2 j).integrable_norm_pow (by norm_num)
  have hGI : Integrable (fun x => ∑ j, ‖g j x‖ ^ 2) μ :=
    integrable_finsetSum _ (fun j _ => hgI j)
  have hUI : Integrable (fun x => w x * ‖f x‖ ^ 2) μ :=
    weighted_sq_integrable Ω w hw hwpos f hW.1
  have hTI : Integrable (fun x => w x * Q.quadratic x (fun j => covariantFirst A f g j x)) μ := hW.2
  have hpoint := density_bounds Ω C w Q A a b κ Λ M ha hb hk hl hM hbound f g hfsupp hgsupp
  have hF : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  have hG : 0 ≤ G := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU : 0 ≤ U := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact mul_nonneg (hwpos x hx).le (sq_nonneg _)
  have hT : 0 ≤ T := integral_nonneg_of_ae (hpoint.mono fun x hx => hx.1)
  have hupper : U + T ≤ B * (F + G) := by
    have hh := integral_mono_ae (hUI.add hTI) ((hfI.add hGI).const_mul B)
      (hpoint.mono fun x hx => hx.2.1)
    simpa only [Pi.add_apply, integral_add hUI hTI, integral_const_mul, integral_add hfI hGI] using hh
  have hlower : F + G ≤ D * (U + T) := by
    have hh := integral_mono_ae (hfI.add hGI) ((hUI.add hTI).const_mul D)
      (hpoint.mono fun x hx => hx.2.2)
    simpa only [Pi.add_apply, integral_add hUI hTI, integral_const_mul, integral_add hfI hGI] using hh
  have h0eq : H0 (Ω : Set (E n)) f g h0 = Real.sqrt F + Real.sqrt G := by
    unfold H0 l2Norm
    congr 1
    rw [show G = ∑ j, ∫ x, ‖g j x‖ ^ 2 ∂μ from integral_finsetSum _ (fun j _ => hgI j)]
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro j hj
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hWeq : Hw (Ω : Set (E n)) w Q A f g hW = Real.sqrt U + Real.sqrt T := by
    unfold Hw l2Norm
    rw [weighted_sq_integral Ω w hw hwpos f]
  have h0bounds := sqrt_sum_bounds F G hF hG
  have hWbounds := sqrt_sum_bounds U T hU hT
  have hupper_sqrt : Real.sqrt (U+T) ≤ Real.sqrt B * Real.sqrt (F+G) := by
    simpa only [Real.sqrt_mul hB.le] using Real.sqrt_le_sqrt hupper
  have hlower_sqrt : Real.sqrt (F+G) ≤ Real.sqrt D * Real.sqrt (U+T) := by
    simpa only [Real.sqrt_mul hD.le] using Real.sqrt_le_sqrt hlower
  rw [h0eq, hWeq]
  constructor
  · apply (inv_mul_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hD))).mpr
    have hh := mul_le_mul_of_nonneg_left hWbounds.1 (Real.sqrt_nonneg D)
    nlinarith only [h0bounds.2, hlower_sqrt, hh]
  · have hh := mul_le_mul_of_nonneg_left h0bounds.1 (Real.sqrt_nonneg B)
    nlinarith only [hWbounds.2, hupper_sqrt, hh]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Sobolev.CompactWeightedL2Transport
section






noncomputable section

namespace DedekindZetaZeroFree.KPCompactInteriorH1

open MeasureTheory TopologicalSpace Filter
open scoped ContDiff ENNReal Topology

private lemma transport_restrict_density {n : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (w : E n → ℝ) :
    (KPChartL2.weightedMeasure n (Ω : Set (E n)) w).restrict C =
      (volume.restrict C).withDensity (fun x => ENNReal.ofReal (w x)) := by
  rw [KPChartL2.weightedMeasure, restrict_withDensity hC.measurableSet,
    Measure.restrict_restrict_of_subset hCΩ]

private lemma transport_support_norm {n r : ℕ} (C : Set (E n))
    (hC : MeasurableSet C) (μ : Measure (E n)) (f : E n → V r)
    (hsupp : ∀ᵐ x ∂μ, x ∉ C → f x = 0) :
    eLpNorm f 2 (μ.restrict C) = eLpNorm f 2 μ := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hC.nullMeasurableSet]
  apply eLpNorm_congr_ae
  filter_upwards [hsupp] with x hx
  by_cases h : x ∈ C
  · simp [h]
  · simp [h, hx h]

private lemma transport_support_memLp {n r : ℕ} (C : Set (E n))
    (hC : MeasurableSet C) (μ : Measure (E n)) (f : E n → V r)
    (hsupp : ∀ᵐ x ∂μ, x ∉ C → f x = 0) (hf : MemLp f 2 (μ.restrict C)) :
    MemLp f 2 μ := by
  have heq : C.indicator f =ᵐ[μ] f := by
    filter_upwards [hsupp] with x hx
    by_cases h : x ∈ C
    · simp [h]
    · simp [h, hx h]
  exact ((memLp_indicator_iff_restrict hC.nullMeasurableSet).mpr hf).ae_eq heq

private lemma transport_weighted_support {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (w : E n → ℝ) (f : E n → V r)
    (hsupp : ∀ᵐ x ∂volume, x ∉ C → f x = 0) :
    ∀ᵐ x ∂KPChartL2.weightedMeasure n (Ω : Set (E n)) w, x ∉ C → f x = 0 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae hsupp)

private lemma transport_sqrt_factor (b : ℝ) (hb : 0 ≤ b) :
    (ENNReal.ofReal b) ^ ((2 : ENNReal).toReal⁻¹) = ENNReal.ofReal (Real.sqrt b) := by
  norm_num
  rw [ENNReal.ofReal_rpow_of_nonneg hb (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [Real.sqrt_eq_rpow]

private lemma transport_norm_bridge {n r : ℕ} (μ : Measure (E n))
    (f : E n → V r) (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (l2Norm μ f hf) := by
  have hint : Integrable (fun x => ‖f x‖ ^ (2 : ℕ)) μ :=
    hf.integrable_norm_pow (by norm_num)
  have hnn : 0 ≤ᵐ[μ] fun x => ‖f x‖ ^ (2 : ℕ) :=
    Filter.Eventually.of_forall fun x => by positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  have heq : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [l2Norm, Real.sqrt_eq_rpow]

private lemma transport_real_bound {n r : ℕ} (μ ν : Measure (E n))
    (f : E n → V r) (hμ : MemLp f 2 μ) (hν : MemLp f 2 ν)
    (b : ℝ) (hb : 0 ≤ b)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal b * eLpNorm f 2 ν) :
    l2Norm μ f hμ ≤ b * l2Norm ν f hν := by
  rw [transport_norm_bridge μ f hμ, transport_norm_bridge ν f hν,
    ← ENNReal.ofReal_mul hb] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by unfold l2Norm; positivity)).mp h

theorem compact_weighted_l2_upper {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (w : E n → ℝ) (Cw : ℝ) (hCw : 0 < Cw)
    (hbound : ∀ x ∈ C, w x ≤ Cw)
    (f : E n → V r) (hsupp : ∀ᵐ x ∂volume, x ∉ C → f x = 0)
    (hf : MemLp f 2 volume) :
    ∃ hfW : MemLp f 2 (KPChartL2.weightedMeasure n (Ω : Set (E n)) w),
      eLpNorm f 2 (KPChartL2.weightedMeasure n (Ω : Set (E n)) w) ≤
        ENNReal.ofReal (Real.sqrt Cw) * eLpNorm f 2 volume ∧
      l2Norm (KPChartL2.weightedMeasure n (Ω : Set (E n)) w) f hfW ≤
        Real.sqrt Cw * l2Norm volume f hf := by
  let μ := KPChartL2.weightedMeasure n (Ω : Set (E n)) w
  have hmeasure : μ.restrict C ≤ ENNReal.ofReal Cw • volume.restrict C := by
    rw [transport_restrict_density Ω C hC hCΩ w, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hbound x hx)
  have hsW := transport_weighted_support Ω C w f hsupp
  have hfW := transport_support_memLp C hC.measurableSet μ f hsW
    ((hf.restrict C).of_measure_le_smul ENNReal.ofReal_ne_top hmeasure)
  have hnorm : eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt Cw) * eLpNorm f 2 volume := by
    rw [← transport_support_norm C hC.measurableSet μ f hsW,
      ← transport_support_norm C hC.measurableSet volume f hsupp]
    simpa only [one_div, ENNReal.toReal_inv, smul_eq_mul,
      transport_sqrt_factor Cw hCw.le] using
      (eLpNorm_le_of_measure_le_smul (p := 2) (f := f) hmeasure)
  exact ⟨hfW, hnorm, transport_real_bound μ volume f hfW hf _
    (Real.sqrt_nonneg _) hnorm⟩

theorem compact_weighted_l2_lower {n r : ℕ} (Ω : Opens (E n))
    (C : Set (E n)) (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set (E n)))
    (w : E n → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set (E n)))
    (cw : ℝ) (hcw : 0 < cw) (hbound : ∀ x ∈ C, cw ≤ w x)
    (f : E n → V r) (hsupp : ∀ᵐ x ∂volume, x ∉ C → f x = 0)
    (hfW : MemLp f 2 (KPChartL2.weightedMeasure n (Ω : Set (E n)) w)) :
    ∃ hf : MemLp f 2 volume,
      eLpNorm f 2 volume ≤ ENNReal.ofReal ((Real.sqrt cw)⁻¹) *
        eLpNorm f 2 (KPChartL2.weightedMeasure n (Ω : Set (E n)) w) ∧
      l2Norm volume f hf ≤ (Real.sqrt cw)⁻¹ *
        l2Norm (KPChartL2.weightedMeasure n (Ω : Set (E n)) w) f hfW := by
  let μ := KPChartL2.weightedMeasure n (Ω : Set (E n)) w
  have hd : AEMeasurable (fun x => ENNReal.ofReal (w x)) (volume.restrict C) :=
    ((hw.continuousOn.mono hCΩ).aemeasurable hC.measurableSet).ennreal_ofReal
  have hn : ∀ᵐ x ∂volume.restrict C, ENNReal.ofReal (w x) ≠ 0 := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hcw.trans_le (hbound x hx)))
  have hi := withDensity_inv_same₀ hd hn
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  have hmeasure : volume.restrict C ≤ (ENNReal.ofReal cw)⁻¹ • μ.restrict C := by
    rw [transport_restrict_density Ω C hC hCΩ w]
    calc
      volume.restrict C = ((volume.restrict C).withDensity
          (fun x => ENNReal.ofReal (w x))).withDensity
          (fun x => (ENNReal.ofReal (w x))⁻¹) := hi.symm
      _ ≤ ((volume.restrict C).withDensity (fun x => ENNReal.ofReal (w x))).withDensity
          (fun _ => (ENNReal.ofReal cw)⁻¹) := by
        apply withDensity_mono
        apply (withDensity_absolutelyContinuous _ _).ae_le
        filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
        exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hbound x hx))
      _ = _ := withDensity_const _
  have hf := transport_support_memLp C hC.measurableSet volume f hsupp
    ((hfW.restrict C).of_measure_le_smul
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hcw))) hmeasure)
  have hsW := transport_weighted_support Ω C w f hsupp
  have hfactor : ((ENNReal.ofReal cw)⁻¹) ^ ((2 : ENNReal).toReal⁻¹) =
      ENNReal.ofReal ((Real.sqrt cw)⁻¹) := by
    rw [ENNReal.inv_rpow, transport_sqrt_factor cw hcw.le,
      ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.mpr hcw)]
  have hnorm : eLpNorm f 2 volume ≤ ENNReal.ofReal ((Real.sqrt cw)⁻¹) * eLpNorm f 2 μ := by
    rw [← transport_support_norm C hC.measurableSet volume f hsupp,
      ← transport_support_norm C hC.measurableSet μ f hsW]
    simpa only [one_div, ENNReal.toReal_inv, smul_eq_mul, hfactor] using
      (eLpNorm_le_of_measure_le_smul (p := 2) (f := f) hmeasure)
  exact ⟨hf, hnorm, transport_real_bound volume μ f hf hfW _ (by positivity) hnorm⟩

end DedekindZetaZeroFree.KPCompactInteriorH1

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Sobolev.WeightedIntegralAction
section






noncomputable section
namespace DedekindZetaZeroFree.KPCompactInteriorH1
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology

private lemma weight_integral {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (g : E n → ℝ) :
    (∫ x, g x ∂KPChartL2.weightedMeasure n D.chart D.weight) =
      ∫ x in D.chart, D.weight x * g x := by
  rw [KPChartL2.weightedMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (D.smooth_weight.continuousOn.aemeasurable D.open_chart.measurableSet).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.open_chart.measurableSet] with x hx
  simp [ENNReal.toReal_ofReal (D.positive_weight x hx).le, smul_eq_mul]

private lemma weight_integrable {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (g : E n → ℝ)
    (hg : Integrable (fun x => D.weight x * g x) (volume.restrict D.chart)) :
    Integrable g (KPChartL2.weightedMeasure n D.chart D.weight) := by
  rw [KPChartL2.weightedMeasure, integrable_withDensity_iff_integrable_smul₀'
    (D.smooth_weight.continuousOn.aemeasurable D.open_chart.measurableSet).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply hg.congr
  filter_upwards [ae_restrict_mem D.open_chart.measurableSet] with x hx
  simp [ENNReal.toReal_ofReal (D.positive_weight x hx).le, smul_eq_mul]

theorem integral_action_le_compact_weight {n r : ℕ} {Γ : Type*} [Group Γ]
    (D : KPChartL2.Data n r Γ) (C : Set (E n)) (hC : IsCompact C)
    (hCchart : C ⊆ D.chart) :
    ∃ L : ℝ, 0 < L ∧ ∀ (γ : Γ) (f : E n → ℝ), Continuous f →
      (∀ x, 0 ≤ f x) → Function.support f ⊆ C →
      (∫ x in C, f (D.act γ x)) ≤ L * (∫ x, f x) := by
  have hwC := D.smooth_weight.continuousOn.mono hCchart
  obtain ⟨cw, hcw, hlow⟩ := hC.exists_forall_le' hwC
    (fun x hx => D.positive_weight x (hCchart hx))
  obtain ⟨b, hb⟩ := hC.bddAbove_image hwC
  let Cw := max b 1
  have hCw : 0 < Cw := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hupp : ∀ x ∈ C, D.weight x ≤ Cw := fun x hx =>
    (hb (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  refine ⟨Cw / cw, div_pos hCw hcw, ?_⟩
  intro γ f hf hnn hsupp
  have hzero : ∀ x ∉ C, f x = 0 := by
    intro x hx
    by_contra hn
    exact hx (hsupp hn)
  have hfC : Integrable f (volume.restrict C) := hf.continuousOn.integrableOn_compact hC
  have hwfC : Integrable (fun x => D.weight x * f x) (volume.restrict C) :=
    (hwC.mul hf.continuousOn).integrableOn_compact hC
  have hwf : Integrable (fun x => D.weight x * f x) (volume.restrict D.chart) := by
    have hi := (integrable_indicator_iff hC.measurableSet).mpr hwfC
    have heq : C.indicator (fun x => D.weight x * f x) =
        (fun x => D.weight x * f x) := by
      ext x
      by_cases hx : x ∈ C
      · simp [hx]
      · simp [hx, hzero x hx]
    rw [heq] at hi
    exact hi.restrict
  have hfw := weight_integrable D f hwf
  have hcompw := (D.invariant_measure γ).integrable_comp_of_integrable hfw
  have hcompC : Integrable (fun x => f (D.act γ x)) (volume.restrict C) :=
    ((hf.comp_continuousOn ((D.smooth_action γ).continuousOn.mono hCchart))).integrableOn_compact hC
  have hwcompC : Integrable (fun x => D.weight x * f (D.act γ x)) (volume.restrict C) :=
    (hwC.mul (hf.comp_continuousOn ((D.smooth_action γ).continuousOn.mono hCchart))).integrableOn_compact hC
  have hlowint : cw * (∫ x in C, f (D.act γ x)) ≤
      ∫ x in C, D.weight x * f (D.act γ x) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hcompC.const_mul cw) hwcompC
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right (hlow x hx) (hnn _)
  have hmiddle : (∫ x in C, D.weight x * f (D.act γ x)) ≤
      ∫ x, f x ∂KPChartL2.weightedMeasure n D.chart D.weight := by
    have heq : (KPChartL2.weightedMeasure n D.chart D.weight).restrict C =
        (volume.restrict C).withDensity (fun x => ENNReal.ofReal (D.weight x)) := by
      rw [KPChartL2.weightedMeasure, restrict_withDensity hC.measurableSet,
        Measure.restrict_restrict_of_subset hCchart]
    have hwint : (∫ x, f (D.act γ x) ∂(KPChartL2.weightedMeasure n D.chart D.weight).restrict C) =
        ∫ x in C, D.weight x * f (D.act γ x) := by
      rw [heq, integral_withDensity_eq_integral_toReal_smul₀
        (hwC.aemeasurable hC.measurableSet).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      · apply integral_congr_ae
        filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
        simp [ENNReal.toReal_ofReal (D.positive_weight x (hCchart hx)).le, smul_eq_mul]
    rw [← hwint]
    calc
      _ ≤ ∫ x, f (D.act γ x) ∂KPChartL2.weightedMeasure n D.chart D.weight :=
        integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun x => hnn _) hcompw
      _ = _ := by
        have hm := integral_map (D.invariant_measure γ).measurable.aemeasurable
          (show AEStronglyMeasurable f (Measure.map (D.act γ)
            (KPChartL2.weightedMeasure n D.chart D.weight)) by
            rw [(D.invariant_measure γ).map_eq]; exact hfw.aestronglyMeasurable)
        simpa only [(D.invariant_measure γ).map_eq] using hm.symm
  have huppint : (∫ x, f x ∂KPChartL2.weightedMeasure n D.chart D.weight) ≤
      Cw * (∫ x, f x) := by
    rw [weight_integral D f]
    have heq : (∫ x in D.chart, D.weight x * f x) = ∫ x in C, D.weight x * f x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hzero x (fun h => hx (hCchart h)), mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, mul_zero])]
    rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_const_mul]
    apply integral_mono_ae hwfC (hfC.const_mul Cw)
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right (hupp x hx) (hnn x)
  have hh := hlowint.trans (hmiddle.trans huppint)
  have hfinal := (le_div_iff₀ hcw).mpr (show
    (∫ x in C, f (D.act γ x)) * cw ≤ Cw * (∫ x, f x) by
    simpa only [mul_comm] using hh)
  simpa only [div_mul_eq_mul_div] using hfinal

end DedekindZetaZeroFree.KPCompactInteriorH1

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Sobolev.Mollification.L2Convergence
section







noncomputable section

namespace DedekindZetaZeroFree.KPCompactInteriorH1

open MeasureTheory Filter Topology
open scoped Convolution

section Helpers

 def translateL2V {n r : ℕ}
    (f : Lp (V r) 2 (volume : Measure (E n))) (t : E n) :
    Lp (V r) 2 (volume : Measure (E n)) :=
  Lp.compMeasurePreserving (fun x => x - t) (measurePreserving_sub_right volume t) f

private theorem translateL2V_continuous {n r : ℕ}
    (f : Lp (V r) 2 (volume : Measure (E n))) : Continuous (translateL2V f) := by
  let g : E n → C(E n, E n) := fun t => ⟨fun x => x - t, by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : E n × E n => p.2 - p.1)
    fun_prop
  exact continuous_const.compMeasurePreservingLp hg
    (fun t => measurePreserving_sub_right volume t) (by norm_num)

private theorem translateL2V_zero {n r : ℕ}
    (f : Lp (V r) 2 (volume : Measure (E n))) : translateL2V f 0 = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume (0 : E n))]
    with x hx
  simpa [translateL2V] using hx

private theorem averaged_translateL2V_integrable {n r : ℕ}
    (f : Lp (V r) 2 (volume : Measure (E n))) (φ : ContDiffBump (0 : E n)) :
    Integrable (fun t => φ.normed volume t • translateL2V f t) volume := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (φ.contDiff_normed (n := (⊤ : ℕ∞))).continuous.smul (translateL2V_continuous f)
  · exact φ.hasCompactSupport_normed.smul_right

private theorem averaged_translateL2V_tendsto {n r : ℕ}
    (f : Lp (V r) 2 (volume : Measure (E n)))
    (φ : ℕ → ContDiffBump (0 : E n))
    (hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ t, (φ m).normed volume t • translateL2V f t) atTop (𝓝 f) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure (E n))) hφ
    ((translateL2V_continuous f).comp continuous_neg) (0 : E n)
  simpa [convolution_def, ContinuousLinearMap.lsmul_apply, translateL2V_zero] using h

private theorem averaged_translateL2V_ae {n r : ℕ} (F : E n → V r)
    (hF : MemLp F 2 volume) (hF1 : Integrable F volume)
    (φ : ContDiffBump (0 : E n)) :
    (∫ t, φ.normed volume t • translateL2V (hF.toLp F) t) =ᵐ[volume]
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) := by
  let f := hF.toLp F
  let a : Lp (V r) 2 (volume : Measure (E n)) :=
    ∫ t, φ.normed volume t • translateL2V f t
  let c := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have hc : Continuous c := φ.hasCompactSupport_normed.continuous_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (n := (⊤ : ℕ∞))).continuous
    hF1.locallyIntegrable
  apply ae_eq_of_integral_contDiff_smul_eq
    (Lp.memLp a |>.locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro q hq hqc
  have hqLp : MemLp q 2 (volume : Measure (E n)) :=
    hq.continuous.memLp_of_hasCompactSupport hqc
  let Q := hqLp.toLp q
  let L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V r →L[ℝ] V r).lpPairing
    (volume : Measure (E n)) 2 2
  have hpair (v : Lp (V r) 2 (volume : Measure (E n))) : L Q v = ∫ x, q x • v x := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hqLp.coeFn_toLp] with x hx
    simp [Q, hx]
  have hbase := (φ.integrable_normed (μ := (volume : Measure (E n)))).convolution_integrand
    (ContinuousLinearMap.lsmul ℝ ℝ) hF1
  obtain ⟨C, hC⟩ := (hqc.isCompact_range hq.continuous).isBounded.exists_norm_le
  have hC' (x : E n) : ‖q x‖ ≤ C := hC _ (Set.mem_range_self x)
  have htriple : Integrable (fun p : E n × E n =>
      q p.1 • (φ.normed volume p.2 • F (p.1 - p.2))) (volume.prod volume) := by
    exact hbase.bdd_smul C (hq.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall (fun p => hC' p.1))
  have ht (t : E n) : L Q (translateL2V f t) = ∫ x, q x • F (x - t) := by
    rw [hpair]
    apply integral_congr_ae
    have he := Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume t)
    have hf := (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae (hF.coeFn_toLp)
    filter_upwards [he, hf] with x hx hxg
    simp only [Function.comp_apply] at hx
    change q x • (Lp.compMeasurePreserving (fun x => x - t) _ f) x = _
    rw [hx]
    change q x • (hF.toLp F) (x - t) = _
    rw [hxg]
  rw [← hpair a]
  dsimp only [a]
  rw [← ContinuousLinearMap.integral_comp_comm (L Q) (averaged_translateL2V_integrable f φ)]
  simp_rw [map_smul, ht]
  simp_rw [← integral_smul]
  have hswap : Integrable (Function.uncurry fun t x =>
      φ.normed volume t • q x • F (x - t)) (volume.prod volume) := by
    have heq : (Function.uncurry fun t x => φ.normed volume t • q x • F (x - t))
        = fun p : E n × E n => q p.2 • (φ.normed volume p.1 • F (p.2 - p.1)) := by
      funext p
      exact smul_comm (φ.normed volume p.1) (q p.2) (F (p.2 - p.1))
    rw [heq]
    exact htriple.swap
  rw [integral_integral_swap hswap]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [c, convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => smul_comm _ _ _

private theorem integrable_of_memLp_two_of_support_subset_compact {n r : ℕ}
    {C : Set (E n)} (hC : IsCompact C) {F : E n → V r}
    (hF : MemLp F 2 volume) (hFC : ∀ x, x ∉ C → F x = 0) : Integrable F volume := by
  have hsupp : Function.support F ⊆ C := fun x hx => by
    by_contra h
    exact hx (hFC x h)
  haveI : IsFiniteMeasure (volume.restrict C) := by
    rw [isFiniteMeasure_restrict]; exact hC.measure_lt_top.ne
  have h2 : MemLp F 2 (volume.restrict C) := hF.mono_measure Measure.restrict_le_self
  have h1 : MemLp F 1 (volume.restrict C) := h2.mono_exponent (by norm_num)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
    (memLp_one_iff_integrable.mp h1)

private theorem l2Norm_eq_norm_toLp {n r : ℕ} {g : E n → V r} (hg : MemLp g 2 volume) :
    l2Norm volume g hg = ‖hg.toLp g‖ := by
  have h := lpNorm_eq_integral_norm_rpow_toReal (μ := (volume : Measure (E n))) (f := g)
    (p := 2) (by norm_num) (by norm_num) hg.aestronglyMeasurable
  have hsqrt : Real.sqrt (∫ x, ‖g x‖ ^ (2 : ℕ) ∂volume)
      = Real.sqrt (∫ x, ‖g x‖ ^ (2 : ℝ) ∂volume) := by
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change ‖g x‖ ^ (2 : ℕ) = ‖g x‖ ^ (2 : ℝ)
    simp only [Real.rpow_ofNat]
  rw [l2Norm, Lp.norm_toLp, toReal_eLpNorm, h]
  rw [show (2 : ENNReal).toReal = 2 by norm_num]
  rw [show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact hsqrt

private theorem l2Norm_congr {n r : ℕ} {g g' : E n → V r} (hg : MemLp g 2 volume)
    (hg' : MemLp g' 2 volume) (h : g =ᵐ[volume] g') :
    l2Norm volume g hg = l2Norm volume g' hg' := by
  rw [l2Norm, l2Norm]
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

end Helpers

def mollifyVector {n r : ℕ} (φ : ContDiffBump (0 : E n))
    (F : E n → V r) : E n → V r :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F

theorem mollification_memLp {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (C : Set (E n)) (hC : IsCompact C) (F : E n → V r)
    (hF : MemLp F 2 volume) (hFC : ∀ x, x ∉ C → F x = 0)
    (φ : ContDiffBump (0 : E n)) :
    MemLp (mollifyVector φ F) 2 volume := by
  have hF1 := integrable_of_memLp_two_of_support_subset_compact hC hF hFC
  have hae := averaged_translateL2V_ae F hF hF1 φ
  exact MemLp.ae_eq hae (Lp.memLp (∫ t, φ.normed volume t • translateL2V (hF.toLp F) t))

theorem mollification_l2_tendsto {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (C : Set (E n)) (hC : IsCompact C) (F : E n → V r)
    (hF : MemLp F 2 volume) (hFC : ∀ x, x ∉ C → F x = 0)
    (φ : ℕ → ContDiffBump (0 : E n))
    (hφ : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0)) :
    Tendsto (fun m => l2Norm volume (mollifyVector (φ m) F - F)
      ((mollification_memLp hn hr C hC F hF hFC (φ m)).sub hF))
      atTop (𝓝 0) := by
  have hF1 := integrable_of_memLp_two_of_support_subset_compact hC hF hFC
  have hlim : Tendsto (fun m =>
      ‖(∫ t, (φ m).normed volume t • translateL2V (hF.toLp F) t) - hF.toLp F‖)
      atTop (𝓝 0) := by
    have h : Tendsto (fun m =>
        (∫ t, (φ m).normed volume t • translateL2V (hF.toLp F) t) - hF.toLp F)
        atTop (𝓝 (hF.toLp F - hF.toLp F)) :=
      (averaged_translateL2V_tendsto (hF.toLp F) φ hφ).sub tendsto_const_nhds
    simpa using h.norm
  refine hlim.congr (fun m => ?_)
  have hae := averaged_translateL2V_ae F hF hF1 (φ m)
  have hae' : (mollifyVector (φ m) F - F) =ᵐ[volume]
      (⇑((∫ t, (φ m).normed volume t • translateL2V (hF.toLp F) t) - hF.toLp F)) := by
    filter_upwards [hae, Lp.coeFn_sub (∫ t, (φ m).normed volume t • translateL2V (hF.toLp F) t) (hF.toLp F),
      hF.coeFn_toLp] with x hx hsub hFc
    show mollifyVector (φ m) F x - F x =
      (⇑((∫ t, (φ m).normed volume t • translateL2V (hF.toLp F) t) - hF.toLp F)) x
    rw [hsub, Pi.sub_apply, hx, hFc]
    simp [mollifyVector]
  rw [l2Norm_congr ((mollification_memLp hn hr C hC F hF hFC (φ m)).sub hF)
      (Lp.memLp ((∫ t, (φ m).normed volume t • translateL2V (hF.toLp F) t) - hF.toLp F)) hae']
  rw [l2Norm_eq_norm_toLp, Lp.toLp_coeFn]

end DedekindZetaZeroFree.KPCompactInteriorH1

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.OperatorTheory.Resolvents.ShiftedPencilHolomorphy
section






namespace DedekindZetaZeroFree.KPResolventPencil

noncomputable section

def GenuineInverse {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : H →ₗ.[ℂ] H) (z : ℂ) (R : H →L[ℂ] H) : Prop :=
  ∃ hR : ∀ x : H, R x ∈ D.domain,
    (∀ x : H, D ⟨R x, hR x⟩ - z • R x = x) ∧
    (∀ y : D.domain, R (D y - z • (y : H)) = (y : H))

def shiftedPencil {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  1 - (z + 1) • B

def resolventSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ∃ R : H →L[ℂ] H, GenuineInverse D z R}

def shiftedResolvent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  B * Ring.inverse (shiftedPencil B z)

section Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma base_left (D : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (hB : GenuineInverse D (-1) B) :
    ∃ h : ∀ x : H, B x ∈ D.domain,
      (∀ x, D ⟨B x, h x⟩ = x - B x) ∧
      (∀ y : D.domain, B (D y + (y : H)) = (y : H)) := by
  rcases hB with ⟨h, h1, h2⟩
  refine ⟨h, ?_, ?_⟩
  · intro x
    have hx := h1 x
    simp only [neg_smul, one_smul, sub_neg_eq_add] at hx
    exact eq_sub_of_add_eq hx
  · simpa only [neg_smul, one_smul, sub_neg_eq_add] using h2

private lemma genuine_formula (D : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (hB : GenuineInverse D (-1) B) (z : ℂ)
    (hz : IsUnit (shiftedPencil B z)) :
    GenuineInverse D z (shiftedResolvent B z) := by
  rcases base_left D B hB with ⟨h, h1, h2⟩
  let A := shiftedPencil B z
  let C := Ring.inverse A
  have hAC : A * C = 1 := Ring.mul_inverse_cancel A hz
  have hCA : C * A = 1 := Ring.inverse_mul_cancel A hz
  have hAB : A * B = B * A := by
    dsimp [A, shiftedPencil]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hCB : C * B = B * C := by
    calc
      C * B = C * B * (A * C) := by rw [hAC, mul_one]
      _ = C * (B * A) * C := by simp only [mul_assoc]
      _ = C * (A * B) * C := by rw [hAB]
      _ = B * C := by rw [← mul_assoc, hCA, one_mul]
  change GenuineInverse D z (B * C)
  refine ⟨fun x => h (C x), ?_, ?_⟩
  · intro x
    change D ⟨B (C x), h (C x)⟩ - z • B (C x) = x
    rw [h1]
    have he := DFunLike.congr_fun hAC x
    simp only [mul_apply_eq_comp, one_apply_eq_self,
      A, shiftedPencil, sub_apply, smul_apply] at he
    calc
      C x - B (C x) - z • B (C x) = C x - (z + 1) • B (C x) := by module
      _ = x := he
  · intro y
    have he : B (D y - z • (y : H)) = A (y : H) := by
      have hb := h2 y
      simp only [map_add] at hb
      have hd : B (D y) = (y : H) - B (y : H) := eq_sub_of_add_eq hb
      simp only [map_sub, map_smul, A, shiftedPencil, sub_apply,
        one_apply_eq_self, smul_apply]
      rw [hd]
      first | module
    rw [hCB.symm]
    simp only [mul_apply_eq_comp]
    rw [he]
    exact DFunLike.congr_fun hCA (y : H)

private lemma genuine_unit (D : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (hB : GenuineInverse D (-1) B) (z : ℂ) (R : H →L[ℂ] H)
    (hR : GenuineInverse D z R) : IsUnit (shiftedPencil B z) := by
  rcases base_left D B hB with ⟨h, h1, h2⟩
  rcases hR with ⟨hr, hr1, hr2⟩
  have hAR : shiftedPencil B z * R = B := by
    ext x
    have hb := h2 ⟨R x, hr x⟩
    have hd : D ⟨R x, hr x⟩ = x + z • R x := eq_add_of_sub_eq (hr1 x)
    rw [hd] at hb
    simp only [map_add, map_smul] at hb
    simp only [mul_apply_eq_comp, shiftedPencil, sub_apply,
      one_apply_eq_self, smul_apply]
    calc
      R x - (z + 1) • B (R x) = R x - (z • B (R x) + B (R x)) := by module
      _ = B x := by rw [sub_eq_iff_eq_add]; simpa only [add_assoc] using hb.symm
  have hRA : R * shiftedPencil B z = B := by
    ext x
    have hrb := hr2 ⟨B x, h x⟩
    rw [h1] at hrb
    simp only [mul_apply_eq_comp, shiftedPencil, sub_apply,
      one_apply_eq_self, smul_apply]
    have he : x - (z + 1) • B x = x - B x - z • B x := by module
    rw [he]
    exact hrb
  apply isUnit_iff_exists.mpr
  refine ⟨1 + (z + 1) • R, ?_, ?_⟩
  · rw [mul_add, mul_one, mul_smul_comm, hAR]
    simp [shiftedPencil]
  · rw [add_mul, one_mul, smul_mul_assoc, hRA]
    simp [shiftedPencil]

private lemma genuine_unique (D : H →ₗ.[ℂ] H) (z : ℂ)
    (R S : H →L[ℂ] H) (hR : GenuineInverse D z R) (hS : GenuineInverse D z S) :
    R = S := by
  rcases hR with ⟨hr, hr1, hr2⟩
  rcases hS with ⟨hs, hs1, hs2⟩
  ext x
  have he := hr2 ⟨S x, hs x⟩
  rw [hs1] at he
  exact he

end Algebra

theorem isUnit_shiftedPencil_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (hDense : Dense (D.domain : Set H))
    (B : H →L[ℂ] H) (hB : GenuineInverse D (-1) B) (z : ℂ) :
    IsUnit (shiftedPencil B z) ↔ z ∈ resolventSet D := by
  constructor
  · intro hz
    exact ⟨shiftedResolvent B z, genuine_formula D B hB z hz⟩
  · rintro ⟨R, hR⟩
    exact genuine_unit D B hB z R hR

theorem shiftedResolvent_genuine_unique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (hDense : Dense (D.domain : Set H))
    (B : H →L[ℂ] H) (hB : GenuineInverse D (-1) B)
    (z : ℂ) (hz : IsUnit (shiftedPencil B z)) :
    GenuineInverse D z (shiftedResolvent B z) ∧
      ∀ R : H →L[ℂ] H, GenuineInverse D z R → R = shiftedResolvent B z := by
  have hg := genuine_formula D B hB z hz
  exact ⟨hg, fun R hR => genuine_unique D z R (shiftedResolvent B z) hR hg⟩

@[simp] theorem shiftedPencil_neg_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) : shiftedPencil B (-1) = 1 := by
  simp [shiftedPencil]

@[simp] theorem shiftedResolvent_neg_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H →L[ℂ] H) : shiftedResolvent B (-1) = B := by
  simp [shiftedResolvent]

theorem analyticOnNhd_shiftedResolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (hDense : Dense (D.domain : Set H))
    (B : H →L[ℂ] H) (hB : GenuineInverse D (-1) B) :
    AnalyticOnNhd ℂ (shiftedResolvent B) (resolventSet D) := by
  intro z hz
  have hA : AnalyticAt ℂ (shiftedPencil B) z := by
    unfold shiftedPencil
    exact analyticAt_const.sub ((analyticAt_id.add analyticAt_const).smul analyticAt_const)
  have hi : AnalyticAt ℂ Ring.inverse (shiftedPencil B z) :=
    analyticOnNhd_inverse (𝕜 := ℂ) (shiftedPencil B z)
      ((isUnit_shiftedPencil_iff D hDense B hB z).mpr hz)
  exact analyticAt_const.mul (hi.comp hA)

end
end DedekindZetaZeroFree.KPResolventPencil

end
