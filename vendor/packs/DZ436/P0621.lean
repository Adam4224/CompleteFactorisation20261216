-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0526
public import DZ436.P0523
public import DZ436.P0460
public import DZ436.P0575
public import DZ436.P0318
public import DZ436.P0530
public import DZ436.P0567
public import DZ436.P0535
public import DZ436.P0519
public import DZ436.P0323
public import DZ436.P0344
public import DZ436.P0534
public import DZ436.P0327
public import DZ436.P0338
public import DZ436.P0300

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.ArchimedeanRootCovariance
section







noncomputable section
open scoped NumberField Classical NNReal
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPLiteralScalarHCLocalCovariance
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralChamber
open KPLiteralScalarHCCompactOrbit KPLiteralScalarHCSliceCharts
open KPCplxCharacterHaar
open KPGlobalTorusBorelTwistCompatibility
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming complexSectionHom → complexSectionHom

variable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
variable (C : ModelData F ζ hζ) (f : Flat F ζ hζ K)

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry renaming arch_center → arch_center

theorem productModel_arch_character (z : KPGlobalTorusFunctionData.TorusArch F) :
    ∃ t : (productModel F ζ hζ C).H,
      t.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z ∧
      (productModel F ζ hζ C).character t =
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ t.val) := by
  obtain ⟨c, hc, hχ⟩ := arch_center F ζ hζ z
  let t : (productModel F ζ hζ C).H :=
    ⟨c.val, KPGlobalProductPolarizationCharacter.center_le_B F ζ hζ C c.property⟩
  refine ⟨t, hc, ?_⟩
  change KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ C C.adjustment t = _
  rw [KPGlobalProductPolarizationCharacter.lambdaB_extends_center F ζ hζ C C.adjustment t c rfl]
  exact hχ

open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion

end DedekindZetaZeroFree.KPLiteralScalarHCLocalCovariance

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.FiniteGroupInsertionAndTorusLifts
section






noncomputable section
open scoped NumberField Classical NNReal
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option warn.classDefReducibility false
namespace DedekindZetaZeroFree.KPLiteralScalarHCFiniteInsertion
open KPLiteralRaw KPAdelicCoverRestrictedProduct
open KPLiteralScalarHCCompactOrbit
open KPLiteralScalarHCSliceCharts
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] pglLocalTopology localTopology

def finiteGroupInsertion (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    KPLocalExceptionalConstruction.ActualCover F ζ hζ q →* KPLiteralRaw.G F ζ hζ :=
  (local_pgl_injection F ζ hζ (Sum.inr q)).choose

theorem finiteGroupInsertion_raw (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) :
    finiteGroupInsertion F ζ hζ q (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) a) =
      scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q) a) :=
  (local_pgl_injection F ζ hζ (Sum.inr q)).choose_spec.2.2 a

theorem finiteGroupInsertion_continuous (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Continuous (finiteGroupInsertion F ζ hζ q) :=
  (local_pgl_injection F ζ hζ (Sum.inr q)).choose_spec.2.1

theorem finiteGroupInsertion_mem (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) :
    finiteGroupInsertion F ζ hζ q a ∈ KPGlobalTorusFunctionData.finitePart F ζ hζ := by
  induction a using QuotientGroup.induction_on with
  | H a =>
    change finiteGroupInsertion F ζ hζ q
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) a) ∈ _
    rw [finiteGroupInsertion_raw]
    refine ⟨localToRestricted F ζ hζ (Sum.inr q) a, ?_, rfl⟩
    apply Subgroup.mem_iInf.mpr
    intro w
    change localToRestricted F ζ hζ (Sum.inr q) a (Sum.inl w) = 1
    simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply]

def finiteInsertion (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    KPLocalExceptionalConstruction.ActualCover F ζ hζ q →*
      KPGlobalTorusFunctionData.finitePart F ζ hζ :=
  (finiteGroupInsertion F ζ hζ q).codRestrict _ (finiteGroupInsertion_mem F ζ hζ q)

theorem finiteInsertion_value (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) :
    (finiteInsertion F ζ hζ q a).val = finiteGroupInsertion F ζ hζ q a := rfl

theorem finiteInsertion_continuous (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Continuous (finiteInsertion F ζ hζ q) :=
  (finiteGroupInsertion_continuous F ζ hζ q).subtype_mk _

def insertionLevel (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    OpenSubgroup (KPLocalExceptionalConstruction.ActualCover F ζ hζ q) :=
  J.toOpenSubgroup.comap (finiteInsertion F ζ hζ q) (finiteInsertion_continuous F ζ hζ q)

variable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
variable (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K)

section PolarizedTorusLift
open KPGlobalProductPolarizationCharacter
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)

open _root_.DedekindZetaZeroFree.KPGlobalProductPolarizationCharacter renaming localRatioValue_eq → localRatioValue_eq
open _root_.DedekindZetaZeroFree.ProductPolarization renaming baseEval → baseEval
open _root_.DedekindZetaZeroFree.ProductPolarization renaming eval_diagonal → eval_diagonal
open _root_.DedekindZetaZeroFree.ProductPolarization renaming diagonal_formula → diagonal_formula

private theorem raw_diagonal (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (r : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (hr : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) r ∈ localTorus F ζ hζ (Sum.inr q)) :
    r.g 1 0 = 0 ∧ r.g 0 1 = 0 := by
  obtain ⟨y, hy⟩ := hr
  change KPPGLLocalCover.baseQuotient F (Sum.inr q) (diagonalHom F (Sum.inr q) y) =
    KPPGLLocalCover.baseQuotient F (Sum.inr q) r.g at hy
  simp only [KPPGLLocalCover.baseQuotient] at hy
  rw [QuotientGroup.mk'_eq_mk'] at hy
  obtain ⟨z, ⟨w, rfl⟩, hz⟩ := hy
  rw [← hz]
  constructor <;> simp [diagonalHom, KubotaRankTwo.d, KPScalarSplitCentral.scalarMatrix,
    Matrix.mul_apply, Fin.sum_univ_two]

private theorem global_raw_ratio
    (e : KPGlobalTorusFunctionData.E F ζ hζ)
    (r : RestrictedCover F ζ hζ)
    (he : e.val = scalarQuotient F ζ hζ (amalgamation F ζ hζ r))
    (v : KPHilbert.Place F)
    (t : localTorus F ζ hζ v)
    (ht : t.val = KPPGLLocalCover.coverQuotient F ζ hζ v (r v)) :
    localRatio F ζ hζ v t = KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ e) := by
  have hproj : pglProjection F ζ hζ e.val =
      KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.p F ζ hζ e) :=
    (diagonal_formula F ⟨_, e.property⟩).symm
  have h := congrArg (baseEval F v) hproj
  rw [he, eval_diagonal] at h
  change KPPGLLocalCover.baseQuotient F v
      (matrixEval F v (restrictedProjection F ζ hζ r)) = _ at h
  rw [restrictedProjection_eval] at h
  symm
  apply localRatioValue_eq F ζ hζ v
  rw [ht]
  exact h.symm

private theorem polarized_torus_geometry
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : (C₀.polarization q).L.comap (C₀.canonical q).heisenberg.π) :
    ∃ (b : B F ζ hζ P.localData) (x : rawB F ζ hζ P.localData),
      b.val.val = (finiteInsertion F ζ hζ q a.val.val).val ∧
      (∀ v : KPHilbert.Place F, v ≠ Sum.inr q → x.val v = 1) ∧
      scalarQuotient F ζ hζ (amalgamation F ζ hζ x.val) = b.val.val ∧
      a.val.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (x.val (Sum.inr q)) := by
  obtain ⟨r, hr⟩ := QuotientGroup.mk'_surjective (KPPGLLocalCover.splitScalarSubgroup F ζ hζ (Sum.inr q)) a.val.val
  change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) r = a.val.val at hr
  have hmatch : a.val.val ∈ (localPreimage F ζ hζ (Sum.inr q)
      (P.localData.localData (Sum.inr q)).L).map (localTorus F ζ hζ (Sum.inr q)).subtype := by
    rw [← C₀.subgroup_matches q]
    exact Subgroup.mem_map.mpr ⟨a.val, a.property, rfl⟩
  obtain ⟨t, ht, hta⟩ := Subgroup.mem_map.mp hmatch
  have hdr : r.g 1 0 = 0 ∧ r.g 0 1 = 0 := raw_diagonal F ζ hζ q r (hr ▸ hta ▸ t.property)
  let R := localToRestricted F ζ hζ (Sum.inr q) r
  have hs : ∀ v : KPHilbert.Place F, v ≠ Sum.inr q → R v = 1 := by
    intro v hv
    simp [R, localToRestricted, RestrictedProduct.coe_mulSingle_apply, hv]
  have hq : R (Sum.inr q) = r := by
    simp [R, localToRestricted, RestrictedProduct.coe_mulSingle_apply]
  have hd : (restrictedProjection F ζ hζ R) 1 0 = 0 ∧ (restrictedProjection F ζ hζ R) 0 1 = 0 := by
    constructor
    all_goals
      apply Prod.ext
      · funext w
        change (R (Sum.inl w)).g _ _ = 0
        rw [hs (Sum.inl w) (by simp)]
        simp
      · apply RestrictedProduct.ext
        intro p
        change (R (Sum.inr p)).g _ _ = 0
        by_cases hp : p = q
        · subst p
          rw [hq]
          first | exact hdr.1 | exact hdr.2
        · rw [hs (Sum.inr p) (by simpa using hp)]
          simp
  let e : KPGlobalTorusFunctionData.E F ζ hζ :=
    ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ R), restrictedProjection F ζ hζ R, rfl, hd⟩
  have heb : e ∈ B F ζ hζ P.localData := by
    change ∀ v, KPGlobalCubicIdelePairing.localClass F v
      (KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ e)) ∈ (P.localData.localData v).L
    intro v
    by_cases hv : v = Sum.inr q
    · subst v
      rw [← global_raw_ratio F ζ hζ e R rfl _ t (hta.trans (hr.symm.trans (congrArg _ hq.symm)))]
      exact ht
    · rw [← global_raw_ratio F ζ hζ e R rfl v 1 (by rw [hs v hv, map_one]; rfl)]
      simp only [map_one]
      exact Subgroup.one_mem _
  let b : B F ζ hζ P.localData := ⟨e, heb⟩
  let x : rawB F ζ hζ P.localData := ⟨R, Subgroup.mem_map.mpr ⟨e, heb, rfl⟩⟩
  refine ⟨b, x, ?_, hs, rfl, ?_⟩
  · change scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q) r) = finiteGroupInsertion F ζ hζ q a.val.val
    rw [← hr, finiteGroupInsertion_raw]
  · change a.val.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (R (Sum.inr q))
    rw [hq, hr]

open _root_.DedekindZetaZeroFree.KPGlobalTorusFiniteStages renaming rawLocalScalarData → rawLocalScalarData
open _root_.DedekindZetaZeroFree.ProductPolarization renaming normalizedLocalAbs_norm → normalizedLocalAbs_norm

private theorem polarized_torus_deltaHalf
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : (C₀.polarization q).L.comap (C₀.canonical q).heisenberg.π)
    (b : B F ζ hζ P.localData) (x : rawB F ζ hζ P.localData)
    (hs : ∀ v : KPHilbert.Place F, v ≠ Sum.inr q → x.val v = 1)
    (hx : scalarQuotient F ζ hζ (amalgamation F ζ hζ x.val) = b.val.val)
    (ha : a.val.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (x.val (Sum.inr q))) :
    KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val =
      KPLocalPrincipalSeries.deltaHalf (C₀.canonical q).borel ((C₀.canonical q).borel.torus a.val) := by
  let t : localTorus F ζ hζ (Sum.inr q) := ⟨a.val.val, by
    rw [← KPGlobalTorusFiniteStages.actual_local_torus_eq F ζ hζ q]
    exact a.val.property⟩
  have hratio := global_raw_ratio F ζ hζ b.val x.val hx.symm (Sum.inr q) t ha
  have hnorm := KPGlobalTorusTensorFibers.raw_local_coordinate_norm_matches
    F ζ hζ P.localData P.adjustment (rawLocalScalarData F ζ hζ P C₀) q a.val t rfl
  letI := primitive12_totallyComplex F ζ hζ
  have hp := KPGlobalCenterRationalCharacterExtension.CubeDiagonalProduct.idele_localAbs_finprod
    F (KPGlobalTorusFunctionData.p F ζ hζ b.val)
  have hsingle : (∏ᶠ v : KPHilbert.Place F, Units.mk0
      (KPGlobalCenterRationalCharacterExtension.localAbs F v
        (KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ b.val)))
      (ne_of_gt (KPGlobalCenterRationalCharacterExtension.localAbs_pos F v _))) =
      Units.mk0 (KPGlobalCenterRationalCharacterExtension.localAbs F (Sum.inr q)
        (localRatio F ζ hζ (Sum.inr q) t))
      (ne_of_gt (KPGlobalCenterRationalCharacterExtension.localAbs_pos F (Sum.inr q) _)) := by
    rw [finprod_eq_single (a := Sum.inr q)]
    · rw [← hratio]
    · intro v hv
      have hv1 : KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ b.val) = 1 := by
        rw [← global_raw_ratio F ζ hζ b.val x.val hx.symm v 1 (by rw [hs v hv, map_one]; rfl), map_one]
      rw [hv1]
      apply Units.ext
      cases v <;> simp [KPGlobalCenterRationalCharacterExtension.localAbs]
  have hd : (((KPGlobalTorusFunctionData.delta F ζ hζ b.val : ℝ≥0) : ℝ)) =
      KPLocalPrincipalSeries.localAbs (q.adicCompletion F) ((C₀.canonical q).borel.coordinate a.val) := by
    change (((KPGlobalTorusFunctionData.ideleAbs F (KPGlobalTorusFunctionData.p F ζ hζ b.val) : ℝ≥0) : ℝ)) = _
    rw [← hp, hsingle]
    change ((KPGlobalCenterRationalCharacter.localAbs F (Sum.inr q) (localRatio F ζ hζ (Sum.inr q) t) : ℝ≥0) : ℝ) = _
    rw [← hnorm, normalizedLocalAbs_norm F q]
    rfl
  rw [KPGlobalTorusFunctionData.deltaHalf, hd, KPLocalPrincipalSeries.deltaHalf,
    (C₀.canonical q).borel.retract_torus, KPLocalPrincipalSeries.normPower,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    KPLocalPrincipalSeriesNormWeights.exp_mul_log_real (KPLocalPrincipalSeries.localAbs_pos _ _) _,
    Real.sqrt_eq_rpow]

theorem polarized_torus_lift
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (a : (C₀.polarization q).L.comap (C₀.canonical q).heisenberg.π) :
    ∃ (b : B F ζ hζ P.localData) (x : rawB F ζ hζ P.localData),
      b.val.val = (finiteInsertion F ζ hζ q a.val.val).val ∧
      (∀ v : KPHilbert.Place F, v ≠ Sum.inr q → x.val v = 1) ∧
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val ∧
      a.val.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (x.val (Sum.inr q)) ∧
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val =
        KPLocalPrincipalSeries.deltaHalf (C₀.canonical q).borel
          ((C₀.canonical q).borel.torus a.val) := by
  obtain ⟨b, x, hb, hs, hx, ha⟩ := polarized_torus_geometry F ζ hζ P C₀ q a
  exact ⟨b, x, hb, hs, hx, ha, polarized_torus_deltaHalf F ζ hζ P C₀ q a b x hs hx ha⟩
end PolarizedTorusLift

end DedekindZetaZeroFree.KPLiteralScalarHCFiniteInsertion

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.FinitePolarizedCharacters
section






noncomputable section
open scoped NumberField Classical NNReal
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPLiteralScalarHCFiniteCharacter
open KPGlobalProductPolarizationCharacter KPGlobalTorusBorelTwistCompatibility
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P)
open _root_.DedekindZetaZeroFree.KPGlobalProductPolarizationCharacter renaming rawCoordinate_val → rawCoordinate_val

theorem rawCoordinate_eq_one (x : rawB F ζ hζ P.localData) (v : KPHilbert.Place F)
    (hv : x.val v = 1) : rawCoordinate F ζ hζ P.localData x v = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [rawCoordinate_val, hv, map_one]
  rfl

theorem lambdaB_single_finite
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (b : B F ζ hζ P.localData) (x : rawB F ζ hζ P.localData)
    (hs : ∀ v : KPHilbert.Place F, v ≠ Sum.inr q → x.val v = 1)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val) :
    lambdaB F ζ hζ P.localData P.adjustment b =
      adjustedLocalValue F ζ hζ P.localData P.adjustment (Sum.inr q)
        (rawCoordinate F ζ hζ P.localData x (Sum.inr q)) := by
  rw [lambdaB_raw_formula F ζ hζ P.localData P.adjustment b x hx]
  apply finprod_eq_single
  intro v hv
  rw [rawCoordinate_eq_one F ζ hζ P x v (hs v hv)]
  simp only [adjustedLocalValue, map_one, one_mul]
  convert map_one (P.adjustment.chi v) using 1
  congr 1
  apply Subtype.ext
  exact map_one _

theorem lambdaB_single_finite_heisenberg
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (b : B F ζ hζ P.localData) (x : rawB F ζ hζ P.localData)
    (a : (C.polarization q).L.comap (C.canonical q).heisenberg.π)
    (hs : ∀ v : KPHilbert.Place F, v ≠ Sum.inr q → x.val v = 1)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val)
    (ha : a.val.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (x.val (Sum.inr q))) :
    lambdaB F ζ hζ P.localData P.adjustment b = (C.polarization q).ωL a := by
  rw [lambdaB_single_finite F ζ hζ P q b x hs hx]
  symm
  apply C.character_matches q a (rawCoordinate F ζ hζ P.localData x (Sum.inr q))
  exact ha.trans (rawCoordinate_val F ζ hζ P.localData x (Sum.inr q)).symm

variable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
variable (f : Flat F ζ hζ K)

end DedekindZetaZeroFree.KPLiteralScalarHCFiniteCharacter

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.FiniteRootInsertionAndProductFamilies
section






section
noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPLiteralScalarHCFiniteRoot
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCFiniteInsertion
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def finiteRootAdele (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (u : q.adicCompletion F) : KPGlobalTorusFunctionData.Adeles F :=
  (0, RestrictedProduct.single (fun r : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
    r.adicCompletionIntegers F) q u)
theorem finiteRootAdele_eval (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (u : q.adicCompletion F) :
    adeleEval F (Sum.inr q) (finiteRootAdele F q u) = u := by
  change Pi.single q u q = u
  exact Pi.single_eq_same q u
theorem finiteRootAdele_eval_other (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (u : q.adicCompletion F) (v : KPHilbert.Place F) (hv : v ≠ Sum.inr q) :
    adeleEval F v (finiteRootAdele F q u) = 0 := by
  cases v with
  | inl w => rfl
  | inr r =>
    have hr : r ≠ q := by intro h; apply hv; exact congrArg Sum.inr h
    change Pi.single q u r = 0
    exact Pi.single_eq_of_ne hr u
theorem finiteInsertion_root (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (u : q.adicCompletion F) :
    (finiteInsertion F ζ hζ q (KPPGLLocalCover.N F ζ hζ (Sum.inr q) u)).val =
      KPGlobalTorusFunctionData.N F ζ hζ (finiteRootAdele F q u) := by
  rw [finiteInsertion_value]
  change finiteGroupInsertion F ζ hζ q
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) u)) = _
  rw [finiteGroupInsertion_raw]
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ _) =
    scalarQuotient F ζ hζ (amalgamation F ζ hζ _)
  congr 2
  apply RestrictedProduct.ext
  intro v
  by_cases hv : v = Sum.inr q
  · subst v
    simp [localToRestricted, KPGlobalTorusFunctionData.rootTuple,
      RestrictedProduct.coe_mulSingle_apply]
    rw [finiteRootAdele_eval]
  · simp [localToRestricted, KPGlobalTorusFunctionData.rootTuple,
      finiteRootAdele_eval_other F q u v hv, RestrictedProduct.coe_mulSingle_apply, hv,
      KPStandardLocalRootLifts.N_zero]
theorem canonical_root_eq (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (S : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q)
    (u : q.adicCompletion F) :
    (S.borel.upperRoot (Multiplicative.ofAdd u) : KPLocalExceptionalConstruction.ActualCover F ζ hζ q) =
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) u :=
  (S.openCell S.polarization).upper_eq u

theorem finiteInsertion_canonical_root
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (S : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q)
    (u : q.adicCompletion F) :
    (finiteInsertion F ζ hζ q
      (S.borel.upperRoot (Multiplicative.ofAdd u))).val =
      KPGlobalTorusFunctionData.N F ζ hζ (finiteRootAdele F q u) := by
  rw [canonical_root_eq, finiteInsertion_root]

variable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
variable (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K)
open KPLiteralScalarHCLocalCovariance
open KPLiteralScalarHCCompactOrbit

end DedekindZetaZeroFree.KPLiteralScalarHCFiniteRoot

end

end

section
noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option warn.classDefReducibility false
namespace DedekindZetaZeroFree.KPLiteralScalarHCFiniteProduct
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCFiniteInsertion
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] pglLocalTopology localTopology

theorem finiteInsertion_commute
    (q r : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (hqr : q ≠ r)
    (a : KPLocalExceptionalConstruction.ActualCover F ζ hζ q)
    (b : KPLocalExceptionalConstruction.ActualCover F ζ hζ r) :
    Commute (finiteInsertion F ζ hζ q a) (finiteInsertion F ζ hζ r b) := by
  apply Subtype.ext
  change (finiteGroupInsertion F ζ hζ q a) * (finiteGroupInsertion F ζ hζ r b) =
    (finiteGroupInsertion F ζ hζ r b) * (finiteGroupInsertion F ζ hζ q a)
  induction a using QuotientGroup.induction_on with
  | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
      change finiteGroupInsertion F ζ hζ q
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) a) *
        finiteGroupInsertion F ζ hζ r (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr r) b) =
        finiteGroupInsertion F ζ hζ r (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr r) b) *
        finiteGroupInsertion F ζ hζ q (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) a)
      rw [finiteGroupInsertion_raw, finiteGroupInsertion_raw]
      have hc : Commute (localToRestricted F ζ hζ (Sum.inr q) a)
          (localToRestricted F ζ hζ (Sum.inr r) b) := by
        change _ * _ = _ * _
        apply RestrictedProduct.ext
        intro v
        by_cases hvq : v = Sum.inr q
        · subst v
          simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply, hqr]
        · by_cases hvr : v = Sum.inr r
          · subst v
            simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply, hqr.symm]
          · simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply, hvq, hvr]
      exact (hc.map ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ))).eq

variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
abbrev FiniteProductCover := ∀ q : S, KPLocalExceptionalConstruction.ActualCover F ζ hζ q.val

def finiteProductInsertion : FiniteProductCover F ζ hζ S →*
    KPGlobalTorusFunctionData.finitePart F ζ hζ :=
  MonoidHom.noncommPiCoprod (fun q : S => finiteInsertion F ζ hζ q.val)
    (fun q r hqr => finiteInsertion_commute F ζ hζ q.val r.val
      (fun h => hqr (Subtype.ext h)))

@[simp] theorem finiteProductInsertion_single (q : S)
    (a : KPLocalExceptionalConstruction.ActualCover F ζ hζ q.val) :
    finiteProductInsertion F ζ hζ S (Pi.mulSingle q a) = finiteInsertion F ζ hζ q.val a :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

def productInsertionLevel (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    OpenSubgroup (FiniteProductCover F ζ hζ S) where
  toSubgroup := Subgroup.pi Set.univ (fun q => (insertionLevel F ζ hζ J q.val).toSubgroup)
  isOpen' := isOpen_set_pi Set.finite_univ (fun q _ => (insertionLevel F ζ hζ J q.val).isOpen)

theorem finiteProductInsertion_mem_level (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (j : FiniteProductCover F ζ hζ S) (hj : j ∈ productInsertionLevel F ζ hζ S J) :
    finiteProductInsertion F ζ hζ S j ∈ J.toOpenSubgroup := by
  change Finset.univ.noncommProd (fun q : S => finiteInsertion F ζ hζ q.val (j q))
    (fun q _ r _ hqr => finiteInsertion_commute F ζ hζ q.val r.val
      (fun h => hqr (Subtype.ext h)) (j q) (j r)) ∈ J.toOpenSubgroup
  apply Finset.noncommProd_induction
    (p := fun a => a ∈ J.toOpenSubgroup)
  · exact fun a b ha hb => J.toOpenSubgroup.mul_mem ha hb
  · exact J.toOpenSubgroup.one_mem
  · intro q _
    exact hj q (Set.mem_univ q)

variable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
variable (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K)
open KPLiteralScalarHCCompactOrbit
open KPLiteralScalarHCSliceCharts

end DedekindZetaZeroFree.KPLiteralScalarHCFiniteProduct

end

end

section
noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPLiteralScalarHCFiniteOutside
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCFiniteInsertion
open KPLiteralScalarHCFiniteProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

def rawOutsideStage : Subgroup (RestrictedCover F ζ hζ) :=
  (⨅ w : InfinitePlace F, (RestrictedProduct.evalMonoidHom
    (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v) (Sum.inl w)).ker) ⊓
  (⨅ q : T, (RestrictedProduct.evalMonoidHom
    (fun v => KPLocalCover.CubicGL2Raw F ζ hζ v) (Sum.inr q.val)).ker)

def outsideStage : Subgroup (KPGlobalTorusFunctionData.finitePart F ζ hζ) :=
  ((rawOutsideStage F ζ hζ T).map
    ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ))).comap
    (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype

theorem outsideStage_commute_local (b : outsideStage F ζ hζ T) (q : T)
    (a : KPLocalExceptionalConstruction.ActualCover F ζ hζ q.val) :
    Commute b.val (finiteInsertion F ζ hζ q.val a) := by
  obtain ⟨r, hr, he⟩ := b.property
  have hq : r (Sum.inr q.val) = 1 := Subgroup.mem_iInf.mp hr.2 q
  apply Subtype.ext
  change b.val.val * finiteGroupInsertion F ζ hζ q.val a =
    finiteGroupInsertion F ζ hζ q.val a * b.val.val
  change ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)) r = b.val.val at he
  rw [← he]
  induction a using QuotientGroup.induction_on with
  | H a =>
    change ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)) r *
      finiteGroupInsertion F ζ hζ q.val (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) a) =
      finiteGroupInsertion F ζ hζ q.val
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) a) *
        ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)) r
    rw [finiteGroupInsertion_raw]
    have hc : Commute r (localToRestricted F ζ hζ (Sum.inr q.val) a) := by
      change _ * _ = _ * _
      apply RestrictedProduct.ext
      intro v
      by_cases hv : v = Sum.inr q.val
      · subst v
        change r (Sum.inr q.val) * _ = _ * r (Sum.inr q.val)
        simp [hq]
      · simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply, hv]
    exact (hc.map ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ))).eq

theorem outsideStage_commute_product (b : outsideStage F ζ hζ T)
    (a : FiniteProductCover F ζ hζ T) :
    Commute b.val (finiteProductInsertion F ζ hζ T a) := by
  change Commute b.val (Finset.univ.noncommProd
    (fun q : T => finiteInsertion F ζ hζ q.val (a q))
    (fun q _ r _ hqr => finiteInsertion_commute F ζ hζ q.val r.val
      (fun h => hqr (Subtype.ext h)) (a q) (a r)))
  apply Finset.noncommProd_induction
    (p := fun c => Commute b.val c)
  · exact fun x y hx hy => hx.mul_right hy
  · exact Commute.one_right _
  · exact fun q _ => outsideStage_commute_local F ζ hζ T b q (a q)

open KPLiteralScalarHCLocalCovariance

open KPLiteralScalarHCCompactOrbit KPCplxPrincipalSeriesCharts KPCplxCharacterHaar
variable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
variable (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K)

open KPLiteralScalarHCFiniteRoot

end DedekindZetaZeroFree.KPLiteralScalarHCFiniteOutside

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.FiniteBorelReduction
section






noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPLiteralScalarHCFiniteBorel
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCFiniteInsertion
open KPLiteralScalarHCFiniteRoot KPLiteralScalarHCFiniteProduct KPLiteralScalarHCFiniteOutside
open KPLiteralScalarHCCompactOrbit KPCplxCharacterHaar
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
variable (S : KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q)

theorem canonical_borel_root_torus (b : S.borel.B) :
    ∃ u : q.adicCompletion F,
      b = S.borel.upperRoot (Multiplicative.ofAdd u) * S.borel.torus (S.borel.retract b) := by
  let c := b * (S.borel.torus (S.borel.retract b))⁻¹
  have hc : S.borel.retract c = 1 := by
    simp [c, map_mul, map_inv, S.borel.retract_torus]
  obtain ⟨u, hu⟩ := S.borel.borel_decomposition c
  rw [hc, map_one, one_mul] at hu
  refine ⟨Multiplicative.toAdd u, ?_⟩
  change b = S.borel.upperRoot u * S.borel.torus (S.borel.retract b)
  rw [← hu]
  dsimp only [c]
  group

theorem finiteInsertion_canonical_borel (b : S.borel.B) :
    ∃ u : q.adicCompletion F,
      (finiteInsertion F ζ hζ q b.val).val =
        KPGlobalTorusFunctionData.N F ζ hζ (finiteRootAdele F q u) *
          (finiteInsertion F ζ hζ q (S.borel.retract b).val).val := by
  obtain ⟨u, hu⟩ := canonical_borel_root_torus F ζ hζ q S b
  refine ⟨u, ?_⟩
  conv_lhs => rw [hu]
  change (finiteInsertion F ζ hζ q
    ((S.borel.upperRoot (Multiplicative.ofAdd u)).val * (S.borel.torus (S.borel.retract b)).val)).val = _
  rw [map_mul]
  change (finiteInsertion F ζ hζ q (S.borel.upperRoot (Multiplicative.ofAdd u))).val *
    (finiteInsertion F ζ hζ q (S.borel.torus (S.borel.retract b))).val = _
  rw [finiteInsertion_canonical_root, S.torus_full]

theorem canonical_borel_half_torus (b : S.borel.B) :
    KPLocalPrincipalSeries.deltaHalf S.borel b =
      KPLocalPrincipalSeries.deltaHalf S.borel (S.borel.torus (S.borel.retract b)) := by
  simp only [KPLocalPrincipalSeries.deltaHalf, S.borel.retract_torus]

variable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
variable (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K)

variable (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

end DedekindZetaZeroFree.KPLiteralScalarHCFiniteBorel

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.FiniteRestrictedStageDecomposition
section







noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace DedekindZetaZeroFree.KPLiteralScalarHCFiniteDecomposition
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralScalarHCFiniteInsertion
open KPLiteralScalarHCFiniteProduct KPLiteralScalarHCFiniteOutside
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
abbrev RawStage := ∀ q : T, KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q.val)

def stageRawInsertion : RawStage F ζ hζ T →* RestrictedCover F ζ hζ where
  toFun a := ⟨fun v => match v with
    | Sum.inl _ => 1
    | Sum.inr q => if h : q ∈ T then a ⟨q, h⟩ else 1, by
      have he : ∀ᶠ v : KPHilbert.Place F in Filter.cofinite, v ∉ T.image Sum.inr :=
        (T.image Sum.inr).finite_toSet.compl_mem_cofinite
      filter_upwards [he] with v hv
      cases v with
      | inl w => exact Subgroup.one_mem _
      | inr q =>
        have hq : q ∉ T := by intro h; apply hv; exact Finset.mem_image.mpr ⟨q, h, rfl⟩
        simp only [dite_eq_right hq]
        exact Subgroup.one_mem _⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w => rfl
    | inr q => by_cases hq : q ∈ T <;> simp [hq]
  map_mul' a b := by
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w => simp
    | inr q => by_cases hq : q ∈ T <;> simp [hq]

@[simp] theorem stageRawInsertion_here (a : RawStage F ζ hζ T) (q : T) :
    stageRawInsertion F ζ hζ T a (Sum.inr q.val) = a q := by
  change (if h : q.val ∈ T then a ⟨q.val, h⟩ else 1) = a q
  simp only [dite_eq_left q.property]

@[simp] theorem stageRawInsertion_arch (a : RawStage F ζ hζ T) (w : InfinitePlace F) :
    stageRawInsertion F ζ hζ T a (Sum.inl w) = 1 := rfl

@[simp] theorem stageRawInsertion_outside (a : RawStage F ζ hζ T)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (hq : q ∉ T) :
    stageRawInsertion F ζ hζ T a (Sum.inr q) = 1 := by
  change (if h : q ∈ T then a ⟨q, h⟩ else (1 : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))) = 1
  rw [dite_eq_right hq]

theorem stageRawInsertion_single (q : T)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q.val)) :
    stageRawInsertion F ζ hζ T (Pi.mulSingle q a) = localToRestricted F ζ hζ (Sum.inr q.val) a := by
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inl w => simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply]
  | inr r =>
    by_cases hr : r ∈ T
    · rw [stageRawInsertion_here F ζ hζ T _ ⟨r, hr⟩]
      by_cases he : r = q.val
      · subst r; simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply]
      · have hn : (⟨r, hr⟩ : T) ≠ q := fun h => he (congrArg Subtype.val h)
        simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply, he, Pi.mulSingle_eq_of_ne hn]
    · rw [stageRawInsertion_outside F ζ hζ T _ r hr]
      have hn : r ≠ q.val := by intro h; subst r; exact hr q.property
      simp [localToRestricted, RestrictedProduct.coe_mulSingle_apply, hn]

def stageLocalQuotients : RawStage F ζ hζ T →* FiniteProductCover F ζ hζ T where
  toFun a q := KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) (a q)
  map_one' := by funext q; exact map_one _
  map_mul' a b := by funext q; exact map_mul _ _ _

theorem stageRawInsertion_quotient (a : RawStage F ζ hζ T) :
    scalarQuotient F ζ hζ (amalgamation F ζ hζ (stageRawInsertion F ζ hζ T a)) =
      (finiteProductInsertion F ζ hζ T (stageLocalQuotients F ζ hζ T a)).val := by
  have he : ((scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)).comp
      (stageRawInsertion F ζ hζ T) =
      (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype.comp
        ((finiteProductInsertion F ζ hζ T).comp (stageLocalQuotients F ζ hζ T)) := by
    apply MonoidHom.pi_ext
    intro q b
    rw [MonoidHom.comp_apply, stageRawInsertion_single]
    change scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q.val) b) =
      (finiteProductInsertion F ζ hζ T (stageLocalQuotients F ζ hζ T (Pi.mulSingle q b))).val
    have hq : stageLocalQuotients F ζ hζ T (Pi.mulSingle q b) = Pi.mulSingle q
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q.val) b) := by
      funext j
      by_cases hj : j = q
      · subst j; simp [stageLocalQuotients]
      · simp [stageLocalQuotients, Pi.mulSingle_eq_of_ne hj]
    rw [hq, finiteProductInsertion_single, finiteInsertion_value, finiteGroupInsertion_raw]
  exact DFunLike.congr_fun he a

def rawOutside (r : RestrictedCover F ζ hζ) : RestrictedCover F ζ hζ :=
  r * (stageRawInsertion F ζ hζ T (fun q => r (Sum.inr q.val)))⁻¹

theorem rawOutside_mem (r : RestrictedCover F ζ hζ)
    (hr : ∀ w : InfinitePlace F, r (Sum.inl w) = 1) :
    rawOutside F ζ hζ T r ∈ rawOutsideStage F ζ hζ T := by
  constructor
  · apply Subgroup.mem_iInf.mpr
    intro w
    change r (Sum.inl w) * (stageRawInsertion F ζ hζ T _ (Sum.inl w))⁻¹ = 1
    rw [hr, stageRawInsertion_arch]; simp
  · apply Subgroup.mem_iInf.mpr
    intro q
    change r (Sum.inr q.val) * (stageRawInsertion F ζ hζ T _ (Sum.inr q.val))⁻¹ = 1
    rw [stageRawInsertion_here]; exact mul_inv_cancel _

end DedekindZetaZeroFree.KPLiteralScalarHCFiniteDecomposition

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.ProductCovariantSlices
section






noncomputable section
open scoped TensorProduct
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.ScalarFiniteProductCovariantSlices
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
 def contractionMultilinear [DecidableEq ι] (q : ι) (l : ∀ i, V i →ₗ[ℂ] ℂ) : MultilinearMap (RingHom.id ℂ) V (V q) :=
  .mk' (fun x => (∏ i ∈ Finset.univ.erase q, l i (x i)) • x q)
    (by
    intro x i a b
    by_cases hi : i = q
    · subst i
      have hh (z : V q) : (∏ j ∈ Finset.univ.erase q, l j (Function.update x q z j)) = ∏ j ∈ Finset.univ.erase q, l j (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hh (a + b), hh a, hh b]
      simp only [Function.update_self, smul_add]
    · have hm : i ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      have hh (z : V i) : (∏ j ∈ Finset.univ.erase q, l j (Function.update x i z j)) =
          l i z * ∏ j ∈ (Finset.univ.erase q).erase i, l j (x j) := by
        rw [← Finset.mul_prod_erase _ _ hm]
        simp only [Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hh (a + b), hh a, hh b]
      simp only [Function.update_of_ne (Ne.symm hi), map_add, add_mul, add_smul]
    )
    (by
    intro x i c a
    by_cases hi : i = q
    · subst i
      have hh (z : V q) : (∏ j ∈ Finset.univ.erase q, l j (Function.update x q z j)) = ∏ j ∈ Finset.univ.erase q, l j (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hh (c • a), hh a]
      simp only [RingHom.id_apply, Function.update_self, smul_smul, mul_comm]
    · have hm : i ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      have hh (z : V i) : (∏ j ∈ Finset.univ.erase q, l j (Function.update x i z j)) =
          l i z * ∏ j ∈ (Finset.univ.erase q).erase i, l j (x j) := by
        rw [← Finset.mul_prod_erase _ _ hm]
        simp only [Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hh (c • a), hh a]
      simp only [Function.update_of_ne (Ne.symm hi), map_smul, RingHom.id_apply, smul_eq_mul, mul_assoc, mul_smul]
    )
 def contraction [DecidableEq ι] (q : ι) (l : ∀ i, V i →ₗ[ℂ] ℂ) := PiTensorProduct.lift (contractionMultilinear q l)
 theorem contraction_mapSingle [DecidableEq ι] (q : ι) (l : ∀ i, V i →ₗ[ℂ] ℂ) (A : V q →ₗ[ℂ] V q) (x : PiTensorProduct ℂ V) :
  contraction q l (PiTensorProduct.map (Function.update (fun i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q A) x) = A (contraction q l x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, PiTensorProduct.map_tprod, contraction, PiTensorProduct.lift.tprod, map_smul]
    change c • ((∏ i ∈ Finset.univ.erase q, l i (Function.update (fun i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q A i (x i))) • (Function.update (fun i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q A q (x q))) = _
    have hh : (∏ i ∈ Finset.univ.erase q, l i (Function.update (fun i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q A i (x i))) = ∏ i ∈ Finset.univ.erase q, l i (x i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi), LinearMap.id_apply]
    rw [hh, Function.update_self]
    change c • _ = c • A ((∏ i ∈ Finset.univ.erase q, l i (x i)) • x q)
    rw [map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

end DedekindZetaZeroFree.ScalarFiniteProductCovariantSlices

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.TensorSectionSamplingGeneration
section






noncomputable section
open scoped TensorProduct
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.ScalarFiniteSamplingGeneration

section Functions
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ i, Fintype (C i)]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

 def functionTensorEquiv :
    PiTensorProduct ℂ (fun i => C i → V i) ≃ₗ[ℂ]
      ((∀ i, C i) → PiTensorProduct ℂ V) :=
  (PiTensorProduct.congr (fun i =>
    (Finsupp.linearEquivFunOnFinite ℂ (V i) (C i)).symm)).trans
    (PiTensorProduct.ofFinsuppEquiv.trans
      (Finsupp.linearEquivFunOnFinite ℂ (PiTensorProduct ℂ V) (∀ i, C i)))

 theorem functionTensorEquiv_formula
    (x : PiTensorProduct ℂ (fun i => C i → V i)) (c : ∀ i, C i) :
    functionTensorEquiv x c =
      PiTensorProduct.map (fun i => LinearMap.proj (c i)) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smul]
    change r • functionTensorEquiv (PiTensorProduct.tprod ℂ x) c = _
    simp only [functionTensorEquiv, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
      PiTensorProduct.map_tprod, PiTensorProduct.ofFinsuppEquiv_apply,
      Finsupp.linearEquivFunOnFinite_apply, Finsupp.linearEquivFunOnFinite_symm_apply,
      LinearMap.proj_apply]
  | add x y hx hy => simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hx hy

end Functions

end DedekindZetaZeroFree.ScalarFiniteSamplingGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.MixedTensorGeneration
section








noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPLiteralScalarMixedTensorGeneration
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPCplxIntertwinerEigenvalues
open KPLiteralScalarArchIndependentSlices KPLiteralScalarArchUniformBands
open _root_.DedekindZetaZeroFree.KPLiteralScalarArchIndependentSlices renaming harmonicBand_finite → harmonicBand_finite
open _root_.DedekindZetaZeroFree.KPLiteralScalarArchIndependentSlices renaming finite_interpolation → finite_interpolation

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]

def familyTranslate (k : ι → ComplexSU2) :
    (Y → multiPrincipalSeries positiveParameter ι) →ₗ[ℂ]
      (Y → multiPrincipalSeries positiveParameter ι) :=
  LinearMap.pi (fun y => (multiTranslate positiveParameter k).comp (LinearMap.proj y))

def familyOrbit (h : Y → multiPrincipalSeries positiveParameter ι) :
    Submodule ℂ (Y → multiPrincipalSeries positiveParameter ι) :=
  Submodule.span ℂ (Set.range (fun k => familyTranslate k h))

open _root_.DedekindZetaZeroFree.KPLiteralScalarArchUniformBands renaming multiTranslate_mul → multiTranslate_mul
open _root_.DedekindZetaZeroFree.KPLiteralScalarArchUniformBands renaming harmonicBand_mono → harmonicBand_mono

end DedekindZetaZeroFree.KPLiteralScalarMixedTensorGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.HarishChandraCompactOrbits
section







noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPLiteralScalarHCCompactOrbit
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralChamber
open KPCplxCharacterHaar KPLiteralScalarArchUniformBands KPLiteralScalarMixedTensorGeneration
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming complexSectionHom → complexSectionHom
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming tuple_prod → tuple_prod

variable {Y : Type*}

def archRestriction (anchor : Y → G F ζ hζ) :
    Functions F ζ hζ →ₗ[ℂ] (Y → (InfinitePlace F → ComplexGL2) → ℂ) where
  toFun φ y a := φ (anchor y * archMatrixInsertion F ζ hζ a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def scalarFamilyTranslate (k : InfinitePlace F → ComplexSU2) :
    (Y → (InfinitePlace F → ComplexGL2) → ℂ) →ₗ[ℂ]
      (Y → (InfinitePlace F → ComplexGL2) → ℂ) where
  toFun h y a := h y (fun w => a w * complexSU2Embedding (k w))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem archRestriction_translate (anchor : Y → G F ζ hζ)
    (φ : Functions F ζ hζ) (k : InfinitePlace F → ComplexSU2) :
    scalarFamilyTranslate F k (archRestriction F ζ hζ anchor φ) =
      archRestriction F ζ hζ anchor (rightAction F ζ hζ
        (archMatrixInsertion F ζ hζ (fun w => complexSU2Embedding (k w))) φ) := by
  funext y a
  change φ (anchor y * archMatrixInsertion F ζ hζ
      (a * (fun w => complexSU2Embedding (k w)))) =
    φ ((anchor y * archMatrixInsertion F ζ hζ a) *
      archMatrixInsertion F ζ hζ (fun w => complexSU2Embedding (k w)))
  rw [map_mul, mul_assoc]

theorem archRestriction_orbit_finite (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (φ : Functions F ζ hζ)
    (hφ : KFinite F ζ hζ K φ) (anchor : Y → G F ζ hζ) :
    Module.Finite ℂ (Submodule.span ℂ (Set.range (fun k =>
      scalarFamilyTranslate F k (archRestriction F ζ hζ anchor φ)))) := by
  obtain ⟨V, hV, hφV, hstable⟩ := hφ
  let : Module.Finite ℂ V := hV
  let L := (archRestriction F ζ hζ anchor).comp V.subtype
  have hle : Submodule.span ℂ (Set.range (fun k =>
      scalarFamilyTranslate F k (archRestriction F ζ hζ anchor φ))) ≤ L.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨rightAction F ζ hζ
      (archMatrixInsertion F ζ hζ (fun w => complexSU2Embedding (k w))) φ,
      hstable ⟨_, archMatrixInsertion_compact_mem F ζ hζ K hK k⟩ φ hφV⟩, ?_⟩
    exact (archRestriction_translate F ζ hζ anchor φ k).symm
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

def forgetFamily : (Y → multiPrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter
    (InfinitePlace F)) →ₗ[ℂ] (Y → (InfinitePlace F → ComplexGL2) → ℂ) :=
  LinearMap.pi (fun y => (multiPrincipalSeries
    KPCplxPrincipalSeriesCharts.positiveParameter (InfinitePlace F)).subtype.comp (LinearMap.proj y))

private theorem forgetFamily_injective : Function.Injective (forgetFamily (Y := Y) F) := by
  intro h l he
  funext y
  apply Subtype.ext
  exact congrFun he y

theorem forgetFamily_translate
    (h : Y → multiPrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter (InfinitePlace F))
    (k : InfinitePlace F → ComplexSU2) :
    forgetFamily F (familyTranslate k h) = scalarFamilyTranslate F k (forgetFamily F h) := rfl

theorem actual_familyOrbit_finite (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (φ : Functions F ζ hζ)
    (hφ : KFinite F ζ hζ K φ) (anchor : Y → G F ζ hζ)
    (h : Y → multiPrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter (InfinitePlace F))
    (hpin : forgetFamily F h = archRestriction F ζ hζ anchor φ) :
    Module.Finite ℂ (familyOrbit h) := by
  let V := Submodule.span ℂ (Set.range (fun k =>
    scalarFamilyTranslate F k (archRestriction F ζ hζ anchor φ)))
  let : Module.Finite ℂ V := archRestriction_orbit_finite F ζ hζ K hK φ hφ anchor
  have hle : familyOrbit h ≤ V.comap (forgetFamily F) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change forgetFamily F (familyTranslate k h) ∈ V
    rw [forgetFamily_translate, hpin]
    exact Submodule.subset_span ⟨k, rfl⟩
  let L : familyOrbit h →ₗ[ℂ] V :=
    ((forgetFamily F).comp (familyOrbit h).subtype).codRestrict V (fun v => hle v.property)
  apply Module.Finite.of_injective L
  intro x y he
  apply Subtype.ext
  apply forgetFamily_injective F
  exact congrArg Subtype.val he

end DedekindZetaZeroFree.KPLiteralScalarHCCompactOrbit

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.HarishChandraSectionExtraction
section







noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPLiteralScalarHCExtraction
open KPLiteralRaw KPLiteralTensor KPLiteralScalarHCCompactOrbit
open _root_.DedekindZetaZeroFree.ScalarRationalProductTransport renaming scalar → scalar
open _root_.DedekindZetaZeroFree.ScalarRationalProductTransport renaming scalar_injective → scalar_injective
open _root_.DedekindZetaZeroFree.ScalarRationalProductTransport renaming scalar_borelP_kFinite_iff → scalar_borelP_kFinite_iff
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance (P : KPGlobalTorusBorelTwistCompatibility.Polarization F ζ hζ) :
    TopologicalSpace (KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ P) :=
  KPGlobalTorusBorelTwistCompatibility.inducedTopology F ζ hζ P
variable (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
local notation "D" => KPLiteralChamber.literalIwasawa F ζ hζ K hK
local notation "R0" => KPGlobalTorusBorelTwistCompatibility.twist F ζ hζ
  (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ) 0

def zeroHCSection (f : Flat F ζ hζ K) :
    KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ R0 :=
  (KPLiteralChamber.literal_zero_induced_lift F ζ hζ K hK f).choose

theorem zeroHCSection_fiber (f : Flat F ζ hζ K) (g : G F ζ hζ)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    ((zeroHCSection F ζ hζ K hK f).val.val g).val.val t =
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * f.val 0 (t.val * g) :=
  (KPLiteralChamber.literal_zero_induced_lift F ζ hζ K hK f).choose_spec g t

theorem zeroHCSection_scalar (f : Flat F ζ hζ K) :
    scalar F ζ hζ R0 (zeroHCSection F ζ hζ K hK f) = f.val 0 := by
  funext g
  rw [scalar, LinearMap.comp_apply]
  change ((zeroHCSection F ζ hζ K hK f).val.val g).val.val 1 = _
  rw [zeroHCSection_fiber]
  simp [KPGlobalTorusFunctionData.deltaHalf]

def productHCSection
    (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K) :
    KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
      (KPGlobalTorusBorelTwistCompatibility.twist F ζ hζ
        (KPGlobalTorusBorelTwistCompatibility.productModel F ζ hζ C) 0) :=
  KPGlobalTorusBorelTwistCompatibility.borelQ F ζ hζ C 0 (zeroHCSection F ζ hζ K hK f)

theorem productHCSection_recovers
    (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K) :
    KPGlobalTorusBorelTwistCompatibility.borelP F ζ hζ C 0
      (productHCSection F ζ hζ K hK C f) = zeroHCSection F ζ hζ K hK f :=
  KPGlobalTorusBorelTwistCompatibility.borelP_borelQ F ζ hζ C 0 _

def productHCScalar (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ)
    (f : Flat F ζ hζ K) : Functions F ζ hζ :=
  scalar F ζ hζ _ (productHCSection F ζ hζ K hK C f)

theorem productHCScalar_kFinite
    (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K) :
    KFinite F ζ hζ K (productHCScalar F ζ hζ K hK C f) := by
  apply (scalar_borelP_kFinite_iff F ζ hζ C 0 K (productHCSection F ζ hζ K hK C f)).mpr
  rw [productHCSection_recovers, zeroHCSection_scalar]
  exact f.property.2.2

theorem productHCScalar_family_orbit_finite {Y : Type*}
    (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K)
    (anchor : Y → G F ζ hζ) :
    Module.Finite ℂ (Submodule.span ℂ (Set.range (fun k =>
      scalarFamilyTranslate F k (archRestriction F ζ hζ anchor
        (productHCScalar F ζ hζ K hK C f))))) :=
  archRestriction_orbit_finite F ζ hζ K hK _
    (productHCScalar_kFinite F ζ hζ K hK C f) anchor
set_option maxHeartbeats 8000000 in

theorem productHCSection_right_level
    (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ g a, a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
        (productHCSection F ζ hζ K hK C f).val.val (g * a) =
          (productHCSection F ζ hζ K hK C f).val.val g := by
  obtain ⟨J, hJ⟩ := (f.property.1 0).1.2.2
  refine ⟨J, ?_⟩
  intro g a ha
  have hz : (zeroHCSection F ζ hζ K hK f).val.val (g * a) =
      (zeroHCSection F ζ hζ K hK f).val.val g := by
    apply Subtype.ext
    apply Subtype.ext
    funext t
    rw [zeroHCSection_fiber, zeroHCSection_fiber, ← mul_assoc, hJ _ a ha]
  change (KPGlobalTorusBorelTwistCompatibility.borelQ F ζ hζ C 0
    (zeroHCSection F ζ hζ K hK f)).val.val (g * a) =
    (KPGlobalTorusBorelTwistCompatibility.borelQ F ζ hζ C 0
      (zeroHCSection F ζ hζ K hK f)).val.val g
  rw [KPGlobalTorusBorelTwistCompatibility.borelQ_fiberwise,
    KPGlobalTorusBorelTwistCompatibility.borelQ_fiberwise, hz]

theorem productHCScalar_right_level
    (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ g a, a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
        productHCScalar F ζ hζ K hK C f (g * a) = productHCScalar F ζ hζ K hK C f g := by
  obtain ⟨J, hJ⟩ := productHCSection_right_level F ζ hζ K hK C f
  exact ⟨J, fun g a ha => congrArg (fun u => u.val.val 1) (hJ g a ha)⟩

open _root_.DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility renaming induced_smooth → induced_smooth

theorem productHCScalar_left_chart
    (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K)
    (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => productHCScalar F ζ hζ K hK C f
        (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) :=
  induced_smooth F ζ hζ _ (productHCSection F ζ hζ K hK C f) g
end DedekindZetaZeroFree.KPLiteralScalarHCExtraction

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.ArchimedeanSliceCharts
section






noncomputable section
open scoped NumberField Classical
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPLiteralScalarHCSliceCharts
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralChamber
open KPLiteralScalarHCCompactOrbit KPLiteralScalarHCExtraction KPCplxCharacterHaar
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def sliceCoordinates (w : InfinitePlace F) (u v : ℂ) :
    KPGlobalTorusBorelTwistCompatibility.GroupArch F :=
  fun j => if j = w then ![u, 1, v] else ![0, 1, 0]

private theorem sliceCoordinates_domain (w : InfinitePlace F) (u v : ℂ) :
    sliceCoordinates F w u v ∈ KPGlobalTorusBorelTwistCompatibility.groupArchDomain F := by
  intro j
  by_cases hj : j = w <;> simp [sliceCoordinates, hj]

private theorem leftMatrix_zero : leftMatrix ![0, 1, 0] = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  rw [leftMatrix_val _ (by simp)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private theorem leftMatrix_lower (u : ℂ) : leftMatrix ![u, 1, 0] = lowerUnipotent u := by
  apply Matrix.GeneralLinearGroup.ext
  rw [leftMatrix_val _ (by simp)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]

private theorem groupArchChart_slice_lower (w : InfinitePlace F) (u : ℂ) :
    KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ (sliceCoordinates F w u 0) =
      archMatrixInsertion F ζ hζ (Function.update 1 w (lowerUnipotent u)) := by
  rw [← sectionTuple_left]
  change archMatrixInsertion F ζ hζ (fun j => leftMatrix (sliceCoordinates F w u 0 j)) = _
  congr 1
  funext j
  by_cases hj : j = w
  · subst j; simp [sliceCoordinates, leftMatrix_lower]
  · simp [sliceCoordinates, hj, Function.update_of_ne hj, leftMatrix_zero]

variable (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
variable (C : KPGlobalTorusBorelTwistCompatibility.ModelData F ζ hζ) (f : Flat F ζ hζ K)

theorem productHCScalar_lower_sweep (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (w : InfinitePlace F) (a : InfinitePlace F → ComplexGL2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ => productHCScalar F ζ hζ K hK C f
      (b.val * archMatrixInsertion F ζ hζ (Function.update a w (lowerUnipotent u * a w)))) := by
  let a₀ := a
  let g := b.val * archMatrixInsertion F ζ hζ a₀
  have hs := productHCScalar_left_chart F ζ hζ K hK C f g
  have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ => sliceCoordinates F w u 0) := by
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j = w
    · subst j
      apply contDiff_pi.mpr
      intro i
      fin_cases i <;> simp [sliceCoordinates] <;> fun_prop
    · simpa [sliceCoordinates, hj] using
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℂ => ![(0 : ℂ), 1, 0]))
  have hc := hs.comp (s := Set.univ) hcoord.contDiffOn (fun u _ => sliceCoordinates_domain F w u 0)
  convert contDiffOn_univ.mp hc using 1
  funext u
  symm
  dsimp only [Function.comp_def]
  rw [groupArchChart_slice_lower]
  change productHCScalar F ζ hζ K hK C f
    (archMatrixInsertion F ζ hζ (Function.update 1 w (lowerUnipotent u)) *
      (b.val * archMatrixInsertion F ζ hζ a₀)) = _
  rw [← mul_assoc, (archMatrixInsertion_commutes_finite F ζ hζ _ b).eq, mul_assoc, ← map_mul]
  congr 3
  funext j
  by_cases hj : j = w
  · subst j; simp [a₀]
  · simp [a₀, Function.update_of_ne hj]

theorem productHCScalar_infinity_chart (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (w : InfinitePlace F) (a : InfinitePlace F → ComplexGL2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ => productHCScalar F ζ hζ K hK C f
      (b.val * archMatrixInsertion F ζ hζ (Function.update a w (lowerUnipotent u)))) := by
  simpa only [Function.update_self, mul_one, Function.update_idem] using
    productHCScalar_lower_sweep F ζ hζ K hK C f b w (Function.update a w 1)

private theorem weyl_upper_eq_lower_weyl (u : ℂ) :
    weyl * upperUnipotent u = lowerUnipotent u * weyl := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [weyl, upperUnipotent, lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two]

theorem productHCScalar_open_chart (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (w : InfinitePlace F) (a : InfinitePlace F → ComplexGL2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℂ => productHCScalar F ζ hζ K hK C f
      (b.val * archMatrixInsertion F ζ hζ (Function.update a w (weyl * upperUnipotent u)))) := by
  simpa only [Function.update_self, Function.update_idem, ← weyl_upper_eq_lower_weyl] using
    productHCScalar_lower_sweep F ζ hζ K hK C f b w (Function.update a w weyl)

theorem productHCScalar_slice_two_charts
    (b : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (w : InfinitePlace F) (a : InfinitePlace F → ComplexGL2) :
    ContDiff ℝ (⊤ : ℕ∞) (KPCplxPrincipalSeriesCharts.openCoordinate
      (fun m => productHCScalar F ζ hζ K hK C f
        (b.val * archMatrixInsertion F ζ hζ (Function.update a w m)))) ∧
    ContDiff ℝ (⊤ : ℕ∞) (KPCplxPrincipalSeriesCharts.infinityCoordinate
      (fun m => productHCScalar F ζ hζ K hK C f
        (b.val * archMatrixInsertion F ζ hζ (Function.update a w m)))) :=
  ⟨productHCScalar_open_chart F ζ hζ K hK C f b w a,
    productHCScalar_infinity_chart F ζ hζ K hK C f b w a⟩

end DedekindZetaZeroFree.KPLiteralScalarHCSliceCharts

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Archimedean.HarmonicTensorInterpolation
section








noncomputable section
open scoped NumberField Classical NNReal
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.CurrentArchFamily
open KPLiteralRaw KPAdelicCoverRestrictedProduct KPLiteralChamber
open KPLiteralScalarHCCompactOrbit KPLiteralScalarHCSliceCharts KPLiteralScalarHCExtraction
open KPCplxCharacterHaar KPGlobalTorusBorelTwistCompatibility
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming complexSectionHom → complexSectionHom
open _root_.DedekindZetaZeroFree.ScalarRationalProductTransport renaming scalar → scalar
open KPLiteralScalarHCLocalCovariance
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
variable (C : ModelData F ζ hζ) (f : Flat F ζ hζ K)
theorem productHCScalar_borel
    (t : (productModel F ζ hζ C).H) (x : KPGlobalTorusFunctionData.Adeles F)
    (g : KPLiteralRaw.G F ζ hζ) :
    productHCScalar F ζ hζ K hK C f
        ((t.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ t.val *
        ((productModel F ζ hζ C).character t : ℂ) * productHCScalar F ζ hζ K hK C f g := by
  have hc := (scalarSection F ζ hζ _ (productHCSection F ζ hζ K hK C f)).property t x g
  change _ = KPGlobalTorusFunctionData.deltaHalf F ζ hζ t.val *
    (((productModel F ζ hζ C).character t : ℂ) * normPower F ζ hζ 0 t.val) * _ at hc
  simpa only [productHCScalar, scalar, LinearMap.comp_apply, Submodule.subtype_apply, normPower, zero_mul, Complex.exp_zero, mul_one] using hc
theorem productHCScalar_arch_borel_zero
    (z : KPGlobalTorusFunctionData.TorusArch F)
    (hz : z ∈ KPGlobalTorusFunctionData.torusArchDomain F)
    (x : KPGlobalTorusFunctionData.Adeles F) (g : KPLiteralRaw.G F ζ hζ) :
    productHCScalar F ζ hζ K hK C f
        (((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val *
          KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      (((∏ w : InfinitePlace F, ‖z w‖ ^ 2) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        productHCScalar F ζ hζ K hK C f g := by
  obtain ⟨t, he, hχ⟩ := productModel_arch_character F ζ hζ C z
  have hc := productHCScalar_borel F ζ hζ K hK C f t x g
  rw [he] at hc
  rw [hc, hχ]
  have hd : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t.val : ℝ≥0) : ℝ)) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero
      (KPGlobalTorusFunctionData.delta F ζ hζ t.val)))
  have hν : (KPGlobalCenterRationalCharacter.positiveComplex
      (KPGlobalCenterRationalCharacter.nu F ζ hζ t.val) : ℂ) =
      ((((KPGlobalTorusFunctionData.delta F ζ hζ t.val : ℝ≥0) : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ) := by
    change (((KPGlobalCenterRationalCharacter.nu F ζ hζ t.val : ℝ≥0) : ℝ) : ℂ) = _
    rw [KPGlobalCenterRationalCharacter.nu_formula]
    rfl
  rw [he] at hd hν
  rw [he, hν, KPGlobalTorusFunctionData.deltaHalf, ← Complex.ofReal_mul,
    Real.sqrt_eq_rpow, ← Real.rpow_add hd]
  rw [show (1 / 2 : ℝ) + 1 / 6 = 2 / 3 by norm_num,
    KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula F ζ hζ z hz]

open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_insertion → sectionTuple_insertion

theorem archMatrixInsertion_projective_congr
    (a b : InfinitePlace F → ComplexGL2)
    (h : ∀ w, Matrix.ProjGenLinGroup.mk (a w) = Matrix.ProjGenLinGroup.mk (b w)) :
    archMatrixInsertion F ζ hζ a = archMatrixInsertion F ζ hζ b := by
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ (sectionTuple F ζ hζ a)) =
    scalarQuotient F ζ hζ (amalgamation F ζ hζ (sectionTuple F ζ hζ b))
  rw [sectionTuple_insertion, sectionTuple_insertion]
  congr 1
  exact funext h

theorem archMatrixInsertion_diagonal (z : InfinitePlace F → ℂˣ) :
    archMatrixInsertion F ζ hζ (fun w => KubotaRankTwo.d ℂ (z w) 1) =
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ (fun w => (z w : ℂ))).val := by
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ _) =
    scalarQuotient F ζ hζ (amalgamation F ζ hζ _)
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q => rfl
  | inl w =>
    change complexSectionHom F ζ hζ w (KubotaRankTwo.d ℂ (z w) 1) = _
    simp only [KPGlobalTorusFunctionData.archDiagonalTuple]
    change KPLocalCover.CubicGL2Raw.mk _ 1 = KPLocalCover.CubicGL2Raw.mk _ 1
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map]

private theorem upper_projective (a d : ℂˣ) (b : ℂ) :
    Matrix.ProjGenLinGroup.mk (KPCplxPrincipalSeriesCharts.upperTriangular a d b) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d ℂ (a / d) 1 * upperUnipotent (b / a)) := by
  apply (Matrix.ProjGenLinGroup.mk_eq_mk_iff).mpr
  refine ⟨Units.mk0 ((d : ℂ)⁻¹) (inv_ne_zero d.ne_zero), ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPCplxPrincipalSeriesCharts.upperTriangular, upperUnipotent,
      Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  field_simp

theorem productHCScalar_arch_upperTriangular_zero
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (g : InfinitePlace F → ComplexGL2) :
    productHCScalar F ζ hζ K hK C f
        (c.val * archMatrixInsertion F ζ hζ
          (fun w => KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w) * g w)) =
      (((∏ w : InfinitePlace F, ‖(a w : ℂ) / (d w : ℂ)‖ ^ 2) ^ (2 / 3 : ℝ) : ℝ) : ℂ) *
        productHCScalar F ζ hζ K hK C f
          (c.val * archMatrixInsertion F ζ hζ g) := by
  have he := archMatrixInsertion_projective_congr F ζ hζ
    (fun w => KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w) * g w)
    (fun w => (KubotaRankTwo.d ℂ (a w / d w) 1 * upperUnipotent (b w / a w)) * g w)
    (fun w => by simp only [map_mul, upper_projective])
  rw [he]
  have ht : archMatrixInsertion F ζ hζ
      (fun w => (KubotaRankTwo.d ℂ (a w / d w) 1 * upperUnipotent (b w / a w)) * g w) =
      (archMatrixInsertion F ζ hζ (fun w => KubotaRankTwo.d ℂ (a w / d w) 1) *
        archMatrixInsertion F ζ hζ (fun w => upperUnipotent (b w / a w))) *
          archMatrixInsertion F ζ hζ g := by
    exact map_mul (archMatrixInsertion F ζ hζ) _ _ |>.trans
      (congrArg (· * archMatrixInsertion F ζ hζ g) (map_mul (archMatrixInsertion F ζ hζ) _ _))
  rw [ht]
  have hcomm := archMatrixInsertion_commutes_finite F ζ hζ
    (fun w => KubotaRankTwo.d ℂ (a w / d w) 1) c
  rw [← mul_assoc, ← mul_assoc, ← hcomm.eq, mul_assoc, mul_assoc,
    ← mul_assoc c.val,
    ← (archMatrixInsertion_commutes_finite F ζ hζ (fun w => upperUnipotent (b w / a w)) c).eq,
    mul_assoc, ← mul_assoc, archMatrixInsertion_diagonal, archMatrixInsertion_upper]
  have hz : (fun w => ((a w / d w : ℂˣ) : ℂ)) ∈
      KPGlobalTorusFunctionData.torusArchDomain F := fun w => Units.ne_zero _
  simpa only [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val] using productHCScalar_arch_borel_zero F ζ hζ K hK C f
    (fun w => ((a w / d w : ℂˣ) : ℂ)) hz (archRootAdele F ζ hζ (fun w => b w / a w))
    (c.val * archMatrixInsertion F ζ hζ g)

open KPCplxPrincipalSeriesCharts KPLiteralScalarArchUniformBands
open KPLiteralScalarArchIndependentSlices KPLiteralScalarMixedTensorGeneration

theorem productHCScalar_slice_mem_positive
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (w : InfinitePlace F) (g : InfinitePlace F → ComplexGL2) :
    (fun m => productHCScalar F ζ hζ K hK C f
      (c.val * archMatrixInsertion F ζ hζ (Function.update g w m))) ∈
        principalSeriesSubmodule positiveParameter := by
  refine ⟨?_, productHCScalar_slice_two_charts F ζ hζ K hK C f c w g⟩
  intro a d b m
  have hc := productHCScalar_arch_upperTriangular_zero F ζ hζ K hK C f c
    (Function.update 1 w a) (Function.update 1 w d) (Function.update 0 w b)
    (Function.update g w m)
  have hh : (fun v : InfinitePlace F => upperTriangular
      ((Function.update (1 : InfinitePlace F → ℂˣ) w a) v)
      ((Function.update (1 : InfinitePlace F → ℂˣ) w d) v)
      ((Function.update (0 : InfinitePlace F → ℂ) w b) v) *
        (Function.update g w m) v) = Function.update g w (upperTriangular a d b * m) := by
    funext v
    by_cases hv : v = w
    · subst v; simp
    · simp only [Function.update_of_ne hv, Pi.one_apply, Pi.zero_apply]
      have h1 : upperTriangular 1 1 0 = 1 := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [upperTriangular]
      rw [h1, one_mul]
  have hp : (∏ v : InfinitePlace F,
      ‖(((Function.update (1 : InfinitePlace F → ℂˣ) w a) v : ℂˣ) : ℂ) /
        (((Function.update (1 : InfinitePlace F → ℂˣ) w d) v : ℂˣ) : ℂ)‖ ^ 2) = ‖(a : ℂ) / (d : ℂ)‖ ^ 2 := by
    calc _ = ∏ v : InfinitePlace F, if v = w then ‖(a : ℂ) / (d : ℂ)‖ ^ 2 else 1 := by
          apply Finset.prod_congr rfl
          intro v _
          by_cases hv : v = w <;> simp [hv]
      _ = _ := by simp
  rw [hh, hp] at hc
  convert hc using 2
  unfold inductionWeight complexAbs
  norm_num [positiveParameter]

def positiveHCFamily : KPGlobalTorusFunctionData.finitePart F ζ hζ →
    multiPrincipalSeries positiveParameter (InfinitePlace F) :=
  fun c => ⟨fun g => productHCScalar F ζ hζ K hK C f
      (c.val * archMatrixInsertion F ζ hζ g),
    productHCScalar_slice_mem_positive F ζ hζ K hK C f c⟩

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingLocal.SphericalReseeding renaming full_torus_split → full_torus_split

end DedekindZetaZeroFree.FourierContinuation.CurrentArchFamily

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteProducts.CompactRestriction
section






noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField
namespace DedekindZetaZeroFree.NativeScalarFiniteCompactRestriction
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Cover → Cover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Fiber → Fiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFiber → ProductFiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFunctions → ProductFunctions
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming productCovariance → productCovariance
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
 abbrev CompactCover := ∀ q : S, (M q.val).iwasawa.compact.toOpenSubgroup

private theorem productSection_from_compact
    (f : ProductFunctions F ζ hζ M S)
    (hf : f ∈ productCovariance F ζ hζ M S) (g : ProductCover F ζ hζ S) :
    f g = PiTensorProduct.map (fun q : S =>
      KPLocalPrincipalSeries.inducingAction (M q.val).borel
        (M q.val).polarization .plus 0
        ((M q.val).iwasawa.borelPart (g q)))
      (f (fun q => ((M q.val).iwasawa.compactPart (g q) : Cover F ζ hζ S q))) := by
  have h := hf (fun q => (M q.val).iwasawa.borelPart (g q))
    (fun q => ((M q.val).iwasawa.compactPart (g q) : Cover F ζ hζ S q))
  convert h using 1
  congr 1
  funext q
  exact (M q.val).iwasawa.decomposition (g q)

 theorem productCompactRestriction_injective
    (f h : ProductFunctions F ζ hζ M S)
    (hf : f ∈ productCovariance F ζ hζ M S)
    (hh : h ∈ productCovariance F ζ hζ M S)
    (heq : ∀ k : CompactCover F ζ hζ M S,
      f (fun q => (k q : Cover F ζ hζ S q)) =
        h (fun q => (k q : Cover F ζ hζ S q))) : f = h := by
  funext g
  rw [productSection_from_compact F ζ hζ M S f hf g,
    productSection_from_compact F ζ hζ M S h hh g,
    heq (fun q => (M q.val).iwasawa.compactPart (g q))]

end DedekindZetaZeroFree.NativeScalarFiniteCompactRestriction

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteProducts.StabilizersAndCosets
section






noncomputable section
open scoped NumberField Classical TensorProduct Topology
open NumberField
namespace DedekindZetaZeroFree.NativeScalarFiniteProductStabilizer
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Cover → Cover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Fiber → Fiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFiber → ProductFiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFunctions → ProductFunctions
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming productCovariance → productCovariance
open _root_.DedekindZetaZeroFree.NativeScalarFiniteCompactRestriction renaming CompactCover → CompactCover
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

 def slotStabilizer (J : OpenSubgroup (ProductCover F ζ hζ S)) (q : S) :
    OpenSubgroup (Cover F ζ hζ S q) where
  toSubgroup := J.toSubgroup.comap (MonoidHom.mulSingle (Cover F ζ hζ S) q)
  isOpen' := J.isOpen.preimage (continuous_mulSingle q)

private theorem product_slotStabilizer_le
    (J : OpenSubgroup (ProductCover F ζ hζ S)) :
    Subgroup.pi Set.univ (fun q => (slotStabilizer F ζ hζ S J q).toSubgroup) ≤
      J.toSubgroup := by
  intro j hj
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro q
  exact hj q (Set.mem_univ q)

 theorem productSection_rectangular_level
    (f : ProductFunctions F ζ hζ M S)
    (hf : SmoothVector KPLocalPrincipalSeries.vectorRightTranslation f) :
    ∃ U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q),
      ∀ (j : ProductCover F ζ hζ S), (∀ q, j q ∈ U q) → ∀ g, f (g * j) = f g := by
  obtain ⟨J, hJ⟩ := hf
  refine ⟨fun q => slotStabilizer F ζ hζ S J q, ?_⟩
  intro j hj g
  have hm : j ∈ J := product_slotStabilizer_le F ζ hζ S J (fun q _ => hj q)
  exact congrFun (hJ j hm) g

 def compactSlotStabilizer
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :
    OpenSubgroup (M q.val).iwasawa.compact.toOpenSubgroup :=
  (U q).comap
    (Subgroup.subtype (M q.val).iwasawa.compact.toOpenSubgroup.toSubgroup)
    continuous_subtype_val

 abbrev CompactCosets
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :=
  ∀ q : S, (M q.val).iwasawa.compact.toOpenSubgroup ⧸
    (compactSlotStabilizer F ζ hζ M S U q).toSubgroup

 theorem compactCosets_finite
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    Finite (CompactCosets F ζ hζ M S U) := by
  let (q : S) : CompactSpace (M q.val).iwasawa.compact.toOpenSubgroup :=
    isCompact_iff_compactSpace.mp (M q.val).iwasawa.compact.isCompact
  unfold CompactCosets
  let (q : S) : IsTopologicalGroup (M q.val).iwasawa.compact.toOpenSubgroup :=
    Topology.IsInducing.isTopologicalGroup
      (Subgroup.subtype (M q.val).iwasawa.compact.toOpenSubgroup.toSubgroup)
      Topology.IsInducing.subtypeVal
  let (q : S) : Finite ((M q.val).iwasawa.compact.toOpenSubgroup ⧸
      (compactSlotStabilizer F ζ hζ M S U q).toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (compactSlotStabilizer F ζ hζ M S U q).isOpen
  infer_instance

 theorem compactRestriction_representatives
    (f : ProductFunctions F ζ hζ M S)
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (hU : ∀ (j : ProductCover F ζ hζ S), (∀ q, j q ∈ U q) → ∀ g, f (g * j) = f g)
    (k : CompactCover F ζ hζ M S) :
    f (fun q => ((QuotientGroup.mk (k q) :
      (M q.val).iwasawa.compact.toOpenSubgroup ⧸
        (compactSlotStabilizer F ζ hζ M S U q).toSubgroup).out : Cover F ζ hζ S q)) =
      f (fun q => (k q : Cover F ζ hζ S q)) := by
  choose j hj using fun q : S => QuotientGroup.mk_out_eq_mul
    (s := (compactSlotStabilizer F ζ hζ M S U q).toSubgroup) (k q)
  have hm : ∀ q : S, (((j q).val :
      (M q.val).iwasawa.compact.toOpenSubgroup) : Cover F ζ hζ S q) ∈ U q :=
    fun q => (j q).property
  convert hU (fun q => (((j q).val :
    (M q.val).iwasawa.compact.toOpenSubgroup) : Cover F ζ hζ S q)) hm
    (fun q => (k q : Cover F ζ hζ S q)) using 1
  congr 1
  funext q
  exact congrArg (fun a : (M q.val).iwasawa.compact.toOpenSubgroup =>
    (a : Cover F ζ hζ S q)) (hj q)

end DedekindZetaZeroFree.NativeScalarFiniteProductStabilizer

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteProducts.FixedLevelSections
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical TensorProduct Topology
open NumberField
namespace DedekindZetaZeroFree.NativeScalarFiniteProductFixedLevel
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Cover → Cover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Fiber → Fiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFiber → ProductFiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFunctions → ProductFunctions
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming productCovariance → productCovariance
open _root_.DedekindZetaZeroFree.NativeScalarFiniteCompactRestriction renaming CompactCover → CompactCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteCompactRestriction renaming productCompactRestriction_injective → productCompactRestriction_injective
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductStabilizer renaming CompactCosets → CompactCosets
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductStabilizer renaming compactCosets_finite → compactCosets_finite
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductStabilizer renaming compactRestriction_representatives → compactRestriction_representatives
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductStabilizer renaming productSection_rectangular_level → productSection_rectangular_level
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

 def productFixedLevel (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    Submodule ℂ (ProductFunctions F ζ hζ M S) where
  carrier := { f | f ∈ productCovariance F ζ hζ M S ∧
    ∀ (j : ProductCover F ζ hζ S), (∀ q, j q ∈ U q) → ∀ g, f (g * j) = f g }
  zero_mem' := ⟨(productCovariance F ζ hζ M S).zero_mem, by intros; rfl⟩
  add_mem' := by
    intro f h hf hh
    refine ⟨(productCovariance F ζ hζ M S).add_mem hf.1 hh.1, ?_⟩
    intro j hj g
    exact congrArg₂ (· + ·) (hf.2 j hj g) (hh.2 j hj g)
  smul_mem' := by
    intro c f hf
    refine ⟨(productCovariance F ζ hζ M S).smul_mem c hf.1, ?_⟩
    intro j hj g
    exact congrArg (c • ·) (hf.2 j hj g)

 def compactCosetSampling (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    productFixedLevel F ζ hζ M S U →ₗ[ℂ]
      (CompactCosets F ζ hζ M S U → ProductFiber F ζ hζ M S) where
  toFun f c := f.val (fun q => ((c q).out : Cover F ζ hζ S q))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

 theorem compactCosetSampling_injective
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    Function.Injective (compactCosetSampling F ζ hζ M S U) := by
  intro f h heq
  apply Subtype.ext
  apply productCompactRestriction_injective F ζ hζ M S f.val h.val f.property.1 h.property.1
  intro k
  have he := congrFun heq (fun q => QuotientGroup.mk (k q))
  change f.val (fun q => ((QuotientGroup.mk (k q) :
    (M q.val).iwasawa.compact.toOpenSubgroup ⧸ _).out : Cover F ζ hζ S q)) =
    h.val (fun q => ((QuotientGroup.mk (k q) :
    (M q.val).iwasawa.compact.toOpenSubgroup ⧸ _).out : Cover F ζ hζ S q)) at he
  rw [compactRestriction_representatives F ζ hζ M S f.val U f.property.2 k,
    compactRestriction_representatives F ζ hζ M S h.val U h.property.2 k] at he
  exact he

private theorem productFixedLevel_finite
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    Module.Finite ℂ (productFixedLevel F ζ hζ M S U) := by
  let (q : S) : Module.Finite ℂ (Fiber F ζ hζ M S q) :=
    KPLocalStoneVonNeumann.tau_moduleFinite (M q.val).heisenberg
      (M q.val).polarization
  let : Finite (CompactCosets F ζ hζ M S U) := compactCosets_finite F ζ hζ M S U
  let : Module.Finite ℂ (ProductFiber F ζ hζ M S) := by
    unfold ProductFiber
    infer_instance
  let : Module.Finite ℂ (CompactCosets F ζ hζ M S U → ProductFiber F ζ hζ M S) :=
    inferInstance
  let : IsNoetherian ℂ (CompactCosets F ζ hζ M S U → ProductFiber F ζ hζ M S) := by
    exact isNoetherian_of_isNoetherianRing_of_finite ℂ
      (CompactCosets F ζ hζ M S U → ProductFiber F ζ hζ M S)
  exact Module.Finite.of_injective (compactCosetSampling F ζ hζ M S U)
    (compactCosetSampling_injective F ζ hζ M S U)

 theorem productSection_mem_finite_level
    (f : ProductFunctions F ζ hζ M S)
    (hcov : f ∈ productCovariance F ζ hζ M S)
    (hf : SmoothVector KPLocalPrincipalSeries.vectorRightTranslation f) :
    ∃ U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q),
      f ∈ productFixedLevel F ζ hζ M S U ∧
      Module.Finite ℂ (productFixedLevel F ζ hζ M S U) := by
  obtain ⟨U, hU⟩ := productSection_rectangular_level F ζ hζ M S f hf
  exact ⟨U, ⟨hcov, hU⟩, productFixedLevel_finite F ζ hζ M S U⟩

end DedekindZetaZeroFree.NativeScalarFiniteProductFixedLevel

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteProducts.LocalFixedLevelSampling
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
open scoped NumberField Classical TensorProduct Topology
open NumberField
namespace DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Cover → Cover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Fiber → Fiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFiber → ProductFiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFunctions → ProductFunctions
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming evaluation → evaluation
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation → tensorEvaluation
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductStabilizer renaming compactSlotStabilizer → compactSlotStabilizer
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductStabilizer renaming CompactCosets → CompactCosets
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductStabilizer renaming compactCosets_finite → compactCosets_finite
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

local instance (q : S) : AddCommGroup (Source F ζ hζ M S q) :=
  FourierContinuation.SourceReconstruction.localPlusAdd F ζ hζ M (Sum.inr q.val)
local instance (q : S) : Module ℂ (Source F ζ hζ M S q) :=
  FourierContinuation.SourceReconstruction.localPlusModule F ζ hζ M (Sum.inr q.val)

 def localFixedLevel (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :
    Submodule ℂ (Source F ζ hζ M S q) where
  carrier := { f | ∀ j ∈ U q, ∀ g, f.val (g * j) = f.val g }
  zero_mem' := by
    change ∀ j ∈ U q, ∀ g, (0 : Source F ζ hζ M S q).val (g * j) = 0
    intros
    rfl
  add_mem' := by
    intro f h hf hh j hj g
    exact congrArg₂ (· + ·) (hf j hj g) (hh j hj g)
  smul_mem' := by
    intro c f hf j hj g
    exact congrArg (c • ·) (hf j hj g)

 abbrev LocalCosets (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :=
  (M q.val).iwasawa.compact.toOpenSubgroup ⧸
    (compactSlotStabilizer F ζ hζ M S U q).toSubgroup

 theorem localCosets_finite
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :
    Finite (LocalCosets F ζ hζ M S U q) := by
  let : CompactSpace (M q.val).iwasawa.compact.toOpenSubgroup :=
    isCompact_iff_compactSpace.mp (M q.val).iwasawa.compact.isCompact
  let : IsTopologicalGroup (M q.val).iwasawa.compact.toOpenSubgroup :=
    Topology.IsInducing.isTopologicalGroup
      (Subgroup.subtype (M q.val).iwasawa.compact.toOpenSubgroup.toSubgroup)
      Topology.IsInducing.subtypeVal
  exact Subgroup.quotient_finite_of_isOpen _
    (compactSlotStabilizer F ζ hζ M S U q).isOpen

 def localSampling (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :
    localFixedLevel F ζ hζ M S U q →ₗ[ℂ]
      (LocalCosets F ζ hζ M S U q → Fiber F ζ hζ M S q) where
  toFun f c := f.val.val (c.out : Cover F ζ hζ S q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem localSampling_representative
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S)
    (f : localFixedLevel F ζ hζ M S U q)
    (k : (M q.val).iwasawa.compact.toOpenSubgroup) :
    localSampling F ζ hζ M S U q f (QuotientGroup.mk k) = f.val.val k := by
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul
    (s := (compactSlotStabilizer F ζ hζ M S U q).toSubgroup) k
  change f.val.val (((QuotientGroup.mk k : LocalCosets F ζ hζ M S U q).out) :
    Cover F ζ hζ S q) = _
  rw [hj]
  exact f.property (j.val : Cover F ζ hζ S q) j.property k

 theorem localSampling_injective
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :
    Function.Injective (localSampling F ζ hζ M S U q) := by
  intro f h he
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let b := (M q.val).iwasawa.borelPart g
  let k := (M q.val).iwasawa.compactPart g
  have hk : f.val.val (k : Cover F ζ hζ S q) = h.val.val (k : Cover F ζ hζ S q) := by
    have hh := congrFun he (QuotientGroup.mk k)
    rw [localSampling_representative, localSampling_representative] at hh
    exact hh
  have hd := (M q.val).iwasawa.decomposition g
  rw [hd, f.val.property.1, h.val.property.1, hk]

private theorem localFixedLevel_finite
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :
    Module.Finite ℂ (localFixedLevel F ζ hζ M S U q) := by
  let : Module.Finite ℂ (Fiber F ζ hζ M S q) :=
    KPLocalStoneVonNeumann.tau_moduleFinite (M q.val).heisenberg
      (M q.val).polarization
  let : Finite (LocalCosets F ζ hζ M S U q) := localCosets_finite F ζ hζ M S U q
  let : Module.Finite ℂ (LocalCosets F ζ hζ M S U q → Fiber F ζ hζ M S q) :=
    inferInstance
  let : IsNoetherian ℂ (LocalCosets F ζ hζ M S U q → Fiber F ζ hζ M S q) :=
    isNoetherian_of_isNoetherianRing_of_finite ℂ _
  exact Module.Finite.of_injective (localSampling F ζ hζ M S U q)
    (localSampling_injective F ζ hζ M S U q)

local instance (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :
    Finite (LocalCosets F ζ hζ M S U q) := localCosets_finite F ζ hζ M S U q

 def localSamplingFinsupp
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :
    localFixedLevel F ζ hζ M S U q →ₗ[ℂ]
      (LocalCosets F ζ hζ M S U q →₀ Fiber F ζ hζ M S q) :=
  (Finsupp.linearEquivFunOnFinite ℂ (Fiber F ζ hζ M S q)
    (LocalCosets F ζ hζ M S U q)).symm.toLinearMap.comp
      (localSampling F ζ hζ M S U q)

private theorem localSamplingFinsupp_injective
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :
    Function.Injective (localSamplingFinsupp F ζ hζ M S U q) :=
  (Finsupp.linearEquivFunOnFinite ℂ (Fiber F ζ hζ M S q)
    (LocalCosets F ζ hζ M S U q)).symm.injective.comp
      (localSampling_injective F ζ hζ M S U q)

 def tensorCosetSampling
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    PiTensorProduct ℂ (fun q => localFixedLevel F ζ hζ M S U q) →ₗ[ℂ]
      (CompactCosets F ζ hζ M S U → ProductFiber F ζ hζ M S) :=
  (Finsupp.linearEquivFunOnFinite ℂ (ProductFiber F ζ hζ M S)
    (CompactCosets F ζ hζ M S U)).toLinearMap.comp
      (PiTensorProduct.ofFinsuppEquiv.toLinearMap.comp
        (PiTensorProduct.map (fun q => localSamplingFinsupp F ζ hζ M S U q)))

private theorem tensorCosetSampling_injective
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    Function.Injective (tensorCosetSampling F ζ hζ M S U) := by
  have hmap : Function.Injective
      (PiTensorProduct.map (fun q => localSamplingFinsupp F ζ hζ M S U q)) := by
    let retract (q : S) := LinearMap.leftInverse (K := ℂ)
      (V := localFixedLevel F ζ hζ M S U q)
      (V' := LocalCosets F ζ hζ M S U q →₀ Fiber F ζ hζ M S q)
      (localSamplingFinsupp F ζ hζ M S U q)
    have hleft :
        (PiTensorProduct.map retract).comp
          (PiTensorProduct.map (fun q => localSamplingFinsupp F ζ hζ M S U q)) =
        LinearMap.id := by
      rw [← PiTensorProduct.map_comp]
      have hh : (fun q => (retract q).comp
        (localSamplingFinsupp F ζ hζ M S U q)) = fun q => LinearMap.id := by
        funext q
        have hk : (localSamplingFinsupp F ζ hζ M S U q).ker = ⊥ := by
          exact (LinearMap.ker_eq_bot (R := ℂ) (R₂ := ℂ)
            (M := localFixedLevel F ζ hζ M S U q)
            (M₂ := LocalCosets F ζ hζ M S U q →₀ Fiber F ζ hζ M S q)).mpr
              (localSamplingFinsupp_injective F ζ hζ M S U q)
        exact LinearMap.leftInverse_comp_of_inj (K := ℂ)
          (V := localFixedLevel F ζ hζ M S U q)
          (V' := LocalCosets F ζ hζ M S U q →₀ Fiber F ζ hζ M S q) hk
      rw [hh, PiTensorProduct.map_id]
    intro x y he
    have hh := congrArg (PiTensorProduct.map retract) he
    change ((PiTensorProduct.map _).comp (PiTensorProduct.map _)) x =
      ((PiTensorProduct.map _).comp (PiTensorProduct.map _)) y at hh
    simpa only [hleft, LinearMap.id_apply] using hh
  exact (Finsupp.linearEquivFunOnFinite ℂ (ProductFiber F ζ hζ M S)
    (CompactCosets F ζ hζ M S U)).injective.comp
      (PiTensorProduct.ofFinsuppEquiv.injective.comp hmap)

 theorem tensorCosetSampling_formula
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (x : PiTensorProduct ℂ (fun q => localFixedLevel F ζ hζ M S U q))
    (c : CompactCosets F ζ hζ M S U) :
    tensorCosetSampling F ζ hζ M S U x c =
      tensorEvaluation F ζ hζ M S
        (PiTensorProduct.mapIncl (fun q => localFixedLevel F ζ hζ M S U q) x)
        (fun q => ((c q).out : Cover F ζ hζ S q)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smul, PiTensorProduct.mapIncl, PiTensorProduct.map_tprod]
    change r • (tensorCosetSampling F ζ hζ M S U (PiTensorProduct.tprod ℂ x)) c =
      r • (tensorEvaluation F ζ hζ M S (PiTensorProduct.tprod ℂ (fun q => (x q).val))) _
    congr 1
    simp only [tensorCosetSampling, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      PiTensorProduct.map_tprod, PiTensorProduct.ofFinsuppEquiv_apply,
      Finsupp.linearEquivFunOnFinite_apply]
    change PiTensorProduct.tprod ℂ (fun q => localSamplingFinsupp F ζ hζ M S U q (x q) (c q)) = _
    simp only [localSamplingFinsupp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Finsupp.linearEquivFunOnFinite_symm_apply, localSampling]
    change _ = PiTensorProduct.map _ (PiTensorProduct.tprod ℂ _)
    rw [PiTensorProduct.map_tprod]
    rfl
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

 theorem fixedTensorEvaluation_injective
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    Function.Injective ((tensorEvaluation F ζ hζ M S).comp
      (PiTensorProduct.mapIncl (fun q => localFixedLevel F ζ hζ M S U q))) := by
  intro x y he
  apply tensorCosetSampling_injective F ζ hζ M S U
  funext c
  rw [tensorCosetSampling_formula, tensorCosetSampling_formula]
  exact congrFun he (fun q => ((c q).out : Cover F ζ hζ S q))

 theorem localFixedLevel_antitone
    (U V : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (hUV : ∀ q, U q ≤ V q) (q : S) :
    localFixedLevel F ζ hζ M S V q ≤ localFixedLevel F ζ hζ M S U q := by
  intro f hf j hj g
  exact hf j (hUV q hj) g

 def fixedTensorInclusion
    (U V : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (hUV : ∀ q, U q ≤ V q) :
    PiTensorProduct ℂ (fun q => localFixedLevel F ζ hζ M S V q) →ₗ[ℂ]
      PiTensorProduct ℂ (fun q => localFixedLevel F ζ hζ M S U q) :=
  PiTensorProduct.map (fun q => Submodule.inclusion
    (localFixedLevel_antitone F ζ hζ M S U V hUV q))

 theorem fixedTensorInclusion_comp
    (U V : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (hUV : ∀ q, U q ≤ V q) :
    (PiTensorProduct.mapIncl (fun q => localFixedLevel F ζ hζ M S U q)).comp
      (fixedTensorInclusion F ζ hζ M S U V hUV) =
        PiTensorProduct.mapIncl (fun q => localFixedLevel F ζ hζ M S V q) := by
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    fixedTensorInclusion, PiTensorProduct.mapIncl, PiTensorProduct.map_tprod,
    Submodule.inclusion_apply, Submodule.subtype_apply]

private theorem tensor_mem_local_fixed_level
    (x : PiTensorProduct ℂ (Source F ζ hζ M S)) :
    ∃ (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
      (y : PiTensorProduct ℂ (fun q => localFixedLevel F ζ hζ M S U q)),
      PiTensorProduct.mapIncl (fun q => localFixedLevel F ζ hζ M S U q) y = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    choose U hU using fun q => (x q).property.2
    have hx (q : S) : x q ∈ localFixedLevel F ζ hζ M S U q := by
      intro j hj g
      exact congrFun (hU q j hj) g
    refine ⟨U, c • PiTensorProduct.tprod ℂ (fun q => ⟨x q, hx q⟩), ?_⟩
    simp only [map_smul, PiTensorProduct.mapIncl, PiTensorProduct.map_tprod,
      Submodule.subtype_apply]
  | add x y hx hy =>
    obtain ⟨U, x', hx'⟩ := hx
    obtain ⟨V, y', hy'⟩ := hy
    let W : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q) := fun q => U q ⊓ V q
    have hWU : ∀ q, W q ≤ U q := fun q => inf_le_left
    have hWV : ∀ q, W q ≤ V q := fun q => inf_le_right
    refine ⟨W, fixedTensorInclusion F ζ hζ M S W U hWU x' +
      fixedTensorInclusion F ζ hζ M S W V hWV y', ?_⟩
    rw [map_add]
    change ((PiTensorProduct.mapIncl _).comp
      (fixedTensorInclusion F ζ hζ M S W U hWU)) x' +
      ((PiTensorProduct.mapIncl _).comp
        (fixedTensorInclusion F ζ hζ M S W V hWV)) y' = _
    rw [fixedTensorInclusion_comp, fixedTensorInclusion_comp, hx', hy']

 theorem tensorEvaluation_injective :
    Function.Injective (tensorEvaluation F ζ hζ M S) := by
  intro x y he
  obtain ⟨U, z, hz⟩ := tensor_mem_local_fixed_level F ζ hζ M S (x - y)
  have hzero : ((tensorEvaluation F ζ hζ M S).comp
      (PiTensorProduct.mapIncl (fun q => localFixedLevel F ζ hζ M S U q))) z = 0 := by
    rw [LinearMap.comp_apply, hz, map_sub, he]
    funext g
    exact sub_self ((tensorEvaluation F ζ hζ M S) y g)
  have hz0 : z = 0 := fixedTensorEvaluation_injective F ζ hζ M S U (by
    rw [hzero, map_zero])
  rw [hz0, map_zero] at hz
  exact sub_eq_zero.mp hz.symm

end DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteProducts.CovariantSlices
section







noncomputable section
open scoped TensorProduct
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.NativeScalarFiniteProductCovariantSlices
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
 def contractionMultilinear [DecidableEq ι] (q : ι) (l : ∀ i, V i →ₗ[ℂ] ℂ) : MultilinearMap (RingHom.id ℂ) V (V q) :=
  .mk' (fun x => (∏ i ∈ Finset.univ.erase q, l i (x i)) • x q)
    (by
    intro x i a b
    by_cases hi : i = q
    · subst i
      have hh (z : V q) : (∏ j ∈ Finset.univ.erase q, l j (Function.update x q z j)) = ∏ j ∈ Finset.univ.erase q, l j (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hh (a + b), hh a, hh b]
      simp only [Function.update_self, smul_add]
    · have hm : i ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      have hh (z : V i) : (∏ j ∈ Finset.univ.erase q, l j (Function.update x i z j)) =
          l i z * ∏ j ∈ (Finset.univ.erase q).erase i, l j (x j) := by
        rw [← Finset.mul_prod_erase _ _ hm]
        simp only [Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hh (a + b), hh a, hh b]
      simp only [Function.update_of_ne (Ne.symm hi), map_add, add_mul, add_smul]
    )
    (by
    intro x i c a
    by_cases hi : i = q
    · subst i
      have hh (z : V q) : (∏ j ∈ Finset.univ.erase q, l j (Function.update x q z j)) = ∏ j ∈ Finset.univ.erase q, l j (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hh (c • a), hh a]
      simp only [RingHom.id_apply, Function.update_self, smul_smul, mul_comm]
    · have hm : i ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      have hh (z : V i) : (∏ j ∈ Finset.univ.erase q, l j (Function.update x i z j)) =
          l i z * ∏ j ∈ (Finset.univ.erase q).erase i, l j (x j) := by
        rw [← Finset.mul_prod_erase _ _ hm]
        simp only [Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hh (c • a), hh a]
      simp only [Function.update_of_ne (Ne.symm hi), map_smul, RingHom.id_apply, smul_eq_mul, mul_assoc, mul_smul]
    )
 def contraction [DecidableEq ι] (q : ι) (l : ∀ i, V i →ₗ[ℂ] ℂ) := PiTensorProduct.lift (contractionMultilinear q l)
 theorem contraction_mapSingle [DecidableEq ι] (q : ι) (l : ∀ i, V i →ₗ[ℂ] ℂ) (A : V q →ₗ[ℂ] V q) (x : PiTensorProduct ℂ V) :
  contraction q l (PiTensorProduct.map (Function.update (fun i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q A) x) = A (contraction q l x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, PiTensorProduct.map_tprod, contraction, PiTensorProduct.lift.tprod, map_smul]
    change c • ((∏ i ∈ Finset.univ.erase q, l i (Function.update (fun i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q A i (x i))) • (Function.update (fun i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q A q (x q))) = _
    have hh : (∏ i ∈ Finset.univ.erase q, l i (Function.update (fun i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q A i (x i))) = ∏ i ∈ Finset.univ.erase q, l i (x i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi), LinearMap.id_apply]
    rw [hh, Function.update_self]
    change c • _ = c • A ((∏ i ∈ Finset.univ.erase q, l i (x i)) • x q)
    rw [map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

section Actual
open scoped NumberField
open NumberField
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Cover → Cover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Fiber → Fiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFiber → ProductFiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFunctions → ProductFunctions
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming productCovariance → productCovariance
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming localFixedLevel → localFixedLevel
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming localSampling → localSampling
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming LocalCosets → LocalCosets
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductFixedLevel renaming productFixedLevel → productFixedLevel
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

 def sliceFunction (q : S) (l : ∀ i : S, Fiber F ζ hζ M S i →ₗ[ℂ] ℂ)
    (g : ProductCover F ζ hζ S) (f : ProductFunctions F ζ hζ M S) :
    Cover F ζ hζ S q → Fiber F ζ hζ M S q :=
  fun a => contraction q l (f (Function.update g q a))

 theorem sliceFunction_covariant
    (q : S) (l : ∀ i : S, Fiber F ζ hζ M S i →ₗ[ℂ] ℂ)
    (g : ProductCover F ζ hζ S) (f : ProductFunctions F ζ hζ M S)
    (hf : f ∈ productCovariance F ζ hζ M S)
    (b : (M q.val).borel.B) (a : Cover F ζ hζ S q) :
    sliceFunction F ζ hζ M S q l g f (b * a) =
      KPLocalPrincipalSeries.inducingAction (M q.val).borel
        (M q.val).polarization .plus 0 b
        (sliceFunction F ζ hζ M S q l g f a) := by
  classical
  let bs : ∀ i : S, (M i.val).borel.B := Function.update (fun i => 1) q b
  have hg : (fun i => (bs i : Cover F ζ hζ S i) * Function.update g q a i) =
      Function.update g q (b * a) := by
    funext i
    by_cases hi : i = q
    · subst i
      simp [bs]
    · simp [bs, Function.update_of_ne hi]
  have hA : (fun i => KPLocalPrincipalSeries.inducingAction (M i.val).borel
      (M i.val).polarization .plus 0 (bs i)) =
      Function.update (fun i => LinearMap.id : ∀ i : S, Fiber F ζ hζ M S i →ₗ[ℂ] Fiber F ζ hζ M S i)
        q (KPLocalPrincipalSeries.inducingAction (M q.val).borel
          (M q.val).polarization .plus 0 b) := by
    funext i
    by_cases hi : i = q
    · subst i
      simp [bs]
    · simp [bs, Function.update_of_ne hi, map_one]
      rfl
  unfold sliceFunction
  rw [← hg, hf bs (Function.update g q a), hA]
  exact contraction_mapSingle (V := Fiber F ζ hζ M S) q l
    (KPLocalPrincipalSeries.inducingAction (M q.val).borel
      (M q.val).polarization .plus 0 b) (f (Function.update g q a))

 theorem sliceFunction_fixed
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (q : S) (l : ∀ i : S, Fiber F ζ hζ M S i →ₗ[ℂ] ℂ)
    (g : ProductCover F ζ hζ S) (f : productFixedLevel F ζ hζ M S U)
    (j : Cover F ζ hζ S q) (hj : j ∈ U q) (a : Cover F ζ hζ S q) :
    sliceFunction F ζ hζ M S q l g f.val (a * j) =
      sliceFunction F ζ hζ M S q l g f.val a := by
  let js : ProductCover F ζ hζ S := Function.update (fun i => 1) q j
  have hjs : ∀ i, js i ∈ U i := by
    intro i
    by_cases hi : i = q
    · subst i
      simpa [js] using hj
    · simp [js, Function.update_of_ne hi]
  have hg : Function.update g q a * js = Function.update g q (a * j) := by
    funext i
    by_cases hi : i = q
    · subst i
      simp [js]
    · simp [js, Function.update_of_ne hi]
  unfold sliceFunction
  rw [← hg, f.property.2 js hjs]

 def covariantSlice
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (q : S) (l : ∀ i : S, Fiber F ζ hζ M S i →ₗ[ℂ] ℂ)
    (g : ProductCover F ζ hζ S) (f : productFixedLevel F ζ hζ M S U) :
    localFixedLevel F ζ hζ M S U q := by
  let φ := sliceFunction F ζ hζ M S q l g f.val
  have hφ : ∀ j ∈ U q, ∀ a, φ (a * j) = φ a :=
    sliceFunction_fixed F ζ hζ M S U q l g f
  refine ⟨⟨φ, ?_⟩, hφ⟩
  refine ⟨sliceFunction_covariant F ζ hζ M S q l g f.val f.property.1, ?_⟩
  refine ⟨U q, ?_⟩
  intro j hj
  funext a
  exact hφ j hj a

private theorem covariantSlice_formula
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (q : S) (l : ∀ i : S, Fiber F ζ hζ M S i →ₗ[ℂ] ℂ)
    (g : ProductCover F ζ hζ S) (f : productFixedLevel F ζ hζ M S U)
    (a : Cover F ζ hζ S q) :
    (covariantSlice F ζ hζ M S U q l g f).val.val a =
      contraction q l (f.val (Function.update g q a)) := rfl

 theorem contractedColumn_mem_sampling_range
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (q : S) (l : ∀ i : S, Fiber F ζ hζ M S i →ₗ[ℂ] ℂ)
    (g : ProductCover F ζ hζ S) (f : productFixedLevel F ζ hζ M S U) :
    (fun c : LocalCosets F ζ hζ M S U q =>
      contraction q l (f.val (Function.update g q (c.out : Cover F ζ hζ S q)))) ∈
      (localSampling F ζ hζ M S U q).range := by
  refine LinearMap.mem_range.mpr ⟨covariantSlice F ζ hζ M S U q l g f, ?_⟩
  funext c
  exact covariantSlice_formula F ζ hζ M S U q l g f _

end Actual
end DedekindZetaZeroFree.NativeScalarFiniteProductCovariantSlices

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteProducts.FixedTensorSections
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.NativeScalarFiniteFixedTensorSection
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Cover → Cover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Fiber → Fiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFiber → ProductFiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFunctions → ProductFunctions
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation → tensorEvaluation
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation_covariant → tensorEvaluation_covariant
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming localFixedLevel → localFixedLevel
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming tensorCosetSampling → tensorCosetSampling
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming tensorCosetSampling_formula → tensorCosetSampling_formula
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming fixedTensorEvaluation_injective → fixedTensorEvaluation_injective
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming fixedTensorInclusion → fixedTensorInclusion
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming fixedTensorInclusion_comp → fixedTensorInclusion_comp
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductFixedLevel renaming productFixedLevel → productFixedLevel
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductFixedLevel renaming compactCosetSampling → compactCosetSampling
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductFixedLevel renaming compactCosetSampling_injective → compactCosetSampling_injective
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

 theorem fixedTensorEvaluation_mem
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (x : PiTensorProduct ℂ (fun q => localFixedLevel F ζ hζ M S U q)) :
    tensorEvaluation F ζ hζ M S
      (PiTensorProduct.mapIncl (fun q => localFixedLevel F ζ hζ M S U q) x) ∈
      productFixedLevel F ζ hζ M S U := by
  refine ⟨tensorEvaluation_covariant F ζ hζ M S _, ?_⟩
  intro j hj g
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, PiTensorProduct.mapIncl, PiTensorProduct.map_tprod]
    change c • PiTensorProduct.map _ (PiTensorProduct.tprod ℂ _) =
      c • PiTensorProduct.map _ (PiTensorProduct.tprod ℂ _)
    simp only [PiTensorProduct.map_tprod]
    congr 1
    congr 1
    funext q
    exact (x q).property (j q) (hj q) (g q)
  | add x y hx hy =>
    simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hx hy

 def fixedTensorSection
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    PiTensorProduct ℂ (fun q => localFixedLevel F ζ hζ M S U q) →ₗ[ℂ]
      productFixedLevel F ζ hζ M S U :=
  ((tensorEvaluation F ζ hζ M S).comp
    (PiTensorProduct.mapIncl (fun q => localFixedLevel F ζ hζ M S U q))).codRestrict
      (productFixedLevel F ζ hζ M S U) (fixedTensorEvaluation_mem F ζ hζ M S U)

private theorem fixedTensorSection_sampling
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    (compactCosetSampling F ζ hζ M S U).comp
      (fixedTensorSection F ζ hζ M S U) = tensorCosetSampling F ζ hζ M S U := by
  apply LinearMap.ext
  intro x
  funext c
  exact (tensorCosetSampling_formula F ζ hζ M S U x c).symm

 theorem fixedTensorSection_mem_range_iff
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (f : productFixedLevel F ζ hζ M S U) :
    f ∈ (fixedTensorSection F ζ hζ M S U).range ↔
      compactCosetSampling F ζ hζ M S U f ∈ (tensorCosetSampling F ζ hζ M S U).range := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    exact congrArg (fun A => A x) (fixedTensorSection_sampling F ζ hζ M S U).symm
  · rintro ⟨x, hx⟩
    refine ⟨x, compactCosetSampling_injective F ζ hζ M S U ?_⟩
    change ((compactCosetSampling F ζ hζ M S U).comp
      (fixedTensorSection F ζ hζ M S U)) x = _
    rw [fixedTensorSection_sampling]
    exact hx

end DedekindZetaZeroFree.NativeScalarFiniteFixedTensorSection

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteProducts.SamplingGeneration
section







noncomputable section
open scoped TensorProduct
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.NativeScalarFiniteSamplingGeneration
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductCovariantSlices renaming contraction → contraction
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductCovariantSlices renaming contractionMultilinear → contractionMultilinear
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductCovariantSlices renaming contraction_mapSingle → contraction_mapSingle

section Algebra
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
variable {κ : ι → Type} (b : ∀ i, Module.Basis (κ i) ℂ (V i))

private theorem contraction_coordinate (q : ι) (p : ∀ i, κ i)
    (x : PiTensorProduct ℂ V) :
    (b q).coord (p q) (contraction q (fun i => (b i).coord (p i)) x) =
      (Basis.piTensorProduct b).repr x p := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, contraction, PiTensorProduct.lift.tprod,
      Module.Basis.coord_apply, Basis.piTensorProduct_repr_tprod_apply,
      Finsupp.smul_apply, smul_eq_mul]
    change c * ((b q).repr ((∏ i ∈ Finset.univ.erase q, (b i).coord (p i) (x i)) • x q)) (p q) = _
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
  | add x y hx hy =>
    simpa only [map_add, Finsupp.add_apply] using congrArg₂ (· + ·) hx hy

include b in
private theorem mapSingle_eq_of_contractions (q : ι) (A : V q →ₗ[ℂ] V q)
    (x : PiTensorProduct ℂ V)
    (hx : ∀ p : ∀ i, κ i,
      A (contraction q (fun i => (b i).coord (p i)) x) =
        contraction q (fun i => (b i).coord (p i)) x) :
    PiTensorProduct.map (Function.update
      (fun _i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q A) x = x := by
  apply (Basis.piTensorProduct b).repr.injective
  ext p
  rw [← contraction_coordinate b q p, ← contraction_coordinate b q p,
    contraction_mapSingle, hx]

private theorem map_eq_of_mapSingle (A : ∀ i, V i →ₗ[ℂ] V i)
    (x : PiTensorProduct ℂ V)
    (hx : ∀ q, PiTensorProduct.map (Function.update
      (fun _i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q (A q)) x = x) :
    PiTensorProduct.map A x = x := by
  have h (s : Finset ι) :
      PiTensorProduct.map (fun i => if i ∈ s then A i else LinearMap.id) x = x := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ↓reduceIte, PiTensorProduct.map_id,
        LinearMap.id_apply]
    | @insert q s hq hs =>
      have he : (fun i => if i ∈ insert q s then A i else LinearMap.id) =
          fun i => (if i ∈ s then A i else LinearMap.id).comp
            (Function.update (fun _i => LinearMap.id : ∀ i, V i →ₗ[ℂ] V i) q (A q) i) := by
        funext i
        by_cases hi : i = q
        · subst i
          simp [hq]
        · simp [hi]
      rw [he, PiTensorProduct.map_comp, LinearMap.comp_apply, hx q, hs]
  simpa using h Finset.univ
end Algebra

section Functions
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ i, Fintype (C i)]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

 def functionTensorEquiv :
    PiTensorProduct ℂ (fun i => C i → V i) ≃ₗ[ℂ]
      ((∀ i, C i) → PiTensorProduct ℂ V) :=
  (PiTensorProduct.congr (fun i =>
    (Finsupp.linearEquivFunOnFinite ℂ (V i) (C i)).symm)).trans
    (PiTensorProduct.ofFinsuppEquiv.trans
      (Finsupp.linearEquivFunOnFinite ℂ (PiTensorProduct ℂ V) (∀ i, C i)))

 theorem functionTensorEquiv_formula
    (x : PiTensorProduct ℂ (fun i => C i → V i)) (c : ∀ i, C i) :
    functionTensorEquiv x c =
      PiTensorProduct.map (fun i => LinearMap.proj (c i)) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smul]
    change r • functionTensorEquiv (PiTensorProduct.tprod ℂ x) c = _
    simp only [functionTensorEquiv, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
      PiTensorProduct.map_tprod, PiTensorProduct.ofFinsuppEquiv_apply,
      Finsupp.linearEquivFunOnFinite_apply, Finsupp.linearEquivFunOnFinite_symm_apply,
      LinearMap.proj_apply]
  | add x y hx hy => simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hx hy

private theorem function_contraction_formula (q : ι)
    (l : ∀ i, V i →ₗ[ℂ] ℂ) (c : ∀ i, C i)
    (x : PiTensorProduct ℂ (fun i => C i → V i)) (a : C q) :
    contraction q (fun i => (l i).comp (LinearMap.proj (c i))) x a =
      contraction q l (functionTensorEquiv x (Function.update c q a)) := by
  rw [functionTensorEquiv_formula]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smul, PiTensorProduct.map_tprod, contraction, PiTensorProduct.lift.tprod]
    change r • ((∏ i ∈ Finset.univ.erase q, l i (x i (c i))) • x q a) =
      r • ((∏ i ∈ Finset.univ.erase q,
        l i (x i (Function.update c q a i))) • x q (Function.update c q a q))
    rw [Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  | add x y hx hy => simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hx hy
end Functions

section Actual
open scoped NumberField
open NumberField
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Cover → Cover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Fiber → Fiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFiber → ProductFiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFunctions → ProductFunctions
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation → tensorEvaluation
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming evaluation → evaluation
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming productCovariance → productCovariance
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation_covariant → tensorEvaluation_covariant
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation_smooth → tensorEvaluation_smooth
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming LocalCosets → LocalCosets
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming localCosets_finite → localCosets_finite
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming localFixedLevel → localFixedLevel
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming localSampling → localSampling
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming localSampling_injective → localSampling_injective
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming tensorCosetSampling → tensorCosetSampling
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming tensorCosetSampling_formula → tensorCosetSampling_formula
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductLocalFixedLevel renaming tensorEvaluation_injective → tensorEvaluation_injective
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductFixedLevel renaming productFixedLevel → productFixedLevel
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductFixedLevel renaming compactCosetSampling → compactCosetSampling
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductFixedLevel renaming productSection_mem_finite_level → productSection_mem_finite_level
open _root_.DedekindZetaZeroFree.NativeScalarFiniteProductCovariantSlices renaming contractedColumn_mem_sampling_range → contractedColumn_mem_sampling_range
open _root_.DedekindZetaZeroFree.NativeScalarFiniteFixedTensorSection renaming fixedTensorSection → fixedTensorSection
open _root_.DedekindZetaZeroFree.NativeScalarFiniteFixedTensorSection renaming fixedTensorSection_mem_range_iff → fixedTensorSection_mem_range_iff

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

local instance (q : S) : AddCommGroup (Source F ζ hζ M S q) :=
  FourierContinuation.SourceReconstruction.localPlusAdd F ζ hζ M (Sum.inr q.val)
local instance (q : S) : Module ℂ (Source F ζ hζ M S q) :=
  FourierContinuation.SourceReconstruction.localPlusModule F ζ hζ M (Sum.inr q.val)

local instance (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) (q : S) :
    Fintype (LocalCosets F ζ hζ M S U q) :=
  @Fintype.ofFinite _ (localCosets_finite F ζ hζ M S U q)

private theorem tensorSampling_eq_functionTensor
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (x : PiTensorProduct ℂ (fun q => localFixedLevel F ζ hζ M S U q)) :
    tensorCosetSampling F ζ hζ M S U x =
      functionTensorEquiv (PiTensorProduct.map (fun q => localSampling F ζ hζ M S U q) x) := by
  funext c
  rw [tensorCosetSampling_formula, functionTensorEquiv_formula]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smul, PiTensorProduct.mapIncl, PiTensorProduct.map_tprod]
    change r • PiTensorProduct.map
        (fun q => evaluation F ζ hζ M S q
          ((c q).out : Cover F ζ hζ S q))
        (PiTensorProduct.tprod ℂ (fun q => (x q).val)) = _
    simp only [PiTensorProduct.map_tprod]
    rfl
  | add x y hx hy => simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) hx hy

private theorem compactSampling_mem_tensorSampling
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q))
    (f : productFixedLevel F ζ hζ M S U) :
    compactCosetSampling F ζ hζ M S U f ∈ (tensorCosetSampling F ζ hζ M S U).range := by
  let sample q := localSampling F ζ hζ M S U q
  let retract q := LinearMap.leftInverse (K := ℂ) (sample q)
  have hleft q : (retract q).comp (sample q) = LinearMap.id :=
    LinearMap.leftInverse_comp_of_inj (K := ℂ)
      (LinearMap.ker_eq_bot.mpr (localSampling_injective F ζ hζ M S U q))
  let A q := (sample q).comp (retract q)
  have hfix q (v : LocalCosets F ζ hζ M S U q → Fiber F ζ hζ M S q)
      (hv : v ∈ (sample q).range) : A q v = v := by
    obtain ⟨w, rfl⟩ := hv
    change sample q (((retract q).comp (sample q)) w) = _
    rw [hleft, LinearMap.id_apply]
  let b q := Module.Basis.ofVectorSpace ℂ (Fiber F ζ hζ M S q)
  let B q := Pi.basis (fun _ : LocalCosets F ζ hζ M S U q => b q)
  let φ := compactCosetSampling F ζ hζ M S U f
  let x := functionTensorEquiv.symm φ
  have hx : functionTensorEquiv x = φ := LinearEquiv.apply_symm_apply _ _
  have hsingle q : PiTensorProduct.map (Function.update
      (fun i => LinearMap.id : ∀ i : S,
        (LocalCosets F ζ hζ M S U i → Fiber F ζ hζ M S i) →ₗ[ℂ]
        (LocalCosets F ζ hζ M S U i → Fiber F ζ hζ M S i)) q (A q)) x = x := by
    apply mapSingle_eq_of_contractions B q (A q) x
    intro p
    have hcoords : (fun i => (B i).coord (p i)) = fun i =>
        ((b i).coord (p i).2).comp (LinearMap.proj (p i).1) := by
      funext i
      ext v
      rfl
    rw [hcoords]
    apply hfix
    have hc := contractedColumn_mem_sampling_range F ζ hζ M S U q
      (fun i => (b i).coord (p i).2)
      (fun i => ((p i).1.out : Cover F ζ hζ S i)) f
    convert hc using 1
    funext a
    rw [function_contraction_formula, hx]
    change contraction q (fun i => (b i).coord (p i).2)
      (f.val (fun i => ((Function.update (fun i => (p i).1) q a i).out : Cover F ζ hζ S i))) = _
    apply congrArg (contraction q (fun i => (b i).coord (p i).2))
    apply congrArg f.val
    funext i
    by_cases hi : i = q
    · subst i
      simp
    · simp [hi]
  have hA : PiTensorProduct.map A x = x := map_eq_of_mapSingle A x hsingle
  refine ⟨PiTensorProduct.map retract x, ?_⟩
  rw [tensorSampling_eq_functionTensor]
  change functionTensorEquiv (((PiTensorProduct.map sample).comp (PiTensorProduct.map retract)) x) = φ
  rw [← PiTensorProduct.map_comp, hA, hx]

private theorem fixedTensorSection_surjective
    (U : ∀ q : S, OpenSubgroup (Cover F ζ hζ S q)) :
    Function.Surjective (fixedTensorSection F ζ hζ M S U) := by
  intro f
  exact (fixedTensorSection_mem_range_iff F ζ hζ M S U f).mpr
    (compactSampling_mem_tensorSampling F ζ hζ M S U f)

private theorem tensorEvaluation_surjective_sections
    (f : ProductFunctions F ζ hζ M S)
    (hcov : f ∈ productCovariance F ζ hζ M S)
    (hf : SmoothVector KPLocalPrincipalSeries.vectorRightTranslation f) :
    ∃ x : PiTensorProduct ℂ (Source F ζ hζ M S),
      tensorEvaluation F ζ hζ M S x = f := by
  obtain ⟨U, hU, _⟩ := productSection_mem_finite_level F ζ hζ M S f hcov hf
  obtain ⟨x, hx⟩ := fixedTensorSection_surjective F ζ hζ M S U ⟨f, hU⟩
  refine ⟨PiTensorProduct.mapIncl (fun q => localFixedLevel F ζ hζ M S U q) x, ?_⟩
  exact congrArg Subtype.val hx

 def productSections : Submodule ℂ (ProductFunctions F ζ hζ M S) where
  carrier := { f | f ∈ productCovariance F ζ hζ M S ∧
    SmoothVector KPLocalPrincipalSeries.vectorRightTranslation f }
  zero_mem' := ⟨(productCovariance F ζ hζ M S).zero_mem,
    (mem_smoothSubmodule _ _).mp (Submodule.zero_mem _)⟩
  add_mem' := by
    intro f h hf hh
    exact ⟨(productCovariance F ζ hζ M S).add_mem hf.1 hh.1,
      (mem_smoothSubmodule _ _).mp (Submodule.add_mem _
        ((mem_smoothSubmodule _ _).mpr hf.2) ((mem_smoothSubmodule _ _).mpr hh.2))⟩
  smul_mem' := by
    intro c f hf
    exact ⟨(productCovariance F ζ hζ M S).smul_mem c hf.1,
      (mem_smoothSubmodule _ _).mp (Submodule.smul_mem _ c
        ((mem_smoothSubmodule _ _).mpr hf.2))⟩

 def actualTensorSections :
    PiTensorProduct ℂ (Source F ζ hζ M S) →ₗ[ℂ] productSections F ζ hζ M S :=
  (tensorEvaluation F ζ hζ M S).codRestrict (productSections F ζ hζ M S)
    (fun x => ⟨tensorEvaluation_covariant F ζ hζ M S x,
      tensorEvaluation_smooth F ζ hζ M S x⟩)

 theorem actualTensorSections_bijective :
    Function.Bijective (actualTensorSections F ζ hζ M S) := by
  constructor
  · intro x y h
    exact tensorEvaluation_injective F ζ hζ M S (congrArg Subtype.val h)
  · intro f
    obtain ⟨x, hx⟩ := tensorEvaluation_surjective_sections F ζ hζ M S f.val
      f.property.1 f.property.2
    exact ⟨x, Subtype.ext hx⟩

end Actual
end DedekindZetaZeroFree.NativeScalarFiniteSamplingGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarFiberSmoothInverse
section






section

noncomputable section
open scoped NumberField Classical NNReal
namespace DedekindZetaZeroFree.KPActualReflectionData.ScalarFiberInverse
open KPGlobalResidualConstruction
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local notation "E" => KPGlobalTorusFunctionData.E F ζ hζ
local notation "Q" => KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ

 theorem half_ne_zero (t : E) : KPGlobalTorusFunctionData.deltaHalf F ζ hζ t ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ t)))

 theorem half_mul (t u : E) :
    KPGlobalTorusFunctionData.deltaHalf F ζ hζ (t*u) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ t * KPGlobalTorusFunctionData.deltaHalf F ζ hζ u := by
  simp [KPGlobalTorusFunctionData.deltaHalf, map_mul, Units.val_mul, NNReal.coe_mul,
    Real.sqrt_mul (show (0 : ℝ) ≤ ((KPGlobalTorusFunctionData.delta F ζ hζ t : ℝ≥0) : ℝ) by positivity),
    Complex.ofReal_mul]

private theorem half_one : KPGlobalTorusFunctionData.deltaHalf F ζ hζ (1 : E) = 1 := by
  simp [KPGlobalTorusFunctionData.deltaHalf]

 theorem scalar_torus_covariance (h : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q)
    (r : (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).H) (g : G F ζ hζ) : h.val (r.val.val * g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val * ((KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character r : ℂ) * h.val g := by
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 := (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  simpa only [hn, mul_one] using h.property r 0 g

def fiber (h : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q) (g : G F ζ hζ) :
    RationalFiber F ζ hζ :=
  ⟨fun t => (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * h.val (t.val * g), by
    intro r t
    dsimp only
    rw [Subgroup.coe_mul, mul_assoc, scalar_torus_covariance, half_mul]
    field_simp [half_ne_zero F ζ hζ r.val, half_ne_zero F ζ hζ t]
    change (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) * h.val (t.val*g) =
      h.val (t.val*g) * (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ)
    ring⟩

 theorem fiber_covariance (h : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q)
    (t : E) (x : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ) (u : E) :
    (fiber F ζ hζ h ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g)).val u =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ t *
        (fiber F ζ hζ h g).val (u*t) := by
  have hN : ∀ (a : KPGlobalTorusFunctionData.Adeles F) (g : G F ζ hζ),
      h.val (KPGlobalTorusFunctionData.N F ζ hζ a * g) = h.val g := by
    intro a g
    simpa [half_one F ζ hζ] using h.property (1 : (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).H) a g
  have he : (u.val * t.val) * KPGlobalTorusFunctionData.N F ζ hζ x * g =
      KPGlobalTorusFunctionData.N F ζ hζ ((KPGlobalTorusFunctionData.p F ζ hζ (u*t)).val * x) *
        ((u*t).val * g) := by
    have hc := ActualBorelRetraction.torus_conjugates_root F ζ hζ (u*t) x
    calc
      _ = ((u*t).val * KPGlobalTorusFunctionData.N F ζ hζ x * (u*t).val⁻¹) * ((u*t).val*g) := by
        rw [Subgroup.coe_mul]
        group
      _ = _ := by rw [hc]
  change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ u)⁻¹ * h.val
    (u.val * ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g)) = _
  rw [← mul_assoc, ← mul_assoc, he, hN]
  change _ = KPGlobalTorusFunctionData.deltaHalf F ζ hζ t *
    ((KPGlobalTorusFunctionData.deltaHalf F ζ hζ (u*t))⁻¹ * h.val ((u*t).val*g))
  rw [half_mul]
  field_simp [half_ne_zero F ζ hζ u, half_ne_zero F ζ hζ t]

end DedekindZetaZeroFree.KPActualReflectionData.ScalarFiberInverse

end

end

section

noncomputable section
open scoped NumberField Classical NNReal Topology
namespace DedekindZetaZeroFree.KPActualReflectionData.SmoothScalarInverse
open KPGlobalResidualConstruction
open ScalarFiberInverse
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local notation "E" => KPGlobalTorusFunctionData.E F ζ hζ
local notation "Q" => KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ

private theorem rational_arch_character (z : KPGlobalTorusFunctionData.TorusArch F) :
    ∃ r : (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).H,
      r.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z ∧
      ((KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character r : ℂ) =
        KPGlobalTorusBorelNormTwistTransport.normPower F ζ hζ (1/6) r.val := by
  obtain ⟨h, he, hc⟩ := ActualRaisingGeometry.source_arch_chart_character F ζ hζ z
  have hz : KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0 =
      KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ :=
    KPContFlatSourceRecipe.sourcePolarization_zero F ζ hζ
  let r : (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).H :=
    ⟨h.val, by rw [← hz]; exact h.property⟩
  refine ⟨r, he, ?_⟩
  have hchar : (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character r =
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character h := by
    have general (P₁ P₂ : KPGlobalTorusFunctionData.Polarization F ζ hζ)
        (he : P₂ = P₁) (h : P₂.H) :
        P₁.character ⟨h.val, by rw [← he]; exact h.property⟩ = P₂.character h := by
      cases he
      rfl
    exact general _ _ hz h
  rw [hchar, hc]
  change (((KPGlobalCenterRationalCharacter.nu F ζ hζ h.val : ℝ≥0) : ℝ) : ℂ) = _
  rw [KPGlobalCenterRationalCharacter.nu_formula]
  change ((((KPGlobalTorusFunctionData.delta F ζ hζ h.val : ℝ≥0) : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ) = _
  have hd : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ h.val : ℝ≥0) : ℝ)) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero (KPGlobalTorusFunctionData.delta F ζ hζ h.val)))
  rw [Real.rpow_def_of_pos hd, Complex.ofReal_exp]
  simp only [KPGlobalTorusBorelNormTwistTransport.normPower, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  congr 1
  change _ = (1/6 : ℂ) * (Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ h.val : ℝ≥0) : ℝ)) : ℂ)
  push_cast
  ring

theorem rational_fiber_archSmooth (f : RationalFiber F ζ hζ) :
    f ∈ KPGlobalTorusFunctionData.ArchSmooth
      (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).H
      (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character.toMonoidHom
      (KPGlobalTorusFunctionData.torusArchChart F ζ hζ)
      (KPGlobalTorusFunctionData.torusArchDomain F) := by
  intro t
  have he : (fun z => f.val (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z * t)) =
      fun z => KPGlobalTorusBorelNormTwistTransport.normPower F ζ hζ (1/6)
        (KPGlobalTorusFunctionData.torusArchChart F ζ hζ z) * f.val t := by
    funext z
    obtain ⟨r, hr, hc⟩ := rational_arch_character F ζ hζ z
    rw [← hr, f.property r t]
    change ((KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ).character r : ℂ) * _ = _
    rw [hc]
  rw [he]
  have hs := KPGlobalTorusBorelNormTwistTransport.normPowerArchSmooth_of_chart_formula F ζ hζ
    (KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula F ζ hζ) (1/6)
  simpa using (show ContDiffOn ℝ (⊤ : ℕ∞) _ _ from hs (1 : E)).mul contDiffOn_const

theorem fiber_mem_smoothUnion
    (h : KPGlobalTorusFunctionData.BorelFunctions F ζ hζ Q)
    (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (hJ : ∀ g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
      h.val (g * j.val) = h.val g) (g : G F ζ hζ) :
    fiber F ζ hζ h g ∈ KPGlobalTorusFunctionData.TorusSmoothUnion F ζ hζ Q := by
  obtain ⟨U,hc,hconj⟩ :=
    KPGlobalTorusBorelTwistCompatibilityBorelInduction.UniformFiberLevel.exists_compact_conjugate_torus_level F ζ hζ J g
  apply (le_iSup (fun U => KPGlobalTorusFunctionData.TorusSmoothLevel F ζ hζ Q U) U)
  constructor
  · exact rational_fiber_archSmooth F ζ hζ _
  · intro t
    apply Subtype.ext
    funext u
    have hd := KPGlobalTorusBorelNormTwistTransport.delta_compact_subgroup F ζ hζ _ hc t
    have hhalf : KPGlobalTorusFunctionData.deltaHalf F ζ hζ t.val = 1 := by
      simp [KPGlobalTorusFunctionData.deltaHalf, hd]
    have hmul : KPGlobalTorusFunctionData.deltaHalf F ζ hζ (u * t.val) =
        KPGlobalTorusFunctionData.deltaHalf F ζ hζ u := by
      simp [KPGlobalTorusFunctionData.deltaHalf, map_mul, hd]
    change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ (u*t.val))⁻¹ * h.val ((u*t.val).val*g) =
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ u)⁻¹ * h.val (u.val*g)
    rw [hmul, Subgroup.coe_mul]
    have hm : (u.val*t.val.val)*g = (u.val*g)*(g⁻¹*t.val.val*g) := by group
    rw [hm, hJ _ ⟨_, hconj t⟩]

end DedekindZetaZeroFree.KPActualReflectionData.SmoothScalarInverse

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.BorelRationalFibers
section







noncomputable section
open scoped Classical NumberField NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPLiteralRaw
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def inducedBorel (f : Functions F ζ hζ) (hf : Induced F ζ hζ 0 f) :
    KPGlobalTorusFunctionData.BorelFunctions F ζ hζ
      (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ) :=
  ⟨f, by
    intro r x g
    have hd : KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val =
        KPGlobalExceptionalParameter.realLogPower
          (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1/2 : ℂ) := by
      unfold KPGlobalTorusFunctionData.deltaHalf KPGlobalExceptionalParameter.realLogPower
      have hδ : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) := by
        exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hδ, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    change f ((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val *
        (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) * f g
    simpa only [add_zero, hd] using hf.2 r x g⟩

def inducedRationalFiber (f : Functions F ζ hζ) (hf : Induced F ζ hζ 0 f)
    (g : KPLiteralRaw.G F ζ hζ) : ↥(smoothRationalFiber F ζ hζ) := by
  refine ⟨KPActualReflectionData.ScalarFiberInverse.fiber F ζ hζ (inducedBorel A f hf) g, ?_⟩
  obtain ⟨J,hJ⟩ := hf.1.2.2
  exact KPActualReflectionData.SmoothScalarInverse.fiber_mem_smoothUnion
    F ζ hζ (inducedBorel A f hf) J (fun a j => hJ a j.val j.property) g

@[simp] theorem inducedRationalFiber_apply (f : Functions F ζ hζ)
    (hf : Induced F ζ hζ 0 f) (g : KPLiteralRaw.G F ζ hζ)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    (inducedRationalFiber A f hf g).val.val t =
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * f (t.val * g) := rfl

theorem inducedRationalFiber_one (f : Functions F ζ hζ)
    (hf : Induced F ζ hζ 0 f) (g : KPLiteralRaw.G F ζ hζ) :
    (inducedRationalFiber A f hf g).val.val 1 = f g := by
  rw [inducedRationalFiber_apply]
  simp [KPGlobalTorusFunctionData.deltaHalf]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.InducedVectors
section






noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPActualReflectionData.ScalarFiberInverse renaming fiber_covariance → fiber_covariance
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false

def inducedVector (f : Functions F ζ hζ) (hf : Induced F ζ hζ 0 f) :
    KPGlobalTorusBorelTwistCompatibility.InducedFunctions F ζ hζ
      (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ) :=
  ⟨inducedRationalFiber A f hf, by
    intro t x g
    apply Subtype.ext
    apply Subtype.ext
    funext u
    exact fiber_covariance F ζ hζ (inducedBorel A f hf) t x g u⟩

@[simp] theorem inducedVector_apply (f : Functions F ζ hζ) (hf : Induced F ζ hζ 0 f)
    (g : G F ζ hζ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    ((inducedVector A f hf).val g).val.val t =
      (KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * f (t.val * g) := rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ProductSections.ScalarCovariance
section







noncomputable section
open scoped Classical NumberField NNReal
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages KPGlobalTorusPeriodizationInverse
open KPLiteralScalarHCFiniteInsertion KPLiteralScalarHCFiniteCharacter KPLiteralScalarHCFiniteBorel
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance] KPGlobalTorusPeriodizationInverse.modelTopology

def originalProductFiber (f : Functions F ζ hζ) (hf : KPLiteralRaw.Induced F ζ hζ 0 f)
    (g : G F ζ hζ) : ProductSmooth F ζ hζ P :=
  averaging F ζ hζ P (inducedRationalFiber A f hf g)

def originalProductScalar (f : Functions F ζ hζ) (hf : KPLiteralRaw.Induced F ζ hζ 0 f) :
    Functions F ζ hζ := fun g => (originalProductFiber A P f hf g).val.val 1

theorem originalProductFiber_covariance (f : Functions F ζ hζ)
    (hf : KPLiteralRaw.Induced F ζ hζ 0 f)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) (g : G F ζ hζ) :
    originalProductFiber A P f hf ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x)*g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ t •
      KPGlobalTorusPeriodizationInverse.rightAction F ζ hζ
        (KPGlobalTorusPeriodizationInverse.productModel F ζ hζ P) t (originalProductFiber A P f hf g) := by
  have h := (inducedVector A f hf).property t x g
  unfold originalProductFiber
  change averaging F ζ hζ P ((inducedVector A f hf).val _) = _
  rw [h,map_smul,averaging_intertwines]
  rfl

theorem originalProductScalar_borel (f : Functions F ζ hζ)
    (hf : KPLiteralRaw.Induced F ζ hζ 0 f)
    (b : KPGlobalProductPolarizationCharacter.B F ζ hζ P.localData)
    (x : KPAdeles F) (g : G F ζ hζ) :
    originalProductScalar A P f hf ((b.val.val * KPGlobalTorusFunctionData.N F ζ hζ x)*g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val *
        (KPGlobalProductPolarizationCharacter.lambdaB F ζ hζ P.localData P.adjustment b : ℂ) *
        originalProductScalar A P f hf g := by
  unfold originalProductScalar
  rw [originalProductFiber_covariance]
  change KPGlobalTorusFunctionData.deltaHalf F ζ hζ b.val *
    (originalProductFiber A P f hf g).val.val (1*b.val) = _
  rw [one_mul]
  have h := (originalProductFiber A P f hf g).val.property b 1
  change (originalProductFiber A P f hf g).val.val (b.val*1) = _ at h
  rw [mul_one] at h
  rw [h]
  exact (mul_assoc _ _ _).symm

theorem originalProductScalar_root (f : Functions F ζ hζ)
    (hf : KPLiteralRaw.Induced F ζ hζ 0 f) (x : KPAdeles F) (g : G F ζ hζ) :
    originalProductScalar A P f hf (KPGlobalTorusFunctionData.N F ζ hζ x*g) =
      originalProductScalar A P f hf g := by
  simpa [KPGlobalTorusFunctionData.deltaHalf] using
    originalProductScalar_borel A P f hf 1 x g

theorem originalProductScalar_finite_polarized (f : Functions F ζ hζ)
    (hf : KPLiteralRaw.Induced F ζ hζ 0 f) (q : KPFinitePlace F)
    (a : (C.polarization q).L.comap (C.canonical q).heisenberg.π) (g : G F ζ hζ) :
    originalProductScalar A P f hf ((finiteInsertion F ζ hζ q a.val.val).val*g) =
      KPLocalPrincipalSeries.deltaHalf (C.canonical q).borel ((C.canonical q).borel.torus a.val) *
        ((C.polarization q).ωL a : ℂ) * originalProductScalar A P f hf g := by
  obtain ⟨b,x,hb,hs,hx,ha,hd⟩ := polarized_torus_lift F ζ hζ P C q a
  have h := originalProductScalar_borel A P f hf b 0 g
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  rw [hn,mul_one,hb,hd,lambdaB_single_finite_heisenberg F ζ hζ P C q b x a hs hx ha] at h
  exact h

theorem originalProductScalar_finite_borel (f : Functions F ζ hζ)
    (hf : KPLiteralRaw.Induced F ζ hζ 0 f) (q : KPFinitePlace F)
    (b : (C.canonical q).borel.B)
    (hb : (C.canonical q).heisenberg.π ((C.canonical q).borel.retract b) ∈ (C.polarization q).L)
    (g : G F ζ hζ) :
    originalProductScalar A P f hf ((finiteInsertion F ζ hζ q b.val).val*g) =
      KPLocalPrincipalSeries.deltaHalf (C.canonical q).borel b *
        ((C.polarization q).ωL ⟨(C.canonical q).borel.retract b,hb⟩ : ℂ) *
        originalProductScalar A P f hf g := by
  obtain ⟨u,hu⟩ := finiteInsertion_canonical_borel F ζ hζ q (C.canonical q) b
  rw [hu,mul_assoc,originalProductScalar_root]
  simpa only [← canonical_borel_half_torus F ζ hζ q (C.canonical q) b] using
    originalProductScalar_finite_polarized A P C f hf q
      ⟨(C.canonical q).borel.retract b,hb⟩ g
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ProductSections.HarishChandraCompatibility
section







noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages KPGlobalTorusBorelTwistCompatibility
open KPLiteralScalarHCExtraction
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance] KPGlobalTorusPeriodizationInverse.modelTopology
local instance (Q : Polarization F ζ hζ) : TopologicalSpace (KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ Q) :=
  inducedTopology F ζ hζ Q

theorem originalProductFiber_HC (K : Subgroup (KPLiteralRaw.G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K)
    (g : KPLiteralRaw.G F ζ hζ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    (originalProductFiber A P (f.val 0) (f.property.1 0) g).val.val t =
      ((productHCSection F ζ hζ K hK P f).val.val g).val.val t := by
  have hz : (normTwist F ζ hζ (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ) 0).symm
      ((zeroHCSection F ζ hζ K hK f).val.val g) =
      inducedRationalFiber A (f.val 0) (f.property.1 0) g := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    rw [normTwist_inverse_formula,zeroHCSection_fiber]
    simp only [normPower,neg_zero,zero_mul,Complex.exp_zero,one_mul]
    rfl
  change _ = ((borelQ F ζ hζ P 0 (zeroHCSection F ζ hζ K hK f)).val.val g).val.val t
  rw [borelQ_fiberwise]
  change _ = (normTwist F ζ hζ (KPGlobalTorusBorelTwistCompatibility.productModel F ζ hζ P) 0
    (KPGlobalTorusPeriodizationInverse.averaging F ζ hζ P
      ((normTwist F ζ hζ (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ) 0).symm
        ((zeroHCSection F ζ hζ K hK f).val.val g)))).val.val t
  rw [normTwist_formula,hz]
  simp only [normPower,zero_mul,Complex.exp_zero,one_mul]
  rfl

theorem originalProductScalar_HC (K : Subgroup (KPLiteralRaw.G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    originalProductScalar A P (f.val 0) (f.property.1 0) = productHCScalar F ζ hζ K hK P f := by
  funext g
  exact originalProductFiber_HC A P K hK f g 1
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.RationalFiberRecovery
section







noncomputable section
open scoped NumberField Classical NNReal
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
open KPGlobalTorusPeriodizationInverse hiding productModel
attribute [local instance] KPGlobalTorusPeriodizationInverse.modelTopology
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
private theorem deltaHalf_ne_zero (e : KPGlobalTorusFunctionData.E F ζ hζ) :
    KPGlobalTorusFunctionData.deltaHalf F ζ hζ e ≠ 0 := by
  have hd : (0:ℝ) < ((KPGlobalTorusFunctionData.delta F ζ hζ e : ℝ≥0) : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne'

theorem inducedRationalFiber_core (x : RestrictedTensorSimple.Core
    (Plus A P C) (plusReference A P C) (bad A P C)) (g : Raw A) :
    inducedRationalFiber A (quotientCoreEvaluator A P C x)
      (quotientCoreEvaluator_induced A P C x)
      (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) =
      PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F ζ hζ P
        (rawCoreFiber A P C g x) := by
  apply Subtype.ext
  apply Subtype.ext
  funext e
  obtain ⟨u,t,a,d,ht,hp,he⟩ := EisensteinReferenceSections.TorusNorms.raw_lifts F ζ hζ e
  change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e)⁻¹ *
    quotientCoreValue A P C x (e.val * scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) = _
  rw [← he, ← map_mul, ← map_mul, quotientCoreValue_raw, rawCoreValue_fiber,
    rawCoreFiber_torus A P C x u g t a d (fun _ => 0) e ht hp he]
  rw [map_smul,map_smul]
  change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ e)⁻¹ *
    ((KPGlobalTorusFunctionData.deltaHalf F ζ hζ e *
      ((KPGlobalCenterRationalCharacter.nu F ζ hζ e : ℝ≥0) : ℂ)) *
      ((untwistRational F ζ hζ).symm (unitaryPeriodization F ζ hζ P
        (rightAction F ζ hζ (productModel F ζ hζ P) e (rawCoreFiber A P C g x)))).val.val 1) =
    ((untwistRational F ζ hζ).symm (unitaryPeriodization F ζ hζ P
      (rawCoreFiber A P C g x))).val.val e
  rw [unitaryPeriodization_intertwines,retwistRational_formula,rightAction_formula,
    one_mul,retwistRational_formula]
  simp only [map_one,Units.val_one,NNReal.coe_one,Complex.ofReal_one,one_mul]
  simp only [← mul_assoc,inv_mul_cancel₀ (deltaHalf_ne_zero A e),one_mul]

theorem originalProductScalar_core (x : RestrictedTensorSimple.Core
    (Plus A P C) (plusReference A P C) (bad A P C)) (g : Raw A) :
    originalProductScalar A P (quotientCoreEvaluator A P C x)
      (quotientCoreEvaluator_induced A P C x)
      (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) =
        (rawCoreFiber A P C g x).val.val 1 := by
  unfold originalProductScalar originalProductFiber
  rw [inducedRationalFiber_core]
  change (averaging F ζ hζ P ((untwistRational F ζ hζ).symm
    (unitaryPeriodization F ζ hζ P (rawCoreFiber A P C g x)))).val.val 1 = _
  change (averaging F ζ hζ P ((untwistRational F ζ hζ).symm
    ((untwistRational F ζ hζ) (periodization F ζ hζ P
      ((untwistProduct F ζ hζ P).symm (rawCoreFiber A P C g x)))))).val.val 1 = _
  rw [ContinuousLinearEquiv.symm_apply_apply,averaging_periodization,retwistProduct_formula]
  simp only [map_one,Units.val_one,NNReal.coe_one,Complex.ofReal_one,one_mul]

theorem originalProductScalar_injective
    (f h : Functions F ζ hζ) (hf : KPLiteralRaw.Induced F ζ hζ 0 f)
    (hh : KPLiteralRaw.Induced F ζ hζ 0 h)
    (he : originalProductScalar A P f hf = originalProductScalar A P h hh) : f = h := by
  funext g
  have hp : originalProductFiber A P f hf g = originalProductFiber A P h hh g := by
    apply Subtype.ext
    apply Subtype.ext
    funext e
    have h1 := congrArg (fun v : ProductSmooth F ζ hζ P => v.val.val 1)
      (originalProductFiber_covariance A P f hf e 0 g)
    have h2 := congrArg (fun v : ProductSmooth F ζ hζ P => v.val.val 1)
      (originalProductFiber_covariance A P h hh e 0 g)
    have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
      (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
    simp only [hN,mul_one] at h1 h2
    change originalProductScalar A P f hf (e.val*g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ e * (originalProductFiber A P f hf g).val.val (1*e) at h1
    change originalProductScalar A P h hh (e.val*g) =
      KPGlobalTorusFunctionData.deltaHalf F ζ hζ e * (originalProductFiber A P h hh g).val.val (1*e) at h2
    rw [one_mul] at h1 h2
    exact mul_left_cancel₀ (deltaHalf_ne_zero A e) (h1.symm.trans ((congrFun he _).trans h2))
  have hi := congrArg (periodization F ζ hζ P) hp
  change periodization F ζ hζ P (averaging F ζ hζ P _) =
    periodization F ζ hζ P (averaging F ζ hζ P _) at hi
  rw [periodization_averaging,periodization_averaging] at hi
  have hv := congrArg (fun v : ↥(KPGlobalResidualConstruction.smoothRationalFiber F ζ hζ) => v.val.val 1) hi
  simpa only [inducedRationalFiber_one] using hv
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteProducts.ScalarizationCovariance
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Cover → Cover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Fiber → Fiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming Source → Source
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductCover → ProductCover
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFiber → ProductFiber
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming ProductFunctions → ProductFunctions
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming productCovariance → productCovariance
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation → tensorEvaluation
open _root_.DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation renaming tensorEvaluation_slot_action → tensorEvaluation_slot_action

local notation "Coordinates" => KPLiteralTensor.KernelAndHCRange.PointwiseKernel.tensorEvaluation

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))

 def fiberEvaluation (q : S) (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val) :
    Fiber F ζ hζ M S q →ₗ[ℂ] ℂ where
  toFun v := v.val t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

 def scalarization : ProductFunctions F ζ hζ M S →ₗ[ℂ]
    (ProductCover F ζ hζ S → ℂ) where
  toFun f g := Coordinates (fun q => fiberEvaluation F ζ hζ M S q 1) (f g)
  map_add' f h := by
    funext g
    exact map_add (Coordinates (fun q => fiberEvaluation F ζ hζ M S q 1)) (f g) (h g)
  map_smul' c f := by
    funext g
    exact map_smul (Coordinates (fun q => fiberEvaluation F ζ hζ M S q 1)) c (f g)

private theorem fiberEvaluation_torus_action (q : S)
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val)
    (v : Fiber F ζ hζ M S q) :
    fiberEvaluation F ζ hζ M S q 1
      (KPLocalPrincipalSeries.inducingAction (M q.val).borel
        (M q.val).polarization .plus 0
        ((M q.val).borel.torus t) v) =
      KPLocalPrincipalSeries.deltaHalf (M q.val).borel
        ((M q.val).borel.torus t) * fiberEvaluation F ζ hζ M S q t v := by
  change KPLocalPrincipalSeries.inducingScalar (M q.val).borel 0
    ((M q.val).borel.torus t) *
    v.val (1 * (M q.val).borel.retract ((M q.val).borel.torus t)) = _
  rw [(M q.val).borel.retract_torus]
  simp [KPLocalPrincipalSeries.inducingScalar, KPLocalPrincipalSeries.normPower,
    fiberEvaluation]

open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.PointwiseKernel renaming tensorEvaluation_map → tensorEvaluation_map

 theorem coordinates_scaled
    (c : ∀ _q : S, ℂ) (l : ∀ q : S, Fiber F ζ hζ M S q →ₗ[ℂ] ℂ)
    (v : ProductFiber F ζ hζ M S) :
    Coordinates (fun q => c q • l q) v = (∏ q, c q) * Coordinates l v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    simp only [map_smul,
      KPLiteralTensor.KernelAndHCRange.PointwiseKernel.tensorEvaluation,
      PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib]
    ring
  | add v w hv hw => simp only [map_add, hv, hw, mul_add]

private theorem scalarization_torus
    (f : ProductFunctions F ζ hζ M S) (hf : f ∈ productCovariance F ζ hζ M S)
    (t : ∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val)
    (g : ProductCover F ζ hζ S) :
    scalarization F ζ hζ M S f
      (fun q => (M q.val).borel.torus (t q) * g q) =
      (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel
        ((M q.val).borel.torus (t q))) *
      Coordinates (fun q => fiberEvaluation F ζ hζ M S q (t q)) (f g) := by
  change Coordinates _ (f _) = _
  rw [hf, tensorEvaluation_map]
  have he : (fun q => (fiberEvaluation F ζ hζ M S q 1).comp
        (KPLocalPrincipalSeries.inducingAction (M q.val).borel
          (M q.val).polarization .plus 0
          ((M q.val).borel.torus (t q)))) =
      fun q => KPLocalPrincipalSeries.deltaHalf (M q.val).borel
        ((M q.val).borel.torus (t q)) •
          fiberEvaluation F ζ hζ M S q (t q) := by
    funext q
    ext v
    exact fiberEvaluation_torus_action F ζ hζ M S q (t q) v
  rw [he, coordinates_scaled]

 theorem deltaHalf_ne_zero (q : S) (b : (M q.val).borel.B) :
    KPLocalPrincipalSeries.deltaHalf (M q.val).borel b ≠ 0 := by
  exact Complex.exp_ne_zero _

 theorem scalarization_recovery
    (f : ProductFunctions F ζ hζ M S) (hf : f ∈ productCovariance F ζ hζ M S)
    (t : ∀ q : S, KPLocalExceptionalConstruction.actualTorus F ζ hζ q.val)
    (g : ProductCover F ζ hζ S) :
    Coordinates (fun q => fiberEvaluation F ζ hζ M S q (t q)) (f g) =
      (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel
        ((M q.val).borel.torus (t q)))⁻¹ *
      scalarization F ζ hζ M S f
        (fun q => (M q.val).borel.torus (t q) * g q) := by
  rw [scalarization_torus F ζ hζ M S f hf, inv_mul_cancel_left₀]
  exact Finset.prod_ne_zero_iff.mpr fun q _ => deltaHalf_ne_zero F ζ hζ M S q _

 theorem scalarization_injective
    (f h : ProductFunctions F ζ hζ M S)
    (hf : f ∈ productCovariance F ζ hζ M S)
    (hh : h ∈ productCovariance F ζ hζ M S)
    (he : scalarization F ζ hζ M S f = scalarization F ζ hζ M S h) : f = h := by
  funext g
  apply sub_eq_zero.mp
  apply KPLiteralTensor.KernelAndHCRange.PointwiseKernel.tensor_evaluations_separate
    (fun q t => fiberEvaluation F ζ hζ M S q t)
  · intro q v hv
    apply Subtype.ext
    funext t
    exact hv t
  · intro t
    rw [map_sub, scalarization_recovery F ζ hζ M S f hf,
      scalarization_recovery F ζ hζ M S h hh, he, sub_self]

private theorem fiberEvaluation_borel_action (q : S)
    (b : (M q.val).borel.B) (v : Fiber F ζ hζ M S q) :
    fiberEvaluation F ζ hζ M S q 1
      (KPLocalPrincipalSeries.inducingAction (M q.val).borel
        (M q.val).polarization .plus 0 b v) =
      KPLocalPrincipalSeries.deltaHalf (M q.val).borel b *
        fiberEvaluation F ζ hζ M S q ((M q.val).borel.retract b) v := by
  change KPLocalPrincipalSeries.inducingScalar (M q.val).borel 0 b *
    v.val (1 * (M q.val).borel.retract b) = _
  simp [KPLocalPrincipalSeries.inducingScalar, KPLocalPrincipalSeries.normPower,
    fiberEvaluation]

private theorem fiberEvaluation_polarized_borel_action (q : S)
    (b : (M q.val).borel.B)
    (hb : (M q.val).heisenberg.π ((M q.val).borel.retract b) ∈
      (M q.val).polarization.L)
    (v : Fiber F ζ hζ M S q) :
    fiberEvaluation F ζ hζ M S q 1
      (KPLocalPrincipalSeries.inducingAction (M q.val).borel
        (M q.val).polarization .plus 0 b v) =
      (KPLocalPrincipalSeries.deltaHalf (M q.val).borel b *
        ((M q.val).polarization.ωL
          ⟨(M q.val).borel.retract b, hb⟩ : ℂ)) *
        fiberEvaluation F ζ hζ M S q 1 v := by
  rw [fiberEvaluation_borel_action]
  have hv := v.property ⟨(M q.val).borel.retract b, hb⟩ 1
  simp only [mul_one] at hv
  change _ * v.val ((M q.val).borel.retract b) = _ * v.val 1
  rw [hv, mul_assoc]
  rfl

 theorem scalarization_polarized_borel
    (f : ProductFunctions F ζ hζ M S) (hf : f ∈ productCovariance F ζ hζ M S)
    (b : ∀ q : S, (M q.val).borel.B)
    (hb : ∀ q, (M q.val).heisenberg.π ((M q.val).borel.retract (b q)) ∈
      (M q.val).polarization.L)
    (g : ProductCover F ζ hζ S) :
    scalarization F ζ hζ M S f (fun q => b q * g q) =
      (∏ q, KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q) *
        ((M q.val).polarization.ωL
          ⟨(M q.val).borel.retract (b q), hb q⟩ : ℂ)) *
      scalarization F ζ hζ M S f g := by
  change Coordinates _ (f _) = _
  rw [hf, tensorEvaluation_map]
  have he : (fun q => (fiberEvaluation F ζ hζ M S q 1).comp
        (KPLocalPrincipalSeries.inducingAction (M q.val).borel
          (M q.val).polarization .plus 0 (b q))) =
      fun q => (KPLocalPrincipalSeries.deltaHalf (M q.val).borel (b q) *
        ((M q.val).polarization.ωL
          ⟨(M q.val).borel.retract (b q), hb q⟩ : ℂ)) •
          fiberEvaluation F ζ hζ M S q 1 := by
    funext q
    ext v
    exact fiberEvaluation_polarized_borel_action F ζ hζ M S q (b q) (hb q) v
  rw [he, coordinates_scaled]
  rfl

private theorem scalarization_right_stabilizer
    (f : ProductFunctions F ζ hζ M S)
    (J : OpenSubgroup (ProductCover F ζ hζ S))
    (hJ : ∀ a ∈ J, KPLocalPrincipalSeries.vectorRightTranslation a f = f) :
    ∀ a ∈ J, KPLocalPrincipalSeries.vectorRightTranslation a
      (scalarization F ζ hζ M S f) = scalarization F ζ hζ M S f := by
  intro a ha
  funext g
  exact congrArg (Coordinates (fun q => fiberEvaluation F ζ hζ M S q 1))
    (congrFun (hJ a ha) g)

 theorem scalarization_smooth
    (f : ProductFunctions F ζ hζ M S)
    (hf : SmoothVector KPLocalPrincipalSeries.vectorRightTranslation f) :
    SmoothVector KPLocalPrincipalSeries.vectorRightTranslation
      (scalarization F ζ hζ M S f) := by
  obtain ⟨J, hJ⟩ := hf
  exact ⟨J, scalarization_right_stabilizer F ζ hζ M S f J hJ⟩

 theorem scalarization_tensor_pure (x : ∀ q : S, Source F ζ hζ M S q)
    (g : ProductCover F ζ hζ S) :
    scalarization F ζ hζ M S (tensorEvaluation F ζ hζ M S (PiTensorProduct.tprod ℂ x)) g =
      ∏ q, ((x q).val (g q)).val 1 := by
  change Coordinates _ (PiTensorProduct.map _ (PiTensorProduct.tprod ℂ x)) = _
  simp [PiTensorProduct.map_tprod,
    KPLiteralTensor.KernelAndHCRange.PointwiseKernel.tensorEvaluation,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, fiberEvaluation]
  rfl

 theorem scalarization_tensor_slot_action
    (q : S) (a : Cover F ζ hζ S q)
    (x : PiTensorProduct ℂ (Source F ζ hζ M S)) (g : ProductCover F ζ hζ S) :
    scalarization F ζ hζ M S
      (tensorEvaluation F ζ hζ M S
        (PiTensorProduct.map (Function.update
          (fun _j => LinearMap.id : ∀ j : S, Source F ζ hζ M S j →ₗ[ℂ] Source F ζ hζ M S j)
          q (KPLocalPrincipalSeries.IPlus (M q.val).borel
            (M q.val).polarization a)) x)) g =
    scalarization F ζ hζ M S (tensorEvaluation F ζ hζ M S x)
      (g * Function.update (fun j : S => (1 : Cover F ζ hζ S j)) q a) := by
  exact congrArg (Coordinates (fun j => fiberEvaluation F ζ hζ M S j 1))
    (tensorEvaluation_slot_action F ζ hζ M S q a x g)

end DedekindZetaZeroFree.NativeScalarFiniteProductScalarTransitivity

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FinitePlaces.RootCovarianceAndTameRank
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open scoped NumberField Classical TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

def finiteTrace (q : KPFinitePlace F) : Multiplicative (q.adicCompletion F) →ₜ* ℂˣ where
  toFun t := Circle.toUnits (localFiniteCharacter F q t.toAdd)
  map_one' := by simp
  map_mul' := by intro x y; simp [AddChar.map_add_eq_mul]
  continuous_toFun := by
    have hc : Continuous (Circle.toUnits : Circle → ℂˣ) := by
      rw [Units.continuous_iff]
      constructor
      · exact continuous_subtype_val
      · change Continuous (fun z : Circle => (z : ℂ)⁻¹)
        exact continuous_subtype_val.inv₀ (fun z : Circle => Circle.coe_ne_zero z)
    exact hc.comp ((continuous_localFiniteCharacter F q).comp continuous_toAdd)

@[simp] theorem finiteTrace_coe (q : KPFinitePlace F) (t : Multiplicative (q.adicCompletion F)) :
    (finiteTrace (F := F) q t : ℂ) = (localFiniteCharacter F q t.toAdd : ℂ) := rfl

theorem finiteTrace_ne_one (q : KPFinitePlace F) :
    (finiteTrace (F := F) q).toMonoidHom ≠ 1 := by
  intro h
  apply one_ne_zero (α := q.adicCompletion F)
  apply (localFiniteCharacter_nondegenerate F q 1).mp
  intro z
  have he := congrArg (fun χ : Multiplicative (q.adicCompletion F) →* ℂˣ =>
    (χ (Multiplicative.ofAdd z) : ℂ)) h
  apply Subtype.ext
  change (localFiniteCharacter F q z : ℂ) = 1 at he
  simpa only [one_mul, Circle.coe_one] using he

namespace TensorActions

theorem core_rational_root (D : TensorActions R N) (x) (t : F) (g : Group R) :
    D.coreMap x (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (algebraMap F (KPAdeles F) t) * g) = D.coreMap x g := by
  rw [← KPLiteralExceptionalResidue.rationalLift_unipotent]
  exact (D.toTensorHC.same_residue x).2.2.1 _ _

theorem finite_period_translate (D : TensorActions R N)
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (g : Group R) :
    fourier R D.sources.dq (D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q, hq⟩
        (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
          q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
          (D.finiteData q).haar (D.finiteData q).haar_integer
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q, hq⟩)))))) g =
    fourier R D.sources.dq (D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (PiTensorProduct.tprod ℂ x)))
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)) := by
  have _hi := D.toTensorHC.integrable
    (RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ x))
    (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a))
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with t
  rw [D.finite_intertwining q a s hq x, mul_assoc]

theorem finite_slice_root (D : TensorActions R N)
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (t : q.adicCompletion F) (b : actualLocal R D.finiteData (Sum.inr q)) :
    (coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s).toLinearMap x ⟨Sum.inr q, hq⟩
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
        (D.finiteData q).haar (D.finiteData q).haar_integer
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) b) =
      (localFiniteCharacter F q t : ℂ) *
        (coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s).toLinearMap x ⟨Sum.inr q, hq⟩ b := by
  let i : s.val := ⟨Sum.inr q, hq⟩
  let y := Function.update x i b
  let c := RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ y)
  have he := D.finite_period_translate s y q hq
    (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) 1
  have hu : Function.update y i
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
        (D.finiteData q).haar (D.finiteData q).haar_integer
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) (y i)) =
      Function.update x i
      (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
        q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
        (D.finiteData q).haar (D.finiteData q).haar_integer
        (KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t) b) := by
    simp [y]
  change fourier R D.sources.dq (D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
    (PiTensorProduct.tprod ℂ (Function.update x i _)))) 1 =
      (localFiniteCharacter F q t : ℂ) * fourier R D.sources.dq (D.coreMap c) 1
  rw [← hu]
  unfold KPPGLLocalCover.N at he ⊢
  dsimp only [i] at hu ⊢
  rw [he, one_mul, finite_root_injection]
  letI := D.sources.quotientHaar
  have h := fourier_left_root D.sources.dq (D.coreMap c) (D.core_rational_root c)
    (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t) 1 (D.toTensorHC.integrable c 1)
  have ht : adelicTraceQuotientCharacter F (QuotientAddGroup.mk
      (KPRationalAdelicSplitting.localAdele F (Sum.inr q) t)) = localFiniteCharacter F q t :=
    (adelicTraceQuotientCharacter_mk F _).trans (adelicTraceCharacter_finite_single F q t)
  simpa only [ht, mul_one, c] using h

def finiteWhittaker (D : TensorActions R N) (q : KPFinitePlace F) :
    Submodule ℂ (actualLocal R D.finiteData (Sum.inr q) →ₗ[ℂ] ℂ) :=
  RootEquivariantMaps
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
      q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
      (D.finiteData q).haar (D.finiteData q).haar_integer)
    (KPLocalJacquetImage.root (D.finiteData q).inducing.borel)
    (finiteTrace (F := F) q).toMonoidHom ℂ

theorem sliceLine_le_finiteWhittaker (D : TensorActions R N) (q : KPFinitePlace F) :
    D.toTensorHC.sliceLine (Sum.inr q) ≤ D.finiteWhittaker q := by
  apply Submodule.span_le.mpr
  rintro l ⟨s, x, hq, rfl⟩
  intro t b
  have hroot : KPLocalJacquetImage.root (D.finiteData q).inducing.borel t =
      KPPGLLocalCover.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) t.toAdd :=
    ((D.finiteData q).inducing.openCell (D.finiteData q).inducing.polarization).upper_eq t.toAdd
  rw [hroot]
  exact D.finite_slice_root s x q hq t.toAdd b

theorem finite_slice_rank_le_one_of_tame (D : TensorActions R N) (q : KPFinitePlace F)
    (ht : (3 : (ValuativeRel.valuation (q.adicCompletion F)).integer) ∉
      IsLocalRing.maximalIdeal (ValuativeRel.valuation (q.adicCompletion F)).integer) :
    Module.rank ℂ (D.toTensorHC.sliceLine (Sum.inr q)) ≤ 1 := by
  exact (Submodule.rank_mono (D.sliceLine_le_finiteWhittaker q)).trans
    (ExteriorWhittakerValues.ActualWhittaker.rank_le_one F R.A.zeta12 R.A.primitive_zeta12
      q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
      (D.finiteData q).haar (D.finiteData q).haar_integer ht
      (finiteTrace (F := F) q) (finiteTrace_ne_one q))

end TensorActions
end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.TameFinite.RankOneSlices
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.TensorActions
open MomentSources KPLocalExceptionalConstruction
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem finite_slice_rank_le_one_tame (D : TensorActions R N) (q : KPFinitePlace F)
    (ht : (3 : (valuation (LocalField F q)).integer) ∉
      IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer) :
    Module.rank ℂ (D.toTensorHC.sliceLine (Sum.inr q)) ≤ 1 :=
  D.finite_slice_rank_le_one_of_tame q ht

end DedekindZetaZeroFree.FourierContinuation.TensorActions

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.ProfileInsertionAndDescent
section








noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical TensorProduct
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.ActualKirillov
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair KPKirillovGenuineSectionCharts
open KPKirillovProjectorGerms KPKirillovOrbitMapFaithful
open KPWildCompactProjectorKirillov.Intrinsic

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : KPFinitePlace F)
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

abbrev action := actualCanonicalImageRepresentation F ζ hζ q S P μ hμ

abbrev phase := KPKirillovOrbitMapFaithful.ψ F q
abbrev coefficient := J F ζ hζ q (action F ζ hζ q S P μ hμ)

theorem phase_eq_finiteTrace : phase F q = (finiteTrace (F := F) q).toMonoidHom := by
  apply MonoidHom.ext
  intro t
  change Circle.toUnits (localFiniteCharacter F q (1 * t.toAdd)) =
    Circle.toUnits (localFiniteCharacter F q t.toAdd)
  rw [one_mul]

variable (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)

end DedekindZetaZeroFree.FourierContinuation.ActualKirillov

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FinitePlaces.RankBoundAwayFromThree
section






noncomputable section
open scoped NumberField Classical Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation

theorem three_unit_of_not_mem (F : Type) [Field F] [NumberField F]
    (q : KPFinitePlace F) (hq : (3 : 𝓞 F) ∉ q.asIdeal) :
    IsUnit (3 : (valuation (q.adicCompletion F)).integer) := by
  have hv : valuation (q.adicCompletion F) (3 : q.adicCompletion F) = 1 := by
    letI : (Valued.v : Valuation (q.adicCompletion F)
        (WithZero (Multiplicative ℤ))).Compatible := Valuation.Compatible.ofValuation _
    rw [← (ValuativeRel.isEquiv (Valued.v : Valuation (q.adicCompletion F)
      (WithZero (Multiplicative ℤ))) (valuation (q.adicCompletion F))).eq_one_iff_eq_one]
    have he := q.valuedAdicCompletion_eq_valuation (K := F) (3 : 𝓞 F)
    have hn := (q.valuation_eq_one_iff_notMem (K := F) (r := (3 : 𝓞 F))).mpr hq
    simpa only [map_ofNat] using he.trans hn
  apply (Valuation.integer.integers (valuation (q.adicCompletion F))).isUnit_iff_valuation_eq_one.mpr
  simpa only [map_ofNat] using hv

theorem three_not_mem_maximalIdeal_of_not_mem (F : Type) [Field F] [NumberField F]
    (q : KPFinitePlace F) (hq : (3 : 𝓞 F) ∉ q.asIdeal) :
    (3 : (valuation (q.adicCompletion F)).integer) ∉
      IsLocalRing.maximalIdeal (valuation (q.adicCompletion F)).integer := by
  have hu := three_unit_of_not_mem F q hq
  simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hu

namespace TensorActions
open MomentSources
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem finite_slice_rank_le_one_of_three_not_mem (D : TensorActions R N)
    (q : KPFinitePlace F) (hq : (3 : 𝓞 F) ∉ q.asIdeal) :
    Module.rank ℂ (D.toTensorHC.sliceLine (Sum.inr q)) ≤ 1 :=
  D.finite_slice_rank_le_one_tame q (three_not_mem_maximalIdeal_of_not_mem F q hq)
end TensorActions
end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.WhittakerProfileRank
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation.ActualKirillov
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair KPKirillovGenuineSectionCharts KPKirillovProjectorGerms
open KPKirillovOrbitMapFaithful

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : KPFinitePlace F)
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)
  (s : Sections F ζ hζ q m (phase F q) ℂ)

end DedekindZetaZeroFree.FourierContinuation.ActualKirillov

namespace DedekindZetaZeroFree.FourierContinuation.TensorActions
open MomentSources KPLocalExceptionalConstruction KPLocalStoneVonNeumann
open KPLocalPrincipalSeries KPRankOneShellRepair KPKirillovGenuineSectionCharts
open KPKirillovOrbitMapFaithful
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

theorem sliceLine_le_intrinsicWhittaker (D : TensorActions R N) (q : KPFinitePlace F) :
    D.toTensorHC.sliceLine (Sum.inr q) ≤
      RootEquivariantMaps
        (ActualKirillov.action F R.A.zeta12 R.A.primitive_zeta12 q
          (D.finiteData q).inducing (D.finiteData q).inducing.polarization
          (D.finiteData q).haar (D.finiteData q).haar_integer)
        (KPLocalSmoothRepresentation.upperRoot F R.A.zeta12 R.A.primitive_zeta12 q)
        (ActualKirillov.phase F q) ℂ := by
  rw [ActualKirillov.phase_eq_finiteTrace]
  have hn : KPLocalJacquetImage.root (D.finiteData q).inducing.borel =
      KPLocalSmoothRepresentation.upperRoot F R.A.zeta12 R.A.primitive_zeta12 q := by
    ext t
    exact ((D.finiteData q).inducing.openCell
      (D.finiteData q).inducing.polarization).upper_eq t
  simpa only [finiteWhittaker, hn] using D.sliceLine_le_finiteWhittaker q

end DedekindZetaZeroFree.FourierContinuation.TensorActions

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.FinitePlaces.FaithfulTensorInsertion
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation

section Algebra
variable {I : Type*} [Fintype I] [DecidableEq I]
  (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

end Algebra

open MomentSources
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

namespace TensorHC

def slotFunction (D : TensorHC R N) (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) (i : s.val) :
    actualLocal R D.finiteData i →ₗ[ℂ] Functions R :=
  D.coreMap.comp ((RestrictedTensorSimple.stageInclusion _ D.references D.bad s).comp
    ((PiTensorProduct.tprod ℂ).toLinearMap x i))

@[simp] theorem slotFunction_apply (D : TensorHC R N)
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) (i : s.val)
    (b : actualLocal R D.finiteData i) :
    D.slotFunction s x i b = D.coreMap (RestrictedTensorSimple.stageInclusion _
      D.references D.bad s (PiTensorProduct.tprod ℂ (Function.update x i b))) := rfl

end TensorHC

namespace TensorDetected

theorem reference_ne_zero (D : TensorDetected R N) (p : KPHilbert.Place F)
    (hp : p ∉ D.bad) : D.references p ≠ 0 := by
  obtain ⟨l, _, _, hl⟩ := D.exists_detected_slice p
  intro hz
  exact hl hp (by rw [hz, map_zero])

end TensorDetected
end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FinitePlaces.CoefficientRankBound
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation.TensorActions
open MomentSources
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

theorem finite_slice_rank_le_one_of_coefficient_rank (D : TensorActions R N)
    (q : KPFinitePlace F)
    (hJ : Module.rank ℂ (ActualKirillov.coefficient F R.A.zeta12 R.A.primitive_zeta12 q
      (D.finiteData q).inducing (D.finiteData q).inducing.polarization
      (D.finiteData q).haar (D.finiteData q).haar_integer) ≤ 1) :
    Module.rank ℂ (D.toTensorHC.sliceLine (Sum.inr q)) ≤ 1 := by
  exact (Submodule.rank_mono (D.sliceLine_le_intrinsicWhittaker q)).trans
    (ExteriorWhittakerValues.ActualWhittaker.equivariant_rank_le_one_of_coinvariant_rank_le_one
      _ _ _ hJ)

end DedekindZetaZeroFree.FourierContinuation.TensorActions

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.InjectiveTensorInsertion
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentInsertion
open MomentSources
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def filler (D : TensorDetected R N) (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ j : s.val, actualLocal R D.finiteData j) :
    ∀ p, actualLocal R D.finiteData p :=
  fun p => if hp : p ∈ s.val then x ⟨p,hp⟩ else D.references p

def insertion (D : TensorDetected R N) (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ j : s.val, actualLocal R D.finiteData j)
    (t : Finset (KPHilbert.Place F)) (ht : t ⊆ s.val) :=
  D.coreMap.comp ((RestrictedTensorSimple.stageInclusion _ D.references D.bad s).comp
    (RestrictedTensorSimple.insert (actualLocal R D.finiteData) (filler D s x) t s.val ht))

theorem insertion_injective (D : TensorDetected R N) (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ j : s.val, actualLocal R D.finiteData j)
    (hx : ∀ j, x j ≠ 0) (t : Finset (KPHilbert.Place F)) (ht : t ⊆ s.val) :
    Function.Injective (insertion D s x t ht) := by
  have he : ∀ p ∉ (∅ : Finset (KPHilbert.Place F)), filler D s x p ≠ 0 := by
    intro p _
    by_cases hp : p ∈ s.val
    · simpa [filler,hp] using hx ⟨p,hp⟩
    · simpa [filler,hp] using D.reference_ne_zero p (fun hb => hp (s.property hb))
  exact D.core_injective.comp ((RestrictedTensorSimple.stageInclusion_injective _
    D.references D.bad D.reference_ne_zero s).comp
      (RestrictedTensorSimple.insert_injective _ (filler D s x) ∅ he
        ⟨t,Finset.empty_subset t⟩ ⟨s.val,Finset.empty_subset s.val⟩ ht))

theorem insertion_pure (D : TensorDetected R N) (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ j : s.val, actualLocal R D.finiteData j)
    (t : Finset (KPHilbert.Place F)) (ht : t ⊆ s.val)
    (y : ∀ j : t, actualLocal R D.finiteData j) :
    insertion D s x t ht (PiTensorProduct.tprod ℂ y) =
      D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
        (PiTensorProduct.tprod ℂ (fun j : s.val =>
          if h : j.val ∈ t then y ⟨j.val,h⟩ else x j))) := by
  simp only [insertion,LinearMap.comp_apply,RestrictedTensorSimple.insert_pure]
  congr 3
  funext j
  by_cases hj : j.val ∈ t
  · simp [hj]
  · simp [hj,filler,j.property]

end DedekindZetaZeroFree.FourierContinuation.WildCurrentInsertion

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Tensors.SphericalReferences
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open scoped NumberField Classical TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance currentDetectedSphericalPlaceDecidable : DecidableEq (KPHilbert.Place F) := Classical.decEq _

namespace TensorDetected

theorem finite_not_bad (D : TensorDetected R N) (q : KPFinitePlace F)
    (hq : q ∉ R.A.Sf) : Sum.inr q ∉ D.bad := by
  intro h
  rcases (D.bad_exact _).mp h with ⟨w, hw⟩ | ⟨p, hp, hps⟩
  · cases hw
  · cases hp
    exact hq hps

theorem reference_compact_fixed (D : TensorDetected R N) (q : KPFinitePlace F)
    (hq : q ∉ R.A.Sf)
    (k : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (hk : k ∈ KPAdelicCoverRestrictedProduct.compact F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
      q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
      (D.finiteData q).haar (D.finiteData q).haar_integer
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) k)
      (D.references (Sum.inr q)) = D.references (Sum.inr q) := by
  obtain ⟨v, hv⟩ := D.detected
  obtain ⟨s, x, hs, hx⟩ := D.selected_frozen_stage v
  have hqs : Sum.inr q ∉ s.val := by
    rw [hs]
    exact D.finite_not_bad q hq
  let t : RestrictedTensorSimple.Level D.bad :=
    ⟨insert (Sum.inr q) s.val, s.property.trans (Finset.subset_insert _ _)⟩
  let y : ∀ j : t.val, actualLocal R D.finiteData j :=
    fun j => if h : j.val ∈ s.val then x ⟨j.val, h⟩ else D.references j
  let i : t.val := ⟨Sum.inr q, Finset.mem_insert_self _ _⟩
  have hy : y i = D.references (Sum.inr q) := by simp [y, i, hqs]
  have htrans : RestrictedTensorSimple.stageInclusion _ D.references D.bad t (PiTensorProduct.tprod ℂ y) =
      D.selected v := by
    rw [hx, ← RestrictedTensorSimple.insert_pure (actualLocal R D.finiteData)
      D.references s.val t.val (Finset.subset_insert _ _) x]
    exact Module.DirectLimit.of_f
  let a := KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
    q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
    (D.finiteData q).haar (D.finiteData q).haar_integer
    (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) k)
  have hcore : RestrictedTensorSimple.stageInclusion _ D.references D.bad t
      (PiTensorProduct.tprod ℂ (Function.update y i (a (y i)))) =
        RestrictedTensorSimple.stageInclusion _ D.references D.bad t (PiTensorProduct.tprod ℂ y) := by
    apply D.core_injective
    funext g
    rw [D.finite_intertwining q k t i.property y g, htrans, D.selected_eq]
    exact theta_exterior_spherical D.realization v q hq k hk g
  have htensor : PiTensorProduct.tprod ℂ (Function.update y i (a (y i))) =
      PiTensorProduct.tprod ℂ y :=
    RestrictedTensorSimple.stageInclusion_injective (actualLocal R D.finiteData)
      D.references D.bad D.reference_ne_zero t hcore
  have hnonzero : PiTensorProduct.tprod ℂ y ≠ 0 := by
    intro hz
    apply hv
    have he : D.coreMap (D.selected v) = 0 := by
      rw [← htrans, hz, map_zero, map_zero]
    rw [← D.selected_eq, he]
    simp [MomentSources.fourier]
  have he := pure_tensor_update_cancel y hnonzero i (a (y i)) htensor
  simpa only [hy] using he

def spherical (D : TensorDetected R N) : TensorSpherical R N where
  toTensorDetected := D
  spherical_reference q hq :=
    ⟨D.reference_ne_zero _ (D.finite_not_bad q hq), D.reference_compact_fixed q hq⟩

@[simp] theorem spherical_toTensorDetected (D : TensorDetected R N) :
    D.spherical.toTensorDetected = D := rfl

end TensorDetected
end DedekindZetaZeroFree.FourierContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.TensorRealization.ExteriorSphericalVectors
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem tensorSpherical_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (prior : Nonempty (TensorDetected R N)) :
    Nonempty (TensorSpherical R N) := by
  obtain ⟨D⟩ := prior
  exact ⟨D.spherical⟩
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.Wild.TameExteriorLines
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentTameExterior
open MomentSources
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

def tameSlot (p : KPHilbert.Place F) : Prop :=
  match p with
  | Sum.inl _ => False
  | Sum.inr q => (3 : 𝓞 F) ∉ q.asIdeal

theorem tame_line_finrank (D : TensorDetected R N)
    (p : KPHilbert.Place F) (hp : tameSlot p) :
    Module.finrank ℂ (D.toTensorHC.sliceLine p) = 1 := by
  obtain ⟨l,hl,hn⟩ := D.exists_nonzero_slice p
  apply line_finrank_one _ _ l hl hn
  cases p with
  | inl w => exact hp.elim
  | inr q => exact D.toTensorActions.finite_slice_rank_le_one_of_three_not_mem q hp

end DedekindZetaZeroFree.FourierContinuation.WildCurrentTameExterior

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.Jacquet.SmoothGenuineAction
section








noncomputable section

set_option maxHeartbeats 200000
set_option maxRecDepth 4096

namespace DedekindZetaZeroFree.KPWildCompactProjectorKirillov.ActualInput

open scoped NumberField TensorProduct Classical
open NumberField IsDedekindDomain

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

variable (v : HeightOneSpectrum (RingOfIntegers F))

abbrev standardCharacter := KPKirillovOrbitMapFaithful.ψ F v

theorem standardCharacter_properties :
    IsLocallyConstant (standardCharacter F v) ∧ standardCharacter F v ≠ 1 ∧
    Continuous (standardCharacter F v) ∧
    ∀ b, ‖((standardCharacter F v b : ℂˣ) : ℂ)‖ = 1 := by
  have hlc : IsLocallyConstant (standardCharacter F v) := by
    change IsLocallyConstant (fun x : Multiplicative (v.adicCompletion F) =>
      Circle.toUnits (localFiniteCharacter F v (1 * x.toAdd)))
    simpa only [one_mul, Function.comp_def] using
      ((isLocallyConstant_localFiniteCharacter F v).comp_continuous
        (show Continuous (Multiplicative.toAdd : Multiplicative (v.adicCompletion F) → _)
          from continuous_id)).comp Circle.toUnits
  refine ⟨hlc, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Algebra.trace_surjective
      ℚ_[PlaceTraceAdapter.prime F v] (v.adicCompletion F)
      (((PlaceTraceAdapter.prime F v).1 : ℚ)⁻¹ : ℚ_[PlaceTraceAdapter.prime F v])
    intro h
    have he := congrArg (fun χ => (χ (Multiplicative.ofAdd x) : ℂ)) h
    have hc : localFiniteCharacter F v x = 1 := by
      apply Subtype.ext
      simpa [standardCharacter, KPKirillovOrbitMapFaithful.ψ,
        KPKirillovProjectorGerms.frequencyCharacter] using he
    apply rationalPadicCharacter_inv_prime_ne_one (PlaceTraceAdapter.prime F v)
    simpa only [localFiniteCharacter_apply, PlaceTraceAdapter.trace, hx] using hc
  · apply Continuous.of_coeHom_comp
    change Continuous (fun x : Multiplicative (v.adicCompletion F) =>
      (localFiniteCharacter F v (1 * x.toAdd) : ℂ))
    simpa only [one_mul] using
      (show Continuous (fun x : Multiplicative (v.adicCompletion F) =>
        (localFiniteCharacter F v x.toAdd : ℂ)) from continuous_subtype_val.comp ((continuous_localFiniteCharacter F v).comp
        (show Continuous (Multiplicative.toAdd : Multiplicative (v.adicCompletion F) → _)
          from continuous_id)))
  · intro b
    exact Circle.norm_coe _

variable (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F v m)

end DedekindZetaZeroFree.KPWildCompactProjectorKirillov.ActualInput

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.Wild.MirabolicEmbedding
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.WildActualMirabolic
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPRankOneShellRepair
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
abbrev rho := actualCanonicalImageRepresentation F ζ hζ q S P μ hμ

theorem image_smooth (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    KPKirillovFiniteBallProjectors.IsSmooth F ζ hζ q m (rho F ζ hζ q S P μ hμ) := by
  unfold KPKirillovFiniteBallProjectors.IsSmooth
  change @SmoothRepresentation _ _ _ (KPPGLLocalCover.finiteTopology F ζ hζ q m) _ _ _
  rw [KPPGLLocalCover.finiteTopology_independent F ζ hζ q m
    (KPAdelicCoverRestrictedProduct.depth F ζ hζ q) hm
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)]
  exact actualCanonicalImage_smooth F ζ hζ q S P μ hμ

theorem image_genuine :
    KPLocalSmoothRepresentation.genuine F ζ hζ q (rho F ζ hζ q S P μ hμ) := by
  intro e v
  exact actualCanonicalImage_ordinary_genuine F ζ hζ q S P μ hμ e v

abbrev Jacquet := KPKirillovOrbitMapFaithful.J F ζ hζ q (rho F ζ hζ q S P μ hμ)

def embedding (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    (KPKirillovGenuineSectionCharts.Sections F ζ hζ q m
      (KPKirillovOrbitMapFaithful.ψ F q) ℂ ⊗[ℂ] Jacquet F ζ hζ q S P μ hμ) →ₗ[ℂ]
      actualCanonicalImageModule F ζ hζ q S P μ hμ :=
  KPWildCompactProjectorKirillov.Intrinsic.embedding F ζ hζ q
    (rho F ζ hζ q S P μ hμ) m hm (image_smooth F ζ hζ q S P μ hμ m hm)
    (image_genuine F ζ hζ q S P μ hμ)
    (KPWildCompactProjectorKirillov.ActualInput.standardCharacter_properties F q).1

theorem embedding_injective (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    Function.Injective (embedding F ζ hζ q S P μ hμ m hm) :=
  KPWildCompactProjectorKirillov.Intrinsic.embedding_injective F ζ hζ q
    (rho F ζ hζ q S P μ hμ) m hm (image_smooth F ζ hζ q S P μ hμ m hm)
    (image_genuine F ζ hζ q S P μ hμ)
    (KPWildCompactProjectorKirillov.ActualInput.standardCharacter_properties F q).1
theorem embedding_equivariant (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (p : KPKirillovGenuineSectionCharts.P F ζ hζ q)
    (x : KPKirillovGenuineSectionCharts.Sections F ζ hζ q m
      (KPKirillovOrbitMapFaithful.ψ F q) ℂ ⊗[ℂ] Jacquet F ζ hζ q S P μ hμ) :
    embedding F ζ hζ q S P μ hμ m hm
      (TensorProduct.map (KPKirillovGenuineSectionCharts.rightAction F ζ hζ q m hm
        (KPKirillovOrbitMapFaithful.ψ F q) ℂ p) LinearMap.id x) =
      rho F ζ hζ q S P μ hμ p.val (embedding F ζ hζ q S P μ hμ m hm x) :=
  KPWildCompactProjectorKirillov.Intrinsic.embedding_equivariant F ζ hζ q
    (rho F ζ hζ q S P μ hμ) m hm (image_smooth F ζ hζ q S P μ hμ m hm)
    (image_genuine F ζ hζ q S P μ hμ)
    (KPWildCompactProjectorKirillov.ActualInput.standardCharacter_properties F q).1 p x

theorem embedding_evaluation (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (s : KPKirillovGenuineSectionCharts.Sections F ζ hζ q m
      (KPKirillovOrbitMapFaithful.ψ F q) ℂ) (e : Jacquet F ζ hζ q S P μ hμ) :
    rootCoinvariantsMk (rho F ζ hζ q S P μ hμ)
      (KPLocalSmoothRepresentation.upperRoot F ζ hζ q) (KPKirillovOrbitMapFaithful.ψ F q)
      (embedding F ζ hζ q S P μ hμ m hm (s ⊗ₜ[ℂ] e)) =
      KPKirillovGenuineSectionCharts.sectionValue F ζ hζ q m
        (KPKirillovOrbitMapFaithful.ψ F q) s 1 • e :=
  KPWildCompactProjectorKirillov.Intrinsic.embedding_evaluation F ζ hζ q
    (rho F ζ hζ q S P μ hμ) m hm (image_smooth F ζ hζ q S P μ hμ m hm)
    (image_genuine F ζ hζ q S P μ hμ)
    (KPWildCompactProjectorKirillov.ActualInput.standardCharacter_properties F q).1 s e

end DedekindZetaZeroFree.FourierContinuation.WildActualMirabolic

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.Wild.CharacterTensorFibers
section








noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentTensor
open MomentSources KPKirillovFiniteTensor KPKirillovGenuineSectionCharts
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
variable (D : TensorActions R N) (W : Finset (KPFinitePlace F))
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
abbrev depth (v : W) := KPAdelicCoverRestrictedProduct.depth F ζ hζ v.val
abbrev depth_valid (v : W) := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ v.val
abbrev character (v : W) := KPKirillovOrbitMapFaithful.ψ F v.val
abbrev fiber (v : W) := actualLocal R D.finiteData (Sum.inr v.val)
abbrev action (v : W) := WildActualMirabolic.rho F ζ hζ v.val
  (D.finiteData v.val).inducing (D.finiteData v.val).inducing.polarization
  (D.finiteData v.val).haar (D.finiteData v.val).haar_integer

def localData : LocalEmbeddingData F ζ hζ W (depth (R := R) W) (depth_valid (R := R) W)
    (character W) (fiber D W) (action D W) where
  character_lc v := (KPWildCompactProjectorKirillov.ActualInput.standardCharacter_properties F v.val).1
  character_ne v := (KPWildCompactProjectorKirillov.ActualInput.standardCharacter_properties F v.val).2.1
  smooth_genuine v := ⟨WildActualMirabolic.image_smooth F ζ hζ v.val
    (D.finiteData v.val).inducing (D.finiteData v.val).inducing.polarization
    (D.finiteData v.val).haar (D.finiteData v.val).haar_integer _ (depth_valid (R := R) W v),
    WildActualMirabolic.image_genuine F ζ hζ v.val
    (D.finiteData v.val).inducing (D.finiteData v.val).inducing.polarization
    (D.finiteData v.val).haar (D.finiteData v.val).haar_integer⟩
  j v := WildActualMirabolic.embedding F ζ hζ v.val
    (D.finiteData v.val).inducing (D.finiteData v.val).inducing.polarization
    (D.finiteData v.val).haar (D.finiteData v.val).haar_integer _ (depth_valid (R := R) W v)
  injective v := WildActualMirabolic.embedding_injective F ζ hζ v.val
    (D.finiteData v.val).inducing (D.finiteData v.val).inducing.polarization
    (D.finiteData v.val).haar (D.finiteData v.val).haar_integer _ (depth_valid (R := R) W v)
  equivariant v p x := WildActualMirabolic.embedding_equivariant F ζ hζ v.val
    (D.finiteData v.val).inducing (D.finiteData v.val).inducing.polarization
    (D.finiteData v.val).haar (D.finiteData v.val).haar_integer _ (depth_valid (R := R) W v) p x
  evaluation v := by
    apply TensorProduct.ext'
    intro f e
    exact WildActualMirabolic.embedding_evaluation F ζ hζ v.val
      (D.finiteData v.val).inducing (D.finiteData v.val).inducing.polarization
      (D.finiteData v.val).haar (D.finiteData v.val).haar_integer _ (depth_valid (R := R) W v) f e

theorem exists_fixed_injective :
    ∃ f : ∀ v, ScalarSections F ζ hζ W (depth (R := R) W) (character W) v,
      (∀ v, sectionValue F ζ hζ v.val (depth (R := R) W v) (character W v) (f v) 1 = 1) ∧
      Function.Injective (KPWildNormalizedCoefficientInsertion.fixedCoefficientMap F ζ hζ W
        (depth (R := R) W) (depth_valid (R := R) W) (character W) (fiber D W) (action D W)
        (localData D W) f) := by
  choose f hf using fun v : W => KPWildNormalizedCoefficientInsertion.exists_normalized_scalar_section
    F ζ hζ v.val (depth (R := R) W v) (depth_valid (R := R) W v) (character W v)
    ((localData D W).character_lc v)
  exact ⟨f,hf,KPWildNormalizedCoefficientInsertion.fixedCoefficientMap_injective F ζ hζ W
    (depth (R := R) W) (depth_valid (R := R) W) (character W) (fiber D W) (action D W)
    (localData D W) f hf⟩
end DedekindZetaZeroFree.FourierContinuation.WildCurrentTensor

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.Wild.CoinvariantDescent
section






noncomputable section
open scoped Classical TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.WildJointCoinvariantDescent
variable {I : Type} [Fintype I]
  {G H V : I → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
variable (ρ : ∀ i, Representation ℂ (G i) (V i))
  (u : ∀ i, H i →* G i) (χ : ∀ i, H i →* ℂˣ)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem exists_descent (L : PiTensorProduct ℂ V →ₗ[ℂ] ℂ)
    (hL : ∀ (x : ∀ i, V i) i (t : H i) (v : V i),
      L (PiTensorProduct.tprod ℂ (Function.update x i (ρ i (u i t) v))) =
        (χ i t : ℂ) * L (PiTensorProduct.tprod ℂ (Function.update x i v))) :
    ∃ l : PiTensorProduct ℂ (fun i => RootCoinvariants (ρ i) (u i) (χ i)) →ₗ[ℂ] ℂ,
      l.comp (PiTensorProduct.map (fun i => rootCoinvariantsMk (ρ i) (u i) (χ i))) = L := by
  let q := fun i => rootCoinvariantsMk (ρ i) (u i) (χ i)
  have hs : ∀ i, ∃ s : RootCoinvariants (ρ i) (u i) (χ i) →ₗ[ℂ] V i,
      (q i).comp s = LinearMap.id := by
    intro i
    exact LinearMap.exists_rightInverse_of_surjective _
      (LinearMap.range_eq_top.mpr (rootCoinvariantsMk_surjective _ _ _))
  choose s hs using hs
  have hqs (i) (v) : q i (s i v) = v := LinearMap.congr_fun (hs i) v
  have hslot (x : ∀ i, V i) (i) (v : V i) :
      L (PiTensorProduct.tprod ℂ (Function.update x i (s i (q i v)))) =
        L (PiTensorProduct.tprod ℂ (Function.update x i v)) := by
    let T : V i →ₗ[ℂ] ℂ := L.comp ((PiTensorProduct.tprod ℂ).toLinearMap x i)
    let E : RootEquivariantMaps (ρ i) (u i) (χ i) ℂ := ⟨T,by
      intro t v
      exact hL x i t v⟩
    let l := rootCoinvariantsLift (ρ i) (u i) (χ i) E
    have hl (v : V i) : l (q i v) = T v := rfl
    calc
      _ = l (q i (s i (q i v))) := (hl _).symm
      _ = l (q i v) := congrArg l (hqs i (q i v))
      _ = _ := hl v
  have hreplace (x : ∀ i, V i) (A : Finset I) :
      L (PiTensorProduct.tprod ℂ (A.piecewise (fun i => s i (q i (x i))) x)) =
        L (PiTensorProduct.tprod ℂ x) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      let y := A.piecewise (fun j => s j (q j (x j))) x
      have hy : y i = x i := by simp [y,hi]
      have he : (insert i A).piecewise (fun j => s j (q j (x j))) x =
          Function.update y i (s i (q i (x i))) := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [Finset.piecewise,y,hj]
      rw [he,hslot]
      have hu : Function.update y i (x i) = y := by rw [←hy,Function.update_eq_self]
      rw [hu]
      exact ih
  refine ⟨L.comp (PiTensorProduct.map s),?_⟩
  apply PiTensorProduct.ext
  ext x
  change L (PiTensorProduct.map s (PiTensorProduct.map q (PiTensorProduct.tprod ℂ x))) = _
  rw [PiTensorProduct.map_tprod,PiTensorProduct.map_tprod]
  simpa using hreplace x Finset.univ
end DedekindZetaZeroFree.FourierContinuation.WildJointCoinvariantDescent

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.Wild.PlaceReindexing
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentReindex
open MomentSources KPKirillovFiniteTensor KPKirillovGenuineSectionCharts WildCurrentTensor
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

def places (W : Finset (KPFinitePlace F)) : Finset (KPHilbert.Place F) := W.image Sum.inr

def placeEquiv (W : Finset (KPFinitePlace F)) : W ≃ places W where
  toFun q := ⟨Sum.inr q.val,Finset.mem_image.mpr ⟨q.val,q.property,rfl⟩⟩
  invFun p := ⟨Classical.choose (Finset.mem_image.mp p.property),
    (Classical.choose_spec (Finset.mem_image.mp p.property)).1⟩
  left_inv q := by
    apply Subtype.ext
    exact Sum.inr_injective (Classical.choose_spec
      (Finset.mem_image.mp (show Sum.inr q.val ∈ places W from
        Finset.mem_image.mpr ⟨q.val,q.property,rfl⟩))).2
  right_inv p := by
    apply Subtype.ext
    exact (Classical.choose_spec (Finset.mem_image.mp p.property)).2

def reindex (D : TensorActions R N) (W : Finset (KPFinitePlace F)) :
    AmbientTensor F W (fiber D W) ≃ₗ[ℂ]
      RestrictedTensorSimple.Stage (actualLocal R D.finiteData) (places W) :=
  (PiTensorProduct.reindex ℂ (fun p : places W => actualLocal R D.finiteData p)
    (placeEquiv W).symm).symm

theorem reindex_inverse_pure (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (z : ∀ p : places W, actualLocal R D.finiteData p) :
    (reindex D W).symm (PiTensorProduct.tprod ℂ z) =
      PiTensorProduct.tprod ℂ (fun q : W => z (placeEquiv W q)) := by
  exact PiTensorProduct.reindex_tprod ((placeEquiv W).symm) z

theorem reindex_pure_of (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (y : ∀ v : W, fiber D W v)
    (z : ∀ p : places W, actualLocal R D.finiteData p)
    (hz : ∀ q : W, z (placeEquiv W q) = y q) :
    reindex D W (PiTensorProduct.tprod ℂ y) = PiTensorProduct.tprod ℂ z := by
  apply (reindex D W).symm.injective
  rw [LinearEquiv.symm_apply_apply,reindex_inverse_pure]
  congr 1
  funext q
  exact (hz q).symm
end DedekindZetaZeroFree.FourierContinuation.WildCurrentReindex

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.JointPeriodDescent
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentJointPeriod
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
variable (D : TensorActions R N) (W : Finset (KPFinitePlace F))
  (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
  (x : ∀ p : s.val, actualLocal R D.finiteData p)

def fullFiller : ∀ p, actualLocal R D.finiteData p :=
  fun p => if hp : p ∈ s.val then x ⟨p,hp⟩ else D.references p

def placeTuple (y : ∀ q : W, fiber D W q) :
    ∀ p : places W, actualLocal R D.finiteData p :=
  Equiv.piCongrLeft (fun p : places W => actualLocal R D.finiteData p) (placeEquiv W) y

def stageTuple (y : ∀ q : W, fiber D W q) :
    ∀ p : s.val, actualLocal R D.finiteData p :=
  fun p => if hp : p.val ∈ places W then placeTuple D W y ⟨p.val,hp⟩ else x p

def period : AmbientTensor F W (fiber D W) →ₗ[ℂ] ℂ :=
  (D.toTensorHC.literalPeriod 1).comp
    ((RestrictedTensorSimple.stageInclusion _ D.references D.bad s).comp
      ((RestrictedTensorSimple.insert _ (fullFiller D s x)
        (places W) s.val hW).comp (reindex D W).toLinearMap))

theorem period_pure (y : ∀ q : W, fiber D W q) :
    period D W s hW x (PiTensorProduct.tprod ℂ y) =
      coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s
        (stageTuple D W s x y) := by
  have hr := reindex_pure_of D W y (placeTuple D W y)
    (fun q => Equiv.piCongrLeft_apply_apply (fun p : places W => actualLocal R D.finiteData p) (placeEquiv W) y q)
  change D.toTensorHC.literalPeriod 1
    (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (RestrictedTensorSimple.insert _ (fullFiller D s x)
        (places W) s.val hW (reindex D W (PiTensorProduct.tprod ℂ y)))) =
    D.toTensorHC.literalPeriod 1 (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (PiTensorProduct.tprod ℂ (stageTuple D W s x y)))
  rw [hr,RestrictedTensorSimple.insert_pure]
  apply congrArg (D.toTensorHC.literalPeriod 1)
  apply congrArg (RestrictedTensorSimple.stageInclusion _ D.references D.bad s)
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext p
  by_cases hp : p.val ∈ places W
  · simp [stageTuple,hp]
  · simp [stageTuple,hp,fullFiller,p.property]

theorem stageTuple_at (y : ∀ q : W, fiber D W q) (q : W) :
    stageTuple D W s x y ⟨Sum.inr q.val,hW (placeEquiv W q).property⟩ = y q := by
  have hm : Sum.inr q.val ∈ places W := (placeEquiv W q).property
  dsimp only [stageTuple]
  split_ifs with hp
  · exact Equiv.piCongrLeft_apply_apply
      (fun p : places W => actualLocal R D.finiteData p) (placeEquiv W) y q
  · exact (hp hm).elim

theorem stageTuple_update (y : ∀ q : W, fiber D W q)
    (q : W) (v : fiber D W q) :
    stageTuple D W s x (Function.update y q v) =
      Function.update (stageTuple D W s x y)
        ⟨Sum.inr q.val,hW (placeEquiv W q).property⟩ v := by
  funext p
  by_cases hp : p = ⟨Sum.inr q.val,hW (placeEquiv W q).property⟩
  · subst p
    exact (stageTuple_at D W s hW x (Function.update y q v) q).trans
      (by simp only [Function.update_self])
  · rw [Function.update_of_ne hp]
    by_cases hin : p.val ∈ places W
    · obtain ⟨r,hr⟩ := (placeEquiv W).surjective ⟨p.val,hin⟩
      have hpr : p = ⟨Sum.inr r.val,hW (placeEquiv W r).property⟩ :=
        Subtype.ext (congrArg Subtype.val hr).symm
      subst p
      have hne : r ≠ q := by
        intro he
        subst r
        exact hp rfl
      calc
        _ = Function.update y q v r := stageTuple_at D W s hW x _ r
        _ = y r := Function.update_of_ne hne _ _
        _ = _ := (stageTuple_at D W s hW x y r).symm
    · simp only [stageTuple,dite_eq_right hin]

theorem period_root (y : ∀ q : W, fiber D W q) (q : W)
    (t : Multiplicative (KPKirillovGenuineSectionCharts.K F q.val))
    (v : fiber D W q) :
    period D W s hW x (PiTensorProduct.tprod ℂ
      (Function.update y q ((action D W q)
        (KPLocalSmoothRepresentation.upperRoot F R.A.zeta12 R.A.primitive_zeta12 q.val t) v))) =
      (character W q t : ℂ) * period D W s hW x
        (PiTensorProduct.tprod ℂ (Function.update y q v)) := by
  have ha := period_pure D W s hW x (Function.update y q
    ((action D W q)
      (KPLocalSmoothRepresentation.upperRoot F R.A.zeta12 R.A.primitive_zeta12 q.val t) v))
  have hb := period_pure D W s hW x (Function.update y q v)
  have hua := stageTuple_update D W s hW x y q
    ((action D W q)
      (KPLocalSmoothRepresentation.upperRoot F R.A.zeta12 R.A.primitive_zeta12 q.val t) v)
  have hub := stageTuple_update D W s hW x y q v
  have hh := D.finite_slice_root s (stageTuple D W s x y) q.val
    (hW (placeEquiv W q).property) t.toAdd v

  calc
    _ = coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s
      (Function.update (stageTuple D W s x y)
        ⟨Sum.inr q.val,hW (placeEquiv W q).property⟩
        ((action D W q)
          (KPLocalSmoothRepresentation.upperRoot F R.A.zeta12 R.A.primitive_zeta12 q.val t) v)) :=
      ha.trans (congrArg (coreStageMultilinear _ D.references D.bad
        (D.toTensorHC.literalPeriod 1) s) hua)
    _ = (character W q t : ℂ) * coreStageMultilinear _ D.references D.bad
        (D.toTensorHC.literalPeriod 1) s
        (Function.update (stageTuple D W s x y)
          ⟨Sum.inr q.val,hW (placeEquiv W q).property⟩ v) := by
      simpa [action,WildActualMirabolic.rho,KPLocalSmoothRepresentation.upperRoot,
        character,KPKirillovOrbitMapFaithful.ψ,KPKirillovProjectorGerms.frequencyCharacter,
        one_mul,smul_eq_mul] using hh
    _ = _ := congrArg (fun z : ℂ => (character W q t : ℂ) * z)
      (hb.trans (congrArg (coreStageMultilinear _ D.references D.bad
        (D.toTensorHC.literalPeriod 1) s) hub)).symm

set_option backward.isDefEq.respectTransparency false in
theorem exists_joint_descent :
    ∃ l : JacquetTensor F R.A.zeta12 R.A.primitive_zeta12 W (character W)
        (fiber D W) (action D W) →ₗ[ℂ] ℂ,
      l.comp (tensorQuotient F R.A.zeta12 R.A.primitive_zeta12 W (character W)
        (fiber D W) (action D W)) = period D W s hW x := by
  exact WildJointCoinvariantDescent.exists_descent
    (I := W)
    (G := fun q => KPKirillovGenuineSectionCharts.G F R.A.zeta12 R.A.primitive_zeta12 q.val)
    (H := fun q => Multiplicative (KPKirillovGenuineSectionCharts.K F q.val))
    (V := fiber D W) (action D W)
    (fun q => KPLocalSmoothRepresentation.upperRoot F R.A.zeta12 R.A.primitive_zeta12 q.val)
    (character W) (period D W s hW x) (by
      intro y q t v
      have hu (b : fiber D W q) :
          @Function.update W (fiber D W) (inferInstance : DecidableEq W) y q b =
          @Function.update W (fiber D W) (Classical.decEq W) y q b :=
        congrArg (fun d : DecidableEq W => @Function.update W (fiber D W) d y q b)
          (Subsingleton.elim _ _)
      simpa only [hu] using period_root D W s hW x y q t v)

end DedekindZetaZeroFree.FourierContinuation.WildCurrentJointPeriod

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.GlobalTensorEvaluation
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
variable (D : TensorActions R N) (W : Finset (KPFinitePlace F))
  (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
  (x : ∀ p : s.val, actualLocal R D.finiteData p)

def globalMap : AmbientTensor F W (fiber D W) →ₗ[ℂ] Functions R :=
  D.coreMap.comp
    ((RestrictedTensorSimple.stageInclusion _ D.references D.bad s).comp
      ((RestrictedTensorSimple.insert _ (fullFiller D s x)
        (places W) s.val hW).comp (reindex D W).toLinearMap))

theorem globalMap_pure (y : ∀ q : W, fiber D W q) :
    globalMap D W s hW x (PiTensorProduct.tprod ℂ y) =
      D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
        (PiTensorProduct.tprod ℂ (stageTuple D W s x y))) := by
  have hr := reindex_pure_of D W y (placeTuple D W y)
    (fun q => Equiv.piCongrLeft_apply_apply (fun p : places W => actualLocal R D.finiteData p) (placeEquiv W) y q)
  change D.coreMap
    (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (RestrictedTensorSimple.insert _ (fullFiller D s x)
        (places W) s.val hW (reindex D W (PiTensorProduct.tprod ℂ y)))) =
    D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (PiTensorProduct.tprod ℂ (stageTuple D W s x y)))
  rw [hr,RestrictedTensorSimple.insert_pure]
  apply congrArg D.coreMap
  apply congrArg (RestrictedTensorSimple.stageInclusion _ D.references D.bad s)
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext p
  by_cases hp : p.val ∈ places W
  · simp [stageTuple,hp]
  · simp [stageTuple,hp,fullFiller,p.property]

theorem globalMap_finite_pure (y : ∀ q : W, fiber D W q) (q : W)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val))
    (g : KPGlobalTorusFunctionData.G F R.A.zeta12 R.A.primitive_zeta12) :
    globalMap D W s hW x (PiTensorProduct.tprod ℂ
      (Function.update y q ((action D W q)
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) a) (y q)))) g =
    globalMap D W s hW x (PiTensorProduct.tprod ℂ y)
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) a)) := by
  have ha := globalMap_pure D W s hW x (Function.update y q ((action D W q)
    (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) a) (y q)))
  have hb := globalMap_pure D W s hW x y
  have hu := stageTuple_update D W s hW x y q ((action D W q)
    (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) a) (y q))
  rw [ha, hb, hu]
  have hh := D.finite_intertwining q.val a s (hW (placeEquiv W q).property)
    (stageTuple D W s x y) g
  simpa only [stageTuple_at D W s hW x y q,
    action, WildActualMirabolic.rho] using hh

def slotMap (q : W)
    (a : KPKirillovGenuineSectionCharts.G F R.A.zeta12 R.A.primitive_zeta12 q.val) :
    AmbientTensor F W (fiber D W) →ₗ[ℂ] AmbientTensor F W (fiber D W) :=
  PiTensorProduct.map (Function.update (fun r : W => (LinearMap.id : fiber D W r →ₗ[ℂ] fiber D W r)) q (action D W q a))

set_option backward.isDefEq.respectTransparency false in
theorem slotMap_pure (q : W)
    (a : KPKirillovGenuineSectionCharts.G F R.A.zeta12 R.A.primitive_zeta12 q.val)
    (y : ∀ q : W, fiber D W q) :
    slotMap D W q a (PiTensorProduct.tprod ℂ y) =
      PiTensorProduct.tprod ℂ (Function.update y q (action D W q a (y q))) := by
  refine (PiTensorProduct.map_tprod (Function.update (fun r : W =>
    (LinearMap.id : fiber D W r →ₗ[ℂ] fiber D W r)) q (action D W q a)) y).trans ?_
  apply congrArg (PiTensorProduct.tprod ℂ)
  funext r
  by_cases hr : r = q
  · subst r; simp only [Function.update_self]
  · simp only [Function.update_of_ne hr, LinearMap.id_apply]

set_option backward.isDefEq.respectTransparency false in
theorem globalMap_finite (q : W)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val))
    (z : AmbientTensor F W (fiber D W))
    (g : KPGlobalTorusFunctionData.G F R.A.zeta12 R.A.primitive_zeta12) :
    globalMap D W s hW x (slotMap D W q
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) a) z) g =
    globalMap D W s hW x z
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) a)) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    simp only [map_smul, Pi.smul_apply, slotMap_pure]
    exact congrArg (fun z : ℂ => c • z) (globalMap_finite_pure D W s hW x y q a g)
  | add z w hz hw => simpa only [map_add, Pi.add_apply] using congrArg₂ (fun a b : ℂ => a + b) hz hw
end DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.TameSlotComparison
section








noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildTameSlotTransport
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
open KPWildActualExteriorFactorization
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem stageTuple_update_outside (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (p : s.val) (hp : p.val ∉ places W) (v : actualLocal R D.finiteData p)
    (y : ∀ q : W, fiber D W q) :
    stageTuple D W s (Function.update x p v) y =
      Function.update (stageTuple D W s x y) p v := by
  funext r
  by_cases hr : r = p
  · subst r
    simp only [stageTuple, hp, dite_false, Function.update_self]
  · rw [Function.update_of_ne hr]
    by_cases hm : r.val ∈ places W
    · simp only [stageTuple, hm, dite_true]
    · simp only [stageTuple, hm, dite_false, Function.update_of_ne hr]

def multiplier (D : TensorDetected R N) (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) (p : s.val)
    (v : actualLocal R D.finiteData p) : ℂ :=
  (coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x)⁻¹ *
    coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s
      (Function.update x p v)

theorem slot_compare (D : TensorDetected R N) (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (p : s.val) (hp : WildCurrentTameExterior.tameSlot p.val)
    (z : ∀ p : s.val, actualLocal R D.finiteData p) (v : actualLocal R D.finiteData p) :
    coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s (Function.update z p v) =
      coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s
        (Function.update z p (x p)) * multiplier D s x p v := by
  let L := coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s
  let ell : actualLocal R D.finiteData p →ₗ[ℂ] ℂ := (L x)⁻¹ • L.toLinearMap x p
  have hell : ell ∈ D.toTensorHC.sliceLine p.val :=
    (D.toTensorHC.sliceLine p.val).smul_mem _ (D.toTensorHC.slice_mem s x p)
  have hn : ell (x p) = 1 := by
    simp only [ell, LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply,
      Function.update_eq_self]
    exact inv_mul_cancel₀ hx
  exact FiniteComparison.slot_eq_normalized (D.toTensorHC.sliceLine p.val)
    (WildCurrentTameExterior.tame_line_finrank D p.val hp) ell (L.toLinearMap z p)
    hell (D.toTensorHC.slice_mem s z p) (x p) hn v

theorem period_tame_update_pure (D : TensorDetected R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (p : s.val) (hp : WildCurrentTameExterior.tameSlot p.val) (ho : p.val ∉ places W)
    (v : actualLocal R D.finiteData p) (y : ∀ q : W, fiber D.toTensorActions W q) :
    WildCurrentJointPeriod.period D.toTensorActions W s hW (Function.update x p v) (PiTensorProduct.tprod ℂ y) =
      WildCurrentJointPeriod.period D.toTensorActions W s hW x (PiTensorProduct.tprod ℂ y) * multiplier D s x p v := by
  have ha := period_pure D.toTensorActions W s hW (Function.update x p v) y
  have hb := period_pure D.toTensorActions W s hW x y
  have hu := stageTuple_update_outside D.toTensorActions W s x p ho v y
  have he : Function.update (stageTuple D.toTensorActions W s x y) p (x p) =
      stageTuple D.toTensorActions W s x y := by
    apply Function.update_eq_self_iff.mpr
    simp only [stageTuple, ho, dite_false]
  rw [ha, hu, slot_compare D s x hx p hp, he, hb]
end DedekindZetaZeroFree.FourierContinuation.WildTameSlotTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.ExteriorFiniteAction
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (D : TensorActions R N) (W : Finset (KPFinitePlace F))
  (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
  (x : ∀ p : s.val, actualLocal R D.finiteData p)
  (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val) (ho : Sum.inr q ∉ places W)
  (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))

abbrev outsideTuple := Function.update x ⟨Sum.inr q,hq⟩
  (KPRankOneShellRepair.actualCanonicalImageRepresentation F
    R.A.zeta12 R.A.primitive_zeta12 q (D.finiteData q).inducing (D.finiteData q).inducing.polarization
    (D.finiteData q).haar (D.finiteData q).haar_integer
    (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
    (x ⟨Sum.inr q,hq⟩))

include ho in
theorem outside_finite_pure (y : ∀ r : W, fiber D W r)
    (g : KPGlobalTorusFunctionData.G F R.A.zeta12 R.A.primitive_zeta12) :
    globalMap D W s hW (outsideTuple D s x q hq a) (PiTensorProduct.tprod ℂ y) g =
    globalMap D W s hW x (PiTensorProduct.tprod ℂ y)
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)) := by
  rw [globalMap_pure, globalMap_pure]
  rw [WildTameSlotTransport.stageTuple_update_outside D W s x ⟨Sum.inr q,hq⟩ ho]
  have hh := D.finite_intertwining q a s hq (stageTuple D W s x y) g
  simpa only [stageTuple, dif_neg ho] using hh

include ho in
theorem outside_finite (z : AmbientTensor F W (fiber D W))
    (g : KPGlobalTorusFunctionData.G F R.A.zeta12 R.A.primitive_zeta12) :
    globalMap D W s hW (outsideTuple D s x q hq a) z g =
    globalMap D W s hW x z
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    simp only [map_smul, Pi.smul_apply]
    exact congrArg (fun t : ℂ => c • t) (outside_finite_pure D W s hW x q hq ho a y g)
  | add z w hz hw =>
    simpa only [map_add, Pi.add_apply] using congrArg₂ (fun a b : ℂ => a + b) hz hw
end DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.ConstantTermRootCovariance
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance wildCurrentConstantTermDecidablePlace : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable (D : TensorActions R N) (W : Finset (KPFinitePlace F))
  (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
  (x : ∀ p : s.val, actualLocal R D.finiteData p)

theorem globalMap_regular (z : AmbientTensor F W (fiber D W)) :
    globalMap D W s hW x z ∈ regularResidualFunctions R :=
  D.regular _

theorem globalMap_rational (z : AmbientTensor F W (fiber D W))
    (γ : KPRationalAdelicSplitting.RationalPGL2 F) (g : Group R) :
    globalMap D W s hW x z
      (KPRationalAdelicSplitting.rationalPGLHom F R.A.zeta12 R.A.primitive_zeta12 γ * g) =
      globalMap D W s hW x z g := by
  induction γ using Quotient.inductionOn with
  | h a =>
    change globalMap D W s hW x z
      (KPRationalAdelicSplitting.rationalPGLHom F R.A.zeta12 R.A.primitive_zeta12
        (KPRationalAdelicSplitting.rationalPGLQuotient F a) * g) = _
    rw [KPRationalAdelicSplitting.rationalPGLHom_mk]
    have hh := (globalMap_regular D W s hW x z).2.1 (Matrix.ProjGenLinGroup.mk a) g
    rw [KPLiteralExceptionalResidue.rationalLift_eq_constructed,
      (KPGlobalResidualConstruction.ElementaryOutputs.rationalSplitting F R.A.zeta12 R.A.primitive_zeta12).on_matrix] at hh
    exact hh

theorem globalMap_root (q : W) (t : q.val.adicCompletion F)
    (z : AmbientTensor F W (fiber D W)) (g : Group R) :
    globalMap D W s hW x (slotMap D W q
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)
        (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) t)) z) g =
      globalMap D W s hW x z
        (g * KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
          (KPRationalAdelicSplitting.localAdele F (Sum.inr q.val) t)) := by
  have hh := globalMap_finite D W s hW x q
    (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) t) z g
  simpa only [finite_root_injection (R := R)] using hh

theorem constant_integral_root (q : W) (t : q.val.adicCompletion F)
    (z : AmbientTensor F W (fiber D W))
    (μ : Measure (KPCompactFourier.AdditiveQuotient F)) [μ.IsAddHaarMeasure]
    (b : KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12) :
    (∫ u, KPWildRawSourceConstruction.sourceFiber F R.A.zeta12 R.A.primitive_zeta12 b
      (globalMap D W s hW x (slotMap D W q
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)
          (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) t)) z)) u ∂μ) =
    ∫ u, KPWildRawSourceConstruction.sourceFiber F R.A.zeta12 R.A.primitive_zeta12 b
      (globalMap D W s hW x z) u ∂μ := by
  have he := funext (globalMap_root D W s hW x q t z)
  rw [he]
  exact KPWildActualConstantIntegral.integral_right_root_eq F R.A.zeta12 R.A.primitive_zeta12
    μ (globalMap D W s hW x z) (globalMap_rational D W s hW x z) b _
end DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.JointFormBorelKernel
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentJointForm
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (D : TensorActions R N) (W : Finset (KPFinitePlace F))
  (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
  (x : ∀ p : s.val, actualLocal R D.finiteData p)

def jointForm := Classical.choose (WildCurrentJointPeriod.exists_joint_descent D W s hW x)

theorem jointForm_comp :
    (jointForm D W s hW x).comp
      (tensorQuotient F R.A.zeta12 R.A.primitive_zeta12 W (character W)
        (fiber D W) (action D W)) = WildCurrentJointPeriod.period D W s hW x :=
  Classical.choose_spec (WildCurrentJointPeriod.exists_joint_descent D W s hW x)

theorem kernel_finite_borel
    (a : ProductAffine F R.A.zeta12 R.A.primitive_zeta12 W)
    (f : ∀ v, ScalarSections F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (character W) v)
    (e : JacquetTensor F R.A.zeta12 R.A.primitive_zeta12 W (character W)
      (fiber D W) (action D W)) (he : jointForm D W s hW x e = 0) :
    WildCurrentJointPeriod.period D W s hW x
      (ambientAction F R.A.zeta12 R.A.primitive_zeta12 W (fiber D W) (action D W) a
        (tensorEmbedding F R.A.zeta12 R.A.primitive_zeta12 W
          (depth (R := R) W) (depth_valid (R := R) W) (character W)
          (fiber D W) (action D W) (localData D W)
          (PiTensorProduct.tprod ℂ f ⊗ₜ[ℂ] e))) = 0 :=
  WildJointBorelKernel.full_borel_kernel_zero F R.A.zeta12 R.A.primitive_zeta12 W
    (depth (R := R) W) (depth_valid (R := R) W) (character W)
    (fiber D W) (action D W) (localData D W)
    (WildCurrentJointPeriod.period D W s hW x) (jointForm D W s hW x)
    (jointForm_comp D W s hW x) a f e he
end DedekindZetaZeroFree.FourierContinuation.WildCurrentJointForm

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.FiniteExteriorComparison
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
open WildTameSlotTransport
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

theorem period_slot_compare (D : TensorDetected R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (u : ∀ p : s.val, actualLocal R D.finiteData p)
    (p : s.val) (hp : WildCurrentTameExterior.tameSlot p.val) (ho : p.val ∉ places W)
    (v : actualLocal R D.finiteData p) (z : AmbientTensor F W (fiber D.toTensorActions W)) :
    WildCurrentJointPeriod.period D.toTensorActions W s hW (Function.update u p v) z =
      WildCurrentJointPeriod.period D.toTensorActions W s hW (Function.update u p (x p)) z * multiplier D s x p v := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    simp only [map_smul, smul_eq_mul]
    rw [period_pure, period_pure,
      stageTuple_update_outside D.toTensorActions W s u p ho v y,
      stageTuple_update_outside D.toTensorActions W s u p ho (x p) y,
      slot_compare D s x hx p hp]
    ring
  | add z w hz hw =>
    simp only [map_add, hz, hw]
    ring

theorem period_finite_tame (D : TensorDetected R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (t : Finset s.val) (ht : ∀ p ∈ t, WildCurrentTameExterior.tameSlot p.val)
    (ho : ∀ p ∈ t, p.val ∉ places W)
    (v : ∀ p : s.val, actualLocal R D.finiteData p)
    (z : AmbientTensor F W (fiber D.toTensorActions W)) :
    WildCurrentJointPeriod.period D.toTensorActions W s hW (t.piecewise v x) z =
      WildCurrentJointPeriod.period D.toTensorActions W s hW x z * ∏ p ∈ t, multiplier D s x p (v p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp := ht p (Finset.mem_insert_self p t)
    have hop := ho p (Finset.mem_insert_self p t)
    have he : (insert p t).piecewise v x = Function.update (t.piecewise v x) p (v p) := by
      funext q
      by_cases hq : q = p
      · subst q; simp
      · simp [Finset.piecewise, hq]
    have hr : Function.update (t.piecewise v x) p (x p) = t.piecewise v x := by
      apply Function.update_eq_self_iff.mpr
      simp [hpt]
    rw [he, period_slot_compare D W s hW x hx _ p hp hop, hr,
      ih (fun q hq => ht q (Finset.mem_insert_of_mem hq))
        (fun q hq => ho q (Finset.mem_insert_of_mem hq)), Finset.prod_insert hpt]
    ring

theorem finite_tame_kernel (D : TensorDetected R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (t : Finset s.val) (ht : ∀ p ∈ t, WildCurrentTameExterior.tameSlot p.val)
    (ho : ∀ p ∈ t, p.val ∉ places W)
    (v : ∀ p : s.val, actualLocal R D.finiteData p)
    (z : AmbientTensor F W (fiber D.toTensorActions W))
    (hz : WildCurrentJointPeriod.period D.toTensorActions W s hW x z = 0) :
    WildCurrentJointPeriod.period D.toTensorActions W s hW (t.piecewise v x) z = 0 := by
  rw [period_finite_tame D W s hW x hx t ht ho v z, hz, zero_mul]

def extendTuple (D : TensorActions R N) (s t : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) :
    ∀ p : t.val, actualLocal R D.finiteData p :=
  fun p ↦ if hp : p.val ∈ s.val then x ⟨p.val, hp⟩ else D.references p

theorem stage_extend (D : TensorActions R N) (s t : RestrictedTensorSimple.Level D.bad)
    (hst : s.val ⊆ t.val) (x : ∀ p : s.val, actualLocal R D.finiteData p) :
    coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) t
      (extendTuple D s t x) =
    coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x := by
  change D.toTensorHC.literalPeriod 1
    (RestrictedTensorSimple.stageInclusion _ D.references D.bad t
      (PiTensorProduct.tprod ℂ (extendTuple D s t x))) =
    D.toTensorHC.literalPeriod 1
    (RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ x))
  apply congrArg (D.toTensorHC.literalPeriod 1)
  change RestrictedTensorSimple.stageInclusion _ D.references D.bad t
    (PiTensorProduct.tprod ℂ (fun p ↦ if hp : p.val ∈ s.val then x ⟨p.val, hp⟩ else D.references p)) = _
  rw [← RestrictedTensorSimple.insert_pure (actualLocal R D.finiteData)
    D.references s.val t.val hst x]
  exact Module.DirectLimit.of_f

theorem period_extend (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (s t : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (hst : s.val ⊆ t.val) (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (z : AmbientTensor F W (fiber D W)) :
    WildCurrentJointPeriod.period D W t (hW.trans hst) (extendTuple D s t x) z =
    WildCurrentJointPeriod.period D W s hW x z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    simp only [map_smul, smul_eq_mul]
    apply congrArg (fun a : ℂ ↦ c * a)
    rw [period_pure, period_pure]
    have he : stageTuple D W t (extendTuple D s t x) y =
        extendTuple D s t (stageTuple D W s x y) := by
      funext p
      by_cases hp : p.val ∈ places W
      · simp [stageTuple, extendTuple, hp, hW hp]
      · simp [stageTuple, extendTuple, hp]
    rw [he, stage_extend D s t hst]
  | add z w hz hw => simp only [map_add, hz, hw]

end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.Wild.DetectedTensorVectors
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentJointPeriod
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
variable (D : TensorActions R N) (T : Finset (KPFinitePlace F))
variable (s : RestrictedTensorSimple.Level D.bad) (hT : places T ⊆ s.val)
variable (x : ∀p : s.val,actualLocal R D.finiteData p)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def detectedFiniteTuple (q : T) : fiber D T q := x ⟨Sum.inr q.val,hT (placeEquiv T q).property⟩

theorem stageTuple_detected : stageTuple D T s x (detectedFiniteTuple D T s hT x) = x := by
  funext p
  rcases p with ⟨p,hp⟩
  cases p with
  | inl w => simp [stageTuple,places]
  | inr q =>
    by_cases hq : q ∈ T
    · exact stageTuple_at D T s hT x (detectedFiniteTuple D T s hT x) ⟨q,hq⟩
    · simp [stageTuple,places,hq]

def detectedJacquetTuple (q : T) :
    Jacquet F R.A.zeta12 R.A.primitive_zeta12 T (character T) (fiber D T) (action D T) q :=
  rootCoinvariantsMk (action D T q)
    (KPLocalSmoothRepresentation.upperRoot F R.A.zeta12 R.A.primitive_zeta12 q.val)
    (character T q) (detectedFiniteTuple D T s hT x q)

theorem detectedJacquet_pure :
    WildCurrentJointForm.jointForm D T s hT x (PiTensorProduct.tprod ℂ (detectedJacquetTuple D T s hT x)) =
      coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x := by
  have hp : tensorQuotient F R.A.zeta12 R.A.primitive_zeta12 T (character T) (fiber D T) (action D T)
      (PiTensorProduct.tprod ℂ (detectedFiniteTuple D T s hT x)) =
      PiTensorProduct.tprod ℂ (detectedJacquetTuple D T s hT x) :=
    PiTensorProduct.map_tprod _ _
  have hj := LinearMap.congr_fun (WildCurrentJointForm.jointForm_comp D T s hT x)
    (PiTensorProduct.tprod ℂ (detectedFiniteTuple D T s hT x))
  change WildCurrentJointForm.jointForm D T s hT x
    (tensorQuotient F R.A.zeta12 R.A.primitive_zeta12 T (character T) (fiber D T) (action D T)
      (PiTensorProduct.tprod ℂ (detectedFiniteTuple D T s hT x))) = _ at hj
  rw [hp,period_pure,stageTuple_detected] at hj
  exact hj

end DedekindZetaZeroFree.FourierContinuation.WildCurrentJointPeriod

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.ConstantIntegralMap
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance wildCurrentConstantMapDecidablePlace : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (D : TensorActions R N) (W : Finset (KPFinitePlace F))
  (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
  (x : ∀ p : s.val, actualLocal R D.finiteData p)
  (μ : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure μ]
  (b : KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12)

theorem constant_integrable (z : AmbientTensor F W (fiber D W)) :
    Integrable (KPWildRawSourceConstruction.sourceFiber F R.A.zeta12 R.A.primitive_zeta12 b
      (globalMap D W s hW x z)) μ := by
  have hc := KPWildKernelSource.rawBorelRootFiber_continuous F R.A.zeta12 R.A.primitive_zeta12
    (globalMap D W s hW x z) (globalMap_regular D W s hW x z).1
    (globalMap_rational D W s hW x z) b
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def constantMap : AmbientTensor F W (fiber D W) →ₗ[ℂ] ℂ where
  toFun z := ∫ u, KPWildRawSourceConstruction.sourceFiber F R.A.zeta12 R.A.primitive_zeta12 b
    (globalMap D W s hW x z) u ∂μ
  map_add' z w := by
    simp only [map_add, Pi.add_apply]
    exact integral_add (constant_integrable D W s hW x μ b z) (constant_integrable D W s hW x μ b w)
  map_smul' c z := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact integral_smul c _

theorem ambient_root_eq_slot (q : W) (t : q.val.adicCompletion F) :
    ambientAction F R.A.zeta12 R.A.primitive_zeta12 W (fiber D W) (action D W)
      (Function.update (1 : ProductAffine F R.A.zeta12 R.A.primitive_zeta12 W) q
        (KPKirillovGenuineSectionCharts.n F R.A.zeta12 R.A.primitive_zeta12 q.val t)) =
    slotMap D W q
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)
        (KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) t)) := by
  apply congrArg PiTensorProduct.map
  funext r
  by_cases hr : r = q
  · subst r
    simp only [Function.update_self]
    rfl
  · simp only [Function.update_of_ne hr, Pi.one_apply, Subgroup.coe_one, map_one]
    rfl
end DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.Wild.TrivialFrequencyVanishing
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance wildCurrentTrivialFrequencyDecidablePlace : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (D : TensorActions R N) (W : Finset (KPFinitePlace F))
  (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
  (x : ∀ p : s.val, actualLocal R D.finiteData p)
  (μ : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure μ] [μ.IsAddHaarMeasure]
  (b : KPGlobalTorusFunctionData.borel F R.A.zeta12 R.A.primitive_zeta12)
  (E : Submodule ℂ (JacquetTensor F R.A.zeta12 R.A.primitive_zeta12 W
    (character W) (fiber D W) (action D W)))

theorem constant_image_zero (q : W)
    (z : InducedTensor F R.A.zeta12 R.A.primitive_zeta12 W
      (depth (R := R) W) (character W) (fiber D W) (action D W) E) :
    constantMap D W s hW x μ b
      (subspaceEmbedding F R.A.zeta12 R.A.primitive_zeta12 W
        (depth (R := R) W) (depth_valid (R := R) W) (character W)
        (fiber D W) (action D W) (localData D W) E z) = 0 := by
  exact WildOrdinaryImageFunctional.vanishes F R.A.zeta12 R.A.primitive_zeta12 W
    (depth (R := R) W) (depth_valid (R := R) W) (character W)
    (fiber D W) (action D W) (localData D W) q E
    (constantMap D W s hW x μ b) (by
      intro t u
      exact (congrArg (constantMap D W s hW x μ b)
        (LinearMap.congr_fun (ambient_root_eq_slot D W q t) u)).trans
          (constant_integral_root D W s hW x q t u μ b)) z
end DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.ExteriorFourierAction
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (D : TensorActions R N) (W : Finset (KPFinitePlace F))
  (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
  (x : ∀ p : s.val, actualLocal R D.finiteData p)
  (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val) (ho : Sum.inr q ∉ places W)
  (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))

include ho in
theorem outside_fourier (z : AmbientTensor F W (fiber D W))
    (g : KPGlobalTorusFunctionData.G F R.A.zeta12 R.A.primitive_zeta12) :
    fourier R D.sources.dq (globalMap D W s hW (outsideTuple D s x q hq a) z) g =
    fourier R D.sources.dq (globalMap D W s hW x z)
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)) := by
  unfold MomentSources.fourier
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with u
  rw [outside_finite D W s hW x q hq ho a]
  simp only [mul_assoc]
end DedekindZetaZeroFree.FourierContinuation.WildCurrentGlobalMap

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.Wild.TameWordFourierAction
section







noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly
open MomentSources KPKirillovFiniteTensor WildCurrentTensor WildCurrentReindex WildCurrentJointPeriod
open WildCurrentGlobalMap
variable {F : Type} [Field F] [NumberField F]
  {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
  {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

structure TameAction (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) where
  q : KPFinitePlace F
  mem : Sum.inr q ∈ s.val
  outside : Sum.inr q ∉ places W
  tame : WildCurrentTameExterior.tameSlot (Sum.inr q)
  raw : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)

def wordTuple (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) :
    List (TameAction D W s) → (∀ p : s.val, actualLocal R D.finiteData p)
  | [] => x
  | a :: l => outsideTuple D s (wordTuple D W s x l) a.q a.mem a.raw

def wordGroup (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) :
    List (TameAction D W s) → KPGlobalTorusFunctionData.G F R.A.zeta12 R.A.primitive_zeta12
  | [] => 1
  | a :: l =>
    KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
        (Sum.inr a.q) a.raw) * wordGroup D W s l

theorem word_fourier (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (l : List (TameAction D W s)) (z : AmbientTensor F W (fiber D W))
    (g : KPGlobalTorusFunctionData.G F R.A.zeta12 R.A.primitive_zeta12) :
    fourier R D.sources.dq (globalMap D W s hW (wordTuple D W s x l) z) g =
    fourier R D.sources.dq (globalMap D W s hW x z) (g * wordGroup D W s l) := by
  induction l generalizing g with
  | nil => simp [wordTuple, wordGroup]
  | cons a l ih =>
    simp only [wordTuple, wordGroup]
    rw [outside_fourier D W s hW (wordTuple D W s x l) a.q a.mem a.outside a.raw z g,
      ih, mul_assoc]

theorem wordTuple_outside (D : TensorActions R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (l : List (TameAction D W s)) (p : s.val)
    (hp : ¬ (WildCurrentTameExterior.tameSlot p.val ∧ p.val ∉ places W)) :
    wordTuple D W s x l p = x p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hn : p ≠ ⟨Sum.inr a.q, a.mem⟩ := by
      intro he
      subst p
      exact hp ⟨a.tame, a.outside⟩
    simpa only [wordTuple, outsideTuple, Function.update_of_ne hn] using ih

theorem word_period_kernel (D : TensorDetected R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (l : List (TameAction D.toTensorActions W s))
    (z : AmbientTensor F W (fiber D.toTensorActions W))
    (hz : WildCurrentJointPeriod.period D.toTensorActions W s hW x z = 0) :
    WildCurrentJointPeriod.period D.toTensorActions W s hW
      (wordTuple D.toTensorActions W s x l) z = 0 := by
  let t : Finset s.val := Finset.univ.filter
    (fun p ↦ WildCurrentTameExterior.tameSlot p.val ∧ p.val ∉ places W)
  have he : t.piecewise (wordTuple D.toTensorActions W s x l) x =
      wordTuple D.toTensorActions W s x l := by
    funext p
    by_cases hp : p ∈ t
    · simp [hp]
    · have hn : ¬ (WildCurrentTameExterior.tameSlot p.val ∧ p.val ∉ places W) := by
        simpa [t] using hp
      simp [hp, wordTuple_outside D.toTensorActions W s x l p hn]
  rw [← he]
  exact finite_tame_kernel D W s hW x hx t
    (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2.2) _ z hz

theorem finite_word_right_kernel (D : TensorDetected R N) (W : Finset (KPFinitePlace F))
    (s : RestrictedTensorSimple.Level D.bad) (hW : places W ⊆ s.val)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (hx : coreStageMultilinear _ D.references D.bad (D.toTensorHC.literalPeriod 1) s x ≠ 0)
    (l : List (TameAction D.toTensorActions W s))
    (z : AmbientTensor F W (fiber D.toTensorActions W))
    (hz : WildCurrentJointPeriod.period D.toTensorActions W s hW x z = 0) :
    fourier R D.sources.dq (globalMap D.toTensorActions W s hW x z)
      (wordGroup D.toTensorActions W s l) = 0 := by
  have he := word_fourier D.toTensorActions W s hW x l z 1
  rw [one_mul] at he
  exact he.symm.trans (word_period_kernel D W s hW x hx l z hz)
end DedekindZetaZeroFree.FourierContinuation.WildFiniteExteriorAssembly

end

end
