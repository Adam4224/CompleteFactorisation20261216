-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0124
public import DZ436.P0121
public import DZ436.P0083
public import DZ436.P0106
public import DZ436.P0118
public import DZ436.P0110
public import DZ436.P0109
public import DZ436.P0120

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.NormRestriction
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Norm--restriction for finite-place Artin homomorphisms

This module proves norm--restriction naturality for finite-place Artin maps in an actual square of number fields and their chosen completed local extensions.
-/

open scoped Classical IsMulCommutative NNReal NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

private theorem finitePlaceArtinNormUnits_map_ringEquiv
    {F M F' M' : Type}
    [Field F] [Field M] [Field F'] [Field M']
    [Algebra F M] [Algebra F' M']
    (eF : F ≃+* F') (eM : M ≃+* M')
    (he :
      RingHom.comp (algebraMap F' M') eF =
        RingHom.comp eM (algebraMap F M))
    (x : Mˣ) :
    Units.mapEquiv eF.toMulEquiv
        (LocalFieldTheory.normUnits F M x) =
      LocalFieldTheory.normUnits F' M'
        (Units.mapEquiv eM.toMulEquiv x) := by
  apply Units.ext
  change
    eF (Algebra.norm F (x : M)) =
      Algebra.norm F' (eM (x : M))
  rw [Algebra.norm_eq_of_equiv_equiv eF eM he]
  exact eF.apply_symm_apply _

 abbrev finitePlaceNormCompletion
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :=
  (NumberField.HeightOneSpectrum.adicAbv F v).Completion

 abbrev finitePlaceNormLocalizedCompletion
    (F M : Type) [Field F] [Field M] [Algebra F M]
    [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v) M) :=
  AlgebraicNumberTheory.Valuations.LocalizedCompletion
    (NumberField.HeightOneSpectrum.adicAbv F v) w

 noncomputable def finitePlaceRelativeNormUnits
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v) :
    (finitePlaceNormCompletion K' W)ˣ →*
      (finitePlaceNormCompletion K v)ˣ := by
  letI : Algebra
      (finitePlaceNormCompletion K v)
      (finitePlaceNormCompletion K' W) :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  exact LocalFieldTheory.normUnits
    (finitePlaceNormCompletion K v)
    (finitePlaceNormCompletion K' W)

 noncomputable def finitePlaceConcreteNormUnits
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v) :
    (W.adicCompletion K')ˣ →* (v.adicCompletion K)ˣ := by
  letI : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    (finitePlaceAdicCompletionMap
      K K' v ⟨W, hW⟩).toAlgebra
  exact LocalFieldTheory.normUnits
    (v.adicCompletion K) (W.adicCompletion K')

private theorem finitePlaceArtinConcreteNormUnits
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (x : (W.adicCompletion K')ˣ) :
      finitePlaceCompletionUnitsContinuousMulEquiv v
        (finitePlaceRelativeNormUnits
          (K := K) (K' := K') v W hW
          ((finitePlaceCompletionUnitsContinuousMulEquiv W).symm x)) =
      finitePlaceConcreteNormUnits
        (K := K) (K' := K') v W hW x := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
  let C := vK.Completion
  let D := vK'.Completion
  let eC :
      C ≃+* v.adicCompletion K :=
    (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv
  let eD :
      D ≃+* W.adicCompletion K' :=
    (relativeFinitePlaceCompletionAlgEquiv W).toRingEquiv
  let eCUnits :
      Cˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let eDUnits :
      Dˣ ≃* (W.adicCompletion K')ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv W
  have hCUnits :
      eCUnits = Units.mapEquiv eC.toMulEquiv := by
    change
      Units.mapEquiv
          (finitePlaceCompletionRingEquiv v).toMulEquiv =
        Units.mapEquiv eC.toMulEquiv
    rw [finitePlaceCompletionRingEquiv_eq_relative]
  have hDUnits :
      eDUnits = Units.mapEquiv eD.toMulEquiv := by
    change
      Units.mapEquiv
          (finitePlaceCompletionRingEquiv W).toMulEquiv =
        Units.mapEquiv eD.toMulEquiv
    rw [finitePlaceCompletionRingEquiv_eq_relative]
  let concreteBaseMap :
      v.adicCompletion K →+* W.adicCompletion K' :=
    finitePlaceAdicCompletionMap K K' v ⟨W, hW⟩
  let : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    concreteBaseMap.toAlgebra
  let : Algebra C D :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  have hBaseMap (y : C) :
      eD (algebraMap C D y) =
        concreteBaseMap (eC y) := by
    change
      eD (eD.symm (concreteBaseMap (eC y))) =
        concreteBaseMap (eC y)
    rw [eD.apply_symm_apply]
  have hBaseCompatible :
      RingHom.comp
          (algebraMap
            (v.adicCompletion K) (W.adicCompletion K'))
          eC =
        RingHom.comp eD (algebraMap C D) := by
    apply RingHom.ext
    intro y
    exact (hBaseMap y).symm
  change
    eCUnits
        (LocalFieldTheory.normUnits C D
          (eDUnits.symm x)) =
      LocalFieldTheory.normUnits
        (v.adicCompletion K) (W.adicCompletion K') x
  rw [hCUnits, hDUnits]
  calc
    Units.mapEquiv eC.toMulEquiv
        (LocalFieldTheory.normUnits C D
          (Units.mapEquiv eD.symm.toMulEquiv x)) =
      LocalFieldTheory.normUnits
        (v.adicCompletion K) (W.adicCompletion K')
        (Units.mapEquiv eD.toMulEquiv
          (Units.mapEquiv eD.symm.toMulEquiv x)) :=
      finitePlaceArtinNormUnits_map_ringEquiv
        eC eD hBaseCompatible
        (Units.mapEquiv eD.symm.toMulEquiv x)
    _ =
      LocalFieldTheory.normUnits
        (v.adicCompletion K) (W.adicCompletion K') x := by
      congr 1
      change
        (Units.mapEquiv eD.toMulEquiv)
            ((Units.mapEquiv eD.toMulEquiv).symm x) = x
      exact (Units.mapEquiv eD.toMulEquiv).apply_symm_apply x

private theorem finitePlaceArtinHasExtension_of_norm
    {A B C D : Type}
    [NormedField A] [NormedField B]
    [NormedField C] [NormedField D]
    [Algebra C D]
    [Valued C ℝ≥0] [Valued D ℝ≥0]
    [ValuativeRel C] [ValuativeRel D]
    [(Valued.v : Valuation C ℝ≥0).Compatible]
    [(Valued.v : Valuation D ℝ≥0).Compatible]
    (eC : C ≃+* A) (eD : D ≃+* B)
    (baseMap : A →+* B)
    (hAlgebraMap : ∀ x : C,
      algebraMap C D x =
        eD.symm (baseMap (eC x)))
    (hDNorm : ∀ y : B, ‖eD.symm y‖ = ‖y‖)
    (hCNorm : ∀ x : C, ‖eC x‖ = ‖x‖)
    (hBaseNorm : ∀ x : A,
      ‖baseMap x‖ ≤ 1 ↔ ‖x‖ ≤ 1)
    (hDValuation : ∀ x : D,
      (Valued.v : Valuation D ℝ≥0) x = ‖x‖₊)
    (hCValuation : ∀ x : C,
      (Valued.v : Valuation C ℝ≥0) x = ‖x‖₊) :
    (ValuativeRel.valuation C).HasExtension
      (ValuativeRel.valuation D) := by
  let vC : Valuation C ℝ≥0 := Valued.v
  let vD : Valuation D ℝ≥0 := Valued.v
  apply Valuation.HasExtension.ofComapInteger
  ext x
  simp only [Subring.mem_comap, Valuation.mem_integer_iff]
  rw [
    ← (ValuativeRel.valuation D).vle_one_iff,
    vD.vle_one_iff,
    ← (ValuativeRel.valuation C).vle_one_iff,
    vC.vle_one_iff]
  rw [hDValuation, hCValuation]
  have hTargetNorm :
      ‖algebraMap C D x‖ =
        ‖baseMap (eC x)‖ := by
    rw [hAlgebraMap]
    exact hDNorm (baseMap (eC x))
  have hTargetNormNN :
      ‖algebraMap C D x‖₊ =
        ‖baseMap (eC x)‖₊ := by
    apply NNReal.eq
    exact hTargetNorm
  have hSourceNormNN :
      ‖eC x‖₊ = ‖x‖₊ := by
    apply NNReal.eq
    exact hCNorm x
  rw [hTargetNormNN, ← hSourceNormNN]
  exact_mod_cast hBaseNorm (eC x)

private theorem finitePlaceArtinCompletionHasExtension
    {K' : Type}
    [Field K'] [NumberField K'] [Algebra K K']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
    let C := vK.Completion
    let D := vK'.Completion
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v
    let hvK'na : IsNonarchimedean (vK' : K' → ℝ) :=
      NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W
    letI : IsUltrametricDist C :=
      finitePlaceArtinCompletionIsUltrametricDist vK hvKna
    letI : Valued C ℝ≥0 :=
      finitePlaceArtinCompletionValued vK hvKna
    letI : ValuativeRel C :=
      finitePlaceArtinCompletionValuativeRel vK hvKna
    let vC : Valuation C ℝ≥0 := Valued.v
    letI : vC.Compatible :=
      Valuation.Compatible.ofValuation vC
    letI : IsUltrametricDist D :=
      finitePlaceArtinCompletionIsUltrametricDist vK' hvK'na
    letI : Valued D ℝ≥0 :=
      finitePlaceArtinCompletionValued vK' hvK'na
    letI : ValuativeRel D :=
      finitePlaceArtinCompletionValuativeRel vK' hvK'na
    let vD : Valuation D ℝ≥0 := Valued.v
    letI : vD.Compatible :=
      Valuation.Compatible.ofValuation vD
    letI : Algebra C D :=
      (finitePlaceArtinRelativeCompletionRingHom
        (K := K) (K' := K') v W hW).toAlgebra
    (ValuativeRel.valuation C).HasExtension
      (ValuativeRel.valuation D) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
  let C := vK.Completion
  let D := vK'.Completion
  let eC :
      C ≃+* v.adicCompletion K :=
    (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv
  let eD :
      D ≃+* W.adicCompletion K' :=
    (relativeFinitePlaceCompletionAlgEquiv W).toRingEquiv
  let concreteBaseMap :
      v.adicCompletion K →+* W.adicCompletion K' :=
    finitePlaceAdicCompletionMap K K' v ⟨W, hW⟩
  let : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    concreteBaseMap.toAlgebra
  let : Algebra C D :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v
  let : IsUltrametricDist C :=
    finitePlaceArtinCompletionIsUltrametricDist vK hvKna
  let : Valued C ℝ≥0 :=
    finitePlaceArtinCompletionValued vK hvKna
  let vC : Valuation C ℝ≥0 := Valued.v
  let : ValuativeRel C :=
    finitePlaceArtinCompletionValuativeRel vK hvKna
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let hvK'na : IsNonarchimedean (vK' : K' → ℝ) :=
    NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W
  let : IsUltrametricDist D :=
    finitePlaceArtinCompletionIsUltrametricDist vK' hvK'na
  let : Valued D ℝ≥0 :=
    finitePlaceArtinCompletionValued vK' hvK'na
  let vD : Valuation D ℝ≥0 := Valued.v
  let : ValuativeRel D :=
    finitePlaceArtinCompletionValuativeRel vK' hvK'na
  let : vD.Compatible :=
    Valuation.Compatible.ofValuation vD
  exact
    finitePlaceArtinHasExtension_of_norm
      eC eD concreteBaseMap
      (by intro x; rfl)
      (relativeFinitePlaceCompletionAlgEquiv_symm_norm W)
      (fun x =>
        (relativeFinitePlaceCompletionRingHom_isometry
          v).norm_map_of_map_zero
            (map_zero
              (relativeFinitePlaceCompletionRingHom v)) x)
      (finitePlaceAdicCompletionMap_norm_le_one_iff
        K K' v ⟨W, hW⟩)
      (fun _ => rfl)
      (fun _ => rfl)

private theorem finitePlaceLocalArtin_norm_restriction_apply
    {C D E E' : Type}
    [Field C] [ValuativeRel C] [TopologicalSpace C]
    [IsNonarchimedeanLocalField C]
    [Field D] [ValuativeRel D] [TopologicalSpace D]
    [IsNonarchimedeanLocalField D]
    [Field E] [Field E']
    [Algebra C D] [Algebra C E] [Algebra C E']
    [Algebra D E'] [Algebra E E']
    [IsScalarTower C D E'] [IsScalarTower C E E']
    [FiniteDimensional C D] [Algebra.IsSeparable C D]
    [Valuation.HasExtension
      (ValuativeRel.valuation C) (ValuativeRel.valuation D)]
    [FiniteDimensional C E] [IsAbelianGalois C E]
    [FiniteDimensional D E'] [IsAbelianGalois D E']
    (y : Dˣ) :
    AlgEquiv.restrictNormalHom E
        ((AlgEquiv.restrictScalarsHom C)
          (LocalClassFieldTheory.abelianLocalArtinMonoidHom
            D E' y)) =
      LocalClassFieldTheory.abelianLocalArtinMonoidHom C E
        (LocalFieldTheory.normUnits C D y) :=
  DFunLike.congr_fun
    (LocalClassFieldTheory.abelianLocalArtinMonoidHom_norm_restriction
      C D E E') y

 abbrev finitePlaceNormLocalizedAut
    (F M : Type) [Field F] [Field M] [Algebra F M]
    [NumberField F]
    (v : HeightOneSpectrum (𝓞 F))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv F v) M) :=
  let vF := NumberField.HeightOneSpectrum.adicAbv F v
  letI hwF :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := F) w.1
  letI : SMul F w.1.Completion := hwF.toSMul
  letI : Algebra vF.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vF w.1 w.2
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vF w
  E ≃ₐ[vF.Completion] E

section FinitePlaceNormRestrictionInstances

variable {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')

local notation "vKₙ" =>
  NumberField.HeightOneSpectrum.adicAbv K v
local notation "vKₙ'" =>
  NumberField.HeightOneSpectrum.adicAbv K' W
local notation "Cₙ" =>
  finitePlaceNormCompletion K v
local notation "Dₙ" =>
  finitePlaceNormCompletion K' W
local notation "Eₙ" =>
  finitePlaceNormLocalizedCompletion K L v w
local notation "Eₙ'" =>
  finitePlaceNormLocalizedCompletion K' L' W w'

local instance finitePlaceNormLowerExtensionAlgebra :
    Algebra K w.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra
    (K := K) w.1

local instance finitePlaceNormLowerExtensionSMul :
    SMul K w.1.Completion :=
  (finitePlaceNormLowerExtensionAlgebra v w).toSMul

local instance finitePlaceNormLowerCompletionAlgebra :
    Algebra Cₙ w.1.Completion :=
  AbsoluteValue.completionAlgebra vKₙ w.1 w.2

local instance finitePlaceNormLowerGlobalAlgebra :
    Algebra K Eₙ :=
  LocalClassFieldTheory.localizedCompletionGlobalAlgebra vKₙ w

local instance finitePlaceNormUpperExtensionAlgebra :
    Algebra K' w'.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra
    (K := K') w'.1

local instance finitePlaceNormUpperExtensionSMul :
    SMul K' w'.1.Completion :=
  (finitePlaceNormUpperExtensionAlgebra W w').toSMul

local instance finitePlaceNormUpperCompletionAlgebra :
    Algebra Dₙ w'.1.Completion :=
  AbsoluteValue.completionAlgebra vKₙ' w'.1 w'.2

local instance finitePlaceNormUpperGlobalAlgebra :
    Algebra K' Eₙ' :=
  LocalClassFieldTheory.localizedCompletionGlobalAlgebra vKₙ' w'

local instance finitePlaceNormLowerNontriviallyNormedField :
    NontriviallyNormedField Cₙ :=
  absoluteValueExtension_completionNontriviallyNormedField
    vKₙ (RayClass.adicAbv_isNontrivial v)

local instance finitePlaceNormLowerLocallyCompactSpace :
    LocallyCompactSpace Cₙ :=
  AbsoluteValue.Completion.locallyCompactSpace
    (finitePlaceCompletionBaseMap_isometry v)

local instance finitePlaceNormUpperNontriviallyNormedField :
    NontriviallyNormedField Dₙ :=
  absoluteValueExtension_completionNontriviallyNormedField
    vKₙ' (RayClass.adicAbv_isNontrivial W)

local instance finitePlaceNormUpperLocallyCompactSpace :
    LocallyCompactSpace Dₙ :=
  AbsoluteValue.Completion.locallyCompactSpace
    (finitePlaceCompletionBaseMap_isometry W)

local instance finitePlaceNormLowerLocalizedFiniteDimensional :
    FiniteDimensional Cₙ Eₙ :=
  AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
    vKₙ (RayClass.adicAbv_isNontrivial v) w

local instance finitePlaceNormLowerLocalizedAbelianGalois :
    IsAbelianGalois Cₙ Eₙ :=
  LocalClassFieldTheory.localizedCompletion_isAbelianGalois
    vKₙ (RayClass.adicAbv_isNontrivial v) w

local instance finitePlaceNormUpperLocalizedFiniteDimensional :
    FiniteDimensional Dₙ Eₙ' :=
  AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
    vKₙ' (RayClass.adicAbv_isNontrivial W) w'

local instance finitePlaceNormUpperLocalizedAbelianGalois :
    IsAbelianGalois Dₙ Eₙ' :=
  LocalClassFieldTheory.localizedCompletion_isAbelianGalois
    vKₙ' (RayClass.adicAbv_isNontrivial W) w'

local instance finitePlaceNormLowerUltrametric :
    IsUltrametricDist Cₙ :=
  finitePlaceArtinCompletionIsUltrametricDist vKₙ
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v)

local instance finitePlaceNormLowerValued :
    Valued Cₙ ℝ≥0 :=
  finitePlaceArtinCompletionValued vKₙ
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v)

local instance finitePlaceNormLowerValuationNontrivial :
    (Valued.v : Valuation Cₙ ℝ≥0).IsNontrivial :=
  (inferInstance :
    (NormedField.valuation (K := Cₙ)).IsNontrivial)

local instance finitePlaceNormLowerValuativeRel :
    ValuativeRel Cₙ :=
  finitePlaceArtinCompletionValuativeRel vKₙ
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v)

local instance finitePlaceNormLowerValuationCompatible :
    (Valued.v : Valuation Cₙ ℝ≥0).Compatible :=
  Valuation.Compatible.ofValuation
    (Valued.v : Valuation Cₙ ℝ≥0)

local instance finitePlaceNormLowerValuativeRelNontrivial :
    ValuativeRel.IsNontrivial Cₙ :=
  (ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation Cₙ ℝ≥0)).2 inferInstance

local instance finitePlaceNormLowerLocalField :
    IsNonarchimedeanLocalField Cₙ :=
  finitePlaceArtinCompletionIsNonarchimedeanLocalField vKₙ
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v)

local instance finitePlaceNormUpperUltrametric :
    IsUltrametricDist Dₙ :=
  finitePlaceArtinCompletionIsUltrametricDist vKₙ'
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W)

local instance finitePlaceNormUpperValued :
    Valued Dₙ ℝ≥0 :=
  finitePlaceArtinCompletionValued vKₙ'
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W)

local instance finitePlaceNormUpperValuationNontrivial :
    (Valued.v : Valuation Dₙ ℝ≥0).IsNontrivial :=
  (inferInstance :
    (NormedField.valuation (K := Dₙ)).IsNontrivial)

local instance finitePlaceNormUpperValuativeRel :
    ValuativeRel Dₙ :=
  finitePlaceArtinCompletionValuativeRel vKₙ'
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W)

local instance finitePlaceNormUpperValuationCompatible :
    (Valued.v : Valuation Dₙ ℝ≥0).Compatible :=
  Valuation.Compatible.ofValuation
    (Valued.v : Valuation Dₙ ℝ≥0)

local instance finitePlaceNormUpperValuativeRelNontrivial :
    ValuativeRel.IsNontrivial Dₙ :=
  (ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation Dₙ ℝ≥0)).2 inferInstance

local instance finitePlaceNormUpperLocalField :
    IsNonarchimedeanLocalField Dₙ :=
  finitePlaceArtinCompletionIsNonarchimedeanLocalField vKₙ'
    (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K' W)

 noncomputable def finitePlaceNormRestrictedArtin
    [NumberField L]
    (hW : finitePlaceBelow (K := K) W = v)
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (y : Dₙˣ) :
    finitePlaceNormLocalizedAut K L v w := by
  exact
    finitePlaceCrossLocalRestrictionMonoidHom
      (K := K) (L := L) (K' := K') (L' := L')
      v W hW w w' hcentres
      (finitePlaceLocalArtinMonoidHom
        (K := K') (L := L') W w'
        (finitePlaceCompletionUnitsContinuousMulEquiv W y))

 noncomputable def finitePlaceNormLowerArtin
    (hW : finitePlaceBelow (K := K) W = v)
    (y : Dₙˣ) :
    finitePlaceNormLocalizedAut K L v w := by
  exact
    finitePlaceLocalArtinMonoidHom
      (K := K) (L := L) v w
      (finitePlaceCompletionUnitsContinuousMulEquiv v
      (finitePlaceRelativeNormUnits
          (K := K) (K' := K') v W hW y))

 noncomputable def finitePlaceNormUpperRawArtin
    (y : Dₙˣ) :
    finitePlaceNormLocalizedAut K' L' W w' :=
  LocalClassFieldTheory.abelianLocalArtinMonoidHom
    Dₙ Eₙ' y

 noncomputable def finitePlaceNormLowerRawArtin
    (hW : finitePlaceBelow (K := K) W = v)
    (y : Dₙˣ) :
    finitePlaceNormLocalizedAut K L v w :=
  LocalClassFieldTheory.abelianLocalArtinMonoidHom
    Cₙ Eₙ
    (finitePlaceRelativeNormUnits
      (K := K) (K' := K') v W hW y)

private theorem finitePlaceNormUpperArtin_eq_raw
    (y : Dₙˣ) :
    finitePlaceLocalArtinMonoidHom
        (K := K') (L := L') W w'
        (finitePlaceCompletionUnitsContinuousMulEquiv W y) =
      finitePlaceNormUpperRawArtin
        (K' := K') (L' := L') W w' y := by
  rw [
    finitePlaceLocalArtinMonoidHom_apply
      (K := K') (L := L') W w'
        (finitePlaceCompletionUnitsContinuousMulEquiv W y)]
  have hy :
      (↑(finitePlaceCompletionUnitsContinuousMulEquiv W) :
          Dₙˣ ≃* (W.adicCompletion K')ˣ).symm
          (finitePlaceCompletionUnitsContinuousMulEquiv W y) =
        y :=
    (finitePlaceCompletionUnitsContinuousMulEquiv W).symm_apply_apply y
  rw [hy]
  rfl

private theorem finitePlaceNormLowerArtin_eq_raw
    (hW : finitePlaceBelow (K := K) W = v)
    (y : Dₙˣ) :
    finitePlaceNormLowerArtin
        (K := K) (L := L) (K' := K')
        v W w hW y =
      finitePlaceNormLowerRawArtin
        (K := K) (L := L) (K' := K')
        v W w hW y := by
  unfold finitePlaceNormLowerArtin
  rw [
    finitePlaceLocalArtinMonoidHom_apply
      (K := K) (L := L) v w
        (finitePlaceCompletionUnitsContinuousMulEquiv v
          (finitePlaceRelativeNormUnits
            (K := K) (K' := K') v W hW y))]
  have hy :
      (↑(finitePlaceCompletionUnitsContinuousMulEquiv v) :
          Cₙˣ ≃* (v.adicCompletion K)ˣ).symm
          (finitePlaceCompletionUnitsContinuousMulEquiv v
            (finitePlaceRelativeNormUnits
              (K := K) (K' := K') v W hW y)) =
        finitePlaceRelativeNormUnits
          (K := K) (K' := K') v W hW y :=
    (finitePlaceCompletionUnitsContinuousMulEquiv v).symm_apply_apply _
  rw [hy]
  rfl

private theorem finitePlaceNormRawArtin_naturality
    [NumberField L]
    (hW : finitePlaceBelow (K := K) W = v)
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (y : Dₙˣ) :
    finitePlaceCrossLocalRestrictionMonoidHom
        (K := K) (L := L) (K' := K') (L' := L')
        v W hW w w' hcentres
        (finitePlaceNormUpperRawArtin
          (K' := K') (L' := L') W w' y) =
      finitePlaceNormLowerRawArtin
        (K := K) (L := L) (K' := K')
        v W w hW y := by
  let C := finitePlaceNormCompletion K v
  let D := finitePlaceNormCompletion K' W
  let E := finitePlaceNormLocalizedCompletion K L v w
  let E' := finitePlaceNormLocalizedCompletion K' L' W w'
  let : Algebra C D :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  let : ContinuousSMul C D :=
    continuousSMul_of_algebraMap C D <|
      finitePlaceArtinRelativeCompletionRingHom_continuous
        (K := K) (K' := K') v W hW
  let : FiniteDimensional C D :=
    FiniteDimensional.of_locallyCompactSpace C
  let : CharZero C :=
    charZero_of_injective_algebraMap
      (algebraMap K C).injective
  let : Algebra.IsIntegral C D :=
    Algebra.IsIntegral.of_finite C D
  let : Algebra.IsSeparable C D :=
    Algebra.IsSeparable.of_integral C D
  let : Algebra E E' :=
    (finitePlaceArtinLocalizedCompletionRingHom
      (K := K) (L := L) (K' := K') (L' := L')
      v W w w' hcentres).toAlgebra
  let : Algebra C E' :=
    ((algebraMap D E').comp (algebraMap C D)).toAlgebra
  let : IsScalarTower C D E' :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C E E' :=
    IsScalarTower.of_algebraMap_eq' <| by
      apply RingHom.ext
      intro x
      exact
        finitePlaceArtinLocalizedCompletion_towerPoint
          (K := K) (L := L) (K' := K') (L' := L')
          v W hW w w' hcentres x
  let :
      (ValuativeRel.valuation C).HasExtension
        (ValuativeRel.valuation D) :=
    finitePlaceArtinCompletionHasExtension
      (K := K) (K' := K') v W hW
  let hGaloisE : IsGalois C E :=
    (inferInstance : IsAbelianGalois C E).toIsGalois
  let : Normal C E := hGaloisE.to_normal
  unfold finitePlaceNormUpperRawArtin
  unfold finitePlaceNormLowerRawArtin
  change
    AlgEquiv.restrictNormalHom E
        ((AlgEquiv.restrictScalarsHom C)
          (LocalClassFieldTheory.abelianLocalArtinMonoidHom
            D E' y)) =
      LocalClassFieldTheory.abelianLocalArtinMonoidHom C E
        (LocalFieldTheory.normUnits C D y)
  exact finitePlaceLocalArtin_norm_restriction_apply y

private theorem finitePlaceNormLocalizedArtin_naturality
    [NumberField L]
    (hW : finitePlaceBelow (K := K) W = v)
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (y : Dₙˣ) :
    finitePlaceNormRestrictedArtin
        (K := K) (L := L) (K' := K') (L' := L')
        v W w w' hW hcentres y =
      finitePlaceNormLowerArtin
        (K := K) (L := L) (K' := K')
        v W w hW y := by
  calc
    _ =
        finitePlaceCrossLocalRestrictionMonoidHom
          (K := K) (L := L) (K' := K') (L' := L')
          v W hW w w' hcentres
          (finitePlaceNormUpperRawArtin
            (K' := K') (L' := L') W w' y) := by
      unfold finitePlaceNormRestrictedArtin
      exact congrArg
        (finitePlaceCrossLocalRestrictionMonoidHom
          (K := K) (L := L) (K' := K') (L' := L')
          v W hW w w' hcentres)
        (finitePlaceNormUpperArtin_eq_raw
          (K' := K') (L' := L') W w' y)
    _ =
        finitePlaceNormLowerRawArtin
          (K := K) (L := L) (K' := K')
          v W w hW y :=
      finitePlaceNormRawArtin_naturality
        (K := K) (L := L) (K' := K') (L' := L')
        v W w w' hW hcentres y
    _ =
        finitePlaceNormLowerArtin
          (K := K) (L := L) (K' := K')
          v W w hW y :=
      (finitePlaceNormLowerArtin_eq_raw
        (K := K) (L := L) (K' := K')
        v W w hW y).symm

private theorem
    finitePlaceLocalArtinMonoidHom_norm_restriction_localized
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (y : (finitePlaceNormCompletion K' W)ˣ) :
    finitePlaceCrossLocalRestrictionMonoidHom
        (K := K) (L := L) (K' := K') (L' := L')
        v W hW w w' hcentres
        (finitePlaceLocalArtinMonoidHom
          (K := K') (L := L') W w'
          (finitePlaceCompletionUnitsContinuousMulEquiv W y)) =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w
        (finitePlaceCompletionUnitsContinuousMulEquiv v
          (finitePlaceRelativeNormUnits
            (K := K) (K' := K') v W hW y)) := by
  calc
    _ =
        finitePlaceNormRestrictedArtin
          (K := K) (L := L) (K' := K') (L' := L')
          v W w w' hW hcentres y :=
      rfl
    _ =
        finitePlaceNormLowerArtin
          (K := K) (L := L) (K' := K')
          v W w hW y :=
      finitePlaceNormLocalizedArtin_naturality
        (K := K) (L := L) (K' := K') (L' := L')
        v W w w' hW hcentres y
    _ = _ :=
      rfl

/-- The local Artin maps attached to specified finite places commute
with the norm between their concrete adic completions. -/
theorem finitePlaceLocalArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [NumberField L]
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w)
    (x : (W.adicCompletion K')ˣ) :
    letI : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
      (finitePlaceAdicCompletionMap
        K K' v ⟨W, hW⟩).toAlgebra
    finitePlaceCrossLocalRestrictionMonoidHom
        (K := K) (L := L) (K' := K') (L' := L')
        v W hW w w' hcentres
        (finitePlaceLocalArtinMonoidHom
          (K := K') (L := L') W w' x) =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K') x) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let vK' := NumberField.HeightOneSpectrum.adicAbv K' W
  let C := vK.Completion
  let D := vK'.Completion
  let eCUnits :
      Cˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let eDUnits :
      Dˣ ≃* (W.adicCompletion K')ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv W
  let : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    (finitePlaceAdicCompletionMap
      K K' v ⟨W, hW⟩).toAlgebra
  let : Algebra C D :=
    (finitePlaceArtinRelativeCompletionRingHom
      (K := K) (K' := K') v W hW).toAlgebra
  calc
    finitePlaceCrossLocalRestrictionMonoidHom
        (K := K) (L := L) (K' := K') (L' := L')
        v W hW w w' hcentres
        (finitePlaceLocalArtinMonoidHom
          (K := K') (L := L') W w' x) =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w
        (eCUnits
          (finitePlaceRelativeNormUnits
            (K := K) (K' := K') v W hW
            (eDUnits.symm x))) :=
      by
        have h :=
          finitePlaceLocalArtinMonoidHom_norm_restriction_localized
            (K := K) (L := L) (K' := K') (L' := L')
            v W hW w w' hcentres (eDUnits.symm x)
        change
          finitePlaceCrossLocalRestrictionMonoidHom
              (K := K) (L := L) (K' := K') (L' := L')
              v W hW w w' hcentres
              (finitePlaceLocalArtinMonoidHom
                (K := K') (L := L') W w'
                (eDUnits (eDUnits.symm x))) =
            finitePlaceLocalArtinMonoidHom
              (K := K) (L := L) v w
              (eCUnits
                (finitePlaceRelativeNormUnits
                  (K := K) (K' := K') v W hW
                  (eDUnits.symm x))) at h
        rw [eDUnits.apply_symm_apply] at h
        exact h
    _ =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K') x) :=
      congrArg
        (finitePlaceLocalArtinMonoidHom
          (K := K) (L := L) v w)
        (finitePlaceArtinConcreteNormUnits
          (K := K) (K' := K') v W hW x)

end FinitePlaceNormRestrictionInstances

/-- The local Artin map attached to specified finite places carries a
local norm to the restriction of the upper Artin element. -/
theorem
    finitePlaceArtinMonoidHomOfExtension_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K' W) L')
    (hcentres :
      letI : NumberField L :=
        NumberField.of_module_finite K L
      finitePlaceBelow (K := L)
          (finitePlaceExtensionCentre
            (K := K') (L := L') W w') =
        finitePlaceExtensionCentre
          (K := K) (L := L) v w) :
    letI : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
      (finitePlaceAdicCompletionMap
        K K' v ⟨W, hW⟩).toAlgebra
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (finitePlaceArtinMonoidHomOfExtension
          (K := K') (L := L') W w') =
      (finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w).comp
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K')) := by
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    (finitePlaceAdicCompletionMap
      K K' v ⟨W, hW⟩).toAlgebra
  let globalRestriction :
      (L' ≃ₐ[K'] L') →* (L ≃ₐ[K] L) :=
    (AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K)
  let localUpper :=
    finitePlaceLocalArtinMonoidHom
      (K := K') (L := L') W w'
  let localLower :=
    finitePlaceLocalArtinMonoidHom
      (K := K) (L := L) v w
  let localRestriction :=
    finitePlaceCrossLocalRestrictionMonoidHom
      (K := K) (L := L) (K' := K') (L' := L')
      v W hW w w' hcentres
  let norm :=
    LocalFieldTheory.normUnits
      (v.adicCompletion K) (W.adicCompletion K')
  calc
    globalRestriction.comp
        (finitePlaceArtinMonoidHomOfExtension
          (K := K') (L := L') W w') =
      globalRestriction.comp
        ((finitePlaceLocalToGlobalMonoidHom
          (K := K') (L := L') W w').comp localUpper) :=
      congrArg
        (fun f => globalRestriction.comp f)
        (finitePlaceArtinMonoidHomOfExtension_factor
          (K := K') (L := L') W w')
    _ =
        (globalRestriction.comp
          (finitePlaceLocalToGlobalMonoidHom
            (K := K') (L := L') W w')).comp localUpper := by
      rfl
    _ =
        ((finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v w).comp
          localRestriction).comp localUpper :=
      congrArg
        (fun f :
            finitePlaceNormLocalizedAut K' L' W w' →*
              (L ≃ₐ[K] L) =>
          f.comp localUpper)
        (by
          apply MonoidHom.ext
          intro tau
          exact
            finitePlaceCrossDecompositionTransport
              (K := K) (L := L) (K' := K') (L' := L')
              v W hW w w' hcentres tau)
    _ =
        (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v w).comp
          (localRestriction.comp localUpper) := by
      rfl
    _ =
        (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v w).comp
          (localLower.comp norm) :=
      congrArg
        (fun f => (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v w).comp f)
        (by
          apply MonoidHom.ext
          intro x
          exact
            finitePlaceLocalArtinMonoidHom_norm_restriction
              (K := K) (L := L) (K' := K') (L' := L')
              v W hW w w' hcentres x)
    _ =
        ((finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v w).comp localLower).comp norm := by
      rfl
    _ =
        (finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := L) v w).comp norm :=
      congrArg
        (fun f => f.comp norm)
        (finitePlaceArtinMonoidHomOfExtension_factor
          (K := K) (L := L) v w).symm

/-- Finite-place norm--restriction compatibility.  Restriction of the upper
local Artin
factor is the lower local Artin factor after the norm between the
corresponding concrete adic completions. -/
theorem chosenFinitePlaceArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (W : HeightOneSpectrum (𝓞 K')) :
    let v := finitePlaceBelow (K := K) W
    letI : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
      (finitePlaceAdicCompletionMap
        K K' v ⟨W, rfl⟩).toAlgebra
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenFinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K')) := by
  let : NumberField L := NumberField.of_module_finite K L
  dsimp only
  let v :=
    finitePlaceBelow (K := K) W
  let w' :=
    chosenFinitePlaceExtension
      (L := L') W
  let U' :=
    finitePlaceExtensionCentre
      (K := K') (L := L') W w'
  let U :=
    finitePlaceBelow (K := L) U'
  have hUK : finitePlaceBelow (K := K) U = v := by
    calc
      finitePlaceBelow (K := K) U =
          finitePlaceBelow (K := K) U' := by
        exact
          finitePlaceBelow_finitePlaceBelow
            (K := K) (M := L) (L := L') U'
      _ =
          finitePlaceBelow (K := K)
            (finitePlaceBelow (K := K') U') := by
        symm
        exact
          finitePlaceBelow_finitePlaceBelow
            (K := K) (M := K') (L := L') U'
      _ = finitePlaceBelow (K := K) W := by
        rw [
          finitePlaceBelow_finitePlaceExtensionCentre
            (K := K') (L := L') W w']
      _ = v := rfl
  let Uv :
      {Q : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) Q = v} :=
    ⟨U, hUK⟩
  let w :
      AbsoluteValueExtension
        (NumberField.HeightOneSpectrum.adicAbv K v) L :=
    (finitePlaceExtensionEquivAbove
      (K := K) (L := L) v).symm Uv
  have hwCentre :
      finitePlaceExtensionCentre
          (K := K) (L := L) v w = U := by
    have h :=
      congrArg Subtype.val
        ((finitePlaceExtensionEquivAbove
          (K := K) (L := L) v).apply_symm_apply Uv)
    simpa only [
      finitePlaceExtensionEquivAbove_coe
    ] using h
  let : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
    (finitePlaceAdicCompletionMap
      K K' v ⟨W, rfl⟩).toAlgebra
  calc
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenFinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w).comp
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K')) := by
      exact
        finitePlaceArtinMonoidHomOfExtension_norm_restriction
          (K := K) (L := L) v W rfl w w'
          (by
            change
              finitePlaceBelow (K := L) U' =
                finitePlaceExtensionCentre
                  (K := K) (L := L) v w
            rw [hwCentre])
    _ =
      (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K')) := by
      change
        (finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := L) v w).comp
            (LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.adicCompletion K')) =
          (finitePlaceArtinMonoidHomOfExtension
            (K := K) (L := L) v
              (chosenFinitePlaceExtension
                (L := L) v)).comp
            (LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.adicCompletion K'))
      exact congrArg
        (fun f : (v.adicCompletion K)ˣ →* (L ≃ₐ[K] L) =>
          f.comp
            (LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.adicCompletion K')))
        (finitePlaceArtinMonoidHomOfExtension_eq
          (K := K) (L := L) v w
          (chosenFinitePlaceExtension
            (L := L) v))

/-- Finite-place norm--restriction with the lower place supplied
explicitly.  This form keeps the equality proof in the completion
algebra and avoids dependent elimination through adic-completion
types. -/
theorem chosenFinitePlaceArtinMonoidHom_norm_restriction_of_below_eq
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L']
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 K'))
    (hW : finitePlaceBelow (K := K) W = v) :
    letI : Algebra (v.adicCompletion K) (W.adicCompletion K') :=
      (finitePlaceAdicCompletionMap
        K K' v ⟨W, hW⟩).toAlgebra
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (chosenFinitePlaceArtinMonoidHom
          (K := K') (L := L') W) =
      (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v).comp
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion K')) := by
  subst v
  exact
    chosenFinitePlaceArtinMonoidHom_norm_restriction
      (K := K) (L := L) (K' := K') (L' := L') W

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Core
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Image and kernel of finite-place Artin homomorphisms

This module identifies the image with the chosen decomposition group and the kernel with the chosen local norm subgroup.
-/

open scoped Classical IsMulCommutative NNReal NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The image of the chosen finite-place Artin homomorphism is exactly
the chosen decomposition group. -/
theorem chosenFinitePlaceArtinMonoidHom_range
    (v : HeightOneSpectrum (𝓞 K)) :
    (chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v).range =
      finitePlaceDecompositionGroup
        (K := K) (L := L) v := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  let :=
    LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  let : IsAbelianGalois vK.Completion E :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK w
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v)
  let : IsUltrametricDist vK.Completion :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (AbsoluteValue.completionAbsoluteValue_isNonarchimedean
        vK
        (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
          K v))
  let : Valued vK.Completion ℝ≥0 :=
    NormedField.toValued
  let vC : Valuation vK.Completion ℝ≥0 :=
    Valued.v
  let : vC.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  let : ValuativeRel vK.Completion :=
    ValuativeRel.ofValuation vC
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vC).2
      inferInstance
  let : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  let : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let eD :
      absoluteValueDecompositionGroup K w.1 ≃*
        (E ≃ₐ[vK.Completion] E) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let eK :
      vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  have hsurjective :
      Function.Surjective
        (eD.symm.toMonoidHom.comp
          ((LocalClassFieldTheory.abelianLocalArtinMonoidHom
            vK.Completion E).comp
              eK.symm.toMonoidHom)) :=
    eD.symm.surjective.comp
      ((LocalClassFieldTheory.abelianLocalArtinMonoidHom_surjective
          vK.Completion E).comp
        eK.symm.surjective)
  change
    MonoidHom.range
        ((absoluteValueDecompositionGroup K w.1).subtype.comp
          (eD.symm.toMonoidHom.comp
            ((LocalClassFieldTheory.abelianLocalArtinMonoidHom
              vK.Completion E).comp
                eK.symm.toMonoidHom))) =
      absoluteValueDecompositionGroup K w.1
  rw [
    MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr hsurjective,
    ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]

/-- The kernel of the concrete finite-place Artin homomorphism is
exactly the chosen local norm subgroup. -/
theorem chosenFinitePlaceArtinMonoidHom_ker
    (v : HeightOneSpectrum (𝓞 K)) :
    MonoidHom.ker
        (chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let :=
    LocalClassFieldTheory.localizedCompletionGlobalAlgebra vK w
  let :=
    LocalClassFieldTheory.localizedCompletionIsScalarTower vK w
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite vK hvK w
  let : IsAbelianGalois vK.Completion E :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK w
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v)
  let : IsUltrametricDist vK.Completion :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (AbsoluteValue.completionAbsoluteValue_isNonarchimedean
        vK
        (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
          K v))
  let : Valued vK.Completion ℝ≥0 :=
    NormedField.toValued
  let vC : Valuation vK.Completion ℝ≥0 :=
    Valued.v
  let : vC.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  let : ValuativeRel vK.Completion :=
    ValuativeRel.ofValuation vC
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vC).2
      inferInstance
  let : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  let : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let eD :
      absoluteValueDecompositionGroup K w.1 ≃*
        (E ≃ₐ[vK.Completion] E) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let eK :
      vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let localArtin :=
    LocalClassFieldTheory.abelianLocalArtinMonoidHom
      vK.Completion E
  change
    MonoidHom.ker
        ((absoluteValueDecompositionGroup K w.1).subtype.comp
          (eD.symm.toMonoidHom.comp
            (localArtin.comp eK.symm.toMonoidHom))) =
      (localNormSubgroup vK.Completion E).map
        eK.toMonoidHom
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    change
      (absoluteValueDecompositionGroup K w.1).subtype
          (eD.symm (localArtin (eK.symm x))) = 1 at hx
    have hxSubgroup :
        eD.symm (localArtin (eK.symm x)) = 1 := by
      apply Subtype.coe_injective
      exact hx
    have hxLocal :
        localArtin (eK.symm x) = 1 := by
      apply eD.symm.injective
      simpa only [map_one] using hxSubgroup
    have hxKer :
        eK.symm x ∈ MonoidHom.ker localArtin :=
      hxLocal
    have hxNorm :
        eK.symm x ∈ localNormSubgroup vK.Completion E := by
      rw [
        LocalClassFieldTheory.abelianLocalArtinMonoidHom_ker
      ] at hxKer
      exact hxKer
    exact
      ⟨eK.symm x, hxNorm, eK.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    have hyKer :
        y ∈ MonoidHom.ker localArtin := by
      rw [
        LocalClassFieldTheory.abelianLocalArtinMonoidHom_ker
      ]
      exact hy
    have hyArtin : localArtin y = 1 := hyKer
    change
      (absoluteValueDecompositionGroup K w.1).subtype
          (eD.symm (localArtin (eK.symm (eK y)))) = 1
    simp only [eK.symm_apply_apply, hyArtin, map_one]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FinitePlaceArtinQuotient
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Finite-place Artin quotients

For a finite abelian extension of number fields, the chosen local
Artin homomorphism has image equal to the actual decomposition group
and kernel equal to the chosen local norm subgroup.  Restricting its
codomain and applying the first isomorphism theorem therefore
identifies the concrete local norm quotient with the decomposition
group.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- The chosen finite-place Artin homomorphism with codomain restricted
to the actual decomposition group at the chosen place above `v`. -/
noncomputable def chosenFinitePlaceArtinToDecompositionGroup
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →*
      _root_.finitePlaceDecompositionGroup
        (K := K) (L := L) v :=
  (Reciprocity.chosenFinitePlaceArtinMonoidHom
      (K := K) (L := L) v).codRestrict
    (_root_.finitePlaceDecompositionGroup
      (K := K) (L := L) v)
    (fun x => by
      rw [
        ← Reciprocity.chosenFinitePlaceArtinMonoidHom_range
          (K := K) (L := L) v]
      exact ⟨x, rfl⟩)

/-- The decomposition-group-valued finite-place Artin homomorphism is
surjective. -/
theorem chosenFinitePlaceArtinToDecompositionGroup_surjective
    (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective
      (chosenFinitePlaceArtinToDecompositionGroup
        (K := K) (L := L) v) := by
  intro g
  have hg :
      (g : L ≃ₐ[K] L) ∈
        (Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v).range := by
    rw [
      Reciprocity.chosenFinitePlaceArtinMonoidHom_range
        (K := K) (L := L) v]
    exact g.property
  obtain ⟨x, hx⟩ := hg
  refine ⟨x, ?_⟩
  exact Subtype.ext hx

/-- The kernel of the decomposition-group-valued finite-place Artin
homomorphism is exactly the chosen local norm subgroup. -/
theorem chosenFinitePlaceArtinToDecompositionGroup_ker
    (v : HeightOneSpectrum (𝓞 K)) :
    MonoidHom.ker
        (chosenFinitePlaceArtinToDecompositionGroup
          (K := K) (L := L) v) =
      _root_.chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  rw [chosenFinitePlaceArtinToDecompositionGroup,
    MonoidHom.ker_codRestrict,
    Reciprocity.chosenFinitePlaceArtinMonoidHom_ker]

/-- The first-isomorphism identification of the chosen local norm
quotient with the actual finite-place decomposition group. -/
noncomputable def chosenFinitePlaceNormQuotientEquivDecompositionGroup
    (v : HeightOneSpectrum (𝓞 K)) :
    _root_.ChosenFinitePlaceNormQuotient
        (K := K) (L := L) v ≃*
      _root_.finitePlaceDecompositionGroup
        (K := K) (L := L) v :=
  QuotientGroup.liftEquiv
    (_root_.chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)
    (chosenFinitePlaceArtinToDecompositionGroup_surjective
      (K := K) (L := L) v)
    (chosenFinitePlaceArtinToDecompositionGroup_ker
      (K := K) (L := L) v).symm

/-- On a quotient representative, the finite-place first-isomorphism
equivalence is the decomposition-group-valued Artin map. -/
@[simp]
theorem chosenFinitePlaceNormQuotientEquivDecompositionGroup_mk
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    chosenFinitePlaceNormQuotientEquivDecompositionGroup
        (K := K) (L := L) v
        (QuotientGroup.mk x) =
      chosenFinitePlaceArtinToDecompositionGroup
        (K := K) (L := L) v x := by
  rfl

/-- The order of the chosen finite-place norm quotient is the actual
local extension degree. -/
theorem chosenFinitePlaceNormQuotient_card_eq_finitePlaceLocalDegree
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card
        (_root_.ChosenFinitePlaceNormQuotient
          (K := K) (L := L) v) =
      _root_.finitePlaceLocalDegree
        (K := K) (L := L) v := by
  calc
    Nat.card
        (_root_.ChosenFinitePlaceNormQuotient
          (K := K) (L := L) v) =
        Nat.card
          (_root_.finitePlaceDecompositionGroup
            (K := K) (L := L) v) :=
      Nat.card_congr
        (chosenFinitePlaceNormQuotientEquivDecompositionGroup
          (K := K) (L := L) v).toEquiv
    _ =
        _root_.finitePlaceLocalDegree
          (K := K) (L := L) v :=
      _root_.finitePlaceDecompositionGroup_card_eq_localDegree
        (K := K) (L := L) v

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicTorsionFixedField
section



















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
















set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The cyclotomic torsion fixed field

`rationalCyclotomicField` now denotes the actual field `ℚ(μ∞)` inside
`SeparableClosure ℚ`.  Its actual Galois group is therefore the standard
mathlib type
`rationalCyclotomicField ≃ₐ[ℚ] rationalCyclotomicField`; its finite
cyclotomic levels form a divisibility-directed system with supremum the
whole field.  The torsion fixed field is the actual
intermediate field `rationalCyclotomicTorsionFixedField`.

The actual continuous cyclotomic character identifies the full Galois
group with `ℤ̂ˣ`.  Applying infinite Galois correspondence to the actual
torsion closure and the group-theoretic decomposition of `ℤ̂ˣ` gives the
cyclotomic `ℤ̂`-extension.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open scoped IsMulCommutative
open KummerTheory
open ClassFormation

 noncomputable def rationalCyclotomicTorsionRestrictionEquiv :
    (rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) ⧸
        rationalCyclotomicTorsionClosure.toSubgroup ≃ₜ*
      (rationalCyclotomicTorsionFixedField ≃ₐ[ℚ]
        rationalCyclotomicTorsionFixedField) := by
  let _ : T2Space
      (rationalCyclotomicTorsionFixedField ≃ₐ[ℚ]
        rationalCyclotomicTorsionFixedField) :=
    krullTopology_t2
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.continuousMulEquivOfCompactToT2
      (InfiniteGalois.normalAutEquivQuotient
        (k := ℚ) (K := rationalCyclotomicField)
        rationalCyclotomicTorsionClosure)
      (by
        rw [←
          QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
        exact
          InfiniteGalois.restrictNormalHom_continuous
            rationalCyclotomicTorsionFixedField)

/-- The Galois group of the actual torsion fixed field in
`ℚ(μ∞)` is the additive group of the profinite integers, written
multiplicatively. -/
noncomputable def rationalCyclotomicTorsionFixedFieldGalEquivZHat :
    (rationalCyclotomicTorsionFixedField ≃ₐ[ℚ]
      rationalCyclotomicTorsionFixedField) ≃ₜ*
        Multiplicative ZHat := by
  exact rationalCyclotomicTorsionRestrictionEquiv.symm.trans <|
    torsionQuotientEquivOfZHatMulDecomposition
      (rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField)
      CyclotomicFinitePart
      (rationalCyclotomicCharacterContinuousMulEquiv.trans
        zHatUnitsDecomposition)
      dense_torsion_cyclotomicFinitePart

private theorem rationalCyclotomicTorsionRestrictionEquiv_apply_mk
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    rationalCyclotomicTorsionRestrictionEquiv
        (QuotientGroup.mk σ) =
      AlgEquiv.restrictNormalHom
        rationalCyclotomicTorsionFixedField σ := by
  exact
    InfiniteGalois.normalAutEquivQuotient_apply
      rationalCyclotomicTorsionClosure σ

private theorem rationalCyclotomicTorsionRestrictionEquiv_symm_restrictNormal
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    rationalCyclotomicTorsionRestrictionEquiv.symm
        (AlgEquiv.restrictNormalHom
          rationalCyclotomicTorsionFixedField σ) =
      QuotientGroup.mk σ := by
  apply rationalCyclotomicTorsionRestrictionEquiv.symm_apply_eq.mpr
  exact (rationalCyclotomicTorsionRestrictionEquiv_apply_mk σ).symm

private theorem rationalCyclotomicTorsionCoordinate_restrictNormal
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    torsionQuotientEquivOfZHatMulDecomposition
        (rationalCyclotomicField ≃ₐ[ℚ]
          rationalCyclotomicField)
        CyclotomicFinitePart
        (rationalCyclotomicCharacterContinuousMulEquiv.trans
          zHatUnitsDecomposition)
        dense_torsion_cyclotomicFinitePart
        (rationalCyclotomicTorsionRestrictionEquiv.symm
          (AlgEquiv.restrictNormalHom
            rationalCyclotomicTorsionFixedField σ)) =
      (zHatUnitsDecomposition
        (rationalCyclotomicCharacterContinuousMulEquiv σ)).1 := by
  rw [rationalCyclotomicTorsionRestrictionEquiv_symm_restrictNormal]
  exact
    torsionQuotientEquivOfZHatMulDecomposition_mk
      (rationalCyclotomicField ≃ₐ[ℚ] rationalCyclotomicField)
      CyclotomicFinitePart
      (rationalCyclotomicCharacterContinuousMulEquiv.trans
        zHatUnitsDecomposition)
      dense_torsion_cyclotomicFinitePart σ

/-- Restriction of an actual automorphism of the full rational
cyclotomic field to the torsion fixed field is sent to the genuine
torsion-free coordinate of its cyclotomic character. -/
@[simp]
theorem
    rationalCyclotomicTorsionFixedFieldGalEquivZHat_restrictNormal
    (σ :
      rationalCyclotomicField ≃ₐ[ℚ]
        rationalCyclotomicField) :
    rationalCyclotomicTorsionFixedFieldGalEquivZHat
        (AlgEquiv.restrictNormalHom
          rationalCyclotomicTorsionFixedField σ) =
      (zHatUnitsDecomposition
        (rationalCyclotomicCharacterContinuousMulEquiv σ)).1 := by
  change
    torsionQuotientEquivOfZHatMulDecomposition
        (rationalCyclotomicField ≃ₐ[ℚ]
          rationalCyclotomicField)
        CyclotomicFinitePart
        (rationalCyclotomicCharacterContinuousMulEquiv.trans
          zHatUnitsDecomposition)
        dense_torsion_cyclotomicFinitePart
        (rationalCyclotomicTorsionRestrictionEquiv.symm
          (AlgEquiv.restrictNormalHom
            rationalCyclotomicTorsionFixedField σ)) =
      (zHatUnitsDecomposition
        (rationalCyclotomicCharacterContinuousMulEquiv σ)).1
  exact rationalCyclotomicTorsionCoordinate_restrictNormal σ

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicCharacterRigidity
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Rigidity of the rational cyclotomic character

The actual rational cyclotomic character is detected by all of its
prime-power reductions.  In particular, if every reduction of every
`p`-adic character coordinate has square one, then the underlying
automorphism of the full rational cyclotomic field has square one.
-/

open scoped Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

/-- An automorphism of the full rational cyclotomic field has square one
as soon as every prime-power reduction of its genuine cyclotomic
character has square one. -/
theorem rationalCyclotomicAutomorphism_sq_eq_one_of_character_reductions
    (σ :
      KummerTheory.rationalCyclotomicField ≃ₐ[ℚ]
        KummerTheory.rationalCyclotomicField)
    (h :
      ∀ (p : Nat.Primes) (k : ℕ),
        Units.map (PadicInt.toZModPow k).toMonoidHom
              (KummerTheory.rationalCyclotomicCharacterPrimeProduct
                σ p) ^ 2 =
          1) :
    σ ^ 2 = 1 := by
  apply
    KummerTheory.rationalCyclotomicCharacterPrimeProduct_injective
  rw [map_pow, map_one]
  funext p
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  let u : ℤ_[p.1]ˣ :=
    KummerTheory.rationalCyclotomicCharacterPrimeProduct σ p
  let f : ℤ_[p.1] →* ZMod (p.1 ^ k) :=
    (PadicInt.toZModPow k).toMonoidHom
  have hk : Units.map f (u ^ 2) = 1 := by
    change
      Units.map (PadicInt.toZModPow k).toMonoidHom
          (KummerTheory.rationalCyclotomicCharacterPrimeProduct σ p ^ 2) =
        1
    rw [map_pow]
    exact h p k
  simp only [Pi.pow_apply, Pi.one_apply]
  calc
    (PadicInt.toZModPow k)
          ↑(KummerTheory.rationalCyclotomicCharacterPrimeProduct σ p ^ 2) =
        f ↑(u ^ 2) := rfl
    _ = ↑(Units.map f (u ^ 2)) :=
      (Units.coe_map f (u ^ 2)).symm
    _ = ↑(1 : (ZMod (p.1 ^ k))ˣ) :=
      congrArg Units.val hk
    _ = f ↑(1 : ℤ_[p.1]ˣ) := (map_one f).symm
    _ = (PadicInt.toZModPow k) ↑(1 : ℤ_[p.1]ˣ) := rfl

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitExtension
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Finite extensions in the rational idele-class representation

The fixed representation of a finite abstract extension is compared with
the relative idele class group of its two actual fixed fields.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology

 noncomputable instance
    rationalAbstractTowerClassGroupCommGroup
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E] :
    CommGroup (TowerRelativeIdeleGroup.ClassGroup ℚ F E) := by
  letI : CommGroup (TowerRelativeIdeleGroup ℚ F E) :=
    inferInstance
  exact
    QuotientGroup.Quotient.commGroup
      (TowerRelativeIdeleGroup.principalSubgroup ℚ F E)

 noncomputable instance
    rationalAbstractTowerClassGroupMul
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E] :
    Mul (TowerRelativeIdeleGroup.ClassGroup ℚ F E) :=
  (rationalAbstractTowerClassGroupCommGroup F E).toMul

 noncomputable instance
    rationalAbstractTowerClassGroupMulOneClass
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E] :
    MulOneClass (TowerRelativeIdeleGroup.ClassGroup ℚ F E) :=
  (rationalAbstractTowerClassGroupCommGroup F E).toMulOneClass

 noncomputable instance
    rationalAbstractRelativeClassGroupCommGroup
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] :
    CommGroup (RelativeIdeleGroup.ClassGroup F E) := by
  letI : CommGroup (RelativeIdeleGroup F E) :=
    inferInstance
  exact
    QuotientGroup.Quotient.commGroup
      (RelativeIdeleGroup.principalSubgroup F E)

 noncomputable instance
    rationalAbstractRelativeClassGroupMul
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] :
    Mul (RelativeIdeleGroup.ClassGroup F E) :=
  (rationalAbstractRelativeClassGroupCommGroup F E).toMul

 noncomputable instance
    rationalAbstractRelativeClassGroupMulOneClass
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] :
    MulOneClass (RelativeIdeleGroup.ClassGroup F E) :=
  (rationalAbstractRelativeClassGroupCommGroup F E).toMulOneClass

/-- The coefficient representation attached to a finite abstract
extension is the existing relative idele class group of its two actual
fixed fields.  This packages the fixed-part and tower base-change
comparisons into the endpoint used by finite reciprocity. -/
noncomputable def rationalAbstractExtensionIdeleClassEquiv
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K
    let E :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK
    letI := hnormal
    letI : FiniteDimensional ℚ F :=
      LocalClassFieldTheory.abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      LocalClassFieldTheory.abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    (extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal).V ≃+
      Additive (RelativeIdeleGroup.ClassGroup F E) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) K
  let E :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) hLK
  letI := hnormal
  letI : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : FiniteDimensional F E :=
    LocalClassFieldTheory.abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  letI : NumberField F := NumberField.of_module_finite ℚ F
  letI : NumberField E := NumberField.of_module_finite ℚ E
  let eFixed :
      Additive (IdeleClassGroup E) ≃+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation L :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
  let eRelative :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (IdeleClassGroup E) :=
    MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  let eTower :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (RelativeIdeleGroup.ClassGroup F E) :=
    MulEquiv.toAdditive
      ((TowerRelativeIdeleGroup.classGroupEquiv
        ℚ F E).symm.trans
          (towerRelativeIdeleClassBaseChangeMulEquiv
            ℚ F E))
  exact
    (((extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal).trans
        eFixed.symm).trans eRelative.symm).trans eTower

/-- In the direct-limit fixed-part comparison, one absolute left-coset
action is the idele-class embedding selected by the corresponding
embedding into the canonical normal closure. -/
theorem rationalIdeleClassEquivFixed_relativeCosetAction_coe
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : RelativeIdeleGroup.ClassGroup ℚ K)
    (q :
      (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ))).toSubgroup ⧸
        extensionSubgroup
          (RamificationTheory.closedFixingSubgroup
            ℚ (SeparableClosure ℚ)
            (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
          (RamificationTheory.closedFixingSubgroup
            ℚ (SeparableClosure ℚ) K)
          (LocalClassFieldTheory.fixingSubgroupLeBase
            ℚ (SeparableClosure ℚ) K)) :
    (relativeCosetAction rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
        (rationalIdeleClassEquivFixed K
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c))) q :
      rationalIdeleClassRepresentation.V) =
    Additive.ofMul
      (rationalRelativeIdeleClassToDirectLimit
        (rationalNormalClosure K)
        (RelativeIdeleGroup.classEmbedding
          (rationalBaseFixingCosetEquivNormalClosure K q) c)) := by
  let hKN :
      K ≤ (rationalNormalClosure K :
        IntermediateField ℚ (SeparableClosure ℚ)) :=
    IntermediateField.le_normalClosure K
  refine Quotient.inductionOn' q ?_
  intro σ
  have hembedding :
      rationalBaseFixingCosetEquivNormalClosure K
          (QuotientGroup.mk σ) =
        (AlgEquiv.restrictNormalHom
            (rationalNormalClosure K) σ.1).toAlgHom.comp
          (IntermediateField.inclusion
            hKN) := by
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    change
      σ.1 (x : SeparableClosure ℚ) =
        (((AlgEquiv.restrictNormalHom
          (rationalNormalClosure K) σ.1)
            (IntermediateField.inclusion
              hKN x) :
            rationalNormalClosure K) :
          SeparableClosure ℚ)
    exact
      (AlgEquiv.restrictNormal_commutes σ.1
        (rationalNormalClosure K)
        (IntermediateField.inclusion
          hKN x)).symm
  rw [hembedding]
  change
    Additive.ofMul
        (σ.1 •
          rationalIntermediateIdeleClassToDirectLimit K
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c)) =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (RelativeIdeleGroup.classEmbedding
            ((AlgEquiv.restrictNormalHom
                (rationalNormalClosure K) σ.1).toAlgHom.comp
              (IntermediateField.inclusion
                hKN)) c))
  rw [show
      rationalIntermediateIdeleClassToDirectLimit K
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K) c) =
        (⟦⟨rationalNormalClosure K,
          rationalIntermediateIdeleClassToNormalClosure K
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c)⟩⟧ :
          rationalIdeleClassDirectLimit)
    from rfl,
    DirectLimit.smul_def]
  apply congrArg Additive.ofMul
  apply congrArg
    (fun d :
        RelativeIdeleGroup.ClassGroup ℚ (rationalNormalClosure K) =>
      (⟦⟨rationalNormalClosure K, d⟩⟧ :
        rationalIdeleClassDirectLimit))
  change
    (AlgEquiv.restrictNormalHom
        (rationalNormalClosure K) σ.1) •
      RelativeIdeleGroup.classEmbedding (IntermediateField.inclusion hKN)
        ((_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K)).symm
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := K) c)) =
      RelativeIdeleGroup.classEmbedding
        ((AlgEquiv.restrictNormalHom
            (rationalNormalClosure K) σ.1).toAlgHom.comp
          (IntermediateField.inclusion
            hKN)) c
  rw [(_root_.relativeIdeleClassBaseChangeMulEquiv
    (K := ℚ) (L := K)).symm_apply_apply]
  exact
    rationalRelativeIdeleClassEmbedding_smul_eq_classEmbedding
      hKN σ.1 c

/-- The abstract class-formation norm in the rational idele-class
direct limit is the ordinary relative idele-class norm, embedded at the
canonical normal closure. -/
theorem rationalIdeleClassEquivFixed_relativeNorm_coe
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : RelativeIdeleGroup.ClassGroup ℚ K) :
    (relativeNorm rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
        (rationalIdeleClassEquivFixed K
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c))) :
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))).1 =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (RelativeIdeleGroup.classInclusion
            ℚ (rationalNormalClosure K)
            (RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ K c))) := by
  classical
  let : Algebra K (rationalNormalClosure K) :=
    (IntermediateField.inclusion
      (IntermediateField.le_normalClosure K)).toRingHom.toAlgebra
  let : IsScalarTower ℚ K (rationalNormalClosure K) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let Q :=
    (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ)
        (⊥ : IntermediateField ℚ (SeparableClosure ℚ))).toSubgroup ⧸
      extensionSubgroup
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
  let := Fintype.ofFinite Q
  let term : Q → Additive rationalIdeleClassDirectLimit :=
    fun q =>
      (relativeCosetAction rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
        (LocalClassFieldTheory.fixingSubgroupLeBase
          ℚ (SeparableClosure ℚ) K)
        (rationalIdeleClassEquivFixed K
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := K) c))) q :
        Additive rationalIdeleClassDirectLimit)
  have hterm (q : Q) :
      Additive.toMul (term q) =
        rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (RelativeIdeleGroup.classEmbedding
            (rationalBaseFixingCosetEquivNormalClosure K q) c) := by
    have h :=
      congrArg Additive.toMul
        (rationalIdeleClassEquivFixed_relativeCosetAction_coe
          K c q)
    exact h.trans (toMul_ofMul _)
  apply Additive.toMul.injective
  change
    Additive.toMul (∑ q : Q, term q) =
      rationalRelativeIdeleClassToDirectLimit
        (rationalNormalClosure K)
        (RelativeIdeleGroup.classInclusion
          ℚ (rationalNormalClosure K)
          (RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ K c))
  rw [toMul_sum]
  calc
    ∏ q : Q,
        Additive.toMul (term q) =
        ∏ q : Q,
          rationalRelativeIdeleClassToDirectLimit
            (rationalNormalClosure K)
            (RelativeIdeleGroup.classEmbedding
              (rationalBaseFixingCosetEquivNormalClosure K q) c) := by
      apply Finset.prod_congr rfl
      intro q _
      exact hterm q
    _ =
        rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (∏ q : Q,
            RelativeIdeleGroup.classEmbedding
              (rationalBaseFixingCosetEquivNormalClosure K q) c) := by
      let g :=
        rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
      let f := fun q : Q =>
        RelativeIdeleGroup.classEmbedding
          (rationalBaseFixingCosetEquivNormalClosure K q) c
      have hmap (s : Finset Q) :
          g (s.prod f) =
            s.prod (fun q => g (f q)) := by
        induction s using Finset.induction_on with
        | empty =>
            exact g.map_one
        | @insert q s hqs ih =>
            rw [Finset.prod_insert hqs, Finset.prod_insert hqs,
              g.map_mul, ih]
      change
        (∏ q : Q, g (f q)) =
          g (∏ q : Q, f q)
      exact (hmap Finset.univ).symm
    _ =
        rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (∏ f : K →ₐ[ℚ] rationalNormalClosure K,
            RelativeIdeleGroup.classEmbedding f c) := by
      apply congrArg
        (rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K))
      exact
        Fintype.prod_equiv
          (rationalBaseFixingCosetEquivNormalClosure K)
          (fun q : Q =>
            RelativeIdeleGroup.classEmbedding
              (rationalBaseFixingCosetEquivNormalClosure K q) c)
          (fun f : K →ₐ[ℚ] rationalNormalClosure K =>
            RelativeIdeleGroup.classEmbedding f c)
          (fun _ => rfl)
    _ =
        rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K)
          (RelativeIdeleGroup.classInclusion
            ℚ (rationalNormalClosure K)
            (RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ K c)) := by
      apply congrArg
        (rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure K))
      have hnorm :
          RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ K c =
            RelativeIdeleGroup.classNorm ℚ K c := by
        refine QuotientGroup.induction_on c ?_
        intro a
        rfl
      calc
        (∏ f : K →ₐ[ℚ] rationalNormalClosure K,
            RelativeIdeleGroup.classEmbedding f c) =
            RelativeIdeleGroup.classInclusion
              ℚ (rationalNormalClosure K)
              (RelativeIdeleGroup.classNorm ℚ K c) :=
          (RelativeIdeleGroup.classInclusion_ideleClassNorm_eq_prod_embeddings
            c).symm
        _ =
            RelativeIdeleGroup.classInclusion
              ℚ (rationalNormalClosure K)
              (RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ K c) := by
          rw [hnorm]

/-- For a finite abstract rational field, the abstract norm to the base
has the ordinary relative idele-class norm as its underlying direct-limit
class.  The two closed-subgroup indices are transported through their
actual fixed fields; no new norm is introduced. -/
theorem
    rationalAbstractFixedFieldIdeleClassEquivFixed_normToBase_coe
    (H : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H (le_baseField H))]
    (c : RelativeIdeleGroup.ClassGroup ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H)) :
    (normToBase rationalIdeleClassRepresentation H
        (rationalAbstractFixedFieldIdeleClassEquivFixed H
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ)
              (L := LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H) c))) :
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))).1 =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit
          (rationalNormalClosure
            (LocalClassFieldTheory.abstractFixedField
              ℚ (SeparableClosure ℚ) H))
          (RelativeIdeleGroup.classInclusion
            ℚ
            (rationalNormalClosure
              (LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H))
            (RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ
              (LocalClassFieldTheory.abstractFixedField
                ℚ (SeparableClosure ℚ) H) c))) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H
  let : FiniteDimensional ℚ F :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H hfinite
  let x :
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) F) :=
    rationalIdeleClassEquivFixed F
      (Additive.ofMul
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) c))
  let x' :
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H :=
    rationalAbstractFixedFieldIdeleClassEquivFixed H
      (Additive.ofMul
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) c))
  have hx : x.1 = x'.1 := by
    simpa only [x, x', F] using
      (rationalAbstractFixedFieldIdeleClassEquivFixed_coe H
        (Additive.ofMul
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) c))).symm
  have htransport :=
    LocalClassFieldTheory.relativeNorm_coe_eq_of_closedSubgroup_eq
      rationalIdeleClassRepresentation
      (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ)
        (⊥ : IntermediateField ℚ (SeparableClosure ℚ)))
      (baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
      (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ) F)
      H
      (LocalClassFieldTheory.fixingSubgroupLeBase
        ℚ (SeparableClosure ℚ) F)
      (le_baseField H)
      (LocalClassFieldTheory.closedFixingSubgroup_bot_eq_baseField
        ℚ (SeparableClosure ℚ))
      (LocalClassFieldTheory.closedFixingSubgroup_abstractFixedField_eq
        ℚ (SeparableClosure ℚ) H)
      x x' hx
  exact htransport.symm.trans
    (rationalIdeleClassEquivFixed_relativeNorm_coe F c)

section AbstractFixedFieldOrdinaryNorm

variable
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))

local instance rationalFiniteAbstractField_quotient_finite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H.field (le_baseField H.field)) :=
  H.finite

/-- Pulling the abstract base norm of an actual fixed-field idele class
back through the distinguished rational fixed-part equivalence is the
ordinary idele-class norm of that class. -/
theorem
    rationalAbstractFixedFieldNormToBase_eq_ordinaryIdeleClassNorm
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))) :
    rationalIdeleClassEquivBaseFixed.symm
        (normToBase rationalIdeleClassRepresentation H.field
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            H.field c)) =
      Additive.ofMul
        (_root_.ideleClassNorm ℚ
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field)
          (Additive.toMul c)) := by
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let d : RelativeIdeleGroup.ClassGroup ℚ F :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := F)).symm (Additive.toMul c)
  have hc :
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) d =
        Additive.toMul c := by
    simpa only [d] using
      ((_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := F)).apply_symm_apply
        (Additive.toMul c))
  have hcoe :
      (normToBase rationalIdeleClassRepresentation H.field
          (rationalAbstractFixedFieldIdeleClassEquivFixed
            H.field c) :
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))).1 =
        Additive.ofMul
          (rationalRelativeIdeleClassToDirectLimit
            (rationalNormalClosure F)
            (RelativeIdeleGroup.classInclusion ℚ
              (rationalNormalClosure F)
              (RelativeIdeleGroup.Cohomology.ideleClassNorm
                ℚ F d))) := by
    have h :=
      rationalAbstractFixedFieldIdeleClassEquivFixed_normToBase_coe
        H.field d
    have hcAdd :
        Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := F) d) =
          c := by
      simpa only [ofMul_toMul] using congrArg Additive.ofMul hc
    rw [hcAdd] at h
    exact h
  have hordinary :
      _root_.ideleClassNorm ℚ F (Additive.toMul c) =
        RelativeIdeleGroup.Cohomology.ideleClassNorm ℚ F d := by
    rw [← hc]
    exact
      ordinaryIdeleClassNorm_relativeIdeleClassBaseChange d
  have hbase :=
    rationalIdeleClassEquivBaseFixed_coe
      (rationalNormalClosure F)
      (_root_.ideleClassNorm ℚ F (Additive.toMul c))
  have hcoe' := hcoe.trans
    (congrArg
      (fun x : IdeleClassGroup ℚ =>
        Additive.ofMul
          (rationalRelativeIdeleClassToDirectLimit
            (rationalNormalClosure F)
            (RelativeIdeleGroup.classInclusion ℚ
              (rationalNormalClosure F) x)))
      hordinary.symm)
  apply rationalIdeleClassEquivBaseFixed.injective
  calc
    rationalIdeleClassEquivBaseFixed
        (rationalIdeleClassEquivBaseFixed.symm
          (normToBase rationalIdeleClassRepresentation H.field
            (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c))) =
      normToBase rationalIdeleClassRepresentation H.field
        (rationalAbstractFixedFieldIdeleClassEquivFixed H.field c) :=
      rationalIdeleClassEquivBaseFixed.apply_symm_apply _
    _ = rationalIdeleClassEquivBaseFixed
        (Additive.ofMul
          (_root_.ideleClassNorm ℚ F (Additive.toMul c))) := by
      apply Subtype.ext
      exact hcoe'.trans hbase.symm

end AbstractFixedFieldOrdinaryNorm

end Reciprocity
end GlobalClassFieldTheory

end

end
