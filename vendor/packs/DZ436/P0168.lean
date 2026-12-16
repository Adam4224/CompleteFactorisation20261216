-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0166
public import DZ436.P0167
public import DZ436.P0155
public import DZ436.P0162
public import DZ436.P0152

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicUnramifiedRestriction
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
# Finite restriction of cyclotomic fixed-field reciprocity

For an unramified finite abelian subextension of an abstract fixed
number field, this file constructs the genuine restriction from the
cyclotomic maximal-unramified Galois group to the finite Galois group.
It then identifies the restriction of the chosen-local-factor
cyclotomic Artin map with the actual global norm-residue map.
-/

open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

/-- The actual fixed field attached to `H` is a number field.  Keeping
this as one file-local instance makes it available while later idele-class
binders are elaborated. -/
noncomputable local instance
    cyclotomicUnramifiedRestriction_abstractFixedFieldNumberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    NumberField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) := by
  let : FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field) :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) H.field H.finite
  exact
    NumberField.of_module_finite ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)

/-- The abelianized fixed-field quotient comparison sends the class of
an actual finite quotient element to the corresponding automorphism of
the concrete relative fixed field. -/
@[simp]
theorem
    abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup_of
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (q : L.extensionQuotient) :
    abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H L
        (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul
        ((L.extensionQuotientMulEquiv.trans
          (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
            ℚ (SeparableClosure ℚ)
            H.field L.field L.below L.normal)) q) := by
  let : IsMulCommutative L.extensionQuotient :=
    L.commutative
  apply Additive.toMul.injective
  change
    (L.extensionQuotientMulEquiv.trans
      (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        H.field L.field L.below L.normal))
      ((Group.Abelianization.equivOfComm :
          L.extensionQuotient ≃*
            Group.Abelianization L.extensionQuotient).symm
        (Group.Abelianization.of q)) =
      (L.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal)) q
  exact congrArg
    (L.extensionQuotientMulEquiv.trans
      (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        H.field L.field L.below L.normal))
    ((Group.Abelianization.equivOfComm :
      L.extensionQuotient ≃*
        Group.Abelianization L.extensionQuotient).symm_apply_apply q)

/-- Genuine restriction from the cyclotomic maximal-unramified
extension of an abstract fixed field to a finite unramified abelian
subextension.  The construction uses the canonical quotient
presentations of both actual Galois groups. -/
noncomputable def abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    let E :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let hI :=
      rationalCyclotomicFieldInertia_le H.field
    let U :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hI
    Gal(U / F) →* Gal(E / F) := by
  dsimp only
  let qFinite :
      L.toFiniteGaloisExtension.extensionQuotient ≃*
        Gal(
          LocalClassFieldTheory.abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) L.below /
          LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) H.field) :=
    L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
      (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        H.field L.field L.below L.normal)
  let finiteRestriction :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified
  let degreeEquiv :=
    rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
  let galEquiv := abstractFixedFieldCyclotomicGalEquivZHat H
  exact
    @MonoidHom.comp _ _ _ _ _ _ qFinite.toMonoidHom
      (@MonoidHom.comp _ _ _ _ _ _ finiteRestriction
        (@MonoidHom.comp _ _ _ _ _ _
          degreeEquiv.symm.toMonoidHom galEquiv.toMonoidHom))

/-- Evaluate the finite cyclotomic restriction through its quotient coordinates. -/
theorem abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (σ : Gal(
      LocalClassFieldTheory.abstractRelativeFixedField
          ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom H L hUnramified σ =
      (L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal))
        (DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
          L.toFiniteGaloisExtension hUnramified
          ((rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
            (H.toFiniteResidueAbstractField
              rationalCyclotomicDegreeData)).symm
            (abstractFixedFieldCyclotomicGalEquivZHat H σ))) := by
  rfl

/-- In the canonical `ZHat` coordinate, the genuine cyclotomic Artin
symbol recovers the abstract maximal-unramified quotient class. -/
private theorem
    abstractFixedFieldCyclotomicIdeleClassArtin_fixed_coordinate
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H.field) :
    (rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
        (H.toFiniteResidueAbstractField
          rationalCyclotomicDegreeData)).symm
        (abstractFixedFieldCyclotomicGalEquivZHat H
          (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
            (Additive.toMul
              ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
                (hfinite := H.finite)).symm
                a)))) =
      (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
        rationalCyclotomicIdeleClassValuationData H a).toMul := by
  apply
    (rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
      (H.toFiniteResidueAbstractField
        rationalCyclotomicDegreeData)).injective
  refine ((rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
    (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)).apply_symm_apply
      (abstractFixedFieldCyclotomicGalEquivZHat H
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
          (Additive.toMul
            ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
              (hfinite := H.finite)).symm a))))).trans ?_
  exact (congrArg (abstractFixedFieldCyclotomicGalEquivZHat H)
    (abstractFixedFieldCyclotomicIdeleClassArtin_eq_maximalUnramifiedNormResidue
      H a)).trans
        (abstractFixedFieldCyclotomicGalEquivZHat_quotientClass H
          (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData H a).toMul)

/-- On a fixed-part idele class, finite restriction of the genuine
cyclotomic Artin symbol is the finite restriction of the
maximal-unramified norm-residue symbol. -/
theorem
    abstractFixedFieldCyclotomicFiniteRestriction_ideleClassArtin_fixed
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H.field) :
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
          (Additive.toMul
            ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
              (hfinite := H.finite)).symm
              a))) =
      (L.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal))
        (DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (H.toFiniteResidueAbstractField
            rationalCyclotomicDegreeData)
          L.toFiniteGaloisExtension hUnramified
          (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData H a).toMul) := by
  let qFinite :=
    L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
      (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ)
        H.field L.field L.below L.normal)
  let finiteRestriction :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified
  let degreeEquiv :=
    rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
  let galEquiv := abstractFixedFieldCyclotomicGalEquivZHat H
  let c :=
    abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
      (Additive.toMul
        ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
          (hfinite := H.finite)).symm a))
  calc
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified c =
      qFinite (finiteRestriction (degreeEquiv.symm (galEquiv c))) := rfl
    _ = qFinite
        (finiteRestriction
          (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData H a).toMul) :=
      congrArg (fun q ↦ qFinite (finiteRestriction q))
        (abstractFixedFieldCyclotomicIdeleClassArtin_fixed_coordinate H a)

/-- The actual fixed-field global norm-residue value on a fixed-part
class is the finite restriction of the maximal-unramified cyclotomic
symbol. -/
theorem
    abstractFixedFieldGlobalNormResidueMonoidHom_fixed_eq_finiteUnramifiedRestriction
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H.field) :
    abstractFixedFieldGlobalNormResidueMonoidHom H L
        (Additive.toMul
          ((rationalAbstractFixedFieldIdeleClassEquivFixed H.field
            (hfinite := H.finite)).symm
            a)) =
      (L.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal))
        (DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (H.toFiniteResidueAbstractField
            rationalCyclotomicDegreeData)
          L.toFiniteGaloisExtension hUnramified
          (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData H a).toMul) := by
  let : Finite
      (H.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup H.field L.field L.below) :=
    L.finite
  let : IsMulCommutative L.extensionQuotient :=
    L.commutative
  let q : L.extensionQuotient :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified
      (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
        rationalCyclotomicIdeleClassValuationData H a).toMul
  rw [abstractFixedFieldGlobalNormResidueMonoidHom_fixed_apply]
  change
    Additive.toMul
      (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          H L.toFiniteGaloisExtension
          (finiteNormClass rationalIdeleClassRepresentation
            H.field L.field L.below a))) =
      _
  calc
    _ =
        Additive.toMul
          (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup H L
            (Additive.ofMul (Group.Abelianization.of q))) :=
      congrArg
        (fun z =>
          Additive.toMul
            (abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup
              H L z))
        (ClassFormation.ValuationData.normResidueSymbol_finiteNormClass_eq_maximalUnramifiedRestriction
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          H L.toFiniteGaloisExtension hUnramified a)
    _ = _ := by
      rw [abstractFixedFieldAbelianizedExtensionQuotientEquivGaloisGroup_of]
      exact toMul_ofMul _

/-- Finite restriction of the genuine cyclotomic chosen-local-factor
Artin map is exactly the actual global norm-residue map for every
finite unramified abelian fixed-field extension. -/
theorem
    abstractFixedFieldGlobalNormResidueMonoidHom_eq_cyclotomicFiniteRestriction
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (c :
      IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :
    abstractFixedFieldGlobalNormResidueMonoidHom H L c =
      abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H c) := by
  let e :=
    rationalAbstractFixedFieldIdeleClassEquivFixed H.field
      (hfinite := H.finite)
  let a :
      ambientFixedAddSubgroup
        rationalIdeleClassRepresentation H.field :=
    e (Additive.ofMul c)
  have hc :
      Additive.toMul (e.symm a) = c := by
    apply Additive.ofMul.injective
    change e.symm (e (Additive.ofMul c)) = Additive.ofMul c
    exact e.symm_apply_apply _
  calc
    abstractFixedFieldGlobalNormResidueMonoidHom H L c =
        abstractFixedFieldGlobalNormResidueMonoidHom H L
          (Additive.toMul (e.symm a)) := by rw [hc]
    _ =
        (L.extensionQuotientMulEquiv.trans
          (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
            ℚ (SeparableClosure ℚ)
            H.field L.field L.below L.normal))
          (DegreeData.finiteUnramifiedRestriction
            rationalCyclotomicDegreeData
            (H.toFiniteResidueAbstractField
              rationalCyclotomicDegreeData)
            L.toFiniteGaloisExtension hUnramified
            (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
              rationalCyclotomicIdeleClassValuationData H a).toMul) :=
      abstractFixedFieldGlobalNormResidueMonoidHom_fixed_eq_finiteUnramifiedRestriction
        H L hUnramified a
    _ =
        abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
          H L hUnramified
          (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
            (Additive.toMul (e.symm a))) :=
      (abstractFixedFieldCyclotomicFiniteRestriction_ideleClassArtin_fixed
        H L hUnramified a).symm
    _ =
        abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
          H L hUnramified
          (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H c) :=
      congrArg
        (fun z =>
          abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
            H L hUnramified
            (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H z))
        hc

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicUnramifiedGeometricRestriction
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
# Geometric restriction from the cyclotomic unramified field

An abstractly unramified finite abelian subextension is contained in the
actual cyclotomic maximal-unramified fixed field.  This file realizes that
containment as an algebra tower and proves that the finite restriction
defined on quotient presentations is literally restriction of field
automorphisms.

The field-range form of the finite layer is also bundled in the finite
Galois inverse system.  Consequently the geometric restriction of the
infinite global Artin map is the ordinary finite global Artin map.
-/

open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open GlobalClassFields
open KummerTheory
open LocalClassFieldTheory

@[reducible]
noncomputable local instance
    cyclotomicUnramifiedGeometricRationalSeparableClosureAlgebra :
    Algebra ℚ (SeparableClosure ℚ) :=
  DivisionRing.toRatAlgebra

local instance cyclotomicUnramifiedGeometricBaseQuotientFinite
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H.field (le_baseField H.field)) :=
  H.finite

local instance cyclotomicUnramifiedGeometricRelativeQuotientFinite
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    Finite
      (H.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          H.field L.field L.below) :=
  L.finite

noncomputable local instance
    cyclotomicUnramifiedGeometricBaseFiniteDimensional
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) H.field H.finite

noncomputable local instance
    cyclotomicUnramifiedGeometricRelativeFiniteDimensional
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldFiniteDimensional L

local instance
    cyclotomicUnramifiedGeometricRelativeScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable local instance
    cyclotomicUnramifiedGeometricRelativeAbsoluteFiniteDimensional
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    FiniteDimensional ℚ
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  FiniteDimensional.trans ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below)

noncomputable local instance
    cyclotomicUnramifiedGeometricBaseNumberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field) :=
  NumberField.of_module_finite ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) H.field)

noncomputable local instance
    cyclotomicUnramifiedGeometricRelativeNumberField
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    NumberField
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  NumberField.of_module_finite ℚ
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below)

noncomputable local instance
    cyclotomicUnramifiedGeometricRelativeIsAbelianGalois
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    IsAbelianGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois L

noncomputable local instance
    cyclotomicUnramifiedGeometricRelativeNormal
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    Normal
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below) :=
  (cyclotomicUnramifiedGeometricRelativeIsAbelianGalois
    H L).toIsGalois.to_normal

noncomputable local instance
    cyclotomicUnramifiedGeometricMaximalIsAbelianGalois
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    IsAbelianGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)) :=
  abstractFixedFieldCyclotomic_isAbelianGalois H

/-- An unramified finite fixed field lies in the cyclotomic
maximal-unramified fixed field. -/
theorem abstractFixedFieldCyclotomicFiniteUnramifiedField_le
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below ≤
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field) := by
  apply abstractFixedField_le
  exact
    (L.toFiniteGaloisExtension.isUnramified_iff_inertia_le
      rationalCyclotomicDegreeData).1 hUnramified

/-- The actual inclusion of an unramified finite fixed field into the
cyclotomic maximal-unramified field, over the common fixed base. -/
noncomputable def
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    E →ₐ[F] U := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let U :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let j : E →ₐ[ℚ] U :=
    IntermediateField.inclusion
      (abstractFixedFieldCyclotomicFiniteUnramifiedField_le
        H L hUnramified)
  exact
    { j.toRingHom with
      commutes' := fun _ => by
        apply Subtype.ext
        rfl }

/-- The algebra structure induced by the geometric inclusion of the
finite unramified fixed field into the cyclotomic maximal-unramified
field. -/
@[implicit_reducible]
noncomputable def
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    Algebra E U :=
  (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
    H L hUnramified).toRingHom.toAlgebra

/-- The scalar action belonging to the inclusion-induced algebra
structure.  Naming it prevents typeclass search from exploring the
unrelated intermediate-field algebra paths. -/
@[implicit_reducible]
noncomputable def
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionSMul
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    SMul E U :=
  Algebra.toSMul
    (self :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified)

/-- The scalar tower induced by the same geometric inclusion.  This
single construction is reused by restriction and Artin compatibility. -/
theorem
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionScalarTower
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : SMul E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionSMul
        H L hUnramified
    IsScalarTower F E U := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let U :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let _ : Algebra E U :=
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
      H L hUnramified
  let _ : SMul E U :=
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionSMul
      H L hUnramified
  exact IsScalarTower.of_algHom
    (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
      H L hUnramified)

/-- Normality of the extension subgroup defining the cyclotomic
maximal-unramified layer.  Naming it keeps the quotient equivalence and
its evaluation lemma on the same proof parameter. -/
 instance cyclotomicUnramifiedGeometricMaxExtensionNormal
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    (CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        (rationalCyclotomicFieldInertia_le H.field)).Normal :=
  (extensionSubgroup_rationalCyclotomicFieldInertia H.field).symm ▸
    DegreeData.fieldInertiaWithin_normal
      rationalCyclotomicDegreeData H.field

/-- The quotient presentation of the cyclotomic maximal-unramified
Galois group used by geometric restriction. -/
 noncomputable abbrev
    cyclotomicUnramifiedGeometricMaxQuotientEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    H.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H.field
            (rationalCyclotomicDegreeData.fieldInertia H.field)
            (rationalCyclotomicFieldInertia_le H.field) ≃*
      Gal(
        abstractRelativeFixedField
            ℚ (SeparableClosure ℚ)
            (rationalCyclotomicFieldInertia_le H.field) /
          abstractFixedField ℚ (SeparableClosure ℚ) H.field) :=
  LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
    ℚ (SeparableClosure ℚ) H.field
    (rationalCyclotomicDegreeData.fieldInertia H.field)
    (rationalCyclotomicFieldInertia_le H.field)
    (cyclotomicUnramifiedGeometricMaxExtensionNormal H)

/-- The equality of the two inertia subgroups, bundled once as the
quotient equivalence used by geometric restriction. -/
 noncomputable abbrev
    cyclotomicUnramifiedGeometricInertiaQuotientEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    H.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H.field
            (rationalCyclotomicDegreeData.fieldInertia H.field)
            (rationalCyclotomicFieldInertia_le H.field) ≃*
      H.field.toSubgroup ⧸
        rationalCyclotomicDegreeData.fieldInertiaWithin H.field :=
  by
    letI maxExtensionNormal :
        (CyclicCohomology.extensionSubgroup H.field
          (rationalCyclotomicDegreeData.fieldInertia H.field)
          (rationalCyclotomicFieldInertia_le H.field)).Normal :=
      cyclotomicUnramifiedGeometricMaxExtensionNormal H
    exact @QuotientGroup.quotientMulEquivOfEq
      _ _ _ _ maxExtensionNormal
      (DegreeData.fieldInertiaWithin_normal
        rationalCyclotomicDegreeData H.field)
      (extensionSubgroup_rationalCyclotomicFieldInertia H.field)

/-- The quotient presentation of the finite fixed-field Galois group
used throughout the geometric comparison. -/
 noncomputable abbrev
    cyclotomicUnramifiedGeometricFiniteQuotientEquiv
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field) :
    L.toFiniteGaloisExtension.extensionQuotient ≃*
      Gal(
        abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) L.below /
          abstractFixedField ℚ (SeparableClosure ℚ) H.field) :=
  L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
    (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ)
      H.field L.field L.below L.normal)

/-- The finite restriction in the geometric quotient coordinate. -/
private theorem cyclotomicUnramifiedGeometricRestriction_apply
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified rationalCyclotomicDegreeData)
    (σ : Gal(
      abstractRelativeFixedField ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field) /
        abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified σ =
      (L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal))
        (DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
          L.toFiniteGaloisExtension hUnramified
          ((cyclotomicUnramifiedGeometricInertiaQuotientEquiv H)
            ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H).symm σ))) := by
  let qMax := cyclotomicUnramifiedGeometricMaxQuotientEquiv H
  let qInertia := cyclotomicUnramifiedGeometricInertiaQuotientEquiv H
  let degreeEquiv :=
    rationalCyclotomicDegreeData.maximalUnramifiedDegreeEquiv
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
  let finiteRestriction :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified
  have hCoordinate :=
    abstractFixedFieldCyclotomicGalEquivZHat_quotientClass H
      (qInertia (qMax.symm σ))
  have hCoordinate' :
      abstractFixedFieldCyclotomicGalEquivZHat H σ =
        degreeEquiv (qInertia (qMax.symm σ)) := by
    change
      abstractFixedFieldCyclotomicGalEquivZHat H
          (qMax (qInertia.symm (qInertia (qMax.symm σ)))) =
        degreeEquiv (qInertia (qMax.symm σ)) at hCoordinate
    rw [qInertia.symm_apply_apply] at hCoordinate
    exact (congrArg (abstractFixedFieldCyclotomicGalEquivZHat H)
      (qMax.apply_symm_apply σ)).symm.trans hCoordinate
  have hArg :
      degreeEquiv.symm
          (abstractFixedFieldCyclotomicGalEquivZHat H σ) =
        qInertia (qMax.symm σ) :=
    (congrArg degreeEquiv.symm hCoordinate').trans
      (degreeEquiv.symm_apply_apply _)
  calc
    _ = (L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
        (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
          ℚ (SeparableClosure ℚ)
          H.field L.field L.below L.normal))
        (finiteRestriction
          (degreeEquiv.symm
            (abstractFixedFieldCyclotomicGalEquivZHat H σ))) :=
      abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom_apply
        H L hUnramified σ
    _ = _ :=
      congrArg
        (fun q =>
          (L.toFiniteGaloisExtension.extensionQuotientMulEquiv.trans
            (LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup
              ℚ (SeparableClosure ℚ)
              H.field L.field L.below L.normal))
            (finiteRestriction q)) hArg

/-- On a representative of the maximal-unramified quotient, finite
restriction is restriction of the corresponding field automorphism. -/
private theorem cyclotomicUnramifiedGeometricRestriction_mk
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified rationalCyclotomicDegreeData)
    (τ : H.field.toSubgroup) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
    let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : @IsScalarTower F E U
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algHom
        (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
          H L hUnramified)
    (cyclotomicUnramifiedGeometricFiniteQuotientEquiv H L)
      (DegreeData.finiteUnramifiedRestriction
        rationalCyclotomicDegreeData
        (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
        L.toFiniteGaloisExtension hUnramified
        ((cyclotomicUnramifiedGeometricInertiaQuotientEquiv H)
          (QuotientGroup.mk τ))) =
      AlgEquiv.restrictNormalHom E
        ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H)
          (QuotientGroup.mk τ)) := by
  dsimp only
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
  let hI := rationalCyclotomicFieldInertia_le H.field
  let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hI
  let _ : Algebra E U :=
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
      H L hUnramified
  let _ : @IsScalarTower F E U
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algHom
      (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
        H L hUnramified)
  let qMax := cyclotomicUnramifiedGeometricMaxQuotientEquiv H
  let qInertia := cyclotomicUnramifiedGeometricInertiaQuotientEquiv H
  let qFinite := cyclotomicUnramifiedGeometricFiniteQuotientEquiv H L
  let finiteRestriction :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified
  have hInertia :
      qInertia (QuotientGroup.mk τ) =
        (QuotientGroup.mk τ :
          H.field.toSubgroup ⧸
            rationalCyclotomicDegreeData.fieldInertiaWithin H.field) :=
    QuotientGroup.quotientMulEquivOfEq_mk
      (extensionSubgroup_rationalCyclotomicFieldInertia H.field) τ
  refine (congrArg (fun z => qFinite (finiteRestriction z)) hInertia).trans ?_
  have hFiniteRestriction :=
    DegreeData.finiteUnramifiedRestriction_mk
      rationalCyclotomicDegreeData
      (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
      L.toFiniteGaloisExtension hUnramified τ
  refine (congrArg qFinite hFiniteRestriction).trans ?_
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have hE :=
    LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
      ℚ (SeparableClosure ℚ)
      H.field L.field L.below L.normal τ x
  have hU :=
    LocalClassFieldTheory.abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
      ℚ (SeparableClosure ℚ)
      H.field
      (rationalCyclotomicDegreeData.fieldInertia H.field)
      hI (cyclotomicUnramifiedGeometricMaxExtensionNormal H) τ
      (algebraMap E U x)
  change
    τ.1 ((algebraMap E U x : U).1) =
      (qMax (QuotientGroup.mk τ) (algebraMap E U x)).1 at hU
  have hInclusion :
      ((algebraMap E U x : U) : SeparableClosure ℚ) =
        (x : SeparableClosure ℚ) :=
    rfl
  have hτ := congrArg
    (fun y : SeparableClosure ℚ => τ.1 y) hInclusion.symm
  have hRestrict :=
    AlgEquiv.restrictNormal_commutes
      (qMax (QuotientGroup.mk τ)) E x
  have hRestrictVal := congrArg
    (fun y : U => (y : SeparableClosure ℚ)) hRestrict
  exact hE.symm.trans (hτ.trans (hU.trans hRestrictVal.symm))

/-- Geometric restriction on an arbitrary maximal-unramified quotient class. -/
private theorem cyclotomicUnramifiedGeometricRestriction_quotient
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified rationalCyclotomicDegreeData)
    (q : H.field.toSubgroup ⧸
      CyclicCohomology.extensionSubgroup H.field
        (rationalCyclotomicDegreeData.fieldInertia H.field)
        (rationalCyclotomicFieldInertia_le H.field)) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
    let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : @IsScalarTower F E U
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algHom
        (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
          H L hUnramified)
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified
        ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H) q) =
      AlgEquiv.restrictNormalHom E
        ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H) q) := by
  dsimp only
  induction q using QuotientGroup.induction_on with
  | _ τ =>
      let qMax := cyclotomicUnramifiedGeometricMaxQuotientEquiv H
      let qInertia := cyclotomicUnramifiedGeometricInertiaQuotientEquiv H
      let qFinite := cyclotomicUnramifiedGeometricFiniteQuotientEquiv H L
      let finiteRestriction :=
        DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (H.toFiniteResidueAbstractField rationalCyclotomicDegreeData)
          L.toFiniteGaloisExtension hUnramified
      have hProjection :
          qInertia (qMax.symm (qMax (QuotientGroup.mk τ))) =
            qInertia (QuotientGroup.mk τ) :=
        congrArg qInertia (qMax.symm_apply_apply (QuotientGroup.mk τ))
      calc
        _ = qFinite
            (finiteRestriction
              (qInertia (qMax.symm (qMax (QuotientGroup.mk τ))))) :=
          cyclotomicUnramifiedGeometricRestriction_apply
            H L hUnramified (qMax (QuotientGroup.mk τ))
        _ = qFinite
            (finiteRestriction (qInertia (QuotientGroup.mk τ))) :=
          congrArg (fun z => qFinite (finiteRestriction z)) hProjection
        _ = _ :=
          cyclotomicUnramifiedGeometricRestriction_mk H L hUnramified τ

/-- The quotient-defined restriction to a finite unramified
subextension is the genuine restriction of automorphisms of its
cyclotomic maximal-unramified overfield. -/
theorem
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom_eq_restrictNormalHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : @IsScalarTower F E U
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algHom
        (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
          H L hUnramified)
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified =
      (AlgEquiv.restrictNormalHom E :
        (U ≃ₐ[F] U) →* (E ≃ₐ[F] E)) := by
  dsimp only
  apply MonoidHom.ext
  intro σ
  have hσ :
      (cyclotomicUnramifiedGeometricMaxQuotientEquiv H)
          ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H).symm σ) = σ :=
    (cyclotomicUnramifiedGeometricMaxQuotientEquiv H).apply_symm_apply σ
  exact hσ ▸
    (cyclotomicUnramifiedGeometricRestriction_quotient
      H L hUnramified
      ((cyclotomicUnramifiedGeometricMaxQuotientEquiv H).symm σ))

/-- Restriction of the infinite Artin map along a finite abelian embedding.

The field-range coordinate is constructed only over abstract type variables.
This keeps concrete fixed-field terms out of definitional equality while the
two existing finite-coordinate compatibility theorems are composed. -/
private theorem
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_tower
    (K E Ω : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [IsAbelianGalois K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) :
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) =
      globalArtinMonoidHom (K := K) (L := E) a := by
  let j : E →ₐ[K] Ω := IsScalarTower.toAlgHom K E Ω
  let G : FiniteGaloisIntermediateField K Ω :=
    { toIntermediateField := j.fieldRange
      finiteDimensional :=
        j.equivFieldRange.toLinearEquiv.finiteDimensional
      isGalois := IsGalois.of_algEquiv j.equivFieldRange }
  let _ : FiniteDimensional K G := G.finiteDimensional
  let _ : NumberField G :=
    NumberField.of_module_finite K G
  let _ : IsAbelianGalois K G :=
    IsAbelianGalois.of_algHom G.toIntermediateField.val
  let _ : Algebra E G :=
    j.equivFieldRange.toRingHom.toAlgebra
  let _ : SMul E G := Algebra.toSMul
  let _ : IsScalarTower K E G :=
    IsScalarTower.of_algHom j.equivFieldRange.toAlgHom
  let _ : IsScalarTower K G Ω :=
    IntermediateField.isScalarTower_mid G.toIntermediateField
  let _ : IsScalarTower E G Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hProjection :
      AlgEquiv.restrictNormalHom G
          (infiniteGlobalArtinMonoidHom K Ω a) =
        globalArtinMonoidHom (K := K) (L := G) a :=
    restrictNormalHom_infiniteGlobalArtinMonoidHom K Ω a G
  calc
    AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom K Ω a) =
        AlgEquiv.restrictNormalHom E
          (AlgEquiv.restrictNormalHom G
            (infiniteGlobalArtinMonoidHom K Ω a)) :=
      IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E G
        (infiniteGlobalArtinMonoidHom K Ω a)
    _ = AlgEquiv.restrictNormalHom E
          (globalArtinMonoidHom (K := K) (L := G) a) :=
      congrArg (AlgEquiv.restrictNormalHom E) hProjection
    _ = globalArtinMonoidHom (K := K) (L := E) a :=
      DFunLike.congr_fun
        (globalArtinMonoidHom_restrict_tower
          (K := K) (L := G) (E := E)) a

/-- Pointwise form of restriction compatibility for the infinite Artin map.
This hides the equality of large automorphism structures before specializing
to concrete fixed fields. -/
private theorem
    restrictNormalHom_infiniteGlobalArtinMonoidHom_apply_of_tower
    (K E Ω : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [IsAbelianGalois K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) (x : E) :
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom K Ω a) x =
      globalArtinMonoidHom (K := K) (L := E) a x := by
  exact DFunLike.congr_fun
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_of_tower K E Ω a) x

/-- After embedding the finite field into the overfield, pointwise restriction
compatibility is an equality in the common ambient field. -/
private theorem
    algebraMap_restrictNormalHom_infiniteGlobalArtinMonoidHom_apply_of_tower
    (K E Ω : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [IsAbelianGalois K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) (x : E) :
    algebraMap E Ω
        (AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom K Ω a) x) =
      algebraMap E Ω
        (globalArtinMonoidHom (K := K) (L := E) a x) := by
  exact congrArg (algebraMap E Ω)
    (restrictNormalHom_infiniteGlobalArtinMonoidHom_apply_of_tower
      K E Ω a x)

/-- Genuine restriction from the cyclotomic unramified overfield carries the
infinite Artin symbol to the finite Artin symbol. -/
private theorem
    abstractFixedFieldCyclotomicRestrictNormalHom_infiniteGlobalArtinMonoidHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (a : IdeleGroup
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    letI _ : NumberField F :=
      cyclotomicUnramifiedGeometricBaseNumberField H
    letI _ : NumberField E :=
      cyclotomicUnramifiedGeometricRelativeNumberField H L
    letI _ : Algebra F E := E.algebra'
    letI _ : Algebra F U := U.algebra'
    letI _ : IsAbelianGalois F E :=
      cyclotomicUnramifiedGeometricRelativeIsAbelianGalois H L
    letI _ : IsAbelianGalois F U :=
      cyclotomicUnramifiedGeometricMaximalIsAbelianGalois H
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : @IsScalarTower F E U
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algHom
        (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
          H L hUnramified)
    AlgEquiv.restrictNormalHom E
        (infiniteGlobalArtinMonoidHom F U a) =
      globalArtinMonoidHom (K := F) (L := E) a := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let U :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let fNumberField : NumberField F :=
    cyclotomicUnramifiedGeometricBaseNumberField H
  let eNumberField : NumberField E :=
    cyclotomicUnramifiedGeometricRelativeNumberField H L
  let fEAlgebra : Algebra F E := E.algebra'
  let fUAlgebra : Algebra F U := U.algebra'
  let fEIsAbelianGalois : IsAbelianGalois F E :=
    cyclotomicUnramifiedGeometricRelativeIsAbelianGalois H L
  let fUIsAbelianGalois : IsAbelianGalois F U :=
    cyclotomicUnramifiedGeometricMaximalIsAbelianGalois H
  let eUAlgebra : Algebra E U :=
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
      H L hUnramified
  let fEUTower : @IsScalarTower F E U
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algHom
      (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
        H L hUnramified)
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have hAmbient :=
    @algebraMap_restrictNormalHom_infiniteGlobalArtinMonoidHom_apply_of_tower
      F E U
      (inferInstance : Field F) fNumberField
      (inferInstance : Field E) eNumberField fEAlgebra
      fEIsAbelianGalois
      (inferInstance : Field U) fUAlgebra eUAlgebra
      fEUTower fUIsAbelianGalois
      a x
  have hAmbientVal := congrArg
    (fun y : U => (y : SeparableClosure ℚ))
    hAmbient
  have hLeft :
      ((algebraMap E U
          ((AlgEquiv.restrictNormalHom E
            (infiniteGlobalArtinMonoidHom F U a)) x) : U) :
        SeparableClosure ℚ) =
        (((AlgEquiv.restrictNormalHom E
          (infiniteGlobalArtinMonoidHom F U a)) x : E) :
          SeparableClosure ℚ) := by
    rfl
  have hRight :
      ((algebraMap E U
          ((globalArtinMonoidHom (K := F) (L := E) a) x) : U) :
        SeparableClosure ℚ) =
        (((globalArtinMonoidHom (K := F) (L := E) a) x : E) :
          SeparableClosure ℚ) := by
    rfl
  rw [← hLeft, hAmbientVal, hRight]

/-- Applying the geometric finite restriction to the infinite global
Artin symbol gives the ordinary finite global Artin symbol. -/
theorem
    abstractFixedFieldCyclotomicFiniteRestriction_infiniteGlobalArtinMonoidHom
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (a : IdeleGroup
      (abstractFixedField ℚ (SeparableClosure ℚ) H.field)) :
    let F :=
      abstractFixedField ℚ (SeparableClosure ℚ) H.field
    let E :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let U :=
      abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    letI _ : NumberField F :=
      cyclotomicUnramifiedGeometricBaseNumberField H
    letI _ : NumberField E :=
      cyclotomicUnramifiedGeometricRelativeNumberField H L
    letI _ : Algebra F E := E.algebra'
    letI _ : Algebra F U := U.algebra'
    letI _ : IsAbelianGalois F E :=
      cyclotomicUnramifiedGeometricRelativeIsAbelianGalois H L
    letI _ : IsAbelianGalois F U :=
      cyclotomicUnramifiedGeometricMaximalIsAbelianGalois H
    letI _ : Algebra E U :=
      abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
        H L hUnramified
    letI _ : @IsScalarTower F E U
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algHom
        (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
          H L hUnramified)
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified
        (infiniteGlobalArtinMonoidHom F U a) =
      globalArtinMonoidHom (K := F) (L := E) a := by
  dsimp only
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let U :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let fNumberField : NumberField F :=
    cyclotomicUnramifiedGeometricBaseNumberField H
  let eNumberField : NumberField E :=
    cyclotomicUnramifiedGeometricRelativeNumberField H L
  let fEAlgebra : Algebra F E := E.algebra'
  let fUAlgebra : Algebra F U := U.algebra'
  let fEIsAbelianGalois : IsAbelianGalois F E :=
    cyclotomicUnramifiedGeometricRelativeIsAbelianGalois H L
  let fUIsAbelianGalois : IsAbelianGalois F U :=
    cyclotomicUnramifiedGeometricMaximalIsAbelianGalois H
  let eUAlgebra : Algebra E U :=
    abstractFixedFieldCyclotomicFiniteUnramifiedInclusionAlgebra
      H L hUnramified
  let fEUTower : @IsScalarTower F E U
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algHom
      (abstractFixedFieldCyclotomicFiniteUnramifiedInclusion
        H L hUnramified)
  apply AlgEquiv.ext
  intro x
  have hRestrictionValue := DFunLike.congr_fun
    (DFunLike.congr_fun
      (abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom_eq_restrictNormalHom
        H L hUnramified)
      (infiniteGlobalArtinMonoidHom
        (abstractFixedField ℚ (SeparableClosure ℚ) H.field)
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
          (rationalCyclotomicFieldInertia_le H.field))
        a))
    x
  have hArtinValue := DFunLike.congr_fun
    (abstractFixedFieldCyclotomicRestrictNormalHom_infiniteGlobalArtinMonoidHom
      H L hUnramified a)
    x
  exact hRestrictionValue.trans hArtinValue

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.OverextensionArtin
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
# Artin reciprocity on the ramified infinite-place overextension

This module proves principal-idele triviality, descends the chosen Artin
product to the norm quotient, and identifies it with global reciprocity.
-/

open scoped Classical IsMulCommutative
open NumberField
open IdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

section ComplexConjugationOverextension

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

section

attribute [-instance]
  ramifiedInfinitePlaceRealFixedField_ratScalarTower

local instance
    ramifiedInfinitePlaceOverextensionIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

 noncomputable def quotientLiftData
    {A B : Type} [CommGroup A] [Group B]
    (N : Subgroup A) (f : A →* B)
    (hN : ∀ x, x ∈ N → f x = 1) :
    {g : A ⧸ N →* B //
      ∀ x, g (QuotientGroup.mk' N x) = f x} := by
  refine ⟨QuotientGroup.lift N f hN, ?_⟩
  intro x
  exact QuotientGroup.lift_mk _ _ _

private theorem globalNormResidueEquiv_mk_one
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E] :
    AddEquiv.toMultiplicative
        (globalNormResidueEquiv F E)
        (QuotientGroup.mk (1 : IdeleClassGroup F)) =
      1 := by
  change
    Additive.toMul
        (globalNormResidueEquiv F E
          (Additive.ofMul
            (QuotientGroup.mk'
              (_root_.ideleClassNorm F E).range
              (1 : IdeleClassGroup F)))) =
      1
  simpa only [globalNormResidueMonoidHom_apply] using
    map_one (globalNormResidueMonoidHom F E)

private theorem globalNormResidueEquiv_mk
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (c : IdeleClassGroup F) :
    AddEquiv.toMultiplicative
        (globalNormResidueEquiv F E)
        (QuotientGroup.mk c) =
      globalNormResidueMonoidHom F E c := by
  change
    Additive.toMul
        (globalNormResidueEquiv F E
          (Additive.ofMul
            (QuotientGroup.mk'
              (_root_.ideleClassNorm F E).range c))) =
      globalNormResidueMonoidHom F E c
  exact (globalNormResidueMonoidHom_apply F E c).symm

private theorem globalNormResidueEquiv_ne_one_of_ne_mk_one
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (q :
      IdeleClassGroup F ⧸
        (_root_.ideleClassNorm F E).range)
    (hq : q ≠ QuotientGroup.mk (1 : IdeleClassGroup F)) :
    AddEquiv.toMultiplicative
        (globalNormResidueEquiv F E) q ≠
      1 := by
  intro h
  apply hq
  apply
    (AddEquiv.toMultiplicative
      (globalNormResidueEquiv F E)).injective
  exact
    h.trans
      (globalNormResidueEquiv_mk_one F E).symm

omit [NumberField K] [FiniteDimensional K L] in
/-- The chosen local-factor Artin product on the actual special
overextension `L(i)/K'` is trivial on principal ideles. -/
@[simp]
theorem
    ramifiedInfinitePlaceOverextensionGlobalArtin_principalIdele
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (x :
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)ˣ) :
    globalArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        (IdeleGroup.principalIdele
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified) x) =
      1 := by
  let :
      IsAbelianGalois ℚ rationalComplexificationCyclotomicField :=
    rationalComplexificationCyclotomicField_isAbelianGalois
  apply
    ramifiedInfinitePlaceOverextensionCyclotomicRestriction_injective
      (K := K) (L := L) v hRamified
  have hdiamond :=
    DFunLike.congr_fun
      (globalArtinMonoidHom_norm_restriction
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        (K' :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L' :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v))
      (IdeleGroup.principalIdele
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified) x)
  change
    ramifiedInfinitePlaceOverextensionCyclotomicRestriction
        (K := K) (L := L) v hRamified
        (globalArtinMonoidHom
          (K :=
            ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
          (L :=
            infinitePlaceComplexificationOverfield
              (K := K) (L := L) v)
          (IdeleGroup.principalIdele
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified) x)) =
      globalArtinMonoidHom
        (K := ℚ)
        (L := rationalComplexificationCyclotomicField)
        (IdeleGroup.norm ℚ
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (IdeleGroup.principalIdele
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified) x)) at hdiamond
  rw [IdeleGroup.norm_principalIdele,
    rationalComplexificationGlobalArtin_principalIdele] at hdiamond
  simpa only [map_one] using hdiamond

/-- The actual local-factor product for the special overextension,
descended through principal ideles of its real fixed field. -/
noncomputable def
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified) →*
      Gal(
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) /
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :=
  QuotientGroup.lift
    (IdeleGroup.principalSubgroup
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified))
    (globalArtinMonoidHom
      (K :=
        ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
      (L :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v))
    (by
      rintro _ ⟨x, rfl⟩
      exact
        ramifiedInfinitePlaceOverextensionGlobalArtin_principalIdele
          (K := K) (L := L) v hRamified x)

omit [NumberField K] [FiniteDimensional K L] in
/-- Evaluation of the descended special-overextension Artin map on
an idele representative is the genuine product of chosen local
symbols. -/
@[simp]
theorem
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_mk
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (a :
      IdeleGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
        (K := K) (L := L) v hRamified
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified))
          a) =
      globalArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        a := by
  rw [ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom]
  exact QuotientGroup.lift_mk _ _ _

omit [NumberField K] [FiniteDimensional K L] in
/-- The descended special-overextension Artin map kills every
genuine idele-class norm from its top field. -/
@[simp]
theorem
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_ideleClassNorm
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (c :
      IdeleClassGroup
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)) :
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
        (K := K) (L := L) v hRamified
        (_root_.ideleClassNorm
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          c) =
      1 := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
        (K := K) (L := L) v hRamified
        (_root_.ideleClassNorm
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup
              (infinitePlaceComplexificationOverfield
                (K := K) (L := L) v))
            a)) =
      1
  rw [_root_.ideleClassNorm_mk,
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_mk]
  exact
    globalArtinMonoidHom_ideleNorm_eq_one
      (K :=
        ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
      (L :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      a

 noncomputable def
    ramifiedInfinitePlaceOverextensionNormQuotientArtinData
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :=
  quotientLiftData
    (A :=
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified))
    (B :=
      Gal(
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) /
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)))
    (_root_.ideleClassNorm
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)).range
    (ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
      (K := K) (L := L) v hRamified)
    (by
      rintro _ ⟨c, rfl⟩
      exact
        ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_ideleClassNorm
          (K := K) (L := L) v hRamified c)

/-- The chosen-local-factor Artin map on the actual norm quotient of
the special overextension. -/
noncomputable def
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :=
  (ramifiedInfinitePlaceOverextensionNormQuotientArtinData
    (K := K) (L := L) v hRamified).1

omit [NumberField K] [FiniteDimensional K L] in
/-- Evaluation of the norm-quotient Artin map on an idele-class
representative. -/
@[simp]
theorem
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_mk
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ∀ c :
        IdeleClassGroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified),
      ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
          (K := K) (L := L) v hRamified
          (QuotientGroup.mk c) =
        ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
          (K := K) (L := L) v hRamified c :=
  (ramifiedInfinitePlaceOverextensionNormQuotientArtinData
    (K := K) (L := L) v hRamified).2

omit [NumberField K] [FiniteDimensional K L] in
/-- The norm-quotient Artin map for the special overextension is
surjective onto its actual Galois group. -/
theorem
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_surjective
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Function.Surjective
      (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
        (K := K) (L := L) v hRamified) := by
  intro σ
  obtain ⟨a, ha⟩ :=
    globalArtinMonoidHom_surjective
      (K :=
        ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
      (L :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      σ
  let c :
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified) :=
    QuotientGroup.mk'
      (IdeleGroup.principalSubgroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified))
      a
  refine
    ⟨QuotientGroup.mk c, ?_⟩
  rw [ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_mk,
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_mk]
  exact ha

omit [NumberField K] [FiniteDimensional K L] in
/-- The norm-quotient Artin map for the special overextension is
bijective. -/
theorem
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_bijective
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Function.Bijective
      (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
        (K := K) (L := L) v hRamified) := by
  let K' :=
    ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified
  let L' :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let Q :=
    IdeleClassGroup K' ⧸
      (_root_.ideleClassNorm K' L').range
  let e : Q ≃* Gal(L' / K') :=
    AddEquiv.toMultiplicative
      (globalNormResidueEquiv K' L')
  let : Finite Q :=
    Finite.of_injective e e.injective
  exact
    (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_surjective
      (K := K) (L := L) v hRamified).bijective_of_nat_card_le
        (Nat.card_congr e.toEquiv).le

omit [NumberField K] [FiniteDimensional K L] in
/-- Any two nonidentity automorphisms of the quadratic overextension agree. -/
theorem
    ramifiedInfinitePlaceOverextension_galois_eq_of_ne_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    {σ τ :
      Gal(
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) /
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified))}
    (hσ : σ ≠ 1)
    (hτ : τ ≠ 1) :
    σ = τ := by
  rcases
      ramifiedInfinitePlaceOverextension_eq_one_or_conjugation
        (K := K) (L := L) v hRamified σ with hσ1 | hσc
  · exact (hσ hσ1).elim
  rcases
      ramifiedInfinitePlaceOverextension_eq_one_or_conjugation
        (K := K) (L := L) v hRamified τ with hτ1 | hτc
  · exact (hτ hτ1).elim
  exact hσc.trans hτc.symm

omit [NumberField K] [FiniteDimensional K L] in
private theorem
    ramifiedInfinitePlaceOverextensionGlobalNormResidue_ne_one_of_ne_mk_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (q :
      IdeleClassGroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified) ⧸
        (_root_.ideleClassNorm
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)).range)
    (hq :
      q ≠
        QuotientGroup.mk
          (1 :
            IdeleClassGroup
              (ramifiedInfinitePlaceRealFixedField
                (K := K) (L := L) v hRamified))) :
    AddEquiv.toMultiplicative
        (globalNormResidueEquiv
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)) q ≠
      1 := by
  exact
    globalNormResidueEquiv_ne_one_of_ne_mk_one
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)
      q hq

omit [NumberField K] [FiniteDimensional K L] in
private theorem
    ramifiedInfinitePlaceOverextensionGlobalNormResidue_mk
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (c :
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    AddEquiv.toMultiplicative
        (globalNormResidueEquiv
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v))
        (QuotientGroup.mk c) =
      globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) c := by
  exact
    globalNormResidueEquiv_mk
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)
      c

omit [NumberField K] [FiniteDimensional K L] in
/-- At each class in the genuine norm quotient of the special
overextension, the chosen-local-factor product is the canonical
global norm-residue equivalence. -/
theorem
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_eq_globalNormResidue_apply
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (q :
      IdeleClassGroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified) ⧸
        (_root_.ideleClassNorm
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)).range) :
    ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
        (K := K) (L := L) v hRamified q =
      AddEquiv.toMultiplicative
        (globalNormResidueEquiv
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)) q := by
  let K' :=
    ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified
  let L' :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let N := (_root_.ideleClassNorm K' L').range
  let Q := IdeleClassGroup K' ⧸ N
  let : N.Normal := inferInstance
  change Q at q
  let qOne : Q :=
    QuotientGroup.mk
      (1 :
        IdeleClassGroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified))
  have hArtinOne :
      ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
          (K := K) (L := L) v hRamified
          (QuotientGroup.mk
            (1 :
              IdeleClassGroup
                (ramifiedInfinitePlaceRealFixedField
                  (K := K) (L := L) v hRamified))) =
        1 := by
    rw [ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_mk,
      map_one]
  have hResidueOne :
      AddEquiv.toMultiplicative
          (globalNormResidueEquiv
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v))
          (QuotientGroup.mk
            (1 :
              IdeleClassGroup
                (ramifiedInfinitePlaceRealFixedField
                  (K := K) (L := L) v hRamified))) =
        1 := by
    exact
      globalNormResidueEquiv_mk_one
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
  by_cases hq : q = qOne
  · subst q
    dsimp only [qOne]
    exact hArtinOne.trans hResidueOne.symm
  · have hArtinNe :
        ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom
            (K := K) (L := L) v hRamified q ≠
          1 := by
      intro h
      apply hq
      apply
        (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_bijective
          (K := K) (L := L) v hRamified).1
      exact
        h.trans
          hArtinOne.symm
    have hqRaw :
        q ≠
          QuotientGroup.mk
            (1 :
              IdeleClassGroup
                (ramifiedInfinitePlaceRealFixedField
                  (K := K) (L := L) v hRamified)) := by
      intro h
      apply hq
      exact h
    have hNormResidueNe :=
      ramifiedInfinitePlaceOverextensionGlobalNormResidue_ne_one_of_ne_mk_one
        (K := K) (L := L) v hRamified q hqRaw
    exact
      ramifiedInfinitePlaceOverextension_galois_eq_of_ne_one
        (K := K) (L := L) v hRamified hArtinNe hNormResidueNe

omit [NumberField K] [FiniteDimensional K L] in
private theorem
    ramifiedInfinitePlaceOverextensionIdeleClassArtin_eq_globalNormResidueEquiv_mk
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (c :
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
        (K := K) (L := L) v hRamified c =
      AddEquiv.toMultiplicative
        (globalNormResidueEquiv
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v))
        (QuotientGroup.mk c) := by
  exact
    (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_mk
      (K := K) (L := L) v hRamified c).symm.trans
      (ramifiedInfinitePlaceOverextensionNormQuotientArtinMonoidHom_eq_globalNormResidue_apply
        (K := K) (L := L) v hRamified
        (QuotientGroup.mk c))

omit [NumberField K] [FiniteDimensional K L] in
/-- On idele classes of the real fixed field, the actual product of
chosen local symbols for the special overextension is the canonical
global norm-residue map. -/
theorem
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_eq_globalNormResidue_apply
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (c :
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom
        (K := K) (L := L) v hRamified c =
      globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) c := by
  exact
    (ramifiedInfinitePlaceOverextensionIdeleClassArtin_eq_globalNormResidueEquiv_mk
      (K := K) (L := L) v hRamified
      c).trans
      (ramifiedInfinitePlaceOverextensionGlobalNormResidue_mk
        (K := K) (L := L) v hRamified c)

omit [NumberField K] [FiniteDimensional K L] in
/-- On an actual idele representative of the real fixed field, the
canonical global norm-residue map for the special overextension is
the product of the chosen local Artin symbols. -/
@[simp]
theorem
    globalNormResidueMonoidHom_ramifiedInfinitePlaceOverextension_ideleClass_mk
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (a :
      IdeleGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified))
          a) =
      globalArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        a := by
  exact
    (ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_eq_globalNormResidue_apply
      (K := K) (L := L) v hRamified
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified))
        a)).symm.trans
      (ramifiedInfinitePlaceOverextensionIdeleClassArtinMonoidHom_mk
        (K := K) (L := L) v hRamified a)

omit [NumberField K] [FiniteDimensional K L] in
/-- The canonical global norm-residue symbol of an archimedean
one-place idele class in the special overextension is the chosen
infinite local Artin symbol. -/
@[simp]
theorem
    globalNormResidueMonoidHom_ramifiedInfinitePlaceOverextension_infinitePlaceIdeleClass
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (w :
      InfinitePlace
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified))
    (x : w.Completionˣ) :
    globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (IdeleGroup.infinitePlaceIdeleClass w x) =
      chosenInfinitePlaceArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        w x := by
  change
    globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified))
          (IdeleGroup.infinitePlaceIdele w x)) =
      chosenInfinitePlaceArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        w x
  rw [
    globalNormResidueMonoidHom_ramifiedInfinitePlaceOverextension_ideleClass_mk,
    globalArtinMonoidHom_infinitePlaceIdele]

end

end ComplexConjugationOverextension

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.Transport
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Generic transport core for Hilbert class-field reciprocity

The quotient transport and its norm-residue evaluation are compiled once in
this leaf.  Big/small and actual/original Hilbert reciprocity specializations
reuse the named data provider without rebuilding the generic reciprocity
composite.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

/-- The shared commutativity provider used by the Hilbert reciprocity leaves. -/
theorem hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance
    hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutativeLocal
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

/-- Inverse norm-residue evaluation transported through a subgroup equality
and then through an arbitrary multiplicative equivalence. -/
theorem hilbertClassFieldQuotientTransport_inverse_apply_with
    {G A I : Type} [Group G] [Group A] [Group I]
    (N H : Subgroup G) [N.Normal] [H.Normal]
    (e : Additive (G ⧸ N) ≃+ Additive A)
    (h : N = H) (f : G ⧸ H ≃* I) (c : G) :
    f (QuotientGroup.quotientMulEquivOfEq h
        (Additive.toMul
          (e.symm (e
            (Additive.ofMul (QuotientGroup.mk' N c)))))) =
      f (QuotientGroup.mk' H c) := by
  apply congrArg f
  calc
    _ = QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul
            (Additive.ofMul (QuotientGroup.mk' N c))) :=
      congrArg
        (fun z => QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul z))
        (e.symm_apply_apply _)
    _ = QuotientGroup.mk' H c :=
      QuotientGroup.quotientMulEquivOfEq_mk h c

/-- Global reciprocity followed by subgroup-equality transport and a chosen
quotient equivalence. -/
noncomputable def hilbertClassFieldGlobalReciprocityTransportEquiv
    {F E I : Type}
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    [Group I]
    (H : Subgroup (IdeleClassGroup F))
    (h : (_root_.ideleClassNorm F E).range = H)
    (f : IdeleClassGroup F ⧸ H ≃* I) :
    Gal(E / F) ≃* I :=
  (AddEquiv.toMultiplicative
      (globalReciprocityEquiv F E)).trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans f)

/-- Evaluation of the shared transported reciprocity equivalence on the
global norm-residue symbol. -/
theorem hilbertClassFieldGlobalReciprocityTransport_globalNormResidue
    {F E I : Type}
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    [Group I]
    (H : Subgroup (IdeleClassGroup F))
    (h : (_root_.ideleClassNorm F E).range = H)
    (f : IdeleClassGroup F ⧸ H ≃* I)
    (c : IdeleClassGroup F) :
    hilbertClassFieldGlobalReciprocityTransportEquiv H h f
        (globalNormResidueMonoidHom F E c) =
      f (QuotientGroup.mk' H c) := by
  have hNormResidue :
      Additive.ofMul (globalNormResidueMonoidHom F E c) =
        globalNormResidueEquiv F E
          (Additive.ofMul
            (QuotientGroup.mk'
              (_root_.ideleClassNorm F E).range c)) :=
    congrArg (fun σ => Additive.ofMul σ)
      (globalNormResidueMonoidHom_apply F E c)
  calc
    _ = f (QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul
            ((globalNormResidueEquiv F E).symm
              (Additive.ofMul
                (globalNormResidueMonoidHom F E c))))) := rfl
    _ = f (QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul
            ((globalNormResidueEquiv F E).symm
              (globalNormResidueEquiv F E
                (Additive.ofMul
                  (QuotientGroup.mk'
                    (_root_.ideleClassNorm F E).range c)))))) :=
      congrArg
        (fun τ =>
          f (QuotientGroup.quotientMulEquivOfEq h
            (Additive.toMul
              ((globalNormResidueEquiv F E).symm τ))))
        hNormResidue
    _ = f (QuotientGroup.mk' H c) :=
      hilbertClassFieldQuotientTransport_inverse_apply_with
        ((_root_.ideleClassNorm F E).range) H
        (globalNormResidueEquiv F E) h f c

/-- The transported equivalence and its evaluation theorem, packaged once for
all four Hilbert class-field specializations. -/
noncomputable def hilbertClassFieldGlobalReciprocityTransportData
    {F E I : Type}
    [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    [Group I]
    (H : Subgroup (IdeleClassGroup F))
    (h : (_root_.ideleClassNorm F E).range = H)
    (f : IdeleClassGroup F ⧸ H ≃* I) :
    {e : Gal(E / F) ≃* I //
      ∀ c : IdeleClassGroup F,
        e (globalNormResidueMonoidHom F E c) =
          f (QuotientGroup.mk' H c)} :=
  ⟨hilbertClassFieldGlobalReciprocityTransportEquiv H h f,
    hilbertClassFieldGlobalReciprocityTransport_globalNormResidue H h f⟩

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.BigActual
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Big Hilbert reciprocity over the realized base field

This leaf specializes the shared reciprocity transport to the actual base
field of the selected big Hilbert class field.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable {K : Type} [Field K] [NumberField K]

local instance
    bigHilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

/-- The actual norm range of the selected big Hilbert class field is
the intrinsic big-Hilbert norm subgroup of its actual base field. -/
theorem bigHilbertClassField_ideleClassNorm_range_eq_intrinsic :
    (_root_.ideleClassNorm
      (bigHilbertClassFieldBase K)
      (bigHilbertClassField K)).range =
      bigHilbertClassFieldNormSubgroup
        (K := bigHilbertClassFieldBase K) := by
  rw [bigHilbertClassField_ideleClassNorm_range]
  exact
    bigHilbertClassFieldNormSubgroup_map_ideleClassCongr
      (bigHilbertClassFieldBaseEquiv (K := K))

/-- Global reciprocity identifies the genuine Galois group of the
selected big Hilbert class field with the narrow ideal class group of
the original number field. -/
 noncomputable def bigHilbertClassFieldReciprocityData :
    {e : Gal((bigHilbertClassField K) /
          (bigHilbertClassFieldBase K)) ≃*
        RayClass.NarrowClassGroup K //
      ∀ c : IdeleClassGroup (bigHilbertClassFieldBase K),
        e (globalNormResidueMonoidHom
            (bigHilbertClassFieldBase K)
            (bigHilbertClassField K) c) =
          bigHilbertNarrowClassGroupCongr
            (bigHilbertClassFieldBaseEquiv (K := K)).symm
            (bigHilbertClassFieldQuotientEquivNarrowClassGroup
              (K := bigHilbertClassFieldBase K)
              (QuotientGroup.mk'
                (bigHilbertClassFieldNormSubgroup
                  (K := bigHilbertClassFieldBase K)) c))} := by
  let d := hilbertClassFieldGlobalReciprocityTransportData
    (F := bigHilbertClassFieldBase K)
    (E := bigHilbertClassField K)
    (I := RayClass.NarrowClassGroup K)
    (bigHilbertClassFieldNormSubgroup
      (K := bigHilbertClassFieldBase K))
    (bigHilbertClassField_ideleClassNorm_range_eq_intrinsic
      (K := K))
    ((bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := bigHilbertClassFieldBase K)).trans
      (bigHilbertNarrowClassGroupCongr
        (bigHilbertClassFieldBaseEquiv (K := K)).symm))
  refine ⟨d.1, ?_⟩
  intro c
  exact d.2 c

/-- The reciprocity equivalence from the actual big Hilbert Galois group
to the narrow class group of the original number field. -/
noncomputable def bigHilbertClassFieldGaloisEquivNarrowClassGroup :
    Gal((bigHilbertClassField K) /
        (bigHilbertClassFieldBase K)) ≃*
      RayClass.NarrowClassGroup K :=
  (bigHilbertClassFieldReciprocityData (K := K)).1

/-- Under big-Hilbert reciprocity, the actual global norm-residue
symbol is the narrow ideal class of its idèle-class representative,
transported back to the original number field. -/
@[simp]
theorem bigHilbertClassFieldGaloisEquivNarrowClassGroup_globalNormResidue
    (c : IdeleClassGroup (bigHilbertClassFieldBase K)) :
    bigHilbertClassFieldGaloisEquivNarrowClassGroup (K := K)
        (globalNormResidueMonoidHom
          (bigHilbertClassFieldBase K)
          (bigHilbertClassField K) c) =
      bigHilbertNarrowClassGroupCongr
        (bigHilbertClassFieldBaseEquiv (K := K)).symm
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := bigHilbertClassFieldBase K)
          (QuotientGroup.mk'
            (bigHilbertClassFieldNormSubgroup
              (K := bigHilbertClassFieldBase K)) c)) := by
  exact (bigHilbertClassFieldReciprocityData (K := K)).2 c

/-- Representative form of big-Hilbert reciprocity: the global
norm-residue symbol of an actual idèle maps to its narrow ideal
class, with only the canonical base-field transport remaining. -/
@[simp]
theorem bigHilbertClassFieldGaloisEquivNarrowClassGroup_idele
    (a : IdeleGroup (bigHilbertClassFieldBase K)) :
    bigHilbertClassFieldGaloisEquivNarrowClassGroup (K := K)
        (globalNormResidueMonoidHom
          (bigHilbertClassFieldBase K)
          (bigHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup
              (bigHilbertClassFieldBase K)) a)) =
      bigHilbertNarrowClassGroupCongr
        (bigHilbertClassFieldBaseEquiv (K := K)).symm
        (QuotientGroup.mk'
          (RayClass.narrowDenominator
            (K := bigHilbertClassFieldBase K)) a) := by
  calc
    _ = bigHilbertNarrowClassGroupCongr
          (bigHilbertClassFieldBaseEquiv (K := K)).symm
          (bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := bigHilbertClassFieldBase K)
            (QuotientGroup.mk'
              (bigHilbertClassFieldNormSubgroup
                (K := bigHilbertClassFieldBase K))
              (QuotientGroup.mk'
                (IdeleGroup.principalSubgroup
                  (bigHilbertClassFieldBase K)) a))) :=
      (bigHilbertClassFieldReciprocityData (K := K)).2 _
    _ = _ :=
      congrArg
        (bigHilbertNarrowClassGroupCongr
          (bigHilbertClassFieldBaseEquiv (K := K)).symm)
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk
          (K := bigHilbertClassFieldBase K) a)

end GlobalClassFields
end GlobalClassFieldTheory

end

end
