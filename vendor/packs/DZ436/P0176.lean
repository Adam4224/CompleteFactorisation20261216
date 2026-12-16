-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0146
public import DZ436.P0051

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.RationalAbstractExtensionToOrdinary
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Rational abstract extension transport to ordinary idele classes

Compatibility of abstract extension with ordinary idele classes.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open CyclicCohomology

section RationalIdeleExtension

open Reciprocity
open LocalClassFieldTheory

/-- The abstract extension representation, followed by the actual
relative-to-ordinary comparison over the intermediate fixed field, is
the direct ordinary idele class represented by its upper fixed part. -/
theorem rationalAbstractExtensionIdeleClassEquiv_to_ordinary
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (x : (extensionFixedRepresentation
      rationalIdeleClassRepresentation
      K L hLK hnormal).V) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
    letI := hnormal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
      change FiniteDimensional ℚ
        (abstractFixedField ℚ (SeparableClosure ℚ) L)
      change FiniteDimensional ℚ E
      infer_instance
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    (MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := E)))
        (rationalAbstractExtensionIdeleClassEquiv
          K L hLK hnormal x) =
      (rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
        K L hLK).symm
        (extensionFixedRepresentationEquiv
          rationalIdeleClassRepresentation
          K L hLK hnormal x) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let := hnormal
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let : NumberField F :=
    NumberField.of_module_finite ℚ F
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal
  let eFixed :
      Additive (IdeleClassGroup E) ≃+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation L :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK
  let eRelative :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (IdeleClassGroup E) :=
    MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  let eTower :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (RelativeIdeleGroup.ClassGroup F E) :=
    (MulEquiv.toAdditive
      (TowerRelativeIdeleGroup.classGroupEquiv
        ℚ F E).symm).trans
      (MulEquiv.toAdditive
        (towerRelativeIdeleClassBaseChangeMulEquiv
          ℚ F E))
  let c :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) :=
    eRelative.symm (eFixed.symm (eAmbient x))
  have htransport :
      (MulEquiv.toAdditive
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F) (L := E))) (eTower c) =
        eRelative c := by
    change
      Additive.ofMul
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := F) (L := E)
            (towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
              ((TowerRelativeIdeleGroup.classGroupEquiv
                ℚ F E).symm (Additive.toMul c)))) =
        Additive.ofMul
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E) (Additive.toMul c))
    exact
      congrArg Additive.ofMul
        (relativeIdeleClassBaseChangeMulEquiv_tower
          ℚ F E (Additive.toMul c))
  change
    (MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := E)))
        (eTower
          (eRelative.symm
            (eFixed.symm (eAmbient x)))) =
      eFixed.symm (eAmbient x)
  calc
    _ = eRelative c := htransport
    _ = eFixed.symm (eAmbient x) := by
      exact eRelative.apply_symm_apply
        (eFixed.symm (eAmbient x))

end RationalIdeleExtension

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.RationalFixedFieldBaseChange
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Rational fixed-field base-change transport

Compatibility of abstract fixed-field inclusion with ordinary idele-class extension after
base change.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open CyclicCohomology

section RationalIdeleExtension

open Reciprocity
open LocalClassFieldTheory

/-- Under the rational fixed-field realization, abstract fixed-field
inclusion is the actual extension map on ordinary idele classes. -/
theorem rationalFixedFieldInclusion_baseChange_eq_ideleClassExtension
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : RelativeIdeleGroup.ClassGroup ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K)) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
    letI := hnormal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F :=
      NumberField.of_module_finite ℚ F
    letI : NumberField E :=
      NumberField.of_module_finite ℚ E
    (MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := E)))
        (rationalAbstractExtensionIdeleClassEquiv
          K L hLK hnormal
          ((extensionFixedRepresentationEquiv
            rationalIdeleClassRepresentation
              K L hLK hnormal).symm
            (fixedFieldInclusion
              rationalIdeleClassRepresentation K L hLK
              (rationalAbstractFixedFieldIdeleClassEquivFixed K
                (Additive.ofMul
                  (_root_.relativeIdeleClassBaseChangeMulEquiv
                    (K := ℚ) (L := F) c)))))) =
      Additive.ofMul
        (ideleClassExtension F E
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) c)) := by
  dsimp only
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let := hnormal
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField F :=
    NumberField.of_module_finite ℚ F
  let : NumberField E :=
    NumberField.of_module_finite ℚ E
  let q : IdeleClassGroup F :=
    _root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := F) c
  have hInclusion :=
    rationalAbstractExtensionIdeleClassEquiv_fixedFieldInclusion
      K L hLK hnormal c
  change
    rationalAbstractExtensionIdeleClassEquiv
        K L hLK hnormal
        ((extensionFixedRepresentationEquiv
          rationalIdeleClassRepresentation
            K L hLK hnormal).symm
          (fixedFieldInclusion
            rationalIdeleClassRepresentation K L hLK
            (rationalAbstractFixedFieldIdeleClassEquivFixed K
              (Additive.ofMul q)))) =
      Additive.ofMul
        (RelativeIdeleGroup.classInclusion F E q)
    at hInclusion
  have hBaseChange :=
    congrArg
      (MulEquiv.toAdditive
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F) (L := E))) hInclusion
  change
    (MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := E)))
        (rationalAbstractExtensionIdeleClassEquiv
          K L hLK hnormal
          ((extensionFixedRepresentationEquiv
            rationalIdeleClassRepresentation
              K L hLK hnormal).symm
            (fixedFieldInclusion
              rationalIdeleClassRepresentation K L hLK
              (rationalAbstractFixedFieldIdeleClassEquivFixed K
                (Additive.ofMul q))))) =
      Additive.ofMul
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F) (L := E)
          (RelativeIdeleGroup.classInclusion F E q))
    at hBaseChange
  have hClassInclusion :
      Additive.ofMul
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := F) (L := E)
            (RelativeIdeleGroup.classInclusion F E q)) =
        Additive.ofMul (ideleClassExtension F E q) :=
    congrArg Additive.ofMul
      (_root_.relativeIdeleClassBaseChangeMulEquiv_classInclusion
        (K := F) (L := E) q)
  change
    (MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := E)))
        (rationalAbstractExtensionIdeleClassEquiv
          K L hLK hnormal
          ((extensionFixedRepresentationEquiv
            rationalIdeleClassRepresentation
              K L hLK hnormal).symm
            (fixedFieldInclusion
              rationalIdeleClassRepresentation K L hLK
              (rationalAbstractFixedFieldIdeleClassEquivFixed K
                (Additive.ofMul q))))) =
      Additive.ofMul (ideleClassExtension F E q)
  exact hBaseChange.trans hClassInclusion

end RationalIdeleExtension

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.RationalFiniteNormTransfer.FieldSpine
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Fixed-field instance spine for rational finite-norm transport

This leaf names the finite-dimensional, scalar-tower, number-field, Galois,
and quotient instances reused by the rational finite-norm transport modules.
The public dependent type aliases are compiled once here.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open CyclicCohomology

section RationalIdeleExtension

open Reciprocity
open LocalClassFieldTheory

namespace RationalFiniteNormTransferInternal

/-- Shared commutativity proof for ordinary idèle class groups. -/
theorem ideleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance
    fieldSpineIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ideleClassGroupIsMulCommutative

/-- Shared normality proof for subgroups of ordinary idèle class groups. -/
theorem ideleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

local instance
    fieldSpineIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  ideleClassSubgroupNormal N

/-- The canonical absolute algebra structure on a rational relative fixed field. -/
@[reducible] noncomputable def absoluteAlgebra
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    Algebra ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) :=
  inferInstance

theorem absoluteFinite
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          L (le_baseField L)) := by
  let : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K)) := hKfinite
  let : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK) := hfinite
  exact FiniteGaloisSubextension.finite_extension_trans
    hLK (le_baseField K)


/-- The finite-dimensional structure on a rational abstract fixed field. -/
theorem fixedFiniteDimensional
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K hKfinite

/-- The relative finite-dimensional structure on the fixed-field extension
attached to an inclusion of closed subgroups. -/
theorem relativeFiniteDimensional
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ) K)
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite

/-- The canonical scalar tower on a rational relative fixed field. -/
theorem relativeScalarTower
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K)
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

/-- Absolute finite-dimensionality of a rational relative fixed field. -/
theorem relativeAbsoluteFiniteDimensional
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let : FiniteDimensional ℚ F := fixedFiniteDimensional K
  let : FiniteDimensional F E := relativeFiniteDimensional K L hLK
  let : IsScalarTower ℚ F E := relativeScalarTower K L hLK
  exact FiniteDimensional.trans ℚ F E

/-- The number-field structure on a rational abstract fixed field. -/
theorem fixedNumberField
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    NumberField (abstractFixedField ℚ (SeparableClosure ℚ) K) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let : FiniteDimensional ℚ F := fixedFiniteDimensional K
  exact NumberField.of_module_finite ℚ F

/-- The number-field structure on a rational relative fixed field. -/
theorem relativeNumberField
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) := by
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let : FiniteDimensional ℚ E :=
    relativeAbsoluteFiniteDimensional K L hLK
  exact NumberField.of_module_finite ℚ E

/-- The Galois structure on a normal rational relative fixed field. -/
theorem relativeIsGalois
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) K)
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ) K L hLK hnormal

end RationalFiniteNormTransferInternal

local instance
    fieldSpinePublicIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  RationalFiniteNormTransferInternal.ideleClassGroupIsMulCommutative

local instance
    fieldSpinePublicIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  RationalFiniteNormTransferInternal.ideleClassSubgroupNormal N

/-- The fixed-field idele-class type used as the domain of rational
finite-norm transport. -/
noncomputable abbrev rationalFiniteNormTransferBaseIdeleClass
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] : Type :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField K
  IdeleClassGroup F

/-- The additive ordinary idele-class norm quotient used as the target of
rational finite-norm transport. -/
noncomputable abbrev rationalFiniteNormTransferQuotientTarget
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] : Type :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI := hnormal
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  letI : FiniteDimensional F E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      K L hLK
  letI : IsScalarTower ℚ F E :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      K L hLK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K L hLK
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField K
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K L hLK
  letI : IsGalois F E :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      K L hLK hnormal
  Additive (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range)


namespace RationalFiniteNormTransferInternal

/-- The canonical additive zero on the named finite-norm transfer target.
Naming this instance prevents repeated typeclass reduction of the dependent
fixed-field quotient. -/
@[reducible] noncomputable def quotientTargetZero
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
    Zero (rationalFiniteNormTransferQuotientTarget
      K L hLK hnormal) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  letI : FiniteDimensional F E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      K L hLK
  letI : IsScalarTower ℚ F E :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      K L hLK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K L hLK
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField K
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K L hLK
  letI : IsGalois F E :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      K L hLK hnormal
  exact inferInstanceAs
    (Zero (Additive
      (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range)))


end RationalFiniteNormTransferInternal

/-- The ordinary idele-class type of the upper fixed field in a rational
finite-norm transfer. -/
noncomputable abbrev rationalFiniteNormTransferExtensionIdeleClass
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] : Type :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  letI : FiniteDimensional F E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      K L hLK
  letI : IsScalarTower ℚ F E :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      K L hLK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K L hLK
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField K
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K L hLK
  IdeleClassGroup E


end RationalIdeleExtension

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.RationalFiniteNormTransfer.Quotient
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Norm quotient maps for rational finite-norm transport

This compiled leaf preserves the original public declarations while reusing
the shared fixed-field instance providers.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open CyclicCohomology

section RationalIdeleExtension

open Reciprocity
open LocalClassFieldTheory

local instance
    quotientIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  RationalFiniteNormTransferInternal.ideleClassGroupIsMulCommutative

local instance
    quotientIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  RationalFiniteNormTransferInternal.ideleClassSubgroupNormal N

/-- The canonical map from ordinary idele classes to the additive norm
quotient used by rational finite-norm transport. -/
noncomputable def rationalFiniteNormTransferQuotientMap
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
    rationalFiniteNormTransferBaseIdeleClass K →
      rationalFiniteNormTransferQuotientTarget
        K L hLK hnormal := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  letI : FiniteDimensional F E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      K L hLK
  letI : IsScalarTower ℚ F E :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      K L hLK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K L hLK
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField K
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K L hLK
  exact fun c : IdeleClassGroup F =>
    Additive.ofMul (QuotientGroup.mk c)

/-- Membership in the ordinary norm range represented by the rational
finite-norm quotient. -/
noncomputable def rationalFiniteNormTransferNormMembership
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Prop :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  letI : FiniteDimensional F E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      K L hLK
  letI : IsScalarTower ℚ F E :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      K L hLK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K L hLK
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField K
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K L hLK
  letI : IsGalois F E :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      K L hLK hnormal
  c ∈ (_root_.ideleClassNorm F E).range

/-- A rational finite norm class is sent to the canonical quotient class of
its ordinary idele-class representative. -/
theorem rationalFiniteNormTransferFiniteNormClass_spec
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (b : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation K) :
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
        K L hLK hnormal
        (finiteNormClass rationalIdeleClassRepresentation K L hLK b) =
      rationalFiniteNormTransferQuotientMap
        K L hLK hnormal
        (Additive.toMul
          ((rationalAbstractFixedFieldIdeleClassEquivFixed K).symm b)) := by
  have h :=
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK hnormal b
  exact h

/-- The named zero-class input for the canonical finite-norm transfer. -/
noncomputable def rationalFiniteNormTransferCanonicalFiniteNormClassZero
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Prop :=
  (0 : FiniteNormQuotient rationalIdeleClassRepresentation H L hLH) =
    finiteNormClass rationalIdeleClassRepresentation H L hLH
      (fixedFieldInclusion rationalIdeleClassRepresentation K H hHK
        (rationalAbstractFixedFieldIdeleClassEquivFixed K
          (Additive.ofMul c)))

end RationalIdeleExtension

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.RationalFiniteNormTransfer.Representatives
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Representatives and comparison endpoints for rational finite-norm transport

This compiled leaf preserves the original public declarations while reusing
the shared fixed-field instance providers.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open CyclicCohomology

section RationalIdeleExtension

open Reciprocity
open LocalClassFieldTheory

local instance
    representativesIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  RationalFiniteNormTransferInternal.ideleClassGroupIsMulCommutative

local instance
    representativesIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  RationalFiniteNormTransferInternal.ideleClassSubgroupNormal N

/-- The ordinary idele-class representative obtained from abstract fixed-field
inclusion. -/
noncomputable def rationalFiniteNormTransferAbstractRepresentative
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation K) :=
  letI hLfinite := RationalFiniteNormTransferInternal.absoluteFinite
    K L hLK (hKfinite := hKfinite) (hfinite := hfinite)
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : Algebra ℚ E :=
    RationalFiniteNormTransferInternal.absoluteAlgebra K L hLK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional L
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K L hLK
  Additive.toMul
    ((rationalAbstractFixedFieldIdeleClassEquivFixed L).symm
      (fixedFieldInclusion rationalIdeleClassRepresentation
        K L hLK a))


/-- The canonical fixed-field representative attached to an ordinary base
idele class. -/
noncomputable def rationalFiniteNormTransferCanonicalFixedRepresentative
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) :
    rationalFiniteNormTransferExtensionIdeleClass K L hLK := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  letI : FiniteDimensional F E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      K L hLK
  letI : IsScalarTower ℚ F E :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      K L hLK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K L hLK
  letI : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField K
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K L hLK
  exact Additive.toMul
    ((rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK).symm
      (fixedFieldInclusion rationalIdeleClassRepresentation K L hLK
        (rationalAbstractFixedFieldIdeleClassEquivFixed K
          (Additive.ofMul c))))

/-- The ordinary extension representative attached to the same base idele
class. -/
noncomputable def rationalFiniteNormTransferOrdinaryExtensionRepresentative
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (_hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) :
    rationalFiniteNormTransferExtensionIdeleClass K L hLK := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  letI : FiniteDimensional F E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      K L hLK
  letI : IsScalarTower ℚ F E :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      K L hLK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K L hLK
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField K
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K L hLK
  letI : IsGalois F E :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      K L hLK _hnormal
  exact ideleClassExtension F E c

/-- The common additive endpoint appearing in the base-change and
relative-to-ordinary comparisons. -/
noncomputable def rationalFiniteNormTransferCanonicalAbstractExtensionEndpoint
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (_hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) :
    Additive (rationalFiniteNormTransferExtensionIdeleClass K L hLK) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  letI : FiniteDimensional F E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      K L hLK
  letI : IsScalarTower ℚ F E :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      K L hLK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K L hLK
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField K
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K L hLK
  letI : IsGalois F E :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      K L hLK _hnormal
  let eK := rationalAbstractFixedFieldIdeleClassEquivFixed K
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK _hnormal
  exact
    (MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := E)))
      (rationalAbstractExtensionIdeleClassEquiv
        K L hLK _hnormal
        (eAmbient.symm
          (fixedFieldInclusion rationalIdeleClassRepresentation K L hLK
            (eK (Additive.ofMul c)))))


end RationalIdeleExtension

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.RationalFiniteNormTransfer.MembershipTypes
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Named membership endpoints for rational finite-norm transport

This compiled leaf preserves the original public declarations while reusing
the shared fixed-field instance providers.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open CyclicCohomology

section RationalIdeleExtension

open Reciprocity
open LocalClassFieldTheory

local instance
    membershipTypesIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  RationalFiniteNormTransferInternal.ideleClassGroupIsMulCommutative

local instance
    membershipTypesIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  RationalFiniteNormTransferInternal.ideleClassSubgroupNormal N

/-- Membership in the ordinary norm range on the relative `K/H/L` field
spine.  The absolute `H` presentation used by the finite-norm quotient does
not occur in this public endpoint. -/
noncomputable def rationalFiniteNormTransferRelativeNormMembership
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (_hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferExtensionIdeleClass K H hHK) : Prop :=
  letI := RationalFiniteNormTransferInternal.absoluteFinite
    K H hHK (hKfinite := hKfinite) (hfinite := hKHfinite)
  let B := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hHK
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLH
  letI : FiniteDimensional ℚ B :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  letI : FiniteDimensional B E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      K H hHK
  letI : IsScalarTower ℚ B E :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      K H hHK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K H hHK
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K H hHK
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional H
  letI : FiniteDimensional ℚ U :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      H L hLH
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField H
  letI : NumberField U :=
    RationalFiniteNormTransferInternal.relativeNumberField
      H L hLH
  letI : Algebra E U := by
    change Algebra F U
    exact U.algebra
  letI : Module E U := by
    change Module F U
    exact (U.algebra : Algebra F U).toModule
  letI : FiniteDimensional E U := by
    change FiniteDimensional F U
    exact RationalFiniteNormTransferInternal.relativeFiniteDimensional
      H L hLH
  letI : IsScalarTower ℚ E U := by
    change IsScalarTower ℚ F U
    exact RationalFiniteNormTransferInternal.relativeScalarTower
      H L hLH
  letI : IsGalois E U := by
    change IsGalois F U
    exact RationalFiniteNormTransferInternal.relativeIsGalois
      H L hLH _hLHnormal
  c ∈ (_root_.ideleClassNorm E U).range

/-- The named relative norm-membership endpoint for the canonical ordinary
extension representative. -/
@[irreducible]
noncomputable def
    rationalFiniteNormTransferCanonicalOrdinaryExtensionNormMembership
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hHKnormal : (extensionSubgroup K H hHK).Normal)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Prop :=
  rationalFiniteNormTransferRelativeNormMembership
    K H L hHK hLH hLHnormal
      (rationalFiniteNormTransferOrdinaryExtensionRepresentative
        K H hHK hHKnormal c)

/-- The absolute-`H` norm-membership endpoint used internally by the finite
norm quotient before transport to the relative `K/H` presentation. -/
noncomputable def
    rationalFiniteNormTransferCanonicalOrdinaryExtensionAbsoluteNormMembership
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hHKnormal : (extensionSubgroup K H hHK).Normal)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Prop :=
  letI := RationalFiniteNormTransferInternal.absoluteFinite
    K H hHK (hKfinite := hKfinite) (hfinite := hKHfinite)
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLH
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional H
  letI : FiniteDimensional F U :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      H L hLH
  letI : IsScalarTower ℚ F U :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      H L hLH
  letI : FiniteDimensional ℚ U :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      H L hLH
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField H
  letI : NumberField U :=
    RationalFiniteNormTransferInternal.relativeNumberField
      H L hLH
  letI : IsGalois F U :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      H L hLH hLHnormal
  rationalFiniteNormTransferOrdinaryExtensionRepresentative
      K H hHK hHKnormal c ∈
    (_root_.ideleClassNorm F U).range

/-- Absolute norm membership of the canonical representative produced by the
finite-norm-class comparison. -/
noncomputable def
    rationalFiniteNormTransferCanonicalFiniteNormRepresentativeAbsoluteNormMembership
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Prop :=
  letI := RationalFiniteNormTransferInternal.absoluteFinite
    K H hHK (hKfinite := hKfinite) (hfinite := hKHfinite)
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLH
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional H
  letI : FiniteDimensional F U :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      H L hLH
  letI : IsScalarTower ℚ F U :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      H L hLH
  letI : FiniteDimensional ℚ U :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      H L hLH
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField H
  letI : NumberField U :=
    RationalFiniteNormTransferInternal.relativeNumberField
      H L hLH
  letI : IsGalois F U :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      H L hLH hLHnormal
  let b :=
    fixedFieldInclusion rationalIdeleClassRepresentation K H hHK
      (rationalAbstractFixedFieldIdeleClassEquivFixed K
        (Additive.ofMul c))
  Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm b) ∈
    (_root_.ideleClassNorm F U).range

/-- Packaged absolute membership of the finite-norm representative. -/
structure RationalFiniteNormTransferCanonicalFiniteNormRepresentativeMembershipData
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Type where
  /-- The packaged finite-norm-representative membership proof. -/
  membership :
    rationalFiniteNormTransferCanonicalFiniteNormRepresentativeAbsoluteNormMembership
      K H L hHK hLH hLHnormal c

/-- The finite-norm representative and zero have the same named ordinary
quotient value. -/
noncomputable def
    rationalFiniteNormTransferCanonicalFiniteNormRepresentativeQuotientZero
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Prop :=
  letI hHfinite := RationalFiniteNormTransferInternal.absoluteFinite
    K H hHK (hKfinite := hKfinite) (hfinite := hKHfinite)
  let b :=
    fixedFieldInclusion rationalIdeleClassRepresentation K H hHK
      (rationalAbstractFixedFieldIdeleClassEquivFixed K
        (Additive.ofMul c))
  let finiteNormRepresentative :
      rationalFiniteNormTransferBaseIdeleClass
        (hKfinite := hHfinite) H :=
    Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm b)
  rationalFiniteNormTransferQuotientMap
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal finiteNormRepresentative =
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal 0

/-- Packaged quotient-zero comparison for the finite-norm representative. -/
structure RationalFiniteNormTransferCanonicalFiniteNormRepresentativeQuotientZeroData
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Type where
  /-- The packaged quotient-zero equality. -/
  equality :
    rationalFiniteNormTransferCanonicalFiniteNormRepresentativeQuotientZero
      K H L hHK hLH hLHnormal c

/-- The named quotient-target zero equality obtained after evaluating the
finite-norm quotient equivalence at zero. -/
noncomputable def
    rationalFiniteNormTransferCanonicalFiniteNormRepresentativeTargetZero
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Prop :=
  letI hHfinite := RationalFiniteNormTransferInternal.absoluteFinite
    K H hHK (hKfinite := hKfinite) (hfinite := hKHfinite)
  letI : Zero
      (rationalFiniteNormTransferQuotientTarget
        (hKfinite := hHfinite) (hfinite := hHLfinite)
        H L hLH hLHnormal) :=
    RationalFiniteNormTransferInternal.quotientTargetZero
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal
  let b :=
    fixedFieldInclusion rationalIdeleClassRepresentation K H hHK
      (rationalAbstractFixedFieldIdeleClassEquivFixed K
        (Additive.ofMul c))
  let finiteNormRepresentative :
      rationalFiniteNormTransferBaseIdeleClass
        (hKfinite := hHfinite) H :=
    Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm b)
  rationalFiniteNormTransferQuotientMap
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal finiteNormRepresentative = 0

/-- Packaged quotient-target zero equality for the finite-norm
representative. -/
structure RationalFiniteNormTransferCanonicalFiniteNormRepresentativeTargetZeroData
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Type where
  /-- The packaged target-zero equality. -/
  equality :
    rationalFiniteNormTransferCanonicalFiniteNormRepresentativeTargetZero
      K H L hHK hLH hLHnormal c

/-- Packaged absolute norm membership used to keep the provider proof's
dependent field spine out of declaration finalization. -/
structure RationalFiniteNormTransferCanonicalAbsoluteNormMembershipData
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hHKnormal : (extensionSubgroup K H hHK).Normal)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Type where
  /-- The packaged absolute norm-membership proof. -/
  membership :
    rationalFiniteNormTransferCanonicalOrdinaryExtensionAbsoluteNormMembership
      K H L hHK hLH hHKnormal hLHnormal c

/-- Packaged relative norm membership used as the final internal provider
boundary before exposing the canonical theorem. -/
structure RationalFiniteNormTransferCanonicalNormMembershipData
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hHKnormal : (extensionSubgroup K H hHK).Normal)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Type where
  /-- The packaged relative norm-membership proof. -/
  membership :
    rationalFiniteNormTransferCanonicalOrdinaryExtensionNormMembership
      K H L hHK hLH hHKnormal hLHnormal c


end RationalIdeleExtension

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.RationalFiniteNormTransfer.FiniteNormClass
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite norm-class evaluation after fixed-field inclusion

This compiled leaf preserves the original public declarations while reusing
the shared fixed-field instance providers.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open CyclicCohomology

section RationalIdeleExtension

open Reciprocity
open LocalClassFieldTheory

local instance
    finiteNormClassIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  RationalFiniteNormTransferInternal.ideleClassGroupIsMulCommutative

local instance
    finiteNormClassIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  RationalFiniteNormTransferInternal.ideleClassSubgroupNormal N

/-- Transporting a finite norm class after fixed-field inclusion is the
canonical norm-quotient class of its named abstract representative. The three
fields are supplied directly so clients that already have their finite-extension
context do not rebuild an intermediate-subgroup instance tower. -/
theorem rationalFiniteNormTransferFiniteNormClass_eq_abstractRepresentative
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H (le_baseField H))]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation K) :
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
        H L hLH hLHnormal
        (finiteNormClass rationalIdeleClassRepresentation H L hLH
          (fixedFieldInclusion rationalIdeleClassRepresentation
            K H hHK a)) =
      rationalFiniteNormTransferQuotientMap
        H L hLH hLHnormal
        (rationalFiniteNormTransferAbstractRepresentative
          K H hHK a) := by
  let q :
      rationalFiniteNormTransferBaseIdeleClass
          (hKfinite := hHfinite) H →
        rationalFiniteNormTransferQuotientTarget
          (hKfinite := hHfinite) (hfinite := hHLfinite)
          H L hLH hLHnormal :=
    fun c => Additive.ofMul (QuotientGroup.mk c)
  let abstractRepresentative :
      rationalFiniteNormTransferBaseIdeleClass
        (hKfinite := hHfinite) H :=
    rationalFiniteNormTransferAbstractRepresentative
      (hKfinite := hKfinite) (hfinite := hKHfinite)
      K H hHK a
  have hclass :
      rationalFiniteNormQuotientEquivIdeleClassNormQuotient
          H L hLH hLHnormal
          (finiteNormClass rationalIdeleClassRepresentation H L hLH
            (fixedFieldInclusion rationalIdeleClassRepresentation
              K H hHK a)) =
        q abstractRepresentative :=
    rationalFiniteNormTransferFiniteNormClass_spec
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal
      (fixedFieldInclusion rationalIdeleClassRepresentation
        K H hHK a)
  exact hclass


end RationalIdeleExtension

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.RationalFiniteNormTransfer.Compatibility
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Compatibility of rational finite-norm representatives

This compiled leaf preserves the original public declarations while reusing
the shared fixed-field instance providers.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open CyclicCohomology

section RationalIdeleExtension

open Reciprocity
open LocalClassFieldTheory

local instance
    compatibilityIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  RationalFiniteNormTransferInternal.ideleClassGroupIsMulCommutative

local instance
    compatibilityIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  RationalFiniteNormTransferInternal.ideleClassSubgroupNormal N

/-- Named base-change comparison for the canonical ordinary input. -/
noncomputable def
    rationalFiniteNormTransferCanonicalBaseChangeCompatibility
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Prop :=
  rationalFiniteNormTransferCanonicalAbstractExtensionEndpoint
      K L hLK hnormal c =
    Additive.ofMul
      (rationalFiniteNormTransferOrdinaryExtensionRepresentative
        K L hLK hnormal c)

/-- Named relative-to-ordinary comparison for the same canonical input. -/
noncomputable def
    rationalFiniteNormTransferCanonicalToOrdinaryCompatibility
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Prop :=
  rationalFiniteNormTransferCanonicalAbstractExtensionEndpoint
      K L hLK hnormal c =
    Additive.ofMul
      (rationalFiniteNormTransferCanonicalFixedRepresentative
        K L hLK c)

/-- The canonical abstract endpoint is ordinary idele-class extension. -/
theorem rationalFiniteNormTransferCanonicalBaseChangeCompatibility_proof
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) :
    rationalFiniteNormTransferCanonicalBaseChangeCompatibility
      K L hLK hnormal c := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  obtain ⟨relativeClass, rfl⟩ :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := F)).surjective c
  change
    rationalFiniteNormTransferCanonicalAbstractExtensionEndpoint
        K L hLK hnormal
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) relativeClass) =
      Additive.ofMul
        (rationalFiniteNormTransferOrdinaryExtensionRepresentative
          K L hLK hnormal
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := F) relativeClass))
  simpa only [rationalFiniteNormTransferCanonicalAbstractExtensionEndpoint,
      rationalFiniteNormTransferOrdinaryExtensionRepresentative] using
    (rationalFixedFieldInclusion_baseChange_eq_ideleClassExtension
      K L hLK hnormal relativeClass)

/-- The same abstract endpoint is represented by the canonical fixed-field
idele class. -/
theorem rationalFiniteNormTransferCanonicalToOrdinaryCompatibility_proof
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) :
    rationalFiniteNormTransferCanonicalToOrdinaryCompatibility
      K L hLK hnormal c := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional K
  let : FiniteDimensional F E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      K L hLK
  let : IsScalarTower ℚ F E :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      K L hLK
  let : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K L hLK
  let : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField K
  let : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K L hLK
  let : IsGalois F E :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      K L hLK hnormal
  let eL :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal
  let x :
      (extensionFixedRepresentation
        rationalIdeleClassRepresentation K L hLK hnormal).V :=
    eAmbient.symm
      (fixedFieldInclusion rationalIdeleClassRepresentation K L hLK
        (rationalAbstractFixedFieldIdeleClassEquivFixed K
          (Additive.ofMul c)))
  have hOrdinary :=
    rationalAbstractExtensionIdeleClassEquiv_to_ordinary
      K L hLK hnormal x
  have hx :
      eAmbient x =
        fixedFieldInclusion rationalIdeleClassRepresentation K L hLK
          (rationalAbstractFixedFieldIdeleClassEquivFixed K
            (Additive.ofMul c)) :=
    eAmbient.apply_symm_apply
      (fixedFieldInclusion rationalIdeleClassRepresentation K L hLK
        (rationalAbstractFixedFieldIdeleClassEquivFixed K
          (Additive.ofMul c)))
  change
    rationalFiniteNormTransferCanonicalAbstractExtensionEndpoint
        K L hLK hnormal c =
      Additive.ofMul
        (rationalFiniteNormTransferCanonicalFixedRepresentative
          K L hLK c)
  simpa only [rationalFiniteNormTransferCanonicalAbstractExtensionEndpoint,
      rationalFiniteNormTransferCanonicalFixedRepresentative,
      ofMul_toMul, eL, eAmbient, x] using
    hOrdinary.trans (congrArg (fun z => eL.symm z) hx)

/-- The named compatibility proposition between the canonical fixed-field
representative and ordinary idele-class extension. -/
noncomputable def
    rationalFiniteNormTransferCanonicalFixedRepresentativeExtensionCompatibility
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) : Prop :=
    rationalFiniteNormTransferCanonicalFixedRepresentative K L hLK c =
      rationalFiniteNormTransferOrdinaryExtensionRepresentative
        K L hLK hnormal c

/-- Fixed-field inclusion gives exactly the ordinary idele-class extension of
the canonical base representative. -/
theorem rationalFiniteNormTransferCanonicalFixedRepresentative_eq_extension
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K) :
    rationalFiniteNormTransferCanonicalFixedRepresentativeExtensionCompatibility
      K L hLK hnormal c := by
  change
    rationalFiniteNormTransferCanonicalFixedRepresentative K L hLK c =
      rationalFiniteNormTransferOrdinaryExtensionRepresentative
        K L hLK hnormal c
  have hBaseChange :=
    rationalFiniteNormTransferCanonicalBaseChangeCompatibility_proof
      K L hLK hnormal c
  have hToOrdinary :=
    rationalFiniteNormTransferCanonicalToOrdinaryCompatibility_proof
      K L hLK hnormal c
  change
    rationalFiniteNormTransferCanonicalAbstractExtensionEndpoint
        K L hLK hnormal c =
      Additive.ofMul
        (rationalFiniteNormTransferOrdinaryExtensionRepresentative
          K L hLK hnormal c) at hBaseChange
  change
    rationalFiniteNormTransferCanonicalAbstractExtensionEndpoint
        K L hLK hnormal c =
      Additive.ofMul
        (rationalFiniteNormTransferCanonicalFixedRepresentative
          K L hLK c) at hToOrdinary
  simpa only [toMul_ofMul] using
    congrArg Additive.toMul (hToOrdinary.symm.trans hBaseChange)


end RationalIdeleExtension

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.RationalFiniteNormTransfer.ZeroTransport
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Zero-class transport to norm membership

This compiled leaf preserves the original public declarations while reusing
the shared fixed-field instance providers.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open CyclicCohomology

section RationalIdeleExtension

open Reciprocity
open LocalClassFieldTheory

local instance
    zeroTransportIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  RationalFiniteNormTransferInternal.ideleClassGroupIsMulCommutative

local instance
    zeroTransportIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  RationalFiniteNormTransferInternal.ideleClassSubgroupNormal N

/-- Internal finite-norm-class-zero to quotient-zero step. -/
 noncomputable def
    rationalFiniteNormTransferCanonicalFiniteNormClassZero_implies_finiteNormRepresentativeQuotientZero
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K)
    (hincludeCanonical :
      rationalFiniteNormTransferCanonicalFiniteNormClassZero
        K H L hHK hLH c) :
    RationalFiniteNormTransferCanonicalFiniteNormRepresentativeQuotientZeroData
      K H L hHK hLH hLHnormal c := by
  refine ⟨?_⟩
  let hHfinite := RationalFiniteNormTransferInternal.absoluteFinite
    K H hHK (hKfinite := hKfinite) (hfinite := hKHfinite)
  change
    (0 : FiniteNormQuotient rationalIdeleClassRepresentation H L hLH) =
      finiteNormClass rationalIdeleClassRepresentation H L hLH
        (fixedFieldInclusion rationalIdeleClassRepresentation K H hHK
          (rationalAbstractFixedFieldIdeleClassEquivFixed K
            (Additive.ofMul c))) at hincludeCanonical
  let e :=
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal
  let q :=
    rationalFiniteNormTransferQuotientMap
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal
  let b : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation H :=
    fixedFieldInclusion rationalIdeleClassRepresentation K H hHK
      (rationalAbstractFixedFieldIdeleClassEquivFixed K
        (Additive.ofMul c))
  let finiteNormRepresentative :
      rationalFiniteNormTransferBaseIdeleClass
        (hKfinite := hHfinite) H :=
    Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm b)
  change
    rationalFiniteNormTransferQuotientMap
        (hKfinite := hHfinite) (hfinite := hHLfinite)
        H L hLH hLHnormal finiteNormRepresentative =
      rationalFiniteNormQuotientEquivIdeleClassNormQuotient
        (hKfinite := hHfinite) (hfinite := hHLfinite)
        H L hLH hLHnormal 0
  have htransport :
      e
          (finiteNormClass rationalIdeleClassRepresentation H L hLH b) =
        q finiteNormRepresentative := by
    simpa only [e, q, b, finiteNormRepresentative] using
      (rationalFiniteNormTransferFiniteNormClass_spec
        (hKfinite := hHfinite) (hfinite := hHLfinite)
        H L hLH hLHnormal b)
  calc
    q finiteNormRepresentative =
        e (finiteNormClass rationalIdeleClassRepresentation H L hLH b) :=
      htransport.symm
    _ = e 0 := by
      apply congrArg e
      simpa only [b] using hincludeCanonical.symm

/-- Internal evaluation of the quotient equivalence at zero. -/
 noncomputable def
    rationalFiniteNormTransferFiniteNormRepresentativeQuotientZero_implies_targetZero
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K)
    (hincludeCanonical :
      rationalFiniteNormTransferCanonicalFiniteNormClassZero
        K H L hHK hLH c) :
    RationalFiniteNormTransferCanonicalFiniteNormRepresentativeTargetZeroData
      (hKfinite := hKfinite) (hKHfinite := hKHfinite)
      (hHLfinite := hHLfinite)
      K H L hHK hLH hLHnormal c := by
  refine ⟨?_⟩
  let hHfinite := RationalFiniteNormTransferInternal.absoluteFinite
    K H hHK (hKfinite := hKfinite) (hfinite := hKHfinite)
  let : Zero
      (rationalFiniteNormTransferQuotientTarget
        (hKfinite := hHfinite) (hfinite := hHLfinite)
        H L hLH hLHnormal) :=
    RationalFiniteNormTransferInternal.quotientTargetZero
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal
  have hquotientZero :=
    rationalFiniteNormTransferCanonicalFiniteNormClassZero_implies_finiteNormRepresentativeQuotientZero
      (hKfinite := hKfinite) (hKHfinite := hKHfinite)
      (hHLfinite := hHLfinite)
      K H L hHK hLH hLHnormal c hincludeCanonical
  let e :=
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal
  let q :=
    rationalFiniteNormTransferQuotientMap
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal
  let b :=
    fixedFieldInclusion rationalIdeleClassRepresentation K H hHK
      (rationalAbstractFixedFieldIdeleClassEquivFixed K
        (Additive.ofMul c))
  let finiteNormRepresentative :
      rationalFiniteNormTransferBaseIdeleClass
        (hKfinite := hHfinite) H :=
    Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm b)
  have htransportZero := hquotientZero.equality
  change q finiteNormRepresentative = e 0 at htransportZero
  change q finiteNormRepresentative = 0
  exact htransportZero.trans e.map_zero

/-- Internal quotient-target zero to absolute norm-membership step. -/
 noncomputable def
    rationalFiniteNormTransferFiniteNormRepresentativeTargetZero_implies_membership
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K)
    (hincludeCanonical :
      rationalFiniteNormTransferCanonicalFiniteNormClassZero
        K H L hHK hLH c) :
    RationalFiniteNormTransferCanonicalFiniteNormRepresentativeMembershipData
      (hKfinite := hKfinite) (hKHfinite := hKHfinite)
      (hHLfinite := hHLfinite)
      K H L hHK hLH hLHnormal c := by
  refine ⟨?_⟩
  let hHfinite := RationalFiniteNormTransferInternal.absoluteFinite
    K H hHK (hKfinite := hKfinite) (hfinite := hKHfinite)
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLH
  let : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional H
  let : FiniteDimensional F U :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      H L hLH
  let : IsScalarTower ℚ F U :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      H L hLH
  let : FiniteDimensional ℚ U :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      H L hLH
  let : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField H
  let : NumberField U :=
    RationalFiniteNormTransferInternal.relativeNumberField
      H L hLH
  let : IsGalois F U :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      H L hLH hLHnormal
  let b :=
    fixedFieldInclusion rationalIdeleClassRepresentation K H hHK
      (rationalAbstractFixedFieldIdeleClassEquivFixed K
        (Additive.ofMul c))
  let finiteNormRepresentative : IdeleClassGroup F :=
    Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm b)
  let q :=
    rationalFiniteNormTransferQuotientMap
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal
  let : Zero
      (rationalFiniteNormTransferQuotientTarget
        (hKfinite := hHfinite) (hfinite := hHLfinite)
        H L hLH hLHnormal) :=
    RationalFiniteNormTransferInternal.quotientTargetZero
      (hKfinite := hHfinite) (hfinite := hHLfinite)
      H L hLH hLHnormal
  have htargetZero :=
    rationalFiniteNormTransferFiniteNormRepresentativeQuotientZero_implies_targetZero
      (hKfinite := hKfinite) (hKHfinite := hKHfinite)
      (hHLfinite := hHLfinite)
      K H L hHK hLH hLHnormal c hincludeCanonical
  have htarget := htargetZero.equality
  change q finiteNormRepresentative = 0 at htarget
  change finiteNormRepresentative ∈
    (_root_.ideleClassNorm F U).range
  apply (QuotientGroup.eq_one_iff finiteNormRepresentative).1
  apply Additive.ofMul.injective
  change q finiteNormRepresentative = 0
  exact htarget

/-- Internal replacement of the absolute finite-norm representative by the
canonical ordinary extension representative. -/
 noncomputable def
    rationalFiniteNormTransferFiniteNormRepresentativeMembership_implies_canonicalAbsoluteMembership
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hHKnormal : (extensionSubgroup K H hHK).Normal)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K)
    (hincludeCanonical :
      rationalFiniteNormTransferCanonicalFiniteNormClassZero
        K H L hHK hLH c) :
    RationalFiniteNormTransferCanonicalAbsoluteNormMembershipData
      (hKfinite := hKfinite) (hKHfinite := hKHfinite)
      (hHLfinite := hHLfinite)
      K H L hHK hLH hHKnormal hLHnormal c := by
  refine ⟨?_⟩
  let hHfinite := RationalFiniteNormTransferInternal.absoluteFinite
    K H hHK (hKfinite := hKfinite) (hfinite := hKHfinite)
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLH
  let : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional H
  let : FiniteDimensional F U :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      H L hLH
  let : IsScalarTower ℚ F U :=
    RationalFiniteNormTransferInternal.relativeScalarTower
      H L hLH
  let : FiniteDimensional ℚ U :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      H L hLH
  let : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField H
  let : NumberField U :=
    RationalFiniteNormTransferInternal.relativeNumberField
      H L hLH
  let : IsGalois F U :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      H L hLH hLHnormal
  have hmembership :=
    rationalFiniteNormTransferFiniteNormRepresentativeTargetZero_implies_membership
      (hKfinite := hKfinite) (hKHfinite := hKHfinite)
      (hHLfinite := hHLfinite)
      K H L hHK hLH hLHnormal c hincludeCanonical
  have hfixedToExtension :=
    rationalFiniteNormTransferCanonicalFixedRepresentative_eq_extension
      K H hHK hHKnormal c
  change
    rationalFiniteNormTransferCanonicalFixedRepresentative K H hHK c =
      rationalFiniteNormTransferOrdinaryExtensionRepresentative
        K H hHK hHKnormal c at hfixedToExtension
  change
    rationalFiniteNormTransferOrdinaryExtensionRepresentative
        K H hHK hHKnormal c ∈
      (_root_.ideleClassNorm F U).range
  rw [← hfixedToExtension]
  exact hmembership.membership

/-- Internal transport of the canonical absolute norm membership to the
relative ordinary-extension field spine. -/
private theorem
    rationalFiniteNormTransferCanonicalAbsoluteMembership_implies_relativeMembership
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hHKnormal : (extensionSubgroup K H hHK).Normal)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K)
    (hincludeCanonical :
      rationalFiniteNormTransferCanonicalFiniteNormClassZero
        K H L hHK hLH c) :
    rationalFiniteNormTransferCanonicalOrdinaryExtensionNormMembership
      K H L hHK hLH hHKnormal hLHnormal c := by
  let hHfinite := RationalFiniteNormTransferInternal.absoluteFinite
    K H hHK (hKfinite := hKfinite) (hfinite := hKHfinite)
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hHK
  let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLH
  let : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      K H hHK
  let : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      K H hHK
  let : FiniteDimensional ℚ U :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      H L hLH
  let : NumberField U :=
    RationalFiniteNormTransferInternal.relativeNumberField
      H L hLH
  let : Algebra E U := by
    change Algebra
      (abstractFixedField ℚ (SeparableClosure ℚ) H) U
    exact U.algebra
  let : Module E U := by
    change Module
      (abstractFixedField ℚ (SeparableClosure ℚ) H) U
    exact
      (U.algebra : Algebra
        (abstractFixedField ℚ (SeparableClosure ℚ) H) U).toModule
  let : FiniteDimensional E U := by
    change FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ) H) U
    exact RationalFiniteNormTransferInternal.relativeFiniteDimensional
      H L hLH
  let : IsScalarTower ℚ E U := by
    change IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) H) U
    exact RationalFiniteNormTransferInternal.relativeScalarTower
      H L hLH
  let : IsGalois E U := by
    change IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) H) U
    exact RationalFiniteNormTransferInternal.relativeIsGalois
      H L hLH hLHnormal
  have habsoluteData :=
    rationalFiniteNormTransferFiniteNormRepresentativeMembership_implies_canonicalAbsoluteMembership
      (hKfinite := hKfinite) (hKHfinite := hKHfinite)
      (hHLfinite := hHLfinite)
      K H L hHK hLH hHKnormal hLHnormal c hincludeCanonical
  have habsolute := habsoluteData.membership
  change
    rationalFiniteNormTransferOrdinaryExtensionRepresentative
        K H hHK hHKnormal c ∈
    (_root_.ideleClassNorm E U).range at habsolute
  unfold
    rationalFiniteNormTransferCanonicalOrdinaryExtensionNormMembership
  change
    rationalFiniteNormTransferOrdinaryExtensionRepresentative
        K H hHK hHKnormal c ∈
      (_root_.ideleClassNorm E U).range
  exact habsolute

/-- A zero canonical finite-norm class forces the ordinary idele class
extended to the intermediate fixed field to lie in the relative norm range. -/
theorem
    rationalFiniteNormTransferCanonicalFiniteNormClassZero_implies_normMembership
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hHKnormal : (extensionSubgroup K H hHK).Normal)
    (hLHnormal : (extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K H hHK)]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K)
    (hincludeCanonical :
      rationalFiniteNormTransferCanonicalFiniteNormClassZero
        K H L hHK hLH c) :
    rationalFiniteNormTransferCanonicalOrdinaryExtensionNormMembership
      K H L hHK hLH hHKnormal hLHnormal c := by
  exact
    rationalFiniteNormTransferCanonicalAbsoluteMembership_implies_relativeMembership
      (hKfinite := hKfinite) (hKHfinite := hKHfinite)
      (hHLfinite := hHLfinite)
      K H L hHK hLH hHKnormal hLHnormal c hincludeCanonical

end RationalIdeleExtension

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end
