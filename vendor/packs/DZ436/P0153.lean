-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0146
public import DZ436.P0151
public import DZ436.P0083
public import DZ436.P0130
public import DZ436.P0111
public import DZ436.P0152
public import DZ436.P0101
public import DZ436.P0122
public import DZ436.P0119

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteGaloisRealizationFinitePlace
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
# Finite places in the compatible Galois realization

This module extends a chosen finite place of `L` to the common rational
separable closure and compares its decomposition data with the corresponding
places and completions in the original number-field tower.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open AlgebraicNumberTheory
open AlgebraicNumberTheory.Valuations
open IsDedekindDomain
open LocalClassFieldTheory
open RamificationTheory

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Extend a specified finite place of the compatible top number
field to the common rational separable closure.

Its restriction to `L` is definitionally the supplied exact extension,
so the resulting decomposition-group restriction lands at the
specified place rather than at an unrelated conjugate. -/
noncomputable def
    numberFieldTowerFinitePlaceExtensionToSeparableClosure
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (SeparableClosure ℚ) := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  letI : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  letI : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  letI : IsScalarTower ℚ L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopScalarTower L
  letI : Algebra.IsAlgebraic L (SeparableClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) L
  exact
    w.extendToAlgebraicallyClosed
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The compatible separable-closure extension restricts to the
specified finite-place extension on `L`. -/
@[simp]
theorem
    numberFieldTowerFinitePlaceExtensionToSeparableClosure_algebraMap
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : L) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    (numberFieldTowerFinitePlaceExtensionToSeparableClosure
      K L v w).1
        (algebraMap L (SeparableClosure ℚ) x) =
      w.1 x := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let : IsScalarTower ℚ L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopScalarTower L
  let : Algebra.IsAlgebraic L (SeparableClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) L
  exact
    AbsoluteValueExtension.extendToAlgebraicallyClosed_algebraMap
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v) w x

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Restricting the compatible separable-closure absolute value along
the chosen top-field embedding recovers the supplied exact extension. -/
theorem
    numberFieldTowerFinitePlaceExtensionToSeparableClosure_restrict
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    (numberFieldTowerFinitePlaceExtensionToSeparableClosure
        K L v w).1.comp
        (f := algebraMap L (SeparableClosure ℚ))
        (algebraMap L (SeparableClosure ℚ)).injective =
      w.1 := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  ext x
  exact
    numberFieldTowerFinitePlaceExtensionToSeparableClosure_algebraMap
      K L v w x

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteGaloisRealizationNormQuotient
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
# Norm quotients in the compatible Galois realization

This module identifies the abstract fixed fields with the embedded copies of
`K` and `L`, and transports the resulting idèle-class norm quotient and
reciprocity data to the original finite Galois extension.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open CyclicCohomology
open AlgebraicNumberTheory
open LocalClassFieldTheory
open RamificationTheory

/-- The canonical quotient group structure, fixed before forming another quotient. -/
@[instance_reducible]
 noncomputable def towerNormIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

attribute [local instance] towerNormIdeleClassCommGroup

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The fixed field of the lower subgroup is the compatible embedded
copy of `K`. -/
theorem numberFieldTowerAbstractBaseField_eq :
    abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L) =
      numberFieldTowerBaseField K L :=
  InfiniteGalois.fixedField_fixingSubgroup
    (numberFieldTowerBaseField K L)

/-- The original base field is canonically equivalent to the actual
fixed field used by the rational class formation. -/
noncomputable def numberFieldTowerAbstractBaseFieldEquiv :
    K ≃ₐ[ℚ]
      abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L) :=
  (numberFieldTowerLowerEmbedding K L).equivFieldRange.trans
    (IntermediateField.equivOfEq
      (numberFieldTowerAbstractBaseField_eq K L).symm)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- After restriction of scalars to `ℚ`, the upper relative fixed field
is the chosen embedded copy of `L`. -/
theorem numberFieldTowerAbstractTopField_restrictScalars_eq :
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).restrictScalars ℚ =
      numberFieldInRationalSeparableClosure L :=
  InfiniteGalois.fixedField_fixingSubgroup
    (numberFieldInRationalSeparableClosure L)

/-- The original top field is canonically equivalent over `ℚ` to the
actual relative fixed field used by the rational class formation. -/
noncomputable def numberFieldTowerAbstractTopFieldEquiv :
    L ≃ₐ[ℚ]
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).restrictScalars ℚ :=
  (numberFieldSeparableClosureEmbedding L).equivFieldRange.trans
    (IntermediateField.equivOfEq
      (numberFieldTowerAbstractTopField_restrictScalars_eq K L).symm)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The equivalences from the original number-field tower to its two
abstract fixed fields commute with the tower algebra maps. -/
@[simp]
theorem numberFieldTowerAbstractFieldEquiv_algebraMap
    (x : K) :
    numberFieldTowerAbstractTopFieldEquiv K L
        (algebraMap K L x) =
      algebraMap
        (abstractFixedField ℚ (SeparableClosure ℚ)
          (numberFieldTowerBaseSubgroup K L))
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
        (numberFieldTowerAbstractBaseFieldEquiv K L x) := by
  apply Subtype.ext
  calc
    (numberFieldTowerAbstractTopFieldEquiv K L
        (algebraMap K L x)).1 =
        ((numberFieldSeparableClosureEmbedding L).equivFieldRange
          (algebraMap K L x)).1 := by
      rfl
    _ =
        (algebraMap
          (numberFieldTowerBaseField K L)
          (numberFieldInRationalSeparableClosure L)
          ((numberFieldTowerLowerEmbedding K L).equivFieldRange x)).1 :=
      congrArg Subtype.val
        (numberFieldTowerFieldRangeEquiv_algebraMap K L x)
    _ =
        (algebraMap
          (abstractFixedField ℚ (SeparableClosure ℚ)
            (numberFieldTowerBaseSubgroup K L))
          (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
          (numberFieldTowerAbstractBaseFieldEquiv K L x)).1 := by
      rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The compatible lower subgroup has finite absolute index in the
rational absolute Galois group.  This opaque theorem keeps consumers
from unfolding the bundled finite-abstract-field witness. -/
theorem numberFieldTowerBaseSubgroup_absoluteQuotient_finite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          (numberFieldTowerBaseSubgroup K L)
          (le_baseField (numberFieldTowerBaseSubgroup K L))) := by
  simpa only [numberFieldTowerFiniteAbstractField] using
    (numberFieldTowerFiniteAbstractField K L).finite

/-- The absolute-index witness used by the tower realization, registered at
its precise quotient type so downstream declarations need not normalize the
bundled finite-abstract-field construction. -/
noncomputable instance
    numberFieldTowerBaseSubgroupAbsoluteQuotientFinite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          (numberFieldTowerBaseSubgroup K L)
          (le_baseField (numberFieldTowerBaseSubgroup K L))) :=
  numberFieldTowerBaseSubgroup_absoluteQuotient_finite K L

/-- The normality witness for the tower realization, registered only at the
specialized extension subgroup. -/
noncomputable instance
    numberFieldTowerExtensionSubgroupNormal :
    (extensionSubgroup
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).Normal :=
  numberFieldTowerExtensionSubgroup_normal K L

/-- The relative-index witness for the tower realization, registered only at
the specialized quotient consumed by `FiniteNormQuotient`. -/
noncomputable instance
    numberFieldTowerExtensionQuotientFinite :
    Finite
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
        extensionSubgroup
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  numberFieldTowerExtensionQuotient_finite K L

omit [FiniteDimensional K L] [IsGalois K L] in
theorem towerNormAbstractBaseNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  NumberField.of_ringEquiv K
    (abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerBaseSubgroup K L))
    (numberFieldTowerAbstractBaseFieldEquiv K L).toRingEquiv

attribute [local instance] towerNormAbstractBaseNumberField

omit [FiniteDimensional K L] [IsGalois K L] in
theorem towerNormAbstractTopNumberField :
    NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  NumberField.of_ringEquiv L
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
    (numberFieldTowerAbstractTopFieldEquiv K L).toRingEquiv

attribute [local instance] towerNormAbstractTopNumberField

/-- The fixed tower uses one canonical quotient dictionary throughout its
three comparison boundaries. -/
@[instance_reducible]
 noncomputable def towerNormAbstractNormQuotientCommGroup :
    CommGroup
      (IdeleClassGroup
          (abstractFixedField ℚ (SeparableClosure ℚ)
            (numberFieldTowerBaseSubgroup K L)) ⧸
        (_root_.ideleClassNorm
          (abstractFixedField ℚ (SeparableClosure ℚ)
            (numberFieldTowerBaseSubgroup K L))
          (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L))).range) :=
  QuotientGroup.Quotient.commGroup
    (_root_.ideleClassNorm
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L))).range

attribute [local instance] towerNormAbstractNormQuotientCommGroup

/-- The ordinary idele class group of the original base field,
transported to the fixed part of the rational absolute idele-class
representation used by abstract reciprocity. -/
noncomputable def numberFieldTowerIdeleClassEquivAmbientFixed :
    Additive (IdeleClassGroup K) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L) := by
  exact
    (MulEquiv.toAdditive
      (ideleClassCongr
        (numberFieldTowerAbstractBaseFieldEquiv K L))).trans
      (rationalAbstractFixedFieldIdeleClassEquivFixed
        (hfinite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
        (numberFieldTowerBaseSubgroup K L))

/-- The ordinary norm quotient of the two fixed fields, kept behind a
small type boundary so the two comparison steps can be elaborated in
separate declarations. -/
 noncomputable def numberFieldTowerFixedFieldNormQuotient : Type :=
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerBaseSubgroup K L)
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  Additive
    (IdeleClassGroup F ⧸
      (_root_.ideleClassNorm F E).range)

 noncomputable instance
    numberFieldTowerFixedFieldNormQuotientAddCommGroup :
    AddCommGroup (numberFieldTowerFixedFieldNormQuotient K L) := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerBaseSubgroup K L)
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  change AddCommGroup
    (Additive (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range))
  exact Additive.addCommGroup

/-- First comparison step: abstract finite norms to the ordinary norm
quotient of the realized fixed fields. -/
 noncomputable def
    numberFieldTowerFiniteNormQuotientEquivFixedFieldNormQuotient :
    FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L) ≃+
      numberFieldTowerFixedFieldNormQuotient K L := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  change
    FiniteNormQuotient rationalIdeleClassRepresentation
        H J hJH ≃+
      Additive
        (IdeleClassGroup F ⧸
          (_root_.ideleClassNorm F E).range)
  exact
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
      (hKfinite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
      (hfinite := numberFieldTowerExtensionQuotientFinite K L)
      H J hJH (numberFieldTowerExtensionSubgroupNormal K L)

/-- Second comparison step: transport the realized fixed-field norm
quotient back to the original number-field tower. -/
 noncomputable def
    numberFieldTowerFixedFieldNormQuotientEquivActualNormQuotient :
    numberFieldTowerFixedFieldNormQuotient K L ≃+
      Additive
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) H
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  change
    Additive
        (IdeleClassGroup F ⧸
          (_root_.ideleClassNorm F E).range) ≃+
      Additive
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range)
  let eBase : K ≃ₐ[ℚ] F :=
    numberFieldTowerAbstractBaseFieldEquiv K L
  let eTop : L ≃ₐ[ℚ] E :=
    numberFieldTowerAbstractTopFieldEquiv K L
  have hcompat : ∀ x : K,
      eTop (algebraMap K L x) = algebraMap F E (eBase x) :=
    numberFieldTowerAbstractFieldEquiv_algebraMap K L
  let eQuotient :
      (IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range) ≃*
        (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range) :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (K := K) (L := L) (K' := F) (L' := E) eBase eTop hcompat
  exact MulEquiv.toAdditive eQuotient.symm

/-- The abstract finite norm quotient attached to the compatible
fixed-field realization of `L / K` is the ordinary idele-class norm
quotient of the original extension. -/
noncomputable def
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient :
    FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L) ≃+
      Additive
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) := by
  exact
    (numberFieldTowerFiniteNormQuotientEquivFixedFieldNormQuotient K L).trans
      (numberFieldTowerFixedFieldNormQuotientEquivActualNormQuotient K L)

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteGaloisRealization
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
# Reciprocity for a realized finite Galois number-field tower

This module equips the compatible fixed-field realization of `L / K` with the
finite-dimensional and number-field instances needed by global class formation,
then transports abstract reciprocity back to the original tower.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open AlgebraicNumberTheory
open LocalClassFieldTheory
open RamificationTheory

/-- Fix the canonical class-group structure before forming norm quotients. -/
@[instance_reducible]
 noncomputable def realizedTowerIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

attribute [local instance] realizedTowerIdeleClassCommGroup

 theorem realizedTowerIdeleClassIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] realizedTowerIdeleClassIsMulCommutative

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerAbstractBaseFiniteDimensional :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)

private theorem numberFieldTowerAbstractRelativeFiniteDimensional :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (numberFieldTowerTopSubgroup L)
    (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
    (numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
    (numberFieldTowerExtensionQuotientFinite K L)

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem numberFieldTowerAbstractScalarTower :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem numberFieldTowerAbstractTopFiniteDimensional :
    FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) := by
  let := numberFieldTowerAbstractBaseFiniteDimensional K L
  let := numberFieldTowerAbstractRelativeFiniteDimensional K L
  let := numberFieldTowerAbstractScalarTower K L
  exact FiniteDimensional.trans ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerBaseSubgroup K L))
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L))

omit [FiniteDimensional K L] [IsGalois K L] in
 theorem numberFieldTowerAbstractBaseNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L)) := by
  let := numberFieldTowerAbstractBaseFiniteDimensional K L
  exact NumberField.of_module_finite ℚ _

 theorem numberFieldTowerAbstractTopNumberField :
    NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) := by
  let := numberFieldTowerAbstractTopFiniteDimensional K L
  exact NumberField.of_module_finite ℚ _

private theorem numberFieldTowerRestrictedTopFiniteDimensional :
    FiniteDimensional ℚ
      ((abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).restrictScalars ℚ) := by
  let := numberFieldTowerAbstractTopFiniteDimensional K L
  change FiniteDimensional ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup L))
  change FiniteDimensional ℚ
    (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
  exact numberFieldTowerAbstractTopFiniteDimensional K L

private theorem numberFieldTowerRestrictedTopNumberField :
    NumberField
      ((abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).restrictScalars ℚ) := by
  let := numberFieldTowerRestrictedTopFiniteDimensional K L
  exact NumberField.of_module_finite ℚ _

@[reducible]  noncomputable def numberFieldTowerRestrictedTopAlgebra :
    Algebra
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))
      ((abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).restrictScalars ℚ) :=
  (IntermediateField.inclusion
    (abstractFixedField_le ℚ (SeparableClosure ℚ)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L))).toRingHom.toAlgebra

private theorem numberFieldTowerAbstractRelativeIsGalois :
    IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerBaseSubgroup K L))
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (numberFieldTowerTopSubgroup L)
    (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
    (numberFieldTowerExtensionSubgroupNormal K L)

private theorem ordinaryIdeleClassNormQuotientCongrOfAlgEquiv_symm_mk
    {K₀ L₀ K₁ L₁ : Type}
    [Field K₀] [NumberField K₀]
    [Field L₀] [NumberField L₀] [Algebra K₀ L₀]
    [Field K₁] [NumberField K₁]
    [Field L₁] [NumberField L₁] [Algebra K₁ L₁]
    (eK : K₀ ≃ₐ[ℚ] K₁)
    (eL : L₀ ≃ₐ[ℚ] L₁)
    (h : ∀ x : K₀,
      eL (algebraMap K₀ L₀ x) =
        algebraMap K₁ L₁ (eK x))
    (c : IdeleClassGroup K₁) :
    (ordinaryIdeleClassNormQuotientCongrOfAlgEquiv eK eL h).symm
        (QuotientGroup.mk'
          (_root_.ideleClassNorm K₁ L₁).range c) =
      QuotientGroup.mk'
        (_root_.ideleClassNorm K₀ L₀).range
        ((ideleClassCongr eK).symm c) := by
  let e := ordinaryIdeleClassNormQuotientCongrOfAlgEquiv eK eL h
  apply e.injective
  rw [e.apply_symm_apply,
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv_mk,
    MulEquiv.apply_symm_apply]

 noncomputable def numberFieldTowerFiniteNormClassPublicValue
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    Additive
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient K L
    (finiteNormClass rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L) a)

 noncomputable def numberFieldTowerFiniteNormClassExpectedValue
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    Additive
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  Additive.ofMul
    (QuotientGroup.mk'
      (_root_.ideleClassNorm K L).range
      (Additive.toMul
        ((numberFieldTowerIdeleClassEquivAmbientFixed K L).symm a)))

 noncomputable def numberFieldTowerFiniteNormClassDirectComparisonValue
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    Additive
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let hnormal := numberFieldTowerExtensionSubgroupNormal K L
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  letI : NumberField F := numberFieldTowerAbstractBaseNumberField K L
  letI : NumberField E := numberFieldTowerAbstractTopNumberField K L
  let eBase : K ≃ₐ[ℚ] F := numberFieldTowerAbstractBaseFieldEquiv K L
  let eTop : L ≃ₐ[ℚ] E := numberFieldTowerAbstractTopFieldEquiv K L
  have hcompat : ∀ x : K,
      eTop (algebraMap K L x) = algebraMap F E (eBase x) :=
    numberFieldTowerAbstractFieldEquiv_algebraMap K L
  let actualFieldEquiv :
      (IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range) ≃*
        (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range) :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (K := K) (L := L) (K' := F) (L' := E) eBase eTop hcompat
  exact
    MulEquiv.toAdditive
      actualFieldEquiv.symm
      (rationalFiniteNormQuotientEquivIdeleClassNormQuotient
        (hKfinite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
        (hfinite := numberFieldTowerExtensionQuotientFinite K L)
        H J hJH hnormal
        (finiteNormClass rationalIdeleClassRepresentation H J hJH a))

private theorem numberFieldTowerFiniteNormClassPublicValue_eq_directComparison
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    numberFieldTowerFiniteNormClassPublicValue K L a =
      numberFieldTowerFiniteNormClassDirectComparisonValue K L a := by
  unfold numberFieldTowerFiniteNormClassPublicValue
  unfold numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
  unfold numberFieldTowerFiniteNormClassDirectComparisonValue
  rfl

 noncomputable def numberFieldTowerActualNormClassRepresentativeValue
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    Additive
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  letI : NumberField F := numberFieldTowerAbstractBaseNumberField K L
  letI : NumberField E := numberFieldTowerAbstractTopNumberField K L
  let eBase : K ≃ₐ[ℚ] F := numberFieldTowerAbstractBaseFieldEquiv K L
  let eTop : L ≃ₐ[ℚ] E := numberFieldTowerAbstractTopFieldEquiv K L
  have hcompat : ∀ x : K,
      eTop (algebraMap K L x) = algebraMap F E (eBase x) :=
    numberFieldTowerAbstractFieldEquiv_algebraMap K L
  let actualFieldEquiv :
      (IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range) ≃*
        (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range) :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (K := K) (L := L) (K' := F) (L' := E) eBase eTop hcompat
  exact
    Additive.ofMul
      (actualFieldEquiv.symm
          (QuotientGroup.mk'
            (_root_.ideleClassNorm F E).range
            (Additive.toMul
              ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm a))))

private theorem numberFieldTowerFiniteNormClassDirectComparison_eq_actualValue
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    numberFieldTowerFiniteNormClassDirectComparisonValue K L a =
      numberFieldTowerActualNormClassRepresentativeValue K L a := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let hnormal := numberFieldTowerExtensionSubgroupNormal K L
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  let : NumberField F := numberFieldTowerAbstractBaseNumberField K L
  let : NumberField E := numberFieldTowerAbstractTopNumberField K L
  let eBase : K ≃ₐ[ℚ] F := numberFieldTowerAbstractBaseFieldEquiv K L
  let eTop : L ≃ₐ[ℚ] E := numberFieldTowerAbstractTopFieldEquiv K L
  have hcompat : ∀ x : K,
      eTop (algebraMap K L x) = algebraMap F E (eBase x) :=
    numberFieldTowerAbstractFieldEquiv_algebraMap K L
  let actualFieldEquiv :
      (IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range) ≃*
        (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range) :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (K := K) (L := L) (K' := F) (L' := E) eBase eTop hcompat
  let q : FiniteNormQuotient rationalIdeleClassRepresentation H J hJH ≃+
      Additive (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range) :=
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
      (hKfinite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
      (hfinite := numberFieldTowerExtensionQuotientFinite K L)
      H J hJH hnormal
  let c : Additive (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range) :=
    Additive.ofMul
      (QuotientGroup.mk' (_root_.ideleClassNorm F E).range
        (Additive.toMul
          ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm a)))
  have hfixed :
      q (finiteNormClass rationalIdeleClassRepresentation H J hJH a) = c :=
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
      (hKfinite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L)
      (hfinite := numberFieldTowerExtensionQuotientFinite K L)
      H J hJH hnormal a
  change
    (MulEquiv.toAdditive actualFieldEquiv.symm)
        (q (finiteNormClass rationalIdeleClassRepresentation H J hJH a)) =
      (MulEquiv.toAdditive actualFieldEquiv.symm) c
  exact congrArg
    (fun x : Additive (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range) =>
      (MulEquiv.toAdditive actualFieldEquiv.symm) x) hfixed

private theorem numberFieldTowerActualNormClassRepresentativeValue_eq_expected
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    numberFieldTowerActualNormClassRepresentativeValue K L a =
      numberFieldTowerFiniteNormClassExpectedValue K L a := by
  let H := numberFieldTowerBaseSubgroup K L
  let J := numberFieldTowerTopSubgroup L
  let hJH : J.toSubgroup ≤ H.toSubgroup :=
    numberFieldTowerTopSubgroup_le_baseSubgroup K L
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hJH
  let : NumberField F := numberFieldTowerAbstractBaseNumberField K L
  let : NumberField E := numberFieldTowerAbstractTopNumberField K L
  let eBase : K ≃ₐ[ℚ] F := numberFieldTowerAbstractBaseFieldEquiv K L
  let eTop : L ≃ₐ[ℚ] E := numberFieldTowerAbstractTopFieldEquiv K L
  have hcompat : ∀ x : K,
      eTop (algebraMap K L x) = algebraMap F E (eBase x) :=
    numberFieldTowerAbstractFieldEquiv_algebraMap K L
  let actualFieldEquiv :
      (IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range) ≃*
        (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range) :=
    ordinaryIdeleClassNormQuotientCongrOfAlgEquiv
      (K := K) (L := L) (K' := F) (L' := E) eBase eTop hcompat
  let c : IdeleClassGroup F :=
    Additive.toMul
      ((rationalAbstractFixedFieldIdeleClassEquivFixed H).symm a)
  change
    Additive.ofMul
        (actualFieldEquiv.symm
          (QuotientGroup.mk'
            (_root_.ideleClassNorm F E).range c)) =
      Additive.ofMul
        (QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range
          ((ideleClassCongr
            (numberFieldTowerAbstractBaseFieldEquiv K L)).symm c))
  exact
    congrArg Additive.ofMul
      (ordinaryIdeleClassNormQuotientCongrOfAlgEquiv_symm_mk
        (K₀ := K) (L₀ := L) (K₁ := F) (L₁ := E) eBase eTop hcompat c)

/-- On a finite norm-class representative, the comparison with the
original number-field tower is the ordinary class map applied after
transporting the fixed-field idele class back to `K`. -/
@[simp]
theorem
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)) :
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient K L
        (finiteNormClass rationalIdeleClassRepresentation
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L) a) =
      Additive.ofMul
        (QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range
          (Additive.toMul
            ((numberFieldTowerIdeleClassEquivAmbientFixed K L).symm
              a))) := by
  change
    numberFieldTowerFiniteNormClassPublicValue K L a =
      numberFieldTowerFiniteNormClassExpectedValue K L a
  exact
    (numberFieldTowerFiniteNormClassPublicValue_eq_directComparison K L a).trans
      ((numberFieldTowerFiniteNormClassDirectComparison_eq_actualValue
        K L a).trans
        (numberFieldTowerActualNormClassRepresentativeValue_eq_expected
          K L a))

/-- On an idele class of the original base field, the fixed-part
realization followed by the abstract finite norm-class map is exactly
the genuine quotient class modulo the ordinary idele-class norm. -/
@[simp]
theorem
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
    (c : IdeleClassGroup K) :
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient K L
        (finiteNormClass rationalIdeleClassRepresentation
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
          (numberFieldTowerIdeleClassEquivAmbientFixed K L
            (Additive.ofMul c))) =
      Additive.ofMul
        (QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range c) := by
  simpa only [
    AddEquiv.symm_apply_apply, toMul_ofMul] using
    (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
      K L
      (numberFieldTowerIdeleClassEquivAmbientFixed K L
        (Additive.ofMul c)))

/-- Under the compatible rational-separable-closure realization of a
finite Galois number-field extension, the abstract finite norm subgroup
is exactly the ordinary idele-class norm subgroup of the original
extension. -/
theorem
    map_numberFieldTowerFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange :
    letI := (numberFieldTowerFiniteAbstractField K L).finite
    letI := numberFieldTowerExtensionSubgroup_normal K L
    letI := numberFieldTowerExtensionQuotient_finite K L
    (finiteNormSubgroup rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).map
        (numberFieldTowerIdeleClassEquivAmbientFixed
          K L).symm.toAddMonoidHom =
      (_root_.ideleClassNorm K L).range.toAddSubgroup := by
  let E :=
    numberFieldTowerIdeleClassEquivAmbientFixed K L
  let Q :=
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
      K L
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩
    have haZero :
        finiteNormClass rationalIdeleClassRepresentation
            (numberFieldTowerBaseSubgroup K L)
            (numberFieldTowerTopSubgroup L)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L) a =
          0 :=
      (finiteNormClass_eq_zero_iff
        rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L) a).2 ha
    have hclass :=
      numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
        K L (Additive.toMul (E.symm a))
    have hmk :
        QuotientGroup.mk'
            (_root_.ideleClassNorm K L).range
            (Additive.toMul (E.symm a)) =
          1 := by
      have hzero :
          (0 : Additive
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range)) =
            Additive.ofMul
              (QuotientGroup.mk'
                (_root_.ideleClassNorm K L).range
                (Additive.toMul (E.symm a))) := by
        simpa only [E, ofMul_toMul,
          AddEquiv.apply_symm_apply, haZero, map_zero] using hclass
      exact congrArg Additive.toMul hzero.symm
    exact
      (QuotientGroup.eq_one_iff
        (Additive.toMul (E.symm a))).1 hmk
  · intro hc
    refine ⟨E c, ?_, E.symm_apply_apply c⟩
    apply
      (finiteNormClass_eq_zero_iff
        rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
        (E c)).1
    apply Q.injective
    have hmk :
        QuotientGroup.mk'
            (_root_.ideleClassNorm K L).range
            (Additive.toMul c) =
          1 :=
      (QuotientGroup.eq_one_iff
        (Additive.toMul c)).2 hc
    have hclass :=
      numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
        K L (Additive.toMul c)
    simpa only [E, ofMul_toMul,
      hmk, ofMul_one, map_zero] using hclass

/-- If an ordinary subgroup contains the norm subgroup of a finite Galois
number-field extension, then its transport to the compatible rational
absolute fixed part is open for the genuine norm topology. -/
theorem numberFieldTowerTransport_isNormOpen_of_normRange_le
    (H : Subgroup (IdeleClassGroup K))
    (hLH : (_root_.ideleClassNorm K L).range ≤ H) :
    letI := (numberFieldTowerFiniteAbstractField K L).finite
    IsNormOpen rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      ((H.toAddSubgroup).map
        (numberFieldTowerIdeleClassEquivAmbientFixed
          K L).toAddMonoidHom :
        AddSubgroup
          (KummerTheory.ambientFixedAddSubgroup
            rationalIdeleClassRepresentation
            (numberFieldTowerBaseSubgroup K L))) := by
  let E :=
    numberFieldTowerIdeleClassEquivAmbientFixed K L
  rw [normTopology_addSubgroup_isOpen_iff]
  refine
    ⟨numberFieldTowerFiniteGaloisSubextension K L, ?_⟩
  intro a ha
  have hback :
      E.symm a ∈
        (finiteNormSubgroup rationalIdeleClassRepresentation
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).map
            E.symm.toAddMonoidHom :=
    ⟨a, ha, rfl⟩
  have hnorm :
      Additive.toMul (E.symm a) ∈
        (_root_.ideleClassNorm K L).range := by
    rw [
      map_numberFieldTowerFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange
        K L] at hback
    exact hback
  exact
    ⟨E.symm a, hLH hnorm, E.apply_symm_apply a⟩

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.OnePlaceNormKernel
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
# The one-place norm kernel

At the source level, the key calculation is that an idele supported at one
finite place is a global relative-idele norm exactly when its local component
is a norm from the corresponding local tensor algebra.  The determinant-norm
comparison then identifies this image with the norm group of any chosen
completion above the place.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The image of the global norm on relative ideles. -/
def ideleNormSubgroup :
    Subgroup (IdeleGroup K) :=
  (RelativeIdeleGroup.norm K L).range

/-- The raw idele norm quotient.  Passing further to principal-idèle
classes gives the class quotient used in the global reciprocity theorem. -/
abbrev IdeleNormQuotient :=
  IdeleGroup K ⧸ ideleNormSubgroup (K := K) (L := L)

/-- The projection to the raw global norm quotient. -/
def ideleNormClass :
    IdeleGroup K →* IdeleNormQuotient (K := K) (L := L) :=
  QuotientGroup.mk' (ideleNormSubgroup (K := K) (L := L))

omit [NumberField L] [IsGalois K L] in
/-- A relative idele supported at an archimedean place has norm equal
to the one-place idele of its local determinant norm. -/
theorem norm_relativeInfinitePlaceIdele
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ) :
    RelativeIdeleGroup.norm K L
        (relativeInfinitePlaceIdele
          (K := K) (L := L) v z) =
      infinitePlaceIdele v
        (infiniteTensorDetNorm
          (K := K) (L := L) v z) := by
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      IdeleGroup.infiniteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeInfinitePlaceIdele
              (K := K) (L := L) v z)) =
        IdeleGroup.infiniteComponent w
          (infinitePlaceIdele v
            (infiniteTensorDetNorm
              (K := K) (L := L) v z))
    by_cases hw : w = v
    · subst w
      rw [RelativeIdeleGroup.infiniteComponent_norm,
        relativeInfinitePlaceIdele_infiniteComponent_same,
        infinitePlaceIdele_infiniteComponent_same]
      rfl
    · rw [RelativeIdeleGroup.infiniteComponent_norm,
        relativeInfinitePlaceIdele_infiniteComponent_of_ne
          v w z hw,
        map_one,
        infinitePlaceIdele_infiniteComponent_of_ne
          v w
          (infiniteTensorDetNorm
            (K := K) (L := L) v z) hw]
  · apply RestrictedProduct.ext
    intro w
    change
      IdeleGroup.finiteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeInfinitePlaceIdele
              (K := K) (L := L) v z)) =
        IdeleGroup.finiteComponent w
          (infinitePlaceIdele v
            (infiniteTensorDetNorm
              (K := K) (L := L) v z))
    rw [RelativeIdeleGroup.finiteComponent_norm,
      relativeInfinitePlaceIdele_finiteComponent,
      map_one,
      infinitePlaceIdele_finiteComponent]

omit [NumberField L] [IsGalois K L] in
/-- Exact archimedean one-place intersection before quotienting by
principal ideles:

`N(I_L) ∩ K_vˣ = N((K_v ⊗_K L)ˣ)`.
-/
theorem infinitePlaceIdele_mem_ideleNormSubgroup_iff
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    infinitePlaceIdele v x ∈
        ideleNormSubgroup (K := K) (L := L) ↔
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  constructor
  · rintro ⟨a, ha⟩
    refine
      ⟨RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) v a, ?_⟩
    have hcomponent :=
      congrArg (IdeleGroup.infiniteComponent v) ha
    rw [RelativeIdeleGroup.infiniteComponent_norm,
      infinitePlaceIdele_infiniteComponent_same] at hcomponent
    exact hcomponent
  · rintro ⟨z, rfl⟩
    exact
      ⟨relativeInfinitePlaceIdele
          (K := K) (L := L) v z,
        norm_relativeInfinitePlaceIdele
          (K := K) (L := L) v z⟩

omit [NumberField L] [IsGalois K L] in
/-- Kernel-exact form of the archimedean one-place norm statement. -/
theorem ideleNormClass_comp_infinitePlaceIdele_ker
    (v : InfinitePlace K) :
    ((ideleNormClass (K := K) (L := L)).comp
        (infinitePlaceIdele v)).ker =
      infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  ext x
  change
    QuotientGroup.mk'
        (ideleNormSubgroup (K := K) (L := L))
        (infinitePlaceIdele v x) = 1 ↔
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v
  exact
    (QuotientGroup.eq_one_iff
      (infinitePlaceIdele v x)).trans
      (infinitePlaceIdele_mem_ideleNormSubgroup_iff
        (K := K) (L := L) v x)

omit [NumberField L] [IsGalois K L] in
/-- A relative idele supported at `v` has norm equal to the one-place
idele of its local determinant norm. -/
theorem norm_relativeFinitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    RelativeIdeleGroup.norm K L
        (relativeFinitePlaceIdele (K := K) (L := L) v z) =
      finitePlaceIdele v
        (localTensorNorm (K := K) (L := L) v z) := by
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      IdeleGroup.infiniteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeFinitePlaceIdele
              (K := K) (L := L) v z)) =
        IdeleGroup.infiniteComponent w
          (finitePlaceIdele v
            (localTensorNorm (K := K) (L := L) v z))
    rw [RelativeIdeleGroup.infiniteComponent_norm,
      relativeFinitePlaceIdele_infiniteComponent,
      map_one, finitePlaceIdele_infiniteComponent]
  · apply RestrictedProduct.ext
    intro w
    change
      IdeleGroup.finiteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeFinitePlaceIdele
              (K := K) (L := L) v z)) =
        IdeleGroup.finiteComponent w
          (finitePlaceIdele v
            (localTensorNorm (K := K) (L := L) v z))
    by_cases hw : w = v
    · subst w
      rw [RelativeIdeleGroup.finiteComponent_norm,
        relativeFinitePlaceIdele_finiteComponent_same,
        finitePlaceIdele_finiteComponent_same]
    · rw [RelativeIdeleGroup.finiteComponent_norm,
        relativeFinitePlaceIdele_finiteComponent_of_ne v w z hw,
        map_one,
        finitePlaceIdele_finiteComponent_of_ne v w
          (localTensorNorm (K := K) (L := L) v z) hw]

omit [NumberField L] [IsGalois K L] in
/-- Exact one-place intersection before quotienting by principal ideles:

`N(I_L) ∩ K_vˣ = N((K_v ⊗_K L)ˣ)`.
-/
theorem finitePlaceIdele_mem_ideleNormSubgroup_iff
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    finitePlaceIdele v x ∈
        ideleNormSubgroup (K := K) (L := L) ↔
      x ∈ (localTensorNorm (K := K) (L := L) v).range := by
  constructor
  · rintro ⟨a, ha⟩
    refine
      ⟨RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) v a, ?_⟩
    have hcomponent :=
      congrArg (IdeleGroup.finiteComponent v) ha
    rw [RelativeIdeleGroup.finiteComponent_norm,
      finitePlaceIdele_finiteComponent_same] at hcomponent
    exact hcomponent
  · rintro ⟨z, rfl⟩
    exact
      ⟨relativeFinitePlaceIdele
          (K := K) (L := L) v z,
        norm_relativeFinitePlaceIdele
          (K := K) (L := L) v z⟩

omit [NumberField L] in
/-- The finite-place tensor form with the actual chosen completion
norm group. -/
theorem finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    finitePlaceIdele v x ∈
        ideleNormSubgroup (K := K) (L := L) ↔
      x ∈ chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  rw [finitePlaceIdele_mem_ideleNormSubgroup_iff
    (K := K) (L := L)]
  exact SetLike.ext_iff.mp
    (finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
      (K := K) (L := L) v) x

/-- A chosen local norm at one finite place gives an actual global
idele-class norm.  The witness is the relative idele supported at that
place, transported to an ordinary idele of the extension field. -/
theorem finitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_chosenLocalNorm
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (hx :
      x ∈ chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v) :
    IdeleGroup.finitePlaceIdeleClass v x ∈
      (_root_.ideleClassNorm K L).range := by
  have hnorm :
      IdeleGroup.finitePlaceIdele v x ∈
        ideleNormSubgroup (K := K) (L := L) :=
    (finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
      (K := K) (L := L) v x).2 hx
  obtain ⟨z, hz⟩ := hnorm
  refine
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (_root_.relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z), ?_⟩
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.norm K L
          (_root_.relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) z)) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.finitePlaceIdele v x)
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, hz]

omit [NumberField L] in
/-- Kernel-exact form of the one-place norm statement. -/
theorem ideleNormClass_comp_finitePlaceIdele_ker
    (v : HeightOneSpectrum (𝓞 K)) :
    ((ideleNormClass (K := K) (L := L)).comp
        (finitePlaceIdele v)).ker =
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  ext x
  change
    ideleNormClass (K := K) (L := L)
        (finitePlaceIdele v x) = 1 ↔
      x ∈ chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v
  change
    QuotientGroup.mk'
        (ideleNormSubgroup (K := K) (L := L))
        (finitePlaceIdele v x) = 1 ↔
      x ∈ chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v
  constructor
  · intro hx
    have hmem :
        finitePlaceIdele v x ∈
          ideleNormSubgroup (K := K) (L := L) :=
      (QuotientGroup.eq_one_iff
        (N := ideleNormSubgroup (K := K) (L := L))
        (x := finitePlaceIdele v x)).mp hx
    exact
      (finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
        (K := K) (L := L) v x).mp hmem
  · intro hx
    apply
      (QuotientGroup.eq_one_iff
        (N := ideleNormSubgroup (K := K) (L := L))
        (x := finitePlaceIdele v x)).mpr
    exact
      (finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
        (K := K) (L := L) v x).mpr hx

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorSupport
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Support of the narrow finite conductor

There are two source statements in the ramification criterion:

* a prime belongs to the support of the narrow finite conductor exactly
  when its one-place finite local conductor exponent is nonzero;
* a finite abelian local extension is ramified exactly when its concrete
  local conductor exponent is nonzero.

The local conductor criterion itself is public in
`LocalClassFieldTheory.Finite.UnramifiedConductor`.  The global
reciprocity identity `N(C_L) ∩ K_vˣ = N(L_vˣ)` identifies the two
exponents for a global extension, yielding the global conductor-support
corollary.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

namespace ConductorialSubgroup

/-- A finite prime divides the narrow finite conductor exactly when its
finite local conductor exponent is nonzero. -/
theorem mem_narrowFiniteConductor_support_iff_narrowFiniteLocalConductorExponent_ne_zero
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ H.narrowFiniteConductor.support ↔
      H.narrowFiniteLocalConductorExponent v ≠ 0 := by
  rw [Finsupp.mem_support_iff,
    H.narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent v]

/-- A finite prime divides the narrow finite conductor exactly when its full
integral-unit class subgroup is not contained in the defining subgroup. -/
theorem
    mem_narrowFiniteConductor_support_iff_not_localHigherUnitClassSubgroup_zero_le
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ H.narrowFiniteConductor.support ↔
      ¬ RayClass.localHigherUnitClassSubgroup v 0 ≤ H.1 := by
  rw [H.mem_narrowFiniteConductor_support_iff_narrowFiniteLocalConductorExponent_ne_zero
      v,
    ne_eq,
    H.narrowFiniteLocalConductorExponent_eq_zero_iff v]

end ConductorialSubgroup

/-- At an unramified chosen completion, the zeroth local higher-unit
class subgroup consists of global idele-class norms. -/
theorem localHigherUnitClassSubgroup_zero_le_ideleClassNorm_range_of_chosenUnramified
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    RayClass.localHigherUnitClassSubgroup v 0 ≤
      (_root_.ideleClassNorm K L).range := by
  rintro _ ⟨x, hx, rfl⟩
  apply
    Reciprocity.finitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_chosenLocalNorm
      (K := K) (L := L) v x
  apply
    _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v hunram
  rw [← RayClass.localHigherUnitGroup_zero]
  exact hx

/-- Algebraic unramifiedness at a finite prime forces the zeroth local
higher-unit class subgroup into the global norm subgroup. -/
theorem localHigherUnitClassSubgroup_zero_le_ideleClassNorm_range_of_isUnramifiedAt
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (_root_.finitePlaceExtensionCentre
          (K := K) (L := L) v
          (_root_.chosenFinitePlaceExtension (L := L) v)).asIdeal) :
    RayClass.localHigherUnitClassSubgroup v 0 ≤
      (_root_.ideleClassNorm K L).range :=
  localHigherUnitClassSubgroup_zero_le_ideleClassNorm_range_of_chosenUnramified
    (K := K) (L := L) v
    (_root_.chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := L) v hunram)

/-- Complete splitting at a finite prime puts the whole one-place idele
class image inside the global norm subgroup. -/
theorem finitePlaceIdeleClass_range_le_ideleClassNorm_range_of_splitsCompletely
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    (IdeleGroup.finitePlaceIdeleClass v).range ≤
      (_root_.ideleClassNorm K L).range := by
  rintro _ ⟨x, rfl⟩
  apply
    Reciprocity.finitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_chosenLocalNorm
      (K := K) (L := L) v x
  rw [
    _root_.chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
      (K := K) (L := L) v hsplit]
  exact Subgroup.mem_top x

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.NormConductor
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Narrow finite conductors of actual idele-class norm subgroups

For a finite Galois extension of number fields, the image of the
idele-class norm contains an explicitly constructed ray congruence
subgroup.  At a ramified finite place we choose a sufficiently deep
higher-unit group inside the open local norm subgroup.  Outside the
finite ramification set, the full local unit group already consists of
norms.  The archimedean positive subgroup is always contained in the
corresponding tensor-norm image.

This produces a defining modulus directly from the actual extension.  In
particular, the idele-class norm range is open, closed, and of finite
index.  Its narrow finite conductor can only be supported at ramified
finite places.  The full conductor, including an archimedean component,
is deliberately not defined here.
-/

open scoped NumberField Classical IsMulCommutative

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain Topology

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Fix the canonical commutative idèle-class structure used by the norm
quotients in this module. -/
local instance normConductorIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

omit [NumberField L] in
/-- Every chosen finite-place norm subgroup contains a local
higher-unit group.  This is the local source used to construct an
actual defining modulus. -/
theorem exists_localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ n : ℕ,
      RayClass.localHigherUnitGroup v n ≤
        _root_.chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
  have hnormOne :
      (1 : (v.adicCompletion K)ˣ) ∈
        _root_.chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v :=
    (_root_.chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v).one_mem
  have hnormNhds :
      (_root_.chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v :
        Set (v.adicCompletion K)ˣ) ∈
        𝓝 (1 : (v.adicCompletion K)ˣ) :=
    (_root_.chosenFinitePlaceLocalNormSubgroup_isOpen
      (K := K) (L := L) v).mem_nhds hnormOne
  obtain ⟨n, hn⟩ :=
    RayClass.exists_localHigherUnitGroup_subset v hnormNhds
  exact ⟨n, fun _ hx => hn hx⟩

/-- The least higher-unit exponent whose group lies in the chosen
finite-place norm subgroup. -/
noncomputable def ideleClassNormLocalHigherUnitExponent
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.find
    (exists_localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)

omit [NumberField L] in
/-- The local higher-unit group at the selected exponent lies in the
chosen local norm subgroup. -/
theorem ideleClassNormLocalHigherUnitExponent_spec
    (v : HeightOneSpectrum (𝓞 K)) :
    RayClass.localHigherUnitGroup v
        (ideleClassNormLocalHigherUnitExponent
          (K := K) (L := L) v) ≤
      _root_.chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v :=
  Nat.find_spec
    (exists_localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)

omit [NumberField L] in
/-- The selected local higher-unit exponent is minimal among all
exponents whose higher-unit group lies in the chosen local norm
subgroup. -/
theorem ideleClassNormLocalHigherUnitExponent_min
    (v : HeightOneSpectrum (𝓞 K))
    {n : ℕ}
    (hn :
      RayClass.localHigherUnitGroup v n ≤
        _root_.chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v ≤ n :=
  Nat.find_min'
    (exists_localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)
    hn

omit [NumberField L] in
/-- The selected local exponent is zero exactly when every integral unit
of the finite-place completion is a norm from the chosen localized
extension. -/
theorem ideleClassNormLocalHigherUnitExponent_eq_zero_iff
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v = 0 ↔
      (v.adicCompletionIntegers K).units ≤
        _root_.chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
  constructor
  · intro hzero
    simpa only [hzero, RayClass.localHigherUnitGroup_zero] using
      ideleClassNormLocalHigherUnitExponent_spec
        (K := K) (L := L) v
  · intro hunits
    apply Nat.eq_zero_of_le_zero
    apply
      ideleClassNormLocalHigherUnitExponent_min
        (K := K) (L := L) v
    simpa only [RayClass.localHigherUnitGroup_zero] using hunits

omit [NumberField L] in
/-- At an unramified chosen completion, the selected local exponent is
zero because the whole local integral-unit group consists of norms. -/
theorem ideleClassNormLocalHigherUnitExponent_eq_zero_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
    (exists_localHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)
  rw [RayClass.localHigherUnitGroup_zero]
  exact
    _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v hunram

/-- Outside the finite set of ramified base places, the selected local
higher-unit exponent is zero. -/
theorem ideleClassNormLocalHigherUnitExponent_eq_zero_of_not_mem_ramified
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉ _root_.ramifiedBaseFinitePlaces
        (K := K) (L := L)) :
    ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v = 0 := by
  apply
    ideleClassNormLocalHigherUnitExponent_eq_zero_of_chosenUnramified
      (K := K) (L := L) v
  apply
    _root_.chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := L) v
  by_contra hram
  apply hv
  rw [_root_.mem_ramifiedBaseFinitePlaces_iff]
  exact
    ⟨_root_.finitePlaceExtensionCentre
        (K := K) (L := L) v
        (_root_.chosenFinitePlaceExtension (L := L) v),
      _root_.finitePlaceExtensionCentre_liesOver
        (K := K) (L := L) v
        (_root_.chosenFinitePlaceExtension (L := L) v),
      hram⟩

/-- A finite modulus built from the actual local norm subgroups.  Its
support is contained in the finite set of ramified base places. -/
noncomputable def ideleClassNormDefiningModulus :
    RayClass.FiniteModulus K :=
  Finsupp.onFinset
    (_root_.ramifiedBaseFinitePlaces (K := K) (L := L))
    (ideleClassNormLocalHigherUnitExponent (K := K) (L := L))
    (by
      intro v hv
      by_contra hvRamified
      exact
        hv
          (ideleClassNormLocalHigherUnitExponent_eq_zero_of_not_mem_ramified
            (K := K) (L := L) v hvRamified))

/-- Evaluation of the actual norm defining modulus is the selected local
higher-unit exponent. -/
@[simp]
theorem ideleClassNormDefiningModulus_apply
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormDefiningModulus (K := K) (L := L) v =
      ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v :=
  Finsupp.onFinset_apply

/-- The local higher-unit group prescribed by the actual norm defining
modulus lies in the chosen local norm subgroup at every finite place. -/
theorem ideleClassNormDefiningModulus_local_spec
    (v : HeightOneSpectrum (𝓞 K)) :
    RayClass.localHigherUnitGroup v
        (ideleClassNormDefiningModulus (K := K) (L := L) v) ≤
      _root_.chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  rw [ideleClassNormDefiningModulus_apply]
  exact
    ideleClassNormLocalHigherUnitExponent_spec
      (K := K) (L := L) v

/-- The norm defining modulus is pointwise minimal among all moduli whose
prescribed local higher-unit groups consist of chosen local norms. -/
theorem ideleClassNormDefiningModulus_le_of_localHigherUnitGroup_le
    (m : RayClass.FiniteModulus K)
    (hm :
      ∀ v : HeightOneSpectrum (𝓞 K),
        RayClass.localHigherUnitGroup v (m v) ≤
          _root_.chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v) :
    ideleClassNormDefiningModulus (K := K) (L := L) ≤ m := by
  intro v
  rw [ideleClassNormDefiningModulus_apply]
  exact
    ideleClassNormLocalHigherUnitExponent_min
      (K := K) (L := L) v (hm v)

/-- A finite place occurs in the constructed norm modulus exactly when
some integral unit at that place is not a norm from the chosen localized
extension. -/
theorem mem_ideleClassNormDefiningModulus_support_iff
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈
        (ideleClassNormDefiningModulus
          (K := K) (L := L)).support ↔
      ¬ (v.adicCompletionIntegers K).units ≤
        _root_.chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
  rw [Finsupp.mem_support_iff,
    ideleClassNormDefiningModulus_apply]
  exact
    not_congr
      (ideleClassNormLocalHigherUnitExponent_eq_zero_iff
        (K := K) (L := L) v)

/-- The constructed defining modulus is supported only at ramified
finite places of the base field. -/
theorem ideleClassNormDefiningModulus_support_subset_ramifiedBaseFinitePlaces :
    (ideleClassNormDefiningModulus
        (K := K) (L := L)).support ⊆
      _root_.ramifiedBaseFinitePlaces
        (K := K) (L := L) := by
  intro v hv
  by_contra hvRamified
  have hne :
      ideleClassNormDefiningModulus
          (K := K) (L := L) v ≠ 0 :=
    Finsupp.mem_support_iff.mp hv
  rw [ideleClassNormDefiningModulus_apply,
    ideleClassNormLocalHigherUnitExponent_eq_zero_of_not_mem_ramified
      (K := K) (L := L) v hvRamified] at hne
  exact hne rfl

/-- The raw idele congruence subgroup of the constructed modulus lies
in the image of the actual relative-idele norm. -/
theorem
    ideleCongruenceSubgroup_normDefiningModulus_le_relativeIdeleNorm_range :
    (RayClass.Modulus.narrowOfFinite
        (ideleClassNormDefiningModulus
          (K := K) (L := L))).ideleCongruenceSubgroup ≤
      (RelativeIdeleGroup.norm K L).range := by
  intro a ha
  rw [RayClass.Modulus.ideleCongruenceSubgroup_narrowOfFinite] at ha
  refine
    (_root_.mem_relativeIdeleNorm_range_iff_localTensorNorms
      (K := K) (L := L) a).2 ⟨?_, ?_⟩
  · intro w
    apply
      _root_.infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
        (K := K) (L := L) w
    have hw :=
      (RayClass.mem_narrowInfiniteCongruenceSubgroup_iff a.1).1 ha.1 w
    simpa only [IdeleGroup.infiniteComponent_apply] using hw
  · intro v
    rw [
      _root_.finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup]
    apply
      ideleClassNormDefiningModulus_local_spec
        (K := K) (L := L) v
    have hv :=
      (RayClass.mem_finiteCongruenceSubgroup_iff
        (ideleClassNormDefiningModulus (K := K) (L := L)) a.2).1
          ha.2 v
    simpa only [IdeleGroup.finiteComponent_apply] using hv

/-- The explicitly constructed modulus is a defining modulus for the
actual idele-class norm subgroup. -/
theorem ideleClassNormDefiningModulus_isDefiningModulus :
    IsDefiningModulus
      ((_root_.ideleClassNorm K L).range)
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormDefiningModulus (K := K) (L := L))) := by
  rw [IsDefiningModulus, RayClass.Modulus.congruenceSubgroup,
    Subgroup.map_le_iff_le_comap]
  apply sup_le
  · intro a ha
    change
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a ∈
        (_root_.ideleClassNorm K L).range
    obtain ⟨z, hz⟩ :=
      ideleCongruenceSubgroup_normDefiningModulus_le_relativeIdeleNorm_range
        (K := K) (L := L) ha
    refine
      ⟨QuotientGroup.mk'
          (IdeleGroup.principalSubgroup L)
          (_root_.relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) z), ?_⟩
    change
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.norm K L
            (_root_.relativeIdeleBaseChangeMulEquiv
              (K := K) (L := L) z)) =
        QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a
    rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, hz]
  · intro a ha
    change
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a ∈
        (_root_.ideleClassNorm K L).range
    have haOne :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a = 1 :=
      (QuotientGroup.eq_one_iff a).2 ha
    rw [haOne]
    exact ((_root_.ideleClassNorm K L).range).one_mem

/-- The conductorial subgroup supplied by the actual idèle-class norm
range and its explicitly constructed defining modulus. -/
noncomputable def ideleClassNormConductorialSubgroup :
    ConductorialSubgroup K :=
  ⟨(_root_.ideleClassNorm K L).range,
    ⟨RayClass.Modulus.narrowOfFinite
        (ideleClassNormDefiningModulus (K := K) (L := L)),
      ideleClassNormDefiningModulus_isDefiningModulus
        (K := K) (L := L)⟩⟩

/-- The narrow finite conductor of the actual idèle-class norm range. -/
noncomputable def ideleClassNormNarrowFiniteConductor :
    RayClass.FiniteModulus K :=
  (ideleClassNormConductorialSubgroup
    (K := K) (L := L)).narrowFiniteConductor

/-- The actual idele-class norm subgroup is open in the ordinary
idele-class topology. -/
theorem ideleClassNorm_range_isOpen :
    IsOpen
      (((_root_.ideleClassNorm K L).range :
        Subgroup (IdeleClassGroup K)) :
        Set (IdeleClassGroup K)) := by
  exact
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).isOpen

/-- The actual idele-class norm subgroup is closed. -/
theorem ideleClassNorm_range_isClosed :
    IsClosed
      (((_root_.ideleClassNorm K L).range :
        Subgroup (IdeleClassGroup K)) :
        Set (IdeleClassGroup K)) :=
  (ideleClassNormConductorialSubgroup
    (K := K) (L := L)).isClosed

/-- The actual idele-class norm subgroup has finite index. -/
instance ideleClassNorm_rangeFiniteIndex :
    ((_root_.ideleClassNorm K L).range).FiniteIndex :=
  ConductorialSubgroup.finiteIndex
    (ideleClassNormConductorialSubgroup (K := K) (L := L))

/-- The narrow finite conductor itself is a defining modulus for the actual
idele-class norm subgroup. -/
theorem ideleClassNorm_narrowFiniteConductor_isDefiningModulus :
    IsDefiningModulus
      ((_root_.ideleClassNorm K L).range)
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) :=
  (ideleClassNormConductorialSubgroup
    (K := K) (L := L)).narrowFiniteConductor_isDefiningModulus

/-- The canonical quotient map from the ray class group at the actual
narrow finite norm conductor onto the actual idèle-class norm quotient. -/
noncomputable def
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient :
    RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite
          (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) →*
      IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range :=
  QuotientGroup.map
    (RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L))))
    ((_root_.ideleClassNorm K L).range)
    (MonoidHom.id _)
    (fun _ hx =>
      ideleClassNorm_narrowFiniteConductor_isDefiningModulus
        (K := K) (L := L) hx)

/-- The narrow finite conductor ray-class quotient map sends an idèle class to its
class modulo the actual norm subgroup. -/
@[simp]
theorem narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_mk
    (x : IdeleClassGroup K) :
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
        (K := K) (L := L)
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))) x) =
      QuotientGroup.mk'
        ((_root_.ideleClassNorm K L).range) x :=
  rfl

/-- The canonical map from the conductor ray class group to the actual
idele-class norm quotient is surjective. -/
theorem
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_surjective :
    Function.Surjective
      (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
        (K := K) (L := L)) := by
  intro q
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective
      ((_root_.ideleClassNorm K L).range) q
  exact
    ⟨QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) x,
      rfl⟩

/-- The kernel of the conductor ray-class quotient map is the image of
the actual norm subgroup modulo the conductor congruence subgroup. -/
theorem
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_ker :
    MonoidHom.ker
        (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
          (K := K) (L := L)) =
      Subgroup.map
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))))
        ((_root_.ideleClassNorm K L).range) := by
  unfold narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
  let N :=
    RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
  let M := (_root_.ideleClassNorm K L).range
  change
    (QuotientGroup.map N M (MonoidHom.id (IdeleClassGroup K)) _).ker =
      Subgroup.map (QuotientGroup.mk' N) M
  simpa only [Subgroup.comap_id] using
    (QuotientGroup.ker_map (N := N) M
      (MonoidHom.id (IdeleClassGroup K))
      (show N ≤ Subgroup.comap (MonoidHom.id (IdeleClassGroup K)) M from
        fun _ hx =>
          ideleClassNorm_narrowFiniteConductor_isDefiningModulus
            (K := K) (L := L) hx))

/-- Quotienting the conductor ray class group by the image of the actual
norm subgroup recovers the actual idele-class norm quotient. -/
noncomputable def
    narrowFiniteConductorRayClassNormSubgroupQuotientEquivIdeleClassNormQuotient :
    (RayClass.RayClassGroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L))) ⧸
        Subgroup.map
          (QuotientGroup.mk'
            (RayClass.Modulus.congruenceSubgroup
              (RayClass.Modulus.narrowOfFinite
                (ideleClassNormNarrowFiniteConductor
                  (K := K) (L := L)))))
          ((_root_.ideleClassNorm K L).range)) ≃*
      IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_ker
        (K := K) (L := L)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
        (K := K) (L := L))
      (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_surjective
        (K := K) (L := L)))

/-- The conductor ray class number factors as the order of the norm
subgroup modulo conductor congruence times the order of the actual
idele-class norm quotient. -/
theorem
    narrowFiniteConductorRayClassGroup_card_eq_normSubgroupImage_card_mul_normQuotient_card :
    Nat.card
        (RayClass.RayClassGroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) =
      Nat.card
          (Subgroup.map
            (QuotientGroup.mk'
              (RayClass.Modulus.congruenceSubgroup
                (RayClass.Modulus.narrowOfFinite
                  (ideleClassNormNarrowFiniteConductor
                    (K := K) (L := L)))))
            ((_root_.ideleClassNorm K L).range)) *
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) := by
  let f :=
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
      (K := K) (L := L)
  have hf : Function.Surjective f :=
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_surjective
      (K := K) (L := L)
  calc
    Nat.card
        (RayClass.RayClassGroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) =
        Nat.card (MonoidHom.ker f) *
          (MonoidHom.ker f).index :=
      (Subgroup.card_mul_index (MonoidHom.ker f)).symm
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card f.range := by
      rw [Subgroup.index_ker f]
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) := by
      rw [f.range_eq_top_of_surjective hf, Subgroup.card_top]
    _ = Nat.card
          (Subgroup.map
            (QuotientGroup.mk'
              (RayClass.Modulus.congruenceSubgroup
                (RayClass.Modulus.narrowOfFinite
                  (ideleClassNormNarrowFiniteConductor
                    (K := K) (L := L)))))
            ((_root_.ideleClassNorm K L).range)) *
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) := by
      rw [
        narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_ker
          (K := K) (L := L)]

/-- The order of the actual idèle-class norm quotient divides the order of
the ray class group at its narrow finite conductor. -/
theorem
    ideleClassNormQuotient_card_dvd_narrowFiniteConductorRayClassGroup_card :
    Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ∣
      Nat.card
        (RayClass.RayClassGroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) := by
  simpa only [Subgroup.index_eq_card] using
    Subgroup.index_dvd_of_le
      (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
        (K := K) (L := L))

/-- The narrow finite conductor of the actual norm subgroup is bounded by
the modulus obtained from the chosen local norm subgroups. -/
theorem ideleClassNorm_narrowFiniteConductor_le_normDefiningModulus :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) ≤
      ideleClassNormDefiningModulus (K := K) (L := L) :=
  (ideleClassNormConductorialSubgroup
    (K := K) (L := L)).narrowFiniteConductor_le
    (ideleClassNormDefiningModulus_isDefiningModulus
      (K := K) (L := L))

/-- At every finite place, the exponent of the narrow finite conductor of
the actual norm subgroup is bounded by the least higher-unit depth already
contained in the chosen local norm subgroup. -/
theorem ideleClassNorm_narrowFiniteConductor_apply_le_localHigherUnitExponent
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) v ≤
      ideleClassNormLocalHigherUnitExponent
        (K := K) (L := L) v := by
  have hle :=
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor_le
      (ideleClassNormDefiningModulus_isDefiningModulus
        (K := K) (L := L))
  simpa only [ideleClassNormNarrowFiniteConductor,
    RayClass.Modulus.finitePart_narrowOfFinite,
    ideleClassNormDefiningModulus_apply] using hle v

/-- Every finite prime occurring in the narrow finite conductor of the
actual norm subgroup already occurs in the modulus constructed from the
chosen local norm subgroups. -/
theorem
    ideleClassNorm_narrowFiniteConductor_support_subset_normDefiningModulus_support :
    (ideleClassNormNarrowFiniteConductor
      (K := K) (L := L)).support ⊆
      (ideleClassNormDefiningModulus
        (K := K) (L := L)).support := by
  intro v hv
  have hfinite_ne :
      ideleClassNormNarrowFiniteConductor
          (K := K) (L := L) v ≠ 0 :=
    Finsupp.mem_support_iff.mp hv
  apply Finsupp.mem_support_iff.mpr
  intro hlocal_zero
  apply hfinite_ne
  exact Nat.eq_zero_of_le_zero
    ((ideleClassNorm_narrowFiniteConductor_le_normDefiningModulus
      (K := K) (L := L) v).trans_eq hlocal_zero)

/-- If the zeroth one-place higher-unit class subgroup lies in the
actual idèle-class norm range, then that finite place is absent from
the narrow finite conductor support. -/
theorem
    not_mem_ideleClassNorm_narrowFiniteConductor_support_of_localHigherUnitClassSubgroup_zero_le
    (v : HeightOneSpectrum (𝓞 K))
    (hlocal :
      RayClass.localHigherUnitClassSubgroup v 0 ≤
        (_root_.ideleClassNorm K L).range) :
    v ∉
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)).support := by
  change v ∉
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor.support
  rw [Finsupp.notMem_support_iff,
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent v]
  exact
    Nat.eq_zero_of_le_zero
      ((ideleClassNormConductorialSubgroup
        (K := K) (L := L)).narrowFiniteLocalConductorExponent_le v hlocal)

/-- If the chosen prime of `L` above `v` is algebraically unramified,
then `v` does not occur in the conductor of the actual idele-class norm
subgroup. -/
theorem
    not_mem_ideleClassNorm_narrowFiniteConductor_support_of_isUnramifiedAt
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (_root_.finitePlaceExtensionCentre
          (K := K) (L := L) v
          (_root_.chosenFinitePlaceExtension (L := L) v)).asIdeal) :
    v ∉
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)).support := by
  apply
    not_mem_ideleClassNorm_narrowFiniteConductor_support_of_localHigherUnitClassSubgroup_zero_le
      (K := K) (L := L) v
  exact
    localHigherUnitClassSubgroup_zero_le_ideleClassNorm_range_of_isUnramifiedAt
      (K := K) (L := L) v hunram

/-- A finite place which splits completely does not occur in the narrow
finite conductor of the actual idèle-class norm subgroup. -/
theorem
    not_mem_ideleClassNorm_narrowFiniteConductor_support_of_splitsCompletely
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    v ∉
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)).support := by
  apply
    not_mem_ideleClassNorm_narrowFiniteConductor_support_of_localHigherUnitClassSubgroup_zero_le
      (K := K) (L := L) v
  intro c hc
  obtain ⟨x, hx, rfl⟩ := hc
  apply
    finitePlaceIdeleClass_range_le_ideleClassNorm_range_of_splitsCompletely
      (K := K) (L := L) v hsplit
  exact ⟨x, rfl⟩

/-- The narrow finite conductor of an actual finite Galois idèle-class norm
subgroup is supported only at ramified finite places of the base field. -/
theorem ideleClassNorm_narrowFiniteConductor_support_subset_ramifiedBaseFinitePlaces :
    (ideleClassNormNarrowFiniteConductor
      (K := K) (L := L)).support ⊆
      _root_.ramifiedBaseFinitePlaces
        (K := K) (L := L) := by
  intro v hv
  by_contra hvRamified
  have hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (_root_.finitePlaceExtensionCentre
          (K := K) (L := L) v
          (_root_.chosenFinitePlaceExtension (L := L) v)).asIdeal := by
    by_contra hram
    apply hvRamified
    rw [_root_.mem_ramifiedBaseFinitePlaces_iff]
    exact
      ⟨_root_.finitePlaceExtensionCentre
          (K := K) (L := L) v
          (_root_.chosenFinitePlaceExtension (L := L) v),
        _root_.finitePlaceExtensionCentre_liesOver
          (K := K) (L := L) v
          (_root_.chosenFinitePlaceExtension (L := L) v),
        hram⟩
  exact
    (not_mem_ideleClassNorm_narrowFiniteConductor_support_of_isUnramifiedAt
      (K := K) (L := L) v hunram) hv

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassNormTopology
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
# The norm topology and the ordinary idele-class topology

On every actual fixed field inside the rational separable closure, the
canonical fixed-part model identifies each abstract finite norm subgroup
with the range of the corresponding ordinary idele-class norm.  Since the
latter is open, every abstract norm-open subgroup becomes open in the
ordinary idele-class topology after transport to the actual fixed field.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory

/-- Use the canonical quotient group structure before elaborating additive
norm-subgroup maps. -/
@[instance_reducible]
 noncomputable def normTopologyIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

attribute [local instance] normTopologyIdeleClassCommGroup

/-- The transport of an abstract fixed-part subgroup to the ordinary
idele-class group of the corresponding rational fixed field. -/
noncomputable def rationalTransportedNormSubgroup
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    (H : AddSubgroup
      (KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K)) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : NumberField F := NumberField.of_module_finite ℚ F
    AddSubgroup (Additive (IdeleClassGroup F)) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : NumberField F := NumberField.of_module_finite ℚ F
  exact
    H.map
      (rationalAbstractFixedFieldIdeleClassEquivFixed
        K).symm.toAddMonoidHom

private theorem rationalNormOpenSubgroup_exists_finiteNormSubgroup
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (H : AddSubgroup
      (KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K))
    (hH : IsNormOpen rationalIdeleClassRepresentation K
      (H : Set
        (KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K))) :
    ∃ L : FiniteGaloisSubextension K,
      FiniteGaloisSubextension.normSubgroup
        rationalIdeleClassRepresentation L ≤ H := by
  exact
    (normTopology_addSubgroup_isOpen_iff
      rationalIdeleClassRepresentation K H).1 hH

private theorem isOpen_addSubgroup_of_eq
    {A : Type*} [AddGroup A] [TopologicalSpace A]
    (H H' : AddSubgroup A) (h : H = H')
    (hopen : IsOpen (H' : Set A)) :
    IsOpen (H : Set A) := by
  exact h.symm ▸ hopen

private theorem
    rationalFiniteNormSubgroup_map_eq_ordinaryIdeleClassNormRange
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    (L : FiniteGaloisSubextension K) :
    letI : Finite
        (K.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup K L.field L.below) :=
      L.finite
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E :=
      abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
    letI :
        (CyclicCohomology.extensionSubgroup
          K L.field L.below).Normal :=
      L.normal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L.field L.below hKfinite L.finite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        ℚ (SeparableClosure ℚ) K L.field L.below L.normal
    (finiteNormSubgroup rationalIdeleClassRepresentation
        K L.field L.below).map
        (rationalAbstractFixedFieldIdeleClassEquivFixed
          K).symm.toAddMonoidHom =
      (_root_.ideleClassNorm F E).range.toAddSubgroup := by
  exact
    map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
      (hKfinite := hKfinite) (hfinite := L.finite)
      K L.field L.below L.normal

private theorem rationalOrdinaryIdeleClassNormRange_isOpen
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    (L : FiniteGaloisSubextension K) :
    letI : Finite
        (K.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup K L.field L.below) :=
      L.finite
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E :=
      abstractRelativeFixedField ℚ (SeparableClosure ℚ) L.below
    letI :
        (CyclicCohomology.extensionSubgroup
          K L.field L.below).Normal :=
      L.normal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L.field L.below hKfinite L.finite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        ℚ (SeparableClosure ℚ) K L.field L.below L.normal
    IsOpen
      (((_root_.ideleClassNorm F E).range.toAddSubgroup :
        AddSubgroup (Additive (IdeleClassGroup F))) :
        Set (Additive (IdeleClassGroup F))) := by
  intro F E
  let : NumberField F := by
    let : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    exact NumberField.of_module_finite ℚ F
  let : NumberField E := by
    let : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L.field L.below hKfinite L.finite
    exact NumberField.of_module_finite F E
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L.field L.below L.normal
  exact
    GlobalClassFields.ideleClassNorm_range_isOpen
      (K := F) (L := E)

/-- Transporting a norm-open subgroup of the rational absolute
idele-class representation to the idele class group of its actual fixed
field produces an open subgroup for the ordinary idele-class topology. -/
theorem rationalNormOpenSubgroup_isOpen
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    (H : AddSubgroup
      (KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K))
    (hH : IsNormOpen rationalIdeleClassRepresentation K
      (H : Set
        (KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K))) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : NumberField F := NumberField.of_module_finite ℚ F
    IsOpen
      ((rationalTransportedNormSubgroup
          (hKfinite := hKfinite) K H :
        AddSubgroup (Additive (IdeleClassGroup F))) :
        Set (Additive (IdeleClassGroup F))) := by
  intro F
  let : NumberField F := by
    let : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    exact NumberField.of_module_finite ℚ F
  let eK :
      Additive (IdeleClassGroup F) ≃+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K :=
    rationalAbstractFixedFieldIdeleClassEquivFixed K
  rcases
      rationalNormOpenSubgroup_exists_finiteNormSubgroup K H hH with
    ⟨L, hLH⟩
  let : Finite
      (K.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup K L.field L.below) :=
    L.finite
  let :
      (CyclicCohomology.extensionSubgroup
        K L.field L.below).Normal :=
    L.normal
  change
    IsOpen
      ((H.map eK.symm.toAddMonoidHom :
        AddSubgroup (Additive (IdeleClassGroup F))) :
        Set (Additive (IdeleClassGroup F)))
  apply AddSubgroup.isOpen_mono (AddSubgroup.map_mono hLH)
  have hnormMap :=
    rationalFiniteNormSubgroup_map_eq_ordinaryIdeleClassNormRange
      (hKfinite := hKfinite) K L
  have hopen :=
    rationalOrdinaryIdeleClassNormRange_isOpen
      (hKfinite := hKfinite) K L
  change
    IsOpen
      (((finiteNormSubgroup rationalIdeleClassRepresentation
          K L.field L.below).map
          eK.symm.toAddMonoidHom :
        AddSubgroup (Additive (IdeleClassGroup F))) :
        Set (Additive (IdeleClassGroup F)))
  exact
    isOpen_addSubgroup_of_eq _ _ hnormMap hopen

end Reciprocity
end GlobalClassFieldTheory

end

end
