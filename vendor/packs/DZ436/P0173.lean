-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0168
public import DZ436.P0172
public import DZ436.P0010
public import Mathlib.FieldTheory.Galois.Abelian
public import DZ436.P0005
public import DZ436.P0151
public import DZ436.P0051
public import DZ436.P0157
public import DZ436.P0112
public import DZ436.P0152

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.CyclotomicUnramifiedLocalGlobalCompatibility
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
# Cyclotomic unramified local--global compatibility

For an unramified finite abelian subextension of an abstract rational
fixed field, the actual global norm-residue homomorphism agrees on every
finite one-place idele class with the chosen local Artin homomorphism.
-/

open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

@[reducible]
 def composeMonoidHom
    {M N P : Type*} [MulOne M] [MulOne N] [MulOne P]
    (f : M →* N) (g : N →* P) : M →* P :=
  g.comp f

attribute [local instance]
  rationalSeparableClosureAlgebra
  naturalityAbstractFixedFieldBaseQuotientFinite
  naturalityAbstractFixedFieldRelativeQuotientFinite
  naturalityAbstractFixedFieldFiniteDimensional
  naturalityAbstractRelativeFixedFieldFiniteDimensional
  naturalityAbstractFixedFieldRelativeScalarTower
  naturalityAbstractRelativeFixedFieldAbsoluteFiniteDimensional
  naturalityAbstractFixedFieldNumberField
  naturalityAbstractRelativeFixedFieldNumberField
  naturalityAbstractRelativeFixedFieldIsAbelianGalois

@[reducible]
noncomputable local instance
    abstractFixedFieldFiniteIdeleGroupGroup
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Group
      (FiniteIdeleGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :=
  RestrictedProduct.instGroupCoeOfSubgroupClass
    (fun v : IsDedekindDomain.HeightOneSpectrum
      (𝓞 (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field)) =>
      (v.adicCompletion
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field))ˣ)

@[reducible]
noncomputable local instance
    abstractFixedFieldIdeleGroupGroup
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Group
      (IdeleGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :=
  Prod.instGroup

@[reducible]
noncomputable local instance
    abstractFixedFieldIdeleClassGroupGroup
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    Group
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) H.field)) :=
  QuotientGroup.Quotient.group
    (IdeleGroup.principalSubgroup
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field))

private theorem
    restrictNormalHom_comp_infiniteGlobalArtinMonoidHom_of_tower
    (K E Ω : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [IsAbelianGalois K E]
    [Field Ω] [Algebra K Ω] [Algebra E Ω]
    [IsScalarTower K E Ω] [IsAbelianGalois K Ω] :
    (AlgEquiv.restrictNormalHom E).comp
        (infiniteGlobalArtinMonoidHom K Ω).toMonoidHom =
      globalArtinMonoidHom (K := K) (L := E) := by
  apply MonoidHom.ext
  intro a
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

private theorem
    abstractFixedFieldCyclotomicFiniteRestriction_comp_infiniteGlobalArtinMonoidHom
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
    let U :=
      LocalClassFieldTheory.abstractRelativeFixedField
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
    (abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified).comp
        (infiniteGlobalArtinMonoidHom F U).toMonoidHom =
      globalArtinMonoidHom (K := F) (L := E) := by
  dsimp only
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let E :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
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
  calc
    (abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
        H L hUnramified).comp
        (infiniteGlobalArtinMonoidHom F U).toMonoidHom =
      (AlgEquiv.restrictNormalHom E).comp
        (infiniteGlobalArtinMonoidHom F U).toMonoidHom :=
      congrArg
        (fun f => f.comp
          (infiniteGlobalArtinMonoidHom F U).toMonoidHom)
        (abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom_eq_restrictNormalHom
          H L hUnramified)
    _ = globalArtinMonoidHom (K := F) (L := E) :=
      restrictNormalHom_comp_infiniteGlobalArtinMonoidHom_of_tower
        F E U

private theorem
    abstractFixedFieldGlobalNormResidueMonoidHom_eq_cyclotomicRestrictionComp
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData) :
    let rhs :=
      composeMonoidHom
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H)
        (abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
          H L hUnramified)
    abstractFixedFieldGlobalNormResidueMonoidHom H L = rhs := by
  dsimp only
  apply MonoidHom.ext
  intro c
  exact
    abstractFixedFieldGlobalNormResidueMonoidHom_eq_cyclotomicFiniteRestriction
      H L hUnramified c

private theorem
    abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom_comp_finitePlaceIdeleClass
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (v : IsDedekindDomain.HeightOneSpectrum
      (𝓞 (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field))) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    let U :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ)
        (rationalCyclotomicFieldInertia_le H.field)
    letI _ : IsAbelianGalois F U :=
      abstractFixedFieldCyclotomic_isAbelianGalois H
    composeMonoidHom
        (IdeleGroup.finitePlaceIdeleClass v)
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H) =
      composeMonoidHom
        (IdeleGroup.finitePlaceIdele v)
        (infiniteGlobalArtinMonoidHom F U).toMonoidHom := by
  dsimp only
  apply MonoidHom.ext
  intro x
  exact
    abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom_mk
      H (IdeleGroup.finitePlaceIdele v x)

private theorem globalArtinMonoidHom_comp_finitePlaceIdele
    (K E : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    [IsAbelianGalois K E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (globalArtinMonoidHom (K := K) (L := E)).comp
        (IdeleGroup.finitePlaceIdele v) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := E) v := by
  apply MonoidHom.ext
  intro x
  exact globalArtinMonoidHom_finitePlaceIdele
    (K := K) (L := E) v x

/-- The cyclotomic construction of fixed-field reciprocity satisfies
finite-place local--global compatibility on every finite unramified
abelian subextension. -/
theorem
    abstractFixedFieldGlobalNormResidueMonoidHom_comp_finitePlaceIdeleClass
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (v : IsDedekindDomain.HeightOneSpectrum
      (𝓞 (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field))) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    let E :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    (abstractFixedFieldGlobalNormResidueMonoidHom H L).comp
        (IdeleGroup.finitePlaceIdeleClass v) =
      chosenFinitePlaceArtinMonoidHom
        (K := F) (L := E) v := by
  dsimp only
  let F :=
    LocalClassFieldTheory.abstractFixedField
      ℚ (SeparableClosure ℚ) H.field
  let E :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let U :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ)
      (rationalCyclotomicFieldInertia_le H.field)
  let fUIsAbelianGalois : IsAbelianGalois F U :=
    abstractFixedFieldCyclotomic_isAbelianGalois H
  let finiteIdele := IdeleGroup.finitePlaceIdele v
  let finiteIdeleClass := IdeleGroup.finitePlaceIdeleClass v
  let restriction :=
    abstractFixedFieldCyclotomicFiniteRestrictionMonoidHom
      H L hUnramified
  let ideleClassArtin :=
    abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom H
  let infiniteArtin := infiniteGlobalArtinMonoidHom F U
  calc
    (abstractFixedFieldGlobalNormResidueMonoidHom H L).comp
          finiteIdeleClass =
        (restriction.comp ideleClassArtin).comp
          finiteIdeleClass :=
      congrArg
        (fun f => f.comp finiteIdeleClass)
        (abstractFixedFieldGlobalNormResidueMonoidHom_eq_cyclotomicRestrictionComp
          H L hUnramified)
    _ = restriction.comp
          (ideleClassArtin.comp finiteIdeleClass) := rfl
    _ = restriction.comp
          (infiniteArtin.toMonoidHom.comp finiteIdele) :=
      congrArg (fun f => restriction.comp f)
        (abstractFixedFieldCyclotomicIdeleClassArtinMonoidHom_comp_finitePlaceIdeleClass
          H v)
    _ = (restriction.comp infiniteArtin.toMonoidHom).comp
          finiteIdele := rfl
    _ = (globalArtinMonoidHom (K := F) (L := E)).comp
          finiteIdele :=
      congrArg (fun f => f.comp finiteIdele)
        (abstractFixedFieldCyclotomicFiniteRestriction_comp_infiniteGlobalArtinMonoidHom
          H L hUnramified)
    _ = chosenFinitePlaceArtinMonoidHom
          (K := F) (L := E) v :=
      globalArtinMonoidHom_comp_finitePlaceIdele F E v

/-- The canonical inclusion realization of a finite unramified abstract
fixed-field extension satisfies finite-place local--global compatibility. -/
theorem
    globalNormResidueMonoidHomOfEmbedding_comp_finitePlaceIdeleClass_of_abstractFixedFieldUnramified
    (H : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (L : FiniteAbelianSubextension H.field)
    (hUnramified :
      L.toFiniteGaloisExtension.IsUnramified
        rationalCyclotomicDegreeData)
    (v : IsDedekindDomain.HeightOneSpectrum
      (𝓞 (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field))) :
    let F :=
      LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) H.field
    let E :=
      LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) L.below
    let j : E →ₐ[ℚ] SeparableClosure ℚ :=
      E.val.restrictScalars ℚ
    (globalNormResidueMonoidHomOfEmbedding F E j).comp
        (IdeleGroup.finitePlaceIdeleClass v) =
      chosenFinitePlaceArtinMonoidHom
        (K := F) (L := E) v := by
  dsimp only
  rw [
    globalNormResidueMonoidHomOfEmbedding_abstractFixedFieldInclusion
      H L]
  exact
    abstractFixedFieldGlobalNormResidueMonoidHom_comp_finitePlaceIdeleClass
      H L hUnramified v

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.InfinitePlaceCompatibility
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
# Infinite-place local-global Artin compatibility

This module compares the real fixed place and the original ramified place,
then transports the special overextension computation through global
norm-residue naturality.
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

local instance
    infinitePlaceCompatibilityIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- The real infinite place of the conjugation fixed field obtained
by restricting the concrete complex place of the overfield. -/
noncomputable def ramifiedInfinitePlaceRealFixedPlace
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    InfinitePlace
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :=
  (infinitePlaceComplexificationOverfieldComplexPlace
      (K := K) (L := L) v).comap
    (algebraMap
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v))

omit [NumberField K] [FiniteDimensional K L] in
/-- The fixed-field place is genuinely real: every element of the
fixed field is fixed by ambient complex conjugation. -/
theorem ramifiedInfinitePlaceRealFixedPlace_isReal
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    (ramifiedInfinitePlaceRealFixedPlace
      (K := K) (L := L) v hRamified).IsReal := by
  let E :=
    infinitePlaceComplexificationOverfield
      (K := K) (L := L) v
  let K' :=
    ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified
  let φ : K' →+* ℂ :=
    E.val.toRingHom.comp (algebraMap K' E)
  refine ⟨φ, ?_, ?_⟩
  · rw [ComplexEmbedding.isReal_iff]
    ext x
    have hx :
        ∀ g ∈
            Subgroup.zpowers
              (ramifiedInfinitePlaceOverfieldConjugation
                (K := K) (L := L) v hRamified),
          g (x : E) = (x : E) := by
      exact
        (IntermediateField.mem_fixedField_iff _ _).1
          x.property
    have hxc :=
      hx
        (ramifiedInfinitePlaceOverfieldConjugation
          (K := K) (L := L) v hRamified)
        (Subgroup.mem_zpowers
          (ramifiedInfinitePlaceOverfieldConjugation
            (K := K) (L := L) v hRamified))
    have hxc' :=
      congrArg
        (fun z : E => E.val.toRingHom z)
        hxc
    have hconj :
        E.val.toRingHom
            (ramifiedInfinitePlaceOverfieldConjugation
              (K := K) (L := L) v hRamified (x : E)) =
          star (E.val.toRingHom (x : E)) := by
      exact
        ramifiedInfinitePlaceOverfieldConjugation_apply
          (K := K) (L := L) v hRamified (x : E)
    rw [ComplexEmbedding.conjugate_coe_eq]
    change
      star (E.val.toRingHom (algebraMap K' E x)) =
        E.val.toRingHom (algebraMap K' E x)
    rw [IntermediateField.algebraMap_apply]
    exact hconj.symm.trans hxc'
  · rfl

omit [FiniteDimensional K L] in
/-- Restricting the concrete real fixed-field place to the original
base recovers the prescribed ramified place `v`. -/
theorem infinitePlaceBelow_ramifiedInfinitePlaceRealFixedPlace
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    infinitePlaceBelow (K := K)
        (ramifiedInfinitePlaceRealFixedPlace
          (K := K) (L := L) v hRamified) =
      v := by
  apply InfinitePlace.ext
  intro x
  change
    ‖((algebraMap
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          (algebraMap K
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified) x) :
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v) : ℂ)‖ =
      v x
  rw [← IsScalarTower.algebraMap_apply K
    (ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified)
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)]
  change
    ‖InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v)
        (algebraMap K L x)‖ =
      v x
  rw [InfinitePlace.norm_embedding_eq]
  exact
    congrArg
      (fun q : InfinitePlace K => q x)
      (chosenInfinitePlaceAbove_comap (L := L) v)

omit [NumberField K] [FiniteDimensional K L] in
/-- The chosen place of the special overextension above its concrete
fixed-field place is ramified. -/
theorem
    ramifiedInfinitePlaceOverextension_chosenPlace_isRamified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    (chosenInfinitePlaceAbove
      (L :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      (ramifiedInfinitePlaceRealFixedPlace
        (K := K) (L := L) v hRamified)).IsRamified
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) := by
  rw [InfinitePlace.isRamified_iff,
    chosenInfinitePlaceAbove_comap
      (L :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      (ramifiedInfinitePlaceRealFixedPlace
        (K := K) (L := L) v hRamified)]
  exact
    ⟨IsTotallyComplex.isComplex _,
      ramifiedInfinitePlaceRealFixedPlace_isReal
        (K := K) (L := L) v hRamified⟩

omit [NumberField K] [FiniteDimensional K L] in
/-- At the concrete real fixed-field place, the local Artin symbol of
negative one is the distinguished ambient complex conjugation. -/
theorem
    ramifiedInfinitePlaceOverextension_localArtin_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    chosenInfinitePlaceArtinMonoidHom
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        (ramifiedInfinitePlaceRealFixedPlace
          (K := K) (L := L) v hRamified)
        (-1 :
          (ramifiedInfinitePlaceRealFixedPlace
            (K := K) (L := L) v hRamified).Completionˣ) =
      ramifiedInfinitePlaceOverextensionConjugation
        (K := K) (L := L) v hRamified := by
  apply
    ramifiedInfinitePlaceOverextension_galois_eq_of_ne_one
      (K := K) (L := L) v hRamified
  · have hConj :=
      chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        (ramifiedInfinitePlaceRealFixedPlace
          (K := K) (L := L) v hRamified)
        (ramifiedInfinitePlaceOverextension_chosenPlace_isRamified
          (K := K) (L := L) v hRamified)
    exact
      (ComplexEmbedding.isConj_ne_one_iff hConj).2
        (InfinitePlace.isComplex_iff.mp
          (IsTotallyComplex.isComplex
            (chosenInfinitePlaceAbove
              (L :=
                infinitePlaceComplexificationOverfield
                  (K := K) (L := L) v)
              (ramifiedInfinitePlaceRealFixedPlace
                (K := K) (L := L) v hRamified))))
  · intro hc
    apply
      ramifiedInfinitePlaceOverextensionCyclotomicRestriction_conjugation_ne_one
        (K := K) (L := L) v hRamified
    rw [hc, map_one]

omit [NumberField K] [FiniteDimensional K L] in
/-- The canonical global norm-residue value of the concrete
fixed-field one-place negative-one class is ambient complex
conjugation. -/
theorem
    ramifiedInfinitePlaceOverextension_globalNormResidue_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    globalNormResidueMonoidHom
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (IdeleGroup.infinitePlaceIdeleClass
          (ramifiedInfinitePlaceRealFixedPlace
            (K := K) (L := L) v hRamified)
          (-1 :
            (ramifiedInfinitePlaceRealFixedPlace
              (K := K) (L := L) v hRamified).Completionˣ)) =
      ramifiedInfinitePlaceOverextensionConjugation
        (K := K) (L := L) v hRamified := by
  rw [
    globalNormResidueMonoidHom_ramifiedInfinitePlaceOverextension_infinitePlaceIdeleClass,
    ramifiedInfinitePlaceOverextension_localArtin_neg_one]

/-- Restriction from the complex-conjugation overextension back to
the original finite abelian extension. -/
noncomputable def ramifiedInfinitePlaceOverextensionRestriction
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Gal(
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) /
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)) →*
      Gal(L / K) :=
  (AlgEquiv.restrictNormalHom L).comp
    (AlgEquiv.restrictScalarsHom K)

omit [FiniteDimensional K L] in
/-- Restricting ambient complex conjugation from `L(i)` to `L`
recovers the actual chosen local Artin symbol of negative one at the
original ramified place. -/
theorem ramifiedInfinitePlaceOverextensionRestriction_conjugation
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceOverextensionRestriction
        (K := K) (L := L) v hRamified
        (ramifiedInfinitePlaceOverextensionConjugation
          (K := K) (L := L) v hRamified) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (-1 : v.Completionˣ) := by
  apply AlgEquiv.ext
  intro x
  apply
    (algebraMap L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v)).injective
  change
    algebraMap L
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        ((AlgEquiv.restrictNormalHom L
          ((ramifiedInfinitePlaceOverextensionConjugation
            (K := K) (L := L) v hRamified).restrictScalars K)) x) =
      algebraMap L
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (-1 : v.Completionˣ) x)
  have hrestrict :
      algebraMap L
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          ((AlgEquiv.restrictNormalHom L
            ((ramifiedInfinitePlaceOverextensionConjugation
              (K := K) (L := L) v hRamified).restrictScalars K)) x) =
        (ramifiedInfinitePlaceOverextensionConjugation
          (K := K) (L := L) v hRamified).restrictScalars K
          (algebraMap L
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v) x) := by
    exact
      AlgEquiv.restrictNormal_commutes
        ((ramifiedInfinitePlaceOverextensionConjugation
          (K := K) (L := L) v hRamified).restrictScalars K)
        L x
  rw [hrestrict]
  apply Subtype.ext
  change
    star
        (InfinitePlace.embedding
          (chosenInfinitePlaceAbove (L := L) v) x) =
      InfinitePlace.embedding
        (chosenInfinitePlaceAbove (L := L) v)
        (chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (-1 : v.Completionˣ) x)
  exact
    (chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
      (K := K) (L := L) v hRamified).eq x |>.symm

/-- A rational-separable-closure embedding of the complexification
overfield extending the standard embedding of its original top field. -/
noncomputable def
    infinitePlaceComplexificationOverfieldSeparableClosureEmbedding
    (v : InfinitePlace K) :
    infinitePlaceComplexificationOverfield
        (K := K) (L := L) v →ₐ[ℚ]
      SeparableClosure ℚ :=
  Classical.choose
    (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ)
      (L := L)
      (E :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      (M := SeparableClosure ℚ)
      (AlgebraicNumberTheory.numberFieldSeparableClosureEmbedding L))

omit [NumberField K] [FiniteDimensional K L] in
/-- The separable-closure embedding of the complexification overfield
restricts to the standard embedding of its original top field. -/
theorem
    infinitePlaceComplexificationOverfieldSeparableClosureEmbedding_restrictDomain
    (v : InfinitePlace K) :
    (infinitePlaceComplexificationOverfieldSeparableClosureEmbedding
      (K := K) (L := L) v).domRestrict L =
        AlgebraicNumberTheory.numberFieldSeparableClosureEmbedding L :=
  Classical.choose_spec
    (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ)
      (L := L)
      (E :=
        infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
      (M := SeparableClosure ℚ)
      (AlgebraicNumberTheory.numberFieldSeparableClosureEmbedding L))

omit [NumberField K] [FiniteDimensional K L] in
/-- The explicitly embedded norm-residue map for the quadratic
overextension has the genuine idele-class norm range as its kernel. -/
theorem
    ramifiedInfinitePlaceOverextension_globalNormResidueOfEmbedding_eq_one_iff
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (j :
      infinitePlaceComplexificationOverfield
          (K := K) (L := L) v →ₐ[ℚ]
        SeparableClosure ℚ)
    (c :
      IdeleClassGroup
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)) :
    globalNormResidueMonoidHomOfEmbedding
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        j c =
      1 ↔
    c ∈
      (_root_.ideleClassNorm
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)).range := by
  let e :
      (IdeleClassGroup
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified) ⧸
        (_root_.ideleClassNorm
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)).range) ≃*
        Gal(
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v) /
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)) :=
    AddEquiv.toMultiplicative
      (globalNormResidueEquivOfEmbedding
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        j)
  change
    e (QuotientGroup.mk'
          (_root_.ideleClassNorm
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v)).range c) =
        1 ↔
      c ∈
        (_root_.ideleClassNorm
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)).range
  constructor
  · intro h
    have hq :
        QuotientGroup.mk'
            (_root_.ideleClassNorm
              (ramifiedInfinitePlaceRealFixedField
                (K := K) (L := L) v hRamified)
              (infinitePlaceComplexificationOverfield
                (K := K) (L := L) v)).range c =
          1 := by
      apply e.injective
      exact h.trans (map_one e).symm
    exact (QuotientGroup.eq_one_iff c).1 hq
  · intro hc
    have hq :
        QuotientGroup.mk'
            (_root_.ideleClassNorm
              (ramifiedInfinitePlaceRealFixedField
                (K := K) (L := L) v hRamified)
              (infinitePlaceComplexificationOverfield
                (K := K) (L := L) v)).range c =
          1 :=
      (QuotientGroup.eq_one_iff c).2 hc
    calc
      e (QuotientGroup.mk'
          (_root_.ideleClassNorm
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v)).range c) = e 1 :=
        congrArg e hq
      _ = 1 := map_one e

omit [NumberField K] [FiniteDimensional K L] in
/-- For every rational-separable-closure embedding, the norm-residue
value of the concrete upper negative-one one-place class is ambient
complex conjugation.  The point is independent of the embedding
because the upper Galois group is the actual two-element group and all
these maps have the same genuine norm kernel. -/
theorem
    ramifiedInfinitePlaceOverextension_globalNormResidueOfEmbedding_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K)
    (j :
      infinitePlaceComplexificationOverfield
          (K := K) (L := L) v →ₐ[ℚ]
        SeparableClosure ℚ) :
    globalNormResidueMonoidHomOfEmbedding
        (ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
        (infinitePlaceComplexificationOverfield
          (K := K) (L := L) v)
        j
        (IdeleGroup.infinitePlaceIdeleClass
          (ramifiedInfinitePlaceRealFixedPlace
            (K := K) (L := L) v hRamified)
          (-1 :
            (ramifiedInfinitePlaceRealFixedPlace
              (K := K) (L := L) v hRamified).Completionˣ)) =
      ramifiedInfinitePlaceOverextensionConjugation
        (K := K) (L := L) v hRamified := by
  rcases
      ramifiedInfinitePlaceOverextension_eq_one_or_conjugation
        (K := K) (L := L) v hRamified
        (globalNormResidueMonoidHomOfEmbedding
          (ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
          (infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
          j
          (IdeleGroup.infinitePlaceIdeleClass
            (ramifiedInfinitePlaceRealFixedPlace
              (K := K) (L := L) v hRamified)
            (-1 :
              (ramifiedInfinitePlaceRealFixedPlace
                (K := K) (L := L) v hRamified).Completionˣ))) with
    htrivial | hconjugation
  · exfalso
    have hnorm :
        IdeleGroup.infinitePlaceIdeleClass
            (ramifiedInfinitePlaceRealFixedPlace
              (K := K) (L := L) v hRamified)
            (-1 :
              (ramifiedInfinitePlaceRealFixedPlace
                (K := K) (L := L) v hRamified).Completionˣ) ∈
          (_root_.ideleClassNorm
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v)).range :=
      (ramifiedInfinitePlaceOverextension_globalNormResidueOfEmbedding_eq_one_iff
        (K := K) (L := L) v hRamified j _).mp htrivial
    have hstandard :
        globalNormResidueMonoidHom
            (ramifiedInfinitePlaceRealFixedField
              (K := K) (L := L) v hRamified)
            (infinitePlaceComplexificationOverfield
              (K := K) (L := L) v)
            (IdeleGroup.infinitePlaceIdeleClass
              (ramifiedInfinitePlaceRealFixedPlace
                (K := K) (L := L) v hRamified)
              (-1 :
                (ramifiedInfinitePlaceRealFixedPlace
                  (K := K) (L := L) v hRamified).Completionˣ)) =
          1 :=
      (globalNormResidueMonoidHom_eq_one_iff
        (K :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        _).2 hnorm
    rw [
      ramifiedInfinitePlaceOverextension_globalNormResidue_neg_one]
      at hstandard
    apply
      ramifiedInfinitePlaceOverextensionCyclotomicRestriction_conjugation_ne_one
        (K := K) (L := L) v hRamified
    rw [hstandard, map_one]
  · exact hconjugation

/-- The base global norm-residue value at the negative-one class of `v`. -/
noncomputable def ramifiedInfinitePlaceGlobalNormResidueNegOneValue
    (v : InfinitePlace K) :
    Gal(L / K) :=
  globalNormResidueMonoidHom K L
    (IdeleGroup.infinitePlaceIdeleClass v (-1 : v.Completionˣ))

/-- The chosen local Artin value at negative one at `v`. -/
noncomputable def ramifiedInfinitePlaceLocalArtinNegOneValue
    (v : InfinitePlace K) :
    Gal(L / K) :=
  chosenInfinitePlaceArtinMonoidHom
    (K := K) (L := L) v (-1 : v.Completionˣ)

/-- The embedding of `L` induced by the chosen embedding of its
complexification overfield. -/
noncomputable def
    infinitePlaceComplexificationLowerSeparableClosureEmbedding
    (v : InfinitePlace K) :
    L →ₐ[ℚ] SeparableClosure ℚ :=
  (infinitePlaceComplexificationOverfieldSeparableClosureEmbedding
      (K := K) (L := L) v).comp
    (IsScalarTower.toAlgHom ℚ L
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v))

omit [NumberField K] [FiniteDimensional K L] in
/-- The induced lower embedding is the standard number-field embedding. -/
theorem
    infinitePlaceComplexificationLowerSeparableClosureEmbedding_eq_standard
    (v : InfinitePlace K) :
    infinitePlaceComplexificationLowerSeparableClosureEmbedding
        (K := K) (L := L) v =
      AlgebraicNumberTheory.numberFieldSeparableClosureEmbedding L := by
  simpa only [
    infinitePlaceComplexificationLowerSeparableClosureEmbedding,
    AlgHom.domRestrict] using
    infinitePlaceComplexificationOverfieldSeparableClosureEmbedding_restrictDomain
      (K := K) (L := L) v

/-- The upper negative-one idele class used in the overextension diamond. -/
noncomputable def ramifiedInfinitePlaceOverextensionNegOneIdeleClass
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    IdeleClassGroup
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified) :=
  IdeleGroup.infinitePlaceIdeleClass
    (ramifiedInfinitePlaceRealFixedPlace
      (K := K) (L := L) v hRamified)
    (-1 :
      (ramifiedInfinitePlaceRealFixedPlace
        (K := K) (L := L) v hRamified).Completionˣ)

/-- The upper global norm-residue value in the overextension diamond. -/
noncomputable def
    ramifiedInfinitePlaceOverextensionGlobalNormResidueNegOneValue
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Gal(
      (infinitePlaceComplexificationOverfield
        (K := K) (L := L) v) /
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)) :=
  globalNormResidueMonoidHomOfEmbedding
    (ramifiedInfinitePlaceRealFixedField
      (K := K) (L := L) v hRamified)
    (infinitePlaceComplexificationOverfield
      (K := K) (L := L) v)
    (infinitePlaceComplexificationOverfieldSeparableClosureEmbedding
      (K := K) (L := L) v)
    (ramifiedInfinitePlaceOverextensionNegOneIdeleClass
      (K := K) (L := L) v hRamified)

/-- The upper norm-residue value after actual Galois restriction. -/
noncomputable def
    ramifiedInfinitePlaceRestrictedOverextensionNormResidueNegOneValue
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Gal(L / K) :=
  ramifiedInfinitePlaceOverextensionRestriction
    (K := K) (L := L) v hRamified
    (ramifiedInfinitePlaceOverextensionGlobalNormResidueNegOneValue
      (K := K) (L := L) v hRamified)

/-- The lower norm-residue value of the normed upper negative-one class. -/
noncomputable def
    ramifiedInfinitePlaceNormedOverextensionNormResidueNegOneValue
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    Gal(L / K) :=
  globalNormResidueMonoidHomOfEmbedding K L
    (infinitePlaceComplexificationLowerSeparableClosureEmbedding
      (K := K) (L := L) v)
    (_root_.ideleClassNorm K
      (ramifiedInfinitePlaceRealFixedField
        (K := K) (L := L) v hRamified)
      (ramifiedInfinitePlaceOverextensionNegOneIdeleClass
        (K := K) (L := L) v hRamified))

private theorem ramifiedInfinitePlace_normResidueDiamond_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceRestrictedOverextensionNormResidueNegOneValue
        (K := K) (L := L) v hRamified =
      ramifiedInfinitePlaceNormedOverextensionNormResidueNegOneValue
        (K := K) (L := L) v hRamified := by
  exact
    DFunLike.congr_fun
      (globalNormResidueMonoidHomOfEmbedding_norm_restriction
        (K := K) (L := L)
        (K' :=
          ramifiedInfinitePlaceRealFixedField
            (K := K) (L := L) v hRamified)
        (L' :=
          infinitePlaceComplexificationOverfield
            (K := K) (L := L) v)
        (infinitePlaceComplexificationOverfieldSeparableClosureEmbedding
          (K := K) (L := L) v))
      (ramifiedInfinitePlaceOverextensionNegOneIdeleClass
        (K := K) (L := L) v hRamified)

omit [FiniteDimensional K L] in
private theorem
    ramifiedInfinitePlace_restrictedOverextensionNormResidue_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceRestrictedOverextensionNormResidueNegOneValue
        (K := K) (L := L) v hRamified =
      ramifiedInfinitePlaceLocalArtinNegOneValue
        (K := K) (L := L) v := by
  rw [
    ramifiedInfinitePlaceRestrictedOverextensionNormResidueNegOneValue,
    ramifiedInfinitePlaceOverextensionGlobalNormResidueNegOneValue,
    ramifiedInfinitePlaceOverextensionNegOneIdeleClass,
    ramifiedInfinitePlaceLocalArtinNegOneValue,
    ramifiedInfinitePlaceOverextension_globalNormResidueOfEmbedding_neg_one,
    ramifiedInfinitePlaceOverextensionRestriction_conjugation]

private theorem ramifiedInfinitePlace_normedNormResidue_neg_one
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceNormedOverextensionNormResidueNegOneValue
        (K := K) (L := L) v hRamified =
      ramifiedInfinitePlaceGlobalNormResidueNegOneValue
        (K := K) (L := L) v := by
  rw [
    ramifiedInfinitePlaceNormedOverextensionNormResidueNegOneValue,
    infinitePlaceComplexificationLowerSeparableClosureEmbedding_eq_standard,
    ← globalNormResidueMonoidHom_eq_ofEmbedding_standard,
    ramifiedInfinitePlaceOverextensionNegOneIdeleClass,
    IdeleGroup.ideleClassNorm_infinitePlaceIdeleClass_neg_one_of_isReal
      (K := K)
      (L :=
        ramifiedInfinitePlaceRealFixedField
          (K := K) (L := L) v hRamified)
      (ramifiedInfinitePlaceRealFixedPlace
        (K := K) (L := L) v hRamified)
      (ramifiedInfinitePlaceRealFixedPlace_isReal
        (K := K) (L := L) v hRamified),
    infinitePlaceBelow_ramifiedInfinitePlaceRealFixedPlace,
    ramifiedInfinitePlaceGlobalNormResidueNegOneValue]

/-- At every ramified real place of a finite abelian extension, the
canonical global norm-residue symbol of the one-place negative-one
idele class is the actual chosen local Artin symbol.

The proof is the concrete complex-conjugation overextension diamond:
the upper equality is the rational fourth-root product formula, the
vertical map on idele classes is the genuine one-place norm, and the
vertical map on Galois groups is actual restriction. -/
@[simp]
theorem
    globalNormResidueMonoidHom_infinitePlaceIdeleClass_neg_one_of_ramified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    ramifiedInfinitePlaceGlobalNormResidueNegOneValue
        (K := K) (L := L) v =
      ramifiedInfinitePlaceLocalArtinNegOneValue
        (K := K) (L := L) v := by
  exact
    (ramifiedInfinitePlace_normedNormResidue_neg_one
      (K := K) (L := L) v hRamified).symm |>.trans
      ((ramifiedInfinitePlace_normResidueDiamond_neg_one
        (K := K) (L := L) v hRamified).symm.trans
        (ramifiedInfinitePlace_restrictedOverextensionNormResidue_neg_one
          (K := K) (L := L) v hRamified))

end ComplexConjugationOverextension

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.EmbeddedAbelianSubextension
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Embedded finite abelian subextensions

An embedding of an actual finite abelian extension into the rational
separable closure determines a finite abelian subextension of the fixing
subgroup of the embedded base field. This file also allows that base fixing
subgroup to be replaced by a propositionally equal selected subgroup, as is
needed by concrete class-field realizations.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open Reciprocity

/-- An actual finite abelian extension embedded in the rational separable
closure, represented as a finite abelian subextension of a selected base
subgroup equal to the fixing subgroup of the embedded base field. -/
noncomputable def numberFieldEmbeddedAbelianSubextension
    (K E : Type)
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E]
    (j : E →ₐ[ℚ] SeparableClosure ℚ)
    (B : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hbase : numberFieldEmbeddedBaseSubgroup K E j = B) :
    FiniteAbelianSubextension B := by
  subst B
  exact
    { toFiniteGaloisExtension :=
        numberFieldEmbeddedFiniteGaloisSubextension K E j
      commutative := by
        let e :
            (numberFieldEmbeddedFiniteGaloisSubextension K E j).extensionQuotient ≃*
              Gal(E / K) := by
          exact
            numberFieldEmbeddedExtensionQuotientEquivGaloisGroup
              K E j
        exact
          { is_comm.comm := fun x y => by
              apply e.injective
              simpa only [map_mul] using
                (inferInstance :
                  IsMulCommutative
                    (Gal(E / K))).is_comm.comm
                  (e x) (e y) } }

/-- The top subgroup of the embedded abelian subextension is the fixing
subgroup of the embedded top field. -/
@[simp]
theorem numberFieldEmbeddedAbelianSubextension_field
    (K E : Type)
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E]
    (j : E →ₐ[ℚ] SeparableClosure ℚ)
    (B : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hbase : numberFieldEmbeddedBaseSubgroup K E j = B) :
    (numberFieldEmbeddedAbelianSubextension K E j B hbase).field =
      numberFieldEmbeddedTopSubgroup K E j := by
  subst B
  rfl

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.PrincipalIdealTower
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Galois structure on a conjugate-stable abelian tower

The principal ideal theorem uses two successive finite abelian class fields.
The upper field is Galois over the original base once its absolute Galois
subgroup is stable under conjugation by the base subgroup.  This file packages
that actual subgroup statement as a finite Galois subextension, so that the
commutator-intermediate-field and transfer APIs can be applied to the tower.
-/

noncomputable section

universe u

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation KummerTheory

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {K : ClosedSubgroup G}

section Conjugation

variable [ContinuousMul G]

/-- Conjugation by an element of a closed subgroup preserves that
subgroup.  This is the subgroup form of the fact that every field
automorphism over the base fixes the base field setwise. -/
theorem conjugateClosedSubgroup_eq_self_of_mem
    (K : ClosedSubgroup G) {s : G} (hs : s ∈ K) :
    conjugateClosedSubgroup K s = K := by
  ext x
  change x ∈ conjugateClosedSubgroup K s ↔ x ∈ K
  rw [conjugateClosedSubgroup_mem]
  constructor
  · intro hx
    have hmem :=
      K.mul_mem (K.mul_mem (K.inv_mem hs) hx) hs
    change x ∈ K.toSubgroup
    simpa [mul_assoc] using hmem
  · intro hx
    exact K.mul_mem (K.mul_mem hs hx) (K.inv_mem hs)

/-- Conjugating both endpoints of a finite abelian extension produces
the actual conjugate finite abelian extension. -/
def conjugateFiniteAbelianSubextension
    (L : FiniteAbelianSubextension K) (s : G) :
    FiniteAbelianSubextension (conjugateClosedSubgroup K s) where
  toFiniteGaloisExtension :=
    { field := conjugateClosedSubgroup L.field s
      below := conjugateClosedSubgroup_mono L.below s
      normal := by
        let :
            (CyclicCohomology.extensionSubgroup K L.field L.below).Normal :=
          L.normal
        infer_instance
      finite := by
        let : Finite
            (K.toSubgroup ⧸
              CyclicCohomology.extensionSubgroup K L.field L.below) :=
          L.finite
        exact finite_conjugateExtension K L.field L.below s }
  commutative := by
    let : (CyclicCohomology.extensionSubgroup K L.field L.below).Normal :=
      L.normal
    let e :=
      finiteReciprocityNaturalityConjugation K L.field L.below s
    refine ⟨⟨?_⟩⟩
    intro x y
    obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    calc
      e x' * e y' = e (x' * y') := (map_mul e x' y').symm
      _ = e (y' * x') := congrArg e (L.commutative.is_comm.comm _ _)
      _ = e y' * e x' := map_mul e y' x'

@[simp]
theorem conjugateFiniteAbelianSubextension_field
    (L : FiniteAbelianSubextension K) (s : G) :
    (conjugateFiniteAbelianSubextension L s).field =
      conjugateClosedSubgroup L.field s :=
  rfl

/-- Two successive finite abelian extensions form a finite Galois extension
over the original base when the top-field subgroup is stable under conjugation
by every element of the base subgroup. -/
def galoisSubextensionOfConjugateStableAbelianTower
    (L : FiniteAbelianSubextension K)
    (M : FiniteAbelianSubextension L.field)
    (hstable : ∀ s : K.toSubgroup,
      conjugateClosedSubgroup M.field s.1 = M.field) :
    FiniteGaloisSubextension K where
  field := M.field
  below := M.below.trans L.below
  normal := by
    refine Subgroup.Normal.mk ?_
    intro q hq r
    apply
      (mem_extensionSubgroup_iff
        K M.field (M.below.trans L.below) _).2
    have hqM : (q : G) ∈ M.field :=
      (mem_extensionSubgroup_iff
        K M.field (M.below.trans L.below) q).1 hq
    have hqConj :
        (q : G) ∈ conjugateClosedSubgroup M.field (r : G) := by
      rw [hstable r]
      exact hqM
    exact
      (conjugateClosedSubgroup_mem M.field (r : G) (q : G)).1 hqConj
  finite := by
    let : Finite
        (L.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup L.field M.field M.below) :=
      M.finite
    let : Finite
        (K.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup K L.field L.below) :=
      L.finite
    exact
      FiniteGaloisSubextension.finite_extension_trans M.below L.below

@[simp]
theorem galoisSubextensionOfConjugateStableAbelianTower_field
    (L : FiniteAbelianSubextension K)
    (M : FiniteAbelianSubextension L.field)
    (hstable : ∀ s : K.toSubgroup,
      conjugateClosedSubgroup M.field s.1 = M.field) :
    (galoisSubextensionOfConjugateStableAbelianTower
      L M hstable).field = M.field :=
  rfl

end Conjugation

section MaximalAbelianIntermediate

variable [IsTopologicalGroup G]

/-- The intermediate field fixed by the commutator of a finite Galois
extension, bundled as the actual maximal finite abelian subextension. -/
def maximalAbelianSubextension
    (P : FiniteGaloisSubextension K) :
    FiniteAbelianSubextension K :=
  FiniteGaloisSubextension.intermediateFiniteAbelianOfCommutatorLe
    P (commutator P.extensionQuotient) le_rfl

@[simp]
theorem maximalAbelianSubextension_field
    (P : FiniteGaloisSubextension K) :
    (maximalAbelianSubextension P).field =
      P.abelianIntermediateField :=
  FiniteGaloisSubextension.intermediateFiniteAbelianOfCommutatorLe_field
    P (commutator P.extensionQuotient) le_rfl

/-- Every finite abelian intermediate extension of a finite Galois
extension is contained in the commutator-fixed intermediate field.

In subgroup order the displayed inclusion is reversed: the subgroup
representing the maximal abelian intermediate field lies inside the
subgroup representing the given abelian intermediate field. -/
theorem abelianIntermediateField_le_of_finiteAbelianIntermediate
    (P : FiniteGaloisSubextension K)
    (L : FiniteAbelianSubextension K)
    (hPL : P.field.toSubgroup ≤ L.field.toSubgroup) :
    P.abelianIntermediateField.toSubgroup ≤
      L.field.toSubgroup := by
  let :
      (CyclicCohomology.extensionSubgroup K P.field P.below).Normal :=
    P.normal
  let :
      (CyclicCohomology.extensionSubgroup K L.field L.below).Normal :=
    L.normal
  let restriction :
      P.extensionQuotient →* L.extensionQuotient :=
    abstractReciprocityRestriction
      K L.field P.field hPL L.below
  intro x hx
  change
    x ∈
      P.intermediateField
        (commutator P.extensionQuotient) at hx
  rcases hx with ⟨k, hk, rfl⟩
  have hkcomm :
      P.extensionQuotientMk k ∈
        commutator P.extensionQuotient :=
    (P.mem_intermediateSubgroup_iff
      (commutator P.extensionQuotient) k).1 hk
  have hrestriction :
      restriction (P.extensionQuotientMk k) = 1 :=
    Group.Abelianization.commutator_le_ker restriction hkcomm
  change
    (QuotientGroup.mk k :
      K.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup K L.field L.below) = 1
    at hrestriction
  exact
    (mem_extensionSubgroup_iff K L.field L.below k).1
      ((QuotientGroup.eq_one_iff k).1 hrestriction)

/-- In field order, every finite abelian intermediate extension lies below
the maximal abelian subextension cut out by the commutator. -/
theorem finiteAbelianIntermediate_le_maximalAbelianSubextension
    (P : FiniteGaloisSubextension K)
    (L : FiniteAbelianSubextension K)
    (hPL : P.field.toSubgroup ≤ L.field.toSubgroup) :
    L ≤ maximalAbelianSubextension P := by
  change (maximalAbelianSubextension P).field.toSubgroup ≤ L.field.toSubgroup
  rw [maximalAbelianSubextension_field]
  exact abelianIntermediateField_le_of_finiteAbelianIntermediate P L hPL

end MaximalAbelianIntermediate

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.FinitePadicCyclicData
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
# Finite p-adic cyclic data for local-global Artin compatibility

This module packages the simultaneous finite-quotient and cyclotomic
coordinates and the corresponding abstract auxiliary subextension.
-/

open scoped IsMulCommutative NumberField
open NumberField
open IdeleGroup RelativeIdeleGroup
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open CyclicCohomology
open KummerTheory ClassFormation

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

local instance (p : Nat.Primes) : Fact p.1.Prime :=
  ⟨p.2⟩

local instance numberFieldTowerExtensionNormal :
    (extensionSubgroup
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).Normal :=
  numberFieldTowerExtensionSubgroup_normal K L

local instance finitePadicTowerExtensionQuotientFinite :
    Finite
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
        extensionSubgroup
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
  numberFieldTowerExtensionQuotient_finite K L

noncomputable local instance numberFieldTowerExtensionQuotientIsMulCommutative :
    IsMulCommutative
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
        extensionSubgroup
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) := by
  let e :
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
          extensionSubgroup
            (numberFieldTowerBaseSubgroup K L)
            (numberFieldTowerTopSubgroup L)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) ≃*
        Gal(L / K) :=
    numberFieldTowerExtensionQuotientEquivGaloisGroup K L
  exact
    { is_comm :=
        ⟨fun x y => by
          apply e.injective
          rw [map_mul, map_mul]
          exact
            (inferInstance :
              IsMulCommutative (Gal(L / K))).is_comm.comm
                (e x) (e y)⟩ }

local instance numberFieldTowerBaseSubgroupCompactSpace :
    CompactSpace
      (numberFieldTowerBaseSubgroup K L).toSubgroup :=
  isCompact_iff_compactSpace.mp
    (numberFieldTowerBaseSubgroup K L).isClosed'.isCompact

/-- Inclusion of a subgroup equipped with its subtype topology. -/
 def continuousSubgroupSubtype
    {A : Type*} [Group A] [TopologicalSpace A]
    (H : Subgroup A) : H →ₜ* A where
  toMonoidHom := H.subtype
  continuous_toFun := continuous_subtype_val

/-- The finite quotient coordinate on the compatible embedded copy of
the absolute Galois group of `K`. -/
noncomputable def numberFieldTowerFiniteQuotientCoordinate :
    (numberFieldTowerBaseSubgroup K L).toSubgroup →ₜ*
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
        extensionSubgroup
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) := by
  let N :=
    extensionSubgroup
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  exact
    { toMonoidHom := QuotientGroup.mk' N
      continuous_toFun := QuotientGroup.continuous_mk }

/-- The genuine `p`-adic cyclotomic degree on the rational absolute
Galois group. -/
noncomputable def rationalSeparableClosurePadicCyclotomicDegree
    (p : Nat.Primes) :
    Gal(SeparableClosure ℚ / ℚ) →ₜ*
      Multiplicative ℤ_[p.1] :=
  (rationalCyclotomicPadicCoordinate p).comp
    rationalAbsoluteGaloisRestrictionToCyclotomicZHat

/-- The kernel of the absolute `p`-adic cyclotomic degree is exactly
the fixing subgroup of the actual `p`-primary cyclotomic field in the
rational separable closure. -/
theorem rationalSeparableClosurePadicCyclotomicDegree_ker
    (p : Nat.Primes) :
    (rationalSeparableClosurePadicCyclotomicDegree
        p).toMonoidHom.ker =
      (rationalCyclotomicPadicField p).fixingSubgroup := by
  let : Algebra ℚ rationalCyclotomicZHatField :=
    rationalCyclotomicZHatField.algebra'
  let : @Normal ℚ rationalCyclotomicZHatField _ _
      rationalCyclotomicZHatField.algebra' :=
    rationalCyclotomicZHatField_normal
  let E :=
    rationalCyclotomicPadicFieldWithinZHat p
  ext σ
  change
    rationalCyclotomicPadicCoordinate p
        (rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ) =
      1 ↔
    σ ∈ (IntermediateField.lift E).fixingSubgroup
  constructor
  · intro hσ
    have hr :
        rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ ∈
          E.fixingSubgroup := by
      rw [
        rationalCyclotomicPadicFieldWithinZHat_fixingSubgroup]
      exact hσ
    refine (IntermediateField.mem_fixingSubgroup_iff
      (IntermediateField.lift E) σ).2 ?_
    intro x hx
    let xC : rationalCyclotomicZHatField :=
      ⟨x, IntermediateField.lift_le E hx⟩
    have hxE : xC ∈ E :=
      (IntermediateField.mem_lift xC).1 hx
    have hfix :
        (rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ) xC =
          xC :=
      (IntermediateField.mem_fixingSubgroup_iff
        E
          (rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ)).1 hr xC hxE
    calc
      σ x =
          algebraMap rationalCyclotomicZHatField (SeparableClosure ℚ)
            ((rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ) xC) := by
              exact
                (AlgEquiv.restrictNormal_commutes
                  σ rationalCyclotomicZHatField xC).symm
      _ = algebraMap rationalCyclotomicZHatField
            (SeparableClosure ℚ) xC := by
            rw [hfix]
      _ = x := rfl
  · intro hσ
    have hr :
        rationalAbsoluteGaloisRestrictionToCyclotomicZHat σ ∈
          E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply Subtype.ext
      have hfix :
          σ x.1 = x.1 :=
        (IntermediateField.mem_fixingSubgroup_iff
          (IntermediateField.lift E) σ).1 hσ x.1
            ((IntermediateField.mem_lift x).2 hx)
      exact
        (AlgEquiv.restrictNormal_commutes
          σ rationalCyclotomicZHatField x).trans hfix
    rw [
      rationalCyclotomicPadicFieldWithinZHat_fixingSubgroup]
      at hr
    exact hr

/-- The genuine rational cyclotomic `p`-adic degree restricted to the
compatible embedded copy of the absolute Galois group of `K`. -/
noncomputable def numberFieldTowerBaseSubgroupPadicCyclotomicDegree
    (p : Nat.Primes) :
    (numberFieldTowerBaseSubgroup K L).toSubgroup →ₜ*
      Multiplicative ℤ_[p.1] :=
  (rationalSeparableClosurePadicCyclotomicDegree p).comp
    (continuousSubgroupSubtype
      (numberFieldTowerBaseSubgroup K L).toSubgroup)

/-- The simultaneous finite-extension and cyclotomic `p`-adic
coordinate on the compatible absolute Galois group of `K`. -/
noncomputable def numberFieldTowerFinitePadicCoordinate
    (p : Nat.Primes) :
    (numberFieldTowerBaseSubgroup K L).toSubgroup →ₜ*
      (((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
          extensionSubgroup
            (numberFieldTowerBaseSubgroup K L)
            (numberFieldTowerTopSubgroup L)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) ×
        Multiplicative ℤ_[p.1]) := by
  let finiteCoordinate :=
    numberFieldTowerFiniteQuotientCoordinate
      (K := K) (L := L)
  let padicDegree :=
    numberFieldTowerBaseSubgroupPadicCyclotomicDegree
      (K := K) (L := L) p
  exact
    { toFun := fun τ =>
        (finiteCoordinate τ, padicDegree τ)
      map_one' := by
        simp only [map_one]
        rfl
      map_mul' := by
        intro σ τ
        simp only [map_mul, Prod.mul_def]
      continuous_toFun :=
        finiteCoordinate.continuous_toFun.prodMk
          padicDegree.continuous_toFun }

/-- The actual image of the simultaneous finite and `p`-adic
cyclotomic coordinate, as a closed subgroup of the product. -/
noncomputable def numberFieldTowerFinitePadicImage
    (p : Nat.Primes) :
    ClosedSubgroup
      (((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
          extensionSubgroup
            (numberFieldTowerBaseSubgroup K L)
            (numberFieldTowerTopSubgroup L)
            (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) ×
        Multiplicative ℤ_[p.1]) := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let N :=
    extensionSubgroup
      H
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  letI extensionSubgroupClosed : IsClosed (N : Set H.toSubgroup) :=
    extensionSubgroup_isClosed
      H
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  let coordinate :=
    numberFieldTowerFinitePadicCoordinate
      (K := K) (L := L) p
  refine
    { toSubgroup := coordinate.toMonoidHom.range
      isClosed' := ?_ }
  change IsClosed (Set.range coordinate)
  exact
    (isCompact_range coordinate.continuous_toFun).isClosed

/-- The `p`-adic degree on the actual simultaneous-coordinate image is
its second projection. -/
noncomputable def numberFieldTowerFinitePadicImageDegree
    (p : Nat.Primes) :
    (numberFieldTowerFinitePadicImage
        (K := K) (L := L) p).toSubgroup →ₜ*
      Multiplicative ℤ_[p.1] := by
  exact
    { toFun := fun z => z.1.2
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun :=
        continuous_snd.comp continuous_subtype_val }

/-- The kernel of the `p`-adic degree on the simultaneous-coordinate
image is finite: its first projection injects it into the finite
Galois quotient. -/
theorem numberFieldTowerFinitePadicImageDegree_ker_finite
    (p : Nat.Primes) :
    Finite
      (numberFieldTowerFinitePadicImageDegree
        (K := K) (L := L) p).toMonoidHom.ker := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let N :=
    extensionSubgroup
      H
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  let Q := H.toSubgroup ⧸ N
  let degree :=
    numberFieldTowerFinitePadicImageDegree
      (K := K) (L := L) p
  let first :
      degree.toMonoidHom.ker → Q :=
    fun z => z.1.1.1
  apply Finite.of_injective first
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact hxy
  · have hx : x.1.1.2 = 1 := x.2
    have hy : y.1.1.2 = 1 := y.2
    exact hx.trans hy.symm

/-- The simultaneous coordinate with codomain restricted to its actual
closed image. -/
noncomputable def numberFieldTowerFinitePadicRangeRestriction
    (p : Nat.Primes) :
    (numberFieldTowerBaseSubgroup K L).toSubgroup →ₜ*
      (numberFieldTowerFinitePadicImage
        (K := K) (L := L) p).toSubgroup := by
  let coordinate :=
    numberFieldTowerFinitePadicCoordinate
      (K := K) (L := L) p
  exact
    { toMonoidHom := coordinate.toMonoidHom.rangeRestrict
      continuous_toFun :=
        coordinate.continuous_toFun.subtype_mk
          (fun τ => ⟨τ, rfl⟩) }

/-- The degree projection of the restricted simultaneous coordinate is the
original cyclotomic degree.  Keeping this pointwise boundary avoids unfolding
the closed-image package in downstream proofs. -/
theorem numberFieldTowerFinitePadicImageDegree_rangeRestriction_apply
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    numberFieldTowerFinitePadicImageDegree
        (K := K) (L := L) p
        (numberFieldTowerFinitePadicRangeRestriction
          (K := K) (L := L) p τ) =
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
        (K := K) (L := L) p τ :=
  rfl

/-- Restriction to the actual simultaneous-coordinate image is
surjective. -/
theorem numberFieldTowerFinitePadicRangeRestriction_surjective
    (p : Nat.Primes) :
    Function.Surjective
      (numberFieldTowerFinitePadicRangeRestriction
        (K := K) (L := L) p) := by
  exact
    (numberFieldTowerFinitePadicCoordinate
      (K := K) (L := L) p).toMonoidHom.rangeRestrict_surjective

/-- The inverse image in the compatible absolute Galois group of the
closed cyclic subgroup generated by one simultaneous finite/`p`-adic
coordinate. -/
noncomputable def numberFieldTowerFinitePadicCyclicPreimage
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    ClosedSubgroup
      (numberFieldTowerBaseSubgroup K L).toSubgroup := by
  let rangeRestriction :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p
  let γ :=
    rangeRestriction τ
  let Γ :=
    ClassFormation.padicCyclicClosure γ
  exact
    { toSubgroup :=
        Γ.toSubgroup.comap
          rangeRestriction.toMonoidHom
      isClosed' :=
        Γ.isClosed'.preimage
          rangeRestriction.continuous_toFun }

/-- The simultaneous finite/cyclotomic coordinate has abelian image,
so the inverse image of the closed cyclic subgroup generated by one
coordinate is normal in the compatible absolute Galois group of `K`.

Consequently, the auxiliary fixed field constructed below is Galois
over the embedded copy of `K`, as in the field diagram of the
finite-place reduction. -/
theorem numberFieldTowerFinitePadicCyclicPreimage_normal
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    (numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ).toSubgroup.Normal := by
  let P :=
    numberFieldTowerFinitePadicImage
      (K := K) (L := L) p
  let rangeRestriction :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p
  let γ : P.toSubgroup :=
    rangeRestriction τ
  let Γ :=
    ClassFormation.padicCyclicClosure γ
  change
    (Γ.toSubgroup.comap
      rangeRestriction.toMonoidHom).Normal
  exact
    Γ.toSubgroup.normal_of_isMulCommutative.comap
      rangeRestriction.toMonoidHom

/-- A lift with nontrivial `p`-adic degree generates an open cyclic
preimage in the compatible absolute Galois group. -/
theorem numberFieldTowerFinitePadicCyclicPreimage_isOpen
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (hτ :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ ≠
        1) :
    IsOpen
      ((numberFieldTowerFinitePadicCyclicPreimage
          (K := K) (L := L) p τ :
        ClosedSubgroup
          (numberFieldTowerBaseSubgroup K L).toSubgroup) :
        Set (numberFieldTowerBaseSubgroup K L).toSubgroup) := by
  let P :=
    numberFieldTowerFinitePadicImage
      (K := K) (L := L) p
  let rangeRestriction :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p
  let degree :=
    numberFieldTowerFinitePadicImageDegree
      (K := K) (L := L) p
  let : CompactSpace P.toSubgroup :=
    isCompact_iff_compactSpace.mp P.isClosed'.isCompact
  let γ : P.toSubgroup :=
    rangeRestriction τ
  let finiteDegreeKernel : Finite degree.toMonoidHom.ker :=
    numberFieldTowerFinitePadicImageDegree_ker_finite
      (K := K) (L := L) p
  have hγ : degree γ ≠ 1 := by
    simpa only [degree, γ, rangeRestriction,
      numberFieldTowerFinitePadicImageDegree_rangeRestriction_apply] using hτ
  have hΓ :
      IsOpen
        ((ClassFormation.padicCyclicClosure γ :
            Subgroup P.toSubgroup) :
          Set P.toSubgroup) :=
    ClassFormation.padicCyclicClosure_isOpen_of_degree_ne_one
      p.1 degree γ hγ
  exact
    hΓ.preimage rangeRestriction.continuous_toFun

/-- For a lift whose finite coordinate is `p`-primary and whose
cyclotomic degree is a positive integer, the `p`-adic degree is
injective on its actual closed cyclic image. -/
theorem numberFieldTowerFinitePadicCyclicImageDegree_injective
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (n : ℕ) (hn : 0 < n)
    (hdegree :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ =
        (Multiplicative.ofAdd (1 : ℤ_[p.1])) ^ n)
    (hprimary :
      numberFieldTowerFiniteQuotientCoordinate
          (K := K) (L := L) τ ∈
        CommGroup.primaryComponent
          ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
            extensionSubgroup
              (numberFieldTowerBaseSubgroup K L)
              (numberFieldTowerTopSubgroup L)
              (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
          p.1) :
    let P :=
      numberFieldTowerFinitePadicImage
        (K := K) (L := L) p
    let γ : P.toSubgroup :=
      numberFieldTowerFinitePadicRangeRestriction
        (K := K) (L := L) p τ
    Function.Injective
      (((numberFieldTowerFinitePadicImageDegree
          (K := K) (L := L) p).comp
        (continuousSubgroupSubtype
          (ClassFormation.padicCyclicClosure γ).toSubgroup)) :
        ClassFormation.padicCyclicClosure γ →
          Multiplicative ℤ_[p.1]) := by
  dsimp only
  let H :=
    numberFieldTowerBaseSubgroup K L
  let T :=
    numberFieldTowerTopSubgroup L
  let N :=
    extensionSubgroup H T
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  let Q := H.toSubgroup ⧸ N
  let P :=
    numberFieldTowerFinitePadicImage
      (K := K) (L := L) p
  let γ : P.toSubgroup :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p τ
  let finiteProjection :
      P.toSubgroup →ₜ* Q :=
    { toFun := fun z => z.1.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun :=
        continuous_fst.comp continuous_subtype_val }
  let degree :=
    numberFieldTowerFinitePadicImageDegree
      (K := K) (L := L) p
  let extensionSubgroupClosed : IsClosed (N : Set H.toSubgroup) :=
    extensionSubgroup_isClosed H T
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  let extensionSubgroupFiniteIndex : N.FiniteIndex :=
    N.finiteIndex_of_finite_quotient
  let quotientDiscreteTopology : DiscreteTopology Q :=
    QuotientGroup.discreteTopology
      (N.isOpen_of_isClosed_of_finiteIndex
        extensionSubgroupClosed)
  obtain ⟨m, hm⟩ := hprimary
  apply
    ClassFormation.padicCyclicClosure_degree_injective_of_primePower_finiteCoordinate
        p.1 finiteProjection degree
        (γ := γ) (m := m) (n := n)
  · intro x y hxy
    apply Subtype.ext
    exact hxy
  · exact hn
  · exact hm
  · exact hdegree

/-- On a positive-degree lift with `p`-primary finite coordinate, the
intersection of its cyclic preimage with the cyclotomic `p`-adic
kernel already fixes `L`. -/
theorem
    numberFieldTowerFinitePadicCyclicPreimage_inf_padicKernel_le_extensionSubgroup
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (n : ℕ) (hn : 0 < n)
    (hdegree :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ =
        (Multiplicative.ofAdd (1 : ℤ_[p.1])) ^ n)
    (hprimary :
      numberFieldTowerFiniteQuotientCoordinate
          (K := K) (L := L) τ ∈
        CommGroup.primaryComponent
          ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
            extensionSubgroup
              (numberFieldTowerBaseSubgroup K L)
              (numberFieldTowerTopSubgroup L)
              (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
          p.1) :
    (numberFieldTowerFinitePadicCyclicPreimage
          (K := K) (L := L) p τ).toSubgroup ⊓
        (numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p).toMonoidHom.ker ≤
      extensionSubgroup
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L) := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let T :=
    numberFieldTowerTopSubgroup L
  let N :=
    extensionSubgroup H T
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  let P :=
    numberFieldTowerFinitePadicImage
      (K := K) (L := L) p
  let rangeRestriction :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p
  let γ : P.toSubgroup :=
    rangeRestriction τ
  let Γ :=
    ClassFormation.padicCyclicClosure γ
  let degree :=
    numberFieldTowerFinitePadicImageDegree
      (K := K) (L := L) p
  have hinjective :=
    numberFieldTowerFinitePadicCyclicImageDegree_injective
      (K := K) (L := L) p τ n hn hdegree hprimary
  intro u hu
  let z : Γ.toSubgroup :=
    ⟨rangeRestriction u, hu.1⟩
  have hz : z = 1 := by
    apply hinjective
    change
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p u =
        1
    exact hu.2
  have hfinite :
      numberFieldTowerFiniteQuotientCoordinate
          (K := K) (L := L) u =
        1 := by
    have hzfinite :=
      congrArg (fun w : Γ.toSubgroup => w.1.1.1) hz
    exact hzfinite
  exact
    (QuotientGroup.eq_one_iff (N := N) u).mp hfinite

/-- The cyclic preimage, embedded back into the rational absolute
Galois group.  Its fixed field is the concrete auxiliary number field
used in the finite-place reduction. -/
noncomputable def numberFieldTowerFinitePadicCyclicFixedSubgroup
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    ClosedSubgroup (Gal(SeparableClosure ℚ / ℚ)) := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  exact
    { toSubgroup :=
        U.toSubgroup.map H.toSubgroup.subtype
      isClosed' := by
        change
          IsClosed
            (Subtype.val ''
              (U : Set H.toSubgroup))
        exact
          H.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap
            (U : Set H.toSubgroup) U.isClosed' }

/-- The distinguished simultaneous finite/cyclotomic lift itself lies
in the auxiliary subgroup whose fixed field is used for descent. -/
theorem numberFieldTowerFinitePadicCyclicFixedSubgroup_generator_mem
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    (τ : Gal(SeparableClosure ℚ / ℚ)) ∈
      (numberFieldTowerFinitePadicCyclicFixedSubgroup
        (K := K) (L := L) p τ).toSubgroup := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let rangeRestriction :=
    numberFieldTowerFinitePadicRangeRestriction
      (K := K) (L := L) p
  let γ :=
    rangeRestriction τ
  let Γ :=
    ClassFormation.padicCyclicClosure γ
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  change
    (τ : Gal(SeparableClosure ℚ / ℚ)) ∈
      U.toSubgroup.map H.toSubgroup.subtype
  refine ⟨τ, ?_, rfl⟩
  change rangeRestriction τ ∈ Γ.toSubgroup
  exact
    (ClassFormation.padicCyclicClosureGenerator γ).2

/-- The auxiliary cyclic fixed subgroup lies in the subgroup fixing
the compatible embedded copy of `K`. -/
theorem numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    (numberFieldTowerFinitePadicCyclicFixedSubgroup
          (K := K) (L := L) p τ).toSubgroup ≤
      (numberFieldTowerBaseSubgroup K L).toSubgroup := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  rintro _ ⟨u, _, rfl⟩
  exact u.2

/-- The auxiliary fixed field is Galois over the compatible embedded
copy of `K`.  On subgroup coordinates this is normality of the
embedded cyclic-preimage subgroup inside the base fixing subgroup. -/
theorem
    numberFieldTowerFinitePadicCyclicFixedSubgroup_extension_normal
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    (extensionSubgroup
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerFinitePadicCyclicFixedSubgroup
        (K := K) (L := L) p τ)
      (numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
        (K := K) (L := L) p τ)).Normal := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  let S :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup
      (K := K) (L := L) p τ
  let hSH :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
      (K := K) (L := L) p τ
  have hU : U.toSubgroup.Normal :=
    numberFieldTowerFinitePadicCyclicPreimage_normal
      (K := K) (L := L) p τ
  have hext :
      extensionSubgroup H S hSH =
        U.toSubgroup := by
    ext u
    rw [mem_extensionSubgroup_iff]
    change
      u.1 ∈ U.toSubgroup.map H.toSubgroup.subtype ↔
        u ∈ U.toSubgroup
    constructor
    · rintro ⟨z, hz, hzu⟩
      have hzu' : z = u :=
        Subtype.ext hzu
      exact hzu' ▸ hz
    · intro hu
      exact ⟨u, hu, rfl⟩
  exact hext.symm ▸ hU

/-- The relative subgroup defined by the ambient auxiliary fixed
subgroup is exactly the original cyclic preimage inside the compatible
absolute Galois group of `K`. -/
theorem
    numberFieldTowerFinitePadicCyclicFixedSubgroup_extensionSubgroup
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    extensionSubgroup
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerFinitePadicCyclicFixedSubgroup
          (K := K) (L := L) p τ)
        (numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
          (K := K) (L := L) p τ) =
      (numberFieldTowerFinitePadicCyclicPreimage
        (K := K) (L := L) p τ).toSubgroup := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  ext u
  rw [mem_extensionSubgroup_iff]
  change
    u.1 ∈ U.toSubgroup.map H.toSubgroup.subtype ↔
      u ∈ U.toSubgroup
  constructor
  · rintro ⟨z, hz, hzu⟩
    have hzu' : z = u :=
      Subtype.ext hzu
    exact hzu' ▸ hz
  · intro hu
    exact ⟨u, hu, rfl⟩

/-- Ambient form of the kernel-intersection statement. -/
theorem
    numberFieldTowerFinitePadicCyclicFixedSubgroup_inf_absolutePadicKernel_le_topSubgroup
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (n : ℕ) (hn : 0 < n)
    (hdegree :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ =
        (Multiplicative.ofAdd (1 : ℤ_[p.1])) ^ n)
    (hprimary :
      numberFieldTowerFiniteQuotientCoordinate
          (K := K) (L := L) τ ∈
        CommGroup.primaryComponent
          ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
            extensionSubgroup
              (numberFieldTowerBaseSubgroup K L)
              (numberFieldTowerTopSubgroup L)
              (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
          p.1) :
    (numberFieldTowerFinitePadicCyclicFixedSubgroup
          (K := K) (L := L) p τ).toSubgroup ⊓
        (rationalSeparableClosurePadicCyclotomicDegree
          p).toMonoidHom.ker ≤
      (numberFieldTowerTopSubgroup L).toSubgroup := by
  let T :=
    numberFieldTowerTopSubgroup L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  have hrelative :=
    numberFieldTowerFinitePadicCyclicPreimage_inf_padicKernel_le_extensionSubgroup
      (K := K) (L := L) p τ n hn hdegree hprimary
  intro σ hσ
  obtain ⟨u, huU, huσ⟩ := hσ.1
  have huDegree :
      u ∈
        (numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p).toMonoidHom.ker := by
    change
      rationalSeparableClosurePadicCyclotomicDegree
          p u.1 =
        1
    calc
      rationalSeparableClosurePadicCyclotomicDegree p u.1 =
          rationalSeparableClosurePadicCyclotomicDegree p σ :=
        congrArg
          (rationalSeparableClosurePadicCyclotomicDegree p) huσ
      _ = 1 := hσ.2
  have huN :=
    hrelative ⟨huU, huDegree⟩
  change σ ∈ T.toSubgroup
  exact huσ ▸ huN

/-- A nonzero-degree cyclic lift cuts out an open subgroup of the
rational absolute Galois group. -/
theorem numberFieldTowerFinitePadicCyclicFixedSubgroup_isOpen
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (hτ :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ ≠
        1) :
    IsOpen
      ((numberFieldTowerFinitePadicCyclicFixedSubgroup
          (K := K) (L := L) p τ :
        ClosedSubgroup
          (Gal(SeparableClosure ℚ / ℚ))) :
        Set (Gal(SeparableClosure ℚ / ℚ))) := by
  let H :=
    numberFieldTowerBaseSubgroup K L
  let U :=
    numberFieldTowerFinitePadicCyclicPreimage
      (K := K) (L := L) p τ
  change
    IsOpen
      (Subtype.val '' (U : Set H.toSubgroup))
  exact
    (numberFieldTowerBaseSubgroup_isOpen K L).isOpenMap_subtype_val
      (U : Set H.toSubgroup)
      (numberFieldTowerFinitePadicCyclicPreimage_isOpen
        (K := K) (L := L) p τ hτ)

/-- The auxiliary cyclic fixed subgroup as a genuine finite Galois
subextension of the compatible abstract field attached to `K`. -/
noncomputable def
    numberFieldTowerFinitePadicCyclicGaloisSubextension
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (hτ :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ ≠
        1) :
    FiniteGaloisSubextension
      (numberFieldTowerBaseSubgroup K L) where
  field :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup
      (K := K) (L := L) p τ
  below :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
      (K := K) (L := L) p τ
  normal :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup_extension_normal
      (K := K) (L := L) p τ
  finite := by
    rw [
      numberFieldTowerFinitePadicCyclicFixedSubgroup_extensionSubgroup
        (K := K) (L := L) p τ]
    exact
      Subgroup.quotient_finite_of_isOpen
        (numberFieldTowerFinitePadicCyclicPreimage
          (K := K) (L := L) p τ).toSubgroup
        (numberFieldTowerFinitePadicCyclicPreimage_isOpen
          (K := K) (L := L) p τ hτ)

/-- The auxiliary fixed subgroup, with its absolute finite-index
witness, as the finite abstract field used by fixed-field global
reciprocity. -/
noncomputable def numberFieldTowerFinitePadicAuxiliaryAbstractField
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (hτ :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ ≠
        1) :
    FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  ((numberFieldTowerFinitePadicCyclicGaloisSubextension
      (K := K) (L := L) p τ hτ).toFiniteAbstractFieldExtension
    (K := numberFieldTowerFiniteAbstractField K L)).field

/-- Base change of `L / K` to the auxiliary cyclic fixed field.  Its
top subgroup is the intersection of the auxiliary fixing subgroup
with the subgroup fixing `L`, hence its concrete top field is the
auxiliary compositum with `L`. -/
noncomputable def
    numberFieldTowerFinitePadicAuxiliaryCompositumSubextension
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup) :
    FiniteAbelianSubextension
      (numberFieldTowerFinitePadicCyclicFixedSubgroup
        (K := K) (L := L) p τ) :=
  (numberFieldTowerFiniteAbelianSubextension K L).baseChange
    (numberFieldTowerFinitePadicCyclicFixedSubgroup
      (K := K) (L := L) p τ)
    (numberFieldTowerFinitePadicCyclicFixedSubgroup_le_baseSubgroup
      (K := K) (L := L) p τ)

/-- The auxiliary compositum is unramified for the genuine
cyclotomic degree datum.  The proof is the key `p`-primary
intersection: full cyclotomic inertia lies in every `p`-adic
cyclotomic kernel, and the latter intersection already fixes `L`. -/
theorem
    numberFieldTowerFinitePadicAuxiliaryCompositumSubextension_isUnramified
    (p : Nat.Primes)
    (τ : (numberFieldTowerBaseSubgroup K L).toSubgroup)
    (n : ℕ) (hn : 0 < n)
    (hdegree :
      numberFieldTowerBaseSubgroupPadicCyclotomicDegree
          (K := K) (L := L) p τ =
        (Multiplicative.ofAdd (1 : ℤ_[p.1])) ^ n)
    (hprimary :
      numberFieldTowerFiniteQuotientCoordinate
          (K := K) (L := L) τ ∈
        CommGroup.primaryComponent
          ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
            extensionSubgroup
              (numberFieldTowerBaseSubgroup K L)
              (numberFieldTowerTopSubgroup L)
              (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
          p.1) :
    (numberFieldTowerFinitePadicAuxiliaryCompositumSubextension
        (K := K) (L := L) p τ).toFiniteGaloisExtension.IsUnramified
      rationalCyclotomicDegreeData := by
  let : Algebra ℚ rationalCyclotomicZHatField :=
    rationalCyclotomicZHatField.algebra'
  let : @Normal ℚ rationalCyclotomicZHatField _ _
      rationalCyclotomicZHatField.algebra' :=
    rationalCyclotomicZHatField_normal
  let S :=
    numberFieldTowerFinitePadicCyclicFixedSubgroup
      (K := K) (L := L) p τ
  let T :=
    numberFieldTowerTopSubgroup L
  let P :=
    numberFieldTowerFinitePadicAuxiliaryCompositumSubextension
      (K := K) (L := L) p τ
  apply
    (P.toFiniteGaloisExtension.isUnramified_iff_inertia_le
      rationalCyclotomicDegreeData).2
  intro σ hσ
  change σ ∈ S.toSubgroup ⊓ T.toSubgroup
  refine ⟨hσ.1, ?_⟩
  apply
    numberFieldTowerFinitePadicCyclicFixedSubgroup_inf_absolutePadicKernel_le_topSubgroup
      (K := K) (L := L) p τ n hn hdegree hprimary
  refine ⟨hσ.1, ?_⟩
  change
    rationalSeparableClosurePadicCyclotomicDegree p σ =
      1
  have hdegreeOne :
      rationalCyclotomicZHatFieldGalEquivZHat
          (AlgEquiv.restrictNormalHom
            rationalCyclotomicZHatField σ) =
        1 := by
    exact hσ.2
  apply Multiplicative.toAdd.injective
  change
    zHatToPadicInt p
        (Multiplicative.toAdd
          (rationalCyclotomicZHatFieldGalEquivZHat
            (AlgEquiv.restrictNormalHom
              rationalCyclotomicZHatField σ))) =
      (0 : ℤ_[p.1])
  have hdegreeAdd :=
    congrArg Multiplicative.toAdd hdegreeOne
  change
    Multiplicative.toAdd
        (rationalCyclotomicZHatFieldGalEquivZHat
          (AlgEquiv.restrictNormalHom
            rationalCyclotomicZHatField σ)) =
      0 at hdegreeAdd
  rw [hdegreeAdd]
  exact map_zero (zHatToPadicInt p)

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldNaturality
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Naturality of the small Hilbert class field

An equivalence of number fields carries the small-Hilbert norm subgroup
exactly onto the small-Hilbert norm subgroup.  Consequently it induces the
canonical equivalence of the corresponding reciprocity quotients.  Transport
of ordinary ideal classes is obtained from this quotient equivalence and is
therefore compatible with the canonical quotient--class-group equivalences.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

/-- Supply the canonical commutativity used by both small-Hilbert quotients. -/
theorem smallHilbertNaturalityIdeleClassIsMulCommutative
    {F : Type*} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] smallHilbertNaturalityIdeleClassIsMulCommutative

variable
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M]

/-- Transport of ordinary idele classes along an equivalence of number
fields carries the small-Hilbert norm subgroup exactly onto the
small-Hilbert norm subgroup of the target. -/
theorem smallHilbertClassFieldNormSubgroup_map_ideleClassCongr
    (e : K ≃ₐ[ℚ] M) :
    (smallHilbertClassFieldNormSubgroup (K := K)).map
        (ideleClassCongr e).toMonoidHom =
      smallHilbertClassFieldNormSubgroup (K := M) := by
  simpa only [smallHilbertClassFieldNormSubgroup,
    IdeleGroup.ordinaryIdealClassSubgroup] using
    ordinaryIdealClassSubgroup_image_map_ideleClassCongr e

/-- The canonical equivalence of small-Hilbert reciprocity quotients induced
by an equivalence of number fields. -/
noncomputable def smallHilbertClassFieldQuotientCongr
    (e : K ≃ₐ[ℚ] M) :
    (IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K)) ≃*
      (IdeleClassGroup M ⧸
        smallHilbertClassFieldNormSubgroup (K := M)) :=
  QuotientGroup.congr
    (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup (K := M))
    (ideleClassCongr e)
    (smallHilbertClassFieldNormSubgroup_map_ideleClassCongr e)

/-- On representatives, the small-Hilbert quotient transport is induced by
the existing transport of ordinary idele classes. -/
@[simp]
theorem smallHilbertClassFieldQuotientCongr_mk
    (e : K ≃ₐ[ℚ] M)
    (c : IdeleClassGroup K) :
    smallHilbertClassFieldQuotientCongr e
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K)) c) =
      QuotientGroup.mk'
        (smallHilbertClassFieldNormSubgroup (K := M))
        (ideleClassCongr e c) :=
  rfl

/-- The canonical transport of ordinary ideal classes determined by the
small-Hilbert reciprocity quotient. -/
noncomputable def smallHilbertClassGroupCongr
    (e : K ≃ₐ[ℚ] M) :
    ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 M) :=
  (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).symm |>.trans
    ((smallHilbertClassFieldQuotientCongr e).trans
      (smallHilbertClassFieldQuotientEquivClassGroup
        (K := M)))

/-- Naturality of the canonical identification of the small-Hilbert
reciprocity quotient with the ordinary ideal class group. -/
@[simp]
theorem smallHilbertClassFieldQuotientEquivClassGroup_naturality
    (e : K ≃ₐ[ℚ] M)
    (q : IdeleClassGroup K ⧸
      smallHilbertClassFieldNormSubgroup (K := K)) :
    smallHilbertClassFieldQuotientEquivClassGroup
        (K := M)
        (smallHilbertClassFieldQuotientCongr e q) =
      smallHilbertClassGroupCongr e
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := K) q) := by
  simp [smallHilbertClassGroupCongr]

/-- Homomorphism form of naturality for the small-Hilbert
quotient--class-group identification. -/
theorem smallHilbertClassFieldQuotientEquivClassGroup_naturality_hom
    (e : K ≃ₐ[ℚ] M) :
    (smallHilbertClassFieldQuotientEquivClassGroup
        (K := M)).toMonoidHom.comp
        (smallHilbertClassFieldQuotientCongr
          (K := K) (M := M) e).toMonoidHom =
      (smallHilbertClassGroupCongr
        (K := K) (M := M) e).toMonoidHom.comp
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := K)).toMonoidHom := by
  ext q
  exact
    smallHilbertClassFieldQuotientEquivClassGroup_naturality
      (K := K) (M := M) e q

/-- On an idele representative, the induced transport of ordinary ideal
classes is the ideal class of the transported idele.  Thus the class-group
transport above is characterized by the actual idelic transport, rather than
by a choice of representatives in the quotient. -/
@[simp]
theorem smallHilbertClassGroupCongr_idealClass
    (e : K ≃ₐ[ℚ] M)
    (a : IdeleGroup K) :
    smallHilbertClassGroupCongr e
        (IdeleGroup.idealClass a) =
      IdeleGroup.idealClass (ideleCongr e a) := by
  let q :
      IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K) :=
    QuotientGroup.mk'
      (smallHilbertClassFieldNormSubgroup (K := K))
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a)
  calc
    smallHilbertClassGroupCongr e
          (IdeleGroup.idealClass a) =
        smallHilbertClassGroupCongr e
          (smallHilbertClassFieldQuotientEquivClassGroup
            (K := K) q) := by
              simp only [q,
                smallHilbertClassFieldQuotientEquivClassGroup_mk]
    _ =
        smallHilbertClassFieldQuotientEquivClassGroup
          (K := M)
          (smallHilbertClassFieldQuotientCongr e q) :=
      (smallHilbertClassFieldQuotientEquivClassGroup_naturality
        e q).symm
    _ = IdeleGroup.idealClass (ideleCongr e a) := by
      simp only [q, smallHilbertClassFieldQuotientCongr_mk,
        ideleClassCongr_mk,
        smallHilbertClassFieldQuotientEquivClassGroup_mk]

/-- Homomorphism form of naturality for ordinary ideal classes under the
small-Hilbert class-group transport. -/
theorem smallHilbertClassGroupCongr_naturality
    (e : K ≃ₐ[ℚ] M) :
    (smallHilbertClassGroupCongr e).toMonoidHom.comp
        (IdeleGroup.idealClass (K := K)) =
      (IdeleGroup.idealClass (K := M)).comp
        (ideleCongr e).toMonoidHom := by
  ext a
  exact smallHilbertClassGroupCongr_idealClass e a

end GlobalClassFields
end GlobalClassFieldTheory

end

end
