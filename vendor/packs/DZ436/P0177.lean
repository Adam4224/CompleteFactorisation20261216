-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0150
public import DZ436.P0058
public import Mathlib.FieldTheory.Galois.Abelian
public import DZ436.P0155
public import DZ436.P0134
public import DZ436.P0153
public import DZ436.P0166
public import DZ436.P0168
public import DZ436.P0173
public import DZ436.P0054
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import DZ436.P0132
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import DZ436.P0140
public import Mathlib.Analysis.Complex.Order
public import DZ436.P0162

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.NumberFieldComplexification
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
# Complexification of a number field

This module forms the actual compositum with the rational fourth-root field
and proves that restriction to the rational cyclotomic factor is faithful.
-/

open scoped Classical IsMulCommutative
open AlgebraicNumberTheory NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

attribute [local instance]
  rationalComplexificationCyclotomicField_isAbelianGalois

 def rationalComplexificationAmbientField :
    IntermediateField ℚ (SeparableClosure ℚ) := by
  letI : Algebra ℚ KummerTheory.rationalCyclotomicField :=
    DivisionRing.toRatAlgebra
  exact IntermediateField.lift rationalComplexificationCyclotomicField

 noncomputable def rationalComplexificationAmbientEquiv :
    rationalComplexificationCyclotomicField ≃ₐ[ℚ]
      rationalComplexificationAmbientField := by
  letI : Algebra ℚ KummerTheory.rationalCyclotomicField :=
    DivisionRing.toRatAlgebra
  exact IntermediateField.liftAlgEquiv
    rationalComplexificationCyclotomicField

variable (F : Type*) [Field F] [NumberField F]

/-- The actual compositum of the chosen copy of `F` with the rational
complexification field inside `SeparableClosure ℚ`. -/
def numberFieldComplexification :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  numberFieldInRationalSeparableClosure F ⊔
    rationalComplexificationAmbientField

@[reducible]
noncomputable local instance
    numberFieldComplexificationRationalAlgebra :
    Algebra ℚ (numberFieldComplexification F) :=
  (numberFieldComplexification F).algebra'

noncomputable instance numberFieldComplexification_finiteDimensional :
    FiniteDimensional ℚ (numberFieldComplexification F) := by
  let :
      FiniteDimensional ℚ
        rationalComplexificationAmbientField :=
    rationalComplexificationAmbientEquiv.toLinearEquiv.finiteDimensional
  exact
    IntermediateField.finiteDimensional_sup
      (numberFieldInRationalSeparableClosure F)
      rationalComplexificationAmbientField

noncomputable instance numberFieldComplexification_numberField :
    NumberField (numberFieldComplexification F) :=
  NumberField.of_module_finite ℚ (numberFieldComplexification F)

/-- The chosen embedding of `F` into its actual complexification. -/
noncomputable def numberFieldComplexificationEmbedding :
    F →ₐ[ℚ] numberFieldComplexification F :=
  (numberFieldSeparableClosureEmbedding F).codRestrict
    (numberFieldComplexification F).toSubalgebra
    (fun x =>
      (show numberFieldInRationalSeparableClosure F ≤
          numberFieldComplexification F from le_sup_left)
        (show numberFieldSeparableClosureEmbedding F x ∈
            numberFieldInRationalSeparableClosure F from
          (AlgHom.mem_fieldRange).mpr ⟨x, rfl⟩))

/-- The rational fourth-root cyclotomic field embedded into the
complexification of `F`. -/
noncomputable def rationalComplexificationCompositumEmbedding :
    rationalComplexificationCyclotomicField →ₐ[ℚ]
      numberFieldComplexification F :=
  (IntermediateField.inclusion le_sup_right).comp
    rationalComplexificationAmbientEquiv.toAlgHom

noncomputable instance numberFieldComplexification_algebra :
    Algebra F (numberFieldComplexification F) :=
  (numberFieldComplexificationEmbedding F).toRingHom.toAlgebra

/-- The scalar action belonging to the chosen embedding of `F` into its
complexification.  Naming it prevents typeclass search from finding a
definitionally different action through the ambient intermediate field. -/
noncomputable instance numberFieldComplexification_smul :
    SMul F (numberFieldComplexification F) :=
  (numberFieldComplexification_algebra F).toSMul

noncomputable instance rationalComplexificationCompositum_algebra :
    Algebra rationalComplexificationCyclotomicField
      (numberFieldComplexification F) :=
  (rationalComplexificationCompositumEmbedding F).toRingHom.toAlgebra

/-- The scalar action induced by the actual fourth-root-field embedding.
Declaring it directly prevents instance search from exploring unrelated
intermediate-field algebra structures. -/
noncomputable instance rationalComplexificationCompositum_smul :
    SMul rationalComplexificationCyclotomicField
      (numberFieldComplexification F) :=
  (rationalComplexificationCompositum_algebra F).toSMul

instance numberFieldComplexification_scalarTower :
    IsScalarTower ℚ F (numberFieldComplexification F) :=
  IsScalarTower.of_algebraMap_eq'
    (numberFieldComplexificationEmbedding F).comp_algebraMap.symm

instance rationalComplexificationCompositum_scalarTower :
    IsScalarTower ℚ rationalComplexificationCyclotomicField
      (numberFieldComplexification F) :=
  IsScalarTower.of_algebraMap_eq'
    (rationalComplexificationCompositumEmbedding F).comp_algebraMap.symm

noncomputable instance
    numberFieldComplexification_finiteDimensional_over_base :
    FiniteDimensional F (numberFieldComplexification F) :=
  FiniteDimensional.right ℚ F (numberFieldComplexification F)

/-- Restriction from `F(μ₄)/F` to the rational fourth-root
cyclotomic factor. -/
noncomputable def numberFieldComplexificationRestriction :
    Gal(numberFieldComplexification F / F) →*
      Gal(rationalComplexificationCyclotomicField / ℚ) :=
  IntermediateField.restrictRestrictAlgEquivMapHom
    ℚ rationalComplexificationCyclotomicField F
      (numberFieldComplexification F)

 def numberFieldComplexificationBaseLayer :
    IntermediateField ℚ (numberFieldComplexification F) :=
  (numberFieldInRationalSeparableClosure F).restrict
    (show numberFieldInRationalSeparableClosure F ≤
        numberFieldComplexification F from
      le_sup_left)

 def numberFieldComplexificationCyclotomicLayer :
    IntermediateField ℚ (numberFieldComplexification F) :=
  rationalComplexificationAmbientField.restrict
    (show
      rationalComplexificationAmbientField ≤
          numberFieldComplexification F from
      le_sup_right)

@[reducible]
noncomputable local instance
    numberFieldComplexificationBaseLayerRationalAlgebra :
    Algebra ℚ (numberFieldComplexificationBaseLayer F) :=
  (numberFieldComplexificationBaseLayer F).algebra'

@[reducible]
noncomputable local instance
    numberFieldComplexificationCyclotomicLayerRationalAlgebra :
    Algebra ℚ (numberFieldComplexificationCyclotomicLayer F) :=
  (numberFieldComplexificationCyclotomicLayer F).algebra'

 noncomputable def numberFieldComplexificationBaseEquiv :
    F ≃ₐ[ℚ] numberFieldComplexificationBaseLayer F :=
  (numberFieldSeparableClosureEmbedding F).equivFieldRange.trans
    (IntermediateField.restrictAlgEquiv le_sup_left)

 noncomputable def numberFieldComplexificationCyclotomicEquiv :
    rationalComplexificationCyclotomicField ≃ₐ[ℚ]
      numberFieldComplexificationCyclotomicLayer F :=
  rationalComplexificationAmbientEquiv.trans
    (IntermediateField.restrictAlgEquiv le_sup_right)

 noncomputable local instance
    numberFieldComplexificationCyclotomicLayer_isAbelianGalois :
    IsAbelianGalois ℚ
      (numberFieldComplexificationCyclotomicLayer F) :=
  IsAbelianGalois.of_algHom
    (numberFieldComplexificationCyclotomicEquiv F).symm.toAlgHom

 noncomputable local instance
    numberFieldComplexificationCyclotomicLayer_isGalois :
    IsGalois ℚ (numberFieldComplexificationCyclotomicLayer F) :=
  (numberFieldComplexificationCyclotomicLayer_isAbelianGalois
    F).toIsGalois

 noncomputable local instance
    numberFieldComplexificationCyclotomicLayer_normal :
    Normal ℚ (numberFieldComplexificationCyclotomicLayer F) :=
  (numberFieldComplexificationCyclotomicLayer_isGalois
    F).to_normal

 theorem numberFieldComplexificationLayers_sup :
    numberFieldComplexificationCyclotomicLayer F ⊔
        numberFieldComplexificationBaseLayer F =
      ⊤ := by
  apply IntermediateField.lift_injective
    (numberFieldComplexification F)
  rw [numberFieldComplexificationCyclotomicLayer,
    numberFieldComplexificationBaseLayer,
    IntermediateField.lift_sup,
    IntermediateField.lift_restrict,
    IntermediateField.lift_restrict,
    IntermediateField.lift_top]
  exact sup_comm _ _

 theorem numberFieldComplexificationBaseEquiv_algebraMap
    (x : F) :
    algebraMap F (numberFieldComplexification F) x =
      algebraMap (numberFieldComplexificationBaseLayer F)
        (numberFieldComplexification F)
        (numberFieldComplexificationBaseEquiv F x) := by
  apply Subtype.ext
  rfl

 noncomputable def numberFieldComplexificationChangeBase :
    Gal(numberFieldComplexification F / F) →*
      Gal(numberFieldComplexification F /
        numberFieldComplexificationBaseLayer F) where
  toFun σ :=
    { σ.toRingEquiv with
      commutes' := by
        intro y
        have hy :
            algebraMap F (numberFieldComplexification F)
                ((numberFieldComplexificationBaseEquiv F).symm y) =
              algebraMap (numberFieldComplexificationBaseLayer F)
                (numberFieldComplexification F) y := by
          have hy' :=
            numberFieldComplexificationBaseEquiv_algebraMap F
              ((numberFieldComplexificationBaseEquiv F).symm y)
          rw [(numberFieldComplexificationBaseEquiv F).apply_symm_apply]
            at hy'
          exact hy'
        rw [← hy]
        change
          σ (algebraMap F (numberFieldComplexification F)
              ((numberFieldComplexificationBaseEquiv F).symm y)) =
            algebraMap F (numberFieldComplexification F)
              ((numberFieldComplexificationBaseEquiv F).symm y)
        exact σ.commutes _ }
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem numberFieldComplexificationChangeBase_injective :
    Function.Injective (numberFieldComplexificationChangeBase F) := by
  intro σ τ hστ
  apply AlgEquiv.ext
  intro x
  exact congrArg
    (fun f :
      Gal(numberFieldComplexification F /
        numberFieldComplexificationBaseLayer F) => f x)
    hστ

 noncomputable def numberFieldComplexificationLayerRestriction :
    Gal(numberFieldComplexification F /
        numberFieldComplexificationBaseLayer F) →*
      Gal(numberFieldComplexificationCyclotomicLayer F / ℚ) := by
  letI : IsGalois ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_isGalois F
  letI : Normal ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_normal F
  exact
    IntermediateField.restrictRestrictAlgEquivMapHom
      ℚ (numberFieldComplexificationCyclotomicLayer F)
        (numberFieldComplexificationBaseLayer F)
        (numberFieldComplexification F)

private theorem numberFieldComplexificationLayerRestriction_injective :
    Function.Injective
      (numberFieldComplexificationLayerRestriction F) := by
  let : IsGalois ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_isGalois F
  let : Normal ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_normal F
  exact
    IntermediateField.restrictRestrictAlgEquivMapHom_injective
      (numberFieldComplexificationCyclotomicLayer F)
      (numberFieldComplexificationBaseLayer F)
      (numberFieldComplexificationLayers_sup F)

 noncomputable def numberFieldComplexificationTransportCyclotomic :
    Gal(rationalComplexificationCyclotomicField / ℚ) →*
      Gal(numberFieldComplexificationCyclotomicLayer F / ℚ) :=
  (AlgEquiv.autCongr
    (numberFieldComplexificationCyclotomicEquiv F)).toMonoidHom

private theorem numberFieldComplexificationRestriction_commutes
    (σ : Gal(numberFieldComplexification F / F)) :
    numberFieldComplexificationTransportCyclotomic F
        (numberFieldComplexificationRestriction F σ) =
      numberFieldComplexificationLayerRestriction F
        (numberFieldComplexificationChangeBase F σ) := by
  let : IsGalois ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_isGalois F
  let : Normal ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_normal F
  apply AlgEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ :=
    (numberFieldComplexificationCyclotomicEquiv F).surjective x
  apply Subtype.ext
  have hraw :
      (numberFieldComplexificationCyclotomicEquiv F
          (numberFieldComplexificationRestriction F σ y) :
        numberFieldComplexification F) =
        σ (numberFieldComplexificationCyclotomicEquiv F y :
          numberFieldComplexification F) := by
    change
      algebraMap rationalComplexificationCyclotomicField
          (numberFieldComplexification F)
          (numberFieldComplexificationRestriction F σ y) =
        σ (algebraMap rationalComplexificationCyclotomicField
          (numberFieldComplexification F) y)
    change
      algebraMap rationalComplexificationCyclotomicField
          (numberFieldComplexification F)
          ((AlgEquiv.restrictNormal
            (MulSemiringAction.toAlgEquiv ℚ
              (numberFieldComplexification F) σ)
            rationalComplexificationCyclotomicField) y) =
        (MulSemiringAction.toAlgEquiv ℚ
          (numberFieldComplexification F) σ)
          (algebraMap rationalComplexificationCyclotomicField
            (numberFieldComplexification F) y)
    exact
      AlgEquiv.restrictNormal_commutes
        (MulSemiringAction.toAlgEquiv ℚ
          (numberFieldComplexification F) σ)
        rationalComplexificationCyclotomicField y
  have hrestrict :
      (numberFieldComplexificationLayerRestriction F
          (numberFieldComplexificationChangeBase F σ)
          (numberFieldComplexificationCyclotomicEquiv F y) :
        numberFieldComplexification F) =
        numberFieldComplexificationChangeBase F σ
          (numberFieldComplexificationCyclotomicEquiv F y :
            numberFieldComplexification F) :=
    IntermediateField.restrictRestrictAlgEquivMapHom_apply
      (numberFieldComplexificationCyclotomicLayer F)
      (numberFieldComplexificationBaseLayer F)
      (numberFieldComplexificationChangeBase F σ)
      (numberFieldComplexificationCyclotomicEquiv F y)
  calc
    (numberFieldComplexificationTransportCyclotomic F
        (numberFieldComplexificationRestriction F σ)
        (numberFieldComplexificationCyclotomicEquiv F y) :
      numberFieldComplexification F) =
        (numberFieldComplexificationCyclotomicEquiv F
          (numberFieldComplexificationRestriction F σ y) :
            numberFieldComplexification F) := by
      change
        (((numberFieldComplexificationCyclotomicEquiv F).symm.trans
          ((numberFieldComplexificationRestriction F σ).trans
            (numberFieldComplexificationCyclotomicEquiv F)))
            (numberFieldComplexificationCyclotomicEquiv F y) :
          numberFieldComplexification F) = _
      simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    _ = σ (numberFieldComplexificationCyclotomicEquiv F y :
        numberFieldComplexification F) := hraw
    _ = numberFieldComplexificationChangeBase F σ
        (numberFieldComplexificationCyclotomicEquiv F y :
          numberFieldComplexification F) := rfl
    _ = (numberFieldComplexificationLayerRestriction F
        (numberFieldComplexificationChangeBase F σ)
        (numberFieldComplexificationCyclotomicEquiv F y) :
          numberFieldComplexification F) := hrestrict.symm

/-- The rational cyclotomic factor generates the complexification
together with `F`, hence restriction to that factor is injective. -/
theorem numberFieldComplexificationRestriction_injective :
    Function.Injective (numberFieldComplexificationRestriction F) := by
  intro σ τ hστ
  apply numberFieldComplexificationChangeBase_injective F
  apply numberFieldComplexificationLayerRestriction_injective F
  rw [← numberFieldComplexificationRestriction_commutes F σ,
    ← numberFieldComplexificationRestriction_commutes F τ, hστ]

noncomputable instance numberFieldComplexification_isAbelianGalois :
    IsAbelianGalois F (numberFieldComplexification F) := by
  let : IsGalois ℚ (numberFieldComplexificationCyclotomicLayer F) :=
    numberFieldComplexificationCyclotomicLayer_isGalois F
  let : IsGalois (numberFieldComplexificationBaseLayer F)
      (numberFieldComplexification F) :=
    IsGalois.sup_right
      (numberFieldComplexificationCyclotomicLayer F)
      (numberFieldComplexificationBaseLayer F)
      (numberFieldComplexificationLayers_sup F)
  let : IsGalois F (numberFieldComplexification F) :=
    IsGalois.of_equiv_equiv
      (F := numberFieldComplexificationBaseLayer F)
      (E := numberFieldComplexification F)
      (M := F) (N := numberFieldComplexification F)
      (f :=
        (numberFieldComplexificationBaseEquiv F).symm.toRingEquiv)
      (g := RingEquiv.refl (numberFieldComplexification F))
      (by
        apply RingHom.ext
        intro y
        change
          algebraMap F (numberFieldComplexification F)
              ((numberFieldComplexificationBaseEquiv F).symm y) =
            algebraMap (numberFieldComplexificationBaseLayer F)
              (numberFieldComplexification F) y
        calc
          algebraMap F (numberFieldComplexification F)
              ((numberFieldComplexificationBaseEquiv F).symm y) =
              algebraMap (numberFieldComplexificationBaseLayer F)
                (numberFieldComplexification F)
                (numberFieldComplexificationBaseEquiv F
                  ((numberFieldComplexificationBaseEquiv F).symm y)) :=
            numberFieldComplexificationBaseEquiv_algebraMap F _
          _ = algebraMap (numberFieldComplexificationBaseLayer F)
              (numberFieldComplexification F) y := by
            rw [(numberFieldComplexificationBaseEquiv F).apply_symm_apply])
  exact
    { is_comm.comm := fun σ τ => by
        apply numberFieldComplexificationRestriction_injective F
        calc
          numberFieldComplexificationRestriction F (σ * τ) =
              numberFieldComplexificationRestriction F σ *
                numberFieldComplexificationRestriction F τ :=
            map_mul (numberFieldComplexificationRestriction F) σ τ
          _ =
              numberFieldComplexificationRestriction F τ *
                numberFieldComplexificationRestriction F σ :=
            IsMulCommutative.is_comm.comm _ _
          _ = numberFieldComplexificationRestriction F (τ * σ) :=
            (map_mul (numberFieldComplexificationRestriction F) τ σ).symm }

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfiniteLocalGlobalArtinCompatibility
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
# Archimedean local-global compatibility of Artin homomorphisms

This file compares the actual Artin homomorphism at an infinite place
with the global norm-residue homomorphism on idele classes.  The
one-place norm statements are proved from genuine relative ideles
supported at the chosen archimedean place.
-/

open scoped NumberField
open NumberField
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

omit [IsAbelianGalois K L] in
/-- A determinant norm at one infinite place gives an actual global
idele-class norm.  The witness is the relative idele supported at that
place, transported to an ordinary idele of the extension field. -/
theorem infinitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_infiniteTensorNorm
    (v : InfinitePlace K)
    (x : v.Completionˣ)
    (hx :
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v) :
    IdeleGroup.infinitePlaceIdeleClass v x ∈
      (_root_.ideleClassNorm K L).range := by
  have hnorm :
      IdeleGroup.infinitePlaceIdele v x ∈
        ideleNormSubgroup (K := K) (L := L) :=
    (infinitePlaceIdele_mem_ideleNormSubgroup_iff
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
        (IdeleGroup.infinitePlaceIdele v x)
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, hz]

omit [FiniteDimensional K L] in
/-- Triviality of the actual chosen infinite-place Artin symbol is
equivalent to membership in the corresponding determinant-norm
subgroup. -/
@[simp]
theorem chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x = 1 ↔
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  change
    x ∈ (chosenInfinitePlaceArtinMonoidHom
      (K := K) (L := L) v).ker ↔ _
  rw [chosenInfinitePlaceArtinMonoidHom_ker
    (K := K) (L := L) v]

/-- An infinite-place element killed by the actual local Artin
homomorphism is killed by the global norm-residue homomorphism after
insertion as a one-place idele class. -/
theorem globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_localArtin_eq_one
    (v : InfinitePlace K)
    (x : v.Completionˣ)
    (hx :
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v x = 1) :
    globalNormResidueMonoidHom K L
        (IdeleGroup.infinitePlaceIdeleClass v x) = 1 := by
  rw [globalNormResidueMonoidHom_eq_one_iff]
  exact
    infinitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_infiniteTensorNorm
      (K := K) (L := L) v x
      ((chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
        (K := K) (L := L) v x).1 hx)

/-- The infinite tensor norm subgroup lies in the kernel of the global
norm-residue homomorphism restricted to the one-place idele class map. -/
theorem infiniteTensorNormSubgroup_le_globalNormResidueKernel
    (v : InfinitePlace K) :
    infiniteTensorNormSubgroup
        (K := K) (L := L) v ≤
      ((globalNormResidueMonoidHom K L).comp
        (IdeleGroup.infinitePlaceIdeleClass v)).ker := by
  intro x hx
  exact
    globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_localArtin_eq_one
      (K := K) (L := L) v x
      ((chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
        (K := K) (L := L) v x).2 hx)

/-- A positive element at a real infinite place gives an actual
idele-class norm. -/
theorem infinitePlaceIdeleClass_mem_ideleClassNorm_range_of_real_pos
    (v : InfinitePlace K)
    (hvReal : v.IsReal)
    (x : v.Completionˣ)
    (hx :
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal (x : v.Completion)) :
    IdeleGroup.infinitePlaceIdeleClass v x ∈
      (_root_.ideleClassNorm K L).range := by
  apply
    infinitePlaceIdeleClass_mem_ideleClassNorm_range_of_mem_infiniteTensorNorm
      (K := K) (L := L) v x
  exact
    (chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
      (K := K) (L := L) v x).1
      (chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
        (K := K) (L := L) v hvReal x hx)

/-- The global norm-residue symbol of a positive real one-place idele
class is trivial. -/
theorem globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_real_pos
    (v : InfinitePlace K)
    (hvReal : v.IsReal)
    (x : v.Completionˣ)
    (hx :
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal (x : v.Completion)) :
    globalNormResidueMonoidHom K L
        (IdeleGroup.infinitePlaceIdeleClass v x) = 1 := by
  rw [globalNormResidueMonoidHom_eq_one_iff]
  exact
    infinitePlaceIdeleClass_mem_ideleClassNorm_range_of_real_pos
      (K := K) (L := L) v hvReal x hx

/-- At an actually unramified infinite place, both the restricted
global norm-residue map and the chosen local Artin map are trivial,
hence the local-global compatibility square commutes. -/
theorem globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_unramified
    (v : InfinitePlace K)
    (hUnramified :
      (chosenInfinitePlaceAbove (L := L) v).IsUnramified K) :
    (globalNormResidueMonoidHom K L).comp
        (IdeleGroup.infinitePlaceIdeleClass v) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v := by
  apply MonoidHom.ext
  intro x
  have hlocal :
      chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v x = 1 := by
    unfold chosenInfinitePlaceArtinMonoidHom
    unfold infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hUnramified]
    rfl
  have hglobal :
      globalNormResidueMonoidHom K L
          (IdeleGroup.infinitePlaceIdeleClass v x) = 1 :=
    globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_localArtin_eq_one
      (K := K) (L := L) v x hlocal
  rw [MonoidHom.comp_apply, hglobal, hlocal]

/-- At a complex base place the chosen place upstairs is automatically
unramified, so the archimedean local-global compatibility square is
trivial. -/
theorem globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_isComplex
    (v : InfinitePlace K)
    (hvComplex : v.IsComplex) :
    (globalNormResidueMonoidHom K L).comp
        (IdeleGroup.infinitePlaceIdeleClass v) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v := by
  apply
    globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_unramified
      (K := K) (L := L) v
  apply InfinitePlace.isUnramified_iff.mpr
  apply Or.inr
  rw [chosenInfinitePlaceAbove_comap (L := L) v]
  exact hvComplex

/-- At an actually unramified infinite place, one-place idele-class
norm membership is exactly local determinant-norm membership. -/
theorem infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff_of_unramified
    (v : InfinitePlace K)
    (hUnramified :
      (chosenInfinitePlaceAbove (L := L) v).IsUnramified K)
    (x : v.Completionˣ) :
    IdeleGroup.infinitePlaceIdeleClass v x ∈
        (_root_.ideleClassNorm K L).range ↔
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  rw [← globalNormResidueMonoidHom_eq_one_iff]
  rw [←
    chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
      (K := K) (L := L) v x]
  have hcompat :
      globalNormResidueMonoidHom K L
          (IdeleGroup.infinitePlaceIdeleClass v x) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v x := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_unramified
          (K := K) (L := L) v hUnramified) x
  rw [hcompat]

omit [FiniteDimensional K L] in
/-- At an actually ramified real place, negative one is not a local
determinant norm.  This is the concrete real/complex norm obstruction:
every norm from the complex completion is positive. -/
theorem neg_one_not_mem_infiniteTensorNormSubgroup_of_ramified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    (-1 : v.Completionˣ) ∉
      infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw :
      w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap (L := L) v
  let chosenInfinitePlaceLiesOver : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  rw [infiniteTensorNormSubgroup_eq_localNormSubgroup
    (K := K) (L := L) v w hw]
  rintro ⟨z, hz⟩
  have hvReal : v.IsReal := by
    exact hw ▸ hRamified.isReal
  have hwComplex : w.IsComplex :=
    hRamified.isComplex
  have hpos :=
    infinitePlace_normUnits_real_complex_pos
      (K := K) (K' := L) v w hw
      hvReal hwComplex z
  have hneg : (0 : ℝ) < -1 := by
    rw [hz] at hpos
    simpa only [
      InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
      Units.coe_neg_one, map_neg, map_one] using hpos
  norm_num at hneg

omit [FiniteDimensional K L] in
/-- The actual chosen local Artin symbol of negative one is nontrivial
at a ramified real place. -/
theorem chosenInfinitePlaceArtinMonoidHom_neg_one_ne_one_of_ramified
    (v : InfinitePlace K)
    (hRamified :
      (chosenInfinitePlaceAbove (L := L) v).IsRamified K) :
    chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (-1 : v.Completionˣ) ≠ 1 := by
  intro htrivial
  exact
    neg_one_not_mem_infiniteTensorNormSubgroup_of_ramified
      (K := K) (L := L) v hRamified
      ((chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
        (K := K) (L := L) v (-1 : v.Completionˣ)).1 htrivial)

omit [NumberField K] in
/-- Every unit at a real completion is positive either as given or
after multiplication by negative one. -/
private theorem realCompletionUnit_pos_or_neg_one_mul_pos
    (v : InfinitePlace K)
    (hvReal : v.IsReal)
    (x : v.Completionˣ) :
    0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal (x : v.Completion) ∨
      0 <
        InfinitePlace.Completion.ringEquivRealOfIsReal
          hvReal
          (((-1 : v.Completionˣ) * x : v.Completionˣ) :
            v.Completion) := by
  let e :
      v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal hvReal
  have hne :
      e (x : v.Completion) ≠ 0 :=
    (map_ne_zero e).2 (Units.ne_zero x)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · right
    change 0 < e ((-1 : v.Completion) * (x : v.Completion))
    rw [map_mul, map_neg, map_one]
    simpa only [neg_one_mul] using neg_pos.mpr hneg
  · exact Or.inl hpos

/-- At a real place, the full archimedean local-global Artin square is
equivalent to its single value at negative one.  Positivity kills both
maps, so this isolates the unique ramified real source calculation. -/
theorem globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_eq_iff_neg_one
    (v : InfinitePlace K)
    (hvReal : v.IsReal) :
    (globalNormResidueMonoidHom K L).comp
          (IdeleGroup.infinitePlaceIdeleClass v) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v ↔
      globalNormResidueMonoidHom K L
          (IdeleGroup.infinitePlaceIdeleClass v
            (-1 : v.Completionˣ)) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (-1 : v.Completionˣ) := by
  constructor
  · intro h
    exact DFunLike.congr_fun h (-1 : v.Completionˣ)
  · intro hneg
    apply MonoidHom.ext
    intro x
    rcases
        realCompletionUnit_pos_or_neg_one_mul_pos
          (K := K) v hvReal x with hx | hx
    · rw [MonoidHom.comp_apply,
        globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_real_pos
          (K := K) (L := L) v hvReal x hx,
        chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
          (K := K) (L := L) v hvReal x hx]
    · have hglobal :
          globalNormResidueMonoidHom K L
              (IdeleGroup.infinitePlaceIdeleClass v
                ((-1 : v.Completionˣ) * x)) = 1 :=
        globalNormResidueMonoidHom_infinitePlaceIdeleClass_eq_one_of_real_pos
          (K := K) (L := L) v hvReal
          ((-1 : v.Completionˣ) * x) hx
      have hlocal :
          chosenInfinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              ((-1 : v.Completionˣ) * x) = 1 :=
        chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
          (K := K) (L := L) v hvReal
          ((-1 : v.Completionˣ) * x) hx
      change
        ((globalNormResidueMonoidHom K L).comp
          (IdeleGroup.infinitePlaceIdeleClass v))
            ((-1 : v.Completionˣ) * x) = 1 at hglobal
      rw [map_mul] at hglobal hlocal
      have hglobalX :
          globalNormResidueMonoidHom K L
              (IdeleGroup.infinitePlaceIdeleClass v x) =
            (globalNormResidueMonoidHom K L
              (IdeleGroup.infinitePlaceIdeleClass v
                (-1 : v.Completionˣ)))⁻¹ :=
        eq_inv_of_mul_eq_one_right hglobal
      have hlocalX :
          chosenInfinitePlaceArtinMonoidHom
              (K := K) (L := L) v x =
            (chosenInfinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (-1 : v.Completionˣ))⁻¹ :=
        eq_inv_of_mul_eq_one_right hlocal
      rw [MonoidHom.comp_apply, hglobalX, hlocalX, hneg]

/-- For an arbitrary infinite place, the local-global Artin square is
reduced canonically to the negative-one calculation in the real case;
the complex case is already trivial. -/
theorem
    globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_eq_iff_real_neg_one
    (v : InfinitePlace K) :
    (globalNormResidueMonoidHom K L).comp
          (IdeleGroup.infinitePlaceIdeleClass v) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v ↔
      ∀ _hvReal : v.IsReal,
        globalNormResidueMonoidHom K L
            (IdeleGroup.infinitePlaceIdeleClass v
              (-1 : v.Completionˣ)) =
          chosenInfinitePlaceArtinMonoidHom
            (K := K) (L := L) v
            (-1 : v.Completionˣ) := by
  constructor
  · intro h _hvReal
    exact DFunLike.congr_fun h (-1 : v.Completionˣ)
  · intro h
    rcases v.isReal_or_isComplex with hvReal | hvComplex
    · exact
        (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_eq_iff_neg_one
          (K := K) (L := L) v hvReal).2
          (h hvReal)
    · exact
        globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_isComplex
          (K := K) (L := L) v hvComplex

/-- The global norm-residue homomorphism restricted to a single
archimedean component is the actual local Artin homomorphism at that
place.

At an unramified archimedean place both maps are trivial.  In the only
remaining case, a ramified real place, positivity reduces the equality
to negative one and the complexification overextension identifies its
global symbol with the genuine local complex conjugation. -/
theorem globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass
    (v : InfinitePlace K) :
    (globalNormResidueMonoidHom K L).comp
          (IdeleGroup.infinitePlaceIdeleClass v) =
      chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v := by
  rw [
    globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_eq_iff_real_neg_one]
  intro _hvReal
  by_cases hUnramified :
      (chosenInfinitePlaceAbove (L := L) v).IsUnramified K
  · exact
      DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass_of_unramified
          (K := K) (L := L) v hUnramified)
        (-1 : v.Completionˣ)
  · exact
      globalNormResidueMonoidHom_infinitePlaceIdeleClass_neg_one_of_ramified
        (K := K) (L := L) v hUnramified

/-- One-place archimedean norm membership is exactly membership in the
local determinant-norm subgroup.  This is the norm-kernel form of
archimedean local-global Artin compatibility. -/
@[simp]
theorem infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    IdeleGroup.infinitePlaceIdeleClass v x ∈
        (_root_.ideleClassNorm K L).range ↔
      x ∈ infiniteTensorNormSubgroup
        (K := K) (L := L) v := by
  rw [← globalNormResidueMonoidHom_eq_one_iff]
  rw [←
    chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
      (K := K) (L := L) v x]
  have hcompat :
      globalNormResidueMonoidHom K L
          (IdeleGroup.infinitePlaceIdeleClass v x) =
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v x := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun
        (globalNormResidueMonoidHom_comp_infinitePlaceIdeleClass
          (K := K) (L := L) v) x
  rw [hcompat]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ComplexificationArtin.All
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
# Artin reciprocity for the cyclotomic complexification

This compatibility module reexports the semantic layers constructing the
rational fourth-root complexification, its compositum with a number field,
the complex-conjugation overextension at a ramified real place, and the
resulting infinite-place local-global Artin comparison.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.InfinitePlace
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
# Hilbert symbols at infinite places

At a complex place the Hilbert symbol is trivial.  At a real place, once the
base field contains the relevant roots of unity, the only nontrivial case is
the quadratic one: its value is `-1` exactly when both arguments are negative.
The definition below records that evaluation directly in `μₙ(K)`.
-/

open scoped Classical NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory

variable (K : Type) [Field K] [NumberField K]

/-- The Hilbert symbol of two global units at an infinite place.  Complex
places and nonquadratic exponents contribute `1`; a real quadratic place
contributes `-1` precisely when both real embeddings are negative. -/
noncomputable def infinitePlaceHilbertSymbol
    (n : ℕ+) (v : InfinitePlace K) (a b : Kˣ) :
    nthRootsSubgroup K (n : ℕ) := by
  by_cases hn : (n : ℕ) = 2
  · by_cases hv : v.IsReal
    · by_cases ha : InfinitePlace.embedding_of_isReal hv (a : K) < 0
      · by_cases hb : InfinitePlace.embedding_of_isReal hv (b : K) < 0
        · refine ⟨(-1 : Kˣ), ?_⟩
          change (-1 : Kˣ) ^ (n : ℕ) = 1
          rw [hn]
          simp
        · exact 1
      · exact 1
    · exact 1
  · exact 1

omit [NumberField K] in
/-- Every complex infinite place has trivial Hilbert symbol. -/
@[simp]
theorem infinitePlaceHilbertSymbol_eq_one_of_isComplex
    (n : ℕ+) (v : InfinitePlace K) (a b : Kˣ)
    (hv : v.IsComplex) :
    infinitePlaceHilbertSymbol K n v a b = 1 := by
  have hvNotReal : ¬v.IsReal :=
    InfinitePlace.not_isReal_iff_isComplex.mpr hv
  simp [infinitePlaceHilbertSymbol, hvNotReal]

omit [NumberField K] in
/-- Away from the quadratic exponent, every infinite-place factor is
trivial. -/
@[simp]
theorem infinitePlaceHilbertSymbol_eq_one_of_ne_two
    (n : ℕ+) (v : InfinitePlace K) (a b : Kˣ)
    (hn : (n : ℕ) ≠ 2) :
    infinitePlaceHilbertSymbol K n v a b = 1 := by
  simp [infinitePlaceHilbertSymbol, hn]

omit [NumberField K] in
/-- Explicit real-place evaluation of the quadratic Hilbert symbol. -/
theorem infinitePlaceHilbertSymbol_real_apply
    (n : ℕ+) (v : InfinitePlace K) (a b : Kˣ)
    (hn : (n : ℕ) = 2) (hv : v.IsReal) :
    (infinitePlaceHilbertSymbol K n v a b).1 =
      if InfinitePlace.embedding_of_isReal hv (a : K) < 0 ∧
          InfinitePlace.embedding_of_isReal hv (b : K) < 0 then
        (-1 : Kˣ)
      else
        1 := by
  by_cases ha : InfinitePlace.embedding_of_isReal hv (a : K) < 0
  · by_cases hb : InfinitePlace.embedding_of_isReal hv (b : K) < 0
    · simp [infinitePlaceHilbertSymbol, hn, hv, ha, hb]
    · simp [infinitePlaceHilbertSymbol, hn, hv, ha, hb]
  · simp [infinitePlaceHilbertSymbol, hn, hv, ha]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.InfinitePlaceCharacter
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
# Infinite-place Kummer root characters

This file connects the infinite-place Hilbert factor to the Kummer root
character of the actual infinite-place Artin map.  The complex-place branch
is completed here.  The real quadratic action is kept as the next arithmetic
leaf rather than being introduced as an assumption.
-/

open scoped Classical NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory

variable (K : Type) [Field K] [NumberField K]

/-- The Kummer root character of the actual Artin automorphism at an
infinite place. -/
noncomputable def infinitePlaceKummerRootCharacter
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ) :
    nthRootsSubgroup K (n : ℕ) := by
  let L := chosenSimpleKummerExtension K n hnK b
  letI : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  letI : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  letI : NumberField L := NumberField.of_module_finite K L
  let a_v : v.Completionˣ :=
    Units.map (algebraMap K v.Completion).toMonoidHom a
  exact
    (nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu).symm
      (chosenSimpleKummerRootCharacter K n hnK hmu b
        (chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v a_v))

omit [NumberField K] in
private theorem chosenInfinitePlaceArtinMonoidHom_eq_one_of_isComplex
    {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (v : InfinitePlace K) (hv : v.IsComplex) (x : v.Completionˣ) :
    chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v x = 1 := by
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw : w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap (L := L) v
  have hwUnramified : w.IsUnramified K := by
    apply InfinitePlace.isUnramified_iff.mpr
    apply Or.inr
    rw [hw]
    exact hv
  have hwUnramified' :
      (chosenInfinitePlaceAbove (L := L) v).IsUnramified K := by
    simpa only [w] using hwUnramified
  unfold chosenInfinitePlaceArtinMonoidHom
  unfold infinitePlaceArtinMonoidHomOfPlace
  rw [dite_eq_left hwUnramified']
  rfl

/-- At a complex place the infinite-place Kummer root character is
trivial. -/
@[simp]
theorem infinitePlaceKummerRootCharacter_eq_one_of_isComplex
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ) (hv : v.IsComplex) :
    infinitePlaceKummerRootCharacter K n hnK hmu v a b = 1 := by
  let L := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let : NumberField L := NumberField.of_module_finite K L
  let a_v : v.Completionˣ :=
    Units.map (algebraMap K v.Completion).toMonoidHom a
  have hArtin :
      chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v
          a_v = 1 :=
    chosenInfinitePlaceArtinMonoidHom_eq_one_of_isComplex K v hv a_v
  change
    (nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu).symm
        (chosenSimpleKummerRootCharacter K n hnK hmu b
          (chosenInfinitePlaceArtinMonoidHom
            (K := K) (L := L) v a_v)) = 1
  rw [hArtin, map_one, map_one]

/-- The Kummer root character and the explicit Hilbert factor agree at every
complex infinite place. -/
theorem infinitePlaceKummerRootCharacter_localGlobal_of_isComplex
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ) (hv : v.IsComplex) :
    infinitePlaceKummerRootCharacter K n hnK hmu v a b =
      infinitePlaceHilbertSymbol K n v a b := by
  rw [infinitePlaceKummerRootCharacter_eq_one_of_isComplex
    K n hnK hmu v a b hv]
  exact (infinitePlaceHilbertSymbol_eq_one_of_isComplex K n v a b hv).symm

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.InfinitePlaceRealSquare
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
# Positive global units are local squares at real places

This is the arithmetic input for the positive-radicand branch of the real
infinite-place Hilbert-symbol comparison.
-/

open scoped Classical NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable (K : Type) [Field K] [NumberField K]

omit [NumberField K] in
/-- The canonical real coordinate of a global unit in a real completion is
its real infinite-place embedding. -/
theorem realInfinitePlace_globalUnit_realCoordinate
    (v : InfinitePlace K) (hv : v.IsReal) (b : Kˣ) :
    InfinitePlace.Completion.ringEquivRealOfIsReal hv
        (Units.map (algebraMap K v.Completion).toMonoidHom b :
          v.Completionˣ) =
      InfinitePlace.embedding_of_isReal hv (b : K) := by
  change
    InfinitePlace.Completion.ringEquivRealOfIsReal hv
        (algebraMap K v.Completion (b : K)) =
      InfinitePlace.embedding_of_isReal hv (b : K)
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply]
  rw [InfinitePlace.Completion.algebraMap_apply]
  rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
  simp only [WithAbs.equiv_apply]

omit [NumberField K] in
/-- A global unit whose image at a real infinite place is positive becomes a
square in the unit group of the completion. -/
theorem realInfinitePlace_globalUnit_mem_squareSubgroup_of_pos
    (v : InfinitePlace K) (hv : v.IsReal) (b : Kˣ)
    (hb : 0 < InfinitePlace.embedding_of_isReal hv (b : K)) :
    Units.map (algebraMap K v.Completion).toMonoidHom b ∈
      (powMonoidHom 2 : v.Completionˣ →* v.Completionˣ).range := by
  let e : v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal hv
  let eU : v.Completionˣ ≃* ℝˣ :=
    Units.mapEquiv e.toMulEquiv
  let b_v : v.Completionˣ :=
    Units.map (algebraMap K v.Completion).toMonoidHom b
  have hcoord :
      (eU b_v : ℝ) = InfinitePlace.embedding_of_isReal hv (b : K) := by
    exact realInfinitePlace_globalUnit_realCoordinate K v hv b
  have hpos : 0 < (eU b_v : ℝ) := by
    rw [hcoord]
    exact hb
  let t : ℝˣ :=
    Units.mk0 (Real.sqrt (eU b_v : ℝ))
      (ne_of_gt (Real.sqrt_pos.2 hpos))
  let y : v.Completionˣ := eU.symm t
  refine ⟨y, ?_⟩
  rw [powMonoidHom_apply]
  apply eU.injective
  calc
    eU (y ^ 2) = (eU y) ^ 2 := map_pow eU y 2
    _ = t ^ 2 := by rw [eU.apply_symm_apply]
    _ = eU b_v := by
      apply Units.ext
      change Real.sqrt (eU b_v : ℝ) ^ 2 = (eU b_v : ℝ)
      exact Real.sq_sqrt hpos.le

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.InfinitePlacePositive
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
# The positive-radicand real infinite-place branch

When the radicand is positive at a real place, it is a square in the local
completion.  The existing Kummer tensor-norm theorem then makes the local
norm subgroup all of the completion units, so the actual infinite-place
Artin automorphism and its Kummer root character are trivial.
-/

open scoped Classical NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory

variable (K : Type) [Field K] [NumberField K]

/-- In the quadratic real case, a positive radicand makes the infinite-place
Kummer root character trivial. -/
theorem infinitePlaceKummerRootCharacter_eq_one_of_real_of_radical_pos
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ)
    (hn : (n : ℕ) = 2) (hv : v.IsReal)
    (hb : 0 < InfinitePlace.embedding_of_isReal hv (b : K)) :
    infinitePlaceKummerRootCharacter K n hnK hmu v a b = 1 := by
  let L := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let : NumberField L := NumberField.of_module_finite K L
  let a_v : v.Completionˣ :=
    Units.map (algebraMap K v.Completion).toMonoidHom a
  have hbSquare :
      Units.map (algebraMap K v.Completion).toMonoidHom b ∈
        (powMonoidHom (n : ℕ) : v.Completionˣ →* v.Completionˣ).range := by
    rw [hn]
    exact realInfinitePlace_globalUnit_mem_squareSubgroup_of_pos K v hv b hb
  have hNormTop :
      infiniteTensorNormSubgroup (K := K) (L := L) v = ⊤ := by
    simpa only [L] using
      chosenSimpleKummerExtension_infiniteTensorNormSubgroup_eq_top_of_mem_nthPowerSubgroup
        (K := K) n hnK hmu b v hbSquare
  have haNorm :
      a_v ∈ infiniteTensorNormSubgroup (K := K) (L := L) v := by
    rw [hNormTop]
    trivial
  have haKer :
      a_v ∈ (chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v).ker := by
    rw [chosenInfinitePlaceArtinMonoidHom_ker]
    exact haNorm
  have hArtin :
      chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v a_v = 1 :=
    MonoidHom.mem_ker.mp haKer
  change
    (nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu).symm
        (chosenSimpleKummerRootCharacter K n hnK hmu b
          (chosenInfinitePlaceArtinMonoidHom
            (K := K) (L := L) v a_v)) = 1
  rw [hArtin, map_one, map_one]

/-- The explicit real Hilbert factor and the Kummer root character agree
when the quadratic radicand is positive. -/
theorem infinitePlaceKummerRootCharacter_localGlobal_of_real_of_radical_pos
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ)
    (hn : (n : ℕ) = 2) (hv : v.IsReal)
    (hb : 0 < InfinitePlace.embedding_of_isReal hv (b : K)) :
    infinitePlaceKummerRootCharacter K n hnK hmu v a b =
      infinitePlaceHilbertSymbol K n v a b := by
  rw [infinitePlaceKummerRootCharacter_eq_one_of_real_of_radical_pos
    K n hnK hmu v a b hn hv hb]
  have hbNotNeg :
      ¬InfinitePlace.embedding_of_isReal hv (b : K) < 0 :=
    not_lt_of_ge hb.le
  symm
  apply Subtype.ext
  simp [infinitePlaceHilbertSymbol, hn, hv, hbNotNeg]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.InfinitePlaceRamification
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
# Ramification of a negative quadratic Kummer radical at a real place
-/

open scoped Classical NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory

variable (K : Type) [Field K] [NumberField K]

omit [NumberField K] in
/-- In the quadratic Kummer extension of a radicand that is negative at a
real place, the chosen infinite place upstairs is ramified. -/
theorem chosenSimpleKummerExtension_chosenInfinitePlace_isRamified_of_real_of_radical_neg
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (b : Kˣ)
    (hn : (n : ℕ) = 2) (hv : v.IsReal)
    (hb : InfinitePlace.embedding_of_isReal hv (b : K) < 0) :
    let L := chosenSimpleKummerExtension K n hnK b
    letI : FiniteDimensional K L :=
      chosenSimpleKummerExtension_finiteDimensional K n hnK b
    letI : IsAbelianGalois K L :=
      chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
    letI : NumberField L := NumberField.of_module_finite K L
    (chosenInfinitePlaceAbove (L := L) v).IsRamified K := by
  let L := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let beta : L :=
    (chosenSimpleKummerRootUnit K n hnK b : Lˣ)
  have hbeta : beta ^ 2 = algebraMap K L (b : K) := by
    have hunit := congrArg Units.val
      (chosenSimpleKummerRootUnit_pow K n hnK b)
    rw [hn] at hunit
    exact hunit
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw : w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap (L := L) v
  have hwComplex : w.IsComplex := by
    apply InfinitePlace.not_isReal_iff_isComplex.mp
    intro hwReal
    have hcomapReal : (w.comap (algebraMap K L)).IsReal := by
      rw [hw]
      exact hv
    have hcomplexComp :=
      InfinitePlace.comap_embedding_of_isReal
        (algebraMap K L) hcomapReal
    have hrealComp :
        (InfinitePlace.embedding_of_isReal hwReal).comp
            (algebraMap K L) =
          InfinitePlace.embedding_of_isReal hv := by
      apply RingHom.ext
      intro x
      apply Complex.ofReal_injective
      change
        ((InfinitePlace.embedding_of_isReal hwReal
          (algebraMap K L x) : ℝ) : ℂ) =
          ((InfinitePlace.embedding_of_isReal hv x : ℝ) : ℂ)
      rw [InfinitePlace.embedding_of_isReal_apply,
        InfinitePlace.embedding_of_isReal_apply]
      rw [← RingHom.comp_apply, ← hcomplexComp, hw]
    have hsq :
        (InfinitePlace.embedding_of_isReal hwReal beta) ^ 2 =
          InfinitePlace.embedding_of_isReal hv (b : K) := by
      calc
        (InfinitePlace.embedding_of_isReal hwReal beta) ^ 2 =
            InfinitePlace.embedding_of_isReal hwReal (beta ^ 2) := by
          rw [map_pow]
        _ = InfinitePlace.embedding_of_isReal hwReal
            (algebraMap K L (b : K)) := by rw [hbeta]
        _ = InfinitePlace.embedding_of_isReal hv (b : K) := by
          exact DFunLike.congr_fun hrealComp (b : K)
    nlinarith [sq_nonneg
      (InfinitePlace.embedding_of_isReal hwReal beta)]
  apply InfinitePlace.isRamified_iff.mpr
  exact ⟨hwComplex, by rw [hw]; exact hv⟩

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.InfinitePlaceNegativeRoot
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
# Complex conjugation on a negative quadratic Kummer root
-/

open scoped Classical ComplexConjugate ComplexOrder NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory

variable (K : Type) [Field K] [NumberField K]

/-- At a real place where the quadratic radicand is negative, the actual
infinite-place Artin value of `-1` sends the chosen Kummer root to its
negative. -/
theorem chosenInfinitePlaceArtin_neg_one_apply_kummerRoot_of_real_of_radical_neg
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (b : Kˣ)
    (hn : (n : ℕ) = 2) (hv : v.IsReal)
    (hb : InfinitePlace.embedding_of_isReal hv (b : K) < 0) :
    let L := chosenSimpleKummerExtension K n hnK b
    letI : FiniteDimensional K L :=
      chosenSimpleKummerExtension_finiteDimensional K n hnK b
    letI : IsAbelianGalois K L :=
      chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
    letI : NumberField L := NumberField.of_module_finite K L
    let beta : L := (chosenSimpleKummerRootUnit K n hnK b : Lˣ)
    chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v
        (-1 : v.Completionˣ) beta = -beta := by
  let L := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let : NumberField L := NumberField.of_module_finite K L
  let beta : L := (chosenSimpleKummerRootUnit K n hnK b : Lˣ)
  have hbeta : beta ^ 2 = algebraMap K L (b : K) := by
    have hunit := congrArg Units.val
      (chosenSimpleKummerRootUnit_pow K n hnK b)
    rw [hn] at hunit
    exact hunit
  let w := chosenInfinitePlaceAbove (L := L) v
  have hw : w.comap (algebraMap K L) = v :=
    chosenInfinitePlaceAbove_comap (L := L) v
  have hcomapReal : (w.comap (algebraMap K L)).IsReal := by
    rw [hw]
    exact hv
  have hcomp :=
    InfinitePlace.comap_embedding_of_isReal
      (algebraMap K L) hcomapReal
  have hsq :
      (w.embedding beta) ^ 2 =
        (InfinitePlace.embedding_of_isReal hv (b : K) : ℂ) := by
    calc
      (w.embedding beta) ^ 2 = w.embedding (beta ^ 2) := by rw [map_pow]
      _ = w.embedding (algebraMap K L (b : K)) := by rw [hbeta]
      _ = (w.comap (algebraMap K L)).embedding (b : K) := by
        rw [hcomp]
        rfl
      _ = v.embedding (b : K) := by rw [hw]
      _ = (InfinitePlace.embedding_of_isReal hv (b : K) : ℂ) := by
        rw [InfinitePlace.embedding_of_isReal_apply]
  have hnonpos : (w.embedding beta) ^ 2 ≤ (0 : ℂ) := by
    rw [hsq]
    exact (Complex.real_le_real).2 hb.le
  have hre : (w.embedding beta).re = 0 :=
    Complex.sq_nonpos_iff.mp hnonpos
  have hstar : star (w.embedding beta) = -w.embedding beta := by
    apply Complex.ext
    · simp [hre]
    · simp
  have hRamified : w.IsRamified K := by
    simpa only [L, w] using
      chosenSimpleKummerExtension_chosenInfinitePlace_isRamified_of_real_of_radical_neg
        K n hnK hmu v b hn hv hb
  have hConj :=
    chosenInfinitePlaceArtinMonoidHom_neg_one_isConj_of_ramified
      (K := K) (L := L) v hRamified
  apply w.embedding.injective
  calc
    w.embedding
        (chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v
          (-1 : v.Completionˣ) beta) =
        star (w.embedding beta) := hConj.eq beta
    _ = -w.embedding beta := hstar
    _ = w.embedding (-beta) := by rw [map_neg]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.InfinitePlaceNegativeUnit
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
# Negative units and the real infinite-place Artin map
-/

open scoped Classical NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable (K : Type) [Field K] [NumberField K]

private theorem ringEquiv_unit_div_neg_one
    {F : Type*} [Field F] (e : F ≃+* ℝ) (x : Fˣ) :
    e ((x / (-1 : Fˣ) : Fˣ) : F) = -e (x : F) := by
  calc
    e ((x / (-1 : Fˣ) : Fˣ) : F) =
        e (x : F) / e (-1 : F) :=
      by
        rw [Units.val_div_eq_div_val]
        exact map_div₀ e (x : F) (-1 : F)
    _ = -e (x : F) := by
      rw [map_neg, map_one, div_neg, div_one]

private theorem monoidHom_eq_of_div_apply_eq_one
    {G H : Type*} [Group G] [Monoid H]
    (f : G →* H) (x y : G) (h : f (x / y) = 1) :
    f x = f y := by
  calc
    f x = f ((x / y) * y) := by simp
    _ = f (x / y) * f y := map_mul f _ _
    _ = f y := by rw [h, one_mul]

omit [NumberField K] in
/-- At a real infinite place, the Artin value of a negative global unit is
the Artin value of `-1`. -/
theorem chosenInfinitePlaceArtin_globalUnit_eq_neg_one_of_real_of_neg
    {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (v : InfinitePlace K) (hv : v.IsReal) (a : Kˣ)
    (ha : InfinitePlace.embedding_of_isReal hv (a : K) < 0) :
    chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v
        (Units.map (algebraMap K v.Completion).toMonoidHom a) =
      chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v
        (-1 : v.Completionˣ) := by
  let e : v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal hv
  let a_v : v.Completionˣ :=
    Units.map (algebraMap K v.Completion).toMonoidHom a
  let q : v.Completionˣ := a_v / (-1 : v.Completionˣ)
  have haCoord :
      e (a_v : v.Completion) =
        InfinitePlace.embedding_of_isReal hv (a : K) :=
    realInfinitePlace_globalUnit_realCoordinate K v hv a
  have hqCoord :
      e (q : v.Completion) =
        -InfinitePlace.embedding_of_isReal hv (a : K) := by
    rw [show e (q : v.Completion) = -e (a_v : v.Completion) by
      exact ringEquiv_unit_div_neg_one e a_v]
    rw [haCoord]
  have hqPos : 0 < e (q : v.Completion) := by
    rw [hqCoord]
    linarith
  let artin := chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v
  have hqArtin : artin q = 1 := by
    exact chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
      (K := K) (L := L) v hv q hqPos
  change artin a_v = artin (-1 : v.Completionˣ)
  apply monoidHom_eq_of_div_apply_eq_one artin
  simpa only [q] using hqArtin

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.InfinitePlaceNegative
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
# The negative-negative real infinite-place Hilbert factor
-/

open scoped Classical NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory

variable (K : Type) [Field K] [NumberField K]

/-- In the quadratic real case with both arguments negative, the actual
infinite-place Kummer root character is `-1`. -/
theorem infinitePlaceKummerRootCharacter_eq_neg_one_of_real_of_neg_neg
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ)
    (hn : (n : ℕ) = 2) (hv : v.IsReal)
    (ha : InfinitePlace.embedding_of_isReal hv (a : K) < 0)
    (hb : InfinitePlace.embedding_of_isReal hv (b : K) < 0) :
    let negOne : nthRootsSubgroup K (n : ℕ) :=
      ⟨(-1 : Kˣ), by simp [hn]⟩
    infinitePlaceKummerRootCharacter K n hnK hmu v a b = negOne := by
  let L := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let : NumberField L := NumberField.of_module_finite K L
  let a_v : v.Completionˣ :=
    Units.map (algebraMap K v.Completion).toMonoidHom a
  let beta : Lˣ := chosenSimpleKummerRootUnit K n hnK b
  let sigma : Gal(L/K) :=
    chosenInfinitePlaceArtinMonoidHom (K := K) (L := L) v a_v
  let negOne : nthRootsSubgroup K (n : ℕ) :=
    ⟨(-1 : Kˣ), by simp [hn]⟩
  have hArtin :
      sigma = chosenInfinitePlaceArtinMonoidHom
        (K := K) (L := L) v (-1 : v.Completionˣ) := by
    exact chosenInfinitePlaceArtin_globalUnit_eq_neg_one_of_real_of_neg
      K v hv a ha
  have haction :
      chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v (-1 : v.Completionˣ) (beta : L) =
        -(beta : L) := by
    change
      chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v (-1 : v.Completionˣ)
            ((chosenSimpleKummerRootUnit K n hnK b : Lˣ) : L) =
        -((chosenSimpleKummerRootUnit K n hnK b : Lˣ) : L)
    exact
      chosenInfinitePlaceArtin_neg_one_apply_kummerRoot_of_real_of_radical_neg
        K n hnK hmu v b hn hv hb
  have hroot :
      rootQuotient (K := K) (L := L) beta sigma =
        Units.map (algebraMap K L).toMonoidHom negOne.1 := by
    apply Units.ext
    simp only [rootQuotient, Units.val_div_eq_div_val, Units.coe_map]
    change sigma (beta : L) / (beta : L) =
      algebraMap K L (-1 : K)
    rw [hArtin, haction]
    simp
  apply nthRootsSubgroupMap_injective K L (n : ℕ)
  change
    nthRootsSubgroupMap K L (n : ℕ)
        ((nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu).symm
          (chosenSimpleKummerRootCharacter K n hnK hmu b sigma)) =
      nthRootsSubgroupMap K L (n : ℕ) negOne
  calc
    nthRootsSubgroupMap K L (n : ℕ)
        ((nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu).symm
          (chosenSimpleKummerRootCharacter K n hnK hmu b sigma)) =
        chosenSimpleKummerRootCharacter K n hnK hmu b sigma := by
      exact
        (nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu).apply_symm_apply _
    _ = nthRootsSubgroupMap K L (n : ℕ) negOne := by
      apply Subtype.ext
      rw [chosenSimpleKummerRootCharacter_apply]
      exact hroot

/-- The explicit Hilbert factor and the Kummer root character agree in the
negative-negative quadratic real branch. -/
theorem infinitePlaceKummerRootCharacter_localGlobal_of_real_of_neg_neg
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ)
    (hn : (n : ℕ) = 2) (hv : v.IsReal)
    (ha : InfinitePlace.embedding_of_isReal hv (a : K) < 0)
    (hb : InfinitePlace.embedding_of_isReal hv (b : K) < 0) :
    infinitePlaceKummerRootCharacter K n hnK hmu v a b =
      infinitePlaceHilbertSymbol K n v a b := by
  let negOne : nthRootsSubgroup K (n : ℕ) :=
    ⟨(-1 : Kˣ), by simp [hn]⟩
  calc
    infinitePlaceKummerRootCharacter K n hnK hmu v a b = negOne :=
      infinitePlaceKummerRootCharacter_eq_neg_one_of_real_of_neg_neg
        K n hnK hmu v a b hn hv ha hb
    _ = infinitePlaceHilbertSymbol K n v a b := by
      apply Subtype.ext
      simp [negOne, infinitePlaceHilbertSymbol, hn, hv, ha, hb]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.InfinitePlaceRealComparison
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
# Complete infinite-place Kummer root-character comparison
-/

open scoped Classical NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory

variable (K : Type) [Field K] [NumberField K]

omit [NumberField K] in
/-- A global unit positive at a real place has trivial infinite-place Kummer
root character. -/
theorem infinitePlaceKummerRootCharacter_eq_one_of_real_of_left_pos
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ) (hv : v.IsReal)
    (ha : 0 < InfinitePlace.embedding_of_isReal hv (a : K)) :
    infinitePlaceKummerRootCharacter K n hnK hmu v a b = 1 := by
  let L := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let a_v : v.Completionˣ :=
    Units.map (algebraMap K v.Completion).toMonoidHom a
  have haCoord :
      InfinitePlace.Completion.ringEquivRealOfIsReal hv
          (a_v : v.Completion) =
        InfinitePlace.embedding_of_isReal hv (a : K) :=
    realInfinitePlace_globalUnit_realCoordinate K v hv a
  have hArtin :
      chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v a_v = 1 :=
    chosenInfinitePlaceArtinMonoidHom_eq_one_of_real_pos
      (K := K) (L := L) v hv a_v (haCoord.symm ▸ ha)
  change
    (nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu).symm
        (chosenSimpleKummerRootCharacter K n hnK hmu b
          (chosenInfinitePlaceArtinMonoidHom
            (K := K) (L := L) v a_v)) = 1
  rw [hArtin, map_one, map_one]

omit [NumberField K] in
/-- In the quadratic real case, positivity of the first argument gives the
explicit local--global comparison. -/
theorem infinitePlaceKummerRootCharacter_localGlobal_of_real_of_left_pos
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ)
    (hn : (n : ℕ) = 2) (hv : v.IsReal)
    (ha : 0 < InfinitePlace.embedding_of_isReal hv (a : K)) :
    infinitePlaceKummerRootCharacter K n hnK hmu v a b =
      infinitePlaceHilbertSymbol K n v a b := by
  rw [infinitePlaceKummerRootCharacter_eq_one_of_real_of_left_pos
    K n hnK hmu v a b hv ha]
  have haNotNeg :
      ¬InfinitePlace.embedding_of_isReal hv (a : K) < 0 :=
    not_lt_of_ge ha.le
  symm
  apply Subtype.ext
  simp [infinitePlaceHilbertSymbol, hn, hv, haNotNeg]

/-- Complete quadratic comparison at a real infinite place. -/
theorem infinitePlaceKummerRootCharacter_localGlobal_of_real_of_two
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ)
    (hn : (n : ℕ) = 2) (hv : v.IsReal) :
    infinitePlaceKummerRootCharacter K n hnK hmu v a b =
      infinitePlaceHilbertSymbol K n v a b := by
  have haNe : InfinitePlace.embedding_of_isReal hv (a : K) ≠ 0 := by
    intro haZero
    apply a.ne_zero
    apply (InfinitePlace.embedding_of_isReal hv).injective
    exact haZero.trans (InfinitePlace.embedding_of_isReal hv).map_zero.symm
  rcases lt_trichotomy
      (InfinitePlace.embedding_of_isReal hv (a : K)) 0 with
    haNeg | haZero | haPos
  · have hbNe : InfinitePlace.embedding_of_isReal hv (b : K) ≠ 0 := by
      intro hbZero
      apply b.ne_zero
      apply (InfinitePlace.embedding_of_isReal hv).injective
      exact hbZero.trans (InfinitePlace.embedding_of_isReal hv).map_zero.symm
    rcases lt_trichotomy
        (InfinitePlace.embedding_of_isReal hv (b : K)) 0 with
      hbNeg | hbZero | hbPos
    · exact
        infinitePlaceKummerRootCharacter_localGlobal_of_real_of_neg_neg
          K n hnK hmu v a b hn hv haNeg hbNeg
    · exact False.elim (hbNe hbZero)
    · exact
        infinitePlaceKummerRootCharacter_localGlobal_of_real_of_radical_pos
          K n hnK hmu v a b hn hv hbPos
  · exact False.elim (haNe haZero)
  · exact
      infinitePlaceKummerRootCharacter_localGlobal_of_real_of_left_pos
        K n hnK hmu v a b hn hv haPos

/-- At every infinite place, the actual infinite-place Artin root character
equals the explicit Hilbert factor. -/
theorem infinitePlaceKummerRootCharacter_localGlobal
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : InfinitePlace K) (a b : Kˣ) :
    infinitePlaceKummerRootCharacter K n hnK hmu v a b =
      infinitePlaceHilbertSymbol K n v a b := by
  by_cases hv : v.IsReal
  · have hnLe : (n : ℕ) ≤ 2 := by
      by_contra hnLarge
      have hTwoLt : 2 < (n : ℕ) := by omega
      obtain ⟨zeta, hzeta⟩ := hmu
      have hRealZero : InfinitePlace.nrRealPlaces K = 0 :=
        InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
          hTwoLt ((mem_primitiveRoots n.pos).mp hzeta)
      have hRealPos : 0 < InfinitePlace.nrRealPlaces K :=
        Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
      omega
    have hnPos : 0 < (n : ℕ) := n.pos
    have hnCases : (n : ℕ) = 1 ∨ (n : ℕ) = 2 := by
      omega
    rcases hnCases with hnOne | hnTwo
    · apply Subtype.ext
      have hleft :=
        (infinitePlaceKummerRootCharacter K n hnK hmu v a b).2
      have hright := (infinitePlaceHilbertSymbol K n v a b).2
      have hleftOne :
          (infinitePlaceKummerRootCharacter K n hnK hmu v a b).1 = 1 := by
        calc
          (infinitePlaceKummerRootCharacter K n hnK hmu v a b).1 =
              (infinitePlaceKummerRootCharacter K n hnK hmu v a b).1 ^ 1 :=
            (pow_one _).symm
          _ = (infinitePlaceKummerRootCharacter K n hnK hmu v a b).1 ^
                (n : ℕ) := congrArg
                  (fun m : ℕ =>
                    (infinitePlaceKummerRootCharacter
                      K n hnK hmu v a b).1 ^ m) hnOne.symm
          _ = 1 := hleft
      have hrightOne :
          (infinitePlaceHilbertSymbol K n v a b).1 = 1 := by
        calc
          (infinitePlaceHilbertSymbol K n v a b).1 =
              (infinitePlaceHilbertSymbol K n v a b).1 ^ 1 :=
            (pow_one _).symm
          _ = (infinitePlaceHilbertSymbol K n v a b).1 ^ (n : ℕ) :=
            congrArg
              (fun m : ℕ => (infinitePlaceHilbertSymbol K n v a b).1 ^ m)
              hnOne.symm
          _ = 1 := hright
      exact hleftOne.trans hrightOne.symm
    · exact
        infinitePlaceKummerRootCharacter_localGlobal_of_real_of_two
          K n hnK hmu v a b hnTwo hv
  · have hvComplex : v.IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.mp hv
    exact
      infinitePlaceKummerRootCharacter_localGlobal_of_isComplex
        K n hnK hmu v a b hvComplex

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.BigHilbertClassFieldOverOriginalBase
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The big Hilbert class field over the original number field

The selected big Hilbert class field is constructed over a canonical
fixed-field copy of the input number field.  The canonical equivalence
with the original field supplies the actual scalar map used here.  Thus
the selected field is a finite abelian Galois extension of the original
number field, with degree equal to the narrow class number.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

variable (K : Type) [Field K] [NumberField K]

/-- The canonical base fixed field of the big Hilbert realization,
regarded as an algebra over the original number field. -/
noncomputable instance bigHilbertClassFieldBaseAlgebraOverOriginal :
    Algebra K (bigHilbertClassFieldBase K) :=
  (bigHilbertClassFieldBaseEquiv (K := K)).toRingHom.toAlgebra

/-- The canonical base-field identification as an equivalence of
algebras over the original number field. -/
noncomputable def bigHilbertClassFieldBaseEquivOverOriginal :
    K ≃ₐ[K] bigHilbertClassFieldBase K :=
  AlgEquiv.ofRingEquiv
    (f :=
      (bigHilbertClassFieldBaseEquiv (K := K)).toRingEquiv)
    (fun _ => rfl)

/-- The selected big Hilbert class field as an algebra over the
original number field. -/
noncomputable instance bigHilbertClassFieldAlgebraOverOriginal :
    Algebra K (bigHilbertClassField K) :=
  ((algebraMap
      (bigHilbertClassFieldBase K)
      (bigHilbertClassField K)).comp
    (algebraMap K
      (bigHilbertClassFieldBase K))).toAlgebra

/-- The scalar map into the selected big Hilbert class field is the
canonical base equivalence followed by fixed-field inclusion. -/
@[simp]
theorem bigHilbertClassField_algebraMap_original
    (x : K) :
    algebraMap K (bigHilbertClassField K) x =
      algebraMap
        (bigHilbertClassFieldBase K)
        (bigHilbertClassField K)
        (bigHilbertClassFieldBaseEquiv (K := K) x) :=
  rfl

/-- The canonical base fixed field has degree one over the original
number field. -/
noncomputable instance
    bigHilbertClassFieldBaseFiniteDimensionalOverOriginal :
    FiniteDimensional K (bigHilbertClassFieldBase K) :=
  (bigHilbertClassFieldBaseEquivOverOriginal K)
    |>.toLinearEquiv.finiteDimensional

/-- The original field, its fixed-field copy, and the selected big
Hilbert class field form the literal scalar tower. -/
noncomputable instance bigHilbertClassFieldScalarTowerOverOriginal :
    IsScalarTower K
      (bigHilbertClassFieldBase K)
      (bigHilbertClassField K) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The selected big Hilbert class field is finite-dimensional over
the original number field. -/
noncomputable instance
    bigHilbertClassFieldFiniteDimensionalOverOriginal :
    FiniteDimensional K (bigHilbertClassField K) :=
  FiniteDimensional.trans K
    (bigHilbertClassFieldBase K)
    (bigHilbertClassField K)

/-- The canonical base fixed field has relative degree one. -/
@[simp]
theorem bigHilbertClassFieldBase_finrank_over_original :
    Module.finrank K (bigHilbertClassFieldBase K) = 1 := by
  simpa only [Module.finrank_self] using
    (LinearEquiv.finrank_eq
      (bigHilbertClassFieldBaseEquivOverOriginal K).toLinearEquiv).symm

/-- The degree of the selected big Hilbert class field over the
original number field is the order of the narrow class group. -/
theorem bigHilbertClassField_finrank_over_original_eq_narrowClassGroup_card :
    Module.finrank K (bigHilbertClassField K) =
      Nat.card (RayClass.NarrowClassGroup K) := by
  calc
    Module.finrank K (bigHilbertClassField K) =
        (bigHilbertClassFieldNormSubgroup (K := K)).index :=
      closedFiniteIndexClassField_finrank_eq_index
        (bigHilbertClassFieldNormSubgroup (K := K))
        (bigHilbertClassFieldNormSubgroup_isClosed (K := K))
    _ = Nat.card
          (IdeleClassGroup K ⧸
            bigHilbertClassFieldNormSubgroup (K := K)) :=
      Subgroup.index_eq_card
        (bigHilbertClassFieldNormSubgroup (K := K))
    _ = Nat.card (RayClass.NarrowClassGroup K) :=
      Nat.card_congr
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toEquiv

/-- The selected big Hilbert class field is Galois over the original
number field. -/
noncomputable instance bigHilbertClassFieldIsGaloisOverOriginal :
    IsGalois K (bigHilbertClassField K) := by
  let e :=
    bigHilbertClassFieldBaseEquiv (K := K)
  apply IsGalois.of_equiv_equiv
    (F := bigHilbertClassFieldBase K)
    (E := bigHilbertClassField K)
    (f := e.symm.toRingEquiv)
    (g := RingEquiv.refl (bigHilbertClassField K))
  apply RingHom.ext
  intro x
  calc
    ((algebraMap K (bigHilbertClassField K)).comp
        e.symm.toRingEquiv) x =
        algebraMap K (bigHilbertClassField K) (e.symm x) := rfl
    _ = algebraMap
          (bigHilbertClassFieldBase K)
          (bigHilbertClassField K)
          (bigHilbertClassFieldBaseEquiv (K := K) (e.symm x)) :=
      bigHilbertClassField_algebraMap_original
        (K := K) (e.symm x)
    _ = algebraMap
          (bigHilbertClassFieldBase K)
          (bigHilbertClassField K) x := by
      simpa only [e] using
        congrArg
          (algebraMap
            (bigHilbertClassFieldBase K)
            (bigHilbertClassField K))
          ((bigHilbertClassFieldBaseEquiv
            (K := K)).apply_symm_apply x)
    _ = ((RingEquiv.refl
            (bigHilbertClassField K)).toRingHom.comp
          (algebraMap
            (bigHilbertClassFieldBase K)
            (bigHilbertClassField K))) x := rfl

/-- The selected big Hilbert class field is an abelian Galois
extension of the original number field. -/
noncomputable instance bigHilbertClassFieldIsAbelianGaloisOverOriginal :
    IsAbelianGalois K (bigHilbertClassField K) :=
  IsAbelianGalois.of_base_equiv
    (bigHilbertClassFieldBaseEquiv (K := K)).toRingEquiv
    (bigHilbertClassField_algebraMap_original (K := K))

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.BigOriginal
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Big Hilbert reciprocity over the original number field

The original-base specialization is compiled separately from the realized-base
specialization and reuses the shared reciprocity transport provider.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

local instance
    bigHilbertClassFieldReciprocityOverOriginalIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

/-- Over the original number field scalar structure, the actual norm
range of the selected big Hilbert class field is exactly the intrinsic
big-Hilbert norm subgroup. -/
theorem bigHilbertClassField_ideleClassNorm_range_over_original :
    (_root_.ideleClassNorm K (bigHilbertClassField K)).range =
      bigHilbertClassFieldNormSubgroup (K := K) := by
  let e :=
    bigHilbertClassFieldBaseEquiv (K := K)
  let g :=
    (ideleClassCongr e).toMonoidHom
  apply
    Subgroup.map_injective
      (f := g)
      (ideleClassCongr e).injective
  calc
    ((_root_.ideleClassNorm K
          (bigHilbertClassField K)).range).map g =
        (_root_.ideleClassNorm
          (bigHilbertClassFieldBase K)
          (bigHilbertClassField K)).range := by
      exact
        ordinaryIdeleClassNorm_range_map_congrOfAlgEquiv
          e
          (AlgEquiv.refl
            (R := ℚ) (A₁ := bigHilbertClassField K))
          (fun x => by
            exact bigHilbertClassField_algebraMap_original K x)
    _ =
        bigHilbertClassFieldNormSubgroup
          (K := bigHilbertClassFieldBase K) :=
      bigHilbertClassField_ideleClassNorm_range_eq_intrinsic
        (K := K)
    _ =
        (bigHilbertClassFieldNormSubgroup (K := K)).map g :=
      (bigHilbertClassFieldNormSubgroup_map_ideleClassCongr e).symm

/-- Global reciprocity for the selected big Hilbert class field over
the original number field gives the narrow ideal class group directly,
without a residual fixed-field transport. -/
 noncomputable def
    bigHilbertClassFieldReciprocityOverOriginalData :
    {e : Gal((bigHilbertClassField K) / K) ≃*
        RayClass.NarrowClassGroup K //
      ∀ c : IdeleClassGroup K,
        e (globalNormResidueMonoidHom K
            (bigHilbertClassField K) c) =
          bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K)
            (QuotientGroup.mk'
              (bigHilbertClassFieldNormSubgroup (K := K)) c)} := by
  let d := hilbertClassFieldGlobalReciprocityTransportData
    (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassField_ideleClassNorm_range_over_original
      (K := K))
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K))
  refine ⟨d.1, ?_⟩
  intro c
  exact d.2 c

/-- The direct reciprocity equivalence for the big Hilbert class field,
using the original number field as the scalar base. -/
noncomputable def
    bigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal :
    Gal((bigHilbertClassField K) / K) ≃*
      RayClass.NarrowClassGroup K :=
  (bigHilbertClassFieldReciprocityOverOriginalData (K := K)).1

/-- The direct big-Hilbert reciprocity equivalence sends the genuine
global norm-residue symbol to its narrow ideal class. -/
@[simp]
theorem
    bigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_globalNormResidue
    (c : IdeleClassGroup K) :
    bigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal
        (K := K)
        (globalNormResidueMonoidHom K
          (bigHilbertClassField K) c) =
      bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K)
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)) c) := by
  exact
    (bigHilbertClassFieldReciprocityOverOriginalData (K := K)).2 c

/-- On an actual idèle, direct big-Hilbert reciprocity is its narrow
ideal class. -/
@[simp]
theorem bigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_idele
    (a : IdeleGroup K) :
    bigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal
        (K := K)
        (globalNormResidueMonoidHom K
          (bigHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K)) a := by
  exact
    ((bigHilbertClassFieldReciprocityOverOriginalData (K := K)).2
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a)).trans
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk
        (K := K) a)

end GlobalClassFields
end GlobalClassFieldTheory

end

end
