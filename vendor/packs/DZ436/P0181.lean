-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0168
public import DZ436.P0173
public import DZ436.P0162
public import DZ436.P0177
public import DZ436.P0083
public import DZ436.P0152
public import DZ436.P0153
public import DZ436.P0145
public import DZ436.P0159
public import DZ436.P0157
public import DZ436.P0178
public import DZ436.P0111
public import DZ436.P0053

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.SmallActual
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Small Hilbert reciprocity over the realized base field

This leaf specializes the shared reciprocity transport to the actual base
field of the selected small Hilbert class field.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

local instance
    smallHilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

/-- The actual norm range of the selected small Hilbert class field is
the intrinsic small-Hilbert norm subgroup of its actual base field. -/
theorem smallHilbertClassField_ideleClassNorm_range_eq_intrinsic :
    (_root_.ideleClassNorm
      (smallHilbertClassFieldBase K)
      (smallHilbertClassField K)).range =
      smallHilbertClassFieldNormSubgroup
        (K := smallHilbertClassFieldBase K) := by
  rw [smallHilbertClassField_ideleClassNorm_range]
  exact
    smallHilbertClassFieldNormSubgroup_map_ideleClassCongr
      (smallHilbertClassFieldBaseEquiv (K := K))

/-- Global reciprocity identifies the genuine Galois group of the
selected small Hilbert class field with the ordinary ideal class group
of the original number field. -/
 noncomputable def smallHilbertClassFieldReciprocityData :
    {e : Gal((smallHilbertClassField K) /
          (smallHilbertClassFieldBase K)) ≃*
        ClassGroup (𝓞 K) //
      ∀ c : IdeleClassGroup (smallHilbertClassFieldBase K),
        e (globalNormResidueMonoidHom
            (smallHilbertClassFieldBase K)
            (smallHilbertClassField K) c) =
          smallHilbertClassGroupCongr
            (smallHilbertClassFieldBaseEquiv (K := K)).symm
            (smallHilbertClassFieldQuotientEquivClassGroup
              (K := smallHilbertClassFieldBase K)
              (QuotientGroup.mk'
                (smallHilbertClassFieldNormSubgroup
                  (K := smallHilbertClassFieldBase K)) c))} := by
  let d := hilbertClassFieldGlobalReciprocityTransportData
    (smallHilbertClassFieldNormSubgroup
      (K := smallHilbertClassFieldBase K))
    (smallHilbertClassField_ideleClassNorm_range_eq_intrinsic
      (K := K))
    ((smallHilbertClassFieldQuotientEquivClassGroup
        (K := smallHilbertClassFieldBase K)).trans
      (smallHilbertClassGroupCongr
        (smallHilbertClassFieldBaseEquiv (K := K)).symm))
  refine ⟨d.1, ?_⟩
  intro c
  exact d.2 c

/-- The reciprocity equivalence from the actual small Hilbert Galois group
to the ordinary ideal class group of the original number field. -/
noncomputable def smallHilbertClassFieldGaloisEquivClassGroup :
    Gal((smallHilbertClassField K) /
        (smallHilbertClassFieldBase K)) ≃*
      ClassGroup (𝓞 K) :=
  (smallHilbertClassFieldReciprocityData (K := K)).1

/-- Under the small-Hilbert reciprocity equivalence, the actual global
norm-residue symbol of an idèle class is its ordinary ideal class,
transported back from the concrete base fixed field to the original
number field. -/
@[simp]
theorem smallHilbertClassFieldGaloisEquivClassGroup_globalNormResidue
    (c : IdeleClassGroup (smallHilbertClassFieldBase K)) :
    smallHilbertClassFieldGaloisEquivClassGroup (K := K)
        (globalNormResidueMonoidHom
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K) c) =
      smallHilbertClassGroupCongr
        (smallHilbertClassFieldBaseEquiv (K := K)).symm
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := smallHilbertClassFieldBase K)
          (QuotientGroup.mk'
            (smallHilbertClassFieldNormSubgroup
              (K := smallHilbertClassFieldBase K)) c)) := by
  exact (smallHilbertClassFieldReciprocityData (K := K)).2 c

/-- Representative form of small-Hilbert reciprocity: the global
norm-residue symbol of an actual idèle maps to its ordinary ideal
class, with only the canonical base-field transport remaining. -/
@[simp]
theorem smallHilbertClassFieldGaloisEquivClassGroup_idele
    (a : IdeleGroup (smallHilbertClassFieldBase K)) :
    smallHilbertClassFieldGaloisEquivClassGroup (K := K)
        (globalNormResidueMonoidHom
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup
              (smallHilbertClassFieldBase K)) a)) =
      smallHilbertClassGroupCongr
        (smallHilbertClassFieldBaseEquiv (K := K)).symm
        (IdeleGroup.idealClass a) := by
  calc
    _ = smallHilbertClassGroupCongr
          (smallHilbertClassFieldBaseEquiv (K := K)).symm
          (smallHilbertClassFieldQuotientEquivClassGroup
            (K := smallHilbertClassFieldBase K)
            (QuotientGroup.mk'
              (smallHilbertClassFieldNormSubgroup
                (K := smallHilbertClassFieldBase K))
              (QuotientGroup.mk'
                (IdeleGroup.principalSubgroup
                  (smallHilbertClassFieldBase K)) a))) :=
      (smallHilbertClassFieldReciprocityData (K := K)).2 _
    _ = _ :=
      congrArg
        (smallHilbertClassGroupCongr
          (smallHilbertClassFieldBaseEquiv (K := K)).symm)
        (smallHilbertClassFieldQuotientEquivClassGroup_mk
          (K := smallHilbertClassFieldBase K) a)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertClassFieldOverOriginalBase
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The small Hilbert class field over the original number field

The finite class-field construction realizes the small Hilbert class
field over a canonical fixed-field copy of the input number field.
The fixed-field copy is canonically `ℚ`-algebra equivalent to the
original field.  This file uses that equivalence as the actual scalar
map, so the selected Hilbert class field becomes a finite abelian
Galois extension of the original field itself.

This is the scalar structure used by the final extension-of-ideals map
in the principal ideal theorem.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

variable (K : Type) [Field K] [NumberField K]

/-- The canonical fixed-field copy underlying the selected small
Hilbert class field, regarded as an algebra over the original number
field. -/
noncomputable instance smallHilbertClassFieldBaseAlgebraOverOriginal :
    Algebra K (smallHilbertClassFieldBase K) :=
  (smallHilbertClassFieldBaseEquiv (K := K)).toRingHom.toAlgebra

/-- The canonical base-field identification, now regarded as an
equivalence of algebras over the original field. -/
noncomputable def smallHilbertClassFieldBaseEquivOverOriginal :
    K ≃ₐ[K] smallHilbertClassFieldBase K :=
  AlgEquiv.ofRingEquiv
    (f :=
      (smallHilbertClassFieldBaseEquiv (K := K)).toRingEquiv)
    (fun _ => rfl)

/-- The selected small Hilbert class field, regarded as an algebra over
the original number field through the canonical fixed-field copy. -/
noncomputable instance smallHilbertClassFieldAlgebraOverOriginal :
    Algebra K (smallHilbertClassField K) :=
  ((algebraMap
      (smallHilbertClassFieldBase K)
      (smallHilbertClassField K)).comp
    (algebraMap K
      (smallHilbertClassFieldBase K))).toAlgebra

/-- The scalar map from the original number field into the selected
small Hilbert class field is literally the canonical base equivalence
followed by the fixed-field inclusion. -/
@[simp]
theorem smallHilbertClassField_algebraMap_original
    (x : K) :
    algebraMap K (smallHilbertClassField K) x =
      algebraMap
        (smallHilbertClassFieldBase K)
        (smallHilbertClassField K)
        (smallHilbertClassFieldBaseEquiv (K := K) x) :=
  rfl

/-- The canonical fixed-field copy has degree one over the original
number field. -/
noncomputable instance
    smallHilbertClassFieldBaseFiniteDimensionalOverOriginal :
    FiniteDimensional K (smallHilbertClassFieldBase K) :=
  (smallHilbertClassFieldBaseEquivOverOriginal K)
    |>.toLinearEquiv.finiteDimensional

/-- The original field, its canonical fixed-field copy, and the
selected small Hilbert class field form the literal scalar tower used
by extension of ideals. -/
noncomputable instance smallHilbertClassFieldScalarTowerOverOriginal :
    IsScalarTower K
      (smallHilbertClassFieldBase K)
      (smallHilbertClassField K) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The selected small Hilbert class field is finite-dimensional over
the original number field. -/
noncomputable instance
    smallHilbertClassFieldFiniteDimensionalOverOriginal :
    FiniteDimensional K (smallHilbertClassField K) :=
  FiniteDimensional.trans K
    (smallHilbertClassFieldBase K)
    (smallHilbertClassField K)

/-- The canonical fixed-field copy has relative degree one over the
original number field. -/
@[simp]
theorem smallHilbertClassFieldBase_finrank_over_original :
    Module.finrank K (smallHilbertClassFieldBase K) = 1 := by
  simpa only [Module.finrank_self] using
    (LinearEquiv.finrank_eq
      (smallHilbertClassFieldBaseEquivOverOriginal K).toLinearEquiv).symm

/-- The degree of the selected small Hilbert class field over the
original number field is its ordinary class number. -/
theorem smallHilbertClassField_finrank_over_original_eq_classNumber :
    Module.finrank K (smallHilbertClassField K) =
      NumberField.classNumber K := by
  calc
    Module.finrank K (smallHilbertClassField K) =
        (smallHilbertClassFieldNormSubgroup (K := K)).index :=
      closedFiniteIndexClassField_finrank_eq_index
        (smallHilbertClassFieldNormSubgroup (K := K))
        (smallHilbertClassFieldNormSubgroup_isClosed (K := K))
    _ = Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup (K := K)) :=
      Subgroup.index_eq_card
        (smallHilbertClassFieldNormSubgroup (K := K))
    _ = NumberField.classNumber K :=
      smallHilbertClassFieldQuotient_card_eq_classNumber
        (K := K)

/-- The selected small Hilbert class field is Galois over the original
number field, not only over its canonically equivalent fixed-field
copy. -/
noncomputable instance smallHilbertClassFieldIsGaloisOverOriginal :
    IsGalois K (smallHilbertClassField K) := by
  let e :=
    smallHilbertClassFieldBaseEquiv (K := K)
  apply IsGalois.of_equiv_equiv
    (F := smallHilbertClassFieldBase K)
    (E := smallHilbertClassField K)
    (f := e.symm.toRingEquiv)
    (g := RingEquiv.refl (smallHilbertClassField K))
  apply RingHom.ext
  intro x
  calc
    ((algebraMap K (smallHilbertClassField K)).comp
        e.symm.toRingEquiv) x =
        algebraMap K (smallHilbertClassField K) (e.symm x) := rfl
    _ = algebraMap
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K)
          (smallHilbertClassFieldBaseEquiv (K := K) (e.symm x)) :=
      smallHilbertClassField_algebraMap_original
        (K := K) (e.symm x)
    _ = algebraMap
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K) x := by
      simpa only [e] using
        congrArg
          (algebraMap
            (smallHilbertClassFieldBase K)
            (smallHilbertClassField K))
          ((smallHilbertClassFieldBaseEquiv
            (K := K)).apply_symm_apply x)
    _ = ((RingEquiv.refl
            (smallHilbertClassField K)).toRingHom.comp
          (algebraMap
            (smallHilbertClassFieldBase K)
            (smallHilbertClassField K))) x := rfl

/-- The selected small Hilbert class field is an abelian Galois
extension of the original number field. -/
noncomputable instance
    smallHilbertClassFieldIsAbelianGaloisOverOriginal :
    IsAbelianGalois K (smallHilbertClassField K) :=
  IsAbelianGalois.of_base_equiv
    (smallHilbertClassFieldBaseEquiv (K := K)).toRingEquiv
    (smallHilbertClassField_algebraMap_original (K := K))

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.SmallOriginal
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Small Hilbert reciprocity over the original number field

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
    smallHilbertClassFieldReciprocityOverOriginalIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  hilbertClassFieldReciprocityIdeleClassGroupIsMulCommutative

/-- Over the original number field scalar structure, the actual norm
range of the selected small Hilbert class field is exactly the
intrinsic small-Hilbert norm subgroup. -/
theorem smallHilbertClassField_ideleClassNorm_range_over_original :
    (_root_.ideleClassNorm K (smallHilbertClassField K)).range =
      smallHilbertClassFieldNormSubgroup (K := K) := by
  let e :=
    smallHilbertClassFieldBaseEquiv (K := K)
  let g :=
    (ideleClassCongr e).toMonoidHom
  apply
    Subgroup.map_injective
      (f := g)
      (ideleClassCongr e).injective
  calc
    ((_root_.ideleClassNorm K
          (smallHilbertClassField K)).range).map g =
        (_root_.ideleClassNorm
          (smallHilbertClassFieldBase K)
          (smallHilbertClassField K)).range := by
      exact
        ordinaryIdeleClassNorm_range_map_congrOfAlgEquiv
          e
          (AlgEquiv.refl
            (R := ℚ) (A₁ := smallHilbertClassField K))
          (fun x => by
            exact smallHilbertClassField_algebraMap_original K x)
    _ =
        smallHilbertClassFieldNormSubgroup
          (K := smallHilbertClassFieldBase K) :=
      smallHilbertClassField_ideleClassNorm_range_eq_intrinsic
        (K := K)
    _ =
        (smallHilbertClassFieldNormSubgroup (K := K)).map g :=
      (smallHilbertClassFieldNormSubgroup_map_ideleClassCongr e).symm

/-- Global reciprocity for the selected small Hilbert class field over
the original number field gives the ordinary ideal class group
directly. -/
 noncomputable def
    smallHilbertClassFieldReciprocityOverOriginalData :
    {e : Gal((smallHilbertClassField K) / K) ≃*
        ClassGroup (𝓞 K) //
      ∀ c : IdeleClassGroup K,
        e (globalNormResidueMonoidHom K
            (smallHilbertClassField K) c) =
          smallHilbertClassFieldQuotientEquivClassGroup
            (K := K)
            (QuotientGroup.mk'
              (smallHilbertClassFieldNormSubgroup (K := K)) c)} := by
  let d := hilbertClassFieldGlobalReciprocityTransportData
    (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassField_ideleClassNorm_range_over_original
      (K := K))
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K))
  refine ⟨d.1, ?_⟩
  intro c
  exact d.2 c

/-- The direct reciprocity equivalence for the small Hilbert class field,
using the original number field as the scalar base. -/
noncomputable def smallHilbertClassFieldGaloisEquivClassGroupOverOriginal :
    Gal((smallHilbertClassField K) / K) ≃*
      ClassGroup (𝓞 K) :=
  (smallHilbertClassFieldReciprocityOverOriginalData (K := K)).1

/-- The direct small-Hilbert reciprocity equivalence sends the genuine
global norm-residue symbol to its ordinary ideal class. -/
@[simp]
theorem
    smallHilbertClassFieldGaloisEquivClassGroupOverOriginal_globalNormResidue
    (c : IdeleClassGroup K) :
    smallHilbertClassFieldGaloisEquivClassGroupOverOriginal
        (K := K)
        (globalNormResidueMonoidHom K
          (smallHilbertClassField K) c) =
      smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K)) c) := by
  exact
    (smallHilbertClassFieldReciprocityOverOriginalData (K := K)).2 c

/-- On an actual idèle, direct small-Hilbert reciprocity is its
ordinary ideal class. -/
@[simp]
theorem smallHilbertClassFieldGaloisEquivClassGroupOverOriginal_idele
    (a : IdeleGroup K) :
    smallHilbertClassFieldGaloisEquivClassGroupOverOriginal
        (K := K)
        (globalNormResidueMonoidHom K
          (smallHilbertClassField K)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      IdeleGroup.idealClass a := by
  exact
    ((smallHilbertClassFieldReciprocityOverOriginalData (K := K)).2
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a)).trans
      (smallHilbertClassFieldQuotientEquivClassGroup_mk
        (K := K) a)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldReciprocity.All
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Reciprocity for the actual Hilbert class fields

This compatibility facade exports the generic transport core and the
independently compiled big/small, realized-base/original-base reciprocity
specializations.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SmallHilbertNormCharacterization
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Small Hilbert norm subgroups and everywhere-unramified extensions

For a finite Galois extension which is unramified at both finite and
infinite places, every idele integral at all finite places is an actual
relative-idele norm.  It follows that the actual idele-class norm range
contains the small-Hilbert norm subgroup.

This realizes the maximality of the small Hilbert class field on the
norm-subgroup side.  The resulting quotient transition gives a canonical
surjection from the ordinary class group, its exact kernel
factorization, and the divisibility of the extension norm quotient order
by the class number.
-/

open scoped IsMulCommutative NumberField NumberField.LiesOver

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Keep norm-range quotient normality out of exported declaration types. -/
local instance
    smallHilbertNormCharacterization_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

omit [FiniteDimensional K L] in
/-- At an extension unramified at all infinite places, the determinant
norm image of every infinite tensor factor is the whole local
multiplicative group. -/
theorem
    infiniteTensorNormSubgroup_eq_top_of_isUnramifiedAtInfinitePlaces
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (v : InfinitePlace K) :
    _root_.infiniteTensorNormSubgroup
        (K := K) (L := L) v = ⊤ := by
  obtain ⟨w, hw⟩ :=
    InfinitePlace.comap_surjective
      (K := L) v
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  rw [
    _root_.infiniteTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v w hw]
  apply top_unique
  intro x _
  refine
    ⟨Units.map
        (algebraMap
          v.Completion w.Completion).toMonoidHom x,
      ?_⟩
  apply Units.ext
  change
    Algebra.norm v.Completion
        (algebraMap v.Completion w.Completion
          (x : v.Completion)) =
      (x : v.Completion)
  rw [
    Algebra.norm_algebraMap,
    InfinitePlace.IsUnramified.finrank_eq_one
      v (w.isUnramified K),
    pow_one]

/-- If the finite ramification support is empty, the chosen completion
above every finite base place is unramified. -/
theorem chosenFinitePlaceIsUnramified_of_no_ramifiedFinitePlaces
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (v : HeightOneSpectrum (𝓞 K)) :
    _root_.ChosenFinitePlaceIsUnramified
      (K := K) (L := L) v := by
  apply
    _root_.chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K) (L := L) v
  by_contra hramified
  have hv :
      v ∈ _root_.ramifiedBaseFinitePlaces
        (K := K) (L := L) := by
    rw [_root_.mem_ramifiedBaseFinitePlaces_iff]
    exact
      ⟨_root_.finitePlaceExtensionCentre
          (K := K) (L := L) v
          (_root_.chosenFinitePlaceExtension (L := L) v),
        _root_.finitePlaceExtensionCentre_liesOver
          (K := K) (L := L) v
          (_root_.chosenFinitePlaceExtension (L := L) v),
        hramified⟩
  rw [hunramifiedFinite] at hv
  simp at hv

/-- In an extension unramified at every finite and infinite place,
every idele integral at all finite places is an actual relative-idele
norm. -/
theorem
    integralAtFinitePlaces_le_relativeIdeleNorm_range_of_everywhereUnramified
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    IdeleGroup.integralAtFinitePlaces (K := K) ≤
      (RelativeIdeleGroup.norm K L).range := by
  intro a ha
  refine
    (_root_.mem_relativeIdeleNorm_range_iff_localTensorNorms
      (K := K) (L := L) a).2 ⟨?_, ?_⟩
  · intro v
    rw [
      infiniteTensorNormSubgroup_eq_top_of_isUnramifiedAtInfinitePlaces
        (K := K) (L := L) v]
    exact Subgroup.mem_top _
  · intro v
    rw [
      _root_.finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup]
    apply
      _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v
        (chosenFinitePlaceIsUnramified_of_no_ramifiedFinitePlaces
          (K := K) (L := L) hunramifiedFinite v)
    change a.2 v ∈ (v.adicCompletionIntegers K).units
    exact
      (FiniteIdeleGroup.mem_integralSubgroup_iff a.2).1 ha v

private theorem integralIdeleClass_mem_ideleClassNorm_range_of_everywhereUnramified
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    {a : IdeleGroup K}
    (ha : a ∈ IdeleGroup.integralAtFinitePlaces (K := K)) :
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a ∈
      (_root_.ideleClassNorm K L).range := by
  obtain ⟨z, hz⟩ :=
    integralAtFinitePlaces_le_relativeIdeleNorm_range_of_everywhereUnramified
      (K := K) (L := L) hunramifiedFinite ha
  refine
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup L)
        (_root_.relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z),
      ?_⟩
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.norm K L
          (_root_.relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) z)) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv, hz]

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem principalIdeleClass_mem_ideleClassNorm_range
    {a : IdeleGroup K}
    (ha : a ∈ IdeleGroup.principalSubgroup K) :
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K) a ∈
      (_root_.ideleClassNorm K L).range := by
  have haOne :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a = 1 :=
    (QuotientGroup.eq_one_iff a).2 ha
  rw [haOne]
  exact ((_root_.ideleClassNorm K L).range).one_mem

/-- The norm subgroup of an everywhere-unramified finite Galois
extension contains the small-Hilbert norm subgroup. -/
theorem
    smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    smallHilbertClassFieldNormSubgroup (K := K) ≤
      (_root_.ideleClassNorm K L).range := by
  rw [smallHilbertClassFieldNormSubgroup,
    Subgroup.map_le_iff_le_comap]
  apply sup_le
  · intro a ha
    exact
      integralIdeleClass_mem_ideleClassNorm_range_of_everywhereUnramified
        (K := K) (L := L) hunramifiedFinite ha
  · intro a ha
    exact
      principalIdeleClass_mem_ideleClassNorm_range
        (K := K) (L := L) ha

/-- The canonical transition from the small-Hilbert reciprocity
quotient to the actual norm quotient of an everywhere-unramified
extension. -/
def smallHilbertClassFieldQuotientToIdeleClassNormQuotient
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    (IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K)) →*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  QuotientGroup.map
    (smallHilbertClassFieldNormSubgroup (K := K))
    ((_root_.ideleClassNorm K L).range)
    (MonoidHom.id _)
    (fun _ hx =>
      smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
        (K := K) (L := L) hunramifiedFinite hx)

/-- The small-Hilbert quotient transition sends an idele class to the
same class modulo the actual norm subgroup. -/
@[simp]
theorem smallHilbertClassFieldQuotientToIdeleClassNormQuotient_mk
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (x : IdeleClassGroup K) :
    smallHilbertClassFieldQuotientToIdeleClassNormQuotient
        (K := K) (L := L) hunramifiedFinite
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K)) x) =
      QuotientGroup.mk'
        ((_root_.ideleClassNorm K L).range) x :=
  rfl

/-- The transition from the small-Hilbert quotient to an
everywhere-unramified actual norm quotient is surjective. -/
theorem
    smallHilbertClassFieldQuotientToIdeleClassNormQuotient_surjective
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Function.Surjective
      (smallHilbertClassFieldQuotientToIdeleClassNormQuotient
        (K := K) (L := L) hunramifiedFinite) := by
  intro q
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective
      ((_root_.ideleClassNorm K L).range) q
  exact
    ⟨QuotientGroup.mk'
        (smallHilbertClassFieldNormSubgroup (K := K)) x,
      rfl⟩

/-- The kernel of the small-Hilbert quotient transition is the image
of the actual norm subgroup modulo the small-Hilbert norm subgroup. -/
theorem
    smallHilbertClassFieldQuotientToIdeleClassNormQuotient_ker
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    MonoidHom.ker
        (smallHilbertClassFieldQuotientToIdeleClassNormQuotient
          (K := K) (L := L) hunramifiedFinite) =
      Subgroup.map
        (QuotientGroup.mk'
          (smallHilbertClassFieldNormSubgroup (K := K)))
        ((_root_.ideleClassNorm K L).range) := by
  unfold smallHilbertClassFieldQuotientToIdeleClassNormQuotient
  exact
    (QuotientGroup.ker_map
      (N := smallHilbertClassFieldNormSubgroup (K := K))
      ((_root_.ideleClassNorm K L).range)
      (MonoidHom.id (IdeleClassGroup K))
      (fun _ hx =>
        smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
          (K := K) (L := L) hunramifiedFinite hx)).trans
      (congrArg
        (Subgroup.map
          (QuotientGroup.mk' (smallHilbertClassFieldNormSubgroup (K := K))))
        (Subgroup.comap_id ((_root_.ideleClassNorm K L).range)))

/-- Quotienting the small-Hilbert reciprocity quotient by the image of
the actual norm subgroup recovers the actual norm quotient. -/
def smallHilbertNormImageQuotientEquivIdeleClassNormQuotient
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    ((IdeleClassGroup K ⧸
          smallHilbertClassFieldNormSubgroup (K := K)) ⧸
        Subgroup.map
          (QuotientGroup.mk'
            (smallHilbertClassFieldNormSubgroup (K := K)))
          ((_root_.ideleClassNorm K L).range)) ≃*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  (QuotientGroup.quotientMulEquivOfEq
      (smallHilbertClassFieldQuotientToIdeleClassNormQuotient_ker
        (K := K) (L := L) hunramifiedFinite).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (smallHilbertClassFieldQuotientToIdeleClassNormQuotient
        (K := K) (L := L) hunramifiedFinite)
      (smallHilbertClassFieldQuotientToIdeleClassNormQuotient_surjective
        (K := K) (L := L) hunramifiedFinite))

/-- The ordinary class group maps canonically onto the actual norm
quotient of every everywhere-unramified finite Galois extension. -/
def classGroupToIdeleClassNormQuotient
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    ClassGroup (𝓞 K) →*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  (smallHilbertClassFieldQuotientToIdeleClassNormQuotient
      (K := K) (L := L) hunramifiedFinite).comp
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).symm.toMonoidHom

/-- The canonical map from the ordinary class group to the actual norm
quotient of an everywhere-unramified extension is surjective. -/
theorem classGroupToIdeleClassNormQuotient_surjective
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Function.Surjective
      (classGroupToIdeleClassNormQuotient
        (K := K) (L := L) hunramifiedFinite) :=
  (smallHilbertClassFieldQuotientToIdeleClassNormQuotient_surjective
      (K := K) (L := L) hunramifiedFinite).comp
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).symm.surjective

/-- The actual norm quotient of an everywhere-unramified finite Galois
extension has order dividing the class number. -/
theorem
    ideleClassNormQuotient_card_dvd_classNumber_of_everywhereUnramified
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ∣
      NumberField.classNumber K := by
  calc
    Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ∣
        Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup (K := K)) := by
      simpa only [Subgroup.index_eq_card] using
        Subgroup.index_dvd_of_le
          (smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
            (K := K) (L := L) hunramifiedFinite)
    _ = NumberField.classNumber K :=
      smallHilbertClassFieldQuotient_card_eq_classNumber
        (K := K)

/-- The class number factors as the kernel order of the canonical class
group map times the order of an everywhere-unramified actual norm
quotient. -/
theorem
    classNumber_eq_unramifiedNormKernel_card_mul_normQuotient_card
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    NumberField.classNumber K =
      Nat.card
          (MonoidHom.ker
            (classGroupToIdeleClassNormQuotient
              (K := K) (L := L) hunramifiedFinite)) *
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) := by
  let f :=
    classGroupToIdeleClassNormQuotient
      (K := K) (L := L) hunramifiedFinite
  have hf : Function.Surjective f :=
    classGroupToIdeleClassNormQuotient_surjective
      (K := K) (L := L) hunramifiedFinite
  calc
    NumberField.classNumber K =
        Nat.card (ClassGroup (𝓞 K)) := by
      rw [NumberField.classNumber, ← Nat.card_eq_fintype_card]
    _ =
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

/-- The degree of every finite cyclic extension unramified at all finite
and infinite places divides the class number. -/
theorem cyclicEverywhereUnramifiedExtensionDegree_dvd_classNumber
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    [IsCyclic (L ≃ₐ[K] L)]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Module.finrank K L ∣
      NumberField.classNumber K := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      ideleClassNormQuotient_card_dvd_classNumber_of_everywhereUnramified
        (K := K) (L := L) hunramifiedFinite

/-- For a finite cyclic extension unramified at all finite and infinite
places, the class number is the kernel order of the canonical class
group reciprocity map times the extension degree. -/
theorem
    classNumber_eq_unramifiedCyclicNormKernel_card_mul_extensionDegree
    [_root_.IsUnramifiedAtInfinitePlaces K L]
    [IsCyclic (L ≃ₐ[K] L)]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    NumberField.classNumber K =
      Nat.card
          (MonoidHom.ker
            (classGroupToIdeleClassNormQuotient
              (K := K) (L := L) hunramifiedFinite)) *
        Module.finrank K L := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      classNumber_eq_unramifiedNormKernel_card_mul_normQuotient_card
        (K := K) (L := L) hunramifiedFinite

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianConductorExactness
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Exact finite ramification loci for abelian norm data

For a finite abelian extension, the modulus constructed from the
actual chosen local norm groups has support exactly the ramified finite
places.  At the archimedean places, the determinant-norm image is the
whole local multiplicative group exactly when the extension is
unramified at infinity.

The finite statement is deliberately about the locally constructed
norm modulus.  Identifying it with the minimal narrow finite conductor also
requires the compatibility between the actual global norm-residue map
and the chosen local Artin map on one-place ideles.
-/

open scoped NumberField Classical NumberField.LiesOver

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open LocalClassFieldTheory LocalFieldTheory
open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

private theorem
    finitePlaceIdeleClass_mem_normRange_of_mem_narrowFiniteHigherUnit
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (hx :
      x ∈ RayClass.localHigherUnitGroup v
        (ideleClassNormNarrowFiniteConductor
          (K := K) (L := L) v)) :
    IdeleGroup.finitePlaceIdeleClass v x ∈
      (_root_.ideleClassNorm K L).range := by
  apply
    ideleClassNorm_narrowFiniteConductor_isDefiningModulus
      (K := K) (L := L)
  apply
    RayClass.localHigherUnitClassSubgroup_le_congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor
          (K := K) (L := L))) v
  refine ⟨x, ?_, rfl⟩
  change
    x ∈ RayClass.localHigherUnitGroup v
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L) v)
  exact hx

private theorem
    narrowFiniteHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
    (v : HeightOneSpectrum (𝓞 K)) :
    RayClass.localHigherUnitGroup v
        (ideleClassNormNarrowFiniteConductor
          (K := K) (L := L) v) ≤
      _root_.chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  intro x hx
  apply
    (Reciprocity.chosenFinitePlaceArtinMonoidHom_eq_one_iff_chosenLocalNorm
      (K := K) (L := L) v x).1
  have hglobal :
      Reciprocity.globalNormResidueMonoidHom K L
          (IdeleGroup.finitePlaceIdeleClass v x) = 1 :=
    (Reciprocity.globalNormResidueMonoidHom_eq_one_iff
      K L (IdeleGroup.finitePlaceIdeleClass v x)).2
      (finitePlaceIdeleClass_mem_normRange_of_mem_narrowFiniteHigherUnit
        (K := K) (L := L) v x hx)
  have hcompat :
      Reciprocity.globalNormResidueMonoidHom K L
          (IdeleGroup.finitePlaceIdeleClass v x) =
        Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v x :=
    DFunLike.congr_fun
      (Reciprocity.globalNormResidueMonoidHom_comp_finitePlaceIdeleClass
        (K := K) (L := L) v) x
  exact hcompat.symm.trans hglobal

/-- The modulus obtained from the actual chosen local norm groups is
bounded by the minimal narrow finite conductor.  The substantive input is the
finite-place local--global compatibility theorem: a one-place idele
class is a global class norm exactly when its local component is a norm
from the chosen completion. -/
theorem ideleClassNormDefiningModulus_le_narrowFiniteConductor :
    ideleClassNormDefiningModulus (K := K) (L := L) ≤
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) := by
  exact
    ideleClassNormDefiningModulus_le_of_localHigherUnitGroup_le
      (K := K) (L := L)
      (ideleClassNormNarrowFiniteConductor (K := K) (L := L))
      (narrowFiniteHigherUnitGroup_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L))

/-- The minimal narrow finite conductor of an actual finite abelian extension
is exactly the modulus obtained from its actual chosen local norm
groups. -/
theorem ideleClassNorm_narrowFiniteConductor_eq_normDefiningModulus :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) =
      ideleClassNormDefiningModulus (K := K) (L := L) :=
  le_antisymm
    (ideleClassNorm_narrowFiniteConductor_le_normDefiningModulus
      (K := K) (L := L))
    (ideleClassNormDefiningModulus_le_narrowFiniteConductor
      (K := K) (L := L))

/-- At every finite place, the corresponding exponent of the minimal
narrow finite conductor is exactly the local conductor exponent of the
genuine chosen localized extension.  Thus the narrow finite conductor is
the finite product of its actual local conductors, encoded pointwise in
`RayClass.Modulus`. -/
theorem
    ideleClassNorm_narrowFiniteConductor_apply_eq_chosenLocalConductorExponent
    (v : HeightOneSpectrum (𝓞 K)) :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) v =
      ideleClassNormChosenFinitePlaceLocalConductorExponent
        (K := K) (L := L) v := by
  calc
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) v =
        ideleClassNormDefiningModulus (K := K) (L := L) v := by
      rw [ideleClassNorm_narrowFiniteConductor_eq_normDefiningModulus]
    _ =
        ideleClassNormLocalHigherUnitExponent
          (K := K) (L := L) v :=
      ideleClassNormDefiningModulus_apply
        (K := K) (L := L) v
    _ =
        ideleClassNormChosenFinitePlaceLocalConductorExponent
          (K := K) (L := L) v :=
      ideleClassNormLocalHigherUnitExponent_eq_localConductorExponent
        (K := K) (L := L) v

/-- For a finite abelian extension, the support of the modulus obtained
from the actual chosen local norm subgroups is precisely the set of
ramified finite places of the base field. -/
theorem
    ideleClassNormDefiningModulus_support_eq_ramifiedBaseFinitePlaces :
    (ideleClassNormDefiningModulus
        (K := K) (L := L)).support =
      _root_.ramifiedBaseFinitePlaces
        (K := K) (L := L) := by
  ext v
  rw [
    mem_ideleClassNormDefiningModulus_support_iff_not_chosenFinitePlaceIsUnramified,
    _root_.mem_ramifiedBaseFinitePlaces_iff]
  constructor
  · intro hramified
    let w :=
      _root_.chosenFinitePlaceExtension
        (L := L) v
    let W :=
      _root_.finitePlaceExtensionCentre
        (K := K) (L := L) v w
    refine
      ⟨W,
        _root_.finitePlaceExtensionCentre_liesOver
          (K := K) (L := L) v w, ?_⟩
    intro hW
    exact
      hramified
        (_root_.chosenFinitePlaceIsUnramified_of_isUnramifiedAt
          (K := K) (L := L) v hW)
  · rintro ⟨P, hP, hP_ramified⟩ hchosen
    apply hP_ramified
    apply
      _root_.isUnramifiedAt_at_finitePlaceAbove_of_chosenFinitePlaceIsUnramified
        (K := K) (L := L) v P
    · apply HeightOneSpectrum.ext
      exact hP.over.symm
    · exact hchosen

/-- The actual local norm modulus vanishes exactly when no finite base
place ramifies. -/
theorem
    ideleClassNormDefiningModulus_eq_zero_iff_ramifiedBaseFinitePlaces_eq_empty :
    ideleClassNormDefiningModulus (K := K) (L := L) = 0 ↔
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅ := by
  rw [
    ← Finsupp.support_eq_empty,
    ideleClassNormDefiningModulus_support_eq_ramifiedBaseFinitePlaces]

/-- The actual local norm modulus vanishes exactly when the extension
is unramified at every finite place upstairs. -/
theorem
    ideleClassNormDefiningModulus_eq_zero_iff_all_finitePlaces_unramified :
    ideleClassNormDefiningModulus (K := K) (L := L) = 0 ↔
      ∀ P : HeightOneSpectrum (𝓞 L),
        Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal := by
  rw [
    ideleClassNormDefiningModulus_eq_zero_iff_ramifiedBaseFinitePlaces_eq_empty]
  constructor
  · intro hempty P
    by_contra hP
    have hramified :
        _root_.finitePlaceBelow (K := K) P ∈
          _root_.ramifiedBaseFinitePlaces
            (K := K) (L := L) := by
      rw [_root_.mem_ramifiedBaseFinitePlaces_iff]
      refine ⟨P, ?_, hP⟩
      exact ⟨by simp only [_root_.finitePlaceBelow_asIdeal]⟩
    exact
      (Finset.eq_empty_iff_forall_notMem.mp hempty
        (_root_.finitePlaceBelow (K := K) P)) hramified
  · intro hunramified
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    rw [_root_.mem_ramifiedBaseFinitePlaces_iff] at hv
    obtain ⟨P, _hP, hP_ramified⟩ := hv
    exact hP_ramified (hunramified P)

/-- The support of the minimal narrow finite conductor of a finite abelian
extension is exactly its finite ramification locus. -/
theorem
    ideleClassNorm_narrowFiniteConductor_support_eq_ramifiedBaseFinitePlaces :
    (ideleClassNormNarrowFiniteConductor
      (K := K) (L := L)).support =
      _root_.ramifiedBaseFinitePlaces
        (K := K) (L := L) := by
  rw [
    ideleClassNorm_narrowFiniteConductor_eq_normDefiningModulus,
    ideleClassNormDefiningModulus_support_eq_ramifiedBaseFinitePlaces]

/-- The minimal narrow finite conductor vanishes exactly when the extension
is unramified at every finite place upstairs. -/
theorem
    ideleClassNorm_narrowFiniteConductor_eq_zero_iff_all_finitePlaces_unramified :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) = 0 ↔
      ∀ P : HeightOneSpectrum (𝓞 L),
        Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal := by
  rw [
    ideleClassNorm_narrowFiniteConductor_eq_normDefiningModulus,
    ideleClassNormDefiningModulus_eq_zero_iff_all_finitePlaces_unramified]

omit [FiniteDimensional K L] in
/-- A ramified real-to-complex completion makes the corresponding
archimedean tensor norm subgroup proper. -/
private theorem infiniteTensorNormSubgroup_ne_top_of_isRamified
    (v : InfinitePlace K)
    (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v)
    (hramified : w.IsRamified K) :
    _root_.infiniteTensorNormSubgroup
      (K := K) (L := L) v ≠ ⊤ := by
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  rw [
    _root_.infiniteTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v w hw]
  have hvReal : v.IsReal := by
    rw [← hw]
    exact hramified.isReal
  let eRealField :
      v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      hvReal
  let eRealUnits :
      v.Completionˣ ≃* ℝˣ :=
    Units.mapEquiv eRealField.toMulEquiv
  have hwComplex : w.IsComplex :=
    hramified.isComplex
  let eComplexField :
      w.Completion ≃+* ℂ :=
    InfinitePlace.Completion.ringEquivComplexOfIsComplex
      hwComplex
  let eComplexUnits :
      w.Completionˣ ≃* ℂˣ :=
    Units.mapEquiv eComplexField.toMulEquiv
  let :
      NumberField.ComplexEmbedding.LiesOver
        (InfinitePlace.Completion.extensionEmbedding w)
        (InfinitePlace.Completion.extensionEmbedding v) :=
    InfinitePlace.LiesOver.extensionEmbedding_liesOver_of_isReal
      w hvReal
  have hCompletionCompatible :
      RingHom.comp (algebraMap ℝ ℂ) eRealField =
        RingHom.comp eComplexField
          (algebraMap v.Completion w.Completion) := by
    ext x
    change
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal hvReal x : ℂ) =
        InfinitePlace.Completion.extensionEmbedding w
          ((algebraMap v.Completion w.Completion) x)
    rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply]
    exact
      (InfinitePlace.Completion.liesOver_extensionEmbedding_apply
        w (v := v)).symm
  have hCompletionCompatibleSymm :=
    LocalClassFieldTheory.ringEquiv_compat_symm
      eRealField eComplexField hCompletionCompatible
  have hRealComplexNormTransport :
      (localNormSubgroup ℝ ℂ).map
          eRealUnits.symm.toMonoidHom =
        localNormSubgroup
          v.Completion w.Completion := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨eComplexUnits.symm z, ?_⟩
      exact
        (LocalClassFieldTheory.normUnits_map_ringEquiv
          eRealField.symm eComplexField.symm
          hCompletionCompatibleSymm z).symm
    · rintro ⟨z, rfl⟩
      refine
        ⟨normUnits ℝ ℂ (eComplexUnits z),
          ⟨eComplexUnits z, rfl⟩, ?_⟩
      calc
        eRealUnits.symm
            (normUnits ℝ ℂ (eComplexUnits z)) =
            normUnits v.Completion w.Completion
              (eComplexUnits.symm (eComplexUnits z)) := by
          exact
            LocalClassFieldTheory.normUnits_map_ringEquiv
              eRealField.symm eComplexField.symm
              hCompletionCompatibleSymm
              (eComplexUnits z)
        _ = normUnits v.Completion w.Completion z := by
          rw [eComplexUnits.symm_apply_apply]
  have hNegativeOne :
      (-1 : ℝˣ) ∉ localNormSubgroup ℝ ℂ := by
    rw [
      ← LocalClassFieldTheory.realUnitsSign_ker_eq_complexNormSubgroup,
      LocalClassFieldTheory.mem_realUnitsSign_ker_iff]
    norm_num
  intro htop
  have hx :
      eRealUnits.symm (-1 : ℝˣ) ∈
        localNormSubgroup v.Completion w.Completion := by
    rw [htop]
    exact Subgroup.mem_top _
  rw [← hRealComplexNormTransport] at hx
  obtain ⟨z, hz, hzEq⟩ := hx
  have hzNegativeOne : z = (-1 : ℝˣ) :=
    eRealUnits.symm.injective hzEq
  exact hNegativeOne (hzNegativeOne ▸ hz)

omit [FiniteDimensional K L] in
/-- At a base infinite place, the determinant-norm image is the whole
local multiplicative group exactly when the extension is unramified
above that place. -/
theorem infiniteTensorNormSubgroup_eq_top_iff_isUnramifiedIn
    (v : InfinitePlace K) :
    _root_.infiniteTensorNormSubgroup
          (K := K) (L := L) v = ⊤ ↔
      v.IsUnramifiedIn L := by
  obtain ⟨w, hw⟩ :=
    InfinitePlace.comap_surjective
      (K := L) v
  have hUnramified :
      v.IsUnramifiedIn L ↔ w.IsUnramified K := by
    rw [← hw, InfinitePlace.isUnramifiedIn_comap]
  rw [hUnramified]
  constructor
  · intro htop
    by_contra hramified
    have hRamified : w.IsRamified K :=
      hramified
    exact
      (infiniteTensorNormSubgroup_ne_top_of_isRamified
        (K := K) (L := L) v w hw hRamified)
        htop
  · intro hunramified
    let : w.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
    rw [
      _root_.infiniteTensorNormSubgroup_eq_localNormSubgroup
        (K := K) (L := L) v w hw]
    apply top_unique
    intro x _
    refine
      ⟨Units.map
          (algebraMap
            v.Completion w.Completion).toMonoidHom x, ?_⟩
    apply Units.ext
    change
      Algebra.norm v.Completion
          (algebraMap v.Completion w.Completion
            (x : v.Completion)) =
        (x : v.Completion)
    rw [
      Algebra.norm_algebraMap,
      InfinitePlace.IsUnramified.finrank_eq_one
        v hunramified,
      pow_one]

/-- The infinite part of the full conductor of an idèle-class norm range is
exactly the set of ramified real places. -/
theorem ideleClassNormFullConductor_infinitePart_eq_realRamificationLocus :
    (ideleClassNormConductorialSubgroup
        (K := K) (L := L)).fullConductor.infinitePart =
      (Finset.univ.filter fun v : RayClass.RealPlace K =>
        ¬ v.1.IsUnramifiedIn L) := by
  classical
  ext v
  change
    v ∈ (ideleClassNormConductorialSubgroup
        (K := K) (L := L)).fullConductorInfinitePart ↔
      v ∈ (Finset.univ.filter fun w : RayClass.RealPlace K =>
        ¬ w.1.IsUnramifiedIn L)
  rw [ConductorialSubgroup.mem_fullConductorInfinitePart_iff,
    Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change
    (¬ (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤
        (_root_.ideleClassNorm K L).range) ↔
      ¬ v.1.IsUnramifiedIn L
  apply not_congr
  calc
    (IdeleGroup.infinitePlaceIdeleClass v.1).range ≤
          (_root_.ideleClassNorm K L).range ↔
        _root_.infiniteTensorNormSubgroup
            (K := K) (L := L) v.1 = ⊤ := by
      constructor
      · intro hRange
        apply top_unique
        intro x _hx
        apply
          (Reciprocity.infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff
            (K := K) (L := L) v.1 x).1
        exact hRange ⟨x, rfl⟩
      · intro hTop
        rintro _ ⟨x, rfl⟩
        apply
          (Reciprocity.infinitePlaceIdeleClass_mem_ideleClassNorm_range_iff
            (K := K) (L := L) v.1 x).2
        rw [hTop]
        exact Subgroup.mem_top x
    _ ↔ v.1.IsUnramifiedIn L :=
      infiniteTensorNormSubgroup_eq_top_iff_isUnramifiedIn
        (K := K) (L := L) v.1

omit [FiniteDimensional K L] in
/-- A finite abelian number-field extension is unramified at every
infinite place exactly when every archimedean tensor determinant-norm
image is the whole local multiplicative group. -/
theorem
    infiniteTensorNormSubgroups_eq_top_iff_isUnramifiedAtInfinitePlaces :
    (∀ v : InfinitePlace K,
        _root_.infiniteTensorNormSubgroup
          (K := K) (L := L) v = ⊤) ↔
      IsUnramifiedAtInfinitePlaces K L := by
  constructor
  · intro htop
    exact
      ⟨fun w =>
        (infiniteTensorNormSubgroup_eq_top_iff_isUnramifiedIn
          (K := K) (L := L)
          (w.comap (algebraMap K L))).1
          (htop (w.comap (algebraMap K L))) w rfl⟩
  · intro hunramified
    let : IsUnramifiedAtInfinitePlaces K L :=
      hunramified
    exact fun v =>
      infiniteTensorNormSubgroup_eq_top_of_isUnramifiedAtInfinitePlaces
        (K := K) (L := L) v

/-- In the repository's modulus convention, the finite conductor is
zero and every archimedean determinant-norm image is the full local
group exactly when the extension is unramified at every finite and
infinite place.

This combines the finite support of the narrow finite conductor with the
separate archimedean clause, so no ramification place is omitted by
the fact that `RayClass.Modulus` records only finite exponents. -/
theorem
    ideleClassNorm_everywhereUnramified_iff_conductor_zero_and_infiniteNorms_top :
    ((∀ P : HeightOneSpectrum (𝓞 L),
          Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces K L) ↔
      (ideleClassNormNarrowFiniteConductor
            (K := K) (L := L) = 0 ∧
        ∀ v : InfinitePlace K,
          _root_.infiniteTensorNormSubgroup
            (K := K) (L := L) v = ⊤) := by
  rw [
    ideleClassNorm_narrowFiniteConductor_eq_zero_iff_all_finitePlaces_unramified,
    infiniteTensorNormSubgroups_eq_top_iff_isUnramifiedAtInfinitePlaces]

end GlobalClassFields
end GlobalClassFieldTheory

namespace ClassFieldTheory

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The finite exponent of the full norm conductor is the local conductor
exponent at the chosen completion above the place. -/
theorem abelianFullConductor_finiteExponent_eq_localConductorExponent
    (v : HeightOneSpectrum (𝓞 K)) :
    (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
        (K := K) (L := L)).fullConductor.finitePart v =
      GlobalClassFieldTheory.GlobalClassFields.ideleClassNormChosenFinitePlaceLocalConductorExponent
        (K := K) (L := L) v := by
  change
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNormNarrowFiniteConductor
        (K := K) (L := L) v = _
  exact
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_narrowFiniteConductor_apply_eq_chosenLocalConductorExponent
      (K := K) (L := L) v

/-- A finite place has conductor exponent zero precisely when the chosen
local extension is unramified. -/
theorem abelianFullConductor_finiteExponent_eq_zero_iff_unramified
    (v : HeightOneSpectrum (𝓞 K)) :
    (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
        (K := K) (L := L)).fullConductor.finitePart v = 0 ↔
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v := by
  rw [abelianFullConductor_finiteExponent_eq_localConductorExponent]
  rw [← GlobalClassFieldTheory.GlobalClassFields.ideleClassNormLocalHigherUnitExponent_eq_localConductorExponent
    (K := K) (L := L) v]
  exact
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNormLocalHigherUnitExponent_eq_zero_iff_chosenFinitePlaceIsUnramified
      (K := K) (L := L) v

/-- A real place belongs to the full norm conductor exactly when it
ramifies, equivalently complexifies, in the extension. -/
theorem abelianFullConductor_mem_infinitePart_iff_realRamified
    (v : RayClass.RealPlace K) :
    v ∈
        (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
          (K := K) (L := L)).fullConductor.infinitePart ↔
      ¬ v.1.IsUnramifiedIn L := by
  rw [GlobalClassFieldTheory.GlobalClassFields.ideleClassNormFullConductor_infinitePart_eq_realRamificationLocus]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.All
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
# Local-global compatibility of Artin homomorphisms

This compatibility module reexports the semantic layers that construct the
separable-closure lift, its finite p-adic auxiliary field, and the resulting
factorization of the global norm-residue map through every finite-place
local Artin map.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.NormTowerConductor
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Norm quotients and narrow finite conductors in a field tower

For a finite tower `K ⊂ M ⊂ L`, norm transitivity places the actual
idele-class norms from `L` inside those from `M`.  This produces the
canonical quotient transition

`C_K / N_{L/K} C_L → C_K / N_{M/K} C_M`.

The transition is surjective, its kernel is the image of
`N_{M/K} C_M` modulo `N_{L/K} C_L`, and its orders satisfy the
corresponding exact factorization.  When both extensions over `K` are
Galois, the narrow finite conductor is contravariant under this
inclusion and the conductor support of the intermediate extension is
contained in that of the top extension.  This is the finite part in the
all-real-positive convention, not a claim about the full archimedean
conductor.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

/-- The canonical commutativity witness used to form ordinary norm quotients. -/
theorem normTowerIdeleClassIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] normTowerIdeleClassIsMulCommutative

/-- Quotient commutativity follows by lifting representatives through the
canonical quotient map, without constructing another group dictionary. -/
private theorem normTowerQuotientIsMulCommutative
    {G : Type*} [Group G] [IsMulCommutative G]
    (N : Subgroup G) : IsMulCommutative (G ⧸ N) := by
  refine IsMulCommutative.of_comm ?_
  intro a b
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N b
  calc
    QuotientGroup.mk' N x * QuotientGroup.mk' N y =
        QuotientGroup.mk' N (x * y) :=
      ((QuotientGroup.mk' N).map_mul x y).symm
    _ = QuotientGroup.mk' N (y * x) :=
      congrArg (QuotientGroup.mk' N) (mul_comm' x y)
    _ = QuotientGroup.mk' N y * QuotientGroup.mk' N x :=
      (QuotientGroup.mk' N).map_mul y x

/-- A quotient of the idele class group is commutative, so its norm-image
subgroups are normal when forming the second quotient. -/
theorem normTowerIdeleClassQuotientIsMulCommutative
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) :
    IsMulCommutative (IdeleClassGroup F ⧸ N) :=
  normTowerQuotientIsMulCommutative N

attribute [local instance] normTowerIdeleClassQuotientIsMulCommutative

variable {K : Type} [Field K] [NumberField K]

section Tower

variable
    {M L : Type}
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    [IsGalois K M] [IsGalois K L]

omit [IsGalois K M] [IsGalois K L] in
/-- Norm transitivity puts every idele-class norm from the top field
inside the idele-class norm subgroup of the intermediate field. -/
theorem ideleClassNorm_range_le_of_tower :
    (_root_.ideleClassNorm K L).range ≤
      (_root_.ideleClassNorm K M).range := by
  calc
    (_root_.ideleClassNorm K L).range =
        (RelativeIdeleGroup.classNorm K L).range :=
      ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := L)
    _ ≤
        (RelativeIdeleGroup.classNorm K M).range := by
      rw [← towerCompositeClassNorm_range_eq K M L]
      rintro _ ⟨c, rfl⟩
      exact
        ⟨TowerRelativeIdeleGroup.classNorm K M L c, rfl⟩
    _ = (_root_.ideleClassNorm K M).range :=
      (ordinaryIdeleClassNorm_range_eq_relative
        (K := K) (L := M)).symm

/-- The quotient transition induced by norm transitivity in a finite
field tower. -/
def ideleClassNormQuotientTowerMap :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) →*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K M).range) :=
  QuotientGroup.map
    ((_root_.ideleClassNorm K L).range)
    ((_root_.ideleClassNorm K M).range)
    (MonoidHom.id _)
    (fun _ hx =>
      ideleClassNorm_range_le_of_tower
        (K := K) (M := M) (L := L) hx)

omit [IsGalois K M] [IsGalois K L] in
/-- The tower norm-quotient transition sends an idele class to the same
class modulo the intermediate norm subgroup. -/
@[simp]
theorem ideleClassNormQuotientTowerMap_mk
    (x : IdeleClassGroup K) :
    ideleClassNormQuotientTowerMap
        (K := K) (M := M) (L := L)
        (QuotientGroup.mk'
          ((_root_.ideleClassNorm K L).range) x) =
      QuotientGroup.mk'
        ((_root_.ideleClassNorm K M).range) x :=
  rfl

omit [IsGalois K M] [IsGalois K L] in
/-- The tower norm-quotient transition is surjective. -/
theorem ideleClassNormQuotientTowerMap_surjective :
    Function.Surjective
      (ideleClassNormQuotientTowerMap
        (K := K) (M := M) (L := L)) := by
  intro q
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective
      ((_root_.ideleClassNorm K M).range) q
  exact
    ⟨QuotientGroup.mk'
        ((_root_.ideleClassNorm K L).range) x, rfl⟩

/-- The narrow-finite-conductor ray class group of the top extension maps
canonically onto the norm quotient of the intermediate extension. -/
noncomputable def
    narrowFiniteConductorRayClassGroupToIntermediateIdeleClassNormQuotient :
    RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite
          (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) →*
      IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K M).range :=
  (ideleClassNormQuotientTowerMap
      (K := K) (M := M) (L := L)).comp
    (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
      (K := K) (L := L))

omit [IsGalois K M] in
/-- The narrow-finite-conductor ray-class map to the intermediate norm quotient sends
an idele class to the same class modulo the intermediate norm
subgroup. -/
@[simp]
theorem
    narrowFiniteConductorRayClassGroupToIntermediateIdeleClassNormQuotient_mk
    (x : IdeleClassGroup K) :
    narrowFiniteConductorRayClassGroupToIntermediateIdeleClassNormQuotient
        (K := K) (M := M) (L := L)
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))) x) =
      QuotientGroup.mk'
        ((_root_.ideleClassNorm K M).range) x := by
  change
    ideleClassNormQuotientTowerMap
        (K := K) (M := M) (L := L)
        (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
          (K := K) (L := L)
          (QuotientGroup.mk'
            (RayClass.Modulus.congruenceSubgroup
              (RayClass.Modulus.narrowOfFinite
                (ideleClassNormNarrowFiniteConductor
                  (K := K) (L := L)))) x)) =
      _
  rw [
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_mk,
    ideleClassNormQuotientTowerMap_mk]

omit [IsGalois K M] in
/-- The narrow-finite-conductor ray-class map to the intermediate norm quotient is
surjective. -/
theorem
    narrowFiniteConductorRayClassGroupToIntermediateIdeleClassNormQuotient_surjective :
    Function.Surjective
      (narrowFiniteConductorRayClassGroupToIntermediateIdeleClassNormQuotient
        (K := K) (M := M) (L := L)) :=
  (ideleClassNormQuotientTowerMap_surjective
      (K := K) (M := M) (L := L)).comp
    (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_surjective
      (K := K) (L := L))

omit [IsGalois K M] [IsGalois K L] in
/-- The kernel of the tower norm-quotient transition is the image of
the intermediate norm subgroup modulo the top norm subgroup. -/
theorem ideleClassNormQuotientTowerMap_ker :
    MonoidHom.ker
        (ideleClassNormQuotientTowerMap
          (K := K) (M := M) (L := L)) =
      Subgroup.map
        (QuotientGroup.mk'
          ((_root_.ideleClassNorm K L).range))
        ((_root_.ideleClassNorm K M).range) := by
  unfold ideleClassNormQuotientTowerMap
  exact
    (QuotientGroup.ker_map
      (N := ((_root_.ideleClassNorm K L).range))
      ((_root_.ideleClassNorm K M).range)
      (MonoidHom.id (IdeleClassGroup K))
      (fun _ hx =>
        ideleClassNorm_range_le_of_tower
          (K := K) (M := M) (L := L) hx)).trans
      (congrArg
        (Subgroup.map
          (QuotientGroup.mk' ((_root_.ideleClassNorm K L).range)))
        (Subgroup.comap_id ((_root_.ideleClassNorm K M).range)))

/-- Quotienting the top norm quotient by the image of the intermediate
norm subgroup gives the intermediate norm quotient. -/
def ideleClassNormQuotientModuloIntermediateEquiv :
    ((IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ⧸
        Subgroup.map
          (QuotientGroup.mk'
            ((_root_.ideleClassNorm K L).range))
          ((_root_.ideleClassNorm K M).range)) ≃*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K M).range) :=
  (QuotientGroup.quotientMulEquivOfEq
      (ideleClassNormQuotientTowerMap_ker
        (K := K) (M := M) (L := L)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (ideleClassNormQuotientTowerMap
        (K := K) (M := M) (L := L))
      (ideleClassNormQuotientTowerMap_surjective
        (K := K) (M := M) (L := L)))

/-- The tower norm-quotient transition transported to the
narrow-finite-conductor ray-class norm-subgroup quotient presentations. -/
noncomputable def
    narrowFiniteConductorRayClassNormSubgroupQuotientTowerMap :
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
          ((_root_.ideleClassNorm K L).range)) →*
      (RayClass.RayClassGroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := M))) ⧸
        Subgroup.map
          (QuotientGroup.mk'
            (RayClass.Modulus.congruenceSubgroup
              (RayClass.Modulus.narrowOfFinite
                (ideleClassNormNarrowFiniteConductor
                  (K := K) (L := M)))))
          ((_root_.ideleClassNorm K M).range)) :=
  (narrowFiniteConductorRayClassNormSubgroupQuotientEquivIdeleClassNormQuotient
      (K := K) (L := M)).symm.toMonoidHom.comp
    ((ideleClassNormQuotientTowerMap
        (K := K) (M := M) (L := L)).comp
      (narrowFiniteConductorRayClassNormSubgroupQuotientEquivIdeleClassNormQuotient
        (K := K) (L := L)).toMonoidHom)

/-- Transporting the tower transition to narrow-finite-conductor ray-class quotient
presentations commutes with the canonical identifications with actual
norm quotients. -/
theorem
    narrowFiniteConductorRayClassNormSubgroupQuotientTowerMap_commutes :
    (narrowFiniteConductorRayClassNormSubgroupQuotientEquivIdeleClassNormQuotient
        (K := K) (L := M)).toMonoidHom.comp
      (narrowFiniteConductorRayClassNormSubgroupQuotientTowerMap
        (K := K) (M := M) (L := L)) =
    (ideleClassNormQuotientTowerMap
        (K := K) (M := M) (L := L)).comp
      (narrowFiniteConductorRayClassNormSubgroupQuotientEquivIdeleClassNormQuotient
        (K := K) (L := L)).toMonoidHom := by
  ext q
  simp [narrowFiniteConductorRayClassNormSubgroupQuotientTowerMap]

omit [IsGalois K M] [IsGalois K L] in
/-- The order of the top norm quotient factors into the relative kernel
order and the order of the intermediate norm quotient. -/
theorem
    ideleClassNormQuotient_card_eq_intermediateNormImage_card_mul_baseNormQuotient_card :
    Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) =
      Nat.card
          (Subgroup.map
            (QuotientGroup.mk'
              ((_root_.ideleClassNorm K L).range))
            ((_root_.ideleClassNorm K M).range)) *
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K M).range) := by
  let f :=
    ideleClassNormQuotientTowerMap
      (K := K) (M := M) (L := L)
  have hf : Function.Surjective f :=
    ideleClassNormQuotientTowerMap_surjective
      (K := K) (M := M) (L := L)
  calc
    Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) =
        Nat.card (MonoidHom.ker f) *
          (MonoidHom.ker f).index :=
      (Subgroup.card_mul_index (MonoidHom.ker f)).symm
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card f.range := by
      rw [Subgroup.index_ker f]
    _ = Nat.card (MonoidHom.ker f) *
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K M).range) := by
      rw [f.range_eq_top_of_surjective hf, Subgroup.card_top]
    _ = Nat.card
          (Subgroup.map
            (QuotientGroup.mk'
              ((_root_.ideleClassNorm K L).range))
            ((_root_.ideleClassNorm K M).range)) *
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K M).range) := by
      rw [ideleClassNormQuotientTowerMap_ker
        (K := K) (M := M) (L := L)]

omit [IsGalois K M] [IsGalois K L] in
/-- The intermediate norm quotient order divides the top norm quotient
order. -/
theorem ideleClassNormQuotient_card_dvd_of_tower :
    Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K M).range) ∣
      Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) := by
  simpa only [Subgroup.index_eq_card] using
    Subgroup.index_dvd_of_le
      (ideleClassNorm_range_le_of_tower
        (K := K) (M := M) (L := L))

/-- In a finite Galois tower, the narrow finite conductor of the intermediate
norm subgroup is bounded by that of the top norm subgroup. -/
theorem ideleClassNorm_narrowFiniteConductor_le_of_tower :
    ideleClassNormNarrowFiniteConductor (K := K) (L := M) ≤
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) := by
  exact
    ConductorialSubgroup.narrowFiniteConductor_antitone
      (ideleClassNormConductorialSubgroup (K := K) (L := L))
      (ideleClassNormConductorialSubgroup (K := K) (L := M))
      (ideleClassNorm_range_le_of_tower
        (K := K) (M := M) (L := L))

/-- In a finite Galois tower, every prime in the narrow finite conductor
support of the intermediate norm subgroup also occurs in that of the top
norm subgroup. -/
theorem ideleClassNorm_narrowFiniteConductor_support_subset_of_tower :
    (ideleClassNormNarrowFiniteConductor (K := K) (L := M)).support ⊆
      (ideleClassNormNarrowFiniteConductor (K := K) (L := L)).support := by
  intro v hv
  have hne :
      ideleClassNormNarrowFiniteConductor (K := K) (L := M) v ≠ 0 :=
    Finsupp.mem_support_iff.mp hv
  apply Finsupp.mem_support_iff.mpr
  intro htopZero
  apply hne
  exact Nat.eq_zero_of_le_zero
    ((ideleClassNorm_narrowFiniteConductor_le_of_tower
      (K := K) (M := M) (L := L) v).trans_eq htopZero)

end Tower

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FiniteAbelianClassFieldContainment
section
















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/













set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Containment of finite abelian class fields

For actual finite abelian extensions of a number field, containment is
exactly reverse containment of their genuine idèle-class norm ranges.

The proof first realizes an arbitrary extension in the same rational
separable closure as the class field selected by a closed finite-index
subgroup.  The abstract finite-abelian classification then gives a
literal inclusion of fixing subgroups, which restricts the chosen
ambient embedding to an actual algebra embedding into the selected
class field.  Applying this construction to the norm range of a second
extension yields the intrinsic containment criterion over the original
number field.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open LocalClassFieldTheory
open NumberField
open RamificationTheory
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

private theorem subgroup_map_toAddSubgroup_mulEquiv_eq
    {G G₂ : Type*} [Group G] [Group G₂]
    (S : Subgroup G) (T : Subgroup G₂) (e : G ≃* G₂)
    (hmap : S.map e.toMonoidHom = T) :
    T.toAddSubgroup =
      S.toAddSubgroup.map
        (MulEquiv.toAdditive e).toAddMonoidHom := by
  rw [← hmap]
  exact (MonoidHom.coe_toAdditive_map e.toMonoidHom S).symm

private theorem subgroup_toAddSubgroup_map_mono_mulEquiv
    {G G₂ : Type*} [Group G] [Group G₂]
    (S T : Subgroup G) (e : G ≃* G₂)
    (h : S ≤ T) :
    S.toAddSubgroup.map
        (MulEquiv.toAdditive e).toAddMonoidHom ≤
      T.toAddSubgroup.map
        (MulEquiv.toAdditive e).toAddMonoidHom :=
  AddSubgroup.map_mono h

/-- The distinguished embedding of the original number field into the
rational separable closure underlying the class field selected by
`H`. -/
noncomputable def closedFiniteIndexClassFieldBaseEmbedding
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    K →ₐ[ℚ] SeparableClosure ℚ :=
  numberFieldTowerLowerEmbedding K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed)

/-- The canonical fixed-field equivalence has the distinguished base
embedding as its underlying map into the rational separable closure. -/
@[simp]
theorem closedFiniteIndexClassFieldBaseEquiv_coe
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (x : K) :
    ((closedFiniteIndexClassFieldBaseEquiv
        (K := K) H hclosed x :
      closedFiniteIndexClassFieldBase
        (K := K) H hclosed) :
      SeparableClosure ℚ) =
      closedFiniteIndexClassFieldBaseEmbedding
        (K := K) H hclosed x := by
  rfl

 noncomputable def
    finiteAbelianClassFieldContainmentIdeleClassEquiv
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IdeleClassGroup K ≃*
      IdeleClassGroup
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed) :=
  ideleClassCongr
    (closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed)

/-- An actual finite extension of `K`, embedded into the rational
separable closure compatibly with the selected class-field copy of
`K`. -/
noncomputable def closedFiniteIndexClassFieldCompatibleEmbedding
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E] :
    E →ₐ[ℚ] SeparableClosure ℚ :=
  Classical.choose
    (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ) (L := K) (E := E)
      (M := SeparableClosure ℚ)
      (closedFiniteIndexClassFieldBaseEmbedding
        (K := K) H hclosed))

/-- The compatible top embedding restricts to the distinguished
embedding of the original base field. -/
@[simp]
theorem
    closedFiniteIndexClassFieldCompatibleEmbedding_restrictDomain
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E] :
    (closedFiniteIndexClassFieldCompatibleEmbedding
      (K := K) H hclosed E).domRestrict K =
      closedFiniteIndexClassFieldBaseEmbedding
        (K := K) H hclosed :=
  Classical.choose_spec
    (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ) (L := K) (E := E)
      (M := SeparableClosure ℚ)
      (closedFiniteIndexClassFieldBaseEmbedding
        (K := K) H hclosed))

/-- Evaluation on the original scalar map agrees with the
distinguished base embedding. -/
@[simp]
theorem closedFiniteIndexClassFieldCompatibleEmbedding_algebraMap
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    (x : K) :
    closedFiniteIndexClassFieldCompatibleEmbedding
        (K := K) H hclosed E
        (algebraMap K E x) =
      closedFiniteIndexClassFieldBaseEmbedding
        (K := K) H hclosed x := by
  have h :=
    DFunLike.congr_fun
      (closedFiniteIndexClassFieldCompatibleEmbedding_restrictDomain
        (K := K) H hclosed E) x
  exact h

/-- The fixing subgroup of the compatible embedded copy of `K` is the
base subgroup used by the selected class field. -/
@[simp]
theorem closedFiniteIndexClassFieldCompatibleEmbedding_baseSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E] :
    numberFieldEmbeddedBaseSubgroup K E
        (closedFiniteIndexClassFieldCompatibleEmbedding
          (K := K) H hclosed E) =
      closedFiniteIndexClassFieldBaseSubgroup
        (K := K) H hclosed := by
  change
    closedFixingSubgroup ℚ (SeparableClosure ℚ)
        ((closedFiniteIndexClassFieldCompatibleEmbedding
          (K := K) H hclosed E).domRestrict K).fieldRange =
      closedFixingSubgroup ℚ (SeparableClosure ℚ)
        (closedFiniteIndexClassFieldBaseEmbedding
          (K := K) H hclosed).fieldRange
  rw [
    closedFiniteIndexClassFieldCompatibleEmbedding_restrictDomain
      (K := K) H hclosed E]

/-- An actual finite abelian extension, represented inside the same
rational absolute Galois group as the class field selected by `H`. -/
noncomputable def
    closedFiniteIndexClassFieldEmbeddedAbelianSubextension
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E] :
    FiniteAbelianSubextension
      (closedFiniteIndexClassFieldBaseSubgroup
        (K := K) H hclosed) :=
  numberFieldEmbeddedAbelianSubextension K E
    (closedFiniteIndexClassFieldCompatibleEmbedding
      (K := K) H hclosed E)
    (closedFiniteIndexClassFieldBaseSubgroup
      (K := K) H hclosed)
    (closedFiniteIndexClassFieldCompatibleEmbedding_baseSubgroup
      (K := K) H hclosed E)

/-- The top subgroup of the embedded abelian subextension is exactly
the fixing subgroup of the compatible embedded copy of `E`. -/
@[simp]
theorem
    closedFiniteIndexClassFieldEmbeddedAbelianSubextension_field
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E] :
    (closedFiniteIndexClassFieldEmbeddedAbelianSubextension
      (K := K) H hclosed E).field =
      numberFieldEmbeddedTopSubgroup K E
        (closedFiniteIndexClassFieldCompatibleEmbedding
          (K := K) H hclosed E) := by
  exact
    numberFieldEmbeddedAbelianSubextension_field K E
      (closedFiniteIndexClassFieldCompatibleEmbedding
        (K := K) H hclosed E)
      (closedFiniteIndexClassFieldBaseSubgroup
        (K := K) H hclosed)
      (closedFiniteIndexClassFieldCompatibleEmbedding_baseSubgroup
        (K := K) H hclosed E)

/-- The abstract norm subgroup of the compatibly embedded extension is
the genuine idèle-class norm range of the original extension,
transported through the selected base-field equivalence. -/
private theorem
    ordinaryIdeleClassNormSubgroup_embeddedAbelianSubextension_named
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E] :
    ordinaryIdeleClassNormSubgroup
        (numberFieldTowerFiniteAbstractField K
          (closedFiniteIndexClassFieldNormAmbient
            (K := K) H hclosed))
        (closedFiniteIndexClassFieldEmbeddedAbelianSubextension
          (K := K) H hclosed E) =
      (_root_.ideleClassNorm K E).range.toAddSubgroup.map
        (MulEquiv.toAdditive
          (finiteAbelianClassFieldContainmentIdeleClassEquiv
            (K := K) H hclosed)).toAddMonoidHom := by
  let Q :=
    numberFieldTowerFiniteAbstractField K
      (closedFiniteIndexClassFieldNormAmbient
        (K := K) H hclosed)
  let P :=
    closedFiniteIndexClassFieldEmbeddedAbelianSubextension
      (K := K) H hclosed E
  let A :=
    ordinaryIdeleClassNormExtension Q P
  let j :=
    closedFiniteIndexClassFieldCompatibleEmbedding
      (K := K) H hclosed E
  let eK :=
    closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed
  let hANumberField : NumberField A :=
    ordinaryIdeleClassNormExtensionNumberField Q P
  let eQ :=
    numberFieldEmbeddedAbstractTopFieldEquiv K E j
  have hPField :
      P.field = numberFieldEmbeddedTopSubgroup K E j := by
    simpa only [P, j] using
      (closedFiniteIndexClassFieldEmbeddedAbelianSubextension_field
        (K := K) H hclosed E)
  let RawField :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K E j)
  let eRestrict : (RawField.restrictScalars ℚ) ≃+* A :=
    { toFun := fun x =>
        ⟨x.1, by
          change x.1 ∈
            abstractFixedField ℚ (SeparableClosure ℚ) P.field
          rw [hPField]
          exact x.2⟩
      invFun := fun x =>
        ⟨x.1, by
          change x.1 ∈
            abstractFixedField ℚ (SeparableClosure ℚ)
              (numberFieldEmbeddedTopSubgroup K E j)
          rw [← hPField]
          exact x.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_mul' := fun x y => Subtype.ext rfl
      map_add' := fun x y => Subtype.ext rfl }
  let eERing : E ≃+* A := by
    exact eQ.toRingEquiv.trans eRestrict
  let eE : E ≃ₐ[ℚ] A :=
    AlgEquiv.ofRingEquiv (f := eERing)
      (fun x => DFunLike.congr_fun
        (RingHom.ext_rat
          (eERing.toRingHom.comp (algebraMap ℚ E))
          (algebraMap ℚ A)) x)
  have hcompat :
      ∀ x : K,
        eE (algebraMap K E x) =
          algebraMap
            (closedFiniteIndexClassFieldBase
              (K := K) H hclosed) A (eK x) := by
    intro x
    apply Subtype.ext
    change
      ((eERing (algebraMap K E x) : A) : SeparableClosure ℚ) =
        ((eK x : closedFiniteIndexClassFieldBase
          (K := K) H hclosed) : SeparableClosure ℚ)
    calc
      ((eERing (algebraMap K E x) : A) : SeparableClosure ℚ) =
          j (algebraMap K E x) := by
        rfl
      _ = ((eK x : closedFiniteIndexClassFieldBase
          (K := K) H hclosed) : SeparableClosure ℚ) := by
        rw [
          closedFiniteIndexClassFieldCompatibleEmbedding_algebraMap
            (K := K) H hclosed E,
          closedFiniteIndexClassFieldBaseEquiv_coe
            (K := K) H hclosed]
  have hRange :
      (_root_.ideleClassNorm K E).range.map
          (finiteAbelianClassFieldContainmentIdeleClassEquiv
            (K := K) H hclosed).toMonoidHom =
        (_root_.ideleClassNorm
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed) A).range := by
    change
      (_root_.ideleClassNorm K E).range.map
          (ideleClassCongr eK).toMonoidHom =
        (_root_.ideleClassNorm
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed) A).range
    exact
      ordinaryIdeleClassNorm_range_map_congrOfAlgEquiv
        eK eE hcompat
  calc
    ordinaryIdeleClassNormSubgroup Q P =
        (_root_.ideleClassNorm
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed) A).range.toAddSubgroup :=
      ordinaryIdeleClassNormSubgroup_eq_namedNormRange Q P
    _ =
        (_root_.ideleClassNorm K E).range.toAddSubgroup.map
          (MulEquiv.toAdditive
            (finiteAbelianClassFieldContainmentIdeleClassEquiv
              (K := K) H hclosed)).toAddMonoidHom :=
      subgroup_map_toAddSubgroup_mulEquiv_eq
        (_root_.ideleClassNorm K E).range
        (_root_.ideleClassNorm
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed) A).range
        (finiteAbelianClassFieldContainmentIdeleClassEquiv
          (K := K) H hclosed) hRange

/-- The abstract norm subgroup of the compatibly embedded extension is
the genuine idèle-class norm range of the original extension, expressed at
the concrete selected base-field endpoint. -/
theorem
    ordinaryIdeleClassNormSubgroup_embeddedAbelianSubextension
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E] :
    ordinaryIdeleClassNormSubgroup
        (numberFieldTowerFiniteAbstractField K
          (closedFiniteIndexClassFieldNormAmbient
            (K := K) H hclosed))
        (closedFiniteIndexClassFieldEmbeddedAbelianSubextension
          (K := K) H hclosed E) =
      (_root_.ideleClassNorm K E).range.toAddSubgroup.map
        (MulEquiv.toAdditive
          (ideleClassCongr
            (closedFiniteIndexClassFieldBaseEquiv
              (K := K) H hclosed))).toAddMonoidHom := by
  change
    ordinaryIdeleClassNormSubgroup
        (numberFieldTowerFiniteAbstractField K
          (closedFiniteIndexClassFieldNormAmbient
            (K := K) H hclosed))
        (closedFiniteIndexClassFieldEmbeddedAbelianSubextension
          (K := K) H hclosed E) =
      (_root_.ideleClassNorm K E).range.toAddSubgroup.map
        (MulEquiv.toAdditive
          (finiteAbelianClassFieldContainmentIdeleClassEquiv
            (K := K) H hclosed)).toAddMonoidHom
  exact
    ordinaryIdeleClassNormSubgroup_embeddedAbelianSubextension_named
      (K := K) H hclosed E

private theorem
    ordinaryIdeleClassNormSubgroup_closedFiniteIndexClassFieldSubextension_named
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ordinaryIdeleClassNormSubgroup
        (numberFieldTowerFiniteAbstractField K
          (closedFiniteIndexClassFieldNormAmbient
            (K := K) H hclosed))
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
      H.toAddSubgroup.map
        (MulEquiv.toAdditive
          (finiteAbelianClassFieldContainmentIdeleClassEquiv
            (K := K) H hclosed)).toAddMonoidHom := by
  change
    ordinaryIdeleClassNormSubgroup
        (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
      H.toAddSubgroup.map
        (MulEquiv.toAdditive
          (ideleClassCongr
            (closedFiniteIndexClassFieldBaseEquiv
              (K := K) H hclosed))).toAddMonoidHom
  exact
    ordinaryIdeleClassNormSubgroup_closedFiniteIndexClassFieldSubextension
      (K := K) H hclosed

/-- If `H` is contained in the genuine norm range of an actual finite
abelian extension, its compatible embedded subextension lies below the
finite abelian subextension selected by `H`. -/
theorem
    embeddedAbelianSubextension_le_closedFiniteIndexClassFieldSubextension
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E]
    (hH :
      H ≤ (_root_.ideleClassNorm K E).range) :
    closedFiniteIndexClassFieldEmbeddedAbelianSubextension
        (K := K) H hclosed E ≤
      closedFiniteIndexClassFieldSubextension
        (K := K) H hclosed := by
  apply
    (le_iff_ordinaryIdeleClassNormSubgroup_le
      (numberFieldTowerFiniteAbstractField K
        (closedFiniteIndexClassFieldNormAmbient
          (K := K) H hclosed))
      (closedFiniteIndexClassFieldEmbeddedAbelianSubextension
        (K := K) H hclosed E)
      (closedFiniteIndexClassFieldSubextension
        (K := K) H hclosed)).2
  calc
    ordinaryIdeleClassNormSubgroup
        (numberFieldTowerFiniteAbstractField K
          (closedFiniteIndexClassFieldNormAmbient
            (K := K) H hclosed))
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
        H.toAddSubgroup.map
          (MulEquiv.toAdditive
            (finiteAbelianClassFieldContainmentIdeleClassEquiv
              (K := K) H hclosed)).toAddMonoidHom :=
      ordinaryIdeleClassNormSubgroup_closedFiniteIndexClassFieldSubextension_named
        (K := K) H hclosed
    _ ≤
        (_root_.ideleClassNorm K E).range.toAddSubgroup.map
          (MulEquiv.toAdditive
            (finiteAbelianClassFieldContainmentIdeleClassEquiv
              (K := K) H hclosed)).toAddMonoidHom :=
      subgroup_toAddSubgroup_map_mono_mulEquiv
        H (_root_.ideleClassNorm K E).range
        (finiteAbelianClassFieldContainmentIdeleClassEquiv
          (K := K) H hclosed)
        hH
    _ =
        ordinaryIdeleClassNormSubgroup
          (numberFieldTowerFiniteAbstractField K
            (closedFiniteIndexClassFieldNormAmbient
              (K := K) H hclosed))
          (closedFiniteIndexClassFieldEmbeddedAbelianSubextension
            (K := K) H hclosed E) :=
      (ordinaryIdeleClassNormSubgroup_embeddedAbelianSubextension_named
        (K := K) H hclosed E).symm

/-- The compatible ambient embedding agrees with the selected base
equivalence on scalars from the original number field. -/
 theorem
    finiteAbelianExtensionEmbedding_ambient_algebraMap_eq_baseEquiv
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    (x : K) :
    closedFiniteIndexClassFieldCompatibleEmbedding
        (K := K) H hclosed E (algebraMap K E x) =
      ((closedFiniteIndexClassFieldBaseEquiv
          (K := K) H hclosed x :
        closedFiniteIndexClassFieldBase
          (K := K) H hclosed) :
        SeparableClosure ℚ) := by
  rw [
    closedFiniteIndexClassFieldCompatibleEmbedding_algebraMap
      (K := K) H hclosed E,
    closedFiniteIndexClassFieldBaseEquiv_coe
      (K := K) H hclosed]

/-- A point of a compatibly embedded subextension belongs to the
selected class field whenever the corresponding finite abelian
subextension lies below the selected one. -/
 theorem
    finiteAbelianExtensionEmbedding_codRestrict_mem
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E]
    (hcontain :
      closedFiniteIndexClassFieldEmbeddedAbelianSubextension
          (K := K) H hclosed E ≤
        closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed)
    (x : E) :
    closedFiniteIndexClassFieldCompatibleEmbedding
        (K := K) H hclosed E x ∈
      abstractFixedField ℚ (SeparableClosure ℚ)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed).field := by
  have hxP :
      closedFiniteIndexClassFieldCompatibleEmbedding
          (K := K) H hclosed E x ∈
        abstractFixedField ℚ (SeparableClosure ℚ)
          (closedFiniteIndexClassFieldEmbeddedAbelianSubextension
            (K := K) H hclosed E).field := by
    rw [closedFiniteIndexClassFieldEmbeddedAbelianSubextension_field]
    change
      closedFiniteIndexClassFieldCompatibleEmbedding
          (K := K) H hclosed E x ∈
        IntermediateField.fixedField
          (closedFiniteIndexClassFieldCompatibleEmbedding
            (K := K) H hclosed E).fieldRange.fixingSubgroup
    rw [InfiniteGalois.fixedField_fixingSubgroup]
    exact ⟨x, rfl⟩
  have hsubgroup :
      (closedFiniteIndexClassFieldSubextension
        (K := K) H hclosed).field.toSubgroup ≤
        (closedFiniteIndexClassFieldEmbeddedAbelianSubextension
          (K := K) H hclosed E).field.toSubgroup :=
    hcontain
  exact
    (abstractFixedField_le
      ℚ (SeparableClosure ℚ) hsubgroup) hxP

/-- Every finite abelian extension whose genuine norm range contains
`H` admits an actual `K`-algebra embedding into the class field selected
by `H`. -/
noncomputable def
    finiteAbelianExtensionEmbeddingIntoClosedFiniteIndexClassField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E]
    (hH :
      H ≤ (_root_.ideleClassNorm K E).range) :
    E →ₐ[K]
      closedFiniteIndexClassField
        (K := K) H hclosed := by
  let j :=
    closedFiniteIndexClassFieldCompatibleEmbedding
      (K := K) H hclosed E
  have hcontain :
      closedFiniteIndexClassFieldEmbeddedAbelianSubextension
          (K := K) H hclosed E ≤
        closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed :=
    embeddedAbelianSubextension_le_closedFiniteIndexClassFieldSubextension
      (K := K) H hclosed E hH
  let jClassField :
      E →+*
        closedFiniteIndexClassField
          (K := K) H hclosed :=
    j.toRingHom.codRestrict
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed).below).toSubring
      (finiteAbelianExtensionEmbedding_codRestrict_mem
        (K := K) H hclosed E hcontain)
  exact
    { jClassField with
      commutes' := fun x =>
        Subtype.ext
          (finiteAbelianExtensionEmbedding_ambient_algebraMap_eq_baseEquiv
            (K := K) H hclosed E x) }

/-- Containment in a selected finite abelian class field, stated as
existence of an actual algebra embedding over the original base. -/
theorem
    finiteAbelianExtension_nonempty_algHom_closedFiniteIndexClassField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E]
    (hH :
      H ≤ (_root_.ideleClassNorm K E).range) :
    Nonempty
      (E →ₐ[K]
        closedFiniteIndexClassField
          (K := K) H hclosed) :=
  ⟨finiteAbelianExtensionEmbeddingIntoClosedFiniteIndexClassField
    (K := K) H hclosed E hH⟩

/-- A finite abelian extension is isomorphic over the original base to
the class field selected by its own genuine idèle-class norm range. -/
noncomputable def
    finiteAbelianExtensionEquivClosedFiniteIndexNormClassField
    (E : Type) [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E] :
    E ≃ₐ[K]
      closedFiniteIndexClassField
        (K := K)
        (_root_.ideleClassNorm K E).range
        (ideleClassNorm_range_isClosed
          (K := K) (L := E)) := by
  let H :=
    (_root_.ideleClassNorm K E).range
  let hclosed :
      IsClosed (H : Set (IdeleClassGroup K)) :=
    ideleClassNorm_range_isClosed
      (K := K) (L := E)
  let f :
      E →ₐ[K]
        closedFiniteIndexClassField
          (K := K) H hclosed :=
    finiteAbelianExtensionEmbeddingIntoClosedFiniteIndexClassField
      (K := K) H hclosed E le_rfl
  have hdim :
      Module.finrank K E =
        Module.finrank K
          (closedFiniteIndexClassField
            (K := K) H hclosed) := by
    calc
      Module.finrank K E =
          H.index :=
        (ideleClassNorm_index_eq_finrank_abelian K E).symm
      _ =
          Module.finrank K
            (closedFiniteIndexClassField
              (K := K) H hclosed) :=
        (closedFiniteIndexClassField_finrank_eq_index
          (K := K) H hclosed).symm
  have hsurjective :
      Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hdim (f := f.toLinearMap)).mp f.injective
  simpa only [H, hclosed] using
    AlgEquiv.ofBijective f
      ⟨f.injective, hsurjective⟩

/-- An algebra embedding of finite extensions reverses inclusion of
their genuine idèle-class norm ranges. -/
theorem ideleClassNorm_range_le_of_algHom
    (L₁ L₂ : Type)
    [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂]
    [Algebra K L₁] [Algebra K L₂]
    [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [IsAbelianGalois K L₁] [IsAbelianGalois K L₂]
    (f : L₁ →ₐ[K] L₂) :
    (_root_.ideleClassNorm K L₂).range ≤
      (_root_.ideleClassNorm K L₁).range := by
  let : Algebra L₁ L₂ :=
    f.toRingHom.toAlgebra
  let : IsScalarTower K L₁ L₂ :=
    IsScalarTower.of_algebraMap_eq fun x => by
      exact (f.commutes x).symm
  let : FiniteDimensional L₁ L₂ :=
    FiniteDimensional.right K L₁ L₂
  exact
    ideleClassNorm_range_le_of_tower
      (K := K) (M := L₁) (L := L₂)

/-- Reverse inclusion of genuine idèle-class norm ranges constructs an
actual algebra embedding of the corresponding finite abelian
extensions over the original base field. -/
noncomputable def finiteAbelianExtensionEmbeddingOfNormRangeLE
    (L₁ L₂ : Type)
    [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂]
    [Algebra K L₁] [Algebra K L₂]
    [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [IsAbelianGalois K L₁] [IsAbelianGalois K L₂]
    (h :
      (_root_.ideleClassNorm K L₂).range ≤
        (_root_.ideleClassNorm K L₁).range) :
    L₁ →ₐ[K] L₂ := by
  let H :=
    (_root_.ideleClassNorm K L₂).range
  let hclosed :
      IsClosed (H : Set (IdeleClassGroup K)) :=
    ideleClassNorm_range_isClosed
      (K := K) (L := L₂)
  let f₁ :
      L₁ →ₐ[K]
        closedFiniteIndexClassField
          (K := K) H hclosed :=
    finiteAbelianExtensionEmbeddingIntoClosedFiniteIndexClassField
      (K := K) H hclosed L₁ h
  let e₂ :
      L₂ ≃ₐ[K]
        closedFiniteIndexClassField
          (K := K) H hclosed := by
    simpa only [H, hclosed] using
      finiteAbelianExtensionEquivClosedFiniteIndexNormClassField
        (K := K) L₂
  exact
    e₂.symm.toAlgHom.comp f₁

/-- Reverse norm-range inclusion implies actual field containment over
the original number field. -/
theorem finiteAbelianExtension_nonempty_algHom_of_normRange_le
    (L₁ L₂ : Type)
    [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂]
    [Algebra K L₁] [Algebra K L₂]
    [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [IsAbelianGalois K L₁] [IsAbelianGalois K L₂]
    (h :
      (_root_.ideleClassNorm K L₂).range ≤
        (_root_.ideleClassNorm K L₁).range) :
    Nonempty (L₁ →ₐ[K] L₂) :=
  ⟨finiteAbelianExtensionEmbeddingOfNormRangeLE
    (K := K) L₁ L₂ h⟩

/-- Actual containment of finite abelian extensions is equivalent to
reverse inclusion of their genuine idèle-class norm ranges. -/
theorem nonempty_algHom_iff_ideleClassNorm_range_le
    (L₁ L₂ : Type)
    [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂]
    [Algebra K L₁] [Algebra K L₂]
    [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [IsAbelianGalois K L₁] [IsAbelianGalois K L₂] :
    Nonempty (L₁ →ₐ[K] L₂) ↔
      (_root_.ideleClassNorm K L₂).range ≤
        (_root_.ideleClassNorm K L₁).range := by
  constructor
  · rintro ⟨f⟩
    exact
      ideleClassNorm_range_le_of_algHom
        (K := K) L₁ L₂ f
  · exact
      finiteAbelianExtension_nonempty_algHom_of_normRange_le
        (K := K) L₁ L₂

/-- Equality of genuine norm ranges characterizes isomorphism of
finite abelian extensions over the original number field. -/
theorem nonempty_algEquiv_iff_ideleClassNorm_range_eq
    (L₁ L₂ : Type)
    [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂]
    [Algebra K L₁] [Algebra K L₂]
    [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    [IsAbelianGalois K L₁] [IsAbelianGalois K L₂] :
    Nonempty (L₁ ≃ₐ[K] L₂) ↔
      (_root_.ideleClassNorm K L₁).range =
        (_root_.ideleClassNorm K L₂).range := by
  constructor
  · rintro ⟨e⟩
    apply le_antisymm
    · exact
        ideleClassNorm_range_le_of_algHom
          (K := K) L₂ L₁ e.symm.toAlgHom
    · exact
        ideleClassNorm_range_le_of_algHom
          (K := K) L₁ L₂ e.toAlgHom
  · intro h
    let f :
        L₁ →ₐ[K] L₂ :=
      finiteAbelianExtensionEmbeddingOfNormRangeLE
        (K := K) L₁ L₂ h.symm.le
    have hdim :
        Module.finrank K L₁ =
          Module.finrank K L₂ := by
      calc
        Module.finrank K L₁ =
            (_root_.ideleClassNorm K L₁).range.index :=
          (ideleClassNorm_index_eq_finrank_abelian
            K L₁).symm
        _ =
            (_root_.ideleClassNorm K L₂).range.index :=
          congrArg Subgroup.index h
        _ =
            Module.finrank K L₂ :=
          ideleClassNorm_index_eq_finrank_abelian
            K L₂
    have hsurjective :
        Function.Surjective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        hdim (f := f.toLinearMap)).mp f.injective
    exact
      ⟨AlgEquiv.ofBijective f
        ⟨f.injective, hsurjective⟩⟩

end GlobalClassFields
end GlobalClassFieldTheory

end

end
