-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0153
public import DZ436.P0145
public import DZ436.P0186
public import DZ436.P0146
public import DZ436.P0120
public import DZ436.P0176
public import DZ436.P0130
public import DZ436.P0080
public import DZ436.P0192
public import DZ436.P0171

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.CyclicNormConductor
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Narrow finite conductors of cyclic class-norm subgroups

For a finite cyclic extension, the actual idele-class norm quotient has
order equal to the extension degree.  Substituting this norm-index
theorem into the narrow finite conductor ray-class factorization identifies
the ray class number at the exact narrow finite conductor as the product of the
residual norm-subgroup image order and the extension degree.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]

/-- For a finite cyclic extension, the ray class number at the exact
narrow finite norm conductor is the order of the norm-subgroup image modulo
the conductor congruence subgroup times the extension degree. -/
theorem
    narrowFiniteConductorRayClassGroup_card_eq_normSubgroupImage_card_mul_extensionDegree :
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
        Module.finrank K L := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      narrowFiniteConductorRayClassGroup_card_eq_normSubgroupImage_card_mul_normQuotient_card
        (K := K) (L := L)

/-- The degree of a finite cyclic extension divides the ray class
number at the exact narrow finite conductor of its idèle-class norm
subgroup. -/
theorem cyclicExtensionDegree_dvd_narrowFiniteConductorRayClassGroup_card :
    Module.finrank K L ∣
      Nat.card
        (RayClass.RayClassGroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      ideleClassNormQuotient_card_dvd_narrowFiniteConductorRayClassGroup_card
        (K := K) (L := L)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.NormRayClassMaximality
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Exact narrow finite ray-class presentations of norm quotients

For every finite Galois extension, the ray class group at the exact narrow
finite conductor surjects onto the actual idèle-class norm quotient.  This
file characterizes when that presentation has no residual kernel: the norm
subgroup is then exactly the congruence subgroup at its narrow finite
conductor, equivalently the two finite quotient groups have the same order.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

/-- Canonical class-group commutativity supplies normality for the quotient. -/
theorem normRayClassMaximalityClassGroupIsMulCommutative
    (F : Type*) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] normRayClassMaximalityClassGroupIsMulCommutative

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The actual idèle-class norm subgroup is exactly the ray congruence
subgroup at its narrow finite conductor if and only if the conductor ray
class group and the actual norm quotient have the same order. -/
theorem
    ideleClassNorm_range_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_normQuotient_card :
    (_root_.ideleClassNorm K L).range =
        RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) ↔
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) := by
  constructor
  · intro hnorm
    calc
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))) =
          (RayClass.Modulus.congruenceSubgroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))).index :=
        (Subgroup.index_eq_card _).symm
      _ = ((_root_.ideleClassNorm K L).range).index := by
        rw [← hnorm]
      _ =
          Nat.card
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range) :=
        Subgroup.index_eq_card _
  · intro hcard
    refine
      (eq_of_le_of_not_lt
        (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
          (K := K) (L := L))
        ?_).symm
    intro hlt
    have hstrict := Subgroup.index_strictAnti hlt
    have hstrict' :
        Nat.card
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range) <
          Nat.card
            (RayClass.RayClassGroup
              (RayClass.Modulus.narrowOfFinite
                (ideleClassNormNarrowFiniteConductor
                  (K := K) (L := L)))) := by
      simpa only [Subgroup.index_eq_card] using hstrict
    rw [hcard] at hstrict'
    exact lt_irrefl _ hstrict'

/-- The canonical narrow finite conductor ray-class map to the actual
idèle-class norm quotient is injective if and only if its finite source and
target have the same order. -/
theorem
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_injective_iff_card_eq_normQuotient_card :
    Function.Injective
        (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
          (K := K) (L := L)) ↔
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) := by
  let f :=
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
      (K := K) (L := L)
  change Function.Injective f ↔ _
  have hfSurjective : Function.Surjective f :=
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_surjective
      (K := K) (L := L)
  constructor
  · intro hfInjective
    exact
      Nat.card_congr
        (Equiv.ofBijective f
          ⟨hfInjective, hfSurjective⟩)
  · intro hcard
    exact
      (hfSurjective.bijective_of_nat_card_le hcard.le).1

/-- If the narrow finite conductor ray class group and the actual
idèle-class norm quotient have the same order, the latter is canonically
the full ray class group at its narrow finite conductor. -/
def normQuotientEquivNarrowFiniteConductorRayClassGroup
    (hcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range)) :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃*
      RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite
          (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) :=
  QuotientGroup.quotientMulEquivOfEq
    ((ideleClassNorm_range_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_normQuotient_card
      (K := K) (L := L)).2 hcard)

/-- Two finite Galois extensions with the same exact narrow finite
conductor and maximal ray-class presentations have the same actual
idèle-class norm subgroup. -/
theorem
    ideleClassNorm_ranges_eq_of_narrowFiniteConductors_eq_of_rayClassGroup_cards_eq_normQuotient_cards
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (hconductor :
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) =
        ideleClassNormNarrowFiniteConductor (K := K) (L := M))
    (hLcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range))
    (hMcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := M)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K M).range)) :
    (_root_.ideleClassNorm K L).range =
      (_root_.ideleClassNorm K M).range := by
  calc
    (_root_.ideleClassNorm K L).range =
        RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) :=
      (ideleClassNorm_range_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_normQuotient_card
        (K := K) (L := L)).2 hLcard
    _ =
        RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := M))) :=
      congrArg
        (fun f => RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite f))
        hconductor
    _ = (_root_.ideleClassNorm K M).range :=
      ((ideleClassNorm_range_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_normQuotient_card
        (K := K) (L := M)).2 hMcard).symm

/-- The actual norm quotients of two maximal narrow finite conductor
ray-class presentations with the same conductor are canonically equivalent.
-/
def normQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqNormQuotientCards
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (hconductor :
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) =
        ideleClassNormNarrowFiniteConductor (K := K) (L := M))
    (hLcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range))
    (hMcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := M)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K M).range)) :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K M).range) :=
  QuotientGroup.quotientMulEquivOfEq
    (ideleClassNorm_ranges_eq_of_narrowFiniteConductors_eq_of_rayClassGroup_cards_eq_normQuotient_cards
      (K := K) (L := L) (M := M)
      hconductor hLcard hMcard)

/-- The canonical equivalence between maximal narrow finite conductor
ray-class norm quotients preserves every idèle-class representative. -/
@[simp]
theorem
    normQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqNormQuotientCards_mk
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (hconductor :
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) =
        ideleClassNormNarrowFiniteConductor (K := K) (L := M))
    (hLcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := L)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range))
    (hMcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor
                (K := K) (L := M)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K M).range))
    (c : IdeleClassGroup K) :
    normQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqNormQuotientCards
        (K := K) (L := L) (M := M)
        hconductor hLcard hMcard
        (QuotientGroup.mk'
          ((_root_.ideleClassNorm K L).range) c) =
      QuotientGroup.mk'
        ((_root_.ideleClassNorm K M).range) c :=
  rfl

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.CyclicRayClassMaximality
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Maximal cyclic quotients at the narrow finite conductor

For a finite cyclic extension, the actual idèle-class norm quotient has
order equal to the extension degree.  The ray class group at the exact
narrow finite conductor surjects onto this norm quotient.  This file
identifies the case in which that surjection is an isomorphism: precisely
when the ray class number already equals the extension degree.

Equivalently, the actual norm subgroup is then exactly the ray congruence
subgroup at its narrow finite conductor.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

/-- The canonical idèle-class multiplication makes every subgroup normal. -/
theorem cyclicRayClassMaximalityClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] cyclicRayClassMaximalityClassGroupIsMulCommutative

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]

/-- The actual idèle-class norm subgroup of a finite cyclic extension is
the congruence subgroup at its exact narrow finite conductor precisely when
the corresponding ray class number equals the extension degree. -/
theorem
    ideleClassNorm_range_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_extensionDegree :
    (_root_.ideleClassNorm K L).range =
        RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) ↔
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      (ideleClassNorm_range_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_normQuotient_card
        (K := K) (L := L))

/-- The canonical map from the ray class group at the exact narrow finite
norm conductor to the actual norm quotient is injective precisely when the
ray class number equals the extension degree. -/
theorem
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_injective_iff_card_eq_extensionDegree :
    Function.Injective
        (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
          (K := K) (L := L)) ↔
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_injective_iff_card_eq_normQuotient_card
        (K := K) (L := L))

/-- When the ray class number at the exact narrow finite norm conductor
equals the degree of a finite cyclic extension, its actual norm quotient is
canonically the full ray class group at that conductor. -/
def cyclicNormQuotientEquivNarrowFiniteConductorRayClassGroup
    (hcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L) :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃*
      RayClass.RayClassGroup
        (RayClass.Modulus.narrowOfFinite
          (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) :=
  normQuotientEquivNarrowFiniteConductorRayClassGroup
    (K := K) (L := L) <| by
      calc
        Nat.card
            (RayClass.RayClassGroup
              (RayClass.Modulus.narrowOfFinite
                (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
            Module.finrank K L :=
          hcard
        _ = ((_root_.ideleClassNorm K L).range).index :=
          (ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic
            K L).symm
        _ =
            Nat.card
              (IdeleClassGroup K ⧸
                (_root_.ideleClassNorm K L).range) :=
          Subgroup.index_eq_card ((_root_.ideleClassNorm K L).range)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.CyclicConductorUniqueness
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Uniqueness of maximal cyclic norm subgroups at a narrow finite conductor

Two finite cyclic extensions whose exact narrow finite conductors agree and
whose degrees exhaust the corresponding ray class number determine the same
actual idèle-class norm subgroup.  Thus their concrete norm quotients are
canonically equivalent.  This is the norm-subgroup uniqueness part of the
cyclic class-field correspondence at a fixed narrow finite conductor.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

theorem cyclicConductorUniquenessIdeleClassIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] cyclicConductorUniquenessIdeleClassIsMulCommutative

variable
    {K L M : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K M] [IsGalois K M]
    [IsCyclic (L ≃ₐ[K] L)]
    [IsCyclic (M ≃ₐ[K] M)]

/-- Maximal cyclic extensions with the same exact narrow finite conductor
have the same actual idèle-class norm subgroup. -/
theorem
    cyclicIdeleClassNorm_ranges_eq_of_narrowFiniteConductors_eq_of_rayClassGroup_cards_eq_extensionDegrees
    (hconductor :
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) =
        ideleClassNormNarrowFiniteConductor (K := K) (L := M))
    (hLcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L)
    (hMcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := M)))) =
        Module.finrank K M) :
    (_root_.ideleClassNorm K L).range =
      (_root_.ideleClassNorm K M).range := by
  calc
    (_root_.ideleClassNorm K L).range =
        RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) :=
      (ideleClassNorm_range_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_extensionDegree
        (K := K) (L := L)).2 hLcard
    _ =
        RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := M))) :=
      congrArg
        (fun f => RayClass.Modulus.congruenceSubgroup
          (RayClass.Modulus.narrowOfFinite f))
        hconductor
    _ = (_root_.ideleClassNorm K M).range :=
      ((ideleClassNorm_range_eq_narrowFiniteConductorCongruenceSubgroup_iff_rayClassGroup_card_eq_extensionDegree
        (K := K) (L := M)).2 hMcard).symm

/-- The actual norm quotients of two maximal cyclic extensions with the
same exact narrow finite conductor are canonically equivalent. -/
def cyclicNormQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqExtensionDegrees
    (hconductor :
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) =
        ideleClassNormNarrowFiniteConductor (K := K) (L := M))
    (hLcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L)
    (hMcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := M)))) =
        Module.finrank K M) :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K M).range) :=
  QuotientGroup.quotientMulEquivOfEq
    (cyclicIdeleClassNorm_ranges_eq_of_narrowFiniteConductors_eq_of_rayClassGroup_cards_eq_extensionDegrees
      (K := K) (L := L) (M := M)
      hconductor hLcard hMcard)

/-- The canonical equivalence between the two maximal cyclic norm quotients
preserves every idèle-class representative. -/
@[simp]
theorem
    cyclicNormQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqExtensionDegrees_mk
    (hconductor :
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) =
        ideleClassNormNarrowFiniteConductor (K := K) (L := M))
    (hLcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L)
    (hMcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := M)))) =
        Module.finrank K M)
    (c : IdeleClassGroup K) :
    cyclicNormQuotientEquivOfNarrowFiniteConductorsEqOfRayClassGroupCardsEqExtensionDegrees
        (K := K) (L := L) (M := M)
        hconductor hLcard hMcard
        (QuotientGroup.mk'
          ((_root_.ideleClassNorm K L).range) c) =
      QuotientGroup.mk'
        ((_root_.ideleClassNorm K M).range) c :=
  rfl

/-- If two nested cyclic extensions have the same exact narrow finite
conductor and both exhaust its ray class group, then the upper extension
has relative degree one.  Thus a maximal cyclic class field at a fixed
narrow finite conductor has no proper nested cyclic overextension with the
same conductor. -/
theorem
    nestedMaximalCyclicExtensions_sameNarrowFiniteConductor_relativeDegree_eq_one
    [Algebra M L] [IsScalarTower K M L]
    [FiniteDimensional M L]
    (hconductor :
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) =
        ideleClassNormNarrowFiniteConductor (K := K) (L := M))
    (hLcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L)
    (hMcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := M)))) =
        Module.finrank K M) :
    Module.finrank M L = 1 := by
  have hnorm :
      (_root_.ideleClassNorm K L).range =
        (_root_.ideleClassNorm K M).range :=
    cyclicIdeleClassNorm_ranges_eq_of_narrowFiniteConductors_eq_of_rayClassGroup_cards_eq_extensionDegrees
      (K := K) (L := L) (M := M)
      hconductor hLcard hMcard
  have hdegree :
      Module.finrank K L = Module.finrank K M := by
    calc
      Module.finrank K L =
          (_root_.ideleClassNorm K L).range.index :=
        (ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic
          K L).symm
      _ = (_root_.ideleClassNorm K M).range.index :=
        congrArg
          (fun H : Subgroup (IdeleClassGroup K) => H.index)
          hnorm
      _ = Module.finrank K M :=
        ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K M
  have hmul :
      Module.finrank K M * Module.finrank M L =
        Module.finrank K M := by
    calc
      Module.finrank K M * Module.finrank M L =
          Module.finrank K L :=
        Module.finrank_mul_finrank K M L
      _ = Module.finrank K M := hdegree
  apply
    Nat.mul_left_cancel
      (show 0 < Module.finrank K M from Module.finrank_pos)
  simpa only [mul_one] using hmul

/-- A proper nested cyclic overextension cannot remain maximal at the
same exact narrow finite conductor.  Hence maximal cyclic class fields in a
proper tower have distinct narrow finite conductors. -/
theorem
    nestedMaximalCyclicExtensions_narrowFiniteConductors_ne_of_relativeDegree_ne_one
    [Algebra M L] [IsScalarTower K M L]
    [FiniteDimensional M L]
    (hLcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L)
    (hMcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := M)))) =
        Module.finrank K M)
    (hrelativeDegree :
      Module.finrank M L ≠ 1) :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) ≠
      ideleClassNormNarrowFiniteConductor (K := K) (L := M) := by
  intro hconductor
  exact
    hrelativeDegree
      (nestedMaximalCyclicExtensions_sameNarrowFiniteConductor_relativeDegree_eq_one
        (K := K) (L := L) (M := M)
        hconductor hLcard hMcard)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.SmallHilbertTowerUnramified
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Unramifiedness of the two-stage small Hilbert tower

The second-stage class field is selected in the rational absolute class
formation.  This file transports its exact abstract norm subgroup back
to the ordinary idele class group of the actual middle fixed field.
The intrinsic small-Hilbert characterization then proves genuine
unramifiedness at both finite and infinite places.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open KummerTheory
open LocalClassFieldTheory
open GlobalClassFields

/-- Transitivity over a number field, with the relative module fixed by
the given algebra before the concrete fixed-field carriers are inserted. -/
 theorem smallHilbertTowerAbsoluteFiniteDimensionalOfRelative
    (F N : Type) [Field F] [NumberField F] [Field N]
    [Algebra ℚ N] [Algebra F N] [IsScalarTower ℚ F N]
    [FiniteDimensional F N] :
    FiniteDimensional ℚ N :=
  FiniteDimensional.trans ℚ F N

section SelectedTower

variable (K : Type) [Field K] [NumberField K]

/-- The actual top field in the selected two-stage small Hilbert
tower, viewed over the selected first small Hilbert class field. -/
abbrev smallHilbertTowerTopField :=
  abstractRelativeFixedField ℚ (SeparableClosure ℚ)
    (smallHilbertTowerSecondSubextension K).below

 noncomputable abbrev smallHilbertTowerFirstStageFiniteAbstractField :
    FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  let K₀ :=
    Reciprocity.numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K)
  let L := smallHilbertClassFieldSubextension K
  { field := L.field
    finite := by
      let : Finite
          ((baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
            CyclicCohomology.extensionSubgroup
              (baseField
                (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
              K₀.field (le_baseField K₀.field)) :=
        K₀.finite
      let : Finite
          (K₀.field.toSubgroup ⧸
            CyclicCohomology.extensionSubgroup
              K₀.field L.field L.below) :=
        L.finite
      exact
        FiniteGaloisSubextension.finite_extension_trans
          L.below (le_baseField K₀.field) }

 noncomputable instance
    smallHilbertTowerFirstStageAbsoluteQuotientFinite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          (smallHilbertClassFieldSubextension K).field
          (le_baseField
            (smallHilbertClassFieldSubextension K).field)) :=
  (smallHilbertTowerFirstStageFiniteAbstractField K).finite

/-- The relative algebra is the canonical algebra carried by the
intermediate-field presentation of the selected top field. -/
@[reducible]
 noncomputable instance
    smallHilbertTowerTopAlgebra :
    Algebra
      (smallHilbertClassField K)
      (smallHilbertTowerTopField K) :=
  (smallHilbertTowerTopField K).algebra

/-- Freeze the scalar-action owner induced by the canonical relative
algebra. -/
@[reducible]
 noncomputable def
    smallHilbertTowerTopSMul :
    SMul
      (smallHilbertClassField K)
      (smallHilbertTowerTopField K) :=
  Algebra.toSMul (self := smallHilbertTowerTopAlgebra K)

/-- Freeze the module owner induced by the same canonical relative
algebra. -/
@[reducible]
 noncomputable def
    smallHilbertTowerTopModule :
    Module
      (smallHilbertClassField K)
      (smallHilbertTowerTopField K) :=
  @Algebra.toModule
    (smallHilbertClassField K)
    (smallHilbertTowerTopField K)
    _ _
    (smallHilbertTowerTopAlgebra K)

section

attribute [local instance] smallHilbertTowerTopModule

/-- The second selected stage is finite-dimensional over the first
small Hilbert class field. -/
noncomputable instance smallHilbertTowerTopFiniteDimensional :
    FiniteDimensional
      (smallHilbertClassField K)
      (smallHilbertTowerTopField K) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldFiniteDimensional
    (smallHilbertTowerSecondSubextension K)

end

/-- The rational base, first small Hilbert class field, and second
selected stage form the actual scalar tower. -/
noncomputable instance smallHilbertTowerTopScalarTower :
    IsScalarTower ℚ
      (smallHilbertClassField K)
      (smallHilbertTowerTopField K) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

/-- The selected second stage is a finite extension of the rational
field. -/
noncomputable instance smallHilbertTowerTopAbsoluteFiniteDimensional :
    FiniteDimensional ℚ (smallHilbertTowerTopField K) :=
  smallHilbertTowerAbsoluteFiniteDimensionalOfRelative
    (smallHilbertClassField K)
    (smallHilbertTowerTopField K)

/-- The selected second-stage fixed field is a number field. -/
noncomputable instance smallHilbertTowerTopNumberField :
    NumberField (smallHilbertTowerTopField K) :=
  NumberField.of_module_finite ℚ (smallHilbertTowerTopField K)

/-- The selected second stage is an abelian Galois extension of the
first small Hilbert class field. -/
noncomputable instance smallHilbertTowerTopIsAbelianGalois :
    IsAbelianGalois
      (smallHilbertClassField K)
      (smallHilbertTowerTopField K) :=
  finiteAbelianSubextensionAbstractRelativeFixedFieldIsAbelianGalois
    (smallHilbertTowerSecondSubextension K)

end SelectedTower

/-- The actual norm range from the selected second stage is exactly
the intrinsic small-Hilbert subgroup of the first stage. -/
@[simp]
theorem smallHilbertTowerSecondStage_ideleClassNorm_range
    (K : Type) [Field K] [NumberField K] :
    (_root_.ideleClassNorm
      (smallHilbertClassField K)
      (smallHilbertTowerTopField K)).range =
        smallHilbertClassFieldNormSubgroup
          (K := smallHilbertClassField K) := by
  let K₀ :=
    Reciprocity.numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K)
  let L := smallHilbertClassFieldSubextension K
  let F := abstractFixedField ℚ (SeparableClosure ℚ) L.field
  let T :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ)
      (secondSmallHilbertClassFieldSubextension K₀ L).below
  have hFType : (F : Type) = smallHilbertClassField K := by
    rfl
  have hTType : (T : Type) = (smallHilbertTowerTopField K : Type) := by
    rfl
  cases hFType
  cases hTType
  exact secondSmallHilbertClassFieldSubextension_ideleClassNorm_range K₀ L

/-- The actual second stage in the selected two-stage small Hilbert
tower is everywhere unramified over the first stage. -/
theorem smallHilbertTowerSecondStage_isEverywhereUnramified
    (K : Type) [Field K] [NumberField K] :
    IsEverywhereUnramified
      (smallHilbertClassField K)
      (smallHilbertTowerTopField K) :=
  isEverywhereUnramified_of_normRange_eq_smallHilbertNormSubgroup
    (smallHilbertTowerSecondStage_ideleClassNorm_range K)

/-- In the selected two-stage small Hilbert tower, the maximal abelian
intermediate extension of the top over the original base is exactly
the first small Hilbert class field. -/
theorem smallHilbertTower_maximalAbelianSubextension_eq_firstStage
    (K : Type) [Field K] [NumberField K] :
    maximalAbelianSubextension
        (smallHilbertTowerGaloisRealization K) =
      smallHilbertClassFieldSubextension K := by
  classical
  let K₀ :=
    Reciprocity.numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K)
  let L := smallHilbertClassFieldSubextension K
  let M := smallHilbertTowerSecondSubextension K
  let P := smallHilbertTowerGaloisRealization K
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K₀.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) L.below
  let T :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K₀.field (le_baseField K₀.field)) :=
    K₀.finite
  let hLfinite : Finite
      (K₀.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          K₀.field L.field L.below) :=
    L.finite
  let hPfinite : Finite
      (K₀.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          K₀.field P.field P.below) :=
    P.finite
  let : NumberField F := by
    let : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K₀.field hKfinite
    exact NumberField.of_module_finite ℚ F
  let : NumberField E := by
    let : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ)
        K₀.field L.field L.below hKfinite hLfinite
    exact NumberField.of_module_finite F E
  let : NumberField T := by
    let : FiniteDimensional F T :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ)
        K₀.field P.field P.below hKfinite hPfinite
    exact NumberField.of_module_finite F T
  have hPM : P.field = M.field := by
    simp only [
      P, smallHilbertTowerGaloisRealization,
      smallHilbertClassFieldGaloisSubextension,
      galoisSubextensionOfConjugateStableAbelianTower_field,
      M]
  have hPL : P.field.toSubgroup ≤ L.field.toSubgroup := by
    rw [hPM]
    exact M.below
  have hET : E ≤ T := by
    intro x hx
    change x ∈ abstractFixedField ℚ (SeparableClosure ℚ) L.field at hx
    change x ∈ abstractFixedField ℚ (SeparableClosure ℚ) P.field
    exact
      (abstractFixedField_le ℚ (SeparableClosure ℚ) hPL) hx
  let hETAlgebra : Algebra E T :=
    (IntermediateField.inclusion hET).toRingHom.toAlgebra
  let hFETScalarTower :
      @IsScalarTower F E T
        (Algebra.toSMul (R := F) (A := E))
        hETAlgebra.toSMul
        (Algebra.toSMul (R := F) (A := T)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hFirst :
      IsEverywhereUnramified F E := by
    apply
      isEverywhereUnramified_of_normRange_eq_smallHilbertNormSubgroup
        (K := F) (L := E)
    simpa only [F, E, K₀, L] using
      (smallHilbertClassField_ideleClassNorm_range_eq_intrinsic
        (K := K))
  have hEType : (E : Type) = smallHilbertClassField K := by
    rfl
  have hTType : (T : Type) = (smallHilbertTowerTopField K : Type) := by
    change
      (abstractFixedField ℚ (SeparableClosure ℚ) P.field : Type) =
        (abstractFixedField ℚ (SeparableClosure ℚ) M.field : Type)
    rw [hPM]
  have hSecond :
      IsEverywhereUnramified E T := by
    cases hEType
    cases hTType
    exact smallHilbertTowerSecondStage_isEverywhereUnramified K
  have hunramifiedTop :
      IsEverywhereUnramified F T :=
    IsEverywhereUnramified.trans hFirst hSecond
  apply le_antisymm
  · exact
      maximalAbelianSubextension_le_smallHilbertClassField_of_everywhereUnramified
        K₀ L P
        (GlobalClassFields.smallHilbertClassFieldSubextension_normSubgroup
          (K := K))
        hunramifiedTop
  · exact
      smallHilbertTowerBase_le_maximalAbelianSubextension
        K₀ L M
        ((smallHilbertTowerSecondSubextension_normSubgroup K).trans
          (smallHilbertTowerMiddleNormSubgroup_eq_conjugationEndpoint K₀ L))

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.PrincipalIdealTransfer
section















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/












set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Transfer input for the principal ideal theorem

At the generic level, the Galois correspondence realizes a subgroup
`S ≤ Gal(M / K)` as an intermediate field, while the transfer construction
independently realizes `Gal(M / M^S)` inside `Gal(M / K)`.  Identifying these
subgroups puts the commutator transfer in the form covered by Witt's theorem.
This generic input assumes neither a class-field realization nor a
norm-subgroup equality.

The theorems below specialize that input to the selected actual two-stage
small Hilbert tower and transport it to genuine idèle-class extension and
norm maps.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open GlobalClassFields
open KummerTheory
open LocalClassFieldTheory
open Reciprocity

variable (K : Type) [Field K] [NumberField K]

local instance
    principalIdealTransferIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance
    principalIdealTransferIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

/-- Extension-range containment descends along the lower leg of a finite
Galois tower. -/
 theorem ideleClassExtension_range_le_of_intermediate
    (F E U : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Field U] [NumberField U]
    [Algebra F U] [FiniteDimensional F U] [IsGalois F U]
    [Algebra F E] [Algebra E U] [IsScalarTower F E U]
    [FiniteDimensional F E] [FiniteDimensional E U]
    [IsGalois F E] [IsGalois E U]
    (N : Subgroup (IdeleClassGroup U))
    (hcontainment : (ideleClassExtension E U).range ≤ N) :
    (ideleClassExtension F U).range ≤ N := by
  rintro _ ⟨c, rfl⟩
  have hcomp :
      ideleClassExtension E U (ideleClassExtension F E c) =
        ideleClassExtension F U c := by
    simpa only [MonoidHom.comp_apply] using
      DFunLike.congr_fun (ideleClassExtension_comp F U E) c
  rw [← hcomp]
  exact hcontainment ⟨ideleClassExtension F E c, rfl⟩

/-- Internal bridge from the opaque rational transfer endpoint to the
explicit relative norm range used by the selected tower. -/
 theorem
    rationalFiniteNormTransferCanonicalMembership_to_explicitNormMembership
    (K H L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hHK : H.toSubgroup ≤ K.toSubgroup)
    (hLH : L.toSubgroup ≤ H.toSubgroup)
    (hHKnormal : (CyclicCohomology.extensionSubgroup K H hHK).Normal)
    (hLHnormal : (CyclicCohomology.extensionSubgroup H L hLH).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hKHfinite : Finite
      (K.toSubgroup ⧸ CyclicCohomology.extensionSubgroup K H hHK)]
    [hHfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H (le_baseField H))]
    [hHLfinite : Finite
      (H.toSubgroup ⧸ CyclicCohomology.extensionSubgroup H L hLH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := hKfinite) K)
    (hmembership :
      rationalFiniteNormTransferCanonicalOrdinaryExtensionNormMembership
        K H L hHK hLH hHKnormal hLHnormal c) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hHK
    let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLH
    letI : FiniteDimensional ℚ F :=
      RationalFiniteNormTransferInternal.fixedFiniteDimensional
        (hKfinite := hKfinite) K
    letI : FiniteDimensional F E :=
      RationalFiniteNormTransferInternal.relativeFiniteDimensional
        (hKfinite := hKfinite) (hfinite := hKHfinite)
        K H hHK
    letI : IsScalarTower ℚ F E :=
      RationalFiniteNormTransferInternal.relativeScalarTower K H hHK
    letI : FiniteDimensional ℚ E :=
      RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
        (hKfinite := hKfinite) (hfinite := hKHfinite)
        K H hHK
    letI : NumberField F :=
      RationalFiniteNormTransferInternal.fixedNumberField
        (hKfinite := hKfinite) K
    letI : NumberField E :=
      RationalFiniteNormTransferInternal.relativeNumberField
        (hKfinite := hKfinite) (hfinite := hKHfinite)
        K H hHK
    letI : FiniteDimensional ℚ U :=
      RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
        (hKfinite := hHfinite) (hfinite := hHLfinite)
        H L hLH
    letI : NumberField U :=
      RationalFiniteNormTransferInternal.relativeNumberField
        (hKfinite := hHfinite) (hfinite := hHLfinite)
        H L hLH
    letI : Algebra E U := by
      change Algebra
        (abstractFixedField ℚ (SeparableClosure ℚ) H) U
      exact U.algebra
    letI : Module E U := by
      change Module
        (abstractFixedField ℚ (SeparableClosure ℚ) H) U
      exact
        (U.algebra : Algebra
          (abstractFixedField ℚ (SeparableClosure ℚ) H) U).toModule
    letI : FiniteDimensional E U := by
      change FiniteDimensional
        (abstractFixedField ℚ (SeparableClosure ℚ) H) U
      exact RationalFiniteNormTransferInternal.relativeFiniteDimensional
        (hKfinite := hHfinite) (hfinite := hHLfinite)
        H L hLH
    letI : IsScalarTower ℚ E U := by
      change IsScalarTower ℚ
        (abstractFixedField ℚ (SeparableClosure ℚ) H) U
      exact RationalFiniteNormTransferInternal.relativeScalarTower H L hLH
    letI : IsGalois F E :=
      RationalFiniteNormTransferInternal.relativeIsGalois
        K H hHK hHKnormal
    letI : IsGalois E U := by
      change IsGalois
        (abstractFixedField ℚ (SeparableClosure ℚ) H) U
      exact RationalFiniteNormTransferInternal.relativeIsGalois
        H L hLH hLHnormal
    ideleClassExtension F E c ∈ (_root_.ideleClassNorm E U).range := by
  dsimp only
  unfold
    rationalFiniteNormTransferCanonicalOrdinaryExtensionNormMembership
    at hmembership
  unfold rationalFiniteNormTransferRelativeNormMembership at hmembership
  unfold
    rationalFiniteNormTransferOrdinaryExtensionRepresentative
    at hmembership
  exact hmembership

/-- The commutator transfer supplies the canonical zero class used by the
rational finite-norm bridge. -/
private theorem
    rationalFiniteNormTransferCanonicalFiniteNormClassZero_of_commutator
    (K₀ : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (M : FiniteGaloisSubextension K₀.field)
    (H T : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hTH : T.toSubgroup ≤ H.toSubgroup)
    (hHK : H.toSubgroup ≤ K₀.field.toSubgroup)
    (hmiddle : M.intermediateField (commutator M.extensionQuotient) = H)
    (htop : M.field = T)
    [hHTfinite : Finite
      (H.toSubgroup ⧸ CyclicCohomology.extensionSubgroup H T hTH)]
    (c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := K₀.finite) K₀.field) :
    rationalFiniteNormTransferCanonicalFiniteNormClassZero
      (hKfinite := K₀.finite) (hHLfinite := hHTfinite)
      K₀.field H T hHK hTH c := by
  let S := commutator M.extensionQuotient
  let : Finite
      (K₀.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup K₀.field M.field M.below) :=
    M.finite
  let : Finite
      ((M.intermediateField S).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (M.intermediateField S) M.field
          (M.field_le_intermediateField S)) :=
    M.extension_over_intermediate_finite S
  let a :
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K₀.field :=
    rationalAbstractFixedFieldIdeleClassEquivFixed K₀.field
      (Additive.ofMul c)
  have hzeroMap :
      M.intermediateNormQuotientInclusion
          rationalIdeleClassRepresentation S =
        0 :=
    intermediateNormQuotientInclusion_commutator_eq_zero
      rationalCyclotomicDegreeData rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      K₀ M
  have hzero :
      M.intermediateNormQuotientInclusion
          rationalIdeleClassRepresentation S
          (finiteNormClass rationalIdeleClassRepresentation
            K₀.field M.field M.below a) =
        0 := by
    rw [hzeroMap]
    rfl
  have hincludeRaw :=
    ClassFormation.FiniteGaloisSubextension.intermediateNormQuotientInclusion_finiteNormClass
      rationalIdeleClassRepresentation M S a
  have transportInclude
      (J V : ClosedSubgroup
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
      (hJ : M.intermediateField S = J)
      (hV : M.field = V)
      (hVJ : V.toSubgroup ≤ J.toSubgroup)
      (hJK : J.toSubgroup ≤ K₀.field.toSubgroup)
      [Finite
        (J.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup J V hVJ)] :
      (0 : FiniteNormQuotient rationalIdeleClassRepresentation
        J V hVJ) =
        finiteNormClass rationalIdeleClassRepresentation
          J V hVJ
          (fixedFieldInclusion rationalIdeleClassRepresentation
            K₀.field J hJK a) := by
    subst J
    subst V
    exact hzero.symm.trans hincludeRaw
  unfold rationalFiniteNormTransferCanonicalFiniteNormClassZero
  simpa only [a, S] using
    (transportInclude H T hmiddle htop hTH hHK)

/-- The selected two-stage tower supplies a canonical zero finite-norm class
for every idele class over its base fixed field. -/
@[irreducible]
 noncomputable def
    smallHilbertClassFieldCanonicalFiniteNormClassZeroStatement : Prop :=
  let K₀ :=
    numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K)
  let L := smallHilbertClassFieldSubextension K
  let N := smallHilbertTowerSecondSubextension K
  let H := L.field
  let hMH : N.field.toSubgroup ≤ H.toSubgroup := N.below
  let hHK : H.toSubgroup ≤ K₀.field.toSubgroup := L.below
  letI hHMfinite : Finite
      (H.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup H N.field hMH) :=
    N.finite
  ∀ c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := K₀.finite) K₀.field,
    rationalFiniteNormTransferCanonicalFiniteNormClassZero
      (hKfinite := K₀.finite) (hHLfinite := hHMfinite)
      K₀.field H N.field hHK hMH c

private theorem
    smallHilbertClassFieldCanonicalFiniteNormClassZeroStatement_proof :
    smallHilbertClassFieldCanonicalFiniteNormClassZeroStatement K := by
  unfold smallHilbertClassFieldCanonicalFiniteNormClassZeroStatement
  dsimp only
  intro c
  let K₀ :=
    numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K)
  let L := smallHilbertClassFieldSubextension K
  let N := smallHilbertTowerSecondSubextension K
  let M := smallHilbertTowerGaloisRealization K
  let H := L.field
  have hmiddle :
      M.intermediateField (commutator M.extensionQuotient) = H := by
    change M.abelianIntermediateField = L.field
    have h :=
      congrArg
        (fun A : FiniteAbelianSubextension K₀.field => A.field)
        (smallHilbertTower_maximalAbelianSubextension_eq_firstStage K)
    simpa only [M, L, maximalAbelianSubextension_field] using h
  have htop : M.field = N.field := by
    rfl
  let hMH : N.field.toSubgroup ≤ H.toSubgroup := N.below
  let hHK : H.toSubgroup ≤ K₀.field.toSubgroup := L.below
  let hHMfinite : Finite
      (H.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup H N.field hMH) :=
    N.finite
  change
    rationalFiniteNormTransferCanonicalFiniteNormClassZero
      (hKfinite := K₀.finite) (hHLfinite := hHMfinite)
      K₀.field H N.field hHK hMH c
  exact
    rationalFiniteNormTransferCanonicalFiniteNormClassZero_of_commutator
      (hHTfinite := hHMfinite)
      K₀ M H N.field hMH hHK hmiddle htop c

/-- The canonical zero classes of the selected tower satisfy the opaque
rational relative norm-membership endpoint. -/
@[irreducible]
 noncomputable def
    smallHilbertClassFieldCanonicalNormMembershipStatement : Prop :=
  let K₀ :=
    numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K)
  let L := smallHilbertClassFieldSubextension K
  let N := smallHilbertTowerSecondSubextension K
  let H := L.field
  let hMH : N.field.toSubgroup ≤ H.toSubgroup := N.below
  let hHK : H.toSubgroup ≤ K₀.field.toSubgroup := L.below
  let hHKnormal :
      (CyclicCohomology.extensionSubgroup K₀.field H hHK).Normal :=
    L.normal
  let hMHnormal :
      (CyclicCohomology.extensionSubgroup H N.field hMH).Normal :=
    N.normal
  letI hKHfinite : Finite
      (K₀.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup K₀.field H hHK) :=
    L.finite
  letI hHMfinite : Finite
      (H.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup H N.field hMH) :=
    N.finite
  ∀ c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := K₀.finite) K₀.field,
    rationalFiniteNormTransferCanonicalOrdinaryExtensionNormMembership
      (hKfinite := K₀.finite) (hKHfinite := hKHfinite)
      (hHLfinite := hHMfinite)
      K₀.field H N.field hHK hMH hHKnormal hMHnormal c

 theorem
    smallHilbertClassFieldCanonicalNormMembershipStatement_proof :
    smallHilbertClassFieldCanonicalNormMembershipStatement K := by
  unfold smallHilbertClassFieldCanonicalNormMembershipStatement
  dsimp only
  intro c
  let K₀ :=
    numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K)
  let L := smallHilbertClassFieldSubextension K
  let N := smallHilbertTowerSecondSubextension K
  let H := L.field
  let hMH : N.field.toSubgroup ≤ H.toSubgroup := N.below
  let hHK : H.toSubgroup ≤ K₀.field.toSubgroup := L.below
  let hHKnormal :
      (CyclicCohomology.extensionSubgroup K₀.field H hHK).Normal :=
    L.normal
  let hMHnormal :
      (CyclicCohomology.extensionSubgroup H N.field hMH).Normal :=
    N.normal
  let hKHfinite : Finite
      (K₀.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup K₀.field H hHK) :=
    L.finite
  let hHMfinite : Finite
      (H.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup H N.field hMH) :=
    N.finite
  have hincludeAll :=
    smallHilbertClassFieldCanonicalFiniteNormClassZeroStatement_proof K
  unfold
    smallHilbertClassFieldCanonicalFiniteNormClassZeroStatement
    at hincludeAll
  have hincludeCanonical :
      rationalFiniteNormTransferCanonicalFiniteNormClassZero
        (hKfinite := K₀.finite) (hHLfinite := hHMfinite)
        K₀.field H N.field hHK hMH c := by
    exact hincludeAll c
  change
    rationalFiniteNormTransferCanonicalOrdinaryExtensionNormMembership
      (hKfinite := K₀.finite) (hKHfinite := hKHfinite)
      (hHLfinite := hHMfinite)
      K₀.field H N.field hHK hMH hHKnormal hMHnormal c
  exact
    rationalFiniteNormTransferCanonicalFiniteNormClassZero_implies_normMembership
      (hKfinite := K₀.finite) (hKHfinite := hKHfinite)
      (hHLfinite := hHMfinite)
      K₀.field H N.field hHK hMH hHKnormal hMHnormal
      c hincludeCanonical

/-- The selected rational transfer endpoint, exposed on the explicit
relative fixed-field spine used by the tower containment. -/
 noncomputable abbrev
    smallHilbertClassFieldExplicitNormMembershipStatement : Prop :=
  let K₀ :=
    numberFieldTowerFiniteAbstractField K
      (smallHilbertClassFieldNormAmbient K)
  let L := smallHilbertClassFieldSubextension K
  let N := smallHilbertTowerSecondSubextension K
  let H := L.field
  let hMH : N.field.toSubgroup ≤ H.toSubgroup := N.below
  let hHK : H.toSubgroup ≤ K₀.field.toSubgroup := L.below
  let hHKnormal :
      (CyclicCohomology.extensionSubgroup K₀.field H hHK).Normal :=
    L.normal
  let hMHnormal :
      (CyclicCohomology.extensionSubgroup H N.field hMH).Normal :=
    N.normal
  letI hKHfinite : Finite
      (K₀.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup K₀.field H hHK) :=
    L.finite
  letI hHMfinite : Finite
      (H.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup H N.field hMH) :=
    N.finite
  letI hHfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          H (le_baseField H)) :=
    FiniteGaloisSubextension.finite_extension_trans
      hHK (le_baseField K₀.field)
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K₀.field
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hHK
  let U := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hMH
  letI : FiniteDimensional ℚ F :=
    RationalFiniteNormTransferInternal.fixedFiniteDimensional
      (hKfinite := K₀.finite) K₀.field
  letI : FiniteDimensional F E :=
    RationalFiniteNormTransferInternal.relativeFiniteDimensional
      (hKfinite := K₀.finite) (hfinite := hKHfinite)
      K₀.field H hHK
  letI : IsScalarTower ℚ F E :=
    RationalFiniteNormTransferInternal.relativeScalarTower K₀.field H hHK
  letI : FiniteDimensional ℚ E :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      (hKfinite := K₀.finite) (hfinite := hKHfinite)
      K₀.field H hHK
  letI : NumberField F :=
    RationalFiniteNormTransferInternal.fixedNumberField
      (hKfinite := K₀.finite) K₀.field
  letI : NumberField E :=
    RationalFiniteNormTransferInternal.relativeNumberField
      (hKfinite := K₀.finite) (hfinite := hKHfinite)
      K₀.field H hHK
  letI : FiniteDimensional ℚ U :=
    RationalFiniteNormTransferInternal.relativeAbsoluteFiniteDimensional
      (hKfinite := hHfinite) (hfinite := hHMfinite)
      H N.field hMH
  letI : NumberField U :=
    RationalFiniteNormTransferInternal.relativeNumberField
      (hKfinite := hHfinite) (hfinite := hHMfinite)
      H N.field hMH
  letI : Algebra E U := by
    change Algebra
      (abstractFixedField ℚ (SeparableClosure ℚ) H) U
    exact U.algebra
  letI : Module E U := by
    change Module
      (abstractFixedField ℚ (SeparableClosure ℚ) H) U
    exact
      (U.algebra : Algebra
        (abstractFixedField ℚ (SeparableClosure ℚ) H) U).toModule
  letI : FiniteDimensional E U := by
    change FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ) H) U
    exact RationalFiniteNormTransferInternal.relativeFiniteDimensional
      (hKfinite := hHfinite) (hfinite := hHMfinite)
      H N.field hMH
  letI : IsScalarTower ℚ E U := by
    change IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) H) U
    exact RationalFiniteNormTransferInternal.relativeScalarTower
      H N.field hMH
  letI : IsGalois F E :=
    RationalFiniteNormTransferInternal.relativeIsGalois
      K₀.field H hHK hHKnormal
  letI : IsGalois E U := by
    change IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) H) U
    exact RationalFiniteNormTransferInternal.relativeIsGalois
      H N.field hMH hMHnormal
  ∀ c : rationalFiniteNormTransferBaseIdeleClass
      (hKfinite := K₀.finite) K₀.field,
    ideleClassExtension F E c ∈ (_root_.ideleClassNorm E U).range

 structure SmallHilbertClassFieldExplicitNormMembershipData
    (K : Type) [Field K] [NumberField K] : Type where
  membership : smallHilbertClassFieldExplicitNormMembershipStatement K

 noncomputable def
    smallHilbertClassFieldExplicitNormMembershipData_proof :
    SmallHilbertClassFieldExplicitNormMembershipData K where
  membership := by
    unfold smallHilbertClassFieldExplicitNormMembershipStatement
    dsimp only
    intro c
    let K₀ :=
      numberFieldTowerFiniteAbstractField K
        (smallHilbertClassFieldNormAmbient K)
    let L := smallHilbertClassFieldSubextension K
    let N := smallHilbertTowerSecondSubextension K
    let H := L.field
    let hMH : N.field.toSubgroup ≤ H.toSubgroup := N.below
    let hHK : H.toSubgroup ≤ K₀.field.toSubgroup := L.below
    let hHKnormal :
        (CyclicCohomology.extensionSubgroup K₀.field H hHK).Normal :=
      L.normal
    let hMHnormal :
        (CyclicCohomology.extensionSubgroup H N.field hMH).Normal :=
      N.normal
    let hKHfinite : Finite
        (K₀.field.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup K₀.field H hHK) :=
      L.finite
    let hHMfinite : Finite
        (H.toSubgroup ⧸
          CyclicCohomology.extensionSubgroup H N.field hMH) :=
      N.finite
    let hHfinite : Finite
        ((baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
          CyclicCohomology.extensionSubgroup
            (baseField
              (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
            H (le_baseField H)) :=
      FiniteGaloisSubextension.finite_extension_trans
        hHK (le_baseField K₀.field)
    have hmembershipAll :=
      smallHilbertClassFieldCanonicalNormMembershipStatement_proof K
    unfold
      smallHilbertClassFieldCanonicalNormMembershipStatement
      at hmembershipAll
    have hmembership :
        rationalFiniteNormTransferCanonicalOrdinaryExtensionNormMembership
          (hKfinite := K₀.finite) (hKHfinite := hKHfinite)
          (hHLfinite := hHMfinite)
          K₀.field H N.field hHK hMH hHKnormal hMHnormal c :=
      hmembershipAll c
    exact
      rationalFiniteNormTransferCanonicalMembership_to_explicitNormMembership
        (hKfinite := K₀.finite) (hKHfinite := hKHfinite)
        (hHfinite := hHfinite) (hHLfinite := hHMfinite)
        K₀.field H N.field hHK hMH hHKnormal hMHnormal c hmembership

/-- The named proposition underlying the fixed-field-base form of the
two-stage transfer containment.  Keeping the dependent idele maps behind one
opaque boundary prevents every consumer from reconstructing their instance
towers while elaborating a theorem signature. -/
@[irreducible]
noncomputable def smallHilbertClassFieldBaseSecondNormRangeContainment : Prop :=
  (ideleClassExtension
    (smallHilbertClassFieldBase K)
    (smallHilbertClassField K)).range ≤
      smallHilbertClassFieldNormSubgroup
        (K := smallHilbertClassField K)

/-- Witt transfer for the genuine selected two-stage tower: every
idele class extended from the selected base fixed field to the first
small Hilbert class field is a norm from the actual second stage. -/
theorem
    smallHilbertClassFieldBase_ideleClassExtension_range_le_secondNormRange :
    smallHilbertClassFieldBaseSecondNormRangeContainment K := by
  unfold smallHilbertClassFieldBaseSecondNormRangeContainment
  change
    (ideleClassExtension
      (smallHilbertClassFieldBase K)
      (smallHilbertClassField K)).range ≤
        smallHilbertClassFieldNormSubgroup
          (K := smallHilbertClassField K)
  have hrawMembershipAll :=
    (smallHilbertClassFieldExplicitNormMembershipData_proof K).membership
  unfold
    smallHilbertClassFieldExplicitNormMembershipStatement
    at hrawMembershipAll
  rintro _ ⟨c, rfl⟩
  exact
    Eq.mp
      (congrArg
        (fun A : Subgroup (IdeleClassGroup (smallHilbertClassField K)) =>
          ideleClassExtension
            (smallHilbertClassFieldBase K)
            (smallHilbertClassField K) c ∈ A)
        (smallHilbertTowerSecondStage_ideleClassNorm_range K))
      (hrawMembershipAll c)

/-- The named proposition underlying the original-base form of the two-stage
transfer containment. -/
@[irreducible]
noncomputable def smallHilbertClassFieldSecondNormRangeContainment : Prop :=
  (ideleClassExtension K (smallHilbertClassField K)).range ≤
      smallHilbertClassFieldNormSubgroup
        (K := smallHilbertClassField K)

 structure SmallHilbertClassFieldSecondNormRangeContainmentData
    (K : Type) [Field K] [NumberField K] : Type where
  containment : smallHilbertClassFieldSecondNormRangeContainment K

 noncomputable def
    smallHilbertClassFieldSecondNormRangeContainmentData_proof :
    SmallHilbertClassFieldSecondNormRangeContainmentData K where
  containment := by
    unfold smallHilbertClassFieldSecondNormRangeContainment
    let : IsGalois K (smallHilbertClassFieldBase K) :=
      IsGalois.of_algEquiv
        (smallHilbertClassFieldBaseEquivOverOriginal K)
    have hbase :=
      smallHilbertClassFieldBase_ideleClassExtension_range_le_secondNormRange K
    unfold smallHilbertClassFieldBaseSecondNormRangeContainment at hbase
    exact
      ideleClassExtension_range_le_of_intermediate
        K (smallHilbertClassFieldBase K) (smallHilbertClassField K)
        (smallHilbertClassFieldNormSubgroup
          (K := smallHilbertClassField K)) hbase

/-- Every idele class extended from the original number field to its
selected small Hilbert class field is a norm from the actual second
stage.  This is the original-base form of the middle vertical arrow in
the principal-ideal-theorem diagram. -/
theorem
    smallHilbertClassField_ideleClassExtension_range_le_secondNormRange :
    smallHilbertClassFieldSecondNormRangeContainment K :=
  (smallHilbertClassFieldSecondNormRangeContainmentData_proof K).containment

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.RationalFiniteNormTransfer.All
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Rational finite-norm transport

This compatibility facade exports the fixed-field instance spine and the
independently compiled representative, quotient, compatibility, membership,
zero-transport, and final finite-norm-class leaves.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayClassPrimeIdele
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Prime idèles and ideal ray classes

A normalized one-place prime idèle is prime to every modulus whose
finite support omits that prime.  Its fractional ideal is the
corresponding prime ideal, so the idelic and ideal-theoretic ray-class
constructions use exactly the same prime representative.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain IdeleGroup

universe u

theorem rayClassPrimeIdeleClassGroupIsMulCommutative
    (F : Type u) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] rayClassPrimeIdeleClassGroupIsMulCommutative

section GenericPrimeIdele

variable {K : Type u} [Field K] [NumberField K]

/-- A normalized one-place prime idèle is prime to a modulus whenever
the supporting prime does not occur in the modulus. -/
theorem finitePrimeIdele_mem_idelePrimeToModulusSubgroup
    (m : RayClass.Modulus K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    finitePrimeIdele v ∈
      RayClass.idelePrimeToModulusSubgroup m := by
  constructor
  · change
      1 ∈
        m.infiniteCongruenceSubgroup
    exact
      m.infiniteCongruenceSubgroup.one_mem
  · intro w hw
    have hwv : w ≠ v := by
      intro h
      exact hv (h ▸ hw)
    change
      IdeleGroup.finiteComponent w
          (finitePrimeIdele v) ∈
        RayClass.localHigherUnitGroup w (m.finitePart w)
    rw [finitePrimeIdele,
      IdeleGroup.finitePlaceIdele_finiteComponent_of_ne
        v w (FiniteIdeleGroup.chosenLocalOrderSection v 1) hwv]
    exact
      (RayClass.localHigherUnitGroup w (m.finitePart w)).one_mem

/-- The fractional-ideal image of a normalized one-place prime idèle,
viewed as prime to a modulus, is the corresponding prime-to-modulus
prime ideal. -/
@[simp]
theorem primeToIdealMap_finitePrimeIdele
    (m : RayClass.Modulus K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    RayClass.primeToIdealMap m
        ⟨finitePrimeIdele v,
          finitePrimeIdele_mem_idelePrimeToModulusSubgroup
            m v hv⟩ =
      RayClass.primeToModulusIdeal m v hv := by
  apply Subtype.ext
  exact
    fractionalIdeal_finitePrimeIdele v

/-- The ideal-ray projection of a normalized one-place prime idèle is
the ideal ray class of the corresponding prime ideal. -/
@[simp]
theorem idealRayProjection_finitePrimeIdele
    (m : RayClass.Modulus K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    RayClass.idealRayProjection m
        ⟨finitePrimeIdele v,
          finitePrimeIdele_mem_idelePrimeToModulusSubgroup
            m v hv⟩ =
      QuotientGroup.mk'
        (RayClass.principalRayIdealSubgroup m)
        (RayClass.primeToModulusIdeal m v hv) := by
  rw [RayClass.idealRayProjection,
    MonoidHom.comp_apply,
    primeToIdealMap_finitePrimeIdele]

/-- The idèle-class/full-idèle ray-class equivalence evaluates on a
double quotient representative by forgetting the intermediate
principal-idèle quotient. -/
@[simp]
theorem rayClassGroupEquivIdeleQuotient_mk_mk
    (m : RayClass.Modulus K)
    (a : IdeleGroup K) :
    RayClass.rayClassGroupEquivIdeleQuotient m
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup m)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      QuotientGroup.mk'
        (RayClass.Modulus.ideleCongruenceSubgroup m ⊔
          IdeleGroup.principalSubgroup K) a := by
  exact
    QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk
      (IdeleGroup.principalSubgroup K)
      (RayClass.Modulus.ideleCongruenceSubgroup m ⊔
        IdeleGroup.principalSubgroup K)
      le_sup_right a

/-- The canonical idelic-to-ideal ray-class equivalence sends a
prime-to-modulus idèle class to the ideal ray class of its fractional
ideal. -/
@[simp]
theorem rayClassGroupEquivIdealRayClassGroup_mk_primeTo
    (m : RayClass.Modulus K)
    (a : RayClass.idelePrimeToModulusSubgroup m) :
    RayClass.rayClassGroupEquivIdealRayClassGroup m
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup m)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (a : IdeleGroup K))) =
      RayClass.idealRayProjection m a := by
  change
    RayClass.quotientRaySubgroupEquivIdealRayClassGroup m
        ((RayClass.quotientRaySubgroupEquivIdeleRayQuotient m).symm
          (RayClass.rayClassGroupEquivIdeleQuotient m
            (QuotientGroup.mk'
              (RayClass.Modulus.congruenceSubgroup m)
              (QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K)
                (a : IdeleGroup K))))) =
      RayClass.idealRayProjection m a
  rw [rayClassGroupEquivIdeleQuotient_mk_mk]
  change
    RayClass.quotientRaySubgroupEquivIdealRayClassGroup m
        ((RayClass.quotientRaySubgroupEquivIdeleRayQuotient m).symm
          (RayClass.primeToRayClassProjection m a)) =
      RayClass.idealRayProjection m a
  rw [← RayClass.quotientRaySubgroupEquivIdeleRayQuotient_mk m a,
    MulEquiv.symm_apply_apply,
    RayClass.quotientRaySubgroupEquivIdealRayClassGroup_mk]

end GenericPrimeIdele

variable {K : Type} [Field K] [NumberField K]

/-- The ideal Artin map of the fractional ideal attached to a
prime-to-modulus idèle is its direct class in the idèle-class
quotient.  This is the commuting square between the idelic and
ideal-theoretic ray-class constructions. -/
@[simp]
theorem idealArtinMap_primeToIdealMap
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N)
    (a : RayClass.idelePrimeToModulusSubgroup m) :
    IdealClassFieldTheory.idealArtinMap m N hm
        (RayClass.primeToIdealMap m a) =
      QuotientGroup.mk' N
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (a : IdeleGroup K)) := by
  let e :=
    RayClass.rayClassGroupEquivIdealRayClassGroup m
  let c : RayClass.RayClassGroup m :=
    QuotientGroup.mk'
      (RayClass.Modulus.congruenceSubgroup m)
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (a : IdeleGroup K))
  have he :
      e c = RayClass.idealRayProjection m a := by
    exact rayClassGroupEquivIdealRayClassGroup_mk_primeTo m a
  have he' :
      e.symm (RayClass.idealRayProjection m a) = c := by
    rw [← he, e.symm_apply_apply]
  change
    IdealClassFieldTheory.rayClassToNormQuotient m N hm
        (e.symm (RayClass.idealRayProjection m a)) =
      QuotientGroup.mk' N
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (a : IdeleGroup K))
  rw [he', IdealClassFieldTheory.rayClassToNormQuotient_mk]

/-- Outside a defining modulus, the ideal-theoretic Frobenius class is
the quotient class of the normalized one-place prime idèle. -/
@[simp]
theorem idealFrobeniusClass_eq_finitePrimeIdeleClass
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    IdealClassFieldTheory.idealFrobeniusClass
        m N hm v hv =
      QuotientGroup.mk' N
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (finitePrimeIdele v)) := by
  rw [IdealClassFieldTheory.idealFrobeniusClass,
    ← primeToIdealMap_finitePrimeIdele m v hv,
    idealArtinMap_primeToIdealMap]

/-- The ideal Artin Frobenius class for the big Hilbert norm subgroup is
the canonical big-Hilbert Frobenius class. -/
theorem bigHilbertIdealFrobeniusClass_eq_bigHilbertFrobeniusClass
    (v : HeightOneSpectrum (𝓞 K)) :
    IdealClassFieldTheory.idealFrobeniusClass
        (RayClass.Modulus.narrowOfFinite
          (0 : RayClass.FiniteModulus K))
        (bigHilbertClassFieldNormSubgroup (K := K))
        (bigHilbertClassFieldNormSubgroup_isDefiningModulus
          (K := K))
        v (by simp) =
      bigHilbertFrobeniusClass v := by
  have hm :
      (RayClass.Modulus.narrowOfFinite
        (0 : RayClass.FiniteModulus K)).congruenceSubgroup ≤
          bigHilbertClassFieldNormSubgroup (K := K) := by
    simpa only [IsDefiningModulus] using
      (bigHilbertClassFieldNormSubgroup_isDefiningModulus (K := K))
  rw [idealFrobeniusClass_eq_finitePrimeIdeleClass (hm := hm)]
  apply
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).injective
  simpa only [bigHilbertFrobeniusClass, MulEquiv.apply_symm_apply] using
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk
      (K := K) (finitePrimeIdele v))

/-- The order of the big-Hilbert ideal Artin Frobenius is the order of
the corresponding narrow ideal class. -/
theorem orderOf_bigHilbertIdealFrobeniusClass
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf
        (IdealClassFieldTheory.idealFrobeniusClass
          (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K))
          (bigHilbertClassFieldNormSubgroup (K := K))
          (bigHilbertClassFieldNormSubgroup_isDefiningModulus
            (K := K))
          v (by simp)) =
      orderOf
        (QuotientGroup.mk'
          (RayClass.narrowDenominator (K := K))
          (finitePrimeIdele v)) := by
  rw [bigHilbertIdealFrobeniusClass_eq_bigHilbertFrobeniusClass]
  exact
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm.orderOf_eq
        (QuotientGroup.mk'
          (RayClass.narrowDenominator (K := K))
          (finitePrimeIdele v))

/-- The big-Hilbert ideal Artin Frobenius is trivial exactly when its
prime ideal has a totally positive generator. -/
theorem
    bigHilbertIdealFrobeniusClass_eq_one_iff_exists_totallyPositiveGenerator
    (v : HeightOneSpectrum (𝓞 K)) :
    IdealClassFieldTheory.idealFrobeniusClass
        (RayClass.Modulus.narrowOfFinite
          (0 : RayClass.FiniteModulus K))
        (bigHilbertClassFieldNormSubgroup (K := K))
        (bigHilbertClassFieldNormSubgroup_isDefiningModulus
          (K := K))
        v (by simp) =
        1 ↔
      ∃ x : Kˣ,
        IdeleGroup.principalIdele K x ∈
            RayClass.idelePrimeToModulusSubgroup
              (RayClass.Modulus.narrowOfFinite
                (0 : RayClass.FiniteModulus K)) ∧
          toPrincipalIdeal (𝓞 K) K x =
            FractionalIdealGroup.prime v := by
  rw [
    bigHilbertIdealFrobeniusClass_eq_bigHilbertFrobeniusClass,
    bigHilbertFrobeniusClass_eq_one_iff_exists_totallyPositiveGenerator]

/-- The ideal Artin Frobenius class for the small Hilbert norm subgroup
is the canonical small-Hilbert Frobenius class. -/
theorem smallHilbertIdealFrobeniusClass_eq_smallHilbertFrobeniusClass
    (v : HeightOneSpectrum (𝓞 K)) :
    IdealClassFieldTheory.idealFrobeniusClass
        (0 : RayClass.Modulus K)
        (smallHilbertClassFieldNormSubgroup (K := K))
        (smallHilbertClassFieldNormSubgroup_isDefiningModulus
          (K := K))
        v (by simp) =
      IdealClassFieldTheory.smallHilbertFrobeniusClass v := by
  have hm :
      (0 : RayClass.Modulus K).congruenceSubgroup ≤
        smallHilbertClassFieldNormSubgroup (K := K) := by
    simpa only [IsDefiningModulus] using
      (smallHilbertClassFieldNormSubgroup_isDefiningModulus (K := K))
  rw [idealFrobeniusClass_eq_finitePrimeIdeleClass (hm := hm)]
  apply
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).injective
  simpa only [IdealClassFieldTheory.smallHilbertFrobeniusClass,
    MulEquiv.apply_symm_apply,
    smallHilbertClassFieldQuotientEquivClassGroup_mk] using
      IdeleGroup.idealClass_finitePrimeIdele v

/-- The order of the small-Hilbert ideal Artin Frobenius is the order of
the corresponding ordinary ideal class. -/
theorem orderOf_smallHilbertIdealFrobeniusClass
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf
        (IdealClassFieldTheory.idealFrobeniusClass
          (0 : RayClass.Modulus K)
          (smallHilbertClassFieldNormSubgroup (K := K))
          (smallHilbertClassFieldNormSubgroup_isDefiningModulus
            (K := K))
          v (by simp)) =
      orderOf
        (ClassGroup.mk K
          (FractionalIdealGroup.prime v)) := by
  rw [smallHilbertIdealFrobeniusClass_eq_smallHilbertFrobeniusClass]
  exact
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).symm.orderOf_eq
        (ClassGroup.mk K
          (FractionalIdealGroup.prime v))

/-- The small-Hilbert ideal Artin Frobenius is trivial exactly when its
prime ideal is principal. -/
theorem smallHilbertIdealFrobeniusClass_eq_one_iff_principal
    (v : HeightOneSpectrum (𝓞 K)) :
    IdealClassFieldTheory.idealFrobeniusClass
        (0 : RayClass.Modulus K)
        (smallHilbertClassFieldNormSubgroup (K := K))
        (smallHilbertClassFieldNormSubgroup_isDefiningModulus
          (K := K))
        v (by simp) =
        1 ↔
      FractionalIdealGroup.prime v ∈
        (toPrincipalIdeal (𝓞 K) K).range := by
  rw [smallHilbertIdealFrobeniusClass_eq_smallHilbertFrobeniusClass]
  exact
    IdealClassFieldTheory.splitsCompletelyInSmallHilbertClassField_iff_principal v

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorFrobenius
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Prime classes at the narrow finite norm conductor

The one-place idèle of normalized order one defines two compatible
prime classes: one in the ray class group at the exact narrow finite norm
conductor, and one in the actual idele-class norm quotient.  The
canonical narrow-finite-conductor ray-class map sends the former to the latter.

For cyclic extensions the order of the norm-quotient class divides the
extension degree.  Complete splitting forces this class to be trivial;
when the narrow-finite-conductor ray-class presentation is maximal, it also
forces the narrow finite conductor ray prime class itself to be trivial.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain IdeleGroup

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

-- Reuse the normality witness embedded in the imported ideal-Artin maps.
-- Without it, every occurrence of the norm quotient repeats an expensive
-- unsuccessful instance search and builds a non-definitional witness.
attribute [local instance]
  IdealClassFieldTheory.ideleClassSubgroupNormal

/-- The class of the normalized one-place prime idèle in the ray class
group at the exact narrow finite conductor of the actual norm subgroup. -/
def narrowFiniteConductorRayPrimeClass
    (v : HeightOneSpectrum (𝓞 K)) :
    RayClass.RayClassGroup
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L))) :=
  QuotientGroup.mk'
    (RayClass.Modulus.congruenceSubgroup
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L))))
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K)
      (finitePrimeIdele v))

/-- The class of the normalized one-place prime idèle in the actual
idele-class norm quotient. -/
def ideleClassNormFrobeniusClass
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleClassGroup K ⧸
      (_root_.ideleClassNorm K L).range :=
  QuotientGroup.mk'
    ((_root_.ideleClassNorm K L).range)
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K)
      (finitePrimeIdele v))

/-- At a prime outside the exact narrow finite norm conductor, the ideal-theoretic
Frobenius class agrees with the class of the normalized one-place idèle
in the actual norm quotient. -/
theorem
    narrowFiniteConductorIdealFrobeniusClass_eq_ideleClassNormFrobeniusClass
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L)).support) :
    IdealClassFieldTheory.idealFrobeniusClass
        (RayClass.Modulus.narrowOfFinite
          (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
        ((_root_.ideleClassNorm K L).range)
        (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
          (K := K) (L := L))
        v hv =
      ideleClassNormFrobeniusClass
        (K := K) (L := L) v := by
  let m : RayClass.Modulus K :=
    RayClass.Modulus.narrowOfFinite
      (ideleClassNormNarrowFiniteConductor (K := K) (L := L))
  let N := (_root_.ideleClassNorm K L).range
  let hm : RayClass.Modulus.congruenceSubgroup m ≤ N :=
    ideleClassNorm_narrowFiniteConductor_isDefiningModulus
      (K := K) (L := L)
  let a : RayClass.idelePrimeToModulusSubgroup m :=
    ⟨finitePrimeIdele v,
      finitePrimeIdele_mem_idelePrimeToModulusSubgroup m v hv⟩
  have hIdeal :
      RayClass.primeToIdealMap m a =
        RayClass.primeToModulusIdeal m v hv :=
    primeToIdealMap_finitePrimeIdele m v hv
  have hArtin :
      IdealClassFieldTheory.idealArtinMap m N hm
          (RayClass.primeToIdealMap m a) =
        QuotientGroup.mk' N
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (a : IdeleGroup K)) :=
    idealArtinMap_primeToIdealMap m N hm a
  change
    IdealClassFieldTheory.idealArtinMap m N hm
        (RayClass.primeToModulusIdeal m v hv) =
      QuotientGroup.mk' N
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (finitePrimeIdele v))
  calc
    _ = IdealClassFieldTheory.idealArtinMap m N hm
          (RayClass.primeToIdealMap m a) :=
      congrArg (IdealClassFieldTheory.idealArtinMap m N hm) hIdeal.symm
    _ = QuotientGroup.mk' N
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (a : IdeleGroup K)) := hArtin
    _ = QuotientGroup.mk' N
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (finitePrimeIdele v)) := rfl

/-- The order of a Frobenius class in the actual norm quotient is the
order of its prime ideal modulo the ideal Artin kernel at the exact narrow
finite norm conductor. -/
theorem
    orderOf_ideleClassNormFrobeniusClass_eq_orderOf_idealArtinPrimeClass
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L)).support) :
    orderOf
        (ideleClassNormFrobeniusClass
          (K := K) (L := L) v) =
      orderOf
        (QuotientGroup.mk'
          (IdealClassFieldTheory.idealArtinKernel
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
            ((_root_.ideleClassNorm K L).range)
            (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
              (K := K) (L := L)))
          (RayClass.primeToModulusIdeal
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
            v hv)) := by
  rw [←
    narrowFiniteConductorIdealFrobeniusClass_eq_ideleClassNormFrobeniusClass
      (K := K) (L := L) v hv]
  exact
    IdealClassFieldTheory.orderOf_idealFrobeniusClass
      (RayClass.Modulus.narrowOfFinite
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
      ((_root_.ideleClassNorm K L).range)
      (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
        (K := K) (L := L))
      v hv

/-- Triviality of the actual norm-quotient Frobenius class is equivalent
to membership of the corresponding prime ideal in the ideal Artin kernel at
the exact narrow finite conductor. -/
theorem
    ideleClassNormFrobeniusClass_eq_one_iff_narrowFiniteConductorPrimeIdeal_mem_idealArtinKernel
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L)).support) :
    ideleClassNormFrobeniusClass
          (K := K) (L := L) v =
        1 ↔
      RayClass.primeToModulusIdeal
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
          v hv ∈
        IdealClassFieldTheory.idealArtinKernel
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
          ((_root_.ideleClassNorm K L).range)
          (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
            (K := K) (L := L)) := by
  rw [←
    narrowFiniteConductorIdealFrobeniusClass_eq_ideleClassNormFrobeniusClass
      (K := K) (L := L) v hv]
  rfl

/-- The canonical narrow-finite-conductor ray-class map sends the narrow
finite conductor ray prime class to the corresponding actual norm-quotient
Frobenius class. -/
@[simp]
theorem
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_rayPrimeClass
    (v : HeightOneSpectrum (𝓞 K)) :
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
        (K := K) (L := L)
        (narrowFiniteConductorRayPrimeClass
          (K := K) (L := L) v) =
      ideleClassNormFrobeniusClass
        (K := K) (L := L) v :=
  rfl

/-- The order of the actual norm-quotient Frobenius class divides the order
of its lift to the exact narrow-finite-conductor ray class group. -/
theorem
    orderOf_ideleClassNormFrobeniusClass_dvd_orderOf_narrowFiniteConductorRayPrimeClass
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf
        (ideleClassNormFrobeniusClass
          (K := K) (L := L) v) ∣
      orderOf
        (narrowFiniteConductorRayPrimeClass
          (K := K) (L := L) v) := by
  rw [←
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_rayPrimeClass
      (K := K) (L := L) v]
  exact
    orderOf_map_dvd
      (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
        (K := K) (L := L))
      (narrowFiniteConductorRayPrimeClass
        (K := K) (L := L) v)

/-- Equal source and target orders make triviality of the narrow finite
conductor ray prime class equivalent to triviality of its actual norm-quotient
Frobenius class. -/
theorem
    narrowFiniteConductorRayPrimeClass_eq_one_iff_ideleClassNormFrobeniusClass_eq_one
    (hcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range))
    (v : HeightOneSpectrum (𝓞 K)) :
    narrowFiniteConductorRayPrimeClass
        (K := K) (L := L) v = 1 ↔
      ideleClassNormFrobeniusClass
        (K := K) (L := L) v = 1 := by
  let f :=
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
      (K := K) (L := L)
  have hfInjective : Function.Injective f :=
    (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_injective_iff_card_eq_normQuotient_card
      (K := K) (L := L)).2 hcard
  constructor
  · intro hprime
    calc
      ideleClassNormFrobeniusClass
          (K := K) (L := L) v =
          f (narrowFiniteConductorRayPrimeClass
            (K := K) (L := L) v) := by
        rw [
          narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_rayPrimeClass]
      _ = f 1 :=
        congrArg f hprime
      _ = 1 :=
        map_one f
  · intro hnorm
    apply hfInjective
    rw [
      narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_rayPrimeClass,
      hnorm, map_one]

/-- Equal source and target orders make the narrow finite conductor ray prime class
and its actual norm-quotient image have the same order. -/
theorem
    orderOf_narrowFiniteConductorRayPrimeClass_eq_orderOf_ideleClassNormFrobeniusClass
    (hcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range))
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf
        (narrowFiniteConductorRayPrimeClass
          (K := K) (L := L) v) =
      orderOf
        (ideleClassNormFrobeniusClass
          (K := K) (L := L) v) := by
  let f :=
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
      (K := K) (L := L)
  have hfInjective : Function.Injective f :=
    (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_injective_iff_card_eq_normQuotient_card
      (K := K) (L := L)).2 hcard
  have horder :=
    orderOf_injective f hfInjective
      (narrowFiniteConductorRayPrimeClass
        (K := K) (L := L) v)
  rw [
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_rayPrimeClass
      (K := K) (L := L) v] at horder
  exact horder.symm

/-- When the exact narrow-finite-conductor ray presentation has the same order as
the actual norm quotient, triviality of its ray prime class is
equivalent to membership of the prime ideal in the ideal Artin kernel. -/
theorem
    narrowFiniteConductorRayPrimeClass_eq_one_iff_narrowFiniteConductorPrimeIdeal_mem_idealArtinKernel
    (hcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range))
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L)).support) :
    narrowFiniteConductorRayPrimeClass
          (K := K) (L := L) v =
        1 ↔
      RayClass.primeToModulusIdeal
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
          v hv ∈
        IdealClassFieldTheory.idealArtinKernel
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
          ((_root_.ideleClassNorm K L).range)
          (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
            (K := K) (L := L)) := by
  rw [
    narrowFiniteConductorRayPrimeClass_eq_one_iff_ideleClassNormFrobeniusClass_eq_one
      (K := K) (L := L) hcard v,
    ideleClassNormFrobeniusClass_eq_one_iff_narrowFiniteConductorPrimeIdeal_mem_idealArtinKernel
      (K := K) (L := L) v hv]

/-- Complete splitting at a finite place forces the corresponding
actual norm-quotient Frobenius class to be trivial. -/
theorem
    finitePlaceSplitsCompletely_imp_ideleClassNormFrobeniusClass_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    ideleClassNormFrobeniusClass
        (K := K) (L := L) v = 1 := by
  apply (QuotientGroup.eq_one_iff _).2
  change
    IdeleGroup.finitePlaceIdeleClass v
        (FiniteIdeleGroup.chosenLocalOrderSection v 1) ∈
      (_root_.ideleClassNorm K L).range
  apply
    finitePlaceIdeleClass_range_le_ideleClassNorm_range_of_splitsCompletely
      (K := K) (L := L) v hsplit
  exact
    ⟨FiniteIdeleGroup.chosenLocalOrderSection v 1, rfl⟩

/-- Complete splitting at a finite place makes its ideal Frobenius class at
the exact narrow finite norm conductor trivial. -/
theorem
    finitePlaceSplitsCompletely_imp_narrowFiniteConductorIdealFrobeniusClass_eq_one
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    IdealClassFieldTheory.idealFrobeniusClass
        (RayClass.Modulus.narrowOfFinite
          (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
        ((_root_.ideleClassNorm K L).range)
        (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
          (K := K) (L := L))
        v
        (not_mem_ideleClassNorm_narrowFiniteConductor_support_of_splitsCompletely
          (K := K) (L := L) v hsplit) =
      1 := by
  rw [
    narrowFiniteConductorIdealFrobeniusClass_eq_ideleClassNormFrobeniusClass,
    finitePlaceSplitsCompletely_imp_ideleClassNormFrobeniusClass_eq_one
      (K := K) (L := L) v hsplit]

/-- A finite prime which splits completely belongs to the ideal Artin kernel
at the exact narrow finite norm conductor. -/
theorem
    finitePlaceSplitsCompletely_imp_narrowFiniteConductorPrimeIdeal_mem_idealArtinKernel
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    RayClass.primeToModulusIdeal
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
          v
          (not_mem_ideleClassNorm_narrowFiniteConductor_support_of_splitsCompletely
            (K := K) (L := L) v hsplit) ∈
        IdealClassFieldTheory.idealArtinKernel
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
          ((_root_.ideleClassNorm K L).range)
          (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
            (K := K) (L := L)) := by
  apply
    (ideleClassNormFrobeniusClass_eq_one_iff_narrowFiniteConductorPrimeIdeal_mem_idealArtinKernel
      (K := K) (L := L) v
      (not_mem_ideleClassNorm_narrowFiniteConductor_support_of_splitsCompletely
        (K := K) (L := L) v hsplit)).1
  exact
    finitePlaceSplitsCompletely_imp_ideleClassNormFrobeniusClass_eq_one
      (K := K) (L := L) v hsplit

section Cyclic

variable [IsCyclic (L ≃ₐ[K] L)]

/-- For a finite cyclic extension, the order of every actual
norm-quotient Frobenius class divides the extension degree. -/
theorem orderOf_ideleClassNormFrobeniusClass_dvd_extensionDegree
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf
        (ideleClassNormFrobeniusClass
          (K := K) (L := L) v) ∣
      Module.finrank K L := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      orderOf_dvd_natCard
        (ideleClassNormFrobeniusClass
          (K := K) (L := L) v)

/-- For a finite cyclic extension, the order of every ideal Frobenius class
outside the exact narrow finite norm conductor divides the extension degree. -/
theorem
    orderOf_narrowFiniteConductorIdealFrobeniusClass_dvd_extensionDegree
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L)).support) :
    orderOf
        (IdealClassFieldTheory.idealFrobeniusClass
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
          ((_root_.ideleClassNorm K L).range)
          (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
            (K := K) (L := L))
          v hv) ∣
      Module.finrank K L := by
  rw [
    narrowFiniteConductorIdealFrobeniusClass_eq_ideleClassNormFrobeniusClass]
  exact
    orderOf_ideleClassNormFrobeniusClass_dvd_extensionDegree
      (K := K) (L := L) v

/-- For a finite cyclic extension, the order of the prime ideal class modulo
the ideal Artin kernel at the exact narrow finite conductor divides the
extension degree. -/
theorem
    orderOf_narrowFiniteConductorPrimeIdealArtinClass_dvd_extensionDegree
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L)).support) :
    orderOf
        (QuotientGroup.mk'
          (IdealClassFieldTheory.idealArtinKernel
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
            ((_root_.ideleClassNorm K L).range)
            (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
              (K := K) (L := L)))
          (RayClass.primeToModulusIdeal
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
            v hv)) ∣
      Module.finrank K L := by
  rw [←
    orderOf_ideleClassNormFrobeniusClass_eq_orderOf_idealArtinPrimeClass
      (K := K) (L := L) v hv]
  exact
    orderOf_ideleClassNormFrobeniusClass_dvd_extensionDegree
      (K := K) (L := L) v

/-- At maximal cyclic ray-class cardinality, triviality of the exact narrow
finite conductor ray prime class is equivalent to membership of the prime
ideal in the ideal Artin kernel. -/
theorem
    narrowFiniteConductorRayPrimeClass_eq_one_iff_narrowFiniteConductorPrimeIdeal_mem_idealArtinKernel_of_card_eq_extensionDegree
    (hcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L)
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉
        (ideleClassNormNarrowFiniteConductor (K := K) (L := L)).support) :
    narrowFiniteConductorRayPrimeClass
          (K := K) (L := L) v =
        1 ↔
      RayClass.primeToModulusIdeal
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
          v hv ∈
        IdealClassFieldTheory.idealArtinKernel
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))
          ((_root_.ideleClassNorm K L).range)
          (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
            (K := K) (L := L)) := by
  have hNormCard :
      Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) =
        Module.finrank K L := by
    rw [← Subgroup.index_eq_card]
    exact
      ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L
  exact
    narrowFiniteConductorRayPrimeClass_eq_one_iff_narrowFiniteConductorPrimeIdeal_mem_idealArtinKernel
      (K := K) (L := L)
      (hcard.trans hNormCard.symm) v hv

/-- If a cyclic extension reaches the full ray class number at its exact
narrow finite conductor, complete splitting forces the corresponding ray
prime class to be trivial. -/
theorem
    finitePlaceSplitsCompletely_imp_narrowFiniteConductorRayPrimeClass_eq_one_of_card_eq_extensionDegree
    (hcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    narrowFiniteConductorRayPrimeClass
        (K := K) (L := L) v = 1 := by
  have hfInjective :
      Function.Injective
        (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient
          (K := K) (L := L)) :=
    (narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_injective_iff_card_eq_extensionDegree
      (K := K) (L := L)).2 hcard
  apply hfInjective
  rw [
    narrowFiniteConductorRayClassGroupToIdeleClassNormQuotient_rayPrimeClass,
    finitePlaceSplitsCompletely_imp_ideleClassNormFrobeniusClass_eq_one
      (K := K) (L := L) v hsplit,
    map_one]

end Cyclic

/-- Under the maximal narrow-finite-conductor ray-class cardinality
condition, the order of every corresponding ray prime class divides the
extension degree. -/
theorem
    orderOf_narrowFiniteConductorRayPrimeClass_dvd_extensionDegree_of_card_eq
    (hcard :
      Nat.card
          (RayClass.RayClassGroup
            (RayClass.Modulus.narrowOfFinite
              (ideleClassNormNarrowFiniteConductor (K := K) (L := L)))) =
        Module.finrank K L)
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf
        (narrowFiniteConductorRayPrimeClass
          (K := K) (L := L) v) ∣
      Module.finrank K L := by
  simpa only [hcard] using
    orderOf_dvd_natCard
      (narrowFiniteConductorRayPrimeClass
        (K := K) (L := L) v)

end GlobalClassFields
end GlobalClassFieldTheory

end

end
