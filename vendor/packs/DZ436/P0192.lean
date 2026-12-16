-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0152
public import DZ436.P0153
public import DZ436.P0145
public import DZ436.P0181
public import DZ436.P0151
public import DZ436.P0146
public import DZ436.P0173
public import DZ436.P0186
public import DZ436.P0150
public import Mathlib.NumberTheory.NumberField.Basic
public import DZ436.P0061
public import DZ436.P0130
public import DZ436.P0171

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertNormCharacterization
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Hilbert norm subgroups and unramified extensions

For a finite Galois extension with no ramified finite prime, the actual
idele-class narrow finite conductor is zero.  Consequently its norm subgroup
contains the big-Hilbert norm subgroup.  This is the norm-subgroup form
of the maximality of the big Hilbert class field.

The inclusion yields a canonical surjection from the narrow class group
onto the actual norm quotient, together with the exact kernel
factorization and the resulting divisibility of orders.
-/

open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Keep norm-range quotient normality out of exported declaration types. -/
local instance
    hilbertNormCharacterization_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- If no finite prime of the base ramifies in the extension, then the
narrow finite conductor of the actual idele-class norm subgroup is zero. -/
theorem ideleClassNorm_narrowFiniteConductor_eq_zero_of_no_ramifiedFinitePlaces
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    ideleClassNormNarrowFiniteConductor (K := K) (L := L) = 0 := by
  ext v
  rw [Finsupp.zero_apply]
  apply Finsupp.notMem_support_iff.mp
  intro hv
  have hramified :=
    ideleClassNorm_narrowFiniteConductor_support_subset_ramifiedBaseFinitePlaces
      (K := K) (L := L) hv
  rw [hunramified] at hramified
  simp at hramified

/-- The norm subgroup of every finite Galois extension unramified at all
finite primes contains the big-Hilbert norm subgroup. -/
theorem
    bigHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_no_ramifiedFinitePlaces
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    bigHilbertClassFieldNormSubgroup (K := K) ≤
      (_root_.ideleClassNorm K L).range := by
  apply
    (bigHilbertClassFieldNormSubgroup_le_iff_narrowFiniteConductor_eq_zero
      (ideleClassNormConductorialSubgroup (K := K) (L := L))).2
  exact
    ideleClassNorm_narrowFiniteConductor_eq_zero_of_no_ramifiedFinitePlaces
      (K := K) (L := L) hunramified

/-- The canonical transition from the big-Hilbert reciprocity quotient
to the actual norm quotient of an everywhere finite-unramified
extension. -/
def bigHilbertClassFieldQuotientToIdeleClassNormQuotient
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    (IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K)) →*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  QuotientGroup.map
    (bigHilbertClassFieldNormSubgroup (K := K))
    ((_root_.ideleClassNorm K L).range)
    (MonoidHom.id _)
    (fun _ hx =>
      bigHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_no_ramifiedFinitePlaces
        (K := K) (L := L) hunramified hx)

/-- The big-Hilbert quotient transition sends an idele class to the
same class modulo the actual norm subgroup. -/
@[simp]
theorem bigHilbertClassFieldQuotientToIdeleClassNormQuotient_mk
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (x : IdeleClassGroup K) :
    bigHilbertClassFieldQuotientToIdeleClassNormQuotient
        (K := K) (L := L) hunramified
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)) x) =
      QuotientGroup.mk'
        ((_root_.ideleClassNorm K L).range) x :=
  rfl

/-- The transition from the big-Hilbert quotient to an everywhere
finite-unramified actual norm quotient is surjective. -/
theorem
    bigHilbertClassFieldQuotientToIdeleClassNormQuotient_surjective
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Function.Surjective
      (bigHilbertClassFieldQuotientToIdeleClassNormQuotient
        (K := K) (L := L) hunramified) := by
  intro q
  obtain ⟨x, rfl⟩ :=
    QuotientGroup.mk'_surjective
      ((_root_.ideleClassNorm K L).range) q
  exact
    ⟨QuotientGroup.mk'
        (bigHilbertClassFieldNormSubgroup (K := K)) x,
      rfl⟩

/-- The kernel of the big-Hilbert quotient transition is the image of
the actual norm subgroup modulo the big-Hilbert norm subgroup. -/
theorem
    bigHilbertClassFieldQuotientToIdeleClassNormQuotient_ker
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    MonoidHom.ker
        (bigHilbertClassFieldQuotientToIdeleClassNormQuotient
          (K := K) (L := L) hunramified) =
      Subgroup.map
        (QuotientGroup.mk'
          (bigHilbertClassFieldNormSubgroup (K := K)))
        ((_root_.ideleClassNorm K L).range) := by
  unfold bigHilbertClassFieldQuotientToIdeleClassNormQuotient
  exact
    (QuotientGroup.ker_map
      (N := bigHilbertClassFieldNormSubgroup (K := K))
      ((_root_.ideleClassNorm K L).range)
      (MonoidHom.id (IdeleClassGroup K))
      (fun _ hx =>
        bigHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_no_ramifiedFinitePlaces
          (K := K) (L := L) hunramified hx)).trans
      (congrArg
        (Subgroup.map
          (QuotientGroup.mk' (bigHilbertClassFieldNormSubgroup (K := K))))
        (Subgroup.comap_id ((_root_.ideleClassNorm K L).range)))

/-- For an everywhere finite-unramified extension, quotienting the
big-Hilbert reciprocity quotient by the image of its actual norm
subgroup recovers the actual norm quotient. -/
def bigHilbertNormImageQuotientEquivIdeleClassNormQuotient
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    ((IdeleClassGroup K ⧸
          bigHilbertClassFieldNormSubgroup (K := K)) ⧸
        Subgroup.map
          (QuotientGroup.mk'
            (bigHilbertClassFieldNormSubgroup (K := K)))
          ((_root_.ideleClassNorm K L).range)) ≃*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  (QuotientGroup.quotientMulEquivOfEq
      (bigHilbertClassFieldQuotientToIdeleClassNormQuotient_ker
        (K := K) (L := L) hunramified).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (bigHilbertClassFieldQuotientToIdeleClassNormQuotient
        (K := K) (L := L) hunramified)
      (bigHilbertClassFieldQuotientToIdeleClassNormQuotient_surjective
        (K := K) (L := L) hunramified))

/-- The narrow class group maps canonically onto the actual norm
quotient of every everywhere finite-unramified extension. -/
def narrowClassGroupToIdeleClassNormQuotient
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    RayClass.NarrowClassGroup K →*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  (bigHilbertClassFieldQuotientToIdeleClassNormQuotient
      (K := K) (L := L) hunramified).comp
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm.toMonoidHom

/-- The canonical map from the narrow class group to an everywhere
finite-unramified actual norm quotient is surjective. -/
theorem narrowClassGroupToIdeleClassNormQuotient_surjective
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Function.Surjective
      (narrowClassGroupToIdeleClassNormQuotient
        (K := K) (L := L) hunramified) :=
  (bigHilbertClassFieldQuotientToIdeleClassNormQuotient_surjective
      (K := K) (L := L) hunramified).comp
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm.surjective

/-- The actual norm quotient of an everywhere finite-unramified
extension has order dividing the narrow class number. -/
theorem
    ideleClassNormQuotient_card_dvd_narrowClassGroup_card_of_no_ramifiedFinitePlaces
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ∣
      Nat.card (RayClass.NarrowClassGroup K) := by
  calc
    Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ∣
        Nat.card
          (IdeleClassGroup K ⧸
            bigHilbertClassFieldNormSubgroup (K := K)) := by
      simpa only [Subgroup.index_eq_card] using
        Subgroup.index_dvd_of_le
          (bigHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_no_ramifiedFinitePlaces
            (K := K) (L := L) hunramified)
    _ = Nat.card (RayClass.NarrowClassGroup K) :=
      Nat.card_congr
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toEquiv

/-- The narrow class number factors as the kernel order of the canonical
map times the order of an everywhere finite-unramified actual norm
quotient. -/
theorem
    narrowClassGroup_card_eq_unramifiedNormKernel_card_mul_normQuotient_card
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Nat.card (RayClass.NarrowClassGroup K) =
      Nat.card
          (MonoidHom.ker
            (narrowClassGroupToIdeleClassNormQuotient
              (K := K) (L := L) hunramified)) *
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) := by
  let f :=
    narrowClassGroupToIdeleClassNormQuotient
      (K := K) (L := L) hunramified
  have hf : Function.Surjective f :=
    narrowClassGroupToIdeleClassNormQuotient_surjective
      (K := K) (L := L) hunramified
  calc
    Nat.card (RayClass.NarrowClassGroup K) =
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

/-- The degree of every finite cyclic extension unramified at all
finite places divides the order of the narrow class group. -/
theorem
    cyclicExtensionDegree_dvd_narrowClassGroup_card_of_no_ramifiedFinitePlaces
    [IsCyclic (L ≃ₐ[K] L)]
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Module.finrank K L ∣
      Nat.card (RayClass.NarrowClassGroup K) := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      ideleClassNormQuotient_card_dvd_narrowClassGroup_card_of_no_ramifiedFinitePlaces
        (K := K) (L := L) hunramified

/-- For a finite cyclic extension unramified at all finite places, the
narrow class number is the kernel order of the canonical reciprocity
map times the extension degree. -/
theorem
    narrowClassGroup_card_eq_unramifiedCyclicNormKernel_card_mul_extensionDegree
    [IsCyclic (L ≃ₐ[K] L)]
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Nat.card (RayClass.NarrowClassGroup K) =
      Nat.card
          (MonoidHom.ker
            (narrowClassGroupToIdeleClassNormQuotient
              (K := K) (L := L) hunramified)) *
        Module.finrank K L := by
  simpa only [
    ← Subgroup.index_eq_card,
    ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic K L] using
      narrowClassGroup_card_eq_unramifiedNormKernel_card_mul_normQuotient_card
        (K := K) (L := L) hunramified

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldMaximality
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Maximality criteria for Hilbert class fields

An unramified cyclic extension reaches the big or small Hilbert norm
subgroup exactly when its degree reaches the corresponding narrow or
ordinary class number.  Thus a maximal-degree unramified cyclic
extension has the canonical Hilbert reciprocity quotient.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

theorem hilbertClassFieldMaximalityIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] hilbertClassFieldMaximalityIdeleClassGroupIsMulCommutative

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]

 instance narrowClassGroup_finite :
    Finite (RayClass.NarrowClassGroup K) :=
  Finite.of_equiv
    (RayClass.RayClassGroup
      (RayClass.Modulus.narrowOfFinite
        (0 : RayClass.FiniteModulus K)))
    (RayClass.rayClassGroupNarrowZeroEquivNarrowClassGroup
      (K := K)).toEquiv

 instance bigHilbertNormQuotient_finite :
    Finite
      (IdeleClassGroup K ⧸
        bigHilbertClassFieldNormSubgroup (K := K)) :=
  Finite.of_equiv
    (RayClass.NarrowClassGroup K)
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm.toEquiv

 instance bigHilbertNormSubgroup_finiteIndex :
    (bigHilbertClassFieldNormSubgroup
      (K := K)).FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient

/-- A cyclic extension unramified at all finite places has the big
Hilbert norm subgroup exactly when its degree is the order of the
narrow class group. -/
theorem
    ideleClassNorm_range_eq_bigHilbertClassFieldNormSubgroup_iff_finrank_eq_narrowClassGroup_card
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    (_root_.ideleClassNorm K L).range =
        bigHilbertClassFieldNormSubgroup (K := K) ↔
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K) := by
  constructor
  · intro hnorm
    calc
      Module.finrank K L =
          ((_root_.ideleClassNorm K L).range).index :=
        (ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic
          K L).symm
      _ =
          (bigHilbertClassFieldNormSubgroup
            (K := K)).index := by
        rw [hnorm]
      _ =
          Nat.card
            (IdeleClassGroup K ⧸
              bigHilbertClassFieldNormSubgroup
                (K := K)) :=
        Subgroup.index_eq_card
          (bigHilbertClassFieldNormSubgroup (K := K))
      _ = Nat.card (RayClass.NarrowClassGroup K) :=
        Nat.card_congr
          (bigHilbertClassFieldQuotientEquivNarrowClassGroup
            (K := K)).toEquiv
  · intro hdegree
    have hcard :
        Nat.card
          (IdeleClassGroup K ⧸
            bigHilbertClassFieldNormSubgroup
              (K := K)) =
          Nat.card
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range) := by
      calc
        Nat.card
            (IdeleClassGroup K ⧸
              bigHilbertClassFieldNormSubgroup
                (K := K)) =
          Nat.card (RayClass.NarrowClassGroup K) :=
          Nat.card_congr
            (bigHilbertClassFieldQuotientEquivNarrowClassGroup
              (K := K)).toEquiv
        _ = Module.finrank K L := hdegree.symm
        _ =
            ((_root_.ideleClassNorm K L).range).index :=
          (ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic
            K L).symm
        _ =
            Nat.card
              (IdeleClassGroup K ⧸
                (_root_.ideleClassNorm K L).range) :=
          Subgroup.index_eq_card
            ((_root_.ideleClassNorm K L).range)
    refine
      (eq_of_le_of_not_lt
        (bigHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_no_ramifiedFinitePlaces
          (K := K) (L := L) hunramified)
        ?_).symm
    intro hlt
    have hstrict := Subgroup.index_strictAnti hlt
    rw [Subgroup.index_eq_card
      ((_root_.ideleClassNorm K L).range)] at hstrict
    rw [Subgroup.index_eq_card
      (bigHilbertClassFieldNormSubgroup (K := K))] at hstrict
    rw [hcard] at hstrict
    exact (lt_irrefl _ hstrict)

/-- The canonical narrow-class reciprocity map for a finite-unramified
cyclic extension is injective exactly at maximal possible degree. -/
theorem
    narrowClassGroupToIdeleClassNormQuotient_injective_iff_finrank_eq_narrowClassGroup_card
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Function.Injective
        (narrowClassGroupToIdeleClassNormQuotient
          (K := K) (L := L) hunramified) ↔
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K) := by
  let f :=
    narrowClassGroupToIdeleClassNormQuotient
      (K := K) (L := L) hunramified
  have hfSurjective : Function.Surjective f :=
    narrowClassGroupToIdeleClassNormQuotient_surjective
      (K := K) (L := L) hunramified
  have hNormCard :
      Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) =
        Module.finrank K L := by
    rw [← Subgroup.index_eq_card]
    exact
      ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic
        K L
  constructor
  · intro hfInjective
    have hcard :
        Nat.card (RayClass.NarrowClassGroup K) =
          Nat.card
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range) :=
      Nat.card_congr
        (Equiv.ofBijective f
          ⟨hfInjective, hfSurjective⟩)
    exact hNormCard.symm.trans hcard.symm
  · intro hdegree
    have hcard :
        Nat.card (RayClass.NarrowClassGroup K) =
          Nat.card
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range) := by
      rw [hNormCard]
      exact hdegree.symm
    exact
      (hfSurjective.bijective_of_nat_card_le
        hcard.le).1

/-- At maximal narrow-class degree, the actual norm quotient of an
unramified cyclic extension is canonically the narrow class group. -/
def maximalFiniteUnramifiedCyclicNormQuotientEquivNarrowClassGroup
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K)) :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃*
      RayClass.NarrowClassGroup K :=
  (QuotientGroup.quotientMulEquivOfEq
      ((ideleClassNorm_range_eq_bigHilbertClassFieldNormSubgroup_iff_finrank_eq_narrowClassGroup_card
        (K := K) (L := L) hunramified).2 hdegree)).trans
    (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K))

/-- A cyclic extension unramified at every finite and infinite place
has the small Hilbert norm subgroup exactly when its degree is the
ordinary class number. -/
theorem
    ideleClassNorm_range_eq_smallHilbertClassFieldNormSubgroup_iff_finrank_eq_classNumber
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    (_root_.ideleClassNorm K L).range =
        smallHilbertClassFieldNormSubgroup (K := K) ↔
      Module.finrank K L =
        NumberField.classNumber K := by
  constructor
  · intro hnorm
    calc
      Module.finrank K L =
          ((_root_.ideleClassNorm K L).range).index :=
        (ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic
          K L).symm
      _ =
          (smallHilbertClassFieldNormSubgroup
            (K := K)).index := by
        rw [hnorm]
      _ =
          Nat.card
            (IdeleClassGroup K ⧸
              smallHilbertClassFieldNormSubgroup
                (K := K)) :=
        Subgroup.index_eq_card
          (smallHilbertClassFieldNormSubgroup (K := K))
      _ = NumberField.classNumber K :=
        smallHilbertClassFieldQuotient_card_eq_classNumber
          (K := K)
  · intro hdegree
    have hcard :
        Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup
              (K := K)) =
          Nat.card
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range) := by
      calc
        Nat.card
            (IdeleClassGroup K ⧸
              smallHilbertClassFieldNormSubgroup
                (K := K)) =
          NumberField.classNumber K :=
          smallHilbertClassFieldQuotient_card_eq_classNumber
            (K := K)
        _ = Module.finrank K L := hdegree.symm
        _ =
            ((_root_.ideleClassNorm K L).range).index :=
          (ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic
            K L).symm
        _ =
            Nat.card
              (IdeleClassGroup K ⧸
                (_root_.ideleClassNorm K L).range) :=
          Subgroup.index_eq_card
            ((_root_.ideleClassNorm K L).range)
    refine
      (eq_of_le_of_not_lt
        (smallHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_everywhereUnramified
          (K := K) (L := L) hunramifiedFinite)
        ?_).symm
    intro hlt
    have hstrict := Subgroup.index_strictAnti hlt
    rw [Subgroup.index_eq_card
      ((_root_.ideleClassNorm K L).range)] at hstrict
    rw [Subgroup.index_eq_card
      (smallHilbertClassFieldNormSubgroup (K := K))] at hstrict
    rw [hcard] at hstrict
    exact (lt_irrefl _ hstrict)

/-- The canonical ordinary class-group reciprocity map for an
everywhere-unramified cyclic extension is injective exactly at maximal
possible degree. -/
theorem
    classGroupToIdeleClassNormQuotient_injective_iff_finrank_eq_classNumber
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅) :
    Function.Injective
        (classGroupToIdeleClassNormQuotient
          (K := K) (L := L) hunramifiedFinite) ↔
      Module.finrank K L =
        NumberField.classNumber K := by
  let f :=
    classGroupToIdeleClassNormQuotient
      (K := K) (L := L) hunramifiedFinite
  have hfSurjective : Function.Surjective f :=
    classGroupToIdeleClassNormQuotient_surjective
      (K := K) (L := L) hunramifiedFinite
  have hClassCard :
      Nat.card (ClassGroup (𝓞 K)) =
        NumberField.classNumber K := by
    rw [NumberField.classNumber,
      ← Nat.card_eq_fintype_card]
  have hNormCard :
      Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) =
        Module.finrank K L := by
    rw [← Subgroup.index_eq_card]
    exact
      ClassFieldAxiom.ideleClassNorm_index_eq_finrank_cyclic
        K L
  constructor
  · intro hfInjective
    have hcard :
        Nat.card (ClassGroup (𝓞 K)) =
          Nat.card
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range) :=
      Nat.card_congr
        (Equiv.ofBijective f
          ⟨hfInjective, hfSurjective⟩)
    calc
      Module.finrank K L =
          Nat.card
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range) :=
        hNormCard.symm
      _ = Nat.card (ClassGroup (𝓞 K)) :=
        hcard.symm
      _ = NumberField.classNumber K :=
        hClassCard
  · intro hdegree
    have hcard :
        Nat.card (ClassGroup (𝓞 K)) =
          Nat.card
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range) := by
      rw [hClassCard, hNormCard]
      exact hdegree.symm
    exact
      (hfSurjective.bijective_of_nat_card_le
        hcard.le).1

/-- At maximal ordinary-class degree, the actual norm quotient of an
everywhere-unramified cyclic extension is canonically the ordinary
ideal class group. -/
def maximalEverywhereUnramifiedCyclicNormQuotientEquivClassGroup
    [IsUnramifiedAtInfinitePlaces K L]
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K) :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃*
      ClassGroup (𝓞 K) :=
  (QuotientGroup.quotientMulEquivOfEq
      ((ideleClassNorm_range_eq_smallHilbertClassFieldNormSubgroup_iff_finrank_eq_classNumber
        (K := K) (L := L) hunramifiedFinite).2 hdegree)).trans
    (smallHilbertClassFieldQuotientEquivClassGroup
      (K := K))

/-- Any two finite-unramified cyclic extensions attaining the narrow
class number determine the same idèle-class norm subgroup.  This is
uniqueness of the big Hilbert class field at the norm-subgroup level. -/
theorem maximalFiniteUnramifiedCyclicNormRanges_eq
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    [IsCyclic (M ≃ₐ[K] M)]
    (hLunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hMunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := M) = ∅)
    (hLdegree :
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K))
    (hMdegree :
      Module.finrank K M =
        Nat.card (RayClass.NarrowClassGroup K)) :
    (_root_.ideleClassNorm K L).range =
      (_root_.ideleClassNorm K M).range := by
  calc
    (_root_.ideleClassNorm K L).range =
        bigHilbertClassFieldNormSubgroup (K := K) :=
      (ideleClassNorm_range_eq_bigHilbertClassFieldNormSubgroup_iff_finrank_eq_narrowClassGroup_card
        (K := K) (L := L) hLunramifiedFinite).2 hLdegree
    _ = (_root_.ideleClassNorm K M).range :=
      ((ideleClassNorm_range_eq_bigHilbertClassFieldNormSubgroup_iff_finrank_eq_narrowClassGroup_card
        (K := K) (L := M) hMunramifiedFinite).2 hMdegree).symm

/-- Any two everywhere-unramified cyclic extensions attaining the
ordinary class number determine the same idèle-class norm subgroup.
This is uniqueness of the small Hilbert class field at the
norm-subgroup level. -/
theorem maximalEverywhereUnramifiedCyclicNormRanges_eq
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    [IsCyclic (M ≃ₐ[K] M)]
    [IsUnramifiedAtInfinitePlaces K L]
    [IsUnramifiedAtInfinitePlaces K M]
    (hLunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hMunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := M) = ∅)
    (hLdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (hMdegree :
      Module.finrank K M =
        NumberField.classNumber K) :
    (_root_.ideleClassNorm K L).range =
      (_root_.ideleClassNorm K M).range := by
  calc
    (_root_.ideleClassNorm K L).range =
        smallHilbertClassFieldNormSubgroup (K := K) :=
      (ideleClassNorm_range_eq_smallHilbertClassFieldNormSubgroup_iff_finrank_eq_classNumber
        (K := K) (L := L) hLunramifiedFinite).2 hLdegree
    _ = (_root_.ideleClassNorm K M).range :=
      ((ideleClassNorm_range_eq_smallHilbertClassFieldNormSubgroup_iff_finrank_eq_classNumber
        (K := K) (L := M) hMunramifiedFinite).2 hMdegree).symm

omit [IsCyclic (L ≃ₐ[K] L)] in
/-- A finite-unramified cyclic extension whose degree is the narrow
class number has no proper nested finite-unramified cyclic
overextension over the same base field. -/
theorem
    maximalFiniteUnramifiedCyclicExtension_relativeDegree_eq_one
    {M : Type}
    [Field M] [NumberField M]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional L M] [FiniteDimensional K M]
    [IsGalois K M] [IsCyclic (M ≃ₐ[K] M)]
    (hLdegree :
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K))
    (hMunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := M) = ∅) :
    Module.finrank L M = 1 := by
  have hdiv :
      Module.finrank K M ∣
        Nat.card (RayClass.NarrowClassGroup K) :=
    cyclicExtensionDegree_dvd_narrowClassGroup_card_of_no_ramifiedFinitePlaces
      (K := K) (L := M) hMunramifiedFinite
  have hdiv' :
      Module.finrank K L * Module.finrank L M ∣
        Module.finrank K L := by
    rw [Module.finrank_mul_finrank K L M, hLdegree]
    exact hdiv
  obtain ⟨c, hc⟩ := hdiv'
  have hone :
      1 = Module.finrank L M * c := by
    apply
      Nat.mul_left_cancel
        (show 0 < Module.finrank K L from Module.finrank_pos)
    simpa only [mul_one, mul_assoc] using hc
  exact Nat.dvd_one.mp ⟨c, hone⟩

omit [IsCyclic (L ≃ₐ[K] L)] in
/-- An everywhere-unramified cyclic extension whose degree is the
ordinary class number has no proper nested everywhere-unramified cyclic
overextension over the same base field. -/
theorem
    maximalEverywhereUnramifiedCyclicExtension_relativeDegree_eq_one
    {M : Type}
    [Field M] [NumberField M]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional L M] [FiniteDimensional K M]
    [IsGalois K M] [IsCyclic (M ≃ₐ[K] M)]
    [IsUnramifiedAtInfinitePlaces K M]
    (hLdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (hMunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := M) = ∅) :
    Module.finrank L M = 1 := by
  have hdiv :
      Module.finrank K M ∣
        NumberField.classNumber K :=
    cyclicEverywhereUnramifiedExtensionDegree_dvd_classNumber
      (K := K) (L := M) hMunramifiedFinite
  have hdiv' :
      Module.finrank K L * Module.finrank L M ∣
        Module.finrank K L := by
    rw [Module.finrank_mul_finrank K L M, hLdegree]
    exact hdiv
  obtain ⟨c, hc⟩ := hdiv'
  have hone :
      1 = Module.finrank L M * c := by
    apply
      Nat.mul_left_cancel
        (show 0 < Module.finrank K L from Module.finrank_pos)
    simpa only [mul_one, mul_assoc] using hc
  exact Nat.dvd_one.mp ⟨c, hone⟩

omit [IsCyclic (L ≃ₐ[K] L)] in
/-- A proper cyclic overextension of a narrow-class-degree extension
must ramify at some finite place of the base field. -/
theorem
    properCyclicOverextension_of_maximalFiniteUnramifiedExtension_has_ramifiedFinitePlace
    {M : Type}
    [Field M] [NumberField M]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional L M] [FiniteDimensional K M]
    [IsGalois K M] [IsCyclic (M ≃ₐ[K] M)]
    (hLdegree :
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K))
    (hrelativeDegree :
      Module.finrank L M ≠ 1) :
    _root_.ramifiedBaseFinitePlaces
        (K := K) (L := M) ≠ ∅ := by
  intro hMunramifiedFinite
  exact
    hrelativeDegree
      (maximalFiniteUnramifiedCyclicExtension_relativeDegree_eq_one
        (K := K) (L := L) (M := M)
        hLdegree hMunramifiedFinite)

omit [IsCyclic (L ≃ₐ[K] L)] in
/-- A proper cyclic overextension which is unramified at every infinite
place and lies above an ordinary-class-degree extension must ramify at
some finite place of the base field. -/
theorem
    properCyclicOverextension_of_maximalEverywhereUnramifiedExtension_has_ramifiedFinitePlace
    {M : Type}
    [Field M] [NumberField M]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional L M] [FiniteDimensional K M]
    [IsGalois K M] [IsCyclic (M ≃ₐ[K] M)]
    [IsUnramifiedAtInfinitePlaces K M]
    (hLdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (hrelativeDegree :
      Module.finrank L M ≠ 1) :
    _root_.ramifiedBaseFinitePlaces
        (K := K) (L := M) ≠ ∅ := by
  intro hMunramifiedFinite
  exact
    hrelativeDegree
      (maximalEverywhereUnramifiedCyclicExtension_relativeDegree_eq_one
        (K := K) (L := L) (M := M)
        hLdegree hMunramifiedFinite)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldMaximalSubextension
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# The maximal finite-unramified abelian subextension

The selected big Hilbert class field is characterized here in actual
field order.  Its abstract norm subgroup in the rational absolute
idele-class formation is identified exactly with the intrinsic
big-Hilbert subgroup of its fixed-field base.  Every finite abelian
subextension whose actual fixed-field extension is unramified at all
finite places has a larger norm subgroup, hence lies below the selected
big Hilbert class field by the order-reversing finite classification.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation KummerTheory
open LocalClassFieldTheory NumberField Reciprocity

 structure BigHilbertTransportedAddSubgroupData
    {A B : Type} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) (H : AddSubgroup A) where
  subgroup : AddSubgroup B
  map_symm : subgroup.map e.symm.toAddMonoidHom = H
  mem_iff (x : B) : x ∈ subgroup ↔ e.symm x ∈ H

 def bigHilbertTransportedAddSubgroupData
    {A B : Type} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) (H : AddSubgroup A) :
    BigHilbertTransportedAddSubgroupData e H where
  subgroup := H.map e.toAddMonoidHom
  map_symm :=
    (AddSubgroup.map_symm_eq_iff_map_eq
      (K := H) (H := H.map e.toAddMonoidHom) (e := e)).2 rfl
  mem_iff := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩

private theorem bigHilbertAddSubgroup_eq_of_map_symm_eq
    {A B : Type} [AddGroup A] [AddGroup B]
    (e : A ≃+ B) (H J : AddSubgroup B)
    (h : H.map e.symm.toAddMonoidHom =
      J.map e.symm.toAddMonoidHom) :
    H = J := by
  exact AddSubgroup.map_injective e.symm.injective h

/-- The intrinsic big-Hilbert norm subgroup of an actual rational fixed
field, transported into the rational absolute idele-class formation. -/
noncomputable def bigHilbertNormSubgroupInRationalClassFormation
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    AddSubgroup
      (ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K.field) :=
  (bigHilbertClassFieldNormSubgroup
    (K := abstractFixedField
      ℚ (SeparableClosure ℚ) K.field)).toAddSubgroup.map
      (rationalAbstractFixedFieldIdeleClassEquivFixed
        K.field).toAddMonoidHom

 noncomputable def finiteAbstractBigHilbertIntrinsicNormSubgroup
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    AddSubgroup
      (Additive
        (IdeleClassGroup
          (abstractFixedField ℚ (SeparableClosure ℚ) K.field))) :=
  (bigHilbertClassFieldNormSubgroup
    (K := abstractFixedField ℚ (SeparableClosure ℚ) K.field)).toAddSubgroup

 noncomputable def finiteAbstractBigHilbertTransportData
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :
    BigHilbertTransportedAddSubgroupData
      (rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
      (finiteAbstractBigHilbertIntrinsicNormSubgroup K) :=
  bigHilbertTransportedAddSubgroupData
    (rationalAbstractFixedFieldIdeleClassEquivFixed K.field)
    (finiteAbstractBigHilbertIntrinsicNormSubgroup K)

private theorem bigHilbertNormSubgroupInRationalClassFormation_mem_iff
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (x : ambientFixedAddSubgroup rationalIdeleClassRepresentation K.field) :
    x ∈ bigHilbertNormSubgroupInRationalClassFormation K ↔
      (rationalAbstractFixedFieldIdeleClassEquivFixed K.field).symm x ∈
        finiteAbstractBigHilbertIntrinsicNormSubgroup K :=
  (finiteAbstractBigHilbertTransportData K).mem_iff x

/-- The fixed-field idele-class equivalence at the selected big-Hilbert
base, named once so later subgroup comparisons do not reconstruct it. -/
 noncomputable def bigHilbertClassFieldMaximalIdeleClassEquiv
    (K : Type) [Field K] [NumberField K] :
    Additive (IdeleClassGroup (bigHilbertClassFieldBase K)) ≃+
      ambientFixedAddSubgroup rationalIdeleClassRepresentation
        (bigHilbertClassFieldBaseSubgroup K) :=
  rationalAbstractFixedFieldIdeleClassEquivFixed
    (bigHilbertClassFieldBaseSubgroup K)

/-- The intrinsic ordinary norm subgroup at the selected base, with its
additive carrier fixed in the declaration type. -/
 noncomputable def bigHilbertClassFieldMaximalIntrinsicNormSubgroup
    (K : Type) [Field K] [NumberField K] :
    AddSubgroup (Additive (IdeleClassGroup (bigHilbertClassFieldBase K))) :=
  (bigHilbertClassFieldNormSubgroup
    (K := bigHilbertClassFieldBase K)).toAddSubgroup

/-- The selected abstract norm subgroup, with its ambient additive carrier
fixed once in the declaration type. -/
 noncomputable def bigHilbertClassFieldMaximalActualNormEndpoint
    (K : Type) [Field K] [NumberField K] :
    AddSubgroup
      (ambientFixedAddSubgroup rationalIdeleClassRepresentation
        (bigHilbertClassFieldBaseSubgroup K)) :=
  (bigHilbertClassFieldSubextension K).normSubgroup
    rationalIdeleClassRepresentation

 noncomputable def bigHilbertClassFieldMaximalTransportData
    (K : Type) [Field K] [NumberField K] :
    BigHilbertTransportedAddSubgroupData
      (bigHilbertClassFieldMaximalIdeleClassEquiv K)
      (bigHilbertClassFieldMaximalIntrinsicNormSubgroup K) :=
  bigHilbertTransportedAddSubgroupData
    (bigHilbertClassFieldMaximalIdeleClassEquiv K)
    (bigHilbertClassFieldMaximalIntrinsicNormSubgroup K)

/-- A short typed name for the transported intrinsic subgroup used below. -/
 noncomputable def bigHilbertClassFieldMaximalNormEndpoint
    (K : Type) [Field K] [NumberField K] :
    AddSubgroup
      (ambientFixedAddSubgroup rationalIdeleClassRepresentation
        (bigHilbertClassFieldBaseSubgroup K)) :=
  (bigHilbertClassFieldMaximalTransportData K).subgroup

private theorem bigHilbertClassFieldMaximalNormEndpoint_map_symm
    (K : Type) [Field K] [NumberField K] :
    (bigHilbertClassFieldMaximalNormEndpoint K).map
        (bigHilbertClassFieldMaximalIdeleClassEquiv K).symm.toAddMonoidHom =
      bigHilbertClassFieldMaximalIntrinsicNormSubgroup K :=
  (bigHilbertClassFieldMaximalTransportData K).map_symm

private theorem bigHilbertClassFieldMaximalNormEndpoint_mem_iff
    (K : Type) [Field K] [NumberField K]
    (x : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (bigHilbertClassFieldBaseSubgroup K)) :
    x ∈ bigHilbertClassFieldMaximalNormEndpoint K ↔
      (bigHilbertClassFieldMaximalIdeleClassEquiv K).symm x ∈
        bigHilbertClassFieldMaximalIntrinsicNormSubgroup K :=
  (bigHilbertClassFieldMaximalTransportData K).mem_iff x

private theorem bigHilbertClassFieldMaximalNormEndpoint_eq_public
    (K : Type) [Field K] [NumberField K] :
    bigHilbertClassFieldMaximalNormEndpoint K =
      bigHilbertNormSubgroupInRationalClassFormation
        (numberFieldTowerFiniteAbstractField K
          (bigHilbertClassFieldNormAmbient K)) := by
  rfl

/-- Mapping the selected abstract norm subgroup back to the ordinary
idele-class group gives the named intrinsic subgroup. -/
private theorem bigHilbertClassFieldMaximalNormSubgroup_map_symm
    (K : Type) [Field K] [NumberField K] :
    (bigHilbertClassFieldMaximalActualNormEndpoint K).map
      (bigHilbertClassFieldMaximalIdeleClassEquiv K).symm.toAddMonoidHom =
        bigHilbertClassFieldMaximalIntrinsicNormSubgroup K := by
  let L :=
    bigHilbertClassFieldSubextension K
  let F :=
    bigHilbertClassFieldBase K
  let e :=
    rationalAbstractFixedFieldIdeleClassEquivFixed
      (bigHilbertClassFieldBaseSubgroup K)
  let hLfinite : Finite
      ((bigHilbertClassFieldBaseSubgroup K).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (bigHilbertClassFieldBaseSubgroup K)
          L.field L.below) :=
    L.finite
  calc
    (L.normSubgroup rationalIdeleClassRepresentation).map
        e.symm.toAddMonoidHom =
      (_root_.ideleClassNorm
        F (bigHilbertClassField K)).range.toAddSubgroup := by
      change
        (finiteNormSubgroup rationalIdeleClassRepresentation
            (bigHilbertClassFieldBaseSubgroup K)
            L.field L.below).map
            e.symm.toAddMonoidHom =
          (_root_.ideleClassNorm
            F (bigHilbertClassField K)).range.toAddSubgroup
      simpa only [L, F, e, bigHilbertClassField,
        bigHilbertClassFieldBase,
        bigHilbertClassFieldMaximalIdeleClassEquiv] using
        (map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
          (bigHilbertClassFieldBaseSubgroup K)
          (bigHilbertClassFieldSubextension K).field
          (bigHilbertClassFieldSubextension K).below
          (bigHilbertClassFieldSubextension K).normal)
    _ = bigHilbertClassFieldMaximalIntrinsicNormSubgroup K := by
      exact
        congrArg Subgroup.toAddSubgroup
          (bigHilbertClassField_ideleClassNorm_range_eq_intrinsic
            (K := K))

/-- Membership in the selected abstract norm subgroup is detected after
applying the named inverse fixed-field equivalence. -/
private theorem bigHilbertClassFieldMaximalActualNormEndpoint_mem_iff
    (K : Type) [Field K] [NumberField K] :
    ∀ x : ambientFixedAddSubgroup rationalIdeleClassRepresentation
        (bigHilbertClassFieldBaseSubgroup K),
      x ∈ bigHilbertClassFieldMaximalActualNormEndpoint K ↔
        (bigHilbertClassFieldMaximalIdeleClassEquiv K).symm x ∈
          bigHilbertClassFieldMaximalIntrinsicNormSubgroup K := by
  intro x
  have hmem :=
    congrArg
      (fun S =>
        (bigHilbertClassFieldMaximalIdeleClassEquiv K).symm x ∈ S)
      (bigHilbertClassFieldMaximalNormSubgroup_map_symm K)
  constructor
  · intro hx
    exact hmem.mp ⟨x, hx, rfl⟩
  · intro hx
    obtain ⟨y, hy, hyx⟩ := hmem.mpr hx
    have hxy : y = x :=
      (bigHilbertClassFieldMaximalIdeleClassEquiv K).symm.injective hyx
    subst y
    exact hy

private theorem bigHilbertClassFieldMaximalNormSubgroup_eq_endpoint
    (K : Type) [Field K] [NumberField K] :
    bigHilbertClassFieldMaximalActualNormEndpoint K =
      bigHilbertClassFieldMaximalNormEndpoint K := by
  apply AddSubgroup.ext
  intro x
  exact
    (bigHilbertClassFieldMaximalActualNormEndpoint_mem_iff K x).trans
      (bigHilbertClassFieldMaximalNormEndpoint_mem_iff K x).symm

/-- The selected big Hilbert class-field subextension realizes exactly
the intrinsic big-Hilbert norm subgroup in the rational absolute class
formation. -/
@[simp]
theorem bigHilbertClassFieldSubextension_normSubgroup
    (K : Type) [Field K] [NumberField K] :
    (bigHilbertClassFieldSubextension K).normSubgroup
        rationalIdeleClassRepresentation =
      bigHilbertNormSubgroupInRationalClassFormation
        (numberFieldTowerFiniteAbstractField K
          (bigHilbertClassFieldNormAmbient K)) := by
  calc
    (bigHilbertClassFieldSubextension K).normSubgroup
        rationalIdeleClassRepresentation =
      bigHilbertClassFieldMaximalActualNormEndpoint K := by
        rfl
    _ =
      bigHilbertClassFieldMaximalNormEndpoint K :=
        bigHilbertClassFieldMaximalNormSubgroup_eq_endpoint K
    _ = bigHilbertNormSubgroupInRationalClassFormation
        (numberFieldTowerFiniteAbstractField K
          (bigHilbertClassFieldNormAmbient K)) :=
      bigHilbertClassFieldMaximalNormEndpoint_eq_public K

section GeneralFixedFieldContainment

variable
    (K₀ : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P₀ : FiniteAbelianSubextension K₀.field)

local instance maximalSubextensionBaseQuotientFinite :
    Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K₀.field (le_baseField K₀.field)) :=
  K₀.finite

local instance maximalSubextensionRelativeQuotientFinite :
    Finite
      (K₀.field.toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          K₀.field P₀.field P₀.below) :=
  P₀.finite

noncomputable local instance maximalSubextensionBaseFiniteDimensional :
    FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K₀.field) :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K₀.field K₀.finite

noncomputable local instance maximalSubextensionRelativeFiniteDimensional :
    FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ) K₀.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P₀.below) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    K₀.field P₀.field P₀.below K₀.finite P₀.finite

local instance maximalSubextensionRelativeScalarTower :
    IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K₀.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P₀.below) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable local instance maximalSubextensionTopFiniteDimensional :
    FiniteDimensional ℚ
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P₀.below) :=
  FiniteDimensional.trans ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) K₀.field)
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P₀.below)

noncomputable local instance maximalSubextensionBaseNumberField :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ) K₀.field) :=
  NumberField.of_module_finite ℚ
    (abstractFixedField ℚ (SeparableClosure ℚ) K₀.field)

noncomputable local instance maximalSubextensionTopNumberField :
    NumberField
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P₀.below) :=
  NumberField.of_module_finite ℚ
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P₀.below)

noncomputable local instance maximalSubextensionRelativeIsGalois :
    IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) K₀.field)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P₀.below) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    K₀.field P₀.field P₀.below P₀.normal

/-- The intrinsic big-Hilbert norm subgroup is contained in the norm
subgroup of the specified finite abelian subextension. -/
def bigHilbertNormSubgroupContainedInRationalClassFormation
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension K.field) : Prop :=
  bigHilbertNormSubgroupInRationalClassFormation K ≤
    P.normSubgroup rationalIdeleClassRepresentation

/-- The actual fixed-field extension represented by a finite abelian
subextension is unramified at every finite place. -/
def finiteAbelianSubextensionIsUnramifiedAtFinitePlaces
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension K.field) : Prop :=
  IsUnramifiedAtFinitePlaces
    (abstractFixedField ℚ (SeparableClosure ℚ) K.field)
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below)

/-- Finite-prime unramifiedness of an actual finite abelian fixed-field
extension forces its abstract norm subgroup to contain the intrinsic
big-Hilbert subgroup. -/
theorem
    bigHilbertNormSubgroupInRationalClassFormation_le_normSubgroup_of_unramifiedAtFinitePlaces
    (K : FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (P : FiniteAbelianSubextension K.field) :
    finiteAbelianSubextensionIsUnramifiedAtFinitePlaces K P →
      bigHilbertNormSubgroupContainedInRationalClassFormation K P := by
  classical
  intro hunramified
  unfold finiteAbelianSubextensionIsUnramifiedAtFinitePlaces at hunramified
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K.field
  let E :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  let e :=
    rationalAbstractFixedFieldIdeleClassEquivFixed K.field
  have hnormMap :
      (P.normSubgroup rationalIdeleClassRepresentation).map
          e.symm.toAddMonoidHom =
        (_root_.ideleClassNorm F E).range.toAddSubgroup := by
    change
      (finiteNormSubgroup rationalIdeleClassRepresentation
          K.field P.field P.below).map
          e.symm.toAddMonoidHom =
        (_root_.ideleClassNorm F E).range.toAddSubgroup
    exact
      map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
        K.field P.field P.below P.normal
  have hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := F) (L := E) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    rw [_root_.mem_ramifiedBaseFinitePlaces_iff] at hv
    obtain ⟨Q, _hQ, hQramified⟩ := hv
    exact hQramified (hunramified Q)
  have hordinary :
      bigHilbertClassFieldNormSubgroup (K := F) ≤
        (_root_.ideleClassNorm F E).range :=
    bigHilbertClassFieldNormSubgroup_le_ideleClassNorm_range_of_no_ramifiedFinitePlaces
      (K := F) (L := E) hunramifiedFinite
  unfold bigHilbertNormSubgroupContainedInRationalClassFormation
  intro x hx
  have hxIntrinsic :=
    (bigHilbertNormSubgroupInRationalClassFormation_mem_iff K x).mp hx
  have hmem :=
    congrArg (fun S => e.symm x ∈ S) hnormMap
  have hxMap := hmem.mpr (hordinary hxIntrinsic)
  obtain ⟨y, hy, hyx⟩ := hxMap
  have hxy : y = x := e.symm.injective hyx
  subst y
  exact hy

end GeneralFixedFieldContainment

/-- A finite abelian subextension of the selected rational fixed-field base
is unramified at every finite place. -/
def bigHilbertFiniteAbelianSubextensionIsUnramifiedAtFinitePlaces
    (K : Type) [Field K] [NumberField K]
    (P : FiniteAbelianSubextension
      (bigHilbertClassFieldBaseSubgroup K)) : Prop :=
  finiteAbelianSubextensionIsUnramifiedAtFinitePlaces
    (numberFieldTowerFiniteAbstractField K
      (bigHilbertClassFieldNormAmbient K)) P

section FixedFieldMaximalityInstances

variable
    (K : Type) [Field K] [NumberField K]
    (P : FiniteAbelianSubextension
      (bigHilbertClassFieldBaseSubgroup K))

local instance bigHilbertMaximalRelativeQuotientFinite :
    Finite
      ((bigHilbertClassFieldBaseSubgroup K).toSubgroup ⧸
        CyclicCohomology.extensionSubgroup
          (bigHilbertClassFieldBaseSubgroup K)
          P.field P.below) :=
  P.finite

noncomputable local instance bigHilbertMaximalRelativeFiniteDimensional :
    FiniteDimensional
      (bigHilbertClassFieldBase K)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ)
    (bigHilbertClassFieldBaseSubgroup K)
    P.field P.below inferInstance P.finite

local instance bigHilbertMaximalRelativeScalarTower :
    IsScalarTower ℚ
      (bigHilbertClassFieldBase K)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable local instance bigHilbertMaximalTopFiniteDimensional :
    FiniteDimensional ℚ
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) :=
  FiniteDimensional.trans ℚ
    (bigHilbertClassFieldBase K)
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below)

noncomputable local instance bigHilbertMaximalTopNumberField :
    NumberField
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) :=
  NumberField.of_module_finite ℚ
    (abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below)

noncomputable local instance bigHilbertMaximalRelativeIsGalois :
    IsGalois
      (bigHilbertClassFieldBase K)
      (abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) P.below) :=
  abstractRelativeFixedField_isGalois
    ℚ (SeparableClosure ℚ)
    (bigHilbertClassFieldBaseSubgroup K)
    P.field P.below P.normal

/-- Every finite abelian subextension of the same rational fixed-field
base which is unramified at all finite places is contained in the
selected big Hilbert class-field subextension. -/
theorem
    finiteUnramifiedAbelianSubextension_le_bigHilbertClassFieldSubextension
    (K : Type) [Field K] [NumberField K]
    (P : FiniteAbelianSubextension
      (bigHilbertClassFieldBaseSubgroup K)) :
    bigHilbertFiniteAbelianSubextensionIsUnramifiedAtFinitePlaces K P →
      P ≤ bigHilbertClassFieldSubextension K := by
  intro hunramified
  let KF :=
    numberFieldTowerFiniteAbstractField K
      (bigHilbertClassFieldNormAmbient K)
  apply
    (FiniteAbelianSubextension.le_iff_normSubgroup_le
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      KF P (bigHilbertClassFieldSubextension K)).2
  have hSelected :
      (bigHilbertClassFieldSubextension K).normSubgroup
          rationalIdeleClassRepresentation =
        bigHilbertNormSubgroupInRationalClassFormation KF :=
    bigHilbertClassFieldSubextension_normSubgroup K
  have hOther :
      bigHilbertNormSubgroupContainedInRationalClassFormation KF P :=
    bigHilbertNormSubgroupInRationalClassFormation_le_normSubgroup_of_unramifiedAtFinitePlaces
      KF P (by
        simpa only [KF,
          bigHilbertFiniteAbelianSubextensionIsUnramifiedAtFinitePlaces] using
          hunramified)
  unfold bigHilbertNormSubgroupContainedInRationalClassFormation at hOther
  calc
    (bigHilbertClassFieldSubextension K).normSubgroup
        rationalIdeleClassRepresentation =
      bigHilbertNormSubgroupInRationalClassFormation KF := hSelected
    _ ≤ P.normSubgroup rationalIdeleClassRepresentation := hOther

end FixedFieldMaximalityInstances

/-- The selected big Hilbert class field is genuinely finite-unramified,
and its finite abelian subextension is maximal among all actual
finite-unramified abelian subextensions of the same rational fixed-field
base. -/
theorem
    bigHilbertClassFieldSubextension_isFiniteUnramifiedAndMaximalAbelian
    (K : Type) [Field K] [NumberField K] :
    IsUnramifiedAtFinitePlaces K (bigHilbertClassField K) ∧
      ∀ P : FiniteAbelianSubextension
          (bigHilbertClassFieldBaseSubgroup K),
        bigHilbertFiniteAbelianSubextensionIsUnramifiedAtFinitePlaces K P →
          P ≤ bigHilbertClassFieldSubextension K := by
  constructor
  · exact bigHilbertClassField_isUnramifiedAtFinitePlaces K
  · intro P
    exact
      finiteUnramifiedAbelianSubextension_le_bigHilbertClassFieldSubextension
        K P

/-!
## Maximality over the original number field

The preceding order statement lives over the fixed-field copy of the
base used by the rational absolute class formation.  We now embed an
arbitrary actual finite abelian extension `E / K` compatibly with that
copy, apply the fixed-field maximality theorem there, and restrict its
ambient embedding to the selected big Hilbert class field.
-/

/-- The distinguished embedding of the original number field into the
rational separable closure underlying the selected big Hilbert class
field. -/
noncomputable def bigHilbertClassFieldBaseEmbedding
    (K : Type) [Field K] [NumberField K] :
    K →ₐ[ℚ] SeparableClosure ℚ :=
  numberFieldTowerLowerEmbedding K
    (bigHilbertClassFieldNormAmbient K)

/-- The canonical fixed-field equivalence has the distinguished base
embedding as its underlying map into the rational separable closure. -/
@[simp]
theorem bigHilbertClassFieldBaseEquiv_coe
    (K : Type) [Field K] [NumberField K]
    (x : K) :
    ((bigHilbertClassFieldBaseEquiv (K := K) x :
        bigHilbertClassFieldBase K) :
      SeparableClosure ℚ) =
      bigHilbertClassFieldBaseEmbedding K x := by
  rfl

/-- An actual finite extension of `K`, embedded into the rational
separable closure so that its restriction to `K` is exactly the base
embedding used by the selected big Hilbert class field. -/
noncomputable def bigHilbertClassFieldCompatibleEmbedding
    (K E : Type)
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E] :
    E →ₐ[ℚ] SeparableClosure ℚ :=
  Classical.choose
    (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ) (L := K) (E := E)
      (M := SeparableClosure ℚ)
      (bigHilbertClassFieldBaseEmbedding K))

/-- Compatibility of the chosen ambient embedding with the selected
copy of the original base field. -/
@[simp]
theorem bigHilbertClassFieldCompatibleEmbedding_restrictDomain
    (K E : Type)
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E] :
    (bigHilbertClassFieldCompatibleEmbedding K E).domRestrict K =
      bigHilbertClassFieldBaseEmbedding K :=
  Classical.choose_spec
    (IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ) (L := K) (E := E)
      (M := SeparableClosure ℚ)
      (bigHilbertClassFieldBaseEmbedding K))

/-- Evaluation on the original scalar map agrees with the distinguished
base embedding. -/
@[simp]
theorem bigHilbertClassFieldCompatibleEmbedding_algebraMap
    (K E : Type)
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    (x : K) :
    bigHilbertClassFieldCompatibleEmbedding K E
        (algebraMap K E x) =
      bigHilbertClassFieldBaseEmbedding K x := by
  have h :=
    DFunLike.congr_fun
      (bigHilbertClassFieldCompatibleEmbedding_restrictDomain K E) x
  exact h

/-- The fixing subgroup of the compatible embedded copy of `K` is the
base subgroup of the selected big Hilbert class field. -/
@[simp]
theorem bigHilbertClassFieldCompatibleEmbedding_baseSubgroup
    (K E : Type)
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E] :
    numberFieldEmbeddedBaseSubgroup K E
        (bigHilbertClassFieldCompatibleEmbedding K E) =
      bigHilbertClassFieldBaseSubgroup K := by
  change
    RamificationTheory.closedFixingSubgroup ℚ (SeparableClosure ℚ)
        ((bigHilbertClassFieldCompatibleEmbedding K E).domRestrict K).fieldRange =
      RamificationTheory.closedFixingSubgroup ℚ (SeparableClosure ℚ)
        (bigHilbertClassFieldBaseEmbedding K).fieldRange
  exact
    congrArg
      (fun i : K →ₐ[ℚ] SeparableClosure ℚ =>
        RamificationTheory.closedFixingSubgroup ℚ
          (SeparableClosure ℚ) i.fieldRange)
      (bigHilbertClassFieldCompatibleEmbedding_restrictDomain K E)

/-- The actual finite abelian extension `E / K`, represented inside the
same rational absolute Galois group as the selected big Hilbert class
field. -/
noncomputable def bigHilbertClassFieldEmbeddedAbelianSubextension
    (K E : Type)
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E] :
    FiniteAbelianSubextension
      (bigHilbertClassFieldBaseSubgroup K) :=
  numberFieldEmbeddedAbelianSubextension K E
    (bigHilbertClassFieldCompatibleEmbedding K E)
    (bigHilbertClassFieldBaseSubgroup K)
    (bigHilbertClassFieldCompatibleEmbedding_baseSubgroup K E)

/-- The top subgroup of the embedded abelian subextension is exactly
the fixing subgroup of the compatible embedded copy of `E`. -/
@[simp]
theorem bigHilbertClassFieldEmbeddedAbelianSubextension_field
    (K E : Type)
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E] :
    (bigHilbertClassFieldEmbeddedAbelianSubextension K E).field =
      numberFieldEmbeddedTopSubgroup K E
        (bigHilbertClassFieldCompatibleEmbedding K E) := by
  exact
    numberFieldEmbeddedAbelianSubextension_field K E
      (bigHilbertClassFieldCompatibleEmbedding K E)
      (bigHilbertClassFieldBaseSubgroup K)
      (bigHilbertClassFieldCompatibleEmbedding_baseSubgroup K E)

/-- Finite-prime unramifiedness is preserved when the top number field
is replaced by an equivalent `K`-algebra. -/
theorem finitePlaceUnramifiedness_congrTop
    {K L M : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Field M] [NumberField M]
    [Algebra K L] [Algebra K M]
    (e : L ≃ₐ[K] M)
    (h : IsUnramifiedAtFinitePlaces K L) :
    IsUnramifiedAtFinitePlaces K M := by
  let hAlgebra : Algebra L M :=
    e.toRingHom.toAlgebra
  let hScalarTower : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (e.commutes x).symm)
  let eLM : L ≃ₐ[L] M :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun _ => rfl)
  let eOLM : (𝓞 L) ≃ₐ[𝓞 L] (𝓞 M) :=
    NumberField.RingOfIntegers.mapAlgEquiv eLM
  let hFormallyUnramified :
      Algebra.FormallyUnramified (𝓞 L) (𝓞 M) :=
    Algebra.FormallyUnramified.of_equiv eOLM
  have hLM :
      IsUnramifiedAtFinitePlaces L M := by
    intro P
    infer_instance
  exact
    IsUnramifiedAtFinitePlaces.trans h hLM

/-- Any actual finite unramified abelian extension of `K` embeds over
`K` into the selected big Hilbert class field. -/
noncomputable def
    finiteUnramifiedAbelianExtensionEmbeddingIntoBigHilbertClassField
    (K E : Type)
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E]
    (hunramified : IsUnramifiedAtFinitePlaces K E) :
    E →ₐ[K] bigHilbertClassField K := by
  let j :=
    bigHilbertClassFieldCompatibleEmbedding K E
  let P :=
    bigHilbertClassFieldEmbeddedAbelianSubextension K E
  let F :=
    bigHilbertClassFieldBase K
  let A :=
    abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) P.below
  letI hBaseAlgebra : Algebra K A :=
    ((algebraMap F A).comp
      (algebraMap K F)).toAlgebra
  letI hBaseScalarTower : IsScalarTower K F A :=
    IsScalarTower.of_algebraMap_eq' rfl
  let eQ :=
    numberFieldEmbeddedAbstractTopFieldEquiv K E j
  have hPField :
      P.field = numberFieldEmbeddedTopSubgroup K E j := by
    simpa only [P, j] using
      (bigHilbertClassFieldEmbeddedAbelianSubextension_field K E)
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
  let eTopRing : E ≃+* A := by
    exact eQ.toRingEquiv.trans eRestrict
  let eTop : E ≃ₐ[K] A :=
    AlgEquiv.ofRingEquiv (f := eTopRing) (fun x => by
      apply Subtype.ext
      change
        j (algebraMap K E x) =
          ((bigHilbertClassFieldBaseEquiv (K := K) x :
              F) :
            SeparableClosure ℚ)
      rw [bigHilbertClassFieldCompatibleEmbedding_algebraMap,
        bigHilbertClassFieldBaseEquiv_coe])
  letI hAFiniteDimensional : FiniteDimensional K A :=
    FiniteDimensional.of_surjective eTop.toLinearMap eTop.surjective
  letI hANumberField : NumberField A :=
    NumberField.of_module_finite K A
  have hKA :
      IsUnramifiedAtFinitePlaces K A :=
    finitePlaceUnramifiedness_congrTop eTop hunramified
  have hFA :
      IsUnramifiedAtFinitePlaces F A :=
    IsUnramifiedAtFinitePlaces.top
      (k := K) (K := F) (F := A) hKA
  have hcontain :
      P ≤ bigHilbertClassFieldSubextension K :=
    finiteUnramifiedAbelianSubextension_le_bigHilbertClassFieldSubextension
      K P (by
        simpa only [bigHilbertFiniteAbelianSubextensionIsUnramifiedAtFinitePlaces,
          finiteAbelianSubextensionIsUnramifiedAtFinitePlaces, F, A] using hFA)
  let jH : E →+* bigHilbertClassField K :=
    j.toRingHom.codRestrict
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ)
        (bigHilbertClassFieldSubextension K).below).toSubring
      (fun x => by
        change
          j x ∈
            abstractFixedField ℚ (SeparableClosure ℚ)
              (bigHilbertClassFieldSubextension K).field
        have hxP :
            j x ∈
              abstractFixedField ℚ (SeparableClosure ℚ)
                P.field := by
          rw [bigHilbertClassFieldEmbeddedAbelianSubextension_field]
          change
            j x ∈
              IntermediateField.fixedField j.fieldRange.fixingSubgroup
          rw [InfiniteGalois.fixedField_fixingSubgroup]
          exact ⟨x, rfl⟩
        have hsubgroup :
            (bigHilbertClassFieldSubextension K).field.toSubgroup ≤
              P.field.toSubgroup :=
          hcontain
        exact
          (abstractFixedField_le
            ℚ (SeparableClosure ℚ) hsubgroup) hxP)
  exact
    { jH with
      commutes' := fun x => by
        apply Subtype.ext
        change
          j (algebraMap K E x) =
            ((bigHilbertClassFieldBaseEquiv (K := K) x :
                F) :
              SeparableClosure ℚ)
        rw [bigHilbertClassFieldCompatibleEmbedding_algebraMap,
          bigHilbertClassFieldBaseEquiv_coe] }

/-- Containment form of maximality: every finite unramified abelian
extension of `K` has a `K`-embedding into the selected big Hilbert
class field. -/
theorem
    finiteUnramifiedAbelianExtension_nonempty_algHom_bigHilbertClassField
    (K E : Type)
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E]
    (hunramified : IsUnramifiedAtFinitePlaces K E) :
    Nonempty (E →ₐ[K] bigHilbertClassField K) :=
  ⟨finiteUnramifiedAbelianExtensionEmbeddingIntoBigHilbertClassField
    K E hunramified⟩

/-- The selected big Hilbert class field is the actual maximal finite
unramified abelian extension of the original number field: it is finite,
abelian Galois and unramified at every finite prime, and it contains
every other finite unramified abelian extension over the same base. -/
theorem bigHilbertClassField_isMaximalUnramifiedAbelianExtension
    (K : Type) [Field K] [NumberField K] :
    FiniteDimensional K (bigHilbertClassField K) ∧
      IsAbelianGalois K (bigHilbertClassField K) ∧
      IsUnramifiedAtFinitePlaces K (bigHilbertClassField K) ∧
      ∀ (E : Type) [Field E] [NumberField E]
        [Algebra K E] [FiniteDimensional K E]
        [IsAbelianGalois K E],
        IsUnramifiedAtFinitePlaces K E →
          Nonempty (E →ₐ[K] bigHilbertClassField K) := by
  refine ⟨inferInstance, inferInstance,
    bigHilbertClassField_isUnramifiedAtFinitePlaces K, ?_⟩
  intro E _ _ _ _ _
  exact
    finiteUnramifiedAbelianExtension_nonempty_algHom_bigHilbertClassField
      K E

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldPrimeSplitting
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Prime splitting for a maximal everywhere-unramified cyclic norm quotient

Suppose a cyclic extension is unramified at every finite and infinite
place and its degree is the ordinary class number.  Its actual
idèle-class norm quotient is then the small-Hilbert reciprocity quotient.
This file transports prime Frobenius classes across that identification
and proves that trivial Frobenius is equivalent to principality of the
prime ideal.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain IdeleGroup

/-- The canonical idèle-class multiplication makes every subgroup normal. -/
theorem hilbertPrimeSplittingClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] hilbertPrimeSplittingClassGroupIsMulCommutative

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]
    [IsUnramifiedAtInfinitePlaces K L]

/-- The prime Frobenius class in the big-Hilbert reciprocity quotient. -/
def bigHilbertFrobeniusClass
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleClassGroup K ⧸
      bigHilbertClassFieldNormSubgroup (K := K) :=
  (bigHilbertClassFieldQuotientEquivNarrowClassGroup
      (K := K)).symm
    (QuotientGroup.mk'
      (RayClass.narrowDenominator (K := K))
      (finitePrimeIdele v))

private theorem mulEquiv_symm_apply_eq_one_iff
    {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (x : H) :
    e.symm x = 1 ↔ x = 1 := by
  constructor
  · intro hx
    apply e.symm.injective
    exact hx.trans (map_one e.symm).symm
  · intro hx
    calc
      e.symm x = e.symm 1 := congrArg e.symm hx
      _ = 1 := map_one e.symm

private theorem mulEquiv_apply_trans_symm
    {G H I : Type} [Group G] [Group H] [Group I]
    (e : G ≃* H) (f : H ≃* I) (x : I) :
    e ((e.trans f).symm x) = f.symm x :=
  e.apply_symm_apply (f.symm x)

private theorem quotientMulEquivOfEq_trans_apply_mk
    {G I : Type} [Group G] [Group I]
    (M N : Subgroup G) [M.Normal] [N.Normal]
    (h : M = N) (e : G ⧸ N ≃* I) (x : G) :
    ((QuotientGroup.quotientMulEquivOfEq h).trans e)
        (QuotientGroup.mk' M x) =
      e (QuotientGroup.mk' N x) := by
  exact
    congrArg e
      (QuotientGroup.quotientMulEquivOfEq_mk h x)

 def primeHasTotallyPositiveGenerator
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ x : Kˣ,
    IdeleGroup.principalIdele K x ∈
      RayClass.idelePrimeToModulusSubgroup
        (RayClass.Modulus.narrowOfFinite
          (0 : RayClass.FiniteModulus K)) ∧
    toPrincipalIdeal (𝓞 K) K x =
      FractionalIdealGroup.prime v

private theorem
    finitePrimeIdele_mem_narrowDenominator_imp_primeHasTotallyPositiveGenerator
    (v : HeightOneSpectrum (𝓞 K))
    (hv : finitePrimeIdele v ∈
      RayClass.narrowDenominator (K := K)) :
    primeHasTotallyPositiveGenerator v := by
  have hvSup :
      finitePrimeIdele v ∈
        (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)).ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K := by
    simpa only [RayClass.narrowDenominator] using hv
  obtain ⟨c, hc, p, hp, hcp⟩ := (Subgroup.mem_sup).1 hvSup
  obtain ⟨x, rfl⟩ := hp
  refine ⟨x, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hproduct :
          c.1 * (IdeleGroup.principalIdele K x).1 = 1 := by
        calc
          c.1 * (IdeleGroup.principalIdele K x).1 =
              (c * IdeleGroup.principalIdele K x).1 :=
            rfl
          _ = (finitePrimeIdele v).1 :=
            congrArg Prod.fst hcp
          _ = 1 := rfl
      have hinfinite :
          (IdeleGroup.principalIdele K x).1 = c.1⁻¹ :=
        eq_inv_of_mul_eq_one_right hproduct
      rw [hinfinite]
      change
        c.1⁻¹ ∈
          (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)).infiniteCongruenceSubgroup
      exact
        ((RayClass.Modulus.narrowOfFinite
          (0 : RayClass.FiniteModulus K)).infiniteCongruenceSubgroup).inv_mem
          hc.1
    · intro w hw
      exact ((Finsupp.mem_support_iff.mp hw) rfl).elim
  · have hcIdeal :
        IdeleGroup.fractionalIdeal c = 1 := by
      rw [← MonoidHom.mem_ker,
        IdeleGroup.fractionalIdeal_ker]
      exact
        RayClass.narrowIdeleCongruenceSubgroup_zero_le_integral hc
    calc
      toPrincipalIdeal (𝓞 K) K x =
          IdeleGroup.fractionalIdeal
            (IdeleGroup.principalIdele K x) :=
        (IdeleGroup.fractionalIdeal_principalIdele x).symm
      _ =
          IdeleGroup.fractionalIdeal c *
            IdeleGroup.fractionalIdeal
              (IdeleGroup.principalIdele K x) := by
        rw [hcIdeal, one_mul]
      _ =
          IdeleGroup.fractionalIdeal
            (c * IdeleGroup.principalIdele K x) := by
        rw [map_mul]
      _ = IdeleGroup.fractionalIdeal (finitePrimeIdele v) :=
        congrArg (IdeleGroup.fractionalIdeal (K := K)) hcp
      _ = FractionalIdealGroup.prime v :=
        fractionalIdeal_finitePrimeIdele v

private theorem
    primeHasTotallyPositiveGenerator_imp_finitePrimeIdele_mem_narrowDenominator
    (v : HeightOneSpectrum (𝓞 K))
    (hgenerator : primeHasTotallyPositiveGenerator v) :
    finitePrimeIdele v ∈
      RayClass.narrowDenominator (K := K) := by
  obtain ⟨x, hxPositive, hxIdeal⟩ := hgenerator
  let c : IdeleGroup K :=
    finitePrimeIdele v *
      (IdeleGroup.principalIdele K x)⁻¹
  have hcIdeal :
      IdeleGroup.fractionalIdeal c = 1 := by
    dsimp [c]
    rw [map_mul, map_inv,
      fractionalIdeal_finitePrimeIdele,
      IdeleGroup.fractionalIdeal_principalIdele,
      hxIdeal, mul_inv_cancel]
  have hcIntegral :
      c ∈ IdeleGroup.integralAtFinitePlaces (K := K) := by
    rw [← IdeleGroup.fractionalIdeal_ker,
      MonoidHom.mem_ker]
    exact hcIdeal
  have hcCongruence :
      c ∈
        RayClass.Modulus.ideleCongruenceSubgroup
          (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)) := by
    refine ⟨?_, ?_⟩
    · change
        (finitePrimeIdele v).1 *
            ((IdeleGroup.principalIdele K x).1)⁻¹ ∈
          (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)).infiniteCongruenceSubgroup
      change
        1 * ((IdeleGroup.principalIdele K x).1)⁻¹ ∈
          (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)).infiniteCongruenceSubgroup
      simpa only [one_mul] using
        ((RayClass.Modulus.narrowOfFinite
          (0 : RayClass.FiniteModulus K)).infiniteCongruenceSubgroup).inv_mem
          hxPositive.1
    · rw [RayClass.Modulus.finitePart_narrowOfFinite,
        RayClass.finiteCongruenceSubgroup_zero]
      exact hcIntegral
  have hvSup :
      finitePrimeIdele v ∈
        (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)).ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K := by
    apply (Subgroup.mem_sup).2
    refine
      ⟨c, hcCongruence,
        IdeleGroup.principalIdele K x,
        ⟨x, rfl⟩, ?_⟩
    dsimp [c]
    group
  simpa only [RayClass.narrowDenominator] using hvSup

private theorem
    finitePrimeIdele_mem_narrowDenominator_iff_primeHasTotallyPositiveGenerator
    (v : HeightOneSpectrum (𝓞 K)) :
    finitePrimeIdele v ∈
        RayClass.narrowDenominator (K := K) ↔
      primeHasTotallyPositiveGenerator v :=
  ⟨finitePrimeIdele_mem_narrowDenominator_imp_primeHasTotallyPositiveGenerator v,
    primeHasTotallyPositiveGenerator_imp_finitePrimeIdele_mem_narrowDenominator v⟩

/-- The big-Hilbert Frobenius class is trivial exactly when the prime
has a generator whose principal idèle is positive at every real
infinite place. -/
theorem
    bigHilbertFrobeniusClass_eq_one_iff_exists_totallyPositiveGenerator
    (v : HeightOneSpectrum (𝓞 K)) :
    bigHilbertFrobeniusClass v = 1 ↔
      ∃ x : Kˣ,
        IdeleGroup.principalIdele K x ∈
          RayClass.idelePrimeToModulusSubgroup
            (RayClass.Modulus.narrowOfFinite
              (0 : RayClass.FiniteModulus K)) ∧
        toPrincipalIdeal (𝓞 K) K x =
          FractionalIdealGroup.prime v := by
  exact
    (mulEquiv_symm_apply_eq_one_iff
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup
        (K := K))
      (QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K))
        (finitePrimeIdele v))).trans
      ((QuotientGroup.eq_one_iff (finitePrimeIdele v)).trans
        (finitePrimeIdele_mem_narrowDenominator_iff_primeHasTotallyPositiveGenerator
          v))

omit [IsUnramifiedAtInfinitePlaces K L] in
/-- The prime Frobenius class in the actual norm quotient of a maximal
finite-unramified cyclic extension. -/
def maximalFiniteUnramifiedCyclicFrobeniusClass
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K))
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleClassGroup K ⧸
      (_root_.ideleClassNorm K L).range :=
  (maximalFiniteUnramifiedCyclicNormQuotientEquivNarrowClassGroup
      (K := K) (L := L) hunramified hdegree).symm
    (QuotientGroup.mk'
      (RayClass.narrowDenominator (K := K))
      (finitePrimeIdele v))

omit [IsUnramifiedAtInfinitePlaces K L] in
/-- The maximal finite-unramified norm-quotient Frobenius class is
represented by the one-place prime idèle class. -/
theorem
    maximalFiniteUnramifiedCyclicFrobeniusClass_eq_finitePrimeIdeleClass
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K))
    (v : HeightOneSpectrum (𝓞 K)) :
    maximalFiniteUnramifiedCyclicFrobeniusClass
        (K := K) (L := L) hunramified hdegree v =
      QuotientGroup.mk'
        ((_root_.ideleClassNorm K L).range)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (finitePrimeIdele v)) := by
  apply
    (maximalFiniteUnramifiedCyclicNormQuotientEquivNarrowClassGroup
      (K := K) (L := L) hunramified hdegree).injective
  calc
    _ = QuotientGroup.mk'
          (RayClass.narrowDenominator (K := K))
          (finitePrimeIdele v) :=
      (maximalFiniteUnramifiedCyclicNormQuotientEquivNarrowClassGroup
        (K := K) (L := L) hunramified hdegree).apply_symm_apply _
    _ = bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)
          (QuotientGroup.mk'
            (bigHilbertClassFieldNormSubgroup (K := K))
            (QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (finitePrimeIdele v))) :=
      (bigHilbertClassFieldQuotientEquivNarrowClassGroup_mk
        (K := K) (finitePrimeIdele v)).symm
    _ = maximalFiniteUnramifiedCyclicNormQuotientEquivNarrowClassGroup
          (K := K) (L := L) hunramified hdegree
          (QuotientGroup.mk'
            ((_root_.ideleClassNorm K L).range)
            (QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (finitePrimeIdele v))) :=
      (quotientMulEquivOfEq_trans_apply_mk
        ((_root_.ideleClassNorm K L).range)
        (bigHilbertClassFieldNormSubgroup (K := K))
        ((ideleClassNorm_range_eq_bigHilbertClassFieldNormSubgroup_iff_finrank_eq_narrowClassGroup_card
          (K := K) (L := L) hunramified).2 hdegree)
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K))
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (finitePrimeIdele v))).symm

omit [IsUnramifiedAtInfinitePlaces K L] in
/-- The order of the actual maximal finite-unramified Frobenius class
is the order of its narrow ideal class. -/
theorem orderOf_maximalFiniteUnramifiedCyclicFrobeniusClass
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K))
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf
        (maximalFiniteUnramifiedCyclicFrobeniusClass
          (K := K) (L := L) hunramified hdegree v) =
      orderOf
        (QuotientGroup.mk'
          (RayClass.narrowDenominator (K := K))
          (finitePrimeIdele v)) := by
  exact
    (maximalFiniteUnramifiedCyclicNormQuotientEquivNarrowClassGroup
      (K := K) (L := L) hunramified hdegree).symm.orderOf_eq
      (QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K))
        (finitePrimeIdele v))

omit [IsUnramifiedAtInfinitePlaces K L] in
/-- The Frobenius class in the actual maximal finite-unramified norm
quotient is trivial exactly when the prime has a totally positive
generator. -/
theorem
    maximalFiniteUnramifiedCyclicFrobeniusClass_eq_one_iff_exists_totallyPositiveGenerator
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K))
    (v : HeightOneSpectrum (𝓞 K)) :
    maximalFiniteUnramifiedCyclicFrobeniusClass
        (K := K) (L := L) hunramified hdegree v = 1 ↔
      ∃ x : Kˣ,
        IdeleGroup.principalIdele K x ∈
          RayClass.idelePrimeToModulusSubgroup
            (RayClass.Modulus.narrowOfFinite
              (0 : RayClass.FiniteModulus K)) ∧
        toPrincipalIdeal (𝓞 K) K x =
          FractionalIdealGroup.prime v := by
  exact
    (mulEquiv_symm_apply_eq_one_iff
      (maximalFiniteUnramifiedCyclicNormQuotientEquivNarrowClassGroup
        (K := K) (L := L) hunramified hdegree)
      (QuotientGroup.mk'
        (RayClass.narrowDenominator (K := K))
        (finitePrimeIdele v))).trans
      ((QuotientGroup.eq_one_iff (finitePrimeIdele v)).trans
        (finitePrimeIdele_mem_narrowDenominator_iff_primeHasTotallyPositiveGenerator
          v))

omit [IsCyclic (L ≃ₐ[K] L)] [IsUnramifiedAtInfinitePlaces K L] in
private theorem finitePrimeIdeleClass_eq_one_of_splitsCompletely
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    QuotientGroup.mk'
        ((_root_.ideleClassNorm K L).range)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (finitePrimeIdele v)) = 1 := by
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

omit [IsUnramifiedAtInfinitePlaces K L] in
/-- Actual complete splitting in a maximal finite-unramified cyclic
extension forces triviality of the corresponding norm-quotient
Frobenius class. -/
theorem
    finitePlaceSplitsCompletely_imp_maximalFiniteUnramifiedCyclicFrobeniusClass_eq_one
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K))
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    maximalFiniteUnramifiedCyclicFrobeniusClass
        (K := K) (L := L) hunramified hdegree v = 1 := by
  exact
    (maximalFiniteUnramifiedCyclicFrobeniusClass_eq_finitePrimeIdeleClass
      (K := K) (L := L) hunramified hdegree v).trans
      (finitePrimeIdeleClass_eq_one_of_splitsCompletely
        (K := K) (L := L) v hsplit)

omit [IsUnramifiedAtInfinitePlaces K L] in
/-- Every prime which actually splits completely in a maximal
finite-unramified cyclic extension has a totally positive generator. -/
theorem
    finitePlaceSplitsCompletely_imp_exists_totallyPositiveGenerator_of_maximalFiniteUnramifiedCyclic
    (hunramified :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        Nat.card (RayClass.NarrowClassGroup K))
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    ∃ x : Kˣ,
      IdeleGroup.principalIdele K x ∈
        RayClass.idelePrimeToModulusSubgroup
          (RayClass.Modulus.narrowOfFinite
            (0 : RayClass.FiniteModulus K)) ∧
      toPrincipalIdeal (𝓞 K) K x =
        FractionalIdealGroup.prime v :=
  (maximalFiniteUnramifiedCyclicFrobeniusClass_eq_one_iff_exists_totallyPositiveGenerator
    (K := K) (L := L) hunramified hdegree v).1
    (finitePlaceSplitsCompletely_imp_maximalFiniteUnramifiedCyclicFrobeniusClass_eq_one
      (K := K) (L := L) hunramified hdegree v hsplit)

/-- At maximal everywhere-unramified cyclic degree, the actual norm
quotient is canonically the small-Hilbert reciprocity quotient. -/
def maximalEverywhereUnramifiedCyclicNormQuotientEquivSmallHilbertQuotient
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K) :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃*
      (IdeleClassGroup K ⧸
        smallHilbertClassFieldNormSubgroup (K := K)) :=
  QuotientGroup.quotientMulEquivOfEq
    ((ideleClassNorm_range_eq_smallHilbertClassFieldNormSubgroup_iff_finrank_eq_classNumber
      (K := K) (L := L) hunramifiedFinite).2 hdegree)

/-- The prime Frobenius class in the actual norm quotient of a maximal
everywhere-unramified cyclic extension. -/
def maximalEverywhereUnramifiedCyclicFrobeniusClass
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleClassGroup K ⧸
      (_root_.ideleClassNorm K L).range :=
  (maximalEverywhereUnramifiedCyclicNormQuotientEquivClassGroup
      (K := K) (L := L) hunramifiedFinite hdegree).symm
    (ClassGroup.mk K (FractionalIdealGroup.prime v))

/-- The actual maximal norm-quotient Frobenius class corresponds to the
small-Hilbert Frobenius class. -/
theorem
    maximalEverywhereUnramifiedCyclicNormQuotientEquivSmallHilbertQuotient_frobeniusClass
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (v : HeightOneSpectrum (𝓞 K)) :
    maximalEverywhereUnramifiedCyclicNormQuotientEquivSmallHilbertQuotient
        (K := K) (L := L) hunramifiedFinite hdegree
        (maximalEverywhereUnramifiedCyclicFrobeniusClass
          (K := K) (L := L) hunramifiedFinite hdegree v) =
      IdealClassFieldTheory.smallHilbertFrobeniusClass v := by
  exact
    mulEquiv_apply_trans_symm
      (maximalEverywhereUnramifiedCyclicNormQuotientEquivSmallHilbertQuotient
        (K := K) (L := L) hunramifiedFinite hdegree)
      (smallHilbertClassFieldQuotientEquivClassGroup (K := K))
      (ClassGroup.mk K (FractionalIdealGroup.prime v))

/-- The maximal norm-quotient Frobenius class is represented by the
one-place prime idèle class. -/
theorem
    maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_finitePrimeIdeleClass
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (v : HeightOneSpectrum (𝓞 K)) :
    maximalEverywhereUnramifiedCyclicFrobeniusClass
        (K := K) (L := L) hunramifiedFinite hdegree v =
      QuotientGroup.mk'
        ((_root_.ideleClassNorm K L).range)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (finitePrimeIdele v)) := by
  apply
    (maximalEverywhereUnramifiedCyclicNormQuotientEquivClassGroup
      (K := K) (L := L) hunramifiedFinite hdegree).injective
  calc
    _ = ClassGroup.mk K (FractionalIdealGroup.prime v) :=
      (maximalEverywhereUnramifiedCyclicNormQuotientEquivClassGroup
        (K := K) (L := L) hunramifiedFinite hdegree).apply_symm_apply _
    _ = IdeleGroup.idealClass (finitePrimeIdele v) :=
      (IdeleGroup.idealClass_finitePrimeIdele v).symm
    _ = smallHilbertClassFieldQuotientEquivClassGroup
          (K := K)
          (QuotientGroup.mk'
            (smallHilbertClassFieldNormSubgroup (K := K))
            (QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (finitePrimeIdele v))) :=
      (smallHilbertClassFieldQuotientEquivClassGroup_mk
        (K := K) (finitePrimeIdele v)).symm
    _ = maximalEverywhereUnramifiedCyclicNormQuotientEquivClassGroup
          (K := K) (L := L) hunramifiedFinite hdegree
          (QuotientGroup.mk'
            ((_root_.ideleClassNorm K L).range)
            (QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (finitePrimeIdele v))) :=
      (quotientMulEquivOfEq_trans_apply_mk
        ((_root_.ideleClassNorm K L).range)
        (smallHilbertClassFieldNormSubgroup (K := K))
        ((ideleClassNorm_range_eq_smallHilbertClassFieldNormSubgroup_iff_finrank_eq_classNumber
          (K := K) (L := L) hunramifiedFinite).2 hdegree)
        (smallHilbertClassFieldQuotientEquivClassGroup
          (K := K))
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (finitePrimeIdele v))).symm

/-- The order of the actual norm-quotient Frobenius class is the order
of the corresponding ordinary ideal class. -/
theorem orderOf_maximalEverywhereUnramifiedCyclicFrobeniusClass
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf
        (maximalEverywhereUnramifiedCyclicFrobeniusClass
          (K := K) (L := L) hunramifiedFinite hdegree v) =
      orderOf
        (ClassGroup.mk K (FractionalIdealGroup.prime v)) := by
  exact
    (maximalEverywhereUnramifiedCyclicNormQuotientEquivClassGroup
      (K := K) (L := L) hunramifiedFinite hdegree).symm.orderOf_eq
      (ClassGroup.mk K (FractionalIdealGroup.prime v))

/-- Under the canonical quotient identification, complete splitting in
the small Hilbert class field is equivalent to triviality of the
corresponding Frobenius class in the actual maximal norm quotient. -/
theorem
    maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_one_iff_smallHilbertClassFieldSplitsCompletely
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (v : HeightOneSpectrum (𝓞 K)) :
    maximalEverywhereUnramifiedCyclicFrobeniusClass
        (K := K) (L := L) hunramifiedFinite hdegree v = 1 ↔
      IdealClassFieldTheory.SplitsCompletelyInSmallHilbertClassField v := by
  let e :=
    maximalEverywhereUnramifiedCyclicNormQuotientEquivSmallHilbertQuotient
      (K := K) (L := L) hunramifiedFinite hdegree
  constructor
  · intro hv
    calc
      IdealClassFieldTheory.smallHilbertFrobeniusClass v =
          e (maximalEverywhereUnramifiedCyclicFrobeniusClass
            (K := K) (L := L) hunramifiedFinite hdegree v) :=
        (maximalEverywhereUnramifiedCyclicNormQuotientEquivSmallHilbertQuotient_frobeniusClass
          (K := K) (L := L) hunramifiedFinite hdegree v).symm
      _ = e 1 := congrArg e hv
      _ = 1 := map_one e
  · intro hv
    apply e.injective
    calc
      e (maximalEverywhereUnramifiedCyclicFrobeniusClass
          (K := K) (L := L) hunramifiedFinite hdegree v) =
          IdealClassFieldTheory.smallHilbertFrobeniusClass v :=
        maximalEverywhereUnramifiedCyclicNormQuotientEquivSmallHilbertQuotient_frobeniusClass
          (K := K) (L := L) hunramifiedFinite hdegree v
      _ = 1 := hv
      _ = e 1 := (map_one e).symm

/-- The Frobenius class in the actual maximal norm quotient is trivial
exactly when the corresponding prime ideal is principal. -/
theorem
    maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_one_iff_principal
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (v : HeightOneSpectrum (𝓞 K)) :
    maximalEverywhereUnramifiedCyclicFrobeniusClass
        (K := K) (L := L) hunramifiedFinite hdegree v = 1 ↔
      FractionalIdealGroup.prime v ∈
        (toPrincipalIdeal (𝓞 K) K).range := by
  exact
    (maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_one_iff_smallHilbertClassFieldSplitsCompletely
      (K := K) (L := L) hunramifiedFinite hdegree v).trans
      (IdealClassFieldTheory.splitsCompletelyInSmallHilbertClassField_iff_principal
        v)

/-- Existential generator form of the trivial-Frobenius criterion in
the actual maximal norm quotient. -/
theorem
    maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_one_iff_exists_generator
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (v : HeightOneSpectrum (𝓞 K)) :
    maximalEverywhereUnramifiedCyclicFrobeniusClass
        (K := K) (L := L) hunramifiedFinite hdegree v = 1 ↔
      ∃ x : Kˣ,
        toPrincipalIdeal (𝓞 K) K x =
          FractionalIdealGroup.prime v := by
  exact
    (maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_one_iff_principal
      (K := K) (L := L) hunramifiedFinite hdegree v).trans Iff.rfl

/-- If a finite prime actually splits completely in the maximal
everywhere-unramified cyclic extension, then its norm-quotient
Frobenius class is trivial. -/
theorem
    finitePlaceSplitsCompletely_imp_maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_one
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    maximalEverywhereUnramifiedCyclicFrobeniusClass
        (K := K) (L := L) hunramifiedFinite hdegree v = 1 := by
  exact
    (maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_finitePrimeIdeleClass
      (K := K) (L := L) hunramifiedFinite hdegree v).trans
      (finitePrimeIdeleClass_eq_one_of_splitsCompletely
        (K := K) (L := L) v hsplit)

/-- In a maximal everywhere-unramified cyclic extension, every prime
which actually splits completely is principal. -/
theorem
    finitePlaceSplitsCompletely_imp_prime_principal_of_maximalEverywhereUnramifiedCyclic
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    FractionalIdealGroup.prime v ∈
      (toPrincipalIdeal (𝓞 K) K).range :=
  (maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_one_iff_principal
    (K := K) (L := L) hunramifiedFinite hdegree v).1
    (finitePlaceSplitsCompletely_imp_maximalEverywhereUnramifiedCyclicFrobeniusClass_eq_one
      (K := K) (L := L) hunramifiedFinite hdegree v hsplit)

/-- A nonprincipal prime cannot split completely in a maximal
everywhere-unramified cyclic extension. -/
theorem
    not_finitePlaceSplitsCompletely_of_prime_not_principal_of_maximalEverywhereUnramifiedCyclic
    (hunramifiedFinite :
      _root_.ramifiedBaseFinitePlaces
          (K := K) (L := L) = ∅)
    (hdegree :
      Module.finrank K L =
        NumberField.classNumber K)
    (v : HeightOneSpectrum (𝓞 K))
    (hprincipal :
      FractionalIdealGroup.prime v ∉
        (toPrincipalIdeal (𝓞 K) K).range) :
    ¬ _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  intro hsplit
  exact
    hprincipal
      (finitePlaceSplitsCompletely_imp_prime_principal_of_maximalEverywhereUnramifiedCyclic
        (K := K) (L := L) hunramifiedFinite hdegree v hsplit)

end GlobalClassFields
end GlobalClassFieldTheory

end

end
