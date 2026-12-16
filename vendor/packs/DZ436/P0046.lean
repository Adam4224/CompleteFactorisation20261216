-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import DZ436.P0040
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RingTheory.Invariant.Basic
public import DZ436.P0021
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import DZ436.P0013

@[expose] public section

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.ValuationSubring
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

namespace RamificationTheory

/-!
# Hilbert ramification theory: valuation-subring layer

This file manages the ordinary valuation-subring decomposition/inertia exact
sequence.  For an arbitrary valuation subring the residue action need not be
onto the full residue automorphism group; the canonical theorem is the exact
sequence with target equal to the range of the residue action.
-/

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- finite Galois ramification theory:
the decomposition group of a valuation subring. -/
abbrev decompositionGroup (A : _root_.ValuationSubring L) :
    Subgroup (L ≃ₐ[K] L) :=
  A.decompositionSubgroup K

/-- finite Galois ramification theory:
the inertia group of a valuation subring. -/
abbrev inertiaGroup (A : _root_.ValuationSubring L) :
    Subgroup (decompositionGroup K A) :=
  A.inertiaSubgroup K

/-- The residue action of the decomposition group on the residue field. -/
abbrev residueAction (A : _root_.ValuationSubring L) :
    decompositionGroup K A →*
      (IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A) :=
  MulSemiringAction.toRingAut
    (A.decompositionSubgroup K) (IsLocalRing.ResidueField A)

/-- The inertia group is the kernel of the residue action. -/
theorem residueAction_ker (A : _root_.ValuationSubring L) :
    MonoidHom.ker (residueAction K A) = inertiaGroup K A := by
  rfl

/-- Provides the instance `inertiaGroup_normal`. -/
instance inertiaGroup_normal (A : _root_.ValuationSubring L) :
    (inertiaGroup K A).Normal := by
  rw [← residueAction_ker (K := K) A]
  infer_instance

/-- finite Galois ramification theory:
the unit quotient `σ x / x` attached to an automorphism in the decomposition
group.  This is the expression used in the definition of the ramification
group. -/
def automorphismUnitQuotient
    (A : _root_.ValuationSubring L) (σ : decompositionGroup K A) (x : Lˣ) :
    Lˣ :=
  Units.mapEquiv ((σ : L ≃ₐ[K] L).toMulEquiv) x / x

/-- States the theorem `automorphismUnitQuotient_one`. -/
@[simp] theorem automorphismUnitQuotient_one
    (A : _root_.ValuationSubring L) (x : Lˣ) :
    automorphismUnitQuotient K A 1 x = 1 := by
  ext
  simp [automorphismUnitQuotient]

/-- States the theorem `automorphismUnitQuotient_mul`. -/
theorem automorphismUnitQuotient_mul
    (A : _root_.ValuationSubring L) (σ τ : decompositionGroup K A) (x : Lˣ) :
    automorphismUnitQuotient K A (σ * τ) x =
      automorphismUnitQuotient K A σ
        (Units.mapEquiv ((τ : L ≃ₐ[K] L).toMulEquiv) x) *
      automorphismUnitQuotient K A τ x := by
  ext
  simp [automorphismUnitQuotient, div_eq_mul_inv, mul_assoc]

/-- The decomposition and inertia subgroup definitions:
the ramification group `R_w`, as the subgroup of inertia whose unit quotients
`σ x / x` are principal units for every `x : Lˣ`. -/
def ramificationGroup (A : _root_.ValuationSubring L) :
    Subgroup (inertiaGroup K A) where
  carrier :=
    {σ | ∀ x : Lˣ,
      automorphismUnitQuotient K A (σ : decompositionGroup K A) x ∈
        A.principalUnitGroup}
  one_mem' := by
    intro x
    have hmap : Units.mapEquiv (AlgEquiv.toMulEquiv (1 : L ≃ₐ[K] L)) x = x := by
      ext
      rfl
    simp [automorphismUnitQuotient, hmap]
  mul_mem' := by
    intro σ τ hσ hτ x
    change
      automorphismUnitQuotient K A ((σ * τ : inertiaGroup K A) : decompositionGroup K A) x ∈
        A.principalUnitGroup
    have hx :
        automorphismUnitQuotient K A (σ : decompositionGroup K A)
            (Units.mapEquiv (((τ : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x) *
          automorphismUnitQuotient K A (τ : decompositionGroup K A) x ∈
          A.principalUnitGroup :=
      A.principalUnitGroup.mul_mem
      (hσ (Units.mapEquiv (((τ : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x))
      (hτ x)
    simpa [automorphismUnitQuotient_mul] using hx
  inv_mem' := by
    intro σ hσ x
    let y : Lˣ :=
      Units.mapEquiv
        ((((σ : decompositionGroup K A)⁻¹ : decompositionGroup K A) :
          L ≃ₐ[K] L).toMulEquiv) x
    have hy :
        automorphismUnitQuotient K A (σ : decompositionGroup K A) y ∈
          A.principalUnitGroup :=
      hσ y
    have hyinv :
        (automorphismUnitQuotient K A (σ : decompositionGroup K A) y)⁻¹ ∈
          A.principalUnitGroup :=
      A.principalUnitGroup.inv_mem hy
    have hquot :
        automorphismUnitQuotient K A
            ((σ⁻¹ : inertiaGroup K A) : decompositionGroup K A) x =
          (automorphismUnitQuotient K A (σ : decompositionGroup K A) y)⁻¹ := by
      ext
      simp [automorphismUnitQuotient, y, div_eq_mul_inv]
    rw [hquot]
    exact hyinv

/-- States the theorem `mem_ramificationGroup_iff`. -/
@[simp] theorem mem_ramificationGroup_iff
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) :
    σ ∈ ramificationGroup K A ↔
      ∀ x : Lˣ,
        automorphismUnitQuotient K A (σ : decompositionGroup K A) x ∈
          A.principalUnitGroup :=
  Iff.rfl


/-- finite Galois ramification theory:
the decomposition field `Z_w` is the fixed field of the decomposition group. -/
abbrev decompositionField (A : _root_.ValuationSubring L) :
    IntermediateField K L :=
  IntermediateField.fixedField (decompositionGroup K A)

/-- States the theorem `mem_decompositionField_iff`. -/
@[simp] theorem mem_decompositionField_iff
    (A : _root_.ValuationSubring L) (x : L) :
    x ∈ decompositionField K A ↔
      ∀ σ ∈ decompositionGroup K A, σ x = x := by
  exact IntermediateField.mem_fixedField_iff
    (H := decompositionGroup K A) x

/-- The inertia group as a subgroup of the full `K`-automorphism group of `L`.
This is the subgroup whose fixed field is the classical inertia field. -/
abbrev inertiaGroupInAut (A : _root_.ValuationSubring L) :
    Subgroup (L ≃ₐ[K] L) :=
  Subgroup.map (decompositionGroup K A).subtype (inertiaGroup K A)

/-- The canonical inclusion `I_w -> G(L/K)`. -/
def inertiaGroupToAut (A : _root_.ValuationSubring L) :
    inertiaGroup K A →* (L ≃ₐ[K] L) :=
  (decompositionGroup K A).subtype.comp (inertiaGroup K A).subtype

/-- States the theorem `inertiaGroupToAut_apply`. -/
@[simp] theorem inertiaGroupToAut_apply
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) :
    inertiaGroupToAut (K := K) A σ =
      ((σ : decompositionGroup K A) : L ≃ₐ[K] L) :=
  rfl

/-- The inertia-field definition:
the inertia field `T_w` is the fixed field of the inertia group. -/
abbrev inertiaField (A : _root_.ValuationSubring L) :
    IntermediateField K L :=
  IntermediateField.fixedField (inertiaGroupInAut K A)

/-- States the theorem `mem_inertiaField_iff`. -/
@[simp] theorem mem_inertiaField_iff
    (A : _root_.ValuationSubring L) (x : L) :
    x ∈ inertiaField K A ↔
      ∀ σ : inertiaGroup K A, ((σ : decompositionGroup K A) : L ≃ₐ[K] L) x = x := by
  rw [inertiaField, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h σ
    exact h ((σ : decompositionGroup K A) : L ≃ₐ[K] L)
      ⟨(σ : decompositionGroup K A), σ.property, rfl⟩
  · intro h σ hσ
    rcases hσ with ⟨τ, hτ, rfl⟩
    exact h ⟨τ, hτ⟩

/-- The inertia subgroup, viewed inside the full automorphism group, lies in
the decomposition group. -/
theorem inertiaGroupInAut_le_decompositionGroup
    (A : _root_.ValuationSubring L) :
    inertiaGroupInAut K A ≤ decompositionGroup K A := by
  rintro σ ⟨τ, _hτ, rfl⟩
  exact τ.property

/-- The ramification group as a subgroup of the full automorphism group. -/
abbrev ramificationGroupInAut (A : _root_.ValuationSubring L) :
    Subgroup (L ≃ₐ[K] L) :=
  Subgroup.map (inertiaGroupToAut (K := K) A) (ramificationGroup K A)

/-- The ramification-field definition:
the ramification field `V_w` is the fixed field of the ramification group. -/
abbrev ramificationField (A : _root_.ValuationSubring L) :
    IntermediateField K L :=
  IntermediateField.fixedField (ramificationGroupInAut K A)

/-- States the theorem `mem_ramificationField_iff`. -/
@[simp] theorem mem_ramificationField_iff
    (A : _root_.ValuationSubring L) (x : L) :
    x ∈ ramificationField K A ↔
      ∀ σ : ramificationGroup K A,
        (((σ : inertiaGroup K A) : decompositionGroup K A) : L ≃ₐ[K] L) x = x := by
  rw [ramificationField, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h σ
    exact h (inertiaGroupToAut (K := K) A (σ : inertiaGroup K A))
      ⟨(σ : inertiaGroup K A), σ.property, rfl⟩
  · intro h σ hσ
    rcases hσ with ⟨τ, hτ, rfl⟩
    exact h ⟨τ, hτ⟩

/-- The ramification subgroup, viewed in `G(L/K)`, lies in inertia. -/
theorem ramificationGroupInAut_le_inertiaGroupInAut
    (A : _root_.ValuationSubring L) :
    ramificationGroupInAut K A ≤ inertiaGroupInAut K A := by
  rintro σ ⟨τ, _hτ, rfl⟩
  exact ⟨(τ : decompositionGroup K A), τ.property, rfl⟩

/-- finite Galois ramification theory:
the inertia field is contained in the ramification field. -/
theorem inertiaField_le_ramificationField
    (A : _root_.ValuationSubring L) :
    inertiaField K A ≤ ramificationField K A :=
  IntermediateField.fixedField_le
    (ramificationGroupInAut_le_inertiaGroupInAut (K := K) A)

/-- The ramification-field definition source:
the ramification field, viewed as an intermediate field over the inertia field
`T_w`. -/
abbrev ramificationFieldOverInertiaField
    (A : _root_.ValuationSubring L) :
    IntermediateField (inertiaField K A) L :=
  IntermediateField.extendScalars
    (inertiaField_le_ramificationField (K := K) A)

/-- States the theorem `ramificationFieldOverInertiaField_restrictScalars`. -/
@[simp] theorem ramificationFieldOverInertiaField_restrictScalars
    (A : _root_.ValuationSubring L) :
    (ramificationFieldOverInertiaField K A).restrictScalars K =
      ramificationField K A :=
  rfl

/-- The ramification group is canonically equivalent to its image in
`G(L/K)`. -/
def ramificationGroupEquivInAut
    (A : _root_.ValuationSubring L) :
    ramificationGroup K A ≃* ramificationGroupInAut K A :=
  (ramificationGroup K A).equivMapOfInjective
    (inertiaGroupToAut (K := K) A)
    (by
      intro σ τ h
      apply Subtype.ext
      apply Subtype.ext
      simpa [inertiaGroupToAut] using h)

/-- The ramification-field definition source:
`G(L/V_w) = R_w` after viewing ramification inside the full automorphism
group. -/
theorem ramificationField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    (ramificationField K A).fixingSubgroup = ramificationGroupInAut K A :=
  IntermediateField.fixingSubgroup_fixedField (ramificationGroupInAut K A)

/-- The ramification-field definition source:
the ramification group is the Galois group over its fixed field. -/
def ramificationGroupEquivGalRamificationField_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    ramificationGroup K A ≃* (L ≃ₐ[ramificationField K A] L) :=
  (ramificationGroupEquivInAut (K := K) A).trans
    (IntermediateField.subgroupEquivAlgEquiv (ramificationGroupInAut K A))

/-- finite Galois ramification theory:
the decomposition field is contained in the inertia field. -/
theorem decompositionField_le_inertiaField
    (A : _root_.ValuationSubring L) :
    decompositionField K A ≤ inertiaField K A :=
  IntermediateField.fixedField_le
    (inertiaGroupInAut_le_decompositionGroup (K := K) A)

/-- finite Galois ramification theory:
the decomposition field is contained in the ramification field. -/
theorem decompositionField_le_ramificationField
    (A : _root_.ValuationSubring L) :
    decompositionField K A ≤ ramificationField K A :=
  (decompositionField_le_inertiaField (K := K) A).trans
    (inertiaField_le_ramificationField (K := K) A)

/-- The ramification-field definition source:
the ramification field, viewed as an intermediate field over the decomposition
field `Z_w`.  This is the field appearing in `V_w | Z_w`. -/
abbrev ramificationFieldOverDecompositionField
    (A : _root_.ValuationSubring L) :
    IntermediateField (decompositionField K A) L :=
  IntermediateField.extendScalars
    (decompositionField_le_ramificationField (K := K) A)

/-- States the theorem `ramificationFieldOverDecompositionField_restrictScalars`. -/
@[simp] theorem ramificationFieldOverDecompositionField_restrictScalars
    (A : _root_.ValuationSubring L) :
    (ramificationFieldOverDecompositionField K A).restrictScalars K =
      ramificationField K A :=
  rfl

/-- The inertia-field definition source:
the inertia field, viewed as an intermediate field over the decomposition
field `Z_w`.  This is the field appearing in `G(T_w/Z_w)`. -/
abbrev inertiaFieldOverDecompositionField
    (A : _root_.ValuationSubring L) :
    IntermediateField (decompositionField K A) L :=
  IntermediateField.extendScalars
    (decompositionField_le_inertiaField (K := K) A)

/-- States the theorem `mem_inertiaFieldOverDecompositionField_iff`. -/
@[simp] theorem mem_inertiaFieldOverDecompositionField_iff
    (A : _root_.ValuationSubring L) (x : L) :
    x ∈ inertiaFieldOverDecompositionField K A ↔
      ∀ σ : inertiaGroup K A, ((σ : decompositionGroup K A) : L ≃ₐ[K] L) x = x := by
  rw [inertiaFieldOverDecompositionField, IntermediateField.mem_extendScalars,
    mem_inertiaField_iff]

/-- States the theorem `inertiaFieldOverDecompositionField_restrictScalars`. -/
@[simp] theorem inertiaFieldOverDecompositionField_restrictScalars
    (A : _root_.ValuationSubring L) :
    (inertiaFieldOverDecompositionField K A).restrictScalars K =
      inertiaField K A :=
  rfl

/-- The fixed-field description of decomposition source:
`G(L/Z_w) = G_w` for the decomposition field. -/
theorem decompositionField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    (decompositionField K A).fixingSubgroup = decompositionGroup K A :=
  IntermediateField.fixingSubgroup_fixedField (decompositionGroup K A)

/-- The fixed-field description of decomposition source:
the decomposition group is the Galois group over its fixed field. -/
def decompositionGroupEquivGalDecompositionField_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    decompositionGroup K A ≃* (L ≃ₐ[decompositionField K A] L) :=
  IntermediateField.subgroupEquivAlgEquiv (decompositionGroup K A)

/-- The fixed-field description of decomposition source:
`L/Z_w` is Galois because `Z_w` is the fixed field of the finite
decomposition group action. -/
instance decompositionField_isGalois
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    IsGalois (decompositionField K A) L :=
  IsGalois.of_fixed_field L (decompositionGroup K A)

/--
States the theorem `decompositionGroupEquivGalDecompositionField_of_finiteDimensional_apply`.
-/
@[simp] theorem decompositionGroupEquivGalDecompositionField_of_finiteDimensional_apply
    [FiniteDimensional K L] (A : _root_.ValuationSubring L)
    (σ : decompositionGroup K A) (x : L) :
    decompositionGroupEquivGalDecompositionField_of_finiteDimensional (K := K) A σ x =
      ((σ : L ≃ₐ[K] L) x) :=
  rfl

/-- The inertia-field definition source:
the inertia subgroup transported to `Gal(L/Z_w)` through
`G_w = G(L/Z_w)`. -/
abbrev inertiaGroupOverDecompositionField
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    Subgroup (L ≃ₐ[decompositionField K A] L) :=
  Subgroup.map
    (decompositionGroupEquivGalDecompositionField_of_finiteDimensional
      (K := K) A).toMonoidHom
    (inertiaGroup K A)

/-- States the theorem `mem_inertiaGroupOverDecompositionField_iff`. -/
@[simp] theorem mem_inertiaGroupOverDecompositionField_iff
    [FiniteDimensional K L] (A : _root_.ValuationSubring L)
    (σ : L ≃ₐ[decompositionField K A] L) :
    σ ∈ inertiaGroupOverDecompositionField (K := K) A ↔
      ∃ τ : inertiaGroup K A,
        decompositionGroupEquivGalDecompositionField_of_finiteDimensional
          (K := K) A (τ : decompositionGroup K A) = σ := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨⟨τ, hτ⟩, rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨(τ : decompositionGroup K A), τ.property, rfl⟩

/-- The transported inertia subgroup is normal in `Gal(L/Z_w)`. -/
instance inertiaGroupOverDecompositionField_normal
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    (inertiaGroupOverDecompositionField (K := K) A).Normal := by
  let e :=
    decompositionGroupEquivGalDecompositionField_of_finiteDimensional
      (K := K) A
  simpa [inertiaGroupOverDecompositionField, e] using
    (Subgroup.Normal.map (inertiaGroup_normal (K := K) A)
      e.toMonoidHom e.surjective)

/-- The inertia-field definition source:
the fixed field of the transported inertia subgroup over `Z_w` is `T_w`. -/
theorem inertiaFieldOverDecompositionField_fixedField_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    IntermediateField.fixedField
        (inertiaGroupOverDecompositionField (K := K) A) =
      inertiaFieldOverDecompositionField K A := by
  ext x
  rw [IntermediateField.mem_fixedField_iff,
    mem_inertiaFieldOverDecompositionField_iff]
  constructor
  · intro hx τ
    have hτ :
        decompositionGroupEquivGalDecompositionField_of_finiteDimensional
            (K := K) A (τ : decompositionGroup K A) ∈
          inertiaGroupOverDecompositionField (K := K) A := by
      exact ⟨(τ : decompositionGroup K A), τ.property, rfl⟩
    simpa using hx
      (decompositionGroupEquivGalDecompositionField_of_finiteDimensional
        (K := K) A (τ : decompositionGroup K A)) hτ
  · intro hx σ hσ
    rcases
      (mem_inertiaGroupOverDecompositionField_iff (K := K) A σ).mp hσ with
      ⟨τ, rfl⟩
    simpa using hx τ

/-- The inertia-field definition source:
`G(L/T_w)` over the decomposition field is the transported inertia subgroup.
-/
theorem inertiaFieldOverDecompositionField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    (inertiaFieldOverDecompositionField K A).fixingSubgroup =
      inertiaGroupOverDecompositionField (K := K) A := by
  rw [← inertiaFieldOverDecompositionField_fixedField_eq_of_finiteDimensional
    (K := K) A]
  exact
    IntermediateField.fixingSubgroup_fixedField
      (inertiaGroupOverDecompositionField (K := K) A)

/-- The inertia-field definition source:
the transported inertia group is the Galois group `G(L/T_w)` in the tower
`Z_w ⊆ T_w ⊆ L`. -/
def
inertiaGroupOverDecompositionFieldEquivGalInertiaFieldOverDecompositionField_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    inertiaGroupOverDecompositionField (K := K) A ≃*
      (L ≃ₐ[inertiaFieldOverDecompositionField K A] L) :=
  (MulEquiv.subgroupCongr
      (inertiaFieldOverDecompositionField_fixingSubgroup_eq_of_finiteDimensional
        (K := K) A).symm).trans
    (IntermediateField.fixingSubgroupEquiv
      (inertiaFieldOverDecompositionField K A))

/-- The inertia-field definition:
the Galois correspondence gives
`G(L/Z_w)/I_w ≃ G(T_w/Z_w)`. -/
def decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    (L ≃ₐ[decompositionField K A] L) ⧸
        inertiaGroupOverDecompositionField (K := K) A ≃*
      (inertiaFieldOverDecompositionField K A ≃ₐ[decompositionField K A]
        inertiaFieldOverDecompositionField K A) := by
  rw [← inertiaFieldOverDecompositionField_fixedField_eq_of_finiteDimensional
    (K := K) A]
  exact
    IsGalois.normalAutEquivQuotient
      (inertiaGroupOverDecompositionField (K := K) A)

/-- The inertia-field definition source:
transport the quotient `G_w/I_w` along `G_w = G(L/Z_w)`. -/
def decompositionGroupQuotientInertiaEquivGalDecompositionQuotient_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (L ≃ₐ[decompositionField K A] L) ⧸
        inertiaGroupOverDecompositionField (K := K) A :=
  QuotientGroup.congr
    (inertiaGroup K A)
    (inertiaGroupOverDecompositionField (K := K) A)
    (decompositionGroupEquivGalDecompositionField_of_finiteDimensional
      (K := K) A)
    rfl

/-- The inertia-field definition:
`G_w/I_w ≃ G(T_w/Z_w)`, the group-theoretic part of the isomorphism
obtained from the residue-action exact sequence. -/
def decompositionGroupQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (inertiaFieldOverDecompositionField K A ≃ₐ[decompositionField K A]
        inertiaFieldOverDecompositionField K A) :=
  (decompositionGroupQuotientInertiaEquivGalDecompositionQuotient_of_finiteDimensional
    (K := K) A).trans
    (decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
      (K := K) A)

/-- The inertia-field definition source:
`G(L/T_w) = I_w` after viewing inertia inside the full automorphism group. -/
theorem inertiaField_fixingSubgroup_eq_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    (inertiaField K A).fixingSubgroup = inertiaGroupInAut K A :=
  IntermediateField.fixingSubgroup_fixedField (inertiaGroupInAut K A)

/-- The inertia-field definition source:
the inertia group is the Galois group over its fixed field. -/
def inertiaGroupInAutEquivGalInertiaField_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    inertiaGroupInAut K A ≃* (L ≃ₐ[inertiaField K A] L) :=
  IntermediateField.subgroupEquivAlgEquiv (inertiaGroupInAut K A)


section IntermediateFieldFunctoriality

variable {M : Type*} [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L]

/-- Restrict scalars on automorphisms along an intermediate field
`K ⊆ M ⊆ L`.  This is the inclusion `G(L/M) -> G(L/K)` used in
scalar-restriction compatibility of ramification subgroups. -/
def restrictAutomorphismScalars : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L) where
  toFun σ :=
    { σ with
      commutes' := by
        intro a
        simp [IsScalarTower.algebraMap_eq K M L, σ.commutes (algebraMap K M a)] }
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

/-- scalar-restriction compatibility of ramification subgroups, decomposition-group membership form:
an `M`-automorphism stabilizes `A` exactly when the same automorphism, viewed
over `K`, stabilizes `A`. -/
theorem mem_decompositionGroup_restrictScalars_iff
    (A : _root_.ValuationSubring L) (σ : L ≃ₐ[M] L) :
    restrictAutomorphismScalars (K := K) (M := M) σ ∈ decompositionGroup K A ↔
      σ ∈ decompositionGroup M A := by
  rfl

/-- scalar-restriction compatibility of ramification subgroups:
`G_w(L/M)` maps onto `G_w(L/K) ∩ G(L/M)` under the scalar-restriction
inclusion. -/
theorem decompositionGroup_range_eq_inf
    (A : _root_.ValuationSubring L) :
    Subgroup.map (restrictAutomorphismScalars (K := K) (M := M))
        (decompositionGroup M A) =
      decompositionGroup K A ⊓
        (restrictAutomorphismScalars (K := K) (M := M)).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(mem_decompositionGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (mem_decompositionGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp hσ,
        rfl⟩

/-- Scalar restriction on decomposition groups along an intermediate field. -/
def decompositionGroupRestrictScalars
    (A : _root_.ValuationSubring L) :
    decompositionGroup M A →* decompositionGroup K A where
  toFun σ :=
    ⟨restrictAutomorphismScalars (K := K) (M := M) σ,
      (mem_decompositionGroup_restrictScalars_iff
        (K := K) (M := M) A σ).mpr σ.property⟩
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

/-- scalar-restriction compatibility of ramification subgroups, inertia-group membership form:
the residue action is unchanged by scalar restriction from `M` to `K`. -/
theorem mem_inertiaGroup_restrictScalars_iff
    (A : _root_.ValuationSubring L) (σ : decompositionGroup M A) :
    decompositionGroupRestrictScalars (K := K) (M := M) A σ ∈ inertiaGroup K A ↔
      σ ∈ inertiaGroup M A := by
  rfl

/-- scalar-restriction compatibility of ramification subgroups:
`I_w(L/M)` maps onto `I_w(L/K) ∩ G_w(L/M)` inside the decomposition group. -/
theorem inertiaGroup_range_eq_inf
    (A : _root_.ValuationSubring L) :
    Subgroup.map (decompositionGroupRestrictScalars (K := K) (M := M) A)
        (inertiaGroup M A) =
      inertiaGroup K A ⊓
        (decompositionGroupRestrictScalars (K := K) (M := M) A).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(mem_inertiaGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (mem_inertiaGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp hσ,
        rfl⟩

/-- Scalar restriction on inertia groups along an intermediate field. -/
def inertiaGroupRestrictScalars
    (A : _root_.ValuationSubring L) :
    inertiaGroup M A →* inertiaGroup K A where
  toFun σ :=
    ⟨decompositionGroupRestrictScalars (K := K) (M := M) A
        (σ : decompositionGroup M A),
      (mem_inertiaGroup_restrictScalars_iff
        (K := K) (M := M) A (σ : decompositionGroup M A)).mpr σ.property⟩
  map_one' := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

/-- scalar-restriction compatibility of ramification subgroups, ramification-group membership form:
the condition defining `R_w` is unchanged by scalar restriction from `M` to
`K`. -/
theorem mem_ramificationGroup_restrictScalars_iff
    (A : _root_.ValuationSubring L) (σ : inertiaGroup M A) :
    inertiaGroupRestrictScalars (K := K) (M := M) A σ ∈ ramificationGroup K A ↔
      σ ∈ ramificationGroup M A := by
  constructor
  · intro h
    rw [mem_ramificationGroup_iff] at h
    rw [mem_ramificationGroup_iff]
    intro x
    let τK : L ≃ₐ[K] L :=
      inertiaGroupRestrictScalars (K := K) (M := M) A σ
    let τM : L ≃ₐ[M] L := σ
    have hτ : τK.toMulEquiv = τM.toMulEquiv := by
      ext y
      rfl
    have hx := h x
    change Units.mapEquiv τK.toMulEquiv x / x ∈ A.principalUnitGroup at hx
    change Units.mapEquiv τM.toMulEquiv x / x ∈ A.principalUnitGroup
    rwa [hτ] at hx
  · intro h
    rw [mem_ramificationGroup_iff] at h
    rw [mem_ramificationGroup_iff]
    intro x
    let τK : L ≃ₐ[K] L :=
      inertiaGroupRestrictScalars (K := K) (M := M) A σ
    let τM : L ≃ₐ[M] L := σ
    have hτ : τK.toMulEquiv = τM.toMulEquiv := by
      ext y
      rfl
    have hx := h x
    change Units.mapEquiv τM.toMulEquiv x / x ∈ A.principalUnitGroup at hx
    change Units.mapEquiv τK.toMulEquiv x / x ∈ A.principalUnitGroup
    rwa [hτ]

/-- scalar-restriction compatibility of ramification subgroups:
`R_w(L/M)` maps onto `R_w(L/K) ∩ I_w(L/M)` under scalar restriction.  Since
`R_w ≤ I_w`, this is the ramification-group part of the classical intersection
formula. -/
theorem ramificationGroup_range_eq_inf
    (A : _root_.ValuationSubring L) :
    Subgroup.map (inertiaGroupRestrictScalars (K := K) (M := M) A)
        (ramificationGroup M A) =
      ramificationGroup K A ⊓
        (inertiaGroupRestrictScalars (K := K) (M := M) A).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(mem_ramificationGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (mem_ramificationGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp hσ,
        rfl⟩

end IntermediateFieldFunctoriality

/-- The residue-action exact sequence, exact-at-decomposition form:
`I -> D -> Aut(k_A)` is exact for every valuation subring. -/
theorem inertia_subtype_mulExact_residueAction
    (A : _root_.ValuationSubring L) :
    Function.MulExact (inertiaGroup K A).subtype (residueAction K A) := by
  rw [MonoidHom.mulExact_iff, residueAction_ker]
  exact (Subgroup.range_subtype _).symm

/-- The ordinary valuation-subring first-isomorphism form:
`D/I` is the range of the residue action. -/
def quotientInertiaEquivResidueActionRange
    (A : _root_.ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (residueAction K A).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (residueAction_ker K A).symm).trans
    (QuotientGroup.quotientKerEquivRange (residueAction K A))

/-- States the theorem `quotientInertiaEquivResidueActionRange_mk`. -/
@[simp] theorem quotientInertiaEquivResidueActionRange_mk
    (A : _root_.ValuationSubring L) (σ : decompositionGroup K A) :
    quotientInertiaEquivResidueActionRange (K := K) A
        (QuotientGroup.mk' (inertiaGroup K A) σ) =
      (residueAction K A).rangeRestrict σ :=
  rfl

/-- The inertia-field definition / the residue-action exact sequence source:
without surjectivity onto the whole residue automorphism group, the canonical
residue-field comparison is
`G(T_w/Z_w) ≃ range(G_w -> Aut(lambda))`. -/
def galInertiaFieldOverDecompositionEquivResidueActionRange_of_finiteDimensional
    [FiniteDimensional K L] (A : _root_.ValuationSubring L) :
    (inertiaFieldOverDecompositionField K A ≃ₐ[decompositionField K A]
        inertiaFieldOverDecompositionField K A) ≃*
      (residueAction K A).range :=
  (decompositionGroupQuotientInertiaEquivGalInertiaFieldOverDecomposition_of_finiteDimensional
    (K := K) A).symm.trans
    (quotientInertiaEquivResidueActionRange (K := K) A)

end ValuationSubring
end HilbertRamification

end
end RamificationTheory

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.DecompositionGroup
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Decomposition-group restriction law

This file gives the three tower-intersection formulas in their common ambient
Galois group.  The decomposition-group statement is formulated for arbitrary
absolute values, including the archimedean case.  The inertia and ramification
statements use valuation subrings and therefore cover the nonarchimedean case
in which those groups are defined.
-/

noncomputable section

universe u v w

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations
open RamificationTheory.HilbertRamification.ValuationSubring

variable (K : Type u) {L : Type w} [Field K] [Field L] [Algebra K L]

/-- The decomposition group of an absolute-value class.  Membership says that pullback by the
automorphism preserves the strict unit ball, equivalently the valuation
class, rather than requiring equality of chosen absolute-value representatives.
-/
def absoluteValueDecompositionGroup (w : AbsoluteValue L ℝ) :
    Subgroup (L ≃ₐ[K] L) where
  carrier := { σ | ∀ x : L, w (σ x) < 1 ↔ w x < 1 }
  one_mem' := by
    intro x
    rfl
  mul_mem' := by
    intro σ τ hσ hτ x
    exact (hσ (τ x)).trans (hτ x)
  inv_mem' := by
    intro σ hσ x
    have h := hσ (σ⁻¹ x)
    simpa using h.symm

@[simp] theorem mem_absoluteValueDecompositionGroup_iff
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    σ ∈ absoluteValueDecompositionGroup K w ↔
      ∀ x : L, w (σ x) < 1 ↔ w x < 1 :=
  Iff.rfl

/-- Membership really is preservation of the absolute-value class: the
pullback absolute value is equivalent to the chosen representative. -/
theorem mem_absoluteValueDecompositionGroup_iff_equivalent
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) :
    σ ∈ absoluteValueDecompositionGroup K w ↔
      LubinTate.Valuations.EquivalentAbsoluteValues
        (w.comp (f := σ.toRingEquiv.toRingHom) σ.injective) w := by
  rw [LubinTate.Valuations.equivalentAbsoluteValues_iff_isEquiv,
    AbsoluteValue.isEquiv_iff_lt_one_iff]
  rfl

/-- The decomposition and inertia definition: on the normalized extension type,
the decomposition group is exactly the stabilizer of the chosen extension
under `w ↦ w ∘ σ`. -/
theorem mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
    {K₀ : Type u} {L₀ : Type w} [Field K₀] [Field L₀] [Algebra K₀ L₀]
    (vK : AbsoluteValue K₀ ℝ) (hvK : vK.IsNontrivial)
    (vL : AbsoluteValueExtension vK L₀) (σ : L₀ ≃ₐ[K₀] L₀) :
    σ ∈ absoluteValueDecompositionGroup K₀ vL.1 ↔
      absoluteValueExtensionConjugate vK vL σ = vL := by
  rw [mem_absoluteValueDecompositionGroup_iff_equivalent]
  change
    LubinTate.Valuations.EquivalentAbsoluteValues
        (absoluteValueExtensionConjugate vK vL σ).1 vL.1 ↔ _
  constructor
  · exact equivalent_exactExtensions_eq vK hvK
      (absoluteValueExtensionConjugate vK vL σ) vL
  · intro h
    rw [h]
    exact LubinTate.Valuations.equivalentAbsoluteValues_refl vL.1

section IntermediateField

variable {M : Type v} [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L]

/-- The scalar-restriction map in the decomposition-group restriction law is the canonical inclusion
`G(L/M) → G(L/K)`. -/
theorem decompositionGroupRestriction_restrictAutomorphismScalars_injective :
    Function.Injective
      (RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
        (K := K) (M := M) (L := L)) := by
  intro σ τ h
  ext x
  exact DFunLike.congr_fun h x

/-- The decomposition-group restriction law, decomposition-group membership form: scalar restriction
does not change the action on the chosen valuation of `L`. -/
theorem decompositionGroupRestriction_mem_absoluteValueDecompositionGroup_restrictScalars_iff
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[M] L) :
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars (K := K) (M := M) σ ∈
        absoluteValueDecompositionGroup K w ↔
      σ ∈ absoluteValueDecompositionGroup M w :=
  Iff.rfl

/-- The decomposition-group restriction law, including the archimedean case:
inside `G(L/K)`, the decomposition group over `M` is
`G_w(L/K) ∩ G(L/M)`. -/
theorem decompositionGroupRestriction_absoluteValueDecompositionGroup_range_eq_inf
    (w : AbsoluteValue L ℝ) :
    Subgroup.map
        (RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars (K := K) (M := M))
        (absoluteValueDecompositionGroup M w) =
      absoluteValueDecompositionGroup K w ⊓
        (RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
          (K := K) (M := M)).range := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact
      ⟨(decompositionGroupRestriction_mem_absoluteValueDecompositionGroup_restrictScalars_iff
          (K := K) (M := M) w τ).mpr hτ,
        ⟨τ, rfl⟩⟩
  · rintro ⟨hσ, τ, rfl⟩
    exact
      ⟨τ,
        (decompositionGroupRestriction_mem_absoluteValueDecompositionGroup_restrictScalars_iff
          (K := K) (M := M) w τ).mp hσ,
        rfl⟩

end IntermediateField

namespace ValuationSubring

section NonarchimedeanIntermediateField

variable {M : Type v} [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L]

/-- The decomposition-group restriction law, ambient-automorphism form:
inside `G(L/K)`, one has `I_w(L/M) = I_w(L/K) ∩ G(L/M)`. -/
theorem decompositionGroupRestriction_inertiaGroupInAut_range_eq_inf
    (A : _root_.ValuationSubring L) :
    Subgroup.map (restrictAutomorphismScalars (K := K) (M := M))
        (inertiaGroupInAut M A) =
      inertiaGroupInAut K A ⊓
        (restrictAutomorphismScalars (K := K) (M := M)).range := by
  ext σ
  constructor
  · rintro ⟨τ, ⟨δ, hδ, rfl⟩, rfl⟩
    refine ⟨?_, ⟨(δ : L ≃ₐ[M] L), rfl⟩⟩
    exact
      ⟨decompositionGroupRestrictScalars (K := K) (M := M) A δ,
        (mem_inertiaGroup_restrictScalars_iff
          (K := K) (M := M) A δ).mpr hδ,
        rfl⟩
  · rintro ⟨hσ, τ, rfl⟩
    rcases hσ with ⟨δ, hδ, hδτ⟩
    let δM : decompositionGroup M A :=
      ⟨τ,
        (mem_decompositionGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp (hδτ ▸ δ.property)⟩
    have hrestrict :
        decompositionGroupRestrictScalars (K := K) (M := M) A δM = δ := by
      apply Subtype.ext
      exact hδτ.symm
    have hδM : δM ∈ inertiaGroup M A :=
      (mem_inertiaGroup_restrictScalars_iff
        (K := K) (M := M) A δM).mp (hrestrict ▸ hδ)
    refine ⟨τ, ?_, rfl⟩
    exact ⟨δM, hδM, rfl⟩

/-- The decomposition-group restriction law, ambient-automorphism form:
inside `G(L/K)`, one has `R_w(L/M) = R_w(L/K) ∩ G(L/M)`. -/
theorem decompositionGroupRestriction_ramificationGroupInAut_range_eq_inf
    (A : _root_.ValuationSubring L) :
    Subgroup.map (restrictAutomorphismScalars (K := K) (M := M))
        (ramificationGroupInAut M A) =
      ramificationGroupInAut K A ⊓
        (restrictAutomorphismScalars (K := K) (M := M)).range := by
  ext σ
  constructor
  · rintro ⟨τ, ⟨ι, hι, rfl⟩, rfl⟩
    refine ⟨?_, ⟨inertiaGroupToAut (K := M) A ι, rfl⟩⟩
    exact
      ⟨inertiaGroupRestrictScalars (K := K) (M := M) A ι,
        (mem_ramificationGroup_restrictScalars_iff
          (K := K) (M := M) A ι).mpr hι,
        rfl⟩
  · rintro ⟨hσ, τ, rfl⟩
    rcases hσ with ⟨ι, hι, hιτ⟩
    let δM : decompositionGroup M A :=
      ⟨τ,
        (mem_decompositionGroup_restrictScalars_iff
          (K := K) (M := M) A τ).mp
            (hιτ ▸ (ι : decompositionGroup K A).property)⟩
    have hrestrictD :
        decompositionGroupRestrictScalars (K := K) (M := M) A δM =
          (ι : decompositionGroup K A) := by
      apply Subtype.ext
      exact hιτ.symm
    have hδM : δM ∈ inertiaGroup M A :=
      (mem_inertiaGroup_restrictScalars_iff
        (K := K) (M := M) A δM).mp (hrestrictD ▸ ι.property)
    let ιM : inertiaGroup M A := ⟨δM, hδM⟩
    have hrestrictI :
        inertiaGroupRestrictScalars (K := K) (M := M) A ιM = ι := by
      apply Subtype.ext
      exact hrestrictD
    have hιM : ιM ∈ ramificationGroup M A :=
      (mem_ramificationGroup_restrictScalars_iff
        (K := K) (M := M) A ιM).mp (hrestrictI ▸ hι)
    refine ⟨τ, ?_, rfl⟩
    exact ⟨ιM, hιM, rfl⟩

end NonarchimedeanIntermediateField

end ValuationSubring

end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.RamificationGroup
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace RamificationTheory

/-!
# Hilbert ramification theory: ramification subgroup source lemmas

This file records the first structural facts about the classical ramification
subgroup `R_w`.  The key point for the later character map
`I_w -> Hom(Delta/Gamma, lambda*)` is that `R_w` is a normal subgroup of
`I_w`, not merely a subgroup.
-/

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- A decomposition-group automorphism preserves the principal unit group of
the valuation subring it stabilizes. -/
theorem decompositionGroup_mapEquiv_mem_principalUnitGroup
    (A : _root_.ValuationSubring L) (τ : decompositionGroup K A)
    {u : Lˣ} (hu : u ∈ A.principalUnitGroup) :
    Units.mapEquiv ((τ : L ≃ₐ[K] L).toMulEquiv) u ∈ A.principalUnitGroup := by
  let uA : A.unitGroup := ⟨u, A.principal_units_le_units hu⟩
  let eA : A ≃+* A := MulSemiringAction.toRingEquiv (decompositionGroup K A) A τ
  let uA' : A.unitGroup :=
    A.unitGroupMulEquiv.symm
      (Units.mapEquiv eA.toMulEquiv (A.unitGroupMulEquiv uA))
  have huKer :
      A.unitGroupMulEquiv uA ∈
        (Units.map (IsLocalRing.residue A).toMonoidHom).ker :=
    (A.coe_mem_principalUnitGroup_iff (x := uA)).mp hu
  have huRes :
      IsLocalRing.residue A (A.unitGroupMulEquiv uA : A) = 1 := by
    have h :=
      congrArg
        (fun z : (IsLocalRing.ResidueField A)ˣ =>
          (z : IsLocalRing.ResidueField A))
        (MonoidHom.mem_ker.mp huKer)
    simpa using h
  have hresMapped :
      Units.map (IsLocalRing.residue A).toMonoidHom
          (Units.mapEquiv eA.toMulEquiv (A.unitGroupMulEquiv uA)) = 1 := by
    ext
    change
      IsLocalRing.residue A
          (MulSemiringAction.toRingEquiv (decompositionGroup K A) A τ
            (A.unitGroupMulEquiv uA : A)) = 1
    calc
      IsLocalRing.residue A
          (MulSemiringAction.toRingEquiv (decompositionGroup K A) A τ
            (A.unitGroupMulEquiv uA : A)) =
          τ • IsLocalRing.residue A (A.unitGroupMulEquiv uA : A) := by
        rw [← IsLocalRing.ResidueField.residue_smul]
        rfl
      _ = τ • (1 : IsLocalRing.ResidueField A) := by
        rw [huRes]
      _ = 1 := by
        simp
  have huA' :
      (uA' : Lˣ) ∈ A.principalUnitGroup := by
    rw [A.coe_mem_principalUnitGroup_iff (x := uA')]
    rw [MonoidHom.mem_ker]
    simpa [uA'] using hresMapped
  have huA'_coe :
      (uA' : Lˣ) =
        Units.mapEquiv ((τ : L ≃ₐ[K] L).toMulEquiv) u := by
    ext
    rfl
  rw [← huA'_coe]
  exact huA'

/-- The normality calculation for the ramification subgroup:
the ramification group is normal in inertia. -/
instance ramificationGroup_normal (A : _root_.ValuationSubring L) :
    (ramificationGroup K A).Normal := by
  refine ⟨?_⟩
  intro σ hσ τ
  rw [mem_ramificationGroup_iff] at hσ ⊢
  intro x
  have hquot :
      automorphismUnitQuotient K A
          (((τ * σ * τ⁻¹ : inertiaGroup K A) : decompositionGroup K A)) x =
        Units.mapEquiv (((τ : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv)
          (automorphismUnitQuotient K A (σ : decompositionGroup K A)
            (Units.mapEquiv
              ((((τ⁻¹ : inertiaGroup K A) : decompositionGroup K A) :
                L ≃ₐ[K] L).toMulEquiv) x)) := by
    ext
    simp [automorphismUnitQuotient, div_eq_mul_inv, mul_assoc]
  rw [hquot]
  exact decompositionGroup_mapEquiv_mem_principalUnitGroup (K := K) A
    (τ : decompositionGroup K A)
    (hσ (Units.mapEquiv
      ((((τ⁻¹ : inertiaGroup K A) : decompositionGroup K A) :
        L ≃ₐ[K] L).toMulEquiv) x))

/-- The inertia group is canonically equivalent to its image in the ambient
`K`-automorphism group. -/
def inertiaGroupEquivInAut
    (A : _root_.ValuationSubring L) :
    inertiaGroup K A ≃* inertiaGroupInAut K A :=
  (inertiaGroup K A).equivMapOfInjective
    (decompositionGroup K A).subtype
    Subtype.coe_injective

/-- The ramification subgroup, viewed as a subgroup of ambient inertia. -/
abbrev ramificationGroupInInertiaAut
    (A : _root_.ValuationSubring L) :
    Subgroup (inertiaGroupInAut K A) :=
  Subgroup.map (inertiaGroupEquivInAut (K := K) A).toMonoidHom
    (ramificationGroup K A)

/-- States the theorem `mem_ramificationGroupInInertiaAut_iff`. -/
@[simp] theorem mem_ramificationGroupInInertiaAut_iff
    (A : _root_.ValuationSubring L) (σ : inertiaGroupInAut K A) :
    σ ∈ ramificationGroupInInertiaAut K A ↔
      ∃ τ : ramificationGroup K A,
        inertiaGroupEquivInAut (K := K) A τ = σ := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨⟨τ, hτ⟩, rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨(τ : inertiaGroup K A), τ.property, rfl⟩

/-- The ambient copy of `R_w` is normal inside the ambient copy of `I_w`. -/
instance ramificationGroupInInertiaAut_normal
    (A : _root_.ValuationSubring L) :
    (ramificationGroupInInertiaAut K A).Normal := by
  let e := inertiaGroupEquivInAut (K := K) A
  simpa [ramificationGroupInInertiaAut, e] using
    (Subgroup.Normal.map (ramificationGroup_normal (K := K) A)
      e.toMonoidHom e.surjective)

/-- The tame-inertia quotient identification source:
transport the quotient `I_w/R_w` to the corresponding quotient of the ambient
automorphism subgroups. -/
def inertiaGroupQuotientRamificationEquivInertiaAutQuotient
    (A : _root_.ValuationSubring L) :
    inertiaGroup K A ⧸ ramificationGroup K A ≃*
      inertiaGroupInAut K A ⧸ ramificationGroupInInertiaAut K A :=
  QuotientGroup.congr
    (ramificationGroup K A)
    (ramificationGroupInInertiaAut K A)
    (inertiaGroupEquivInAut (K := K) A)
    rfl

/-- States the theorem `inertiaGroupQuotientRamificationEquivInertiaAutQuotient_mk`. -/
@[simp] theorem inertiaGroupQuotientRamificationEquivInertiaAutQuotient_mk
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) :
    inertiaGroupQuotientRamificationEquivInertiaAutQuotient
        (K := K) A (QuotientGroup.mk' (ramificationGroup K A) σ) =
      QuotientGroup.mk' (ramificationGroupInInertiaAut K A)
        (inertiaGroupEquivInAut (K := K) A σ) :=
  rfl

end ValuationSubring
end HilbertRamification

end
end RamificationTheory

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.CompleteDVF
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Decomposition and inertia for finite extensions of complete DVFs

For a finite separable extension of complete discretely valued fields, the
extension of the base valuation is unique.  Consequently every
base-field automorphism stabilizes the chosen target valuation ring and the
full Galois group is the decomposition group.  Reduction then gives the
finite Galois exact sequence

`1 -> I(L/K) -> Gal(L/K) -> Gal(k_L/k_K) -> 1`.

The valuation-subring definitions and their ordinary exactness are reused
from `HilbertRamification.ValuationSubring`; this file only supplies the
complete-DVF specialization and the finite-Galois surjectivity theorem.
-/

noncomputable section

open scoped Pointwise

universe u v w x

namespace RamificationTheory.HilbertRamification.CompleteDVF

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

 instance decompositionGroupMulSemiringAction :
    MulSemiringAction
      (ValuationSubring.decompositionGroup K
        target.valuation.valuationSubring)
      target.valuationSubring := by
  change MulSemiringAction
    (target.valuation.valuationSubring.decompositionSubgroup K)
    target.valuation.valuationSubring
  infer_instance

 noncomputable instance decompositionGroupResidueFieldMulSemiringAction :
    MulSemiringAction
      (ValuationSubring.decompositionGroup K
        target.valuation.valuationSubring)
      target.residueField := by
  change MulSemiringAction
    (target.valuation.valuationSubring.decompositionSubgroup K)
    (IsLocalRing.ResidueField target.valuation.valuationSubring)
  infer_instance

private theorem comapValuation_hasExtension
    (sigma : L ≃ₐ[K] L) :
    base.valuation.HasExtension
      (target.valuation.comap (sigma : L →+* L)) where
  val_isEquiv_comap := by
    rw [_root_.Valuation.isEquiv_iff_val_le_one]
    intro a
    simpa [_root_.Valuation.comap, sigma.commutes a] using
      (_root_.Valuation.HasExtension.val_map_le_one_iff
        (vR := base.valuation) (vA := target.valuation) a).symm

section ValuationUniqueness

variable [FiniteDimensional K L]

include base target

private theorem inv_smul_valuationSubring_eq
    [Algebra.IsSeparable K L]
    (sigma : L ≃ₐ[K] L) :
    sigma⁻¹ • target.valuation.valuationSubring =
      target.valuation.valuationSubring := by
  let pulledBack := target.valuation.comap (sigma : L →+* L)
  let : base.valuation.HasExtension pulledBack :=
    comapValuation_hasExtension (base := base) (target := target) sigma
  have hEquiv : target.valuation.IsEquiv pulledBack :=
    (hasUniqueValuationExtension_of_finite_separable base target :
      ValuedExtension.HasUniqueValuationExtension.{u, v, w, x, x}
        (base := base) (target := target)) pulledBack
  have hSubring :
      target.valuation.valuationSubring = pulledBack.valuationSubring :=
    (_root_.Valuation.isEquiv_iff_valuationSubring
      target.valuation pulledBack).1 hEquiv
  have hComap :
      pulledBack.valuationSubring =
        sigma⁻¹ • target.valuation.valuationSubring := by
    ext z
    change target.valuation (sigma z) ≤ 1 ↔
      z ∈ sigma⁻¹ • target.valuation.valuationSubring
    rw [_root_.ValuationSubring.mem_inv_pointwise_smul_iff]
    simp [AlgEquiv.smul_def, _root_.Valuation.mem_valuationSubring_iff]
  exact hComap.symm.trans hSubring.symm

/-- Every automorphism of a finite separable extension of complete DVFs
stabilizes the target valuation ring. -/
theorem automorphism_stabilizes_valuationSubring
    [Algebra.IsSeparable K L]
    (sigma : L ≃ₐ[K] L) :
    sigma • target.valuation.valuationSubring =
      target.valuation.valuationSubring := by
  have hinv := inv_smul_valuationSubring_eq
    (base := base) (target := target) sigma
  calc
    sigma • target.valuation.valuationSubring =
        sigma • (sigma⁻¹ • target.valuation.valuationSubring) := by rw [hinv]
    _ = target.valuation.valuationSubring := by simp [smul_smul]

/-- For a finite separable extension of complete DVFs, the full automorphism
group is canonically the decomposition group of the target valuation ring. -/
def galEquivDecompositionGroup
    [Algebra.IsSeparable K L] :
    (L ≃ₐ[K] L) ≃*
      ValuationSubring.decompositionGroup K
        target.valuation.valuationSubring where
  toFun sigma := ⟨sigma, by
    change sigma • target.valuation.valuationSubring =
      target.valuation.valuationSubring
    exact automorphism_stabilizes_valuationSubring
      (base := base) (target := target) sigma⟩
  invFun sigma := (sigma : L ≃ₐ[K] L)
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; rfl
  map_mul' _ _ := by apply Subtype.ext; rfl

/-- States the theorem `galEquivDecompositionGroup_coe`. -/
@[simp]
theorem galEquivDecompositionGroup_coe
    [Algebra.IsSeparable K L]
    (sigma : L ≃ₐ[K] L) :
    ((galEquivDecompositionGroup (base := base) (target := target) sigma :
        ValuationSubring.decompositionGroup K
      target.valuation.valuationSubring) : L ≃ₐ[K] L) = sigma :=
  rfl

end ValuationUniqueness

/-- Reduction of the decomposition-group action, as automorphisms over the
base residue field. -/
def decompositionResidueAction :
    ValuationSubring.decompositionGroup K
        target.valuation.valuationSubring →*
      (target.residueField ≃ₐ[base.residueField] target.residueField) where
  toFun sigma :=
    { ValuationSubring.residueAction K target.valuation.valuationSubring sigma with
      commutes' := by
        intro z
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
        change
          ValuationSubring.residueAction K target.valuation.valuationSubring sigma
              (IsLocalRing.residue target.valuationSubring
                (algebraMap base.valuationSubring target.valuationSubring a)) =
            IsLocalRing.residue target.valuationSubring
              (algebraMap base.valuationSubring target.valuationSubring a)
        change
          sigma •
              (IsLocalRing.residue target.valuationSubring
                (algebraMap base.valuationSubring target.valuationSubring a)) =
            IsLocalRing.residue target.valuationSubring
              (algebraMap base.valuationSubring target.valuationSubring a)
        change
          IsLocalRing.residue target.valuationSubring
              (sigma •
                algebraMap base.valuationSubring target.valuationSubring a) =
            IsLocalRing.residue target.valuationSubring
              (algebraMap base.valuationSubring target.valuationSubring a)
        congr 1
        apply Subtype.ext
        change
          (sigma : L ≃ₐ[K] L) (algebraMap K L (a : K)) =
            algebraMap K L (a : K)
        exact (sigma : L ≃ₐ[K] L).commutes (a : K) }
  map_one' := by
    apply AlgEquiv.ext
    intro z
    change
      ValuationSubring.residueAction K target.valuation.valuationSubring 1 z =
        (1 : target.residueField ≃ₐ[base.residueField] target.residueField) z
    rw [MonoidHom.map_one]
    exact AlgEquiv.one_apply (R := base.residueField) (A₁ := target.residueField) z
  map_mul' := by
    intro sigma tau
    apply AlgEquiv.ext
    intro z
    change
      ValuationSubring.residueAction K target.valuation.valuationSubring
          (sigma * tau) z =
        (ValuationSubring.residueAction K target.valuation.valuationSubring sigma *
          ValuationSubring.residueAction K target.valuation.valuationSubring tau) z
    rw [MonoidHom.map_mul]

/-- States the theorem `decompositionResidueAction_apply`. -/
@[simp]
theorem decompositionResidueAction_apply
    (sigma : ValuationSubring.decompositionGroup K
      target.valuation.valuationSubring)
    (z : target.residueField) :
    decompositionResidueAction (K := K) (base := base) (target := target) sigma z =
      ValuationSubring.residueAction K
        target.valuation.valuationSubring sigma z :=
  rfl

/-- States the theorem `decompositionResidueAction_algebraMap`. -/
@[simp]
theorem decompositionResidueAction_algebraMap
    (sigma : ValuationSubring.decompositionGroup K
      target.valuation.valuationSubring)
    (z : base.residueField) :
    decompositionResidueAction (K := K) (base := base) (target := target) sigma
        (algebraMap base.residueField target.residueField z) =
      algebraMap base.residueField target.residueField z :=
  (decompositionResidueAction
    (K := K) (base := base) (target := target) sigma).commutes z

/-- The kernel of reduction on the decomposition group is its inertia group. -/
theorem decompositionResidueAction_ker :
    MonoidHom.ker
        (decompositionResidueAction
          (K := K) (base := base) (target := target)) =
      ValuationSubring.inertiaGroup K
        target.valuation.valuationSubring := by
  rw [← ValuationSubring.residueAction_ker
    (K := K) target.valuation.valuationSubring]
  ext sigma
  change
    decompositionResidueAction (K := K) (base := base) (target := target) sigma = 1 ↔
      ValuationSubring.residueAction K
        target.valuation.valuationSubring sigma = 1
  constructor
  · intro h
    apply RingEquiv.ext
    intro z
    have hz := congrArg
      (fun e : target.residueField ≃ₐ[base.residueField] target.residueField => e z) h
    simpa using hz
  · intro h
    apply AlgEquiv.ext
    intro z
    have hz := congrArg
      (fun e : target.residueField ≃+* target.residueField => e z) h
    simpa using hz

omit [base.valuation.HasExtension target.valuation] in
/-- Ideal-theoretic inertia of the target maximal ideal, for the canonical
decomposition-group action on the valuation ring, is the ordinary
valuation-subring inertia group. -/
theorem maximalIdealInertia_eq_decompositionInertia :
    target.maximalIdeal.toAddSubgroup.inertia
        (ValuationSubring.decompositionGroup K
          target.valuation.valuationSubring) =
      ValuationSubring.inertiaGroup K
        target.valuation.valuationSubring := by
  ext sigma
  rw [← ValuationSubring.residueAction_ker
    (K := K) target.valuation.valuationSubring, MonoidHom.mem_ker]
  constructor
  · intro hsigma
    apply RingEquiv.ext
    intro z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    change sigma •
        (IsLocalRing.residue target.valuationSubring a : target.residueField) =
      IsLocalRing.residue target.valuationSubring a
    change
      IsLocalRing.residue target.valuationSubring (sigma • a) =
        IsLocalRing.residue target.valuationSubring a
    rw [ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
    exact hsigma a
  · intro hsigma a
    change sigma • a - a ∈ target.maximalIdeal
    rw [← ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
    have happ := congrArg
      (fun e : target.residueField ≃+* target.residueField =>
        e (IsLocalRing.residue target.valuationSubring a)) hsigma
    change sigma •
        (IsLocalRing.residue target.valuationSubring a : target.residueField) =
      IsLocalRing.residue target.valuationSubring a at happ
    change
      IsLocalRing.residue target.valuationSubring (sigma • a) =
        IsLocalRing.residue target.valuationSubring a at happ
    exact happ

/-- Exactness of inertia inclusion followed by reduction on the decomposition
group. -/
theorem decompositionInertia_mulExact_decompositionResidueAction :
    Function.MulExact
      (ValuationSubring.inertiaGroup K
        target.valuation.valuationSubring).subtype
      (decompositionResidueAction
        (K := K) (base := base) (target := target)) := by
  rw [MonoidHom.mulExact_iff, decompositionResidueAction_ker]
  exact (Subgroup.range_subtype _).symm

section FullGaloisGroup

variable [FiniteDimensional K L]

include base target

/-- The residue action of the full automorphism group, transported through
the canonical identification with the decomposition group. -/
def residueAction
    [Algebra.IsSeparable K L] :
    (L ≃ₐ[K] L) →*
      (target.residueField ≃ₐ[base.residueField] target.residueField) :=
  (decompositionResidueAction
    (K := K) (base := base) (target := target)).comp
    (galEquivDecompositionGroup
      (base := base) (target := target)).toMonoidHom

/-- States the theorem `residueAction_apply`. -/
@[simp]
theorem residueAction_apply
    [Algebra.IsSeparable K L]
    (sigma : L ≃ₐ[K] L) :
    residueAction (K := K) (base := base) (target := target) sigma =
      decompositionResidueAction
        (K := K) (base := base) (target := target)
        (galEquivDecompositionGroup
          (base := base) (target := target) sigma) :=
  rfl

/-- Inertia inside the full Galois group is the inverse image of the ordinary
decomposition-side inertia group. -/
def inertiaGroup
    [Algebra.IsSeparable K L] :
    Subgroup (L ≃ₐ[K] L) :=
  Subgroup.comap
    (galEquivDecompositionGroup
      (base := base) (target := target)).toMonoidHom
    (ValuationSubring.inertiaGroup K
      target.valuation.valuationSubring)

/-- States the theorem `mem_inertiaGroup_iff`. -/
@[simp]
theorem mem_inertiaGroup_iff
    [Algebra.IsSeparable K L]
    (sigma : L ≃ₐ[K] L) :
    sigma ∈ inertiaGroup (K := K) (base := base) (target := target) ↔
      galEquivDecompositionGroup
          (base := base) (target := target) sigma ∈
        ValuationSubring.inertiaGroup K
          target.valuation.valuationSubring :=
  Iff.rfl

/-- Transporting full inertia through `Gal(L/K) ≃ D(L/K)` gives exactly the
ordinary decomposition-side inertia group. -/
theorem inertiaGroup_map_galEquivDecompositionGroup
    [Algebra.IsSeparable K L] :
    Subgroup.map
        (galEquivDecompositionGroup
          (base := base) (target := target)).toMonoidHom
        (inertiaGroup (K := K) (base := base) (target := target)) =
      ValuationSubring.inertiaGroup K
        target.valuation.valuationSubring := by
  ext tau
  constructor
  · rintro ⟨sigma, hsigma, rfl⟩
    exact hsigma
  · intro htau
    refine ⟨(galEquivDecompositionGroup
      (base := base) (target := target)).symm tau, ?_, ?_⟩
    · change galEquivDecompositionGroup
        (base := base) (target := target)
          ((galEquivDecompositionGroup
            (base := base) (target := target)).symm tau) ∈
        ValuationSubring.inertiaGroup K
          target.valuation.valuationSubring
      simpa using htau
    · simp

/-- The kernel of the full residue action is the full inertia group. -/
theorem residueAction_ker
    [Algebra.IsSeparable K L] :
    MonoidHom.ker
        (residueAction (K := K) (base := base) (target := target)) =
      inertiaGroup (K := K) (base := base) (target := target) := by
  ext sigma
  change
    decompositionResidueAction
        (K := K) (base := base) (target := target)
        (galEquivDecompositionGroup
          (base := base) (target := target) sigma) = 1 ↔
      galEquivDecompositionGroup
          (base := base) (target := target) sigma ∈
        ValuationSubring.inertiaGroup K
          target.valuation.valuationSubring
  rw [← decompositionResidueAction_ker
    (K := K) (base := base) (target := target)]
  rfl

/-- Provides the instance `inertiaGroup_normal`. -/
instance inertiaGroup_normal
    [Algebra.IsSeparable K L] :
    (inertiaGroup (K := K) (base := base) (target := target)).Normal := by
  rw [← residueAction_ker]
  infer_instance

/-- Exactness of full inertia inclusion followed by reduction. -/
theorem inertia_mulExact_residueAction
    [Algebra.IsSeparable K L] :
    Function.MulExact
      (inertiaGroup (K := K) (base := base) (target := target)).subtype
      (residueAction (K := K) (base := base) (target := target)) := by
  rw [MonoidHom.mulExact_iff, residueAction_ker]
  exact (Subgroup.range_subtype _).symm

/-- For a finite Galois extension of complete DVFs, reduction of the full
Galois group is onto the residue-field Galois group. -/
theorem residueAction_surjective_of_isGalois
    [IsGalois K L] :
    Function.Surjective
      (residueAction (K := K) (base := base) (target := target)) := by
  let : IsScalarTower base.valuationSubring target.valuationSubring L :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isScalarTower_of_hasExtension
      base.valuation target.valuation
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : MulSemiringAction (L ≃ₐ[K] L) target.valuationSubring := by
    change MulSemiringAction (L ≃ₐ[K] L)
      target.valuation.valuationSubring
    exact MulSemiringAction.compHom
      (R := target.valuation.valuationSubring)
      (galEquivDecompositionGroup
        (base := base) (target := target)).toMonoidHom
  let : SMulDistribClass (L ≃ₐ[K] L) target.valuationSubring L :=
    { smul_distrib_smul := by
        intro sigma r z
        change sigma ((r : L) * z) = sigma (r : L) * sigma z
        rw [map_mul] }
  let : IsGaloisGroup (L ≃ₐ[K] L)
      base.valuationSubring target.valuationSubring :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L)
      base.valuationSubring target.valuationSubring K L
  let : target.maximalIdeal.LiesOver base.maximalIdeal :=
    maximalIdeal_liesOver base target
  intro rho
  rcases Ideal.Quotient.stabilizerHom_surjective
      (G := L ≃ₐ[K] L) base.maximalIdeal target.maximalIdeal rho with
    ⟨sigma, hsigma⟩
  refine ⟨sigma.1, ?_⟩
  rw [← hsigma]
  apply AlgEquiv.ext
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- The decomposition-group residue action is also onto in the finite Galois
case. -/
theorem decompositionResidueAction_surjective_of_isGalois
    [IsGalois K L] :
    Function.Surjective
      (decompositionResidueAction
        (K := K) (base := base) (target := target)) := by
  intro rho
  obtain ⟨sigma, hsigma⟩ :=
    residueAction_surjective_of_isGalois
      (K := K) (base := base) (target := target) rho
  exact ⟨galEquivDecompositionGroup
    (base := base) (target := target) sigma, hsigma⟩

/-- The finite-Galois residue exact sequence in quotient form. -/
def galQuotientInertiaEquivResidueGalois
    [IsGalois K L] :
    (L ≃ₐ[K] L) ⧸
        inertiaGroup (K := K) (base := base) (target := target) ≃*
      (target.residueField ≃ₐ[base.residueField] target.residueField) :=
  (QuotientGroup.quotientMulEquivOfEq
      (residueAction_ker
        (K := K) (base := base) (target := target)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (residueAction (K := K) (base := base) (target := target))
      (residueAction_surjective_of_isGalois
        (K := K) (base := base) (target := target)))

/-- States the theorem `galQuotientInertiaEquivResidueGalois_mk`. -/
@[simp]
theorem galQuotientInertiaEquivResidueGalois_mk
    [IsGalois K L]
    (sigma : L ≃ₐ[K] L) :
    galQuotientInertiaEquivResidueGalois
        (K := K) (base := base) (target := target)
        (QuotientGroup.mk'
          (inertiaGroup (K := K) (base := base) (target := target)) sigma) =
      residueAction (K := K) (base := base) (target := target) sigma := by
  exact residueAction_apply (base := base) (target := target) sigma

end FullGaloisGroup

end RamificationTheory.HilbertRamification.CompleteDVF

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.RamificationCharacterization
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Ramification inside the decomposition group

The principal-unit condition forces trivial residue action, so the
ramification group inside inertia has a canonical image in the
decomposition group.

-/

noncomputable section

universe u v

namespace RamificationTheory
namespace HilbertRamification
namespace ValuationSubring

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The intrinsic principal-unit ramification condition already forces an
element of the decomposition group to lie in inertia. -/
theorem ramificationCondition_mem_inertiaGroup
    (A : _root_.ValuationSubring L) (sigma : decompositionGroup K A)
    (hsigma : ∀ x : Lˣ,
      automorphismUnitQuotient K A sigma x ∈ A.principalUnitGroup) :
    sigma ∈ inertiaGroup K A := by
  rw [← residueAction_ker (K := K) A, MonoidHom.mem_ker]
  ext z
  change sigma • z = z
  induction z using Quotient.inductionOn' with
  | h a =>
      change sigma • IsLocalRing.residue A a = IsLocalRing.residue A a
      rw [← IsLocalRing.ResidueField.residue_smul]
      by_cases ha : (a : L) = 0
      · have ha' : a = 0 := Subtype.ext ha
        subst a
        simp
      · let x : Lˣ := Units.mk0 (a : L) ha
        have hx : A.valuation
            ((automorphismUnitQuotient K A sigma x : L) - 1) < 1 :=
          (A.mem_principalUnitGroup_iff
            (automorphismUnitQuotient K A sigma x)).mp (hsigma x)
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
          A.valuation_lt_one_iff]
        have hfield :
            (((sigma • a - a : A) : A) : L) =
              (a : L) *
                ((automorphismUnitQuotient K A sigma x : L) - 1) := by
          simp [automorphismUnitQuotient, x, div_eq_mul_inv, mul_sub, ha,
            mul_comm]
          rfl
        rw [show ((sigma • a - a : A) : L) =
            (a : L) *
              ((automorphismUnitQuotient K A sigma x : L) - 1) by
          simpa using hfield,
          Valuation.map_mul]
        exact (mul_le_of_le_one_left zero_le
          (A.valuation_le_one a)).trans_lt hx

/-- The ramification group transported from inertia into the decomposition group. -/
abbrev ramificationGroupInDecomposition
    (A : _root_.ValuationSubring L) :
    Subgroup (decompositionGroup K A) :=
  Subgroup.map (inertiaGroup K A).subtype (ramificationGroup K A)
/-- Membership in the transported ramification group is the intrinsic principal-unit condition. -/
@[simp] theorem mem_ramificationGroupInDecomposition_iff
    (A : _root_.ValuationSubring L) (sigma : decompositionGroup K A) :
    sigma ∈ ramificationGroupInDecomposition K A ↔
      ∀ x : Lˣ,
        automorphismUnitQuotient K A sigma x ∈ A.principalUnitGroup := by
  constructor
  · rintro ⟨iota, hiota, rfl⟩
    exact hiota
  · intro hsigma
    have hi : sigma ∈ inertiaGroup K A :=
      ramificationCondition_mem_inertiaGroup (K := K) A sigma hsigma
    exact ⟨⟨sigma, hi⟩, hsigma, rfl⟩

end ValuationSubring
end HilbertRamification
end RamificationTheory
end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.RamificationPrimeToResidueTorsion
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Prime-to-residue torsion in the actual ramification group

A ramification automorphism whose order is nonzero in the residue field is
trivial. For a moved element, divide its successive conjugate differences by
the first nonzero difference. Ramification makes every resulting quotient a
principal unit, whereas their sum vanishes by telescoping. Reduction would
then send the number of terms to zero.

The argument uses the existing ramification subgroup and its principal-unit
condition. It requires no discreteness, Henselianity, or finite extension.
-/

namespace RamificationTheory.HilbertRamification.ValuationSubring

open scoped BigOperators

universe u v

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- An element of the actual ramification group killed by an integer which
is nonzero in the residue field is the identity. -/
theorem ramificationGroup_eq_one_of_pow_eq_one_of_residue_natCast_ne_zero
    (A : _root_.ValuationSubring L) (σ : ramificationGroup K A)
    (n : ℕ) (hn : (n : IsLocalRing.ResidueField A) ≠ 0)
    (hσ : σ ^ n = 1) : σ = 1 := by
  classical
  let ρ : ramificationGroup K A →* (L ≃ₐ[K] L) :=
    (inertiaGroupToAut (K := K) A).comp (ramificationGroup K A).subtype
  have hρ : Function.Injective ρ := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (Subtype.ext hab))
  apply hρ
  rw [map_one]
  apply AlgEquiv.ext
  intro x
  change ρ σ x = x
  by_contra hx
  let γ : L ≃ₐ[K] L := ρ σ
  have hγn : γ ^ n = 1 := by
    rw [← map_pow ρ, hσ, map_one]
  let y : L := γ x - x
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  let q : ℕ → Lˣ := fun i =>
    automorphismUnitQuotient K A
      (((σ ^ i : ramificationGroup K A) : inertiaGroup K A) :
        decompositionGroup K A) (Units.mk0 y hy)
  have hq (i : ℕ) : q i ∈ A.principalUnitGroup :=
    (σ ^ i : ramificationGroup K A).property (Units.mk0 y hy)
  let a : ℕ → A := fun i =>
    A.unitGroupMulEquiv ⟨q i, A.principal_units_le_units (hq i)⟩
  have ha (i : ℕ) : (a i : L) = (γ ^ i) y / y := by
    change ((q i : Lˣ) : L) = (γ ^ i) y / y
    simp only [q, automorphismUnitQuotient, Units.val_div_eq_div_val, Units.val_mk0]
    change ρ (σ ^ i) y / y = (γ ^ i) y / y
    rw [map_pow ρ]
  have hred (i : ℕ) : IsLocalRing.residue A (a i) = 1 := by
    have hker : A.unitGroupMulEquiv
          ⟨q i, A.principal_units_le_units (hq i)⟩ ∈
        (Units.map (IsLocalRing.residue A).toMonoidHom).ker :=
      (A.coe_mem_principalUnitGroup_iff).mp (hq i)
    exact congrArg (fun z : (IsLocalRing.ResidueField A)ˣ =>
      (z : IsLocalRing.ResidueField A)) (MonoidHom.mem_ker.mp hker)
  have horbit (i : ℕ) :
      (γ ^ i) y = (γ ^ (i + 1)) x - (γ ^ i) x := by
    change (γ ^ i).toRingHom.toAddMonoidHom (γ x - x) =
      (γ ^ (i + 1)) x - (γ ^ i) x
    rw [map_sub (γ ^ i).toRingHom.toAddMonoidHom, pow_succ, AlgEquiv.mul_apply]
    rfl
  have htel (m : ℕ) :
      ∑ i ∈ Finset.range m, (γ ^ i) y = (γ ^ m) x - x := by
    calc
      ∑ i ∈ Finset.range m, (γ ^ i) y =
          ∑ i ∈ Finset.range m, ((γ ^ (i + 1)) x - (γ ^ i) x) :=
        Finset.sum_congr rfl (fun i _hi => horbit i)
      _ = (γ ^ m) x - x := by
        rw [Finset.sum_range_sub (fun i : ℕ => (γ ^ i) x) m, pow_zero, AlgEquiv.one_apply]
  have horbitSum : ∑ i ∈ Finset.range n, (γ ^ i) y = 0 := by
    rw [htel, hγn, AlgEquiv.one_apply, sub_self]
  have hsum : ∑ i ∈ Finset.range n, a i = 0 := by
    apply Subtype.ext
    change A.subtype.toAddMonoidHom (∑ i ∈ Finset.range n, a i) =
      A.subtype.toAddMonoidHom 0
    rw [map_sum A.subtype.toAddMonoidHom, map_zero]
    calc
      ∑ i ∈ Finset.range n, A.subtype (a i) =
          ∑ i ∈ Finset.range n, (γ ^ i) y / y :=
        Finset.sum_congr rfl (fun i _hi => ha i)
      _ = (∑ i ∈ Finset.range n, (γ ^ i) y) / y :=
        (Finset.sum_div (Finset.range n) (fun i => (γ ^ i) y) y).symm
      _ = 0 := by rw [horbitSum, zero_div]
  have hredSum : IsLocalRing.residue A (∑ i ∈ Finset.range n, a i) =
      (n : IsLocalRing.ResidueField A) := by
    change (IsLocalRing.residue A).toAddMonoidHom
      (∑ i ∈ Finset.range n, a i) = (n : IsLocalRing.ResidueField A)
    rw [map_sum (IsLocalRing.residue A).toAddMonoidHom]
    calc
      ∑ i ∈ Finset.range n, IsLocalRing.residue A (a i) =
          ∑ i ∈ Finset.range n, (1 : IsLocalRing.ResidueField A) :=
        Finset.sum_congr rfl (fun i _hi => hred i)
      _ = (n : IsLocalRing.ResidueField A) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum, map_zero] at hredSum
  exact hn hredSum.symm

end RamificationTheory.HilbertRamification.ValuationSubring

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.CyclotomicDegreeBound
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Cyclotomic degree bounds for inertia

An inertia group is bounded by the degree of its Galois extension.  An
embedding into a concrete cyclotomic field therefore bounds its cardinality
by Euler's totient.
-/

noncomputable section

namespace HilbertRamification

open Polynomial

/-- The inertia group of a finite Galois extension has cardinality at most
the degree of the extension. -/
theorem natCard_inertiaGroup_le_finrank
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (A : _root_.ValuationSubring E) :
    Nat.card
        (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K A) ≤
      Module.finrank K E := by
  let f :
      RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K A →
        (E ≃ₐ[K] E) :=
    fun σ ↦
      ((σ :
        RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K A) :
        E ≃ₐ[K] E)
  have hf : Function.Injective f := by
    intro σ τ hστ
    apply Subtype.ext
    apply Subtype.ext
    exact hστ
  calc
    Nat.card
        (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K A) ≤
        Nat.card (E ≃ₐ[K] E) :=
      Nat.card_le_card_of_injective f hf
    _ = Module.finrank K E := IsGalois.card_aut_eq_finrank K E

/-- Over a characteristic-zero field, the concrete cyclotomic field of
order `m` has degree at most `φ(m)`. -/
theorem cyclotomicField_finrank_le_totient
    (K : Type*) [Field K] [CharZero K] (m : ℕ) (hm : 0 < m) :
    Module.finrank K (CyclotomicField m K) ≤ Nat.totient m := by
  let : NeZero m := ⟨hm.ne'⟩
  let C := CyclotomicField m K
  let : IsCyclotomicExtension {m} K C :=
    CyclotomicField.isCyclotomicExtension m K
  let : FiniteDimensional K C :=
    IsCyclotomicExtension.finiteDimensional {m} K C
  obtain ⟨ζ, hζ⟩ :=
    (CyclotomicField.isCyclotomicExtension m K).exists_isPrimitiveRoot
      (Set.mem_singleton m) hm.ne'
  have hgen : Algebra.adjoin K ({ζ} : Set C) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have htop : IntermediateField.adjoin K ({ζ} : Set C) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra K ({ζ} : Set C) hgen
  have hroot : Polynomial.aeval ζ (Polynomial.cyclotomic m K) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic, ← Polynomial.IsRoot.def]
    exact hζ.isRoot_cyclotomic hm
  have hdegree :
      (minpoly K ζ).natDegree ≤ (Polynomial.cyclotomic m K).natDegree :=
    Polynomial.natDegree_le_natDegree
      (minpoly.min K ζ (Polynomial.cyclotomic.monic m K) hroot)
  calc
    Module.finrank K (CyclotomicField m K) = Module.finrank K C := rfl
    _ = Module.finrank K (IntermediateField.adjoin K ({ζ} : Set C)) := by
      rw [htop]
      simp
    _ = (minpoly K ζ).natDegree :=
      IntermediateField.adjoin.finrank (IsIntegral.of_finite K ζ)
    _ ≤ (Polynomial.cyclotomic m K).natDegree := hdegree
    _ = Nat.totient m := Polynomial.natDegree_cyclotomic m K

/-- A concrete cyclotomic embedding bounds the inertia cardinality by the
totient of its defining order. -/
theorem natCard_inertiaGroup_le_totient_of_cyclotomicEmbedding
    {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (A : _root_.ValuationSubring E) {m : ℕ} (hm : 0 < m)
    (i : E →ₐ[K] CyclotomicField m K) :
    Nat.card
        (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K A) ≤
      Nat.totient m := by
  let : NeZero m := ⟨hm.ne'⟩
  let : FiniteDimensional K (CyclotomicField m K) :=
    IsCyclotomicExtension.finiteDimensional {m} K (CyclotomicField m K)
  exact (natCard_inertiaGroup_le_finrank A).trans
    ((i.toLinearMap.finrank_le_finrank_of_injective i.injective).trans
      (cyclotomicField_finrank_le_totient K m hm))

end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.BaseChange
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Conjugation and base change

This file proves functoriality of the decomposition, inertia, and
ramification groups under a commutative square of field embeddings.  Only
normality of the lower extension is needed to restrict conjugation to its
Galois group.  The decomposition statement for absolute values includes
the archimedean case; the valuation-subring statements give the three
nonarchimedean homomorphisms.
-/

noncomputable section

universe u v u' v'

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations
open scoped Pointwise

variable {K : Type u} {L : Type v} {K' : Type u'} {L' : Type v'}
variable [Field K] [Field L] [Field K'] [Field L']
variable [Algebra K L] [Algebra K' L']

section GaloisPullback

variable (tauK : K →+* K') (tauL : L →+* L')
variable (hsquare : tauL.comp (algebraMap K L) =
  (algebraMap K' L').comp tauK)
variable [Normal K L]

include hsquare in
 def galoisPullbackElement (sigma : L' ≃ₐ[K'] L') : L ≃ₐ[K] L := by
  letI : Algebra K K' := tauK.toAlgebra
  letI : Algebra K L' := ((algebraMap K' L').comp tauK).toAlgebra
  letI : Algebra L L' := tauL.toAlgebra
  letI : IsScalarTower K K' L' :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K L L' :=
    IsScalarTower.of_algebraMap_eq' (by
      simpa only [RingHom.algebraMap_toAlgebra] using hsquare.symm)
  let tauLK : L →ₐ[K] L' :=
    { tauL with
      commutes' := fun x => by
        exact (congrFun (RingHom.coe_coe tauL) _).trans
          (DFunLike.congr_fun hsquare x) }
  exact
    Normal.algHomEquivAut K L' L
      ((sigma.restrictScalars K).toAlgHom.comp
        tauLK)

 theorem galoisPullbackElement_commutes
    (sigma : L' ≃ₐ[K'] L') (x : L) :
    tauL (galoisPullbackElement tauK tauL hsquare sigma x) =
      sigma (tauL x) := by
  let : Algebra K K' := tauK.toAlgebra
  let : Algebra K L' := ((algebraMap K' L').comp tauK).toAlgebra
  let : Algebra L L' := tauL.toAlgebra
  let : IsScalarTower K K' L' :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K L L' :=
    IsScalarTower.of_algebraMap_eq' (by
      simpa only [RingHom.algebraMap_toAlgebra] using hsquare.symm)
  let tauLK : L →ₐ[K] L' :=
    { tauL with
      commutes' := fun y => by
        exact (congrFun (RingHom.coe_coe tauL) _).trans
          (DFunLike.congr_fun hsquare y) }
  change algebraMap L L'
      (galoisPullbackElement tauK tauL hsquare sigma x) = _
  change algebraMap L L'
      ((((sigma.restrictScalars K).toAlgHom.comp tauLK).restrictNormal' L) x) = _
  rw [show
      (((sigma.restrictScalars K).toAlgHom.comp tauLK).restrictNormal' L) x =
        (((sigma.restrictScalars K).toAlgHom.comp tauLK).restrictNormal L) x by
      apply congrFun
      exact AlgEquiv.coe_ofBijective _ _]
  rw [AlgHom.restrictNormal_commutes]
  rfl

include hsquare in
/-- The conjugation and base-change law: conjugation along a commutative
square restricts to a homomorphism on Galois groups. -/
def galoisPullback_galoisPullback : (L' ≃ₐ[K'] L') →* (L ≃ₐ[K] L) where
  toFun := galoisPullbackElement tauK tauL hsquare
  map_one' := by
    ext x
    apply tauL.injective
    rw [galoisPullbackElement_commutes]
    simp
  map_mul' sigma rho := by
    ext x
    apply tauL.injective
    rw [galoisPullbackElement_commutes]
    change sigma (rho (tauL x)) =
      tauL (galoisPullbackElement tauK tauL hsquare sigma
        (galoisPullbackElement tauK tauL hsquare rho x))
    rw [galoisPullbackElement_commutes, galoisPullbackElement_commutes]

/-- The defining equation `tauL (tau^* sigma x) = sigma (tauL x)`. -/
@[simp] theorem galoisPullback_galoisPullback_commutes
    (sigma : L' ≃ₐ[K'] L') (x : L) :
    tauL (galoisPullback_galoisPullback tauK tauL hsquare sigma x) =
      sigma (tauL x) :=
  galoisPullbackElement_commutes tauK tauL hsquare sigma x

include hsquare in
/-- The conjugation and base-change law, including the archimedean case: the pullback on Galois
groups sends the decomposition group of `w'` to the decomposition group of
the pulled-back absolute value. -/
def galoisPullback_absoluteValueDecompositionGroupMap (w' : AbsoluteValue L' ℝ) :
    absoluteValueDecompositionGroup K' w' →*
      absoluteValueDecompositionGroup K (w'.comp (f := tauL) tauL.injective) where
  toFun sigma :=
    ⟨galoisPullback_galoisPullback tauK tauL hsquare (sigma : L' ≃ₐ[K'] L'), by
      intro x
      change w' (tauL
          (galoisPullback_galoisPullback tauK tauL hsquare
            (sigma : L' ≃ₐ[K'] L') x)) < 1 ↔
        w' (tauL x) < 1
      rw [galoisPullback_galoisPullback_commutes]
      exact sigma.property (tauL x)⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (galoisPullback_galoisPullback tauK tauL hsquare)
  map_mul' sigma rho := by
    apply Subtype.ext
    exact map_mul (galoisPullback_galoisPullback tauK tauL hsquare)
      (sigma : L' ≃ₐ[K'] L') (rho : L' ≃ₐ[K'] L')

namespace ValuationSubring

open RamificationTheory.HilbertRamification.ValuationSubring

variable (A' : _root_.ValuationSubring L')

 abbrev pulledValuationSubring : _root_.ValuationSubring L :=
  A'.comap tauL

 theorem mem_nonunits_pulled_iff (x : L) :
    x ∈ (pulledValuationSubring tauL A').nonunits ↔
      tauL x ∈ A'.nonunits := by
  rw [_root_.ValuationSubring.mem_nonunits_iff_or,
    _root_.ValuationSubring.mem_nonunits_iff_or]
  constructor
  · rintro (rfl | hx)
    · exact Or.inl (map_zero tauL)
    · exact Or.inr (by
        simpa only [map_inv₀, _root_.ValuationSubring.mem_comap] using hx)
  · rintro (hx | hx)
    · exact Or.inl (tauL.injective (by simpa using hx))
    · exact Or.inr (by
        simpa only [map_inv₀, _root_.ValuationSubring.mem_comap] using hx)

private theorem units_map_mem_principalUnitGroup_iff (x : Lˣ) :
    Units.map tauL x ∈ A'.principalUnitGroup ↔
      x ∈ (pulledValuationSubring tauL A').principalUnitGroup := by
  rw [_root_.ValuationSubring.mem_principalUnitGroup_iff,
    _root_.ValuationSubring.mem_principalUnitGroup_iff]
  have h := (mem_nonunits_pulled_iff tauL A' ((x : L) - 1)).symm
  have hcoe :
      (↑(Units.map (tauL : L →* L') x) : L') = tauL (x : L) :=
    (Units.coe_map (tauL : L →* L') x).trans
      (congrFun (RingHom.coe_coe tauL) _)
  rw [hcoe]
  simpa only [_root_.ValuationSubring.mem_nonunits_iff, map_sub, map_one] using h

 theorem baseChange_mem_inertiaGroup_iff_sub_mem_nonunits
    {F : Type*} {E : Type*} [Field F] [Field E] [Algebra F E]
    (A : _root_.ValuationSubring E) (sigma : decompositionGroup F A) :
    sigma ∈ inertiaGroup F A ↔
      ∀ x : A,
        ((sigma : E ≃ₐ[F] E) (x : E) - (x : E)) ∈ A.nonunits := by
  change residueAction F A sigma = 1 ↔ _
  constructor
  · intro hsigma x
    have happ := congrArg
      (fun e : IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A =>
        e (IsLocalRing.residue A x)) hsigma
    change sigma • (IsLocalRing.residue A x) =
      IsLocalRing.residue A x at happ
    rw [← IsLocalRing.ResidueField.residue_smul,
      ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
      at happ
    exact A.coe_mem_nonunits_iff.mpr happ
  · intro hsigma
    apply RingEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    change sigma • (IsLocalRing.residue A x) =
      IsLocalRing.residue A x
    rw [← IsLocalRing.ResidueField.residue_smul,
      ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
    exact A.coe_mem_nonunits_iff.mp (hsigma x)

include hsquare in
/-- The conjugation and base-change law in the valuation-subring model: decomposition groups map
under pullback along the commutative square. -/
def galoisPullback_decompositionGroupMap :
    decompositionGroup K' A' →*
      decompositionGroup K (pulledValuationSubring tauL A') where
  toFun sigma :=
    ⟨galoisPullback_galoisPullback tauK tauL hsquare (sigma : L' ≃ₐ[K'] L'), by
      ext x
      rw [_root_.ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      change tauL
          ((galoisPullback_galoisPullback tauK tauL hsquare
            (sigma : L' ≃ₐ[K'] L'))⁻¹ x) ∈ A' ↔
        tauL x ∈ A'
      have hinv := galoisPullback_galoisPullback_commutes
        tauK tauL hsquare ((sigma : L' ≃ₐ[K'] L')⁻¹) x
      rw [← map_inv, hinv]
      have hsigma : (sigma : L' ≃ₐ[K'] L') • A' = A' := sigma.property
      have hmem :=
        congrArg (fun B : _root_.ValuationSubring L' => tauL x ∈ B) hsigma
      simp only [_root_.ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        AlgEquiv.smul_def] at hmem
      exact ⟨fun h => hmem.mp h, fun h => hmem.symm.mp h⟩⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (galoisPullback_galoisPullback tauK tauL hsquare)
  map_mul' sigma rho := by
    apply Subtype.ext
    exact map_mul (galoisPullback_galoisPullback tauK tauL hsquare)
      (sigma : L' ≃ₐ[K'] L') (rho : L' ≃ₐ[K'] L')

 theorem decompositionGroupMap_commutes
    (sigma : decompositionGroup K' A') (x : L) :
    tauL ((((galoisPullback_decompositionGroupMap tauK tauL hsquare A' sigma :
      decompositionGroup K (pulledValuationSubring tauL A')) :
        L ≃ₐ[K] L) x)) =
      (sigma : L' ≃ₐ[K'] L') (tauL x) :=
  galoisPullback_galoisPullback_commutes tauK tauL hsquare
    (sigma : L' ≃ₐ[K'] L') x

include hsquare in
/-- The conjugation and base-change law in the valuation-subring model: inertia groups map under
pullback along the commutative square. -/
def galoisPullback_inertiaGroupMap :
    inertiaGroup K' A' →*
      inertiaGroup K (pulledValuationSubring tauL A') where
  toFun sigma := by
    let delta := galoisPullback_decompositionGroupMap tauK tauL hsquare A'
      (sigma : decompositionGroup K' A')
    refine ⟨delta, ?_⟩
    rw [baseChange_mem_inertiaGroup_iff_sub_mem_nonunits]
    intro x
    rw [mem_nonunits_pulled_iff]
    rw [map_sub, decompositionGroupMap_commutes]
    exact (baseChange_mem_inertiaGroup_iff_sub_mem_nonunits A'
      (sigma : decompositionGroup K' A')).mp sigma.property
      ⟨tauL (x : L), x.property⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (galoisPullback_decompositionGroupMap tauK tauL hsquare A')
  map_mul' sigma rho := by
    apply Subtype.ext
    exact map_mul (galoisPullback_decompositionGroupMap tauK tauL hsquare A')
      (sigma : decompositionGroup K' A') (rho : decompositionGroup K' A')

private theorem inertiaGroupMap_commutes
    (sigma : inertiaGroup K' A') (x : L) :
    tauL (((((galoisPullback_inertiaGroupMap tauK tauL hsquare A' sigma :
      inertiaGroup K (pulledValuationSubring tauL A')) :
        decompositionGroup K (pulledValuationSubring tauL A')) :
          L ≃ₐ[K] L) x)) =
      (((sigma : inertiaGroup K' A') : decompositionGroup K' A') :
        L' ≃ₐ[K'] L') (tauL x) := by
  simpa [galoisPullback_inertiaGroupMap] using
    decompositionGroupMap_commutes tauK tauL hsquare A'
      (sigma : decompositionGroup K' A') x

private theorem automorphismUnitQuotient_map
    (sigma : inertiaGroup K' A') (x : Lˣ) :
    Units.map tauL
        (automorphismUnitQuotient K (pulledValuationSubring tauL A')
          ((galoisPullback_inertiaGroupMap tauK tauL hsquare A' sigma :
            inertiaGroup K (pulledValuationSubring tauL A')) :
              decompositionGroup K (pulledValuationSubring tauL A')) x) =
      automorphismUnitQuotient K' A'
        (sigma : decompositionGroup K' A') (Units.map tauL x) := by
  ext
  simp [automorphismUnitQuotient, inertiaGroupMap_commutes]

 theorem ramificationPredicate_map
    (sigma : inertiaGroup K' A')
    (hsigma : ∀ y : L'ˣ,
      automorphismUnitQuotient K' A' (sigma : decompositionGroup K' A') y ∈
        A'.principalUnitGroup) :
    ∀ x : Lˣ,
    automorphismUnitQuotient K (pulledValuationSubring tauL A')
        ((galoisPullback_inertiaGroupMap tauK tauL hsquare A' sigma :
          inertiaGroup K (pulledValuationSubring tauL A')) :
            decompositionGroup K (pulledValuationSubring tauL A')) x ∈
      (pulledValuationSubring tauL A').principalUnitGroup := by
  intro x
  specialize hsigma (Units.map tauL x)
  rw [← units_map_mem_principalUnitGroup_iff tauL A']
  rw [automorphismUnitQuotient_map]
  exact hsigma

include hsquare in
/-- The conjugation and base-change law in the valuation-subring model: ramification groups map
under pullback along the commutative square. -/
def galoisPullback_ramificationGroupMap :
    ramificationGroup K' A' →*
      ramificationGroup K (pulledValuationSubring tauL A') :=
  ((galoisPullback_inertiaGroupMap tauK tauL hsquare A').domRestrict
      (ramificationGroup K' A')).codRestrict
    (ramificationGroup K (pulledValuationSubring tauL A'))
    (fun sigma => by
      change ∀ x : Lˣ,
        automorphismUnitQuotient K (pulledValuationSubring tauL A')
            ((galoisPullback_inertiaGroupMap tauK tauL hsquare A'
              (sigma : inertiaGroup K' A') :
                inertiaGroup K (pulledValuationSubring tauL A')) :
                  decompositionGroup K (pulledValuationSubring tauL A')) x ∈
          (pulledValuationSubring tauL A').principalUnitGroup
      apply ramificationPredicate_map tauK tauL hsquare A'
      have hsigma := sigma.property
      change ∀ y : L'ˣ,
        automorphismUnitQuotient K' A'
            ((sigma : inertiaGroup K' A') : decompositionGroup K' A') y ∈
          A'.principalUnitGroup at hsigma
      exact hsigma)

end ValuationSubring

end GaloisPullback

end HilbertRamification

end

end
