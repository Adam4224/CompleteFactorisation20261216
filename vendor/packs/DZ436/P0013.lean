-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import DZ436.P0009
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.ResidueField
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace ValuationTheory

/-!
# Residue-field API for local maps

This file adds reusable local-ring residue-field lemmas that are used by the
Henselian and unramified parts of the DVF library.  It keeps mathlib's
`IsLocalRing.ResidueField.map` and `IsLocalRing.residue` as the primary
objects.
-/

noncomputable section

universe u v w

namespace DiscreteValuationField
namespace ResidueField

variable {R : Type u} {S : Type v} {T : Type w}

section LocalRing

variable [CommRing R] [IsLocalRing R]

/-- Equality in the residue field is equality modulo the maximal ideal. -/
theorem residue_eq_residue_iff_sub_mem_maximalIdeal (x y : R) :
    IsLocalRing.residue R x = IsLocalRing.residue R y ↔
      x - y ∈ IsLocalRing.maximalIdeal R := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]

/-- The residue of a difference is zero exactly when the two residues are
equal. -/
theorem residue_sub_eq_zero_iff (x y : R) :
    IsLocalRing.residue R (x - y) = 0 ↔
      IsLocalRing.residue R x = IsLocalRing.residue R y := by
  rw [IsLocalRing.residue_eq_zero_iff,
    residue_eq_residue_iff_sub_mem_maximalIdeal]

end LocalRing

section FieldLift

variable [CommRing R] [IsLocalRing R] [Field S]
variable (f : R →+* S) [IsLocalHom f]

/-- The map from the residue field induced by a local homomorphism to a field is
uniquely characterized by its composite with the residue map. -/
theorem lift_eq_of_comp_residue_eq
    (g : IsLocalRing.ResidueField R →+* S)
    (hg : g.comp (IsLocalRing.residue R) = f) :
    g = IsLocalRing.ResidueField.lift f := by
  ext x
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  have hr := congr_arg (fun h : R →+* S => h r) hg
  simpa [RingHom.comp_apply, IsLocalRing.ResidueField.lift_residue_apply] using hr

end FieldLift

section LocalHom

variable [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable (f : R →+* S) [IsLocalHom f]

/-- A local homomorphism pulls back the target maximal ideal to the source
maximal ideal. -/
theorem comap_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal S).comap f = IsLocalRing.maximalIdeal R :=
  IsLocalRing.maximalIdeal_comap f

/-- A local homomorphism induces an injective map on residue fields. -/
theorem map_injective :
    Function.Injective (IsLocalRing.ResidueField.map f) := by
  intro x y hxy
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective y
  rw [IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.map_residue] at hxy
  rw [residue_eq_residue_iff_sub_mem_maximalIdeal]
  have hsubS : f (r - s) ∈ IsLocalRing.maximalIdeal S := by
    rw [map_sub]
    exact
      (residue_eq_residue_iff_sub_mem_maximalIdeal
        (R := S) (f r) (f s)).1 hxy
  have hpre : r - s ∈ (IsLocalRing.maximalIdeal S).comap f := hsubS
  rwa [comap_maximalIdeal_eq f] at hpre

/-- A residue-field map induced by a local homomorphism has trivial kernel. -/
theorem map_eq_zero_iff (x : IsLocalRing.ResidueField R) :
    IsLocalRing.ResidueField.map f x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    exact map_injective f (by simpa using hx)
  · intro hx
    rw [hx, map_zero]

/-- Equality can be checked after applying the residue-field map induced by a
local homomorphism. -/
theorem map_eq_map_iff (x y : IsLocalRing.ResidueField R) :
    IsLocalRing.ResidueField.map f x = IsLocalRing.ResidueField.map f y ↔
      x = y := by
  constructor
  · intro hxy
    exact map_injective f hxy
  · intro h
    rw [h]

/-- The residue-field isomorphism induced by a surjective residue-field map
coming from a local homomorphism. -/
noncomputable def ringEquivOfSurjective
    (hsurj : Function.Surjective (IsLocalRing.ResidueField.map f)) :
    IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S :=
  RingEquiv.ofBijective (IsLocalRing.ResidueField.map f)
    ⟨map_injective f, hsurj⟩

/-- The residue-ring equivalence induced by a surjective map evaluates by that map. -/
@[simp]
theorem ringEquivOfSurjective_apply
    (hsurj : Function.Surjective (IsLocalRing.ResidueField.map f))
    (x : IsLocalRing.ResidueField R) :
    ringEquivOfSurjective f hsurj x =
      IsLocalRing.ResidueField.map f x :=
  rfl

/-- A local homomorphism preserves and reflects zero residues. -/
theorem residue_map_eq_zero_iff (x : R) :
    IsLocalRing.residue S (f x) = 0 ↔ IsLocalRing.residue R x = 0 := by
  rw [← IsLocalRing.ResidueField.map_residue f x]
  exact map_eq_zero_iff f (IsLocalRing.residue R x)

/-- A local homomorphism preserves and reflects equality of residues. -/
theorem residue_map_eq_iff (x y : R) :
    IsLocalRing.residue S (f x) = IsLocalRing.residue S (f y) ↔
      IsLocalRing.residue R x = IsLocalRing.residue R y := by
  simpa [IsLocalRing.ResidueField.map_residue f] using
    map_eq_map_iff f (IsLocalRing.residue R x) (IsLocalRing.residue R y)

/-- A mapped residue class equals a target residue class exactly when their
chosen representatives are congruent modulo the target maximal ideal. -/
theorem map_residue_eq_residue_iff_sub_mem_maximalIdeal (x : R) (y : S) :
    IsLocalRing.ResidueField.map f (IsLocalRing.residue R x) =
        IsLocalRing.residue S y ↔
      f x - y ∈ IsLocalRing.maximalIdeal S := by
  simpa [IsLocalRing.ResidueField.map_residue f x] using
    residue_eq_residue_iff_sub_mem_maximalIdeal (R := S) (f x) y

/-- Target residue equality with a mapped residue class, in the opposite
orientation, is also equality modulo the target maximal ideal. -/
theorem residue_eq_map_residue_iff_sub_mem_maximalIdeal (y : S) (x : R) :
    IsLocalRing.residue S y =
        IsLocalRing.ResidueField.map f (IsLocalRing.residue R x) ↔
      y - f x ∈ IsLocalRing.maximalIdeal S := by
  simpa [IsLocalRing.ResidueField.map_residue f x] using
    residue_eq_residue_iff_sub_mem_maximalIdeal (R := S) y (f x)

end LocalHom

section Algebra

variable [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable [Algebra R S] [IsLocalHom (algebraMap R S)]

/-- For a local algebra map, mathlib's residue-field algebra map agrees with
the residue-field map induced by the structure homomorphism. -/
theorem algebraMap_eq_map_algebraMap :
    algebraMap (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField S) =
      IsLocalRing.ResidueField.map (algebraMap R S) := by
  ext x
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  simp [IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.algebraMap_residue]

/-- The residue-field map induced by a local algebra map is injective. -/
theorem map_algebraMap_injective :
    Function.Injective
      (IsLocalRing.ResidueField.map (algebraMap R S)) :=
  map_injective (algebraMap R S)

/-- The residue-field map induced by a local algebra map has trivial
kernel. -/
theorem map_algebraMap_eq_zero_iff (x : IsLocalRing.ResidueField R) :
    IsLocalRing.ResidueField.map (algebraMap R S) x = 0 ↔ x = 0 :=
  map_eq_zero_iff (algebraMap R S) x

/-- A local algebra map preserves and reflects zero residues. -/
theorem residue_algebraMap_eq_zero_iff (x : R) :
    IsLocalRing.residue S (algebraMap R S x) = 0 ↔
      IsLocalRing.residue R x = 0 :=
  residue_map_eq_zero_iff (algebraMap R S) x

/-- A local algebra map preserves and reflects equality of residues. -/
theorem residue_algebraMap_eq_iff (x y : R) :
    IsLocalRing.residue S (algebraMap R S x) =
        IsLocalRing.residue S (algebraMap R S y) ↔
      IsLocalRing.residue R x = IsLocalRing.residue R y :=
  residue_map_eq_iff (algebraMap R S) x y

/-- The residue-field algebra map sends the residue of `x` to the residue of
`y` exactly when `algebraMap R S x` and `y` are congruent modulo the target
maximal ideal. -/
theorem algebraMap_residue_eq_residue_iff_sub_mem_maximalIdeal
    (x : R) (y : S) :
    algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)
        (IsLocalRing.residue R x) = IsLocalRing.residue S y ↔
      algebraMap R S x - y ∈ IsLocalRing.maximalIdeal S := by
  rw [algebraMap_eq_map_algebraMap]
  exact map_residue_eq_residue_iff_sub_mem_maximalIdeal (algebraMap R S) x y

end Algebra

section AlgEquiv

variable [CommRing T] [IsLocalRing T]
variable [CommRing R] [IsLocalRing R] [Algebra T R]
variable [CommRing S] [IsLocalRing S] [Algebra T S]
variable [IsLocalHom (algebraMap T R)] [IsLocalHom (algebraMap T S)]

/-- A local algebra equivalence induces an algebra equivalence on residue
fields over the base residue field. -/
noncomputable def algEquivOfAlgEquiv
    (e : R ≃ₐ[T] S) :
    IsLocalRing.ResidueField R ≃ₐ[IsLocalRing.ResidueField T]
      IsLocalRing.ResidueField S := by
  letI : IsLocalHom (e.toRingEquiv : R →+* S) :=
    IsLocalHom.of_surjective (e.toRingEquiv : R →+* S) e.surjective
  letI : IsLocalHom (e.symm.toRingEquiv : S →+* R) :=
    IsLocalHom.of_surjective (e.symm.toRingEquiv : S →+* R) e.symm.surjective
  exact
    { IsLocalRing.ResidueField.mapEquiv e.toRingEquiv with
      commutes' := by
        intro x
        obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective x
        simp [IsLocalRing.ResidueField.algebraMap_residue,
          IsLocalRing.ResidueField.map_residue, e.commutes t] }

/-- The residue-field equivalence induced by an algebra equivalence acts through
residue representatives. -/
@[simp]
theorem algEquivOfAlgEquiv_apply
    (e : R ≃ₐ[T] S)
    (x : IsLocalRing.ResidueField R) :
    algEquivOfAlgEquiv e x =
      IsLocalRing.ResidueField.map e.toRingEquiv x :=
  rfl

/-- The induced residue algebra equivalence agrees with the canonical quotient-map equivalence. -/
theorem algEquivOfAlgEquiv_apply_eq_mapEquiv
    (e : R ≃ₐ[T] S)
    (x : IsLocalRing.ResidueField R) :
    algEquivOfAlgEquiv e x =
      IsLocalRing.ResidueField.mapEquiv e.toRingEquiv x :=
  rfl

/-- The inverse induced residue equivalence agrees with the inverse quotient-map equivalence. -/
theorem algEquivOfAlgEquiv_symm_apply_eq_mapEquiv
    (e : R ≃ₐ[T] S)
    (x : IsLocalRing.ResidueField S) :
    (algEquivOfAlgEquiv e).symm x =
      IsLocalRing.ResidueField.mapEquiv e.symm.toRingEquiv x :=
  rfl

/-- The induced residue equivalence sends the residue of an integral element to
its transported residue. -/
@[simp]
theorem algEquivOfAlgEquiv_apply_residue
    (e : R ≃ₐ[T] S) (x : R) :
    algEquivOfAlgEquiv e (IsLocalRing.residue R x) =
      IsLocalRing.residue S (e x) := by
  let : IsLocalHom (e.toRingEquiv : R →+* S) :=
    IsLocalHom.of_surjective (e.toRingEquiv : R →+* S) e.surjective
  change IsLocalRing.ResidueField.map e.toRingEquiv
      (IsLocalRing.residue R x) = IsLocalRing.residue S (e x)
  rfl

/-- The inverse induced residue equivalence sends residues back along the inverse
algebra equivalence. -/
@[simp]
theorem algEquivOfAlgEquiv_symm_apply_residue
    (e : R ≃ₐ[T] S) (x : S) :
    (algEquivOfAlgEquiv e).symm (IsLocalRing.residue S x) =
      IsLocalRing.residue R (e.symm x) := by
  let : IsLocalHom (e.symm.toRingEquiv : S →+* R) :=
    IsLocalHom.of_surjective (e.symm.toRingEquiv : S →+* R) e.symm.surjective
  rw [algEquivOfAlgEquiv_symm_apply_eq_mapEquiv]
  change IsLocalRing.ResidueField.map e.symm.toRingEquiv
      (IsLocalRing.residue S x) = IsLocalRing.residue R (e.symm x)
  rfl

/-- Passing to residue fields commutes with inversion of algebra equivalences. -/
@[simp]
theorem algEquivOfAlgEquiv_symm
    (e : R ≃ₐ[T] S) :
    (algEquivOfAlgEquiv e).symm = algEquivOfAlgEquiv e.symm := by
  ext x
  rfl

/-- The identity algebra equivalence induces the identity on residue fields. -/
@[simp]
theorem algEquivOfAlgEquiv_refl :
    algEquivOfAlgEquiv (AlgEquiv.refl : R ≃ₐ[T] R) =
      (AlgEquiv.refl :
        IsLocalRing.ResidueField R ≃ₐ[IsLocalRing.ResidueField T]
          IsLocalRing.ResidueField R) := by
  ext x
  simp [algEquivOfAlgEquiv]

/-- Residue-field equivalences respect composition of algebra equivalences. -/
@[simp]
theorem algEquivOfAlgEquiv_trans
    {U : Type*} [CommRing U] [IsLocalRing U] [Algebra T U]
    [IsLocalHom (algebraMap T U)]
    (eRS : R ≃ₐ[T] S) (eSU : S ≃ₐ[T] U) :
    (algEquivOfAlgEquiv eRS).trans (algEquivOfAlgEquiv eSU) =
      algEquivOfAlgEquiv (eRS.trans eSU) := by
  ext x
  rw [algEquivOfAlgEquiv]
  exact congr_arg (fun f => f x)
    (IsLocalRing.ResidueField.mapEquiv_trans
      eRS.toRingEquiv eSU.toRingEquiv).symm

end AlgEquiv

end ResidueField
end DiscreteValuationField

end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.Extensions
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

namespace ValuationTheory

/-!
# Finite extensions of discretely valued fields

The extension relation is ambient data: an algebra, finite-dimensionality, and
mathlib's `Valuation.HasExtension` property.  There is deliberately no
proof-irrelevant marker object.  All invariants and maps are defined once for
`DVF` values and can therefore be used unchanged for Henselian and complete
discretely valued fields through their canonical `toDVF` projections.
-/

noncomputable section

universe u v w x

namespace DiscreteValuationField
namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]
variable (base : DVF.{u, v} K) (target : DVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

/-- The field degree of a finite valued extension. -/
def degree (_base : DVF.{u, v} K) (_target : DVF.{w, x} L) : ℕ :=
  Module.finrank K L

omit [FiniteDimensional K L]
    [base.valuation.HasExtension target.valuation] in
/-- The degree of a finite extension of discrete valuation fields is its linear `finrank`. -/
@[simp] theorem degree_eq_finrank :
    degree base target = Module.finrank K L :=
  rfl

/-- The canonical ramification index of the target maximal ideal over the
base maximal ideal. -/
noncomputable def ramificationIndex : ℕ :=
  Ideal.ramificationIdx'
    (base.maximalIdeal : Ideal base.valuationSubring)
    (target.maximalIdeal : Ideal target.valuationSubring)

/-- The canonical residue degree of the target maximal ideal over the base
maximal ideal. -/
noncomputable def residueDegree : ℕ :=
  (target.maximalIdeal : Ideal target.valuationSubring).inertiaDeg
    base.valuationSubring

/-- The induced map between valuation subrings. -/
def integerMap :
    base.valuationSubring →+* target.valuationSubring :=
  algebraMap base.valuationSubring target.valuationSubring

omit [FiniteDimensional K L] in
/-- The induced map between valuation subrings is injective. -/
theorem integerMap_injective :
    Function.Injective (integerMap base target) := by
  change Function.Injective
    (algebraMap base.valuation.valuationSubring
      target.valuation.valuationSubring)
  exact _root_.Valuation.HasExtension.algebraMap_injective
    (vK := base.valuation) (vA := target.valuation)

omit [FiniteDimensional K L] in
/-- The valuation-subring map evaluates through the ambient algebra map. -/
@[simp] theorem integerMap_apply (a : base.valuationSubring) :
    (((integerMap base target) a : target.valuationSubring) : L) =
      algebraMap K L (a : K) := by
  change ((algebraMap base.valuation.valuationSubring
    target.valuation.valuationSubring) a : L) = algebraMap K L (a : K)
  rfl

omit [FiniteDimensional K L] in
/-- Elementwise form of valuation-ring pullback along the field algebra map. -/
theorem algebraMap_mem_valuationSubring_iff (a : K) :
    algebraMap K L a ∈ target.valuation.valuationSubring ↔
      a ∈ base.valuation.valuationSubring := by
  rw [target.mem_valuationSubring_iff, base.mem_valuationSubring_iff]
  exact _root_.Valuation.HasExtension.val_map_le_one_iff
    (vR := base.valuation) (vA := target.valuation) a

omit [FiniteDimensional K L] in
/-- Maximal-ideal membership is reflected by a valued extension. -/
theorem integerMap_mem_maximalIdeal_iff (a : base.valuationSubring) :
    integerMap base target a ∈ target.maximalIdeal ↔
      a ∈ base.maximalIdeal := by
  rw [target.mem_maximalIdeal_iff (integerMap base target a),
    base.mem_maximalIdeal_iff a, integerMap_apply base target a]
  exact _root_.Valuation.HasExtension.val_map_lt_one_iff
    (vR := base.valuation) (vA := target.valuation) (a : K)

omit [FiniteDimensional K L] in
/-- Nonmembership in the maximal ideal is reflected by a valued extension. -/
theorem integerMap_not_mem_maximalIdeal_iff (a : base.valuationSubring) :
    integerMap base target a ∉ target.maximalIdeal ↔
      a ∉ base.maximalIdeal :=
  not_congr (integerMap_mem_maximalIdeal_iff base target a)

omit [FiniteDimensional K L] in
/-- The integer map of a valued extension preserves and reflects units. -/
theorem integerMap_isUnit_iff (a : base.valuationSubring) :
    IsUnit (integerMap base target a) ↔ IsUnit a := by
  rw [← IsLocalRing.notMem_maximalIdeal,
    ← IsLocalRing.notMem_maximalIdeal]
  exact integerMap_not_mem_maximalIdeal_iff base target a

omit [FiniteDimensional K L] in
/-- The target maximal ideal pulls back to the base maximal ideal. -/
theorem maximalIdeal_comap_integerMap_eq :
    target.maximalIdeal.comap (integerMap base target) =
      base.maximalIdeal := by
  ext a
  exact integerMap_mem_maximalIdeal_iff base target a

omit [FiniteDimensional K L] in
/-- The image of the source maximal ideal in the target valuation ring is nonzero. -/
theorem maximalIdeal_map_integerMap_ne_bot :
    Ideal.map (integerMap base target) base.maximalIdeal ≠ ⊥ := by
  intro h
  exact base.maximalIdeal_ne_bot
    ((Ideal.map_eq_bot_iff_of_injective
      (integerMap_injective base target)).1 h)

omit [FiniteDimensional K L] in
/-- The source maximal ideal maps into the target maximal ideal. -/
theorem maximalIdeal_map_integerMap_le :
    Ideal.map (integerMap base target) base.maximalIdeal ≤
      target.maximalIdeal := by
  rw [Ideal.map_le_iff_le_comap,
    maximalIdeal_comap_integerMap_eq base target]

/- A valued extension preserves the residue-field characteristic. -/
omit [FiniteDimensional K L] in
/-- Residue fields connected by a valued extension have the same ring characteristic. -/
theorem residueField_ringChar_eq_of_hasExtension :
    ringChar target.residueField = ringChar base.residueField :=
  (Algebra.ringChar_eq base.residueField target.residueField).symm

/-- The induced map on residue fields. -/
def residueMap :
    base.residueField →+* target.residueField :=
  algebraMap base.residueField target.residueField

omit [FiniteDimensional K L] in
/-- The residue-field map sends the residue of an integer to its target residue. -/
@[simp] theorem residueMap_residue (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) =
      target.residueMap (integerMap base target a) := by
  change
    (algebraMap
      (_root_.IsLocalRing.ResidueField base.valuation.valuationSubring)
      (_root_.IsLocalRing.ResidueField target.valuation.valuationSubring))
      (_root_.IsLocalRing.residue base.valuation.valuationSubring a) =
    _root_.IsLocalRing.residue target.valuation.valuationSubring
      ((algebraMap base.valuation.valuationSubring
        target.valuation.valuationSubring) a)
  rfl

omit [FiniteDimensional K L] in
/-- The residue-field map of a valued extension is injective. -/
theorem residueMap_injective :
    Function.Injective (residueMap base target) := by
  change Function.Injective
    (algebraMap
      (_root_.IsLocalRing.ResidueField base.valuation.valuationSubring)
      (_root_.IsLocalRing.ResidueField target.valuation.valuationSubring))
  rw [ValuationTheory.DiscreteValuationField.ResidueField.algebraMap_eq_map_algebraMap]
  exact ValuationTheory.DiscreteValuationField.ResidueField.map_algebraMap_injective

omit [FiniteDimensional K L] in
/-- The residue-field map of a valued extension has trivial kernel. -/
theorem residueMap_eq_zero_iff (z : base.residueField) :
    residueMap base target z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    exact residueMap_injective base target (by simpa using hz)
  · rintro rfl
    exact map_zero (residueMap base target)

omit [FiniteDimensional K L] in
/-- Nonzero residue classes remain nonzero after mapping. -/
theorem residueMap_ne_zero_iff (z : base.residueField) :
    residueMap base target z ≠ 0 ↔ z ≠ 0 :=
  not_congr (residueMap_eq_zero_iff base target z)

omit [FiniteDimensional K L] in
/-- Equality of base residue classes can be checked after mapping. -/
theorem residueMap_eq_iff (a b : base.residueField) :
    residueMap base target a = residueMap base target b ↔ a = b := by
  constructor
  · intro h
    exact residueMap_injective base target h
  · rintro rfl
    rfl

omit [FiniteDimensional K L] in
/-- The residue-field map reflects the unit element. -/
theorem residueMap_eq_one_iff (a : base.residueField) :
    residueMap base target a = 1 ↔ a = 1 := by
  rw [← map_one (residueMap base target),
    residueMap_eq_iff base target a 1]

omit [FiniteDimensional K L] in
/-- Surjectivity of the residue map upgrades its canonical injectivity to
bijectivity. -/
theorem residueMap_bijective_of_surjective
    (hSurj : Function.Surjective (residueMap base target)) :
    Function.Bijective (residueMap base target) :=
  ⟨residueMap_injective base target, hSurj⟩

omit [FiniteDimensional K L] in
/-- The residue-field isomorphism attached to a surjective residue map. -/
noncomputable def residueFieldEquivOfSurjective
    (hSurj : Function.Surjective (residueMap base target)) :
    base.residueField ≃+* target.residueField :=
  RingEquiv.ofBijective (residueMap base target)
    (residueMap_bijective_of_surjective base target hSurj)

omit [FiniteDimensional K L] in
/-- The residue-field equivalence induced by surjectivity evaluates by the residue map. -/
@[simp] theorem residueFieldEquivOfSurjective_apply
    (hSurj : Function.Surjective (residueMap base target))
    (z : base.residueField) :
    residueFieldEquivOfSurjective base target hSurj z =
      residueMap base target z :=
  rfl

omit [FiniteDimensional K L] in
/-- The inverse residue-field equivalence recovers a source class after applying the residue map. -/
@[simp] theorem residueFieldEquivOfSurjective_symm_apply_residueMap
    (hSurj : Function.Surjective (residueMap base target))
    (z : base.residueField) :
    (residueFieldEquivOfSurjective base target hSurj).symm
        (residueMap base target z) = z := by
  simpa using
    (residueFieldEquivOfSurjective base target hSurj).symm_apply_apply z

omit [FiniteDimensional K L] in
/-- Applying the residue map after the inverse residue-field equivalence recovers
the target class. -/
@[simp] theorem residueMap_residueFieldEquivOfSurjective_symm_apply
    (hSurj : Function.Surjective (residueMap base target))
    (z : target.residueField) :
    residueMap base target
        ((residueFieldEquivOfSurjective base target hSurj).symm z) = z :=
  (residueFieldEquivOfSurjective base target hSurj).apply_symm_apply z

omit [FiniteDimensional K L] in
/-- Zero of a mapped residue class is exactly base maximal-ideal membership. -/
theorem residueMap_residue_eq_zero_iff (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) = 0 ↔
      a ∈ base.maximalIdeal := by
  rw [residueMap_eq_zero_iff base target,
    base.residue_eq_zero_iff]

omit [FiniteDimensional K L] in
/-- Nonzero of a mapped residue class is exactly nonmembership in the base
maximal ideal. -/
theorem residueMap_residue_ne_zero_iff (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) ≠ 0 ↔
      a ∉ base.maximalIdeal :=
  not_congr (residueMap_residue_eq_zero_iff base target a)

omit [FiniteDimensional K L] in
/-- Nonzero of a mapped residue class is exactly unitness of its
representative. -/
theorem residueMap_residue_ne_zero_iff_isUnit
    (a : base.valuationSubring) :
    residueMap base target (base.residueMap a) ≠ 0 ↔ IsUnit a :=
  (residueMap_residue_ne_zero_iff base target a).trans
    (IsLocalRing.notMem_maximalIdeal (x := a))

omit [FiniteDimensional K L] in
/-- Equality of mapped residue classes is equality in the base residue field. -/
theorem residueMap_residue_eq_iff (a b : base.valuationSubring) :
    residueMap base target (base.residueMap a) =
        residueMap base target (base.residueMap b) ↔
      base.residueMap a = base.residueMap b :=
  residueMap_eq_iff base target (base.residueMap a) (base.residueMap b)

omit [FiniteDimensional K L] in
/-- Congruence criterion comparing a mapped base residue with a target
representative. -/
theorem residueMap_residue_eq_target_residue_iff_sub_mem_maximalIdeal
    (a : base.valuationSubring) (b : target.valuationSubring) :
    residueMap base target (base.residueMap a) = target.residueMap b ↔
      integerMap base target a - b ∈ target.maximalIdeal := by
  rw [residueMap_residue base target]
  exact
    ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal
      (R := target.valuationSubring) (integerMap base target a) b

omit [FiniteDimensional K L] in
/-- Opposite-orientation form of the target congruence criterion. -/
theorem target_residue_eq_residueMap_residue_iff_sub_mem_maximalIdeal
    (b : target.valuationSubring) (a : base.valuationSubring) :
    target.residueMap b = residueMap base target (base.residueMap a) ↔
      b - integerMap base target a ∈ target.maximalIdeal := by
  rw [residueMap_residue base target]
  exact
    ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal
      (R := target.valuationSubring) b (integerMap base target a)

omit [FiniteDimensional K L] in
/-- Target-residue form of zero detection for a mapped base integer. -/
theorem target_residue_integerMap_eq_zero_iff
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) = 0 ↔
      a ∈ base.maximalIdeal := by
  rw [← residueMap_residue base target a,
    residueMap_residue_eq_zero_iff base target]

omit [FiniteDimensional K L] in
/-- Target-residue form of nonzero detection for a mapped base integer. -/
theorem target_residue_integerMap_ne_zero_iff
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔
      a ∉ base.maximalIdeal :=
  not_congr (target_residue_integerMap_eq_zero_iff base target a)

omit [FiniteDimensional K L] in
/-- A mapped base integer has nonzero target residue exactly when it is a
unit in the base valuation ring. -/
theorem target_residue_integerMap_ne_zero_iff_isUnit
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔ IsUnit a :=
  (target_residue_integerMap_ne_zero_iff base target a).trans
    (IsLocalRing.notMem_maximalIdeal (x := a))

omit [FiniteDimensional K L] in
/-- A mapped base integer has nonzero target residue exactly when its image is
a unit. -/
theorem target_residue_integerMap_ne_zero_iff_integerMap_isUnit
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔
      IsUnit (integerMap base target a) :=
  target.residue_ne_zero_iff_isUnit (integerMap base target a)

omit [FiniteDimensional K L] in
/-- Nonzero residue is preserved and reflected by the integer map. -/
theorem target_residue_integerMap_ne_zero_iff_base_residue_ne_zero
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) ≠ 0 ↔
      base.residueMap a ≠ 0 :=
  (target_residue_integerMap_ne_zero_iff_isUnit base target a).trans
    (base.residue_ne_zero_iff_isUnit a).symm

omit [FiniteDimensional K L] in
/-- A mapped valuation-ring element is a unit exactly when its target residue is nonzero. -/
theorem integerMap_isUnit_iff_target_residue_integerMap_ne_zero
    (a : base.valuationSubring) :
    IsUnit (integerMap base target a) ↔
      target.residueMap (integerMap base target a) ≠ 0 :=
  (target_residue_integerMap_ne_zero_iff_integerMap_isUnit
    base target a).symm

omit [FiniteDimensional K L] in
/-- A mapped valuation-ring element is a unit exactly when its source residue is nonzero. -/
theorem integerMap_isUnit_iff_base_residue_ne_zero
    (a : base.valuationSubring) :
    IsUnit (integerMap base target a) ↔ base.residueMap a ≠ 0 :=
  (integerMap_isUnit_iff base target a).trans
    (base.residue_ne_zero_iff_isUnit a).symm

omit [FiniteDimensional K L] in
/-- Equality of target residues of mapped base integers is equality of their
base residues. -/
theorem target_residue_integerMap_eq_iff
    (a b : base.valuationSubring) :
    target.residueMap (integerMap base target a) =
        target.residueMap (integerMap base target b) ↔
      base.residueMap a = base.residueMap b := by
  rw [← residueMap_residue base target a,
    ← residueMap_residue base target b,
    residueMap_residue_eq_iff base target]

omit [FiniteDimensional K L] in
/-- A mapped integer has target residue one exactly when its source residue is one. -/
theorem target_residue_integerMap_eq_one_iff_base_residue_eq_one
    (a : base.valuationSubring) :
    target.residueMap (integerMap base target a) = 1 ↔
      base.residueMap a = 1 := by
  rw [← residueMap_residue base target a,
    residueMap_eq_one_iff base target]

/-- The induced map on unit groups of valuation rings. -/
def unitMap :
    base.valuationSubringˣ →* target.valuationSubringˣ :=
  Units.map (integerMap base target).toMonoidHom

omit [FiniteDimensional K L] in
/-- The induced unit map agrees with the valuation-ring map on underlying elements. -/
@[simp] theorem unitMap_apply (a : base.valuationSubringˣ) :
    ((unitMap base target a : target.valuationSubringˣ) :
        target.valuationSubring) =
      integerMap base target (a : base.valuationSubring) :=
  rfl

omit [FiniteDimensional K L] in
/-- The induced map on residue-field units is injective. -/
theorem residueUnitsMap_injective :
    Function.Injective
      (Units.map (residueMap base target).toMonoidHom) :=
  Units.map_injective (residueMap_injective base target)

omit [FiniteDimensional K L] in
/-- Surjectivity of the residue map implies surjectivity on residue-field units. -/
theorem residueUnitsMap_surjective_of_residueMap_surjective
    (hSurj : Function.Surjective (residueMap base target)) :
    Function.Surjective
      (Units.map (residueMap base target).toMonoidHom) := by
  intro y
  obtain ⟨z, hz⟩ := hSurj (y : target.residueField)
  have hz0 : z ≠ 0 := by
    intro h
    exact y.ne_zero (by simpa [h] using hz.symm)
  refine ⟨Units.mk0 z hz0, ?_⟩
  apply Units.ext
  simpa using hz

omit [FiniteDimensional K L] in
/-- A surjective residue map induces a bijection on residue-field units. -/
theorem residueUnitsMap_bijective_of_residueMap_surjective
    (hSurj : Function.Surjective (residueMap base target)) :
    Function.Bijective
      (Units.map (residueMap base target).toMonoidHom) :=
  ⟨residueUnitsMap_injective base target,
    residueUnitsMap_surjective_of_residueMap_surjective base target hSurj⟩

omit [FiniteDimensional K L] in
/-- The unit-group equivalence induced by a surjective residue map. -/
noncomputable def residueUnitsEquivOfResidueMapSurjective
    (hSurj : Function.Surjective (residueMap base target)) :
    base.residueFieldˣ ≃* target.residueFieldˣ :=
  MulEquiv.ofBijective (Units.map (residueMap base target).toMonoidHom)
    (residueUnitsMap_bijective_of_residueMap_surjective
      base target hSurj)

omit [FiniteDimensional K L] in
/-- The residue-unit equivalence evaluates by the induced residue-unit map. -/
@[simp] theorem residueUnitsEquivOfResidueMapSurjective_apply
    (hSurj : Function.Surjective (residueMap base target))
    (a : base.residueFieldˣ) :
    residueUnitsEquivOfResidueMapSurjective base target hSurj a =
      Units.map (residueMap base target).toMonoidHom a :=
  rfl

omit [FiniteDimensional K L] in
/-- The residue-field equivalence sends a source residue to the corresponding target residue. -/
@[simp] theorem residueFieldEquivOfSurjective_apply_residue
    (hSurj : Function.Surjective (residueMap base target))
    (a : base.valuationSubring) :
    residueFieldEquivOfSurjective base target hSurj (base.residueMap a) =
      target.residueMap (integerMap base target a) := by
  rw [residueFieldEquivOfSurjective_apply,
    residueMap_residue]

omit [FiniteDimensional K L] in
/-- The inverse residue-field equivalence sends a target residue back to its source residue. -/
@[simp] theorem residueFieldEquivOfSurjective_symm_apply_target_residue
    (hSurj : Function.Surjective (residueMap base target))
    (a : base.valuationSubring) :
    (residueFieldEquivOfSurjective base target hSurj).symm
        (target.residueMap (integerMap base target a)) =
      base.residueMap a := by
  rw [← residueMap_residue base target,
    residueFieldEquivOfSurjective_symm_apply_residueMap]

/-- Unramified means that the canonical ramification index is one. -/
def IsUnramified : Prop :=
  ramificationIndex base target = 1

/-- Totally ramified means that the canonical residue degree is one. -/
def IsTotallyRamified : Prop :=
  residueDegree base target = 1

/-- Defectlessness is the exact fundamental equality. -/
def IsDefectless : Prop :=
  degree base target =
    ramificationIndex base target * residueDegree base target

end ValuedExtension
end DiscreteValuationField
end
end ValuationTheory

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.Filtration
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

/-!
# Principal-unit filtration from a valuation ring

For a complete DVF `F`, the concrete principal-unit filtration on the unit group
of the valuation ring is

`U^n = { u | u - 1 ∈ m^n }`.

This file turns that definition into the abstract `AntitoneSubgroupFiltration`
used by ramification and norm arguments.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

/-- The concrete `n`-th principal-unit subgroup of the valuation ring unit group. -/
def higherPrincipalUnitGroup
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K) (n : ℕ) :
    Subgroup F.valuationSubringˣ where
  carrier := {u | (u : F.valuationSubring) - 1 ∈ F.maximalIdeal ^ n}
  one_mem' := by
    simp
  mul_mem' := by
    intro x y hx hy
    have hxy :
        ((x * y : F.valuationSubringˣ) : F.valuationSubring) - 1 =
          (x : F.valuationSubring) * ((y : F.valuationSubring) - 1) +
            ((x : F.valuationSubring) - 1) := by
      simp
      ring
    change ((x * y : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈ F.maximalIdeal ^ n
    rw [hxy]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) hx
  inv_mem' := by
    intro x hx
    have hxinv :
        ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) - 1 =
            -(((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
              ((x : F.valuationSubring) - 1)) := by
      calc
        ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) - 1 =
            ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) -
              ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
                (x : F.valuationSubring) := by
          simp
        _ = -(((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
              ((x : F.valuationSubring) - 1)) := by
          ring
    change ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈ F.maximalIdeal ^ n
    rw [hxinv]
    exact (F.maximalIdeal ^ n).neg_mem
      (Ideal.mul_mem_left (F.maximalIdeal ^ n)
        ((x⁻¹ : F.valuationSubringˣ) : F.valuationSubring) hx)

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

/--
Characterizes `u ∈ higherPrincipalUnitGroup F n` by the equivalent condition `(u :
F.valuationSubring) - 1 ∈ F.maximalIdeal ^ n`.
-/
@[simp] theorem mem_iff (n : ℕ) (u : F.valuationSubringˣ) :
    u ∈ higherPrincipalUnitGroup F n ↔
      (u : F.valuationSubring) - 1 ∈ F.maximalIdeal ^ n :=
  Iff.rfl

/-- Higher levels are contained in lower levels. -/
theorem antitone {m n : ℕ} (h : m ≤ n) :
    higherPrincipalUnitGroup F n ≤ higherPrincipalUnitGroup F m := by
  intro u hu
  exact (Ideal.pow_le_pow_right h) hu

/-- Prime-binomial containment in an ideal.  If `p ∈ I` and `a ∈ I^n` with
`n ≥ 1`, then `(1 + a)^p - 1` is one level deeper. -/
theorem one_add_pow_prime_sub_one_mem_pow_succ
    {R : Type*} [CommRing R] (I : Ideal R)
    {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (hp_mem : (p : R) ∈ I) {a : R} (ha : a ∈ I ^ n) :
    (1 + a) ^ p - 1 ∈ I ^ (n + 1) := by
  rcases exists_add_pow_prime_eq hp (1 : R) a with ⟨r, hr⟩
  have hnp : n + 1 ≤ n * p := by
    exact (Nat.add_le_add_left hn n).trans
      (by simpa [Nat.mul_two] using Nat.mul_le_mul_left n hp.two_le)
  have ha_pow_np : a ^ p ∈ I ^ (n * p) := by
    simpa [pow_mul] using (Ideal.pow_mem_pow ha p)
  have ha_pow_succ : a ^ p ∈ I ^ (n + 1) :=
    Ideal.pow_le_pow_right hnp ha_pow_np
  have ha_p_succ : a * (p : R) ∈ I ^ (n + 1) := by
    simpa [pow_succ] using (Ideal.mul_mem_mul ha hp_mem)
  have hp_a_succ : (p : R) * a ∈ I ^ (n + 1) := by
    simpa [mul_comm] using ha_p_succ
  have hp_a_r_succ : (p : R) * a * r ∈ I ^ (n + 1) :=
    (I ^ (n + 1)).mul_mem_right r hp_a_succ
  have hbinom : (1 + a) ^ p - 1 = a ^ p + (p : R) * a * r := by
    rw [hr]
    ring
  rw [hbinom]
  exact Ideal.add_mem _ ha_pow_succ hp_a_r_succ

/-- If the residue field has ring characteristic `p`, then `p` lies in the
maximal ideal of the valuation ring. -/
theorem natCast_mem_maximalIdeal_of_residue_ringChar_eq
    {p : ℕ} (hchar : ringChar F.residueField = p) :
    (p : F.valuationSubring) ∈ F.maximalIdeal := by
  have : CharP F.residueField p := (ringChar.eq_iff (R := F.residueField)).1 hchar
  rw [← F.residue_eq_zero_iff]
  rw [map_natCast]
  exact CharP.cast_eq_zero F.residueField p

/-- Concrete principal-unit form of the prime-binomial containment:
if `p ∈ m`, then the `p`th power carries `U^n` into `U^(n+1)` for `n ≥ 1`. -/
theorem pow_mem_succ_of_natCast_mem_maximalIdeal
    {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (hp_mem : (p : F.valuationSubring) ∈ F.maximalIdeal)
    {u : F.valuationSubringˣ}
    (hu : u ∈ higherPrincipalUnitGroup F n) :
    u ^ p ∈ higherPrincipalUnitGroup F (n + 1) := by
  rw [higherPrincipalUnitGroup.mem_iff] at hu ⊢
  let a : F.valuationSubring := (u : F.valuationSubring) - 1
  have hu_eq : (u : F.valuationSubring) = 1 + a := by
    simp [a]
  have hpow :
      ((u ^ p : F.valuationSubringˣ) : F.valuationSubring) =
        (u : F.valuationSubring) ^ p := by
    simp
  rw [hpow, hu_eq]
  exact
    higherPrincipalUnitGroup.one_add_pow_prime_sub_one_mem_pow_succ
      F.maximalIdeal hp hn hp_mem hu

/-- Residue-characteristic form of `pow_mem_succ_of_natCast_mem_maximalIdeal`:
if the residue field has characteristic `p`, then `p`th powers move principal
units one step deeper. -/
theorem pow_mem_succ_of_residue_ringChar_eq
    {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (hchar : ringChar F.residueField = p)
    {u : F.valuationSubringˣ}
    (hu : u ∈ higherPrincipalUnitGroup F n) :
    u ^ p ∈ higherPrincipalUnitGroup F (n + 1) :=
  higherPrincipalUnitGroup.pow_mem_succ_of_natCast_mem_maximalIdeal
    F hp hn
    (higherPrincipalUnitGroup.natCast_mem_maximalIdeal_of_residue_ringChar_eq
      F hchar)
    hu

/-- Establishes the identity `higherPrincipalUnitGroup F 0 = ⊤`. -/
@[simp] theorem zero_eq_top :
    higherPrincipalUnitGroup F 0 = ⊤ := by
  ext u
  simp [higherPrincipalUnitGroup]

/-- The residue of a valuation-ring unit, viewed as a unit of the residue
field. -/
def residueUnitHom :
    F.valuationSubringˣ →* F.residueFieldˣ :=
  Units.map F.residueMap.toMonoidHom

/--
The defining evaluation formula for `residueUnitHom` is `((higherPrincipalUnitGroup.residueUnitHom
F u : F.residueFieldˣ) : F.residueField) = F.residueMap (u : F.valuationSubring)`.
-/
@[simp] theorem residueUnitHom_apply (u : F.valuationSubringˣ) :
    ((higherPrincipalUnitGroup.residueUnitHom F u : F.residueFieldˣ) :
        F.residueField) =
      F.residueMap (u : F.valuationSubring) :=
  rfl

/-- The first concrete principal-unit level consists exactly of units whose
residue is `1`. -/
theorem mem_one_iff_residue_eq_one (u : F.valuationSubringˣ) :
    u ∈ higherPrincipalUnitGroup F 1 ↔
      F.residueMap (u : F.valuationSubring) = 1 := by
  rw [higherPrincipalUnitGroup.mem_iff, pow_one]
  constructor
  · intro hu
    have hres :
        F.residueMap (u : F.valuationSubring) = F.residueMap 1 := by
      exact
        (residue_eq_residue_iff_sub_mem_maximalIdeal
          (R := F.valuationSubring) (u : F.valuationSubring) 1).2 hu
    simpa using hres
  · intro hu
    exact
      (residue_eq_residue_iff_sub_mem_maximalIdeal
        (R := F.valuationSubring) (u : F.valuationSubring) 1).1
        (by simpa using hu)

/--
Characterizes `higherPrincipalUnitGroup.residueUnitHom F u = 1` by the equivalent condition `u ∈
higherPrincipalUnitGroup F 1`.
-/
theorem residueUnitHom_eq_one_iff (u : F.valuationSubringˣ) :
    higherPrincipalUnitGroup.residueUnitHom F u = 1 ↔
      u ∈ higherPrincipalUnitGroup F 1 := by
  constructor
  · intro hu
    apply (higherPrincipalUnitGroup.mem_one_iff_residue_eq_one F u).2
    have hval :=
      congrArg (fun z : F.residueFieldˣ => (z : F.residueField)) hu
    simpa using hval
  · intro hu
    apply Units.ext
    simpa using (higherPrincipalUnitGroup.mem_one_iff_residue_eq_one F u).1 hu

/--
Characterizes `higherPrincipalUnitGroup.residueUnitHom F u =
higherPrincipalUnitGroup.residueUnitHom F v` by the equivalent condition `F.residueMap (u :
F.valuationSubring) = F.residueMap (v : F.valuationSubring)`.
-/
theorem residueUnitHom_eq_iff_residue_eq
    (u v : F.valuationSubringˣ) :
    higherPrincipalUnitGroup.residueUnitHom F u =
        higherPrincipalUnitGroup.residueUnitHom F v ↔
      F.residueMap (u : F.valuationSubring) =
        F.residueMap (v : F.valuationSubring) := by
  constructor
  · intro h
    exact congrArg (fun z : F.residueFieldˣ => (z : F.residueField)) h
  · intro h
    apply Units.ext
    simpa using h
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.Valuation.HenselLemma
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

namespace ValuationTheory

/-!
# Factorization-shaped Hensel consequences

Mathlib exposes the simple-root form of Hensel's lemma.  The statements below
turn it into a linear-factor lifting API for a simple residual linear factor.
-/

noncomputable section

universe u v

namespace DiscreteValuationField

/-- The cofactor obtained by dividing by `X - C a` evaluates to the derivative
value at `a`.  This is the polynomial identity behind the simple-root
decomposition over the residual algebra. -/
theorem divByMonic_X_sub_C_eval_eq_derivative_eval
    {S : Type*} [CommRing S] (p : Polynomial S) (a : S) :
    (p /ₘ (Polynomial.X - Polynomial.C a)).eval a =
      p.derivative.eval a := by
  have h :=
    Polynomial.divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative
      p a
  have heval := congrArg (fun q : Polynomial S => q.eval a) h
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub] using
    heval

namespace HenselianDVF

open ValuationTheory.DiscreteValuationField.ResidueField

variable {K : Type u} [Field K]

/-- A linear factor is coprime to any polynomial whose value at the root is a
unit.  This is the elementary Bezout step used in factorization-form Hensel
arguments. -/
theorem isCoprime_X_sub_C_of_isUnit_eval
    {R : Type u} [CommRing R] (q : Polynomial R) (a : R)
    (hq : IsUnit (q.eval a)) :
    IsCoprime (Polynomial.X - Polynomial.C a) q := by
  rcases Polynomial.X_sub_C_dvd_sub_C_eval (p := q) (a := a) with ⟨r, hr⟩
  refine ⟨-Polynomial.C hq.unit⁻¹.val * r, Polynomial.C hq.unit⁻¹.val, ?_⟩
  have hq_eq :
      q = (Polynomial.X - Polynomial.C a) * r + Polynomial.C (q.eval a) := by
    rw [← sub_eq_iff_eq_add]
    exact hr
  have hq_sub :
      q - (Polynomial.X - Polynomial.C a) * r = Polynomial.C (q.eval a) := by
    rw [← hr]
    ring
  calc
    -Polynomial.C ↑hq.unit⁻¹ * r * (Polynomial.X - Polynomial.C a) +
        Polynomial.C ↑hq.unit⁻¹ * q =
      Polynomial.C ↑hq.unit⁻¹ * (q - (Polynomial.X - Polynomial.C a) * r) := by
        ring
    _ = Polynomial.C ↑hq.unit⁻¹ * Polynomial.C (q.eval a) := by
        rw [hq_sub]
    _ = 1 := by
        rw [← Polynomial.C_mul]
        exact congrArg Polynomial.C hq.val_inv_mul

/-- If `f = (X - a) * q` and the derivative of `f` at `a` is a unit, then
the linear factor and the quotient are coprime.

This is the coprime-factor algebra bridge needed after a Hensel lift proves
that the lifted root remains simple. -/
theorem linearFactor_isCoprime_quotient_of_derivative_isUnit
    {R : Type u} [CommRing R] (f q : Polynomial R) (a : R)
    (hfactor : f = (Polynomial.X - Polynomial.C a) * q)
    (hderiv : IsUnit (f.derivative.eval a)) :
    IsCoprime (Polynomial.X - Polynomial.C a) q := by
  have hq_eval : f.derivative.eval a = q.eval a := by
    rw [hfactor, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.derivative_X_sub_C, Polynomial.eval_one,
      one_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero]
  exact isCoprime_X_sub_C_of_isUnit_eval q a (hq_eval ▸ hderiv)

variable (F : HenselianDVF.{u, v} K)

/-- A simple root in a fixed residue class is unique.

This is the uniqueness half used by residue-lift constructions: if two actual
roots have the same residue and one of them has unit derivative, then they are
equal. -/
theorem eq_of_isRoot_of_isRoot_of_residue_eq_of_derivative_isUnit
    {f : Polynomial F.valuationSubring} {a b : F.valuationSubring}
    (ha : f.IsRoot a) (hb : f.IsRoot b)
    (hres : F.residueMap b = F.residueMap a)
    (hderiv : IsUnit (f.derivative.eval a)) :
    b = a := by
  let q : Polynomial F.valuationSubring :=
    f /ₘ (Polynomial.X - Polynomial.C a)
  have hfactor :
      (Polynomial.X - Polynomial.C a) * q = f := by
    dsimp [q]
    rw [Polynomial.mul_divByMonic_eq_iff_isRoot]
    exact ha
  have hq_eval :
      q.eval a = f.derivative.eval a := by
    simpa [q] using
      divByMonic_X_sub_C_eval_eq_derivative_eval (p := f) a
  have hq_unit_a : IsUnit (q.eval a) := by
    simpa [hq_eval] using hderiv
  have hq_residue :
      F.residueMap (q.eval b) = F.residueMap (q.eval a) := by
    calc
      F.residueMap (q.eval b) =
          (q.map F.residueMap).eval (F.residueMap b) := by
        exact (Polynomial.eval_map_apply (f := F.residueMap) (p := q) b).symm
      _ = (q.map F.residueMap).eval (F.residueMap a) := by
        rw [hres]
      _ = F.residueMap (q.eval a) := by
        exact Polynomial.eval_map_apply (f := F.residueMap) (p := q) a
  have hq_residue_ne : F.residueMap (q.eval b) ≠ 0 := by
    rw [hq_residue]
    exact (F.toDVF.residue_ne_zero_iff_isUnit (q.eval a)).2 hq_unit_a
  have hq_ne : q.eval b ≠ 0 := by
    intro hzero
    exact hq_residue_ne (by rw [hzero, map_zero])
  have hmul : (b - a) * q.eval b = 0 := by
    have hb_eval :
        ((Polynomial.X - Polynomial.C a) * q).eval b = 0 := by
      rw [hfactor]
      exact Polynomial.IsRoot.def.mp hb
    simpa [Polynomial.eval_mul, Polynomial.eval_sub] using hb_eval
  have hsub : b - a = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hq_ne
  exact sub_eq_zero.mp hsub

/-- Hensel's lemma gives a linear factor lifting from a simple approximate root. -/
theorem exists_linear_factor_lift
    (f : Polynomial F.valuationSubring) (hf : f.Monic) (a0 : F.valuationSubring)
    (hroot : f.eval a0 ∈ F.maximalIdeal)
    (hsimple : IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0))) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ a - a0 ∈ F.maximalIdeal ∧
        f = (Polynomial.X - Polynomial.C a) * q := by
  rcases F.exists_lift_root_simple f hf a0 hroot hsimple with
    ⟨a, ha_root, ha_congruent⟩
  rcases (Polynomial.dvd_iff_isRoot.mpr ha_root) with ⟨q, hq⟩
  exact ⟨a, q, ha_root, ha_congruent, hq⟩

/-- The lifted linear factor is monic. -/
theorem exists_monic_linear_factor_lift
    (f : Polynomial F.valuationSubring) (hf : f.Monic) (a0 : F.valuationSubring)
    (hroot : f.eval a0 ∈ F.maximalIdeal)
    (hsimple : IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0))) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ a - a0 ∈ F.maximalIdeal ∧
        (Polynomial.X - Polynomial.C a).Monic ∧
          f = (Polynomial.X - Polynomial.C a) * q := by
  rcases F.exists_linear_factor_lift f hf a0 hroot hsimple with
    ⟨a, q, ha_root, ha_congruent, hfactor⟩
  exact ⟨a, q, ha_root, ha_congruent, Polynomial.monic_X_sub_C a, hfactor⟩

/-- Hensel's lemma gives a monic linear factor whose quotient is also monic. -/
theorem exists_monic_linear_factor_lift_with_monic_quotient
    (f : Polynomial F.valuationSubring) (hf : f.Monic) (a0 : F.valuationSubring)
    (hroot : f.eval a0 ∈ F.maximalIdeal)
    (hsimple : IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0))) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ a - a0 ∈ F.maximalIdeal ∧
        (Polynomial.X - Polynomial.C a).Monic ∧ q.Monic ∧
          f = (Polynomial.X - Polynomial.C a) * q := by
  rcases F.exists_monic_linear_factor_lift f hf a0 hroot hsimple with
    ⟨a, q, ha_root, ha_congruent, hlinear, hfactor⟩
  have hq : q.Monic := hlinear.of_mul_monic_left (hfactor ▸ hf)
  exact ⟨a, q, ha_root, ha_congruent, hlinear, hq, hfactor⟩

/-- Residue-field form of the lifted monic linear factor theorem.  Starting
from an actual simple root of the reduced polynomial over the residue field,
Hensel's lemma gives a root with the prescribed residue class, a monic lifted
linear factor, and a monic quotient. -/
theorem exists_monic_linear_factor_lift_of_residue_root
    (f : Polynomial F.valuationSubring) (hf : f.Monic)
    (aBar : F.residueField)
    (hroot : (f.map F.residueMap).eval aBar = 0)
    (hsimple : (f.derivative.map F.residueMap).eval aBar ≠ 0) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ F.residueMap a = aBar ∧
        (Polynomial.X - Polynomial.C a).Monic ∧ q.Monic ∧
          f = (Polynomial.X - Polynomial.C a) * q := by
  obtain ⟨a0, ha0⟩ := F.toDVF.residue_surjective aBar
  have hroot_residue : F.residueMap (f.eval a0) = 0 := by
    have heval :
        (f.map F.residueMap).eval (F.residueMap a0) =
          F.residueMap (f.eval a0) := by
      exact Polynomial.eval_map_apply (f := F.residueMap) (p := f) a0
    rw [← heval, ha0]
    exact hroot
  have hroot_mem : f.eval a0 ∈ F.maximalIdeal := by
    simpa [HenselianDVF.residueMap, DVF.residueMap]
      using (IsLocalRing.residue_eq_zero_iff (f.eval a0)).1 hroot_residue
  have hderivative_residue :
      F.residueMap (f.derivative.eval a0) ≠ 0 := by
    have heval :
        (f.derivative.map F.residueMap).eval (F.residueMap a0) =
          F.residueMap (f.derivative.eval a0) := by
      exact Polynomial.eval_map_apply (f := F.residueMap)
        (p := f.derivative) a0
    rw [← heval, ha0]
    exact hsimple
  have hsimple_unit :
      IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0)) := by
    change IsUnit (F.residueMap (f.derivative.eval a0))
    exact isUnit_iff_ne_zero.mpr hderivative_residue
  rcases F.exists_monic_linear_factor_lift_with_monic_quotient
      f hf a0 hroot_mem hsimple_unit with
    ⟨a, q, ha_root, ha_congruent, hlinear, hq, hfactor⟩
  have ha_residue : F.residueMap a = aBar := by
    rw [← ha0]
    exact
      (residue_eq_residue_iff_sub_mem_maximalIdeal
        (R := F.valuationSubring) a a0).2 ha_congruent
  exact ⟨a, q, ha_root, ha_residue, hlinear, hq, hfactor⟩

/-- Natural reduced-polynomial form of the lifted monic linear factor theorem.
The simplicity condition is stated using the derivative of the reduced
polynomial itself. -/
theorem exists_monic_linear_factor_lift_of_reduced_simple_root
    (f : Polynomial F.valuationSubring) (hf : f.Monic)
    (aBar : F.residueField)
    (hroot : (f.map F.residueMap).eval aBar = 0)
    (hsimple : ((f.map F.residueMap).derivative).eval aBar ≠ 0) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ F.residueMap a = aBar ∧
        (Polynomial.X - Polynomial.C a).Monic ∧ q.Monic ∧
          f = (Polynomial.X - Polynomial.C a) * q := by
  exact F.exists_monic_linear_factor_lift_of_residue_root
    f hf aBar hroot (by simpa [Polynomial.derivative_map] using hsimple)

/-- Reduced-factorization compatibility for the lifted monic linear factor.
The lifted factorization reduces to the original reduced linear factor
`X - aBar`.  This is the linear-factor compatibility input needed for the
later full factorization-form Hensel theorem. -/
theorem exists_monic_linear_factor_lift_of_reduced_simple_root_with_reduction
    (f : Polynomial F.valuationSubring) (hf : f.Monic)
    (aBar : F.residueField)
    (hroot : (f.map F.residueMap).eval aBar = 0)
    (hsimple : ((f.map F.residueMap).derivative).eval aBar ≠ 0) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ F.residueMap a = aBar ∧
        (Polynomial.X - Polynomial.C a).Monic ∧ q.Monic ∧
          f = (Polynomial.X - Polynomial.C a) * q ∧
            (q.map F.residueMap).Monic ∧
              f.map F.residueMap =
                (Polynomial.X - Polynomial.C aBar) * q.map F.residueMap := by
  rcases F.exists_monic_linear_factor_lift_of_reduced_simple_root
      f hf aBar hroot hsimple with
    ⟨a, q, ha_root, ha_residue, hlinear, hq, hfactor⟩
  refine ⟨a, q, ha_root, ha_residue, hlinear, hq, hfactor,
    hq.map F.residueMap, ?_⟩
  calc
    f.map F.residueMap =
        (((Polynomial.X - Polynomial.C a) * q).map F.residueMap) := by
      rw [hfactor]
    _ = (Polynomial.X - Polynomial.C (F.residueMap a)) *
        q.map F.residueMap := by
      simp [Polynomial.map_mul, Polynomial.map_sub]
    _ = (Polynomial.X - Polynomial.C aBar) * q.map F.residueMap := by
      rw [ha_residue]

/-- A Hensel lift of a simple reduced root has a unit derivative at the lifted
root, so the lifted linear factor is coprime to the lifted quotient.

This is the first construction-level bridge from simple-root Hensel to the
coprime factorization form: the coprimeness is proved from the actual lifted
factorization and the nonzero reduced derivative, not assumed as extra data. -/
theorem exists_monic_linear_factor_lift_of_reduced_simple_root_with_coprime_quotient
    (f : Polynomial F.valuationSubring) (hf : f.Monic)
    (aBar : F.residueField)
    (hroot : (f.map F.residueMap).eval aBar = 0)
    (hsimple : ((f.map F.residueMap).derivative).eval aBar ≠ 0) :
    ∃ a : F.valuationSubring, ∃ q : Polynomial F.valuationSubring,
      f.IsRoot a ∧ F.residueMap a = aBar ∧
        (Polynomial.X - Polynomial.C a).Monic ∧ q.Monic ∧
          IsUnit (f.derivative.eval a) ∧
            IsCoprime (Polynomial.X - Polynomial.C a) q ∧
              f = (Polynomial.X - Polynomial.C a) * q ∧
                (q.map F.residueMap).Monic ∧
                  f.map F.residueMap =
                    (Polynomial.X - Polynomial.C aBar) * q.map F.residueMap := by
  rcases F.exists_monic_linear_factor_lift_of_reduced_simple_root_with_reduction
      f hf aBar hroot hsimple with
    ⟨a, q, ha_root, ha_residue, hlinear, hq, hfactor, hqbar, hred⟩
  have hderiv_residue :
      F.residueMap (f.derivative.eval a) =
        ((f.map F.residueMap).derivative).eval aBar := by
    calc
      F.residueMap (f.derivative.eval a) =
          (f.derivative.map F.residueMap).eval (F.residueMap a) := by
        exact (Polynomial.eval_map_apply (f := F.residueMap)
          (p := f.derivative) a).symm
      _ = (f.derivative.map F.residueMap).eval aBar := by
        rw [ha_residue]
      _ = ((f.map F.residueMap).derivative).eval aBar := by
        rw [Polynomial.derivative_map]
  have hderiv_ne : F.residueMap (f.derivative.eval a) ≠ 0 := by
    rw [hderiv_residue]
    exact hsimple
  have hderiv_unit : IsUnit (f.derivative.eval a) :=
    (F.toDVF.residue_ne_zero_iff_isUnit (f.derivative.eval a)).1 hderiv_ne
  have hcoprime :
      IsCoprime (Polynomial.X - Polynomial.C a) q :=
    linearFactor_isCoprime_quotient_of_derivative_isUnit f q a hfactor hderiv_unit
  exact ⟨a, q, ha_root, ha_residue, hlinear, hq, hderiv_unit,
    hcoprime, hfactor, hqbar, hred⟩

end HenselianDVF
end DiscreteValuationField

end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.ResidueRoots
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

/-!
# Residue roots of unity

Hensel lifting identifies the finite residue-field unit group with the lifted roots of
unity in the valuation ring.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

/-- The `(q - 1)`-st roots of unity in the valuation ring, where
`q = #κ`. -/
abbrev residueRootsOfUnityGroup [Finite F.residueField] :
    Subgroup F.valuationSubringˣ :=
  rootsOfUnity (Nat.card F.residueField - 1) F.valuationSubring

/-- Every nonzero residue class is a simple root of
`X^(#κ - 1) - 1`. -/
theorem residueRootPolynomial_derivative_eval_ne_zero
    [Finite F.residueField] (y : F.residueFieldˣ) :
    (((Polynomial.X ^ (Nat.card F.residueField - 1) - 1 :
        Polynomial F.residueField).derivative).eval
          (y : F.residueField)) ≠ 0 := by
  classical
  let := Fintype.ofFinite F.residueField
  have hn :
      ((Nat.card F.residueField - 1 : ℕ) : F.residueField) ≠ 0 := by
    have hunitcard :
        (Fintype.card F.residueFieldˣ : F.residueField) ≠ 0 := by
      simpa using
        (FiniteField.card_cast_subgroup_card_ne_zero
          (K := F.residueField) (⊤ : Subgroup F.residueFieldˣ))
    simpa [Nat.card_eq_fintype_card, Fintype.card_units] using hunitcard
  have hy :
      (y : F.residueField) ^ ((Nat.card F.residueField - 1) - 1) ≠ 0 :=
    pow_ne_zero _ y.ne_zero
  have hmul :
      ((Nat.card F.residueField - 1 : ℕ) : F.residueField) *
          (y : F.residueField) ^
            ((Nat.card F.residueField - 1) - 1) ≠ 0 :=
    mul_ne_zero hn hy
  simpa [Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X_pow, Polynomial.eval_mul] using hmul

/-- Hensel lift of finite-residue-field roots of unity: every residue-field
unit has a valuation-ring unit representative satisfying `u^(q - 1) = 1`.

This is the substantive splitting input for the multiplicative unit decomposition:
it upgrades the quotient isomorphism `O^*/U^1 ≃ κ^*` from an abstract
first-isomorphism statement to a root-of-unity representative in `O^*`. -/
theorem exists_residueRootsOfUnity_lift
    [Finite F.residueField] (y : F.residueFieldˣ) :
    ∃ u : F.valuationSubringˣ,
      u ∈ higherPrincipalUnitGroup.residueRootsOfUnityGroup F ∧
        higherPrincipalUnitGroup.residueUnitHom F u = y := by
  classical
  let n := Nat.card F.residueField - 1
  let f : Polynomial F.valuationSubring := Polynomial.X ^ n - 1
  have hnpos : 0 < n := by
    let := Fintype.ofFinite F.residueField
    have hunitpos : 0 < Fintype.card F.residueFieldˣ :=
      Fintype.card_pos_iff.mpr ⟨1⟩
    simpa [n, Nat.card_eq_fintype_card, Fintype.card_units] using hunitpos
  have hf : f.Monic := by
    dsimp [f, n]
    simpa using
      (Polynomial.monic_X_pow_sub_C
        (1 : F.valuationSubring) (ne_of_gt hnpos))
  have hroot : (f.map F.residueMap).eval (y : F.residueField) = 0 := by
    let := Fintype.ofFinite F.residueField
    have hpow :
        (y : F.residueField) ^ (Fintype.card F.residueField - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one
        (K := F.residueField) (y : F.residueField) y.ne_zero
    simp [f, n, Nat.card_eq_fintype_card, Polynomial.eval_sub, hpow]
  have hsimple :
      ((f.map F.residueMap).derivative).eval
        (y : F.residueField) ≠ 0 := by
    simpa [f, n] using
      (higherPrincipalUnitGroup.residueRootPolynomial_derivative_eval_ne_zero
        (F := F) y)
  rcases
      F.toHenselianDVF.exists_monic_linear_factor_lift_of_reduced_simple_root
        f hf (y : F.residueField) hroot hsimple with
    ⟨a, q, ha_root, ha_residue, _hlinear, _hq, _hfactor⟩
  have hunit : IsUnit a :=
    (F.residue_ne_zero_iff_isUnit a).1
      (by
        change F.toHenselianDVF.residueMap a ≠ 0
        rw [ha_residue]
        exact y.ne_zero)
  rcases hunit with ⟨u, hu⟩
  have ha_pow : a ^ n = 1 := by
    have ha_eval : f.eval a = 0 := Polynomial.IsRoot.def.mp ha_root
    have hsub : a ^ n - 1 = 0 := by
      simpa [f, n, Polynomial.eval_sub] using ha_eval
    exact sub_eq_zero.mp hsub
  refine ⟨u, ?_, ?_⟩
  · rw [mem_rootsOfUnity]
    apply Units.ext
    change
      (((u : F.toHenselianDVF.valuationSubring) : F.valuationSubring) ^
          (Nat.card F.residueField - 1)) =
        (1 : F.valuationSubring)
    simpa [n, hu] using ha_pow
  · apply Units.ext
    rw [higherPrincipalUnitGroup.residueUnitHom_apply]
    rw [hu]
    exact ha_residue

/-- The residue map restricted to the Hensel-lifted `(q - 1)`-roots of unity. -/
def residueRootsOfUnityResidueHom [Finite F.residueField] :
    higherPrincipalUnitGroup.residueRootsOfUnityGroup F →* F.residueFieldˣ :=
  (higherPrincipalUnitGroup.residueUnitHom F).comp
    (higherPrincipalUnitGroup.residueRootsOfUnityGroup F).subtype

/--
The specified map is surjective: `Function.Surjective
(higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F)`.
-/
theorem residueRootsOfUnityResidueHom_surjective
    [Finite F.residueField] :
    Function.Surjective
      (higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F) := by
  intro y
  rcases higherPrincipalUnitGroup.exists_residueRootsOfUnity_lift
      (F := F) y with
    ⟨u, hu, hres⟩
  exact ⟨⟨u, hu⟩, hres⟩

/-- A unit satisfying the Teichmuller equation is a root of
`X^(q - 1) - 1` over the valuation ring. -/
theorem residueRootPolynomial_isRoot_of_mem
    [Finite F.residueField] {u : F.valuationSubringˣ}
    (hu : u ∈ higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    (Polynomial.X ^ (Nat.card F.residueField - 1) - 1 :
        Polynomial F.valuationSubring).IsRoot
      (u : F.valuationSubring) := by
  rw [mem_rootsOfUnity] at hu
  have hpow :
      (u : F.valuationSubring) ^ (Nat.card F.residueField - 1) = 1 := by
    have hunit :=
      congrArg (fun z : F.valuationSubringˣ => (z : F.valuationSubring)) hu
    simpa using hunit
  exact Polynomial.IsRoot.def.mpr (by
    simp [Polynomial.eval_sub, hpow])

/-- The derivative of `X^(q - 1) - 1` at a valuation-ring unit is a unit.
This is the simple-root input for uniqueness of Teichmuller representatives. -/
theorem residueRootPolynomial_derivative_eval_isUnit
    [Finite F.residueField] (u : F.valuationSubringˣ) :
    IsUnit
      (((Polynomial.X ^ (Nat.card F.residueField - 1) - 1 :
          Polynomial F.valuationSubring).derivative).eval
        (u : F.valuationSubring)) := by
  let n := Nat.card F.residueField - 1
  let f : Polynomial F.valuationSubring := Polynomial.X ^ n - 1
  have hres :
      F.residueMap (f.derivative.eval (u : F.valuationSubring)) =
        ((f.map F.residueMap).derivative).eval
          (F.residueMap (u : F.valuationSubring)) := by
    calc
      F.residueMap (f.derivative.eval (u : F.valuationSubring)) =
          (f.derivative.map F.residueMap).eval
            (F.residueMap (u : F.valuationSubring)) := by
        exact (Polynomial.eval_map_apply (f := F.residueMap)
          (p := f.derivative) (u : F.valuationSubring)).symm
      _ = ((f.map F.residueMap).derivative).eval
          (F.residueMap (u : F.valuationSubring)) := by
        rw [Polynomial.derivative_map]
  have hsimple :
      ((f.map F.residueMap).derivative).eval
          (F.residueMap (u : F.valuationSubring)) ≠ 0 := by
    simpa [f, n, higherPrincipalUnitGroup.residueUnitHom] using
      higherPrincipalUnitGroup.residueRootPolynomial_derivative_eval_ne_zero
        (F := F) (higherPrincipalUnitGroup.residueUnitHom F u)
  exact
    (F.residue_ne_zero_iff_isUnit
      (f.derivative.eval (u : F.valuationSubring))).1
      (by
        rw [hres]
        exact hsimple)

/--
The specified map is injective: `Function.Injective
(higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F)`.
-/
theorem residueRootsOfUnityResidueHom_injective
    [Finite F.residueField] :
    Function.Injective
      (higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F) := by
  intro x y hxy
  let n := Nat.card F.residueField - 1
  let f : Polynomial F.valuationSubring := Polynomial.X ^ n - 1
  have hxroot :
      f.IsRoot ((x : F.valuationSubringˣ) : F.valuationSubring) := by
    dsimp [f, n]
    exact
      higherPrincipalUnitGroup.residueRootPolynomial_isRoot_of_mem
        (F := F) x.property
  have hyroot :
      f.IsRoot ((y : F.valuationSubringˣ) : F.valuationSubring) := by
    dsimp [f, n]
    exact
      higherPrincipalUnitGroup.residueRootPolynomial_isRoot_of_mem
        (F := F) y.property
  have hres :
      F.residueMap ((y : F.valuationSubringˣ) : F.valuationSubring) =
        F.residueMap ((x : F.valuationSubringˣ) : F.valuationSubring) := by
    have hval :=
      congrArg (fun z : F.residueFieldˣ => (z : F.residueField)) hxy
    simpa [higherPrincipalUnitGroup.residueRootsOfUnityResidueHom,
      higherPrincipalUnitGroup.residueUnitHom] using hval.symm
  have hderiv :
      IsUnit
        (f.derivative.eval
          ((x : F.valuationSubringˣ) : F.valuationSubring)) := by
    dsimp [f, n]
    exact
      higherPrincipalUnitGroup.residueRootPolynomial_derivative_eval_isUnit
        (F := F) (x : F.valuationSubringˣ)
  have hring :
      ((y : F.valuationSubringˣ) : F.valuationSubring) =
        ((x : F.valuationSubringˣ) : F.valuationSubring) :=
    F.toHenselianDVF.eq_of_isRoot_of_isRoot_of_residue_eq_of_derivative_isUnit
      (f := f) hxroot hyroot hres hderiv
  apply Subtype.ext
  apply Units.ext
  exact hring.symm

/--
The specified map is bijective: `Function.Bijective
(higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F)`.
-/
theorem residueRootsOfUnityResidueHom_bijective
    [Finite F.residueField] :
    Function.Bijective
      (higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F) :=
  ⟨higherPrincipalUnitGroup.residueRootsOfUnityResidueHom_injective F,
    higherPrincipalUnitGroup.residueRootsOfUnityResidueHom_surjective F⟩

/-- Hensel's splitting of the residue-unit map on the `(q - 1)`-roots of
unity: the Teichmuller representatives in `O^*` are exactly `κ^*`. -/
noncomputable def residueRootsOfUnityEquivResidueFieldUnits
    [Finite F.residueField] :
    higherPrincipalUnitGroup.residueRootsOfUnityGroup F ≃*
      F.residueFieldˣ :=
  MulEquiv.ofBijective
    (higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F)
    (higherPrincipalUnitGroup.residueRootsOfUnityResidueHom_bijective F)

/--
The defining evaluation formula for `residueRootsOfUnityEquivResidueFieldUnits` is
`higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F u =
higherPrincipalUnitGroup.residueUnitHom F u`.
-/
@[simp] theorem residueRootsOfUnityEquivResidueFieldUnits_apply
    [Finite F.residueField]
    (u : higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F u =
      higherPrincipalUnitGroup.residueUnitHom F u :=
  rfl
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.AutomorphismTransport
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

/-!
# Automorphism transport for principal units

A field automorphism preserving the chosen valuation ring acts on the valuation ring,
its residue field, its units, and every principal-unit quotient.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

/-- A field automorphism preserving the chosen valuation ring induces a ring
automorphism of the valuation ring.  This is the unit/residue source used
before invoking local reciprocity in the local-field arguments. -/
def valuationSubringRingEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring) :
    F.valuationSubring ≃+* F.valuationSubring :=
  RingEquiv.restrict e F.valuation.valuationSubring
    F.valuation.valuationSubring hmem

/-- A valuation-ring-preserving field automorphism preserves every power of the
maximal ideal of the chosen valuation ring. -/
theorem valuationSubringRingEquivOfPreserves_mem_maximalIdeal_pow_iff
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) (x : F.valuationSubring) :
    valuationSubringRingEquivOfPreserves F e hmem x ∈ F.maximalIdeal ^ n ↔
      x ∈ F.maximalIdeal ^ n := by
  let r := valuationSubringRingEquivOfPreserves F e hmem
  have hmax :
      F.maximalIdeal.map
          (r : F.valuationSubring →+* F.valuationSubring) =
        F.maximalIdeal :=
    IsLocalRing.map_ringEquiv_maximalIdeal r
  have hmap :
      (F.maximalIdeal ^ n).map (r : F.valuationSubring →+* F.valuationSubring) =
        F.maximalIdeal ^ n := by
    rw [Ideal.map_pow, hmax]
  constructor
  · intro hx
    rw [← hmap] at hx
    rw [Ideal.mem_map_iff_of_surjective
      (r : F.valuationSubring →+* F.valuationSubring) r.surjective] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have hy_eq : y = x := r.injective hyx
    simpa [hy_eq] using hy
  · intro hx
    rw [← hmap]
    exact Ideal.mem_map_of_mem (r : F.valuationSubring →+* F.valuationSubring) hx

/-- The residue-field automorphism induced by a field automorphism preserving
the chosen valuation ring. -/
noncomputable def valuationSubringResidueFieldEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring) :
    F.residueField ≃+* F.residueField := by
  let r := valuationSubringRingEquivOfPreserves F e hmem
  letI : IsLocalHom (r : F.valuationSubring →+* F.valuationSubring) :=
    IsLocalHom.of_surjective (r : F.valuationSubring →+* F.valuationSubring)
      r.surjective
  exact IsLocalRing.ResidueField.mapEquiv r

/--
Establishes the identity `valuationSubringResidueFieldEquivOfPreserves F e hmem (F.residueMap x) =
F.residueMap (valuationSubringRingEquivOfPreserves F e hmem x)`.
-/
@[simp] theorem valuationSubringResidueFieldEquivOfPreserves_apply_residue
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (x : F.valuationSubring) :
    valuationSubringResidueFieldEquivOfPreserves F e hmem (F.residueMap x) =
      F.residueMap (valuationSubringRingEquivOfPreserves F e hmem x) := by
  let r := valuationSubringRingEquivOfPreserves F e hmem
  let : IsLocalHom (r : F.valuationSubring →+* F.valuationSubring) :=
    IsLocalHom.of_surjective (r : F.valuationSubring →+* F.valuationSubring)
      r.surjective
  rfl

/-- The induced automorphism on valuation-ring units. -/
def valuationSubringUnitEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring) :
    F.valuationSubringˣ ≃* F.valuationSubringˣ :=
  Units.mapEquiv
    (valuationSubringRingEquivOfPreserves F e hmem).toMulEquiv

/--
The defining evaluation formula for `valuationSubringUnitEquivOfPreserves` is
`((valuationSubringUnitEquivOfPreserves F e hmem u : F.valuationSubringˣ) : F.valuationSubring) =
valuationSubringRingEquivOfPreserves F e hmem (u : F.valuationSubring)`.
-/
@[simp] theorem valuationSubringUnitEquivOfPreserves_apply
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (u : F.valuationSubringˣ) :
    ((valuationSubringUnitEquivOfPreserves F e hmem u :
        F.valuationSubringˣ) : F.valuationSubring) =
      valuationSubringRingEquivOfPreserves F e hmem
        (u : F.valuationSubring) :=
  rfl

/-- Compatibility between the induced unit action and the induced residue-field
action. -/
theorem residueUnitHom_valuationSubringUnitEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (u : F.valuationSubringˣ) :
    higherPrincipalUnitGroup.residueUnitHom F
        (valuationSubringUnitEquivOfPreserves F e hmem u) =
      Units.map
        (valuationSubringResidueFieldEquivOfPreserves F e hmem).toMonoidHom
        (higherPrincipalUnitGroup.residueUnitHom F u) := by
  apply Units.ext
  simp [higherPrincipalUnitGroup.residueUnitHom,
    valuationSubringUnitEquivOfPreserves_apply]

/-- The induced automorphism on valuation-ring units preserves every concrete
principal-unit level `U^n`. -/
theorem valuationSubringUnitEquivOfPreserves_mem_principalUnit_iff
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) (u : F.valuationSubringˣ) :
    valuationSubringUnitEquivOfPreserves F e hmem u ∈
        higherPrincipalUnitGroup F n ↔
      u ∈ higherPrincipalUnitGroup F n := by
  rw [higherPrincipalUnitGroup.mem_iff, higherPrincipalUnitGroup.mem_iff]
  have hsub :
      ((valuationSubringUnitEquivOfPreserves F e hmem u :
          F.valuationSubringˣ) : F.valuationSubring) - 1 =
        valuationSubringRingEquivOfPreserves F e hmem
          ((u : F.valuationSubring) - 1) := by
    simp [valuationSubringUnitEquivOfPreserves_apply]
  rw [hsub]
  exact valuationSubringRingEquivOfPreserves_mem_maximalIdeal_pow_iff F e hmem
    n ((u : F.valuationSubring) - 1)

/-- The subgroup map form of principal-unit preservation for a
valuation-ring-preserving field automorphism. -/
theorem higherPrincipalUnitGroup_map_valuationSubringUnitEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) :
    (higherPrincipalUnitGroup F n).map
        (valuationSubringUnitEquivOfPreserves F e hmem :
          F.valuationSubringˣ →* F.valuationSubringˣ) =
      higherPrincipalUnitGroup F n := by
  let ueq := valuationSubringUnitEquivOfPreserves F e hmem
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (valuationSubringUnitEquivOfPreserves_mem_principalUnit_iff
      F e hmem n v).2 hv
  · intro hu
    refine ⟨ueq.symm u, ?_, by simp [ueq]⟩
    exact (valuationSubringUnitEquivOfPreserves_mem_principalUnit_iff
      F e hmem n (ueq.symm u)).1 (by simpa [ueq] using hu)

/-- A valuation-ring-preserving field automorphism induces an automorphism on
`O^*/U^n` for every concrete principal-unit level. -/
noncomputable def unitsModPrincipalUnitEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) :
    F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n ≃*
      F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n :=
  QuotientGroup.congr (higherPrincipalUnitGroup F n)
    (higherPrincipalUnitGroup F n)
    (valuationSubringUnitEquivOfPreserves F e hmem)
    (higherPrincipalUnitGroup_map_valuationSubringUnitEquivOfPreserves F e hmem n)

/--
Establishes the identity `unitsModPrincipalUnitEquivOfPreserves F e hmem n (QuotientGroup.mk'
(higherPrincipalUnitGroup F n) u) = QuotientGroup.mk' (higherPrincipalUnitGroup F n)
(valuationSubringUnitEquivOfPreserves F e hmem u)`.
-/
@[simp] theorem unitsModPrincipalUnitEquivOfPreserves_mk
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) (u : F.valuationSubringˣ) :
    unitsModPrincipalUnitEquivOfPreserves F e hmem n
        (QuotientGroup.mk' (higherPrincipalUnitGroup F n) u) =
      QuotientGroup.mk' (higherPrincipalUnitGroup F n)
        (valuationSubringUnitEquivOfPreserves F e hmem u) :=
  rfl

/-- If the induced action on residue-field units is trivial, then the
valuation-ring unit displacement lies in the first principal-unit group. -/
theorem unitEquiv_div_mem_principalUnit_one_of_residueUnitHom_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ u : F.valuationSubringˣ,
        higherPrincipalUnitGroup.residueUnitHom F
            (valuationSubringUnitEquivOfPreserves F e hmem u) =
          higherPrincipalUnitGroup.residueUnitHom F u)
    (u : F.valuationSubringˣ) :
    valuationSubringUnitEquivOfPreserves F e hmem u / u ∈
      higherPrincipalUnitGroup F 1 := by
  rw [← higherPrincipalUnitGroup.residueUnitHom_eq_one_iff]
  rw [map_div, hres u]
  simp

/-- Quotient form of
`unitEquiv_div_mem_principalUnit_one_of_residueUnitHom_fixed`: residue-trivial
unit action fixes `O^*/U^1`. -/
theorem unitEquiv_mod_principalUnit_one_eq_of_residueUnitHom_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ u : F.valuationSubringˣ,
        higherPrincipalUnitGroup.residueUnitHom F
            (valuationSubringUnitEquivOfPreserves F e hmem u) =
          higherPrincipalUnitGroup.residueUnitHom F u)
    (u : F.valuationSubringˣ) :
    QuotientGroup.mk' (higherPrincipalUnitGroup F 1)
        (valuationSubringUnitEquivOfPreserves F e hmem u) =
      QuotientGroup.mk' (higherPrincipalUnitGroup F 1) u := by
  exact
    (QuotientGroup.eq_iff_div_mem
      (N := higherPrincipalUnitGroup F 1)
      (x := valuationSubringUnitEquivOfPreserves F e hmem u)
      (y := u)).2
      (unitEquiv_div_mem_principalUnit_one_of_residueUnitHom_fixed
        F e hmem hres u)

/-- Residue-field fixed-point form of
`unitEquiv_div_mem_principalUnit_one_of_residueUnitHom_fixed`: if the induced
residue-field automorphism is pointwise trivial, then every valuation-ring unit
has first-principal-unit displacement. -/
theorem unitEquiv_div_mem_principalUnit_one_of_residueFieldEquiv_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ x : F.residueField,
        valuationSubringResidueFieldEquivOfPreserves F e hmem x = x)
    (u : F.valuationSubringˣ) :
    valuationSubringUnitEquivOfPreserves F e hmem u / u ∈
      higherPrincipalUnitGroup F 1 :=
  unitEquiv_div_mem_principalUnit_one_of_residueUnitHom_fixed
    F e hmem
    (by
      intro v
      rw [residueUnitHom_valuationSubringUnitEquivOfPreserves]
      apply Units.ext
      exact hres
        ((higherPrincipalUnitGroup.residueUnitHom F v : F.residueFieldˣ) :
          F.residueField))
    u

/-- Quotient form of
`unitEquiv_div_mem_principalUnit_one_of_residueFieldEquiv_fixed`. -/
theorem unitEquiv_mod_principalUnit_one_eq_of_residueFieldEquiv_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ x : F.residueField,
        valuationSubringResidueFieldEquivOfPreserves F e hmem x = x)
    (u : F.valuationSubringˣ) :
    QuotientGroup.mk' (higherPrincipalUnitGroup F 1)
        (valuationSubringUnitEquivOfPreserves F e hmem u) =
      QuotientGroup.mk' (higherPrincipalUnitGroup F 1) u := by
  exact
    (QuotientGroup.eq_iff_div_mem
      (N := higherPrincipalUnitGroup F 1)
      (x := valuationSubringUnitEquivOfPreserves F e hmem u)
      (y := u)).2
      (unitEquiv_div_mem_principalUnit_one_of_residueFieldEquiv_fixed
        F e hmem hres u)

/-- If the induced residue-field automorphism is pointwise trivial, then the
induced automorphism of `O^*/U^1` is pointwise trivial. -/
theorem unitsModPrincipalUnitEquivOfPreserves_one_apply_eq_of_residueFieldEquiv_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ x : F.residueField,
        valuationSubringResidueFieldEquivOfPreserves F e hmem x = x)
    (q : F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F 1) :
    unitsModPrincipalUnitEquivOfPreserves F e hmem 1 q = q := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
    (higherPrincipalUnitGroup F 1) q
  rw [unitsModPrincipalUnitEquivOfPreserves_mk]
  exact unitEquiv_mod_principalUnit_one_eq_of_residueFieldEquiv_fixed
    F e hmem hres u

/-- Equivalence form of
`unitsModPrincipalUnitEquivOfPreserves_one_apply_eq_of_residueFieldEquiv_fixed`. -/
theorem unitsModPrincipalUnitEquivOfPreserves_one_eq_refl_of_residueFieldEquiv_fixed
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ x : F.residueField,
        valuationSubringResidueFieldEquivOfPreserves F e hmem x = x) :
    unitsModPrincipalUnitEquivOfPreserves F e hmem 1 =
      MulEquiv.refl (F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F 1) := by
  ext q
  exact
    unitsModPrincipalUnitEquivOfPreserves_one_apply_eq_of_residueFieldEquiv_fixed
      F e hmem hres q
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.ValuationExtension
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace ValuationTheory

/-!
# Valuation extensions

Mathlib's uniqueness criterion for valuations is expressed through
`Valuation.IsEquiv`: two valuations on the same field are equivalent exactly
when they have the same valuation subring.  The results here use the ambient
valued-extension property directly; no marker object is introduced.
-/

noncomputable section

universe u v w x y

namespace DiscreteValuationField
namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]

section EquivalentBase

variable {Gamma₁ Gamma₂ GammaL : Type*}
variable [LinearOrderedCommGroupWithZero Gamma₁]
variable [LinearOrderedCommGroupWithZero Gamma₂]
variable [LinearOrderedCommGroupWithZero GammaL]

/-- Replacing the base valuation by an equivalent valuation preserves the
extension relation. -/
theorem hasExtension_of_isEquiv_base
    {v₁ : _root_.Valuation K Gamma₁}
    {v₂ : _root_.Valuation K Gamma₂}
    {wL : _root_.Valuation L GammaL}
    (h : v₁.IsEquiv v₂) [v₂.HasExtension wL] :
    v₁.HasExtension wL where
  val_isEquiv_comap :=
    h.trans
      (_root_.Valuation.HasExtension.val_isEquiv_comap
        (vR := v₂) (vA := wL))

end EquivalentBase

section ComapAlongCompatibleEmbedding

variable {M : Type y} [Field M] [Algebra K M]
variable {GammaK GammaM : Type*}
variable [LinearOrderedCommGroupWithZero GammaK]
variable [LinearOrderedCommGroupWithZero GammaM]

/-- If an ambient valuation extends the base valuation, then its pullback
along any field embedding compatible with the two base embeddings also
extends the base valuation. -/
theorem hasExtension_comap_of_algebraMap_compatible
    {vK : _root_.Valuation K GammaK}
    {vM : _root_.Valuation M GammaM}
    (ι : L →+* M)
    (hι :
      ι.comp (algebraMap K L) =
        algebraMap K M)
    [vK.HasExtension vM] :
    vK.HasExtension (vM.comap ι) where
  val_isEquiv_comap := by
    rw [_root_.Valuation.isEquiv_iff_val_le_one]
    intro a
    change
      vK a ≤ 1 ↔
        vM (ι (algebraMap K L a)) ≤ 1
    rw [show ι (algebraMap K L a) = algebraMap K M a by
      exact DFunLike.congr_fun hι a]
    exact
      (_root_.Valuation.HasExtension.val_map_le_one_iff
        (vR := vK) (vA := vM) a).symm

end ComapAlongCompatibleEmbedding

section LocalValuationSubringMap

variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)

/-- A local map between the valuation rings, whose map on fraction fields is
the given algebra map, determines an extension of valuations.

The locality hypothesis is the essential point: if an element of the base
field is not integral, its inverse lies in the maximal ideal.  Locality sends
that inverse into the target maximal ideal, so the image of the original
element cannot be integral. -/
theorem valuation_hasExtension_of_local_valuationSubring_map
    (f : base.valuationSubring →+* target.valuationSubring)
    [IsLocalHom f]
    (hcoe : ∀ z : base.valuationSubring,
      ((f z : target.valuationSubring) : L) =
        algebraMap K L (z : K)) :
    base.valuation.HasExtension target.valuation := by
  apply _root_.Valuation.HasExtension.ofComapInteger
  ext z
  change
    algebraMap K L z ∈ target.valuation.valuationSubring ↔
      z ∈ base.valuation.valuationSubring
  constructor
  · intro hzTarget
    by_contra hzBase
    have hz_ne : z ≠ 0 := by
      intro hz
      subst z
      exact hzBase base.valuation.valuationSubring.zero_mem
    have hinvNonunit :
        z⁻¹ ∈ base.valuation.valuationSubring.nonunits :=
      (base.valuation.valuationSubring.inv_mem_nonunits_iff).2
        (Or.inr hzBase)
    let zinverse : base.valuationSubring :=
      ⟨z⁻¹,
        base.valuation.valuationSubring.nonunits_subset hinvNonunit⟩
    have hzinverseMaximal :
        zinverse ∈ IsLocalRing.maximalIdeal base.valuationSubring := by
      apply
        base.valuation.valuationSubring.coe_mem_nonunits_iff.mp
      exact hinvNonunit
    have hmapMaximal :
        f zinverse ∈ IsLocalRing.maximalIdeal target.valuationSubring :=
      map_nonunit f zinverse hzinverseMaximal
    let ztarget : target.valuationSubring :=
      ⟨algebraMap K L z, hzTarget⟩
    have hproduct : f zinverse * ztarget = 1 := by
      apply Subtype.ext
      change
        ((f zinverse : target.valuationSubring) : L) *
            algebraMap K L z =
          1
      rw [hcoe]
      change algebraMap K L (z⁻¹) * algebraMap K L z = 1
      rw [← map_mul, inv_mul_cancel₀ hz_ne, map_one]
    have hone :
        (1 : target.valuationSubring) ∈
          IsLocalRing.maximalIdeal target.valuationSubring := by
      rw [← hproduct]
      exact
        (IsLocalRing.maximalIdeal target.valuationSubring).mul_mem_right
          ztarget hmapMaximal
    exact
      (IsLocalRing.maximalIdeal.isMaximal target.valuationSubring).isPrime.one_notMem
        hone
  · intro hzBase
    let zbase : base.valuationSubring := ⟨z, hzBase⟩
    have hzMap :
        ((f zbase : target.valuationSubring) : L) ∈
          target.valuation.valuationSubring :=
      (f zbase).property
    rwa [hcoe] at hzMap

/-- An equivalence of valuation subrings whose underlying field map is the
given algebra map determines an extension of valuations.  Surjectivity makes
the induced ring homomorphism local, so this is the source-producing
equivalence form of
`valuation_hasExtension_of_local_valuationSubring_map`. -/
theorem valuation_hasExtension_of_valuationSubring_equiv
    (e : base.valuationSubring ≃+* target.valuationSubring)
    (hcoe : ∀ z : base.valuationSubring,
      ((e z : target.valuationSubring) : L) =
        algebraMap K L (z : K)) :
    base.valuation.HasExtension target.valuation := by
  let : IsLocalHom e.toRingHom :=
    IsLocalHom.of_surjective e.toRingHom e.surjective
  exact
    valuation_hasExtension_of_local_valuationSubring_map
      base target e.toRingHom hcoe

end LocalValuationSubringMap

section Pullback

variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

/-- The target valuation subring pulls back to the base valuation subring. -/
theorem comap_valuationSubring_eq_base :
    target.valuation.valuationSubring.comap (algebraMap K L) =
      base.valuation.valuationSubring := by
  ext a
  simp [Valuation.mem_valuationSubring_iff,
    _root_.Valuation.HasExtension.val_map_le_one_iff
      (vR := base.valuation) (vA := target.valuation)]

/-- Any valuation extending the base valuation has valuation subring pulling
back to the base valuation subring. -/
theorem comap_valuationSubring_eq_base_of_hasExtension
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma') [base.valuation.HasExtension v'] :
    v'.valuationSubring.comap (algebraMap K L) =
      base.valuation.valuationSubring := by
  ext a
  simp [Valuation.mem_valuationSubring_iff,
    _root_.Valuation.HasExtension.val_map_le_one_iff
      (vR := base.valuation) (vA := v')]

end Pullback

section Comparison

variable (target : CompleteDVF.{w, x} L)

/-- Equality of valuation subrings implies valuation equivalence. -/
theorem valuation_isEquiv_of_valuationSubring_eq
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma')
    (hsub : target.valuation.valuationSubring = v'.valuationSubring) :
    target.valuation.IsEquiv v' :=
  (_root_.Valuation.isEquiv_iff_valuationSubring target.valuation v').2 hsub

/-- Equivalent valuations have the same valuation subring. -/
theorem valuationSubring_eq_of_valuation_isEquiv
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    {v' : _root_.Valuation L Gamma'}
    (h : target.valuation.IsEquiv v') :
    target.valuation.valuationSubring = v'.valuationSubring :=
  (_root_.Valuation.isEquiv_iff_valuationSubring target.valuation v').1 h

/-- Valuation equivalence is exactly equality of valuation subrings. -/
theorem valuation_isEquiv_iff_valuationSubring_eq
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma') :
    target.valuation.IsEquiv v' ↔
      target.valuation.valuationSubring = v'.valuationSubring :=
  _root_.Valuation.isEquiv_iff_valuationSubring target.valuation v'

/-- Equality of valuation subrings is pointwise equality of membership. -/
theorem valuationSubring_eq_iff_mem_valuationSubring
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma') :
    target.valuation.valuationSubring = v'.valuationSubring ↔
      ∀ z : L, z ∈ target.valuation.valuationSubring ↔
        z ∈ v'.valuationSubring := by
  constructor
  · intro h z
    rw [h]
  · exact fun h => SetLike.ext h

/-- Valuation equivalence can be checked pointwise on valuation-ring
membership. -/
theorem valuation_isEquiv_iff_mem_valuationSubring
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma') :
    target.valuation.IsEquiv v' ↔
      ∀ z : L, z ∈ target.valuation.valuationSubring ↔
        z ∈ v'.valuationSubring := by
  rw [valuation_isEquiv_iff_valuationSubring_eq target v',
    valuationSubring_eq_iff_mem_valuationSubring target v']

/-- A pointwise valuation-ring membership criterion gives valuation
equivalence. -/
theorem valuation_isEquiv_of_mem_valuationSubring_iff
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma')
    (hmem : ∀ z : L,
      z ∈ target.valuation.valuationSubring ↔ z ∈ v'.valuationSubring) :
    target.valuation.IsEquiv v' :=
  valuation_isEquiv_of_valuationSubring_eq target v' (SetLike.ext hmem)

end Comparison
end ValuedExtension
end DiscreteValuationField
end
end ValuationTheory

end
