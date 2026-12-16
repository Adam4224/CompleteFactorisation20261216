-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Tactic

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.Units
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

namespace LocalFieldTheory

/-!
# Principal-unit filtrations

This file provides a theorem API for antitone principal-unit filtrations used by
ramification and norm arguments.
-/

universe u v

open scoped BigOperators

namespace DiscreteValuationField

/-- A generic antitone filtration by subgroups of a group.  No valued-field
semantics are asserted by this interface alone. -/
structure AntitoneSubgroupFiltration (G : Type u) [Group G] where
  /-- The subgroup at each natural-number filtration level. -/
  subgroup : ℕ → Subgroup G
  /-- Higher filtration levels are contained in lower ones. -/
  antitone : ∀ {m n : ℕ}, m ≤ n → subgroup n ≤ subgroup m

namespace AntitoneSubgroupFiltration

variable {G : Type u} [Group G] (U : AntitoneSubgroupFiltration G)

/-- The `n`-th principal-unit subgroup. -/
def principalUnitSubgroup (n : ℕ) : Subgroup G :=
  U.subgroup n

/-- Characterizes `x ∈ U.principalUnitSubgroup n` by the equivalent condition `x ∈ U.subgroup n`. -/
@[simp] theorem mem_principalUnitSubgroup_iff (n : ℕ) (x : G) :
    x ∈ U.principalUnitSubgroup n ↔ x ∈ U.subgroup n :=
  Iff.rfl

/-- Higher filtration levels are contained in lower levels. -/
theorem principalUnitSubgroup_antitone {m n : ℕ} (h : m ≤ n) :
    U.principalUnitSubgroup n ≤ U.principalUnitSubgroup m :=
  U.antitone h

/-- Establishes the membership statement `x ∈ U.principalUnitSubgroup m`. -/
theorem mem_of_mem_of_le {m n : ℕ} (h : m ≤ n) {x : G}
    (hx : x ∈ U.principalUnitSubgroup n) :
    x ∈ U.principalUnitSubgroup m :=
  U.principalUnitSubgroup_antitone h hx

/-- Establishes the membership statement `(1 : G) ∈ U.principalUnitSubgroup n`. -/
theorem one_mem_principalUnitSubgroup (n : ℕ) :
    (1 : G) ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup n).one_mem

/-- Establishes the membership statement `x * y ∈ U.principalUnitSubgroup n`. -/
theorem principalUnitSubgroup_mul_mem (n : ℕ) {x y : G}
    (hx : x ∈ U.principalUnitSubgroup n)
    (hy : y ∈ U.principalUnitSubgroup n) :
    x * y ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup n).mul_mem hx hy

/-- Establishes the membership statement `x⁻¹ ∈ U.principalUnitSubgroup n`. -/
theorem principalUnitSubgroup_inv_mem (n : ℕ) {x : G}
    (hx : x ∈ U.principalUnitSubgroup n) :
    x⁻¹ ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup n).inv_mem hx

/-- Establishes the membership statement `x / y ∈ U.principalUnitSubgroup n`. -/
theorem principalUnitSubgroup_div_mem (n : ℕ) {x y : G}
    (hx : x ∈ U.principalUnitSubgroup n)
    (hy : y ∈ U.principalUnitSubgroup n) :
    x / y ∈ U.principalUnitSubgroup n := by
  simpa [div_eq_mul_inv] using
    U.principalUnitSubgroup_mul_mem n hx (U.principalUnitSubgroup_inv_mem n hy)

/-- Establishes the membership statement `x ^ m ∈ U.principalUnitSubgroup n`. -/
theorem principalUnitSubgroup_pow_mem (n : ℕ) {x : G}
    (hx : x ∈ U.principalUnitSubgroup n) (m : ℕ) :
    x ^ m ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup n).pow_mem hx m

/-- Establishes the membership statement `x ^ m ∈ U.principalUnitSubgroup n`. -/
theorem principalUnitSubgroup_zpow_mem (n : ℕ) {x : G}
    (hx : x ∈ U.principalUnitSubgroup n) (m : ℤ) :
    x ^ m ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup n).zpow_mem hx m

/-- Multiplication on the right by a same-level element preserves membership. -/
theorem principalUnitSubgroup_mul_iff_right (n : ℕ) {x u : G}
    (hu : u ∈ U.principalUnitSubgroup n) :
    x * u ∈ U.principalUnitSubgroup n ↔ x ∈ U.principalUnitSubgroup n := by
  constructor
  · intro hxu
    have h : (x * u) * u⁻¹ ∈ U.principalUnitSubgroup n :=
      U.principalUnitSubgroup_mul_mem n hxu
        (U.principalUnitSubgroup_inv_mem n hu)
    simpa [mul_assoc] using h
  · intro hx
    exact U.principalUnitSubgroup_mul_mem n hx hu

/-- Multiplication on the left by a same-level element preserves membership. -/
theorem principalUnitSubgroup_mul_iff_left (n : ℕ) {u x : G}
    (hu : u ∈ U.principalUnitSubgroup n) :
    u * x ∈ U.principalUnitSubgroup n ↔ x ∈ U.principalUnitSubgroup n := by
  constructor
  · intro hux
    have h : u⁻¹ * (u * x) ∈ U.principalUnitSubgroup n :=
      U.principalUnitSubgroup_mul_mem n
        (U.principalUnitSubgroup_inv_mem n hu) hux
    simpa [mul_assoc] using h
  · intro hx
    exact U.principalUnitSubgroup_mul_mem n hu hx

/-- Dividing on the right by a same-level element preserves membership. -/
theorem principalUnitSubgroup_div_iff_right (n : ℕ) {x u : G}
    (hu : u ∈ U.principalUnitSubgroup n) :
    x / u ∈ U.principalUnitSubgroup n ↔ x ∈ U.principalUnitSubgroup n := by
  simpa [div_eq_mul_inv] using
    U.principalUnitSubgroup_mul_iff_right n (x := x) (u := u⁻¹)
      (U.principalUnitSubgroup_inv_mem n hu)

/-- Dividing a same-level element on the left by `x` detects membership of
`x`. -/
theorem principalUnitSubgroup_div_iff_left (n : ℕ) {u x : G}
    (hu : u ∈ U.principalUnitSubgroup n) :
    u / x ∈ U.principalUnitSubgroup n ↔ x ∈ U.principalUnitSubgroup n := by
  constructor
  · intro hux
    have h : u⁻¹ * (u / x) ∈ U.principalUnitSubgroup n :=
      U.principalUnitSubgroup_mul_mem n
        (U.principalUnitSubgroup_inv_mem n hu) hux
    have hxinv : x⁻¹ ∈ U.principalUnitSubgroup n := by
      simpa [div_eq_mul_inv, mul_assoc] using h
    simpa using U.principalUnitSubgroup_inv_mem n hxinv
  · intro hx
    exact U.principalUnitSubgroup_div_mem n hu hx

/-- In a normal principal-unit filtration subgroup, the right quotient `x / y`
and left quotient `y⁻¹ * x` give the same membership test. -/
theorem principalUnitSubgroup_div_mem_iff_inv_mul_mem
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] (x y : G) :
    x / y ∈ U.principalUnitSubgroup n ↔
      y⁻¹ * x ∈ U.principalUnitSubgroup n := by
  simpa [div_eq_mul_inv] using
    ((inferInstance : (U.principalUnitSubgroup n).Normal).mem_comm_iff
      (a := x) (b := y⁻¹))

/-- Left-quotient version of
`principalUnitSubgroup_div_mem_iff_inv_mul_mem`. -/
theorem principalUnitSubgroup_inv_mul_mem_iff_div_mem
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] (x y : G) :
    y⁻¹ * x ∈ U.principalUnitSubgroup n ↔
      x / y ∈ U.principalUnitSubgroup n :=
  (U.principalUnitSubgroup_div_mem_iff_inv_mul_mem n x y).symm

/-- Kernel criterion in the quotient by a principal-unit filtration subgroup. -/
theorem quotient_principalUnitSubgroup_mk_eq_one_iff
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] (x : G) :
    QuotientGroup.mk' (U.principalUnitSubgroup n) x = 1 ↔
      x ∈ U.principalUnitSubgroup n := by
  rw [QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff (N := U.principalUnitSubgroup n) x

/-- Equality in the quotient by a principal-unit filtration subgroup, in
right-quotient form. -/
theorem quotient_principalUnitSubgroup_mk_eq_iff_div_mem
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] (x y : G) :
    QuotientGroup.mk' (U.principalUnitSubgroup n) x =
        QuotientGroup.mk' (U.principalUnitSubgroup n) y ↔
      x / y ∈ U.principalUnitSubgroup n := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := U.principalUnitSubgroup n) (x := x) (y := y))

/-- Equality in the quotient by a principal-unit filtration subgroup, in
left-quotient form. -/
theorem quotient_principalUnitSubgroup_mk_eq_iff_inv_mul_mem
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] (x y : G) :
    QuotientGroup.mk' (U.principalUnitSubgroup n) x =
        QuotientGroup.mk' (U.principalUnitSubgroup n) y ↔
      y⁻¹ * x ∈ U.principalUnitSubgroup n := by
  rw [U.quotient_principalUnitSubgroup_mk_eq_iff_div_mem n x y,
    U.principalUnitSubgroup_div_mem_iff_inv_mul_mem n x y]

/-- The natural map from a finer filtration quotient to a coarser filtration
quotient.  If `m ≤ n`, then `U^n ≤ U^m`, so quotienting by `U^n` maps to
quotienting by `U^m`. -/
def quotient_principalUnitSubgroup_mapOfLe {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    G ⧸ U.principalUnitSubgroup n →*
      G ⧸ U.principalUnitSubgroup m :=
  QuotientGroup.map (U.principalUnitSubgroup n) (U.principalUnitSubgroup m)
    (MonoidHom.id G) (by
      intro x hx
      exact U.mem_of_mem_of_le hmn hx)

/--
The defining evaluation formula for `quotient_principalUnitSubgroup_mapOfLe` is
`U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk x) = QuotientGroup.mk x`.
-/
@[simp] theorem quotient_principalUnitSubgroup_mapOfLe_apply_mk
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk x) =
      QuotientGroup.mk x :=
  rfl

/--
Establishes the identity `U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk'
(U.principalUnitSubgroup n) x) = QuotientGroup.mk' (U.principalUnitSubgroup m) x`.
-/
@[simp] theorem quotient_principalUnitSubgroup_mapOfLe_apply_mk'
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) =
      QuotientGroup.mk' (U.principalUnitSubgroup m) x :=
  rfl

/-- The class of `U^m` inside `G ⧸ U^n`.  For `m ≤ n`, this is the kernel of
the natural map `G ⧸ U^n →* G ⧸ U^m`. -/
def principalUnitSubgroupClassInQuotient (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal] :
    Subgroup (G ⧸ U.principalUnitSubgroup n) :=
  Subgroup.map (QuotientGroup.mk' (U.principalUnitSubgroup n))
    (U.principalUnitSubgroup m)

/-- The subgroup appearing in `(U.principalUnitSubgroupClassInQuotient m n).Normal` is normal. -/
instance principalUnitSubgroupClassInQuotient_normal
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (U.principalUnitSubgroupClassInQuotient m n).Normal := by
  dsimp [principalUnitSubgroupClassInQuotient]
  infer_instance

/--
Characterizes `q ∈ U.principalUnitSubgroupClassInQuotient m n` by the equivalent condition `∃ x :
G, x ∈ U.principalUnitSubgroup m ∧ QuotientGroup.mk' (U.principalUnitSubgroup n) x = q`.
-/
theorem mem_principalUnitSubgroupClassInQuotient_iff
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    q ∈ U.principalUnitSubgroupClassInQuotient m n ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = q :=
  Iff.rfl

/--
Establishes the membership statement `QuotientGroup.mk' (U.principalUnitSubgroup n) x ∈
U.principalUnitSubgroupClassInQuotient m n`.
-/
theorem principalUnitSubgroupClassInQuotient_mk_mem
    {m n : ℕ} [(U.principalUnitSubgroup n).Normal] {x : G}
    (hx : x ∈ U.principalUnitSubgroup m) :
    QuotientGroup.mk' (U.principalUnitSubgroup n) x ∈
      U.principalUnitSubgroupClassInQuotient m n :=
  Subgroup.mem_map_of_mem
    (QuotientGroup.mk' (U.principalUnitSubgroup n)) hx

/-- The subquotient `U^m/U^n` of a principal-unit filtration.  Under
`m ≤ n`, antitonicity makes this the usual quotient of `U^m` by `U^n`. -/
def principalUnitSubquotient (m n : ℕ) : Type u :=
  U.principalUnitSubgroup m ⧸
    (U.principalUnitSubgroup n).subgroupOf (U.principalUnitSubgroup m)

/--
Equips the target with its canonical `Group` structure, namely `Group (U.principalUnitSubquotient
m n)`.
-/
instance principalUnitSubquotientGroup
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    Group (U.principalUnitSubquotient m n) := by
  change Group
    (U.principalUnitSubgroup m ⧸
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m))
  infer_instance

/-- Explicit access to the concrete quotient representation. -/
def principalUnitSubquotientConcreteEquiv
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitSubquotient m n ≃*
      (U.principalUnitSubgroup m ⧸
        (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup m)) := by
  change
    (U.principalUnitSubgroup m ⧸
        (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup m)) ≃*
      (U.principalUnitSubgroup m ⧸
        (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup m))
  exact MulEquiv.refl _

/-- A subquotient of a commutative principal-unit filtration retains the
commutative group structure of its concrete quotient representation. -/
instance principalUnitSubquotientCommGroup
    {H : Type u} [CommGroup H] (V : AntitoneSubgroupFiltration H)
    (m n : ℕ) [(V.principalUnitSubgroup n).Normal] :
    CommGroup (V.principalUnitSubquotient m n) :=
  { (inferInstance : Group (V.principalUnitSubquotient m n)) with
    mul_comm := fun x y => by
      apply (V.principalUnitSubquotientConcreteEquiv m n).injective
      simp only [map_mul]
      exact mul_comm _ _ }

/-- The canonical class map `U^m → U^m/U^n`. -/
def principalUnitSubquotientMk
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitSubgroup m →* U.principalUnitSubquotient m n := by
  change U.principalUnitSubgroup m →*
    (U.principalUnitSubgroup m ⧸
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m))
  exact QuotientGroup.mk'
    ((U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m))

/--
Establishes the identity `U.principalUnitSubquotientConcreteEquiv m n
(U.principalUnitSubquotientMk m n x) = QuotientGroup.mk x`.
-/
@[simp]
theorem principalUnitSubquotientConcreteEquiv_mk
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal]
    (x : U.principalUnitSubgroup m) :
    U.principalUnitSubquotientConcreteEquiv m n
        (U.principalUnitSubquotientMk m n x) =
      QuotientGroup.mk x :=
  rfl

/-- The specified map is surjective: `Function.Surjective (U.principalUnitSubquotientMk m n)`. -/
theorem principalUnitSubquotientMk_surjective
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    Function.Surjective (U.principalUnitSubquotientMk m n) :=
  QuotientGroup.mk'_surjective
    ((U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m))

/-- Eliminate a principal-unit subquotient through its canonical map. -/
protected theorem principalUnitSubquotient.inductionOn
    (m n : ℕ) [(U.principalUnitSubgroup n).Normal]
    {motive : U.principalUnitSubquotient m n → Prop}
    (q : U.principalUnitSubquotient m n)
    (h : ∀ x : U.principalUnitSubgroup m,
      motive (U.principalUnitSubquotientMk m n x)) :
    motive q := by
  change motive
    (show U.principalUnitSubgroup m ⧸
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m) from q)
  refine QuotientGroup.induction_on q ?_
  intro x
  exact h x

/-- Descend a homomorphism that kills `U^n` inside `U^m`. -/
def principalUnitSubquotientLift
    {H : Type*} [Group H] (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    (f : U.principalUnitSubgroup m →* H)
    (h : (U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m) ≤ f.ker) :
    U.principalUnitSubquotient m n →* H := by
  change
    (U.principalUnitSubgroup m ⧸
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m)) →* H
  exact QuotientGroup.lift
    ((U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m)) f h

/--
Establishes the identity `U.principalUnitSubquotientLift m n f h (U.principalUnitSubquotientMk m n
x) = f x`.
-/
@[simp]
theorem principalUnitSubquotientLift_mk
    {H : Type*} [Group H] (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    (f : U.principalUnitSubgroup m →* H)
    (h : (U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m) ≤ f.ker)
    (x : U.principalUnitSubgroup m) :
    U.principalUnitSubquotientLift m n f h
        (U.principalUnitSubquotientMk m n x) = f x :=
  rfl

/-- The principal-unit graded piece `U^n/U^{n+1}`. -/
def principalUnitGradedPiece (n : ℕ) : Type u :=
  U.principalUnitSubquotient n (n + 1)

/--
Equips the target with its canonical `Group` structure, namely `Group (U.principalUnitGradedPiece
n)`.
-/
instance principalUnitGradedPieceGroup
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal] :
    Group (U.principalUnitGradedPiece n) := by
  change Group (U.principalUnitSubquotient n (n + 1))
  infer_instance

/-- The canonical class map into the adjacent graded piece. -/
def principalUnitGradedPieceMk
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal] :
    U.principalUnitSubgroup n →* U.principalUnitGradedPiece n := by
  change U.principalUnitSubgroup n →*
    U.principalUnitSubquotient n (n + 1)
  exact U.principalUnitSubquotientMk n (n + 1)

/-- Explicit identification of a graded piece with its named adjacent
subquotient. -/
def principalUnitGradedPieceEquivSubquotient
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal] :
    U.principalUnitGradedPiece n ≃*
      U.principalUnitSubquotient n (n + 1) := by
  change U.principalUnitSubquotient n (n + 1) ≃*
    U.principalUnitSubquotient n (n + 1)
  exact MulEquiv.refl _

/-- The type in `Finite (U.principalUnitGradedPiece n)` is finite. -/
noncomputable instance principalUnitGradedPieceFinite
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal]
    [Finite (U.principalUnitSubquotient n (n + 1))] :
    Finite (U.principalUnitGradedPiece n) :=
  Finite.of_equiv (U.principalUnitSubquotient n (n + 1))
    (U.principalUnitGradedPieceEquivSubquotient n).symm.toEquiv

/-- Cardinality bridge between the adjacent named subquotient and the graded
piece wrapper. -/
theorem card_principalUnitSubquotient_succ_eq_gradedPiece
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal]
    [Finite (U.principalUnitSubquotient n (n + 1))] :
    Nat.card (U.principalUnitSubquotient n (n + 1)) =
      Nat.card (U.principalUnitGradedPiece n) :=
  Nat.card_congr (U.principalUnitGradedPieceEquivSubquotient n).symm.toEquiv

/-- Representative criterion for the identity in `U^m/U^n`. -/
theorem principalUnitSubquotient_mk_eq_one_iff
    {m n : ℕ} [(U.principalUnitSubgroup n).Normal]
    (x : U.principalUnitSubgroup m) :
    U.principalUnitSubquotientMk m n x = 1 ↔
      (x : G) ∈ U.principalUnitSubgroup n := by
  change (QuotientGroup.mk x :
      U.principalUnitSubgroup m ⧸
        (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup m)) =
    1 ↔ x ∈ (U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m)
  exact QuotientGroup.eq_one_iff
    (N := (U.principalUnitSubgroup n).subgroupOf
      (U.principalUnitSubgroup m)) x

/-- Representative equality criterion in `U^m/U^n`, in right-quotient form. -/
theorem principalUnitSubquotient_mk_eq_iff_div_mem
    {m n : ℕ} [(U.principalUnitSubgroup n).Normal]
    (x y : U.principalUnitSubgroup m) :
    U.principalUnitSubquotientMk m n x =
      U.principalUnitSubquotientMk m n y ↔
      ((x / y : U.principalUnitSubgroup m) : G) ∈
        U.principalUnitSubgroup n := by
  change (QuotientGroup.mk x :
      U.principalUnitSubgroup m ⧸
        (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup m)) =
    QuotientGroup.mk y ↔ _
  simpa [Subgroup.mem_subgroupOf] using
    (QuotientGroup.eq_iff_div_mem
      (N := (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m)) (x := x) (y := y))

/-- Representative equality criterion in `U^m/U^n`, in left-quotient form. -/
theorem principalUnitSubquotient_mk_eq_iff_inv_mul_mem
    {m n : ℕ} [(U.principalUnitSubgroup n).Normal]
    (x y : U.principalUnitSubgroup m) :
    U.principalUnitSubquotientMk m n x =
      U.principalUnitSubquotientMk m n y ↔
      ((y⁻¹ * x : U.principalUnitSubgroup m) : G) ∈
        U.principalUnitSubgroup n := by
  rw [U.principalUnitSubquotient_mk_eq_iff_div_mem x y]
  simpa [div_eq_mul_inv, Subgroup.mem_subgroupOf] using
    ((inferInstance :
      ((U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m)).Normal).mem_comm_iff
        (a := x) (b := y⁻¹))

/-- The map from `U^m` into `G/U^n`. -/
def principalUnitSubgroupToQuotient {m n : ℕ} (_hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitSubgroup m →* G ⧸ U.principalUnitSubgroup n :=
  (QuotientGroup.mk' (U.principalUnitSubgroup n)).comp
    (U.principalUnitSubgroup m).subtype

/--
The defining evaluation formula for `principalUnitSubgroupToQuotient` is
`U.principalUnitSubgroupToQuotient hmn x = QuotientGroup.mk' (U.principalUnitSubgroup n) (x : G)`.
-/
@[simp] theorem principalUnitSubgroupToQuotient_apply
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal]
    (x : U.principalUnitSubgroup m) :
    U.principalUnitSubgroupToQuotient hmn x =
      QuotientGroup.mk' (U.principalUnitSubgroup n) (x : G) :=
  rfl

/-- The kernel of `U^m → G/U^n` is `U^n` inside `U^m`. -/
theorem principalUnitSubgroupToQuotient_ker_eq
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal] :
    (U.principalUnitSubgroupToQuotient hmn).ker =
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup m) := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  rw [principalUnitSubgroupToQuotient_apply, QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff (N := U.principalUnitSubgroup n) (x : G)

/-- The range of `U^m → G/U^n` is the class of `U^m` in `G/U^n`. -/
theorem principalUnitSubgroupToQuotient_range_eq_classInQuotient
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal] :
    (U.principalUnitSubgroupToQuotient hmn).range =
      U.principalUnitSubgroupClassInQuotient m n := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x : G), x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The subquotient `U^m/U^n` as the class of `U^m` inside `G/U^n`. -/
noncomputable def principalUnitSubquotientEquivClassInQuotientOfLe
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitSubquotient m n ≃*
      U.principalUnitSubgroupClassInQuotient m n :=
  (U.principalUnitSubquotientConcreteEquiv m n).trans
    ((QuotientGroup.quotientMulEquivOfEq
        (U.principalUnitSubgroupToQuotient_ker_eq hmn).symm).trans
      ((QuotientGroup.quotientKerEquivRange
        (U.principalUnitSubgroupToQuotient hmn)).trans
          (MulEquiv.subgroupCongr
            (U.principalUnitSubgroupToQuotient_range_eq_classInQuotient hmn))))

/--
Establishes the identity `((U.principalUnitSubquotientEquivClassInQuotientOfLe hmn
(U.principalUnitSubquotientMk m n x) : U.principalUnitSubgroupClassInQuotient m n) : G ⧸
U.principalUnitSubgroup n) = QuotientGroup.mk' (U.principalUnitSubgroup n) (x : G)`.
-/
@[simp] theorem coe_principalUnitSubquotientEquivClassInQuotientOfLe_mk
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal]
    (x : U.principalUnitSubgroup m) :
    ((U.principalUnitSubquotientEquivClassInQuotientOfLe hmn
        (U.principalUnitSubquotientMk m n x) :
      U.principalUnitSubgroupClassInQuotient m n) :
      G ⧸ U.principalUnitSubgroup n) =
      QuotientGroup.mk' (U.principalUnitSubgroup n) (x : G) := by
  simp [principalUnitSubquotientEquivClassInQuotientOfLe]
  rfl

/-- The graded piece `U^n/U^{n+1}` as the class of `U^n` inside
`G/U^{n+1}`. -/
noncomputable def principalUnitGradedPieceEquivClassInQuotient
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal] :
    U.principalUnitGradedPiece n ≃*
      U.principalUnitSubgroupClassInQuotient n (n + 1) :=
  (U.principalUnitGradedPieceEquivSubquotient n).trans
    (U.principalUnitSubquotientEquivClassInQuotientOfLe (Nat.le_succ n))

/--
Establishes the identity `((U.principalUnitGradedPieceEquivClassInQuotient n
(U.principalUnitGradedPieceMk n x) : U.principalUnitSubgroupClassInQuotient n (n + 1)) : G ⧸
U.principalUnitSubgroup (n + 1)) = QuotientGroup.mk' (U.principalUnitSubgroup (n + 1)) (x : G)`.
-/
@[simp] theorem coe_principalUnitGradedPieceEquivClassInQuotient_mk
    (n : ℕ) [(U.principalUnitSubgroup (n + 1)).Normal]
    (x : U.principalUnitSubgroup n) :
    ((U.principalUnitGradedPieceEquivClassInQuotient n
        (U.principalUnitGradedPieceMk n x) :
      U.principalUnitSubgroupClassInQuotient n (n + 1)) :
      G ⧸ U.principalUnitSubgroup (n + 1)) =
      QuotientGroup.mk' (U.principalUnitSubgroup (n + 1)) (x : G) := by
  exact U.coe_principalUnitSubquotientEquivClassInQuotientOfLe_mk
    (Nat.le_succ n) x

/-- Kernel criterion on representatives for the natural map
`G ⧸ U^n →* G ⧸ U^m`. -/
theorem quotient_principalUnitSubgroup_mapOfLe_mk_eq_one_iff
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk x) = 1 ↔
      x ∈ U.principalUnitSubgroup m := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_apply_mk hmn x]
  exact QuotientGroup.eq_one_iff (N := U.principalUnitSubgroup m) x

/-- Equality criterion on representatives after the natural map
`G ⧸ U^n →* G ⧸ U^m`, in right-quotient form. -/
theorem quotient_principalUnitSubgroup_mapOfLe_mk_eq_iff_div_mem
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x y : G) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk x) =
        U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk y) ↔
      x / y ∈ U.principalUnitSubgroup m := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_apply_mk hmn x,
    U.quotient_principalUnitSubgroup_mapOfLe_apply_mk hmn y]
  simpa using
    (QuotientGroup.eq_iff_div_mem
      (N := U.principalUnitSubgroup m) (x := x) (y := y))

/-- Equality criterion on representatives after the natural map
`G ⧸ U^n →* G ⧸ U^m`, in left-quotient form. -/
theorem quotient_principalUnitSubgroup_mapOfLe_mk_eq_iff_inv_mul_mem
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x y : G) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk x) =
        U.quotient_principalUnitSubgroup_mapOfLe hmn (QuotientGroup.mk y) ↔
      y⁻¹ * x ∈ U.principalUnitSubgroup m := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_mk_eq_iff_div_mem hmn x y,
    U.principalUnitSubgroup_div_mem_iff_inv_mul_mem m x y]

/-- The natural map between filtration quotients is surjective. -/
theorem quotient_principalUnitSubgroup_mapOfLe_surjective
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    Function.Surjective (U.quotient_principalUnitSubgroup_mapOfLe hmn) := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  exact ⟨QuotientGroup.mk x,
    U.quotient_principalUnitSubgroup_mapOfLe_apply_mk hmn x⟩

/-- The natural map between filtration quotients has full range. -/
theorem quotient_principalUnitSubgroup_mapOfLe_range_eq_top
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (U.quotient_principalUnitSubgroup_mapOfLe hmn).range = ⊤ := by
  rw [MonoidHom.range_eq_top]
  exact U.quotient_principalUnitSubgroup_mapOfLe_surjective hmn

/-- The kernel of `G ⧸ U^n →* G ⧸ U^m` is the image of `U^m` in
`G ⧸ U^n`. -/
theorem quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (U.quotient_principalUnitSubgroup_mapOfLe hmn).ker =
      U.principalUnitSubgroupClassInQuotient m n := by
  exact (QuotientGroup.ker_map (U.principalUnitSubgroup n)
    (U.principalUnitSubgroup m) (MonoidHom.id G) (by
      intro x hx
      exact U.mem_of_mem_of_le hmn hx)).trans
    (congrArg (Subgroup.map (QuotientGroup.mk' (U.principalUnitSubgroup n)))
      (Subgroup.comap_id (U.principalUnitSubgroup m)))

/-- Level-change maps send the class of `U^l` in `G/U^n` into the class of
`U^l` in `G/U^m`, for `l ≤ m ≤ n`. -/
theorem quotient_principalUnitSubgroup_mapOfLe_mem_classInQuotient
    {l m n : ℕ} (_hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    {q : G ⧸ U.principalUnitSubgroup n}
    (hq : q ∈ U.principalUnitSubgroupClassInQuotient l n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q ∈
      U.principalUnitSubgroupClassInQuotient l m := by
  rcases (U.mem_principalUnitSubgroupClassInQuotient_iff l n q).1 hq with
    ⟨x, hx, hxq⟩
  rw [← hxq, U.quotient_principalUnitSubgroup_mapOfLe_apply_mk']
  exact U.principalUnitSubgroupClassInQuotient_mk_mem hx

/-- The level-change map restricted to principal-unit classes:
`U^l/U^n → U^l/U^m`, for `l ≤ m ≤ n`. -/
def principalUnitClassMapOfLe {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    U.principalUnitSubgroupClassInQuotient l n →*
      U.principalUnitSubgroupClassInQuotient l m :=
  ((U.quotient_principalUnitSubgroup_mapOfLe hmn).domRestrict
      (U.principalUnitSubgroupClassInQuotient l n)).codRestrict
    (U.principalUnitSubgroupClassInQuotient l m)
    (by
      intro q
      exact U.quotient_principalUnitSubgroup_mapOfLe_mem_classInQuotient
        hlm hmn q.property)

/--
The defining evaluation formula for `principalUnitClassMapOfLe` is `((U.principalUnitClassMapOfLe
hlm hmn q : U.principalUnitSubgroupClassInQuotient l m) : G ⧸ U.principalUnitSubgroup m) =
U.quotient_principalUnitSubgroup_mapOfLe hmn (q : G ⧸ U.principalUnitSubgroup n)`.
-/
@[simp] theorem principalUnitClassMapOfLe_apply {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : U.principalUnitSubgroupClassInQuotient l n) :
    ((U.principalUnitClassMapOfLe hlm hmn q :
      U.principalUnitSubgroupClassInQuotient l m) :
      G ⧸ U.principalUnitSubgroup m) =
      U.quotient_principalUnitSubgroup_mapOfLe hmn
        (q : G ⧸ U.principalUnitSubgroup n) :=
  rfl

/-- The restricted map `U^l/U^n → U^l/U^m` has kernel `U^m/U^n`. -/
theorem principalUnitClassMapOfLe_ker_eq {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (U.principalUnitClassMapOfLe hlm hmn).ker =
      (U.principalUnitSubgroupClassInQuotient m n).subgroupOf
        (U.principalUnitSubgroupClassInQuotient l n) := by
  ext q
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hq
    have hq' := congrArg Subtype.val hq
    change
      U.quotient_principalUnitSubgroup_mapOfLe hmn
          (q : G ⧸ U.principalUnitSubgroup n) = 1 at hq'
    rw [← U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient hmn,
      MonoidHom.mem_ker]
    exact hq'
  · intro hq
    apply Subtype.ext
    change
      U.quotient_principalUnitSubgroup_mapOfLe hmn
          (q : G ⧸ U.principalUnitSubgroup n) = 1
    rw [← MonoidHom.mem_ker,
      U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient hmn]
    exact hq

/-- The restricted map `U^l/U^n → U^l/U^m` is surjective. -/
theorem principalUnitClassMapOfLe_surjective {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    Function.Surjective (U.principalUnitClassMapOfLe hlm hmn) := by
  intro q
  rcases q with ⟨q, hq⟩
  rcases (U.mem_principalUnitSubgroupClassInQuotient_iff l m q).1 hq with
    ⟨x, hx, hxq⟩
  refine ⟨⟨QuotientGroup.mk' (U.principalUnitSubgroup n) x,
    U.principalUnitSubgroupClassInQuotient_mk_mem hx⟩, ?_⟩
  apply Subtype.ext
  rw [U.principalUnitClassMapOfLe_apply, U.quotient_principalUnitSubgroup_mapOfLe_apply_mk']
  exact hxq

/-- First isomorphism theorem inside principal-unit classes:
`(U^l/U^n)/ker(U^l/U^n → U^l/U^m) ≃ U^l/U^m`, for `l ≤ m ≤ n`.
The kernel is identified with `U^m/U^n` by
`principalUnitClassMapOfLe_ker_eq`. -/
noncomputable def principalUnitClassQuotientKerEquivClassOfLe {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    U.principalUnitSubgroupClassInQuotient l n ⧸
        (U.principalUnitClassMapOfLe hlm hmn).ker ≃*
      U.principalUnitSubgroupClassInQuotient l m :=
  QuotientGroup.quotientKerEquivOfSurjective
    (U.principalUnitClassMapOfLe hlm hmn)
    (U.principalUnitClassMapOfLe_surjective hlm hmn)

/--
Establishes the identity `U.principalUnitClassQuotientKerEquivClassOfLe hlm hmn (QuotientGroup.mk'
(U.principalUnitClassMapOfLe hlm hmn).ker q) = U.principalUnitClassMapOfLe hlm hmn q`.
-/
@[simp] theorem principalUnitClassQuotientKerEquivClassOfLe_mk'
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : U.principalUnitSubgroupClassInQuotient l n) :
    U.principalUnitClassQuotientKerEquivClassOfLe hlm hmn
        (QuotientGroup.mk' (U.principalUnitClassMapOfLe hlm hmn).ker q) =
      U.principalUnitClassMapOfLe hlm hmn q := by
  exact QuotientGroup.kerLift_mk (U.principalUnitClassMapOfLe hlm hmn) q

/-- The subgroup of `U^l/U^n` represented by `U^m/U^n` is canonically
the class of `U^m` in `G/U^n`. -/
noncomputable def principalUnitClassSubgroupOfEquivClassOfLe {l m n : ℕ}
    (hlm : l ≤ m) [(U.principalUnitSubgroup n).Normal] :
    (U.principalUnitSubgroupClassInQuotient m n).subgroupOf
        (U.principalUnitSubgroupClassInQuotient l n) ≃*
      U.principalUnitSubgroupClassInQuotient m n where
  toFun q :=
    ⟨((q : U.principalUnitSubgroupClassInQuotient l n) :
        G ⧸ U.principalUnitSubgroup n), by
      exact q.property⟩
  invFun q :=
    ⟨⟨(q : G ⧸ U.principalUnitSubgroup n), by
        rcases (U.mem_principalUnitSubgroupClassInQuotient_iff m n
            (q : G ⧸ U.principalUnitSubgroup n)).1 q.property with
          ⟨x, hx, hxq⟩
        exact ⟨x, U.mem_of_mem_of_le hlm hx, hxq⟩⟩, by
      change (q : G ⧸ U.principalUnitSubgroup n) ∈
        U.principalUnitSubgroupClassInQuotient m n
      exact q.property⟩
  left_inv q := by
    ext
    rfl
  right_inv q := by
    ext
    rfl
  map_mul' q r := by
    ext
    rfl

/-- Kernel form of `principalUnitClassMapOfLe_ker_eq`, with the kernel
identified as the class `U^m/U^n`. -/
noncomputable def principalUnitClassMapOfLeKerEquivClass {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (U.principalUnitClassMapOfLe hlm hmn).ker ≃*
      U.principalUnitSubgroupClassInQuotient m n :=
  (MulEquiv.subgroupCongr
      (U.principalUnitClassMapOfLe_ker_eq hlm hmn)).trans
    (U.principalUnitClassSubgroupOfEquivClassOfLe hlm)

/-- Cardinality multiplication for three levels of a principal-unit
filtration: `#(U^l/U^n) = #(U^m/U^n) * #(U^l/U^m)`. -/
theorem card_principalUnitClassInQuotient_eq_mul_of_le {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    [Finite (U.principalUnitSubgroupClassInQuotient l n)]
    [Finite (U.principalUnitSubgroupClassInQuotient m n)]
    [Finite (U.principalUnitSubgroupClassInQuotient l m)] :
    Nat.card (U.principalUnitSubgroupClassInQuotient l n) =
      Nat.card (U.principalUnitSubgroupClassInQuotient m n) *
        Nat.card (U.principalUnitSubgroupClassInQuotient l m) := by
  let φ := U.principalUnitClassMapOfLe hlm hmn
  calc
    Nat.card (U.principalUnitSubgroupClassInQuotient l n) =
        Nat.card φ.ker * φ.ker.index := by
          exact (Subgroup.card_mul_index φ.ker).symm
    _ =
        Nat.card (U.principalUnitSubgroupClassInQuotient m n) *
          Nat.card ((U.principalUnitSubgroupClassInQuotient l n) ⧸ φ.ker) := by
          rw [Subgroup.index_eq_card]
          rw [Nat.card_congr
            (U.principalUnitClassMapOfLeKerEquivClass hlm hmn).toEquiv]
    _ =
        Nat.card (U.principalUnitSubgroupClassInQuotient m n) *
          Nat.card (U.principalUnitSubgroupClassInQuotient l m) := by
          rw [Nat.card_congr
            (U.principalUnitClassQuotientKerEquivClassOfLe hlm hmn).toEquiv]

/-- Cardinality form of the class/subquotient identification. -/
theorem card_principalUnitSubquotient_eq_classInQuotient_of_le
    {m n : ℕ} (hmn : m ≤ n) [(U.principalUnitSubgroup n).Normal]
    [Finite (U.principalUnitSubquotient m n)]
    [Finite (U.principalUnitSubgroupClassInQuotient m n)] :
    Nat.card (U.principalUnitSubquotient m n) =
      Nat.card (U.principalUnitSubgroupClassInQuotient m n) := by
  rw [Nat.card_congr
    (U.principalUnitSubquotientEquivClassInQuotientOfLe hmn).toEquiv]

/-- The degenerate subquotient `U^n/U^n` has cardinality one. -/
theorem card_principalUnitSubquotient_self
    (n : ℕ) [(U.principalUnitSubgroup n).Normal]
    [Finite (U.principalUnitSubquotient n n)] :
    Nat.card (U.principalUnitSubquotient n n) = 1 := by
  have htop :
      (U.principalUnitSubgroup n).subgroupOf
          (U.principalUnitSubgroup n) = ⊤ := by
    ext x
    simp
  change Nat.card
    (U.principalUnitSubgroup n ⧸
      (U.principalUnitSubgroup n).subgroupOf
        (U.principalUnitSubgroup n)) = 1
  rw [htop]
  simp

/-- Cardinality multiplication for principal-unit subquotients:
`#(U^l/U^n) = #(U^m/U^n) * #(U^l/U^m)`. -/
theorem card_principalUnitSubquotient_eq_mul_of_le {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    [Finite (U.principalUnitSubquotient l n)]
    [Finite (U.principalUnitSubquotient m n)]
    [Finite (U.principalUnitSubquotient l m)] :
    Nat.card (U.principalUnitSubquotient l n) =
      Nat.card (U.principalUnitSubquotient m n) *
      Nat.card (U.principalUnitSubquotient l m) := by
  let : Finite (U.principalUnitSubgroupClassInQuotient l n) :=
    Finite.of_injective
      (U.principalUnitSubquotientEquivClassInQuotientOfLe
        (le_trans hlm hmn)).symm
      (U.principalUnitSubquotientEquivClassInQuotientOfLe
        (le_trans hlm hmn)).symm.injective
  let : Finite (U.principalUnitSubgroupClassInQuotient m n) :=
    Finite.of_injective
      (U.principalUnitSubquotientEquivClassInQuotientOfLe hmn).symm
      (U.principalUnitSubquotientEquivClassInQuotientOfLe hmn).symm.injective
  let : Finite (U.principalUnitSubgroupClassInQuotient l m) :=
    Finite.of_injective
      (U.principalUnitSubquotientEquivClassInQuotientOfLe hlm).symm
      (U.principalUnitSubquotientEquivClassInQuotientOfLe hlm).symm.injective
  rw [U.card_principalUnitSubquotient_eq_classInQuotient_of_le
      (le_trans hlm hmn)]
  rw [U.card_principalUnitSubquotient_eq_classInQuotient_of_le hmn]
  rw [U.card_principalUnitSubquotient_eq_classInQuotient_of_le hlm]
  exact U.card_principalUnitClassInQuotient_eq_mul_of_le hlm hmn

/-- Iterated cardinality form of the filtration counting argument:
`#(U^l/U^(l+r))` is the product of the adjacent graded-piece cardinalities. -/
theorem card_principalUnitSubquotient_eq_prod_gradedPiece
    (hN : ∀ i : ℕ, (U.principalUnitSubgroup i).Normal)
    [∀ i j : ℕ, Finite (U.principalUnitSubquotient i j)]
    (l r : ℕ) :
    Nat.card (U.principalUnitSubquotient l (l + r)) =
      ∏ i ∈ Finset.range r,
        Nat.card (U.principalUnitGradedPiece (l + i)) := by
  induction r with
  | zero =>
      let := hN l
      exact U.card_principalUnitSubquotient_self l
  | succ r ih =>
      let := hN (l + r)
      let := hN ((l + r) + 1)
      calc
        Nat.card (U.principalUnitSubquotient l (l + Nat.succ r)) =
            Nat.card (U.principalUnitSubquotient l ((l + r) + 1)) := by
              rw [Nat.add_succ]
        _ =
            Nat.card (U.principalUnitSubquotient (l + r) ((l + r) + 1)) *
              Nat.card (U.principalUnitSubquotient l (l + r)) := by
              exact U.card_principalUnitSubquotient_eq_mul_of_le
                (Nat.le_add_right l r) (Nat.le_succ (l + r))
        _ =
            Nat.card (U.principalUnitGradedPiece (l + r)) *
              (∏ i ∈ Finset.range r,
                Nat.card (U.principalUnitGradedPiece (l + i))) := by
              rw [ih,
                U.card_principalUnitSubquotient_succ_eq_gradedPiece]
        _ =
            ∏ i ∈ Finset.range (Nat.succ r),
              Nat.card (U.principalUnitGradedPiece (l + i)) := by
              rw [Finset.prod_range_succ]
              rw [Nat.mul_comm]

/--
Characterizes `q ∈ (U.quotient_principalUnitSubgroup_mapOfLe hmn).ker` by the equivalent condition
`q ∈ U.principalUnitSubgroupClassInQuotient m n`.
-/
theorem mem_quotient_principalUnitSubgroup_mapOfLe_ker_iff
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    q ∈ (U.quotient_principalUnitSubgroup_mapOfLe hmn).ker ↔
      q ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient hmn]

/-- Kernel criterion for arbitrary quotient elements under the natural
filtration level-change map. -/
theorem quotient_principalUnitSubgroup_mapOfLe_eq_one_iff_mem_classInQuotient
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q = 1 ↔
      q ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [← MonoidHom.mem_ker,
    U.mem_quotient_principalUnitSubgroup_mapOfLe_ker_iff hmn q]

/-- Kernel criterion for arbitrary quotient elements, expanded as a
representative lying in the coarser principal-unit subgroup. -/
theorem quotient_principalUnitSubgroup_mapOfLe_eq_one_iff_exists_mem_repr
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q = 1 ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = q := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_eq_one_iff_mem_classInQuotient
      hmn q,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n q]

/-- Equality criterion for arbitrary quotient elements after the natural
filtration level-change map, in right-quotient form. -/
theorem quotient_principalUnitSubgroup_mapOfLe_eq_iff_div_mem_classInQuotient
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q =
        U.quotient_principalUnitSubgroup_mapOfLe hmn r ↔
      q / r ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [← U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient hmn,
    MonoidHom.mem_ker, MonoidHom.map_div, div_eq_one]

/-- Equality criterion for arbitrary quotient elements after the natural
filtration level-change map, expanded as a representative of `q / r` lying in
the coarser principal-unit subgroup. -/
theorem quotient_principalUnitSubgroup_mapOfLe_eq_iff_exists_mem_div_repr
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q =
        U.quotient_principalUnitSubgroup_mapOfLe hmn r ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = q / r := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_eq_iff_div_mem_classInQuotient
      hmn q r,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n (q / r)]

/-- Equality criterion for arbitrary quotient elements after the natural
filtration level-change map, in left-quotient form. -/
theorem quotient_principalUnitSubgroup_mapOfLe_eq_iff_inv_mul_mem_classInQuotient
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q =
        U.quotient_principalUnitSubgroup_mapOfLe hmn r ↔
      r⁻¹ * q ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_eq_iff_div_mem_classInQuotient
    hmn q r]
  simpa [div_eq_mul_inv] using
    ((inferInstance :
      (U.principalUnitSubgroupClassInQuotient m n).Normal).mem_comm_iff
        (a := q) (b := r⁻¹))

/-- Equality criterion for arbitrary quotient elements after the natural
filtration level-change map, expanded as a representative of `r⁻¹ * q` lying
in the coarser principal-unit subgroup. -/
theorem quotient_principalUnitSubgroup_mapOfLe_eq_iff_exists_mem_inv_mul_repr
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    U.quotient_principalUnitSubgroup_mapOfLe hmn q =
        U.quotient_principalUnitSubgroup_mapOfLe hmn r ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = r⁻¹ * q := by
  rw [U.quotient_principalUnitSubgroup_mapOfLe_eq_iff_inv_mul_mem_classInQuotient
      hmn q r,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n (r⁻¹ * q)]

/--
Characterizes `QuotientGroup.mk' (U.principalUnitSubgroup n) x ∈
U.principalUnitSubgroupClassInQuotient m n` by the equivalent condition `x ∈
U.principalUnitSubgroup m`.
-/
theorem quotient_principalUnitSubgroup_mk_mem_classInQuotient_iff
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    QuotientGroup.mk' (U.principalUnitSubgroup n) x ∈
        U.principalUnitSubgroupClassInQuotient m n ↔
      x ∈ U.principalUnitSubgroup m := by
  rw [← U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient hmn]
  change
    U.quotient_principalUnitSubgroup_mapOfLe hmn
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) = 1 ↔
      x ∈ U.principalUnitSubgroup m
  rw [U.quotient_principalUnitSubgroup_mapOfLe_apply_mk' hmn x]
  exact QuotientGroup.eq_one_iff (N := U.principalUnitSubgroup m) x

/-- The third-isomorphism equivalence for principal-unit filtration quotients:
`(G / U^n) / (U^m / U^n) ≃ G / U^m` when `m ≤ n`. -/
noncomputable def quotientModuloPrincipalUnitClassEquivQuotientOfLe
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] :
    (G ⧸ U.principalUnitSubgroup n) ⧸
        U.principalUnitSubgroupClassInQuotient m n ≃*
      G ⧸ U.principalUnitSubgroup m :=
  QuotientGroup.quotientQuotientEquivQuotient
    (U.principalUnitSubgroup n) (U.principalUnitSubgroup m)
    (U.principalUnitSubgroup_antitone hmn)

/--
Establishes the identity `U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn
(QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q) =
U.quotient_principalUnitSubgroup_mapOfLe hmn q`.
-/
@[simp] theorem quotientModuloPrincipalUnitClassEquivQuotientOfLe_mk
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn
        (QuotientGroup.mk'
          (U.principalUnitSubgroupClassInQuotient m n) q) =
      U.quotient_principalUnitSubgroup_mapOfLe hmn q := by
  change
    QuotientGroup.quotientQuotientEquivQuotientAux
        (U.principalUnitSubgroup n) (U.principalUnitSubgroup m)
        (U.principalUnitSubgroup_antitone hmn) q =
      U.quotient_principalUnitSubgroup_mapOfLe hmn q
  exact
    QuotientGroup.quotientQuotientEquivQuotientAux_mk
      (N := U.principalUnitSubgroup n)
      (M := U.principalUnitSubgroup m)
      (h := U.principalUnitSubgroup_antitone hmn) q

/--
Establishes the identity `U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn
(QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) (QuotientGroup.mk'
(U.principalUnitSubgroup n) x)) = QuotientGroup.mk' (U.principalUnitSubgroup m) x`.
-/
@[simp] theorem quotientModuloPrincipalUnitClassEquivQuotientOfLe_mk_mk
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn
        (QuotientGroup.mk'
          (U.principalUnitSubgroupClassInQuotient m n)
          (QuotientGroup.mk' (U.principalUnitSubgroup n) x)) =
      QuotientGroup.mk' (U.principalUnitSubgroup m) x := by
  rw [U.quotientModuloPrincipalUnitClassEquivQuotientOfLe_mk hmn,
    U.quotient_principalUnitSubgroup_mapOfLe_apply_mk' hmn x]

/--
Establishes the identity `(U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn).symm
(QuotientGroup.mk' (U.principalUnitSubgroup m) x) = QuotientGroup.mk'
(U.principalUnitSubgroupClassInQuotient m n) (QuotientGroup.mk' (U.principalUnitSubgroup n) x)`.
-/
@[simp] theorem quotientModuloPrincipalUnitClassEquivQuotientOfLe_symm_mk
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    (U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn).symm
        (QuotientGroup.mk' (U.principalUnitSubgroup m) x) =
      QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) := by
  apply (U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn).injective
  calc
    U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn
        ((U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn).symm
          (QuotientGroup.mk' (U.principalUnitSubgroup m) x)) =
      QuotientGroup.mk' (U.principalUnitSubgroup m) x := by
        exact (U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn).apply_symm_apply _
    _ =
      U.quotientModuloPrincipalUnitClassEquivQuotientOfLe hmn
        (QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
          (QuotientGroup.mk' (U.principalUnitSubgroup n) x)) := by
        rw [U.quotientModuloPrincipalUnitClassEquivQuotientOfLe_mk_mk hmn x]

/-- One criterion in the double quotient by the class of `U^m` in
`G ⧸ U^n`. -/
theorem quotientModuloPrincipalUnitClass_mk_eq_one_iff
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q = 1 ↔
      q ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff
    (N := U.principalUnitSubgroupClassInQuotient m n) q

/-- One criterion in the double quotient, expanded as a representative in the
coarser principal-unit subgroup. -/
theorem quotientModuloPrincipalUnitClass_mk_eq_one_iff_exists_mem_repr
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q = 1 ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = q := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_one_iff m n q,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n q]

/--
Characterizes `QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) (QuotientGroup.mk'
(U.principalUnitSubgroup n) x) = 1` by the equivalent condition `x ∈ U.principalUnitSubgroup m`.
-/
theorem quotientModuloPrincipalUnitClass_mk_mk_eq_one_iff
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x : G) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) = 1 ↔
      x ∈ U.principalUnitSubgroup m := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_one_iff m n,
    U.quotient_principalUnitSubgroup_mk_mem_classInQuotient_iff hmn x]

/-- Equality criterion in the double quotient by the class of `U^m` in
`G ⧸ U^n`. -/
theorem quotientModuloPrincipalUnitClass_mk_eq_iff_div_mem
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q =
        QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) r ↔
      q / r ∈ U.principalUnitSubgroupClassInQuotient m n := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := U.principalUnitSubgroupClassInQuotient m n)
      (x := q) (y := r))

/-- Equality criterion in the double quotient, expanded as a representative of
`q / r` lying in the coarser principal-unit subgroup. -/
theorem quotientModuloPrincipalUnitClass_mk_eq_iff_exists_mem_div_repr
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q =
        QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) r ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = q / r := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_iff_div_mem m n q r,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n (q / r)]

/-- Equality criterion in the double quotient, in left-quotient form. -/
theorem quotientModuloPrincipalUnitClass_mk_eq_iff_inv_mul_mem
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q =
        QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) r ↔
      r⁻¹ * q ∈ U.principalUnitSubgroupClassInQuotient m n := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_iff_div_mem m n q r]
  simpa [div_eq_mul_inv] using
    ((inferInstance :
      (U.principalUnitSubgroupClassInQuotient m n).Normal).mem_comm_iff
        (a := q) (b := r⁻¹))

/-- Equality criterion in the double quotient, expanded as a representative of
`r⁻¹ * q` lying in the coarser principal-unit subgroup. -/
theorem quotientModuloPrincipalUnitClass_mk_eq_iff_exists_mem_inv_mul_repr
    (m n : ℕ)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    (q r : G ⧸ U.principalUnitSubgroup n) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) q =
        QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) r ↔
      ∃ x : G, x ∈ U.principalUnitSubgroup m ∧
        QuotientGroup.mk' (U.principalUnitSubgroup n) x = r⁻¹ * q := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_iff_inv_mul_mem m n q r,
    U.mem_principalUnitSubgroupClassInQuotient_iff m n (r⁻¹ * q)]

/--
Characterizes `QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) (QuotientGroup.mk'
(U.principalUnitSubgroup n) x) = QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
(QuotientGroup.mk' (U.principalUnitSubgroup n) y)` by the equivalent condition `x / y ∈
U.principalUnitSubgroup m`.
-/
theorem quotientModuloPrincipalUnitClass_mk_mk_eq_iff_div_mem
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x y : G) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) =
      QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) y) ↔
      x / y ∈ U.principalUnitSubgroup m := by
  rw [U.quotientModuloPrincipalUnitClass_mk_eq_iff_div_mem m n]
  rw [← (QuotientGroup.mk' (U.principalUnitSubgroup n)).map_div x y,
    U.quotient_principalUnitSubgroup_mk_mem_classInQuotient_iff hmn (x / y)]

/--
Characterizes `QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n) (QuotientGroup.mk'
(U.principalUnitSubgroup n) x) = QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
(QuotientGroup.mk' (U.principalUnitSubgroup n) y)` by the equivalent condition `y⁻¹ * x ∈
U.principalUnitSubgroup m`.
-/
theorem quotientModuloPrincipalUnitClass_mk_mk_eq_iff_inv_mul_mem
    {m n : ℕ} (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal] (x y : G) :
    QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) x) =
      QuotientGroup.mk' (U.principalUnitSubgroupClassInQuotient m n)
        (QuotientGroup.mk' (U.principalUnitSubgroup n) y) ↔
      y⁻¹ * x ∈ U.principalUnitSubgroup m := by
  rw [U.quotientModuloPrincipalUnitClass_mk_mk_eq_iff_div_mem hmn x y,
    U.principalUnitSubgroup_div_mem_iff_inv_mul_mem m x y]

/-- The natural maps between filtration quotients compose as expected. -/
theorem quotient_principalUnitSubgroup_mapOfLe_comp
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    [(U.principalUnitSubgroup k).Normal] :
    (U.quotient_principalUnitSubgroup_mapOfLe hkm).comp
        (U.quotient_principalUnitSubgroup_mapOfLe hmn) =
      U.quotient_principalUnitSubgroup_mapOfLe (le_trans hkm hmn) := by
  apply MonoidHom.ext
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  simp [quotient_principalUnitSubgroup_mapOfLe_apply_mk]

/-- The level-change map for `n ≤ n` is the identity. -/
theorem quotient_principalUnitSubgroup_mapOfLe_refl
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    U.quotient_principalUnitSubgroup_mapOfLe (le_rfl : n ≤ n) =
      MonoidHom.id (G ⧸ U.principalUnitSubgroup n) := by
  apply MonoidHom.ext
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  simp [quotient_principalUnitSubgroup_mapOfLe_apply_mk]

/-- The class of `U^n` in `G/U^n` is trivial. -/
theorem principalUnitSubgroupClassInQuotient_refl_eq_bot
    (n : ℕ) [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitSubgroupClassInQuotient n n = ⊥ := by
  rw [← U.quotient_principalUnitSubgroup_mapOfLe_ker_eq_classInQuotient
      (le_rfl : n ≤ n),
    U.quotient_principalUnitSubgroup_mapOfLe_refl n]
  simp

/-- The restricted level-change map for `n ≤ n` is the identity on
`U^l/U^n`. -/
theorem principalUnitClassMapOfLe_refl
    {l n : ℕ} (hln : l ≤ n) [(U.principalUnitSubgroup n).Normal] :
    U.principalUnitClassMapOfLe hln (le_rfl : n ≤ n) =
      MonoidHom.id (U.principalUnitSubgroupClassInQuotient l n) := by
  apply MonoidHom.ext
  intro q
  apply Subtype.ext
  change
    U.quotient_principalUnitSubgroup_mapOfLe (le_rfl : n ≤ n)
        (q : G ⧸ U.principalUnitSubgroup n) =
      (q : G ⧸ U.principalUnitSubgroup n)
  rw [U.quotient_principalUnitSubgroup_mapOfLe_refl n]
  rfl

/-- Restricted principal-unit class maps compose transitively. -/
theorem principalUnitClassMapOfLe_comp
    {k l m n : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    [(U.principalUnitSubgroup n).Normal]
    [(U.principalUnitSubgroup m).Normal]
    [(U.principalUnitSubgroup l).Normal] :
    (U.principalUnitClassMapOfLe hkl hlm).comp
        (U.principalUnitClassMapOfLe (le_trans hkl hlm) hmn) =
      U.principalUnitClassMapOfLe hkl (le_trans hlm hmn) := by
  apply MonoidHom.ext
  intro q
  apply Subtype.ext
  change
    U.quotient_principalUnitSubgroup_mapOfLe hlm
        (U.quotient_principalUnitSubgroup_mapOfLe hmn
          (q : G ⧸ U.principalUnitSubgroup n)) =
      U.quotient_principalUnitSubgroup_mapOfLe (le_trans hlm hmn)
        (q : G ⧸ U.principalUnitSubgroup n)
  change
    ((U.quotient_principalUnitSubgroup_mapOfLe hlm).comp
        (U.quotient_principalUnitSubgroup_mapOfLe hmn))
      (q : G ⧸ U.principalUnitSubgroup n) =
      U.quotient_principalUnitSubgroup_mapOfLe (le_trans hlm hmn)
        (q : G ⧸ U.principalUnitSubgroup n)
  rw [U.quotient_principalUnitSubgroup_mapOfLe_comp hlm hmn]

end AntitoneSubgroupFiltration

end DiscreteValuationField

end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.GroupTheory.IntegerMultipleSubgroup
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





/-!
# Integer multiple subgroups

Pure group-theoretic infrastructure for the subgroup of multiplicative
integers divisible by a fixed integer and its cyclic quotient. It lives below
the discrete-valuation-field layer so generic power-index code does not depend
on valued-field norm modules.

The declarations retain the established
`LocalFieldTheory.DiscreteValuationField` namespace because the same value
group is used by the valuation API; their implementation has no valued-field
hypotheses.
-/

set_option autoImplicit false

namespace LocalFieldTheory.DiscreteValuationField

/-- The subgroup of `Multiplicative ℤ` consisting of elements whose additive
integer is divisible by `d`. -/
def integerMultipleSubgroup (d : ℤ) : Subgroup (Multiplicative ℤ) where
  carrier := {n | d ∣ Multiplicative.toAdd n}
  one_mem' := by
    change d ∣ (0 : ℤ)
    exact dvd_zero d
  mul_mem' := by
    intro x y hx hy
    change d ∣ Multiplicative.toAdd (x * y)
    rw [toAdd_mul]
    exact dvd_add hx hy
  inv_mem' := by
    intro x hx
    change d ∣ Multiplicative.toAdd x⁻¹
    rw [toAdd_inv]
    exact dvd_neg.mpr hx

/-- An integer lies in the subgroup generated by multiples of `n` exactly when `n` divides it. -/
@[simp] theorem mem_integerMultipleSubgroup_iff
    (d : ℤ) (n : Multiplicative ℤ) :
    n ∈ integerMultipleSubgroup d ↔ d ∣ Multiplicative.toAdd n :=
  Iff.rfl

/-- Membership of a multiplicative integer in the multiple subgroup is equivalent to divisibility of
its additive value. -/
@[simp] theorem ofAdd_mem_integerMultipleSubgroup_iff (d n : ℤ) :
    Multiplicative.ofAdd n ∈ integerMultipleSubgroup d ↔ d ∣ n := by
  rw [mem_integerMultipleSubgroup_iff, toAdd_ofAdd]

/-- Multiplying two multiplicative integers from the multiple subgroup remains in that subgroup. -/
theorem ofAdd_mul_mem_integerMultipleSubgroup (d n : ℤ) :
    Multiplicative.ofAdd (d * n) ∈ integerMultipleSubgroup d := by
  rw [ofAdd_mem_integerMultipleSubgroup_iff]
  exact dvd_mul_right d n

/-- The multiple subgroup is closed under multiplication in either order. -/
theorem ofAdd_mul_comm_mem_integerMultipleSubgroup (d n : ℤ) :
    Multiplicative.ofAdd (n * d) ∈ integerMultipleSubgroup d := by
  rw [mul_comm]
  exact ofAdd_mul_mem_integerMultipleSubgroup d n

/-- Divisibility of generators reverses inclusion between their integer-multiple subgroups. -/
theorem integerMultipleSubgroup_le_of_dvd {a b : ℤ} (hab : a ∣ b) :
    integerMultipleSubgroup b ≤ integerMultipleSubgroup a := by
  intro n hn
  rw [mem_integerMultipleSubgroup_iff] at hn ⊢
  exact dvd_trans hab hn

/-- Every multiplicative integer belongs to the subgroup of multiples of one. -/
@[simp] theorem integerMultipleSubgroup_one_eq_top :
    integerMultipleSubgroup (1 : ℤ) = ⊤ := by
  ext n
  rw [mem_integerMultipleSubgroup_iff]
  simp

/-- Reduction of multiplicative integers modulo the subgroup of multiples of
`d`, written as a homomorphism to `Multiplicative (ZMod |d|)`. -/
def multiplicativeIntToZModHom (d : ℤ) :
    Multiplicative ℤ →* Multiplicative (ZMod d.natAbs) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod d.natAbs))

/-- Reduction modulo `n` sends a multiplicative integer to the residue class of its additive value.
Reduction modulo `n` sends a multiplicative integer to the residue class of its additive value. -/
@[simp] theorem multiplicativeIntToZModHom_apply
    (d : ℤ) (n : Multiplicative ℤ) :
    multiplicativeIntToZModHom d n =
      Multiplicative.ofAdd ((n.toAdd : ZMod d.natAbs)) :=
  rfl

/-- The kernel of reduction modulo `n` is precisely the subgroup of integer multiples of `n`. -/
theorem multiplicativeIntToZModHom_ker_eq_integerMultipleSubgroup (d : ℤ) :
    (multiplicativeIntToZModHom d).ker = integerMultipleSubgroup d := by
  ext n
  change ((n.toAdd : ZMod d.natAbs) = 0) ↔ d ∣ n.toAdd
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natAbs_dvd

/-- Every residue class modulo `n` is represented by a multiplicative integer. -/
theorem multiplicativeIntToZModHom_surjective (d : ℤ) :
    Function.Surjective (multiplicativeIntToZModHom d) := by
  intro q
  rcases ZMod.intCast_surjective q.toAdd with ⟨n, hn⟩
  refine ⟨Multiplicative.ofAdd n, ?_⟩
  change Multiplicative.ofAdd ((n : ZMod d.natAbs)) = q
  rw [hn]
  rfl

/-- The quotient of multiplicative integers by multiples of `d` is the
standard cyclic value group `Multiplicative (ZMod |d|)`. -/
noncomputable def valueModIntegerMultipleSubgroupEquivZMod (d : ℤ) :
    Multiplicative ℤ ⧸ integerMultipleSubgroup d ≃*
      Multiplicative (ZMod d.natAbs) :=
  (QuotientGroup.quotientMulEquivOfEq
      (multiplicativeIntToZModHom_ker_eq_integerMultipleSubgroup d).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (multiplicativeIntToZModHom d)
      (multiplicativeIntToZModHom_surjective d))

/-- The quotient-to-`ZMod` equivalence sends a quotient class to reduction of its representative
modulo `n`. -/
@[simp] theorem valueModIntegerMultipleSubgroupEquivZMod_mk
    (d n : ℤ) :
    valueModIntegerMultipleSubgroupEquivZMod d
        (QuotientGroup.mk' (integerMultipleSubgroup d)
          (Multiplicative.ofAdd n)) =
      Multiplicative.ofAdd ((n : ZMod d.natAbs)) := by
  change
    (QuotientGroup.quotientKerEquivOfSurjective
        (multiplicativeIntToZModHom d)
        (multiplicativeIntToZModHom_surjective d))
      (QuotientGroup.mk' (multiplicativeIntToZModHom d).ker
        (Multiplicative.ofAdd n)) =
      Multiplicative.ofAdd ((n : ZMod d.natAbs))
  unfold QuotientGroup.quotientKerEquivOfSurjective
    QuotientGroup.quotientKerEquivOfRightInverse
  change
    QuotientGroup.kerLift (multiplicativeIntToZModHom d)
      (QuotientGroup.mk' (multiplicativeIntToZModHom d).ker
        (Multiplicative.ofAdd n)) =
      Multiplicative.ofAdd ((n : ZMod d.natAbs))
  rfl

end LocalFieldTheory.DiscreteValuationField

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.Norm.Basic
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace LocalFieldTheory

/-!
# Integer-valued norm data

This file contains the norm-subgroup lemmas used in local CFT from an abstract
integer-valued multiplicative valuation and a norm homomorphism satisfying the
standard valuation formula.
-/

noncomputable section

universe u v

namespace DiscreteValuationField

/-- A multiplicative group valuation with values in additive integers. -/
structure MultiplicativeIntegerValuation (G : Type u) [Group G] where
  /-- The integer valuation of a group element. -/
  val : G → ℤ
  /-- The identity has valuation zero. -/
  map_one : val 1 = 0
  /-- Valuation turns multiplication into integer addition. -/
  map_mul : ∀ x y : G, val (x * y) = val x + val y

namespace MultiplicativeIntegerValuation

variable {G : Type u} [Group G] (V : MultiplicativeIntegerValuation G)

/-- Establishes the identity `V.val (1 : G) = 0`. -/
@[simp] theorem val_one : V.val (1 : G) = 0 :=
  V.map_one

/-- `val` satisfies the multiplication formula `V.val (x * y) = V.val x + V.val y`. -/
@[simp] theorem val_mul (x y : G) :
    V.val (x * y) = V.val x + V.val y :=
  V.map_mul x y

/-- The integer-valued valuation as a multiplicative homomorphism to the
additive group of integers written multiplicatively. -/
def valuationHom : G →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (V.val x)
  map_one' := by
    simp [V.val_one]
  map_mul' x y := by
    rw [V.val_mul, ofAdd_add]

/--
The defining evaluation formula for `valuationHom` is `V.valuationHom x = Multiplicative.ofAdd
(V.val x)`.
-/
@[simp] theorem valuationHom_apply (x : G) :
    V.valuationHom x = Multiplicative.ofAdd (V.val x) :=
  rfl

/-- Characterizes `x ∈ V.valuationHom.ker` by the equivalent condition `V.val x = 0`. -/
theorem mem_valuationHom_ker_iff (x : G) :
    x ∈ V.valuationHom.ker ↔ V.val x = 0 := by
  change V.valuationHom x = 1 ↔ V.val x = 0
  rw [V.valuationHom_apply]
  constructor
  · intro hx
    exact Multiplicative.ofAdd.injective (by simpa using hx)
  · intro hx
    rw [hx]
    simp

/-- `val` satisfies the inverse formula `V.val x⁻¹ = -V.val x`. -/
@[simp] theorem val_inv (x : G) :
    V.val x⁻¹ = -V.val x := by
  have h := V.map_mul x x⁻¹
  have h' : V.val x + V.val x⁻¹ = 0 := by
    simpa [V.map_one] using h.symm
  exact eq_neg_iff_add_eq_zero.2 (by simpa [add_comm] using h')

/-- `val` satisfies the division formula `V.val (x / y) = V.val x - V.val y`. -/
@[simp] theorem val_div (x y : G) :
    V.val (x / y) = V.val x - V.val y := by
  rw [div_eq_mul_inv, V.val_mul, V.val_inv, sub_eq_add_neg]

/-- `val` satisfies the natural-power formula `V.val (x ^ n) = (n : ℤ) * V.val x`. -/
@[simp] theorem val_pow (x : G) (n : ℕ) :
    V.val (x ^ n) = (n : ℤ) * V.val x := by
  induction n with
  | zero =>
      rw [pow_zero, V.val_one]
      simp
  | succ n ih =>
      calc
        V.val (x ^ Nat.succ n) = V.val (x ^ n * x) := by
            rw [pow_succ]
        _ = V.val (x ^ n) + V.val x := V.val_mul _ _
        _ = (n : ℤ) * V.val x + V.val x := by
            rw [ih]
        _ = ((n : ℤ) + 1) * V.val x := by
            rw [add_mul, one_mul]
        _ = (Nat.succ n : ℤ) * V.val x := by
            rw [Nat.cast_succ]

/-- `val` satisfies the integer-power formula `V.val (x ^ n) = n * V.val x`. -/
@[simp] theorem val_zpow (x : G) (n : ℤ) :
    V.val (x ^ n) = n * V.val x := by
  cases n with
  | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, V.val_pow]
  | negSucc n =>
      rw [zpow_negSucc, V.val_inv, V.val_pow]
      change -(((n + 1 : ℕ) : ℤ) * V.val x) =
        -(((n + 1 : ℕ) : ℤ)) * V.val x
      rw [neg_mul]

/-- Establishes the identity `V.val x⁻¹ = 0`. -/
theorem val_inv_eq_zero_of_val_eq_zero {x : G} (hx : V.val x = 0) :
    V.val x⁻¹ = 0 := by
  rw [V.val_inv, hx, neg_zero]

/-- Characterizes `V.val (x / y) = 0` by the equivalent condition `V.val x = V.val y`. -/
theorem val_div_eq_zero_iff (x y : G) :
    V.val (x / y) = 0 ↔ V.val x = V.val y := by
  rw [V.val_div]
  constructor
  · exact sub_eq_zero.mp
  · exact sub_eq_zero.mpr

/-- Characterizes `V.val (x ^ n) = 0` by the equivalent condition `V.val x = 0`. -/
theorem val_pow_eq_zero_iff_of_ne_zero (x : G) {n : ℕ} (hn : n ≠ 0) :
    V.val (x ^ n) = 0 ↔ V.val x = 0 := by
  rw [V.val_pow]
  have hn' : (n : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hn
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hn'
  · intro hx
    rw [hx, mul_zero]

/-- Establishes the identity `V.val x = 0`. -/
theorem val_eq_zero_of_pow_eq_one (x : G) {n : ℕ}
    (hn : n ≠ 0) (hpow : x ^ n = 1) :
    V.val x = 0 := by
  have hv : V.val (x ^ n) = 0 := by rw [hpow, V.val_one]
  exact (V.val_pow_eq_zero_iff_of_ne_zero x hn).1 hv

/-- Characterizes `V.val (x ^ n) = 0` by the equivalent condition `V.val x = 0`. -/
theorem val_zpow_eq_zero_iff_of_ne_zero (x : G) {n : ℤ} (hn : n ≠ 0) :
    V.val (x ^ n) = 0 ↔ V.val x = 0 := by
  rw [V.val_zpow]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hn
  · intro hx
    rw [hx, mul_zero]

/-- Establishes the identity `V.val x = 0`. -/
theorem val_eq_zero_of_zpow_eq_one (x : G) {n : ℤ}
    (hn : n ≠ 0) (hpow : x ^ n = 1) :
    V.val x = 0 := by
  have hv : V.val (x ^ n) = 0 := by rw [hpow, V.val_one]
  exact (V.val_zpow_eq_zero_iff_of_ne_zero x hn).1 hv

/-- Elements of valuation zero. -/
def zeroSubgroup : Subgroup G where
  carrier := {x | V.val x = 0}
  one_mem' := by simp [V.map_one]
  mul_mem' := by
    intro x y hx hy
    change V.val (x * y) = 0
    rw [V.map_mul, hx, hy, add_zero]
  inv_mem' := by
    intro x hx
    exact V.val_inv_eq_zero_of_val_eq_zero hx

/-- Characterizes `x ∈ V.zeroSubgroup` by the equivalent condition `V.val x = 0`. -/
@[simp] theorem mem_zeroSubgroup_iff (x : G) :
    x ∈ V.zeroSubgroup ↔ V.val x = 0 :=
  Iff.rfl

/-- Establishes the identity `V.valuationHom.ker = V.zeroSubgroup`. -/
theorem valuationHom_ker_eq_zeroSubgroup :
    V.valuationHom.ker = V.zeroSubgroup := by
  ext x
  rw [V.mem_valuationHom_ker_iff, V.mem_zeroSubgroup_iff]

/-- The subgroup appearing in `(V.zeroSubgroup).Normal` is normal. -/
instance zeroSubgroup_normal : (V.zeroSubgroup).Normal := by
  rw [← V.valuationHom_ker_eq_zeroSubgroup]
  infer_instance

/-- The value subgroup of an integer-valued valuation.  It is the range of the
valuation homomorphism `valuationHom`. -/
def valueSubgroup : Subgroup (Multiplicative ℤ) :=
  V.valuationHom.range

/--
Characterizes `n ∈ V.valueSubgroup` by the equivalent condition `∃ x : G, V.valuationHom x = n`.
-/
@[simp] theorem mem_valueSubgroup_iff (n : Multiplicative ℤ) :
    n ∈ V.valueSubgroup ↔ ∃ x : G, V.valuationHom x = n :=
  Iff.rfl

/--
Characterizes `Multiplicative.ofAdd n ∈ V.valueSubgroup` by the equivalent condition `∃ x : G,
V.val x = n`.
-/
theorem ofAdd_mem_valueSubgroup_iff (n : ℤ) :
    Multiplicative.ofAdd n ∈ V.valueSubgroup ↔ ∃ x : G, V.val x = n := by
  rw [V.mem_valueSubgroup_iff (Multiplicative.ofAdd n)]
  constructor
  · rintro ⟨x, hx⟩
    rw [V.valuationHom_apply] at hx
    exact ⟨x, Multiplicative.ofAdd.injective hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [V.valuationHom_apply, hx]⟩

/-- Establishes the membership statement `Multiplicative.ofAdd n ∈ V.valueSubgroup`. -/
theorem ofAdd_mem_valueSubgroup_of_exists_val {n : ℤ}
    (hn : ∃ x : G, V.val x = n) :
    Multiplicative.ofAdd n ∈ V.valueSubgroup :=
  (V.ofAdd_mem_valueSubgroup_iff n).2 hn

/-- Establishes the identity `∃ x : G, V.val x = n`. -/
theorem exists_val_of_ofAdd_mem_valueSubgroup {n : ℤ}
    (hn : Multiplicative.ofAdd n ∈ V.valueSubgroup) :
    ∃ x : G, V.val x = n :=
  (V.ofAdd_mem_valueSubgroup_iff n).1 hn

/--
Characterizes `Function.Surjective V.valuationHom` by the equivalent condition
`Function.Surjective V.val`.
-/
theorem valuationHom_surjective_iff :
    Function.Surjective V.valuationHom ↔ Function.Surjective V.val := by
  constructor
  · intro hV n
    rcases hV (Multiplicative.ofAdd n) with ⟨x, hx⟩
    rw [V.valuationHom_apply] at hx
    exact ⟨x, Multiplicative.ofAdd.injective hx⟩
  · intro hV n
    rcases hV (Multiplicative.toAdd n) with ⟨x, hx⟩
    exact ⟨x, by rw [V.valuationHom_apply, hx, ofAdd_toAdd]⟩

/-- Establishes the identity `V.valueSubgroup = ⊤`. -/
theorem valueSubgroup_eq_top_of_surjective (hV : Function.Surjective V.val) :
    V.valueSubgroup = ⊤ := by
  ext n
  constructor
  · intro hn
    trivial
  · intro hn
    rcases hV (Multiplicative.toAdd n) with ⟨x, hx⟩
    rw [V.mem_valueSubgroup_iff n]
    exact ⟨x, by rw [V.valuationHom_apply, hx, ofAdd_toAdd]⟩

/-- First-isomorphism-theorem form for an integer-valued valuation:
the quotient by valuation-zero elements is the value subgroup. -/
noncomputable def quotientZeroSubgroupEquivValueSubgroup :
    G ⧸ V.zeroSubgroup ≃* V.valueSubgroup :=
  (QuotientGroup.quotientMulEquivOfEq
      (V.valuationHom_ker_eq_zeroSubgroup).symm).trans
    (QuotientGroup.quotientKerEquivRange V.valuationHom)

/--
Establishes the identity `V.quotientZeroSubgroupEquivValueSubgroup (QuotientGroup.mk'
V.zeroSubgroup x) = V.valuationHom.rangeRestrict x`.
-/
@[simp] theorem quotientZeroSubgroupEquivValueSubgroup_mk (x : G) :
    V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup x) =
      V.valuationHom.rangeRestrict x :=
  rfl

/--
Establishes the identity `((V.quotientZeroSubgroupEquivValueSubgroup (QuotientGroup.mk'
V.zeroSubgroup x) : V.valueSubgroup) : Multiplicative ℤ) = Multiplicative.ofAdd (V.val x)`.
-/
@[simp] theorem coe_quotientZeroSubgroupEquivValueSubgroup_mk (x : G) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) :
      Multiplicative ℤ) =
      Multiplicative.ofAdd (V.val x) := by
  rw [V.quotientZeroSubgroupEquivValueSubgroup_mk]
  rfl

/--
Establishes the identity `Multiplicative.toAdd (((V.quotientZeroSubgroupEquivValueSubgroup
(QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) : Multiplicative ℤ)) = V.val x`.
-/
@[simp] theorem toAdd_quotientZeroSubgroupEquivValueSubgroup_mk (x : G) :
    Multiplicative.toAdd
      (((V.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) :
        Multiplicative ℤ)) = V.val x := by
  rw [V.coe_quotientZeroSubgroupEquivValueSubgroup_mk, toAdd_ofAdd]

/--
Establishes the identity `Multiplicative.toAdd (((V.quotientZeroSubgroupEquivValueSubgroup
(QuotientGroup.mk' V.zeroSubgroup (x / y)) : V.valueSubgroup) : Multiplicative ℤ)) = V.val x -
V.val y`.
-/
@[simp] theorem toAdd_quotientZeroSubgroupEquivValueSubgroup_div_mk
    (x y : G) :
    Multiplicative.toAdd
      (((V.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' V.zeroSubgroup (x / y)) : V.valueSubgroup) :
        Multiplicative ℤ)) = V.val x - V.val y := by
  rw [V.toAdd_quotientZeroSubgroupEquivValueSubgroup_mk, V.val_div]

/--
Characterizes `((V.quotientZeroSubgroupEquivValueSubgroup (QuotientGroup.mk' V.zeroSubgroup x) :
V.valueSubgroup) : Multiplicative ℤ) ∈ integerMultipleSubgroup d` by the equivalent condition `d ∣
V.val x`.
-/
theorem quotientZeroSubgroup_value_mem_integerMultipleSubgroup_iff
    (d : ℤ) (x : G) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) :
      Multiplicative ℤ) ∈ integerMultipleSubgroup d ↔ d ∣ V.val x := by
  rw [V.coe_quotientZeroSubgroupEquivValueSubgroup_mk,
    ofAdd_mem_integerMultipleSubgroup_iff]

/--
Characterizes `((V.quotientZeroSubgroupEquivValueSubgroup (QuotientGroup.mk' V.zeroSubgroup (x /
y)) : V.valueSubgroup) : Multiplicative ℤ) ∈ integerMultipleSubgroup d` by the equivalent
condition `d ∣ V.val x - V.val y`.
-/
theorem quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup_iff
    (d : ℤ) (x y : G) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup (x / y)) : V.valueSubgroup) :
      Multiplicative ℤ) ∈ integerMultipleSubgroup d ↔
      d ∣ V.val x - V.val y := by
  rw [V.coe_quotientZeroSubgroupEquivValueSubgroup_mk,
    ofAdd_mem_integerMultipleSubgroup_iff, V.val_div]

/--
Establishes the membership statement `((V.quotientZeroSubgroupEquivValueSubgroup
(QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) : Multiplicative ℤ) ∈
integerMultipleSubgroup d`.
-/
theorem quotientZeroSubgroup_value_mem_integerMultipleSubgroup_of_dvd_val
    {d : ℤ} {x : G} (hx : d ∣ V.val x) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) :
      Multiplicative ℤ) ∈ integerMultipleSubgroup d :=
  (V.quotientZeroSubgroup_value_mem_integerMultipleSubgroup_iff d x).2 hx

/-- Establishes the divisibility statement `d ∣ V.val x`. -/
theorem dvd_val_of_quotientZeroSubgroup_value_mem_integerMultipleSubgroup
    {d : ℤ} {x : G}
    (hx :
      ((V.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' V.zeroSubgroup x) : V.valueSubgroup) :
        Multiplicative ℤ) ∈ integerMultipleSubgroup d) :
    d ∣ V.val x :=
  (V.quotientZeroSubgroup_value_mem_integerMultipleSubgroup_iff d x).1 hx

/--
Establishes the membership statement `((V.quotientZeroSubgroupEquivValueSubgroup
(QuotientGroup.mk' V.zeroSubgroup (x / y)) : V.valueSubgroup) : Multiplicative ℤ) ∈
integerMultipleSubgroup d`.
-/
theorem quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup_of_dvd
    {d : ℤ} {x y : G} (hxy : d ∣ V.val x - V.val y) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup (x / y)) : V.valueSubgroup) :
      Multiplicative ℤ) ∈ integerMultipleSubgroup d :=
  (V.quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup_iff d x y).2 hxy

/-- Establishes the divisibility statement `d ∣ V.val x - V.val y`. -/
theorem dvd_of_quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup
    {d : ℤ} {x y : G}
    (hxy :
      ((V.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' V.zeroSubgroup (x / y)) : V.valueSubgroup) :
        Multiplicative ℤ) ∈ integerMultipleSubgroup d) :
    d ∣ V.val x - V.val y :=
  (V.quotientZeroSubgroup_value_div_mem_integerMultipleSubgroup_iff d x y).1 hxy

/-- If the valuation is surjective, the quotient by valuation-zero elements is
the full multiplicative copy of `ℤ`. -/
noncomputable def quotientZeroSubgroupEquivMultiplicativeInt
    (hV : Function.Surjective V.val) :
    G ⧸ V.zeroSubgroup ≃* Multiplicative ℤ :=
  V.quotientZeroSubgroupEquivValueSubgroup.trans
    ((MulEquiv.subgroupCongr (V.valueSubgroup_eq_top_of_surjective hV)).trans
      Subgroup.topEquiv)

/-- A multiplicative element of valuation one. -/
def IsUniformizer (ϖ : G) : Prop :=
  V.val ϖ = 1

/-- Existence of a multiplicative element of valuation one. -/
def HasUniformizer : Prop :=
  ∃ ϖ : G, V.IsUniformizer ϖ

/-- A surjective integer valuation has an element of valuation one. -/
theorem hasUniformizer_of_surjective (hV : Function.Surjective V.val) :
    V.HasUniformizer := by
  rcases hV 1 with ⟨ϖ, hϖ⟩
  exact ⟨ϖ, hϖ⟩

/-- Surjectivity of the integer valuation yields a uniformizer. -/
theorem exists_uniformizer_of_surjective (hV : Function.Surjective V.val) :
    ∃ ϖ : G, V.IsUniformizer ϖ :=
  V.hasUniformizer_of_surjective hV

/-- `val_uniformizer` satisfies the integer-power formula `V.val (ϖ ^ n) = n`. -/
@[simp] theorem val_uniformizer_zpow {ϖ : G} (hϖ : V.IsUniformizer ϖ)
    (n : ℤ) :
    V.val (ϖ ^ n) = n := by
  rw [V.val_zpow, hϖ, mul_one]

/-- `val_uniformizer` satisfies the natural-power formula `V.val (ϖ ^ n) = (n : ℤ)`. -/
@[simp] theorem val_uniformizer_pow {ϖ : G} (hϖ : V.IsUniformizer ϖ)
    (n : ℕ) :
    V.val (ϖ ^ n) = (n : ℤ) := by
  simpa using V.val_uniformizer_zpow hϖ (n : ℤ)

/-- Characterizes `ϖ ^ n ∈ V.zeroSubgroup` by the equivalent condition `n = 0`. -/
theorem uniformizer_zpow_mem_zeroSubgroup_iff {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (n : ℤ) :
    ϖ ^ n ∈ V.zeroSubgroup ↔ n = 0 := by
  rw [V.mem_zeroSubgroup_iff, V.val_uniformizer_zpow hϖ n]

/-- Characterizes `ϖ ^ n ∈ V.zeroSubgroup` by the equivalent condition `n = 0`. -/
theorem uniformizer_pow_mem_zeroSubgroup_iff {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (n : ℕ) :
    ϖ ^ n ∈ V.zeroSubgroup ↔ n = 0 := by
  rw [V.mem_zeroSubgroup_iff, V.val_uniformizer_pow hϖ n]
  exact Int.ofNat_eq_zero

/-- The specified map is surjective: `Function.Surjective V.val`. -/
theorem val_surjective_of_uniformizer {ϖ : G} (hϖ : V.IsUniformizer ϖ) :
    Function.Surjective V.val := by
  intro n
  exact ⟨ϖ ^ n, V.val_uniformizer_zpow hϖ n⟩

/-- Characterizes `V.HasUniformizer` by the equivalent condition `Function.Surjective V.val`. -/
theorem hasUniformizer_iff_val_surjective :
    V.HasUniformizer ↔ Function.Surjective V.val := by
  constructor
  · rintro ⟨ϖ, hϖ⟩
    exact V.val_surjective_of_uniformizer hϖ
  · exact V.hasUniformizer_of_surjective

/-- Establishes the identity `V.valueSubgroup = ⊤`. -/
theorem valueSubgroup_eq_top_of_uniformizer {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) :
    V.valueSubgroup = ⊤ :=
  V.valueSubgroup_eq_top_of_surjective
    (V.val_surjective_of_uniformizer hϖ)

/-- Uniformizer form of the quotient equivalence `G / G⁰ ≃ Multiplicative ℤ`.
The uniformizer proves that the value group is all of `ℤ`. -/
noncomputable def quotientZeroSubgroupEquivMultiplicativeIntOfUniformizer
    {ϖ : G} (hϖ : V.IsUniformizer ϖ) :
    G ⧸ V.zeroSubgroup ≃* Multiplicative ℤ :=
  V.quotientZeroSubgroupEquivMultiplicativeInt
    (V.val_surjective_of_uniformizer hϖ)

/--
`coe_quotientZeroSubgroupEquivValueSubgroup_uniformizer` satisfies the integer-power formula
`((V.quotientZeroSubgroupEquivValueSubgroup (QuotientGroup.mk' V.zeroSubgroup (ϖ ^ n)) :
V.valueSubgroup) : Multiplicative ℤ) = Multiplicative.ofAdd n`.
-/
@[simp] theorem coe_quotientZeroSubgroupEquivValueSubgroup_uniformizer_zpow
    {ϖ : G} (hϖ : V.IsUniformizer ϖ) (n : ℤ) :
    ((V.quotientZeroSubgroupEquivValueSubgroup
        (QuotientGroup.mk' V.zeroSubgroup (ϖ ^ n)) : V.valueSubgroup) :
      Multiplicative ℤ) = Multiplicative.ofAdd n := by
  rw [V.coe_quotientZeroSubgroupEquivValueSubgroup_mk,
    V.val_uniformizer_zpow hϖ n]

/--
`toAdd_quotientZeroSubgroupEquivValueSubgroup_uniformizer` satisfies the integer-power formula
`Multiplicative.toAdd (((V.quotientZeroSubgroupEquivValueSubgroup (QuotientGroup.mk'
V.zeroSubgroup (ϖ ^ n)) : V.valueSubgroup) : Multiplicative ℤ)) = n`.
-/
@[simp] theorem toAdd_quotientZeroSubgroupEquivValueSubgroup_uniformizer_zpow
    {ϖ : G} (hϖ : V.IsUniformizer ϖ) (n : ℤ) :
    Multiplicative.toAdd
      (((V.quotientZeroSubgroupEquivValueSubgroup
          (QuotientGroup.mk' V.zeroSubgroup (ϖ ^ n)) : V.valueSubgroup) :
        Multiplicative ℤ)) = n := by
  rw [V.coe_quotientZeroSubgroupEquivValueSubgroup_uniformizer_zpow hϖ n,
    toAdd_ofAdd]

/-- A representative-level decomposition `x = u * ϖ^n`, with `u` of valuation
zero.  This is the abstract multiplicative form of `Kˣ = O_Kˣ · ϖ^ℤ`. -/
structure UnitUniformizerDecomposition (ϖ x : G) where
  /-- The valuation-zero factor. -/
  unitPart : G
  /-- The unit factor has valuation zero. -/
  unit_mem : unitPart ∈ V.zeroSubgroup
  /-- The exponent of the chosen uniformizer. -/
  exponent : ℤ
  /-- Reconstruction from the unit factor and uniformizer power. -/
  eq_unit_mul_zpow : x = unitPart * ϖ ^ exponent

/-- Every element admits a unit-uniformizer decomposition with respect to `ϖ`. -/
def HasUnitUniformizerDecomposition (ϖ : G) : Prop :=
  ∀ x : G, Nonempty (V.UnitUniformizerDecomposition ϖ x)

/-- The canonical unit-uniformizer decomposition attached to a uniformizer. -/
def canonicalUnitUniformizerDecomposition {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) :
    V.UnitUniformizerDecomposition ϖ x where
  unitPart := x * ϖ ^ (-(V.val x))
  unit_mem := by
    rw [V.mem_zeroSubgroup_iff, V.val_mul, V.val_zpow, hϖ]
    ring
  exponent := V.val x
  eq_unit_mul_zpow := by
    calc
      x = x * 1 := by rw [mul_one]
      _ = x * (ϖ ^ (-(V.val x)) * ϖ ^ V.val x) := by
        rw [← zpow_add, neg_add_cancel, zpow_zero]
      _ = (x * ϖ ^ (-(V.val x))) * ϖ ^ V.val x := by
        rw [mul_assoc]

/--
A chosen uniformizer gives a unit-times-uniformizer-power decomposition of every group element.
-/
theorem hasUnitUniformizerDecomposition_of_uniformizer {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) :
    V.HasUnitUniformizerDecomposition ϖ := by
  intro x
  exact ⟨V.canonicalUnitUniformizerDecomposition hϖ x⟩

/--
Every group element has a unit-times-uniformizer-power decomposition relative to a chosen
uniformizer.
-/
theorem unitUniformizerDecomposition {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) :
    Nonempty (V.UnitUniformizerDecomposition ϖ x) :=
  V.hasUnitUniformizerDecomposition_of_uniformizer hϖ x

/--
`exists_zeroSubgroup_mul_uniformizer` satisfies the integer-power formula `∃ u : G, u ∈
V.zeroSubgroup ∧ ∃ n : ℤ, x = u * ϖ ^ n`.
-/
theorem exists_zeroSubgroup_mul_uniformizer_zpow {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ ∃ n : ℤ, x = u * ϖ ^ n := by
  rcases V.unitUniformizerDecomposition hϖ x with ⟨d⟩
  exact ⟨d.unitPart, d.unit_mem, d.exponent, d.eq_unit_mul_zpow⟩

/-- Establishes the identity `∃ u : G, u ∈ V.zeroSubgroup ∧ u * ϖ ^ V.val x = x`. -/
theorem exists_zeroSubgroup_mul_uniformizer_zpow_eq {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ u * ϖ ^ V.val x = x := by
  let d := V.canonicalUnitUniformizerDecomposition hϖ x
  exact ⟨d.unitPart, d.unit_mem, d.eq_unit_mul_zpow.symm⟩

/--
Characterizes `V.val x = n` by the equivalent condition `∃ u : G, u ∈ V.zeroSubgroup ∧ u * ϖ ^ n =
x`.
-/
theorem val_eq_iff_exists_zeroSubgroup_mul_uniformizer_zpow {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) (n : ℤ) :
    V.val x = n ↔ ∃ u : G, u ∈ V.zeroSubgroup ∧ u * ϖ ^ n = x := by
  constructor
  · intro hx
    refine ⟨x * (ϖ ^ n)⁻¹, ?_, ?_⟩
    · rw [V.mem_zeroSubgroup_iff, V.val_mul, V.val_inv,
        V.val_uniformizer_zpow hϖ n, hx]
      ring
    · rw [mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨u, hu, hux⟩
    rw [← hux, V.val_mul, (V.mem_zeroSubgroup_iff u).1 hu,
      V.val_uniformizer_zpow hϖ n, zero_add]

/--
Characterizes `V.val x = n` by the equivalent condition `∃ u : G, u ∈ V.zeroSubgroup ∧ x = u * ϖ ^
n`.
-/
theorem val_eq_iff_exists_eq_zeroSubgroup_mul_uniformizer_zpow {ϖ : G}
    (hϖ : V.IsUniformizer ϖ) (x : G) (n : ℤ) :
    V.val x = n ↔ ∃ u : G, u ∈ V.zeroSubgroup ∧ x = u * ϖ ^ n := by
  constructor
  · intro hx
    rcases (V.val_eq_iff_exists_zeroSubgroup_mul_uniformizer_zpow hϖ x n).1 hx
      with ⟨u, hu, hux⟩
    exact ⟨u, hu, hux.symm⟩
  · rintro ⟨u, hu, hx⟩
    rw [hx, V.val_mul, (V.mem_zeroSubgroup_iff u).1 hu,
      V.val_uniformizer_zpow hϖ n]
    ring

namespace UnitUniformizerDecomposition

variable {V : MultiplicativeIntegerValuation G} {ϖ x : G}

/-- Establishes the identity `V.val d.unitPart = 0`. -/
@[simp] theorem unitPart_val_zero
    (d : V.UnitUniformizerDecomposition ϖ x) :
    V.val d.unitPart = 0 :=
  (V.mem_zeroSubgroup_iff d.unitPart).1 d.unit_mem

/-- The valuation of the represented element is the exponent when `ϖ` is a
uniformizer. -/
theorem val_eq_exponent (hϖ : V.IsUniformizer ϖ)
    (d : V.UnitUniformizerDecomposition ϖ x) :
    V.val x = d.exponent := by
  calc
    V.val x = V.val (d.unitPart * ϖ ^ d.exponent) := by
      exact congrArg V.val d.eq_unit_mul_zpow
    _ = V.val d.unitPart + V.val (ϖ ^ d.exponent) := by
      rw [V.val_mul]
    _ = 0 + V.val (ϖ ^ d.exponent) := by
      rw [unitPart_val_zero d]
    _ = 0 + d.exponent := by
      rw [V.val_uniformizer_zpow hϖ d.exponent]
    _ = d.exponent := by
      rw [zero_add]

/-- The unit part is recovered from the represented element and the recorded
exponent. -/
theorem unitPart_eq_mul_inv_zpow
    (d : V.UnitUniformizerDecomposition ϖ x) :
    d.unitPart = x * (ϖ ^ d.exponent)⁻¹ := by
  calc
    d.unitPart =
        (d.unitPart * ϖ ^ d.exponent) * (ϖ ^ d.exponent)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel, mul_one]
    _ = x * (ϖ ^ d.exponent)⁻¹ := by
      rw [← d.eq_unit_mul_zpow]

/-- If two decompositions use the same exponent, then their unit parts agree. -/
theorem unitPart_unique_of_exponent_eq
    (d₁ d₂ : V.UnitUniformizerDecomposition ϖ x)
    (h : d₁.exponent = d₂.exponent) :
    d₁.unitPart = d₂.unitPart := by
  rw [unitPart_eq_mul_inv_zpow d₁, unitPart_eq_mul_inv_zpow d₂, h]

/-- The exponent in a unit-uniformizer decomposition is unique. -/
theorem exponent_unique (hϖ : V.IsUniformizer ϖ)
    (d₁ d₂ : V.UnitUniformizerDecomposition ϖ x) :
    d₁.exponent = d₂.exponent := by
  calc
    d₁.exponent = V.val x := (val_eq_exponent hϖ d₁).symm
    _ = d₂.exponent := val_eq_exponent hϖ d₂

/-- The unit part in a unit-uniformizer decomposition is unique once the
uniformizer is fixed. -/
theorem unitPart_unique (hϖ : V.IsUniformizer ϖ)
    (d₁ d₂ : V.UnitUniformizerDecomposition ϖ x) :
    d₁.unitPart = d₂.unitPart :=
  unitPart_unique_of_exponent_eq d₁ d₂ (exponent_unique hϖ d₁ d₂)

/-- A valuation-zero multiple of a uniformizer power has valuation equal to
the exponent. -/
theorem val_unit_mul_zpow (hϖ : V.IsUniformizer ϖ)
    {u : G} (hu : u ∈ V.zeroSubgroup) (n : ℤ) :
    V.val (u * ϖ ^ n) = n := by
  rw [V.val_mul, (V.mem_zeroSubgroup_iff u).1 hu,
    V.val_uniformizer_zpow hϖ n, zero_add]

/-- A uniformizer power has valuation equal to its exponent. -/
theorem val_uniformizer_zpow (hϖ : V.IsUniformizer ϖ) (n : ℤ) :
    V.val (ϖ ^ n) = n :=
  V.val_uniformizer_zpow hϖ n

/-- A natural power of a uniformizer has valuation equal to the natural
exponent. -/
theorem val_uniformizer_pow (hϖ : V.IsUniformizer ϖ) (n : ℕ) :
    V.val (ϖ ^ n) = (n : ℤ) :=
  V.val_uniformizer_pow hϖ n

/-- Equality of two unit-uniformizer normal forms forces equality of
exponents. -/
theorem exponent_unique_of_unit_mul_eq (hϖ : V.IsUniformizer ϖ)
    {u w : G} (hu : u ∈ V.zeroSubgroup) (hw : w ∈ V.zeroSubgroup)
    {m n : ℤ} (h : u * ϖ ^ m = w * ϖ ^ n) :
    m = n := by
  have hv := congrArg V.val h
  rw [val_unit_mul_zpow hϖ hu m, val_unit_mul_zpow hϖ hw n] at hv
  exact hv

/-- Equality of two unit-uniformizer normal forms is equivalent to equality of
both the unit part and exponent. -/
theorem unit_mul_zpow_eq_iff (hϖ : V.IsUniformizer ϖ)
    {u w : G} (hu : u ∈ V.zeroSubgroup) (hw : w ∈ V.zeroSubgroup)
    {m n : ℤ} :
    u * ϖ ^ m = w * ϖ ^ n ↔ u = w ∧ m = n := by
  constructor
  · intro h
    have hmn : m = n :=
      exponent_unique_of_unit_mul_eq hϖ hu hw h
    have huw : u = w := by
      calc
        u = (u * ϖ ^ m) * (ϖ ^ m)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel, mul_one]
        _ = (w * ϖ ^ n) * (ϖ ^ m)⁻¹ := by
          rw [h]
        _ = (w * ϖ ^ m) * (ϖ ^ m)⁻¹ := by
          rw [hmn]
        _ = w := by
          rw [mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨huw, hmn⟩
  · rintro ⟨huw, hmn⟩
    rw [huw, hmn]

/-- Equality of two unit-uniformizer normal forms is equivalent to equality of
exponents together with equality of unit parts. -/
theorem unit_mul_zpow_eq_iff_exponent_eq_and_unit_eq
    (hϖ : V.IsUniformizer ϖ)
    {u w : G} (hu : u ∈ V.zeroSubgroup) (hw : w ∈ V.zeroSubgroup)
    {m n : ℤ} :
    u * ϖ ^ m = w * ϖ ^ n ↔ m = n ∧ u = w := by
  rw [unit_mul_zpow_eq_iff hϖ hu hw]
  constructor
  · rintro ⟨huw, hmn⟩
    exact ⟨hmn, huw⟩
  · rintro ⟨hmn, huw⟩
    exact ⟨huw, hmn⟩

end UnitUniformizerDecomposition

/-- Establishes the identity `d₁.exponent = d₂.exponent`. -/
theorem uniformizer_exponent_unique {ϖ x : G}
    (hϖ : V.IsUniformizer ϖ)
    (d₁ d₂ : V.UnitUniformizerDecomposition ϖ x) :
    d₁.exponent = d₂.exponent :=
  UnitUniformizerDecomposition.exponent_unique hϖ d₁ d₂

/-- Establishes the identity `d₁.unitPart = d₂.unitPart`. -/
theorem uniformizer_unitPart_unique {ϖ x : G}
    (hϖ : V.IsUniformizer ϖ)
    (d₁ d₂ : V.UnitUniformizerDecomposition ϖ x) :
    d₁.unitPart = d₂.unitPart :=
  UnitUniformizerDecomposition.unitPart_unique hϖ d₁ d₂

/-- Establishes the identity `V.val (u * ϖ ^ n) = n`. -/
theorem valuation_uniformizer_normal_form {ϖ u : G}
    (hϖ : V.IsUniformizer ϖ) (hu : u ∈ V.zeroSubgroup) (n : ℤ) :
    V.val (u * ϖ ^ n) = n :=
  UnitUniformizerDecomposition.val_unit_mul_zpow hϖ hu n

/-- Characterizes `u * ϖ ^ m = w * ϖ ^ n` by the equivalent condition `u = w ∧ m = n`. -/
theorem unit_uniformizer_normal_form_eq_iff {ϖ u w : G}
    (hϖ : V.IsUniformizer ϖ) (hu : u ∈ V.zeroSubgroup)
    (hw : w ∈ V.zeroSubgroup) {m n : ℤ} :
    u * ϖ ^ m = w * ϖ ^ n ↔ u = w ∧ m = n :=
  UnitUniformizerDecomposition.unit_mul_zpow_eq_iff hϖ hu hw

/-- Establishes the membership statement `x * y ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_mul_mem {x y : G}
    (hx : x ∈ V.zeroSubgroup) (hy : y ∈ V.zeroSubgroup) :
    x * y ∈ V.zeroSubgroup :=
  V.zeroSubgroup.mul_mem hx hy

/-- Establishes the membership statement `x⁻¹ ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_inv_mem {x : G} (hx : x ∈ V.zeroSubgroup) :
    x⁻¹ ∈ V.zeroSubgroup :=
  V.zeroSubgroup.inv_mem hx

/-- Establishes the membership statement `x / y ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_div_mem {x y : G}
    (hx : x ∈ V.zeroSubgroup) (hy : y ∈ V.zeroSubgroup) :
    x / y ∈ V.zeroSubgroup := by
  simpa [div_eq_mul_inv] using
    V.zeroSubgroup_mul_mem hx (V.zeroSubgroup_inv_mem hy)

/-- Characterizes `x / y ∈ V.zeroSubgroup` by the equivalent condition `V.val x = V.val y`. -/
theorem div_mem_zeroSubgroup_iff (x y : G) :
    x / y ∈ V.zeroSubgroup ↔ V.val x = V.val y := by
  rw [MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V (x / y),
    V.val_div_eq_zero_iff]

/-- Establishes the identity `V.val x = V.val y`. -/
theorem val_eq_of_div_mem_zeroSubgroup {x y : G}
    (hxy : x / y ∈ V.zeroSubgroup) :
    V.val x = V.val y :=
  (V.div_mem_zeroSubgroup_iff x y).1 hxy

/-- Establishes the membership statement `x / y ∈ V.zeroSubgroup`. -/
theorem div_mem_zeroSubgroup_of_val_eq {x y : G} (hxy : V.val x = V.val y) :
    x / y ∈ V.zeroSubgroup :=
  (V.div_mem_zeroSubgroup_iff x y).2 hxy

/-- In the valuation-zero subgroup, the right quotient `x / y` and the left
quotient `y⁻¹ * x` give the same membership test. -/
theorem div_mem_zeroSubgroup_iff_inv_mul_mem_zeroSubgroup (x y : G) :
    x / y ∈ V.zeroSubgroup ↔ y⁻¹ * x ∈ V.zeroSubgroup := by
  simpa [div_eq_mul_inv] using
    ((inferInstance : (V.zeroSubgroup).Normal).mem_comm_iff
      (a := x) (b := y⁻¹))

/-- Left-quotient version of
`div_mem_zeroSubgroup_iff_inv_mul_mem_zeroSubgroup`. -/
theorem inv_mul_mem_zeroSubgroup_iff_div_mem_zeroSubgroup (x y : G) :
    y⁻¹ * x ∈ V.zeroSubgroup ↔ x / y ∈ V.zeroSubgroup :=
  (V.div_mem_zeroSubgroup_iff_inv_mul_mem_zeroSubgroup x y).symm

/-- Left-quotient version of `div_mem_zeroSubgroup_iff`. -/
theorem inv_mul_mem_zeroSubgroup_iff (x y : G) :
    y⁻¹ * x ∈ V.zeroSubgroup ↔ V.val x = V.val y := by
  rw [V.inv_mul_mem_zeroSubgroup_iff_div_mem_zeroSubgroup x y,
    V.div_mem_zeroSubgroup_iff x y]

/-- Establishes the identity `V.val x = V.val y`. -/
theorem val_eq_of_inv_mul_mem_zeroSubgroup {x y : G}
    (hxy : y⁻¹ * x ∈ V.zeroSubgroup) :
    V.val x = V.val y :=
  (V.inv_mul_mem_zeroSubgroup_iff x y).1 hxy

/-- Establishes the membership statement `y⁻¹ * x ∈ V.zeroSubgroup`. -/
theorem inv_mul_mem_zeroSubgroup_of_val_eq {x y : G}
    (hxy : V.val x = V.val y) :
    y⁻¹ * x ∈ V.zeroSubgroup :=
  (V.inv_mul_mem_zeroSubgroup_iff x y).2 hxy

/-- Equality in `G ⧸ zeroSubgroup`, in right-quotient form. -/
theorem quotientZeroSubgroup_mk_eq_iff_div_mem (x y : G) :
    QuotientGroup.mk' V.zeroSubgroup x =
        QuotientGroup.mk' V.zeroSubgroup y ↔
      x / y ∈ V.zeroSubgroup := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := V.zeroSubgroup) (x := x) (y := y))

/-- Equality in `G ⧸ zeroSubgroup`, in left-quotient form. -/
theorem quotientZeroSubgroup_mk_eq_iff_inv_mul_mem (x y : G) :
    QuotientGroup.mk' V.zeroSubgroup x =
        QuotientGroup.mk' V.zeroSubgroup y ↔
      y⁻¹ * x ∈ V.zeroSubgroup := by
  rw [V.quotientZeroSubgroup_mk_eq_iff_div_mem x y,
    V.div_mem_zeroSubgroup_iff_inv_mul_mem_zeroSubgroup x y]

/-- Equality in `G ⧸ zeroSubgroup` is equality of valuations. -/
theorem quotientZeroSubgroup_mk_eq_iff_val_eq (x y : G) :
    QuotientGroup.mk' V.zeroSubgroup x =
        QuotientGroup.mk' V.zeroSubgroup y ↔
      V.val x = V.val y := by
  rw [V.quotientZeroSubgroup_mk_eq_iff_div_mem x y,
    V.div_mem_zeroSubgroup_iff x y]

/-- Two elements have quotient in the zero-valuation subgroup exactly when the
left element is the right element multiplied on the left by a zero-valuation
element.  This is the right-coset representative form used in
`Kˣ / O_Kˣ` calculations. -/
theorem div_mem_zeroSubgroup_iff_exists_zeroSubgroup_mul_eq (x y : G) :
    x / y ∈ V.zeroSubgroup ↔
      ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x := by
  constructor
  · intro hxy
    exact ⟨x / y, hxy, by simp [div_eq_mul_inv, mul_assoc]⟩
  · rintro ⟨u, hu, hux⟩
    have hu_eq : u = x / y := by
      have h := congrArg (fun t : G => t * y⁻¹) hux
      simpa [div_eq_mul_inv, mul_assoc] using h
    simpa [← hu_eq] using hu

/-- Establishes the identity `∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x`. -/
theorem exists_zeroSubgroup_mul_eq_of_div_mem_zeroSubgroup
    {x y : G} (hxy : x / y ∈ V.zeroSubgroup) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x :=
  (V.div_mem_zeroSubgroup_iff_exists_zeroSubgroup_mul_eq x y).1 hxy

/-- Establishes the membership statement `x / y ∈ V.zeroSubgroup`. -/
theorem div_mem_zeroSubgroup_of_exists_zeroSubgroup_mul_eq
    {x y : G} (hxy : ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x) :
    x / y ∈ V.zeroSubgroup :=
  (V.div_mem_zeroSubgroup_iff_exists_zeroSubgroup_mul_eq x y).2 hxy

/-- Two elements have left quotient in the zero-valuation subgroup exactly when
the left element is the right element multiplied on the right by a
zero-valuation element. -/
theorem inv_mul_mem_zeroSubgroup_iff_exists_mul_zeroSubgroup_eq (x y : G) :
    y⁻¹ * x ∈ V.zeroSubgroup ↔
      ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x := by
  constructor
  · intro hxy
    exact ⟨y⁻¹ * x, hxy, by simp⟩
  · rintro ⟨u, hu, hyu⟩
    have hu_eq : u = y⁻¹ * x := by
      have h := congrArg (fun t : G => y⁻¹ * t) hyu
      simpa [mul_assoc] using h
    simpa [← hu_eq] using hu

/-- Establishes the identity `∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x`. -/
theorem exists_mul_zeroSubgroup_eq_of_inv_mul_mem_zeroSubgroup
    {x y : G} (hxy : y⁻¹ * x ∈ V.zeroSubgroup) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x :=
  (V.inv_mul_mem_zeroSubgroup_iff_exists_mul_zeroSubgroup_eq x y).1 hxy

/-- Establishes the membership statement `y⁻¹ * x ∈ V.zeroSubgroup`. -/
theorem inv_mul_mem_zeroSubgroup_of_exists_mul_zeroSubgroup_eq
    {x y : G} (hxy : ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x) :
    y⁻¹ * x ∈ V.zeroSubgroup :=
  (V.inv_mul_mem_zeroSubgroup_iff_exists_mul_zeroSubgroup_eq x y).2 hxy

/--
Characterizes `V.val x = V.val y` by the equivalent condition `∃ u : G, u ∈ V.zeroSubgroup ∧ u * y
= x`.
-/
theorem val_eq_iff_exists_zeroSubgroup_mul_eq (x y : G) :
    V.val x = V.val y ↔
      ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x := by
  rw [← V.div_mem_zeroSubgroup_iff x y,
    V.div_mem_zeroSubgroup_iff_exists_zeroSubgroup_mul_eq x y]

/--
Characterizes `V.val x = V.val y` by the equivalent condition `∃ u : G, u ∈ V.zeroSubgroup ∧ y * u
= x`.
-/
theorem val_eq_iff_exists_mul_zeroSubgroup_eq (x y : G) :
    V.val x = V.val y ↔
      ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x := by
  rw [← V.inv_mul_mem_zeroSubgroup_iff x y,
    V.inv_mul_mem_zeroSubgroup_iff_exists_mul_zeroSubgroup_eq x y]

/-- Establishes the identity `∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x`. -/
theorem exists_zeroSubgroup_mul_eq_of_val_eq {x y : G}
    (hxy : V.val x = V.val y) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x :=
  (V.val_eq_iff_exists_zeroSubgroup_mul_eq x y).1 hxy

/-- Establishes the identity `∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x`. -/
theorem exists_mul_zeroSubgroup_eq_of_val_eq {x y : G}
    (hxy : V.val x = V.val y) :
    ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x :=
  (V.val_eq_iff_exists_mul_zeroSubgroup_eq x y).1 hxy

/-- Establishes the identity `V.val x = V.val y`. -/
theorem val_eq_of_exists_zeroSubgroup_mul_eq {x y : G}
    (hxy : ∃ u : G, u ∈ V.zeroSubgroup ∧ u * y = x) :
    V.val x = V.val y :=
  (V.val_eq_iff_exists_zeroSubgroup_mul_eq x y).2 hxy

/-- Establishes the identity `V.val x = V.val y`. -/
theorem val_eq_of_exists_mul_zeroSubgroup_eq {x y : G}
    (hxy : ∃ u : G, u ∈ V.zeroSubgroup ∧ y * u = x) :
    V.val x = V.val y :=
  (V.val_eq_iff_exists_mul_zeroSubgroup_eq x y).2 hxy

/-- Characterizes `V.val x = 0` by the equivalent condition `x ∈ V.zeroSubgroup`. -/
theorem val_eq_zero_iff_mem_zeroSubgroup (x : G) :
    V.val x = 0 ↔ x ∈ V.zeroSubgroup :=
  (MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V x).symm

/-- Establishes the membership statement `x ^ n ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_pow_mem {x : G} (hx : x ∈ V.zeroSubgroup) (n : ℕ) :
    x ^ n ∈ V.zeroSubgroup :=
  V.zeroSubgroup.pow_mem hx n

/-- Establishes the membership statement `x ^ n ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_zpow_mem {x : G} (hx : x ∈ V.zeroSubgroup) (n : ℤ) :
    x ^ n ∈ V.zeroSubgroup :=
  V.zeroSubgroup.zpow_mem hx n

/-- Characterizes `x ^ n ∈ V.zeroSubgroup` by the equivalent condition `x ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_pow_mem_iff_of_ne_zero (x : G) {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  rw [MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V (x ^ n),
    MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V x]
  exact V.val_pow_eq_zero_iff_of_ne_zero x hn

/-- Characterizes `x ^ n ∈ V.zeroSubgroup` by the equivalent condition `x ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_zpow_mem_iff_of_ne_zero (x : G) {n : ℤ} (hn : n ≠ 0) :
    x ^ n ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  rw [MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V (x ^ n),
    MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V x]
  exact V.val_zpow_eq_zero_iff_of_ne_zero x hn

/-- Characterizes `x * u ∈ V.zeroSubgroup` by the equivalent condition `x ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_mul_iff_right {x u : G} (hu : u ∈ V.zeroSubgroup) :
    x * u ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  constructor
  · intro hxu
    have h : (x * u) * u⁻¹ ∈ V.zeroSubgroup :=
      V.zeroSubgroup_mul_mem hxu (V.zeroSubgroup_inv_mem hu)
    simpa [mul_assoc] using h
  · intro hx
    exact V.zeroSubgroup_mul_mem hx hu

/-- Characterizes `u * x ∈ V.zeroSubgroup` by the equivalent condition `x ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_mul_iff_left {u x : G} (hu : u ∈ V.zeroSubgroup) :
    u * x ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  constructor
  · intro hux
    have h : u⁻¹ * (u * x) ∈ V.zeroSubgroup :=
      V.zeroSubgroup_mul_mem (V.zeroSubgroup_inv_mem hu) hux
    simpa [mul_assoc] using h
  · intro hx
    exact V.zeroSubgroup_mul_mem hu hx

/-- Characterizes `x / u ∈ V.zeroSubgroup` by the equivalent condition `x ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_div_iff_right {x u : G} (hu : u ∈ V.zeroSubgroup) :
    x / u ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  simpa [div_eq_mul_inv] using
    V.zeroSubgroup_mul_iff_right (x := x) (u := u⁻¹)
      (V.zeroSubgroup_inv_mem hu)

/-- Characterizes `u / x ∈ V.zeroSubgroup` by the equivalent condition `x ∈ V.zeroSubgroup`. -/
theorem zeroSubgroup_div_iff_left {u x : G} (hu : u ∈ V.zeroSubgroup) :
    u / x ∈ V.zeroSubgroup ↔ x ∈ V.zeroSubgroup := by
  rw [V.div_mem_zeroSubgroup_iff,
    (MultiplicativeIntegerValuation.mem_zeroSubgroup_iff V u).1 hu]
  constructor
  · intro h
    exact (V.val_eq_zero_iff_mem_zeroSubgroup x).1 h.symm
  · intro hx
    rw [(V.val_eq_zero_iff_mem_zeroSubgroup x).2 hx]

/-- Establishes the identity `V.val (x * u) = V.val x`. -/
theorem val_mul_eq_left_of_right_zero {x u : G} (hu : V.val u = 0) :
    V.val (x * u) = V.val x := by
  rw [V.val_mul, hu, add_zero]

/-- Establishes the identity `V.val (u * x) = V.val x`. -/
theorem val_mul_eq_right_of_left_zero {u x : G} (hu : V.val u = 0) :
    V.val (u * x) = V.val x := by
  rw [V.val_mul, hu, zero_add]

/-- `val_zeroSubgroup_mul` satisfies the integer-power formula `V.val (u * γ ^ n) = n * V.val γ`. -/
theorem val_zeroSubgroup_mul_zpow {u γ : G}
    (hu : u ∈ V.zeroSubgroup) (n : ℤ) :
    V.val (u * γ ^ n) = n * V.val γ := by
  rw [V.val_mul, (V.mem_zeroSubgroup_iff u).1 hu, V.val_zpow, zero_add]

/-- Establishes the identity `V.val (u * γ ^ n) = n * V.val γ`. -/
theorem val_subgroup_mul_zpow_of_le_zeroSubgroup
    (P : Subgroup G) (hP : P ≤ V.zeroSubgroup)
    {u γ : G} (hu : u ∈ P) (n : ℤ) :
    V.val (u * γ ^ n) = n * V.val γ :=
  V.val_zeroSubgroup_mul_zpow (hP hu) n

/--
`val_eq_generator_multiple_of_mem_subgroup_mul` satisfies the integer-power formula `V.val x = n *
V.val γ`.
-/
theorem val_eq_generator_multiple_of_mem_subgroup_mul_zpow
    (P : Subgroup G) (hP : P ≤ V.zeroSubgroup)
    {x u γ : G} (hu : u ∈ P) {n : ℤ}
    (hx : x = u * γ ^ n) :
    V.val x = n * V.val γ := by
  rw [hx]
  exact V.val_subgroup_mul_zpow_of_le_zeroSubgroup P hP hu n

end MultiplicativeIntegerValuation

/-- A norm-like homomorphism compatible with integer-valued valuations.

`residueDegree` is proof-attached data: it is the multiplier in
`valuation_formula`, not an independent field-extension invariant.  In the
usual discrete-valued application the source has a uniformizer, and evaluating
`valuation_formula` at that uniformizer uniquely determines this coefficient.
The generic group-level abstraction does not require a uniformizer, so it keeps
the coefficient together with the formula that certifies it. -/
structure ValuedNorm {G : Type u} {H : Type v} [Group G] [Group H]
    (vG : MultiplicativeIntegerValuation G)
    (vH : MultiplicativeIntegerValuation H) where
  /-- The multiplicative norm homomorphism. -/
  toHom : H →* G
  /-- The nonnegative scaling factor in the valuation formula. -/
  residueDegree : ℕ
  /-- Applying the norm scales valuation by the residue-degree factor. -/
  valuation_formula :
    ∀ x : H, vG.val (toHom x) = (residueDegree : ℤ) * vH.val x

end DiscreteValuationField

end

end LocalFieldTheory

end
