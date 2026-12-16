-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0029
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import DZ436.P0030

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.NormFiltration
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace LocalFieldTheory

/-!
# Norm compatibility with unit filtrations

A compatibility hypothesis for a norm and two unit filtrations immediately
produces homomorphisms on every filtration level.
-/

noncomputable section

universe u v

namespace DiscreteValuationField
namespace ValuedNorm

variable {G : Type u} {H : Type v} [Group G] [Group H]
variable {vG : MultiplicativeIntegerValuation G}
variable {vH : MultiplicativeIntegerValuation H}
variable (N : ValuedNorm vG vH)
variable (UG : AntitoneSubgroupFiltration G) (UH : AntitoneSubgroupFiltration H)
variable (targetLevel : ℕ → ℕ)

/-- A compatibility hypothesis for the norm and two filtrations. -/
abbrev MapsFiltrationLevels : Prop :=
  ∀ n {x : H}, x ∈ UH.principalUnitSubgroup n →
    N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n)

/-- The norm map restricted to a filtration level. -/
def mapLevelOfMapsFiltrationLevels
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ) :
    UH.principalUnitSubgroup n →* UG.principalUnitSubgroup (targetLevel n) where
  toFun x := ⟨N.toHom x.1, hN n x.2⟩
  map_one' := by
    apply Subtype.ext
    exact N.toHom.map_one
  map_mul' x y := by
    apply Subtype.ext
    exact N.toHom.map_mul x.1 y.1

/--
The defining evaluation formula for `mapLevelOfMapsFiltrationLevels` is
`(mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n x : G) = N.toHom x.1`.
-/
@[simp] theorem mapLevelOfMapsFiltrationLevels_apply
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (x : UH.principalUnitSubgroup n) :
    (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n x : G) =
      N.toHom x.1 :=
  rfl

/-- The raw membership consequence of filtration compatibility. -/
theorem maps_principalUnitSubgroup_of_mapsFiltrationLevels
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ) {x : H}
    (hx : x ∈ UH.principalUnitSubgroup n) :
    N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) :=
  hN n hx

/-- If the norm sends `U_H^n` into `U_G^(targetLevel n)`, then it also sends
it into any coarser target level. -/
theorem maps_principalUnitSubgroup_of_mapsFiltrationLevels_of_le
    (hN : MapsFiltrationLevels N UG UH targetLevel) {n m : ℕ}
    (hm : m ≤ targetLevel n) {x : H}
    (hx : x ∈ UH.principalUnitSubgroup n) :
    N.toHom x ∈ UG.principalUnitSubgroup m :=
  UG.mem_of_mem_of_le hm (hN n hx)

/-- Filtration compatibility can be weakened by replacing the target level by
a coarser one. -/
theorem mapsFiltrationLevels_of_le {targetLevel' : ℕ → ℕ}
    (hN : MapsFiltrationLevels N UG UH targetLevel)
    (hle : ∀ n, targetLevel' n ≤ targetLevel n) :
    MapsFiltrationLevels N UG UH targetLevel' := by
  intro n x hx
  exact N.maps_principalUnitSubgroup_of_mapsFiltrationLevels_of_le
    UG UH targetLevel hN (hle n) hx

/-- Surjectivity of the norm on a filtration level, stated without subtypes. -/
theorem mapLevelOfMapsFiltrationLevels_surjective_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ) :
    Function.Surjective
      (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n) ↔
      ∀ y ∈ UG.principalUnitSubgroup (targetLevel n),
        ∃ x ∈ UH.principalUnitSubgroup n, N.toHom x = y := by
  constructor
  · intro hsurj y hy
    rcases hsurj ⟨y, hy⟩ with ⟨x, hx⟩
    exact ⟨x.1, x.2, by
      simpa [mapLevelOfMapsFiltrationLevels_apply] using congr_arg Subtype.val hx⟩
  · intro h y
    rcases h y.1 y.2 with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/--
Characterizes `(mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n).range = ⊤` by the
equivalent condition `∀ y ∈ UG.principalUnitSubgroup (targetLevel n), ∃ x ∈
UH.principalUnitSubgroup n, N.toHom x = y`.
-/
theorem mapLevelOfMapsFiltrationLevels_range_eq_top_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ) :
    (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n).range = ⊤ ↔
      ∀ y ∈ UG.principalUnitSubgroup (targetLevel n),
        ∃ x ∈ UH.principalUnitSubgroup n, N.toHom x = y := by
  rw [MonoidHom.range_eq_top,
    mapLevelOfMapsFiltrationLevels_surjective_iff N UG UH targetLevel hN n]

/-- A compatible norm descends to the quotient by a filtration level. -/
def quotientMapOfMapsFiltrationLevels
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    H ⧸ UH.principalUnitSubgroup n →*
      G ⧸ UG.principalUnitSubgroup (targetLevel n) :=
  QuotientGroup.map (UH.principalUnitSubgroup n)
    (UG.principalUnitSubgroup (targetLevel n)) N.toHom (by
      intro x hx
      exact hN n hx)

/--
The defining evaluation formula for `quotientMapOfMapsFiltrationLevels` is
`quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n (QuotientGroup.mk x) =
QuotientGroup.mk (N.toHom x)`.
-/
@[simp] theorem quotientMapOfMapsFiltrationLevels_apply_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk x) =
      QuotientGroup.mk (N.toHom x) :=
  rfl

/--
Establishes the identity `quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
(QuotientGroup.mk' (UH.principalUnitSubgroup n) x) = QuotientGroup.mk' (UG.principalUnitSubgroup
(targetLevel n)) (N.toHom x)`.
-/
@[simp] theorem quotientMapOfMapsFiltrationLevels_apply_mk'
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) =
      QuotientGroup.mk' (UG.principalUnitSubgroup (targetLevel n))
        (N.toHom x) :=
  rfl

/-- The preimage of the target filtration subgroup under the valued norm. -/
def filtrationPreimageSubgroup (n : ℕ) : Subgroup H :=
  (UG.principalUnitSubgroup (targetLevel n)).comap N.toHom

/--
Characterizes `x ∈ N.filtrationPreimageSubgroup UG targetLevel n` by the equivalent condition
`N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n)`.
-/
@[simp] theorem mem_filtrationPreimageSubgroup_iff (n : ℕ) (x : H) :
    x ∈ N.filtrationPreimageSubgroup UG targetLevel n ↔
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) :=
  Iff.rfl

/--
Proves the bound `UH.principalUnitSubgroup n ≤ N.filtrationPreimageSubgroup UG targetLevel n`.
-/
theorem principalUnitSubgroup_le_filtrationPreimageSubgroup
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ) :
    UH.principalUnitSubgroup n ≤
      N.filtrationPreimageSubgroup UG targetLevel n := by
  intro x hx
  exact hN n hx

/-- The subgroup appearing in `(N.filtrationPreimageSubgroup UG targetLevel n).Normal` is normal. -/
instance filtrationPreimageSubgroup_normal
    (n : ℕ) [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (N.filtrationPreimageSubgroup UG targetLevel n).Normal := by
  dsimp [filtrationPreimageSubgroup]
  infer_instance

/-- The class of the norm-preimage of the target filtration subgroup inside
the source quotient `H ⧸ U_H^n`. -/
def filtrationPreimageClassInQuotient (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal] :
    Subgroup (H ⧸ UH.principalUnitSubgroup n) :=
  Subgroup.map (QuotientGroup.mk' (UH.principalUnitSubgroup n))
    (N.filtrationPreimageSubgroup UG targetLevel n)

/--
The subgroup appearing in `(N.filtrationPreimageClassInQuotient UG UH targetLevel n).Normal` is
normal.
-/
instance filtrationPreimageClassInQuotient_normal
    (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (N.filtrationPreimageClassInQuotient UG UH targetLevel n).Normal := by
  dsimp [filtrationPreimageClassInQuotient]
  infer_instance

/--
Characterizes `q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n` by the equivalent
condition `∃ x : H, x ∈ N.filtrationPreimageSubgroup UG targetLevel n ∧ QuotientGroup.mk'
(UH.principalUnitSubgroup n) x = q`.
-/
theorem mem_filtrationPreimageClassInQuotient_iff
    (n : ℕ) [(UH.principalUnitSubgroup n).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n ↔
      ∃ x : H, x ∈ N.filtrationPreimageSubgroup UG targetLevel n ∧
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = q :=
  Iff.rfl

/--
Characterizes `q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n` by the equivalent
condition `∃ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) ∧ QuotientGroup.mk'
(UH.principalUnitSubgroup n) x = q`.
-/
theorem mem_filtrationPreimageClassInQuotient_iff_exists_norm_mem
    (n : ℕ) [(UH.principalUnitSubgroup n).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n ↔
      ∃ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) ∧
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = q := by
  rw [N.mem_filtrationPreimageClassInQuotient_iff UG UH targetLevel n q]
  constructor
  · rintro ⟨x, hx, hxq⟩
    exact ⟨x, hx, hxq⟩
  · rintro ⟨x, hx, hxq⟩
    exact ⟨x, hx, hxq⟩

/--
Establishes the membership statement `QuotientGroup.mk' (UH.principalUnitSubgroup n) x ∈
N.filtrationPreimageClassInQuotient UG UH targetLevel n`.
-/
theorem filtrationPreimageClassInQuotient_mk_mem
    {n : ℕ} [(UH.principalUnitSubgroup n).Normal] {x : H}
    (hx : x ∈ N.filtrationPreimageSubgroup UG targetLevel n) :
    QuotientGroup.mk' (UH.principalUnitSubgroup n) x ∈
      N.filtrationPreimageClassInQuotient UG UH targetLevel n :=
  Subgroup.mem_map_of_mem
    (QuotientGroup.mk' (UH.principalUnitSubgroup n)) hx

/-- The kernel of the quotient norm map is the class of the preimage of the
target filtration subgroup in the source quotient. -/
theorem quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).ker =
      N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  exact QuotientGroup.ker_map (UH.principalUnitSubgroup n)
    (UG.principalUnitSubgroup (targetLevel n)) N.toHom (fun _ hx => hN n hx)

/--
Characterizes `q ∈ (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).ker` by the
equivalent condition `q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n`.
-/
theorem mem_quotientMapOfMapsFiltrationLevels_ker_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    q ∈ (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).ker ↔
      q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  rw [N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
    UG UH targetLevel hN n]

/-- Kernel criterion for arbitrary quotient elements under a filtration
quotient norm map. -/
theorem quotientMapOfMapsFiltrationLevels_eq_one_iff_mem_filtrationPreimageClass
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q = 1 ↔
      q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  rw [← MonoidHom.mem_ker,
    N.mem_quotientMapOfMapsFiltrationLevels_ker_iff UG UH targetLevel hN n q]

/-- Kernel criterion for arbitrary quotient elements, expanded as a concrete
representative whose norm lies in the target filtration subgroup. -/
theorem quotientMapOfMapsFiltrationLevels_eq_one_iff_exists_norm_mem_repr
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q = 1 ↔
      ∃ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) ∧
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = q := by
  rw [N.quotientMapOfMapsFiltrationLevels_eq_one_iff_mem_filtrationPreimageClass
      UG UH targetLevel hN n q,
    N.mem_filtrationPreimageClassInQuotient_iff_exists_norm_mem
      UG UH targetLevel n q]

/-- Equality criterion for arbitrary quotient elements under a filtration
quotient norm map, in right-quotient form. -/
theorem quotientMapOfMapsFiltrationLevels_eq_iff_div_mem_filtrationPreimageClass
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q r : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q =
        quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n r ↔
      q / r ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  rw [← N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
      UG UH targetLevel hN n,
    MonoidHom.mem_ker, MonoidHom.map_div, div_eq_one]

/-- Equality criterion for arbitrary quotient elements, expanded as a concrete
representative of `q / r` whose norm lies in the target filtration subgroup. -/
theorem quotientMapOfMapsFiltrationLevels_eq_iff_exists_norm_mem_div_repr
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q r : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q =
        quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n r ↔
      ∃ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) ∧
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = q / r := by
  rw [N.quotientMapOfMapsFiltrationLevels_eq_iff_div_mem_filtrationPreimageClass
      UG UH targetLevel hN n q r,
    N.mem_filtrationPreimageClassInQuotient_iff_exists_norm_mem
      UG UH targetLevel n (q / r)]

/-- Equality criterion for arbitrary quotient elements under a filtration
quotient norm map, in left-quotient form. -/
theorem quotientMapOfMapsFiltrationLevels_eq_iff_inv_mul_mem_filtrationPreimageClass
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q r : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q =
        quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n r ↔
      r⁻¹ * q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  rw [N.quotientMapOfMapsFiltrationLevels_eq_iff_div_mem_filtrationPreimageClass
    UG UH targetLevel hN n q r]
  simpa [div_eq_mul_inv] using
    ((inferInstance :
      (N.filtrationPreimageClassInQuotient UG UH targetLevel n).Normal).mem_comm_iff
        (a := q) (b := r⁻¹))

/-- Equality criterion for arbitrary quotient elements, expanded as a concrete
representative of `r⁻¹ * q` whose norm lies in the target filtration subgroup. -/
theorem quotientMapOfMapsFiltrationLevels_eq_iff_exists_norm_mem_inv_mul_repr
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q r : H ⧸ UH.principalUnitSubgroup n) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q =
        quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n r ↔
      ∃ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) ∧
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = r⁻¹ * q := by
  rw [N.quotientMapOfMapsFiltrationLevels_eq_iff_inv_mul_mem_filtrationPreimageClass
      UG UH targetLevel hN n q r,
    N.mem_filtrationPreimageClassInQuotient_iff_exists_norm_mem
      UG UH targetLevel n (r⁻¹ * q)]

/--
Characterizes `QuotientGroup.mk' (UH.principalUnitSubgroup n) x ∈
N.filtrationPreimageClassInQuotient UG UH targetLevel n` by the equivalent condition `N.toHom x ∈
UG.principalUnitSubgroup (targetLevel n)`.
-/
theorem quotientMapOfMapsFiltrationLevels_mk_mem_filtrationPreimageClass_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    QuotientGroup.mk' (UH.principalUnitSubgroup n) x ∈
        N.filtrationPreimageClassInQuotient UG UH targetLevel n ↔
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [← N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
    UG UH targetLevel hN n]
  change
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) = 1 ↔
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n)
  rw [N.quotientMapOfMapsFiltrationLevels_apply_mk' UG UH targetLevel hN n x]
  simp

/-- Injectivity of the filtration quotient norm map is equivalent to the
filtration-preimage kernel class being trivial. -/
theorem quotientMapOfMapsFiltrationLevels_injective_iff_filtrationPreimageClass_eq_bot
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Injective
        (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) ↔
      N.filtrationPreimageClassInQuotient UG UH targetLevel n = ⊥ := by
  rw [← N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
    UG UH targetLevel hN n]
  exact (MonoidHom.ker_eq_bot_iff
    (f := quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)).symm

/-- Concrete representative criterion for injectivity of the filtration
quotient norm map.  An element whose norm lands in the target filtration must
already be trivial modulo the source filtration. -/
theorem quotientMapOfMapsFiltrationLevels_injective_iff_forall_norm_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Injective
        (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) ↔
      ∀ x : H, N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) →
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = 1 := by
  rw [N.quotientMapOfMapsFiltrationLevels_injective_iff_filtrationPreimageClass_eq_bot
    UG UH targetLevel hN n]
  constructor
  · intro hbot x hx
    have hxmem :
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x ∈
          N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
      exact (N.quotientMapOfMapsFiltrationLevels_mk_mem_filtrationPreimageClass_iff
        UG UH targetLevel hN n x).2 hx
    have hxbot :
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x ∈
          (⊥ : Subgroup (H ⧸ UH.principalUnitSubgroup n)) := by
      simpa [hbot] using hxmem
    simpa [Subgroup.mem_bot] using hxbot
  · intro h
    apply le_antisymm
    · intro q hq
      rw [Subgroup.mem_bot]
      rcases
        (N.mem_filtrationPreimageClassInQuotient_iff_exists_norm_mem
          UG UH targetLevel n q).1 hq with
        ⟨x, hx, hxq⟩
      rw [← hxq]
      exact h x hx
    · intro q hq
      rw [Subgroup.mem_bot] at hq
      subst q
      exact Subgroup.one_mem _

/-- A practical injectivity criterion for filtration quotient norm maps. -/
theorem quotientMapOfMapsFiltrationLevels_injective_of_forall_norm_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hKer : ∀ x : H,
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) →
        QuotientGroup.mk' (UH.principalUnitSubgroup n) x = 1) :
    Function.Injective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) :=
  (N.quotientMapOfMapsFiltrationLevels_injective_iff_forall_norm_mem
    UG UH targetLevel hN n).2 hKer

/-- One criterion in the double quotient by the filtration-preimage kernel
class. -/
theorem quotientModuloFiltrationPreimageClass_mk_eq_one_iff
    (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q = 1 ↔
      q ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  simp [QuotientGroup.mk'_apply]

/--
Characterizes `QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
(QuotientGroup.mk' (UH.principalUnitSubgroup n) x) = 1` by the equivalent condition `N.toHom x ∈
UG.principalUnitSubgroup (targetLevel n)`.
-/
theorem quotientModuloFiltrationPreimageClass_mk_mk_eq_one_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) = 1 ↔
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.quotientModuloFiltrationPreimageClass_mk_eq_one_iff UG UH targetLevel n,
    N.quotientMapOfMapsFiltrationLevels_mk_mem_filtrationPreimageClass_iff
      UG UH targetLevel hN n x]

/-- Equality criterion in the double quotient by the filtration-preimage kernel
class. -/
theorem quotientModuloFiltrationPreimageClass_mk_eq_iff_div_mem
    (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q r : H ⧸ UH.principalUnitSubgroup n) :
    QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n) r ↔
      q / r ∈ N.filtrationPreimageClassInQuotient UG UH targetLevel n := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := N.filtrationPreimageClassInQuotient UG UH targetLevel n)
      (x := q) (y := r))

/--
Characterizes `QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
(QuotientGroup.mk' (UH.principalUnitSubgroup n) x) = QuotientGroup.mk'
(N.filtrationPreimageClassInQuotient UG UH targetLevel n) (QuotientGroup.mk'
(UH.principalUnitSubgroup n) y)` by the equivalent condition `N.toHom (x / y) ∈
UG.principalUnitSubgroup (targetLevel n)`.
-/
theorem quotientModuloFiltrationPreimageClass_mk_mk_eq_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x y : H) :
    QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) y) ↔
      N.toHom (x / y) ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.quotientModuloFiltrationPreimageClass_mk_eq_iff_div_mem
    UG UH targetLevel n]
  rw [← (QuotientGroup.mk' (UH.principalUnitSubgroup n)).map_div x y,
    N.quotientMapOfMapsFiltrationLevels_mk_mem_filtrationPreimageClass_iff
      UG UH targetLevel hN n (x / y)]

/-- Left-quotient form of
`quotientModuloFiltrationPreimageClass_mk_mk_eq_iff`. -/
theorem quotientModuloFiltrationPreimageClass_mk_mk_eq_iff_inv_mul
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x y : H) :
    QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) y) ↔
      N.toHom (y⁻¹ * x) ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.quotientModuloFiltrationPreimageClass_mk_mk_eq_iff
    UG UH targetLevel hN n x y,
    N.toHom.map_div,
    UG.principalUnitSubgroup_div_mem_iff_inv_mul_mem (targetLevel n)
      (N.toHom x) (N.toHom y)]
  simp [N.toHom.map_mul, N.toHom.map_inv]

/-- First-isomorphism form of the filtration quotient norm map, with codomain
the actual range when no surjectivity hypothesis is available. -/
noncomputable def quotientModuloFiltrationPreimageClassEquivRange
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (H ⧸ UH.principalUnitSubgroup n) ⧸
        N.filtrationPreimageClassInQuotient UG UH targetLevel n ≃*
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
        UG UH targetLevel hN n).symm).trans
    (QuotientGroup.quotientKerEquivRange
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n))

/--
Establishes the identity `N.quotientModuloFiltrationPreimageClassEquivRange UG UH targetLevel hN n
(QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) =
(quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict q`.
-/
@[simp] theorem quotientModuloFiltrationPreimageClassEquivRange_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) =
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict q :=
  rfl

/--
Establishes the identity `N.quotientModuloFiltrationPreimageClassEquivRange UG UH targetLevel hN n
(QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel n) (QuotientGroup.mk'
(UH.principalUnitSubgroup n) x)) = (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN
n).rangeRestrict (QuotientGroup.mk' (UH.principalUnitSubgroup n) x)`.
-/
@[simp] theorem quotientModuloFiltrationPreimageClassEquivRange_mk_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
          (QuotientGroup.mk' (UH.principalUnitSubgroup n) x)) =
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) :=
  rfl

/--
Establishes the identity `((N.quotientModuloFiltrationPreimageClassEquivRange UG UH targetLevel hN
n (QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) :
(quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range) : G ⧸ UG.principalUnitSubgroup
(targetLevel n)) = quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q`.
-/
@[simp] theorem coe_quotientModuloFiltrationPreimageClassEquivRange_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    ((N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range) :
        G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q := by
  rw [N.quotientModuloFiltrationPreimageClassEquivRange_mk
    UG UH targetLevel hN n q]
  rfl

/--
Establishes the identity `((N.quotientModuloFiltrationPreimageClassEquivRange UG UH targetLevel hN
n (QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel n) (QuotientGroup.mk'
(UH.principalUnitSubgroup n) x)) : (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN
n).range) : G ⧸ UG.principalUnitSubgroup (targetLevel n)) = QuotientGroup.mk'
(UG.principalUnitSubgroup (targetLevel n)) (N.toHom x)`.
-/
@[simp] theorem coe_quotientModuloFiltrationPreimageClassEquivRange_mk_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    ((N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
          (QuotientGroup.mk' (UH.principalUnitSubgroup n) x)) :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range) :
        G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
      QuotientGroup.mk' (UG.principalUnitSubgroup (targetLevel n))
        (N.toHom x) := by
  rw [N.coe_quotientModuloFiltrationPreimageClassEquivRange_mk
    UG UH targetLevel hN n
    (QuotientGroup.mk' (UH.principalUnitSubgroup n) x),
    N.quotientMapOfMapsFiltrationLevels_apply_mk' UG UH targetLevel hN n x]

/--
Establishes the identity `(N.quotientModuloFiltrationPreimageClassEquivRange UG UH targetLevel hN
n).symm ((quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict q) =
QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q`.
-/
@[simp] theorem quotientModuloFiltrationPreimageClassEquivRange_symm_rangeRestrict
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (q : H ⧸ UH.principalUnitSubgroup n) :
    (N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n).symm
        ((quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict q) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q := by
  apply (N.quotientModuloFiltrationPreimageClassEquivRange
    UG UH targetLevel hN n).injective
  calc
    N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        ((N.quotientModuloFiltrationPreimageClassEquivRange
          UG UH targetLevel hN n).symm
          ((quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict q)) =
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict q := by
        exact
          (N.quotientModuloFiltrationPreimageClassEquivRange
            UG UH targetLevel hN n).apply_symm_apply _
    _ =
      N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) := by
        rw [N.quotientModuloFiltrationPreimageClassEquivRange_mk
          UG UH targetLevel hN n q]

/--
Establishes the identity `(N.quotientModuloFiltrationPreimageClassEquivRange UG UH targetLevel hN
n).symm ((quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict
(QuotientGroup.mk' (UH.principalUnitSubgroup n) x)) = QuotientGroup.mk'
(N.filtrationPreimageClassInQuotient UG UH targetLevel n) (QuotientGroup.mk'
(UH.principalUnitSubgroup n) x)`.
-/
@[simp] theorem quotientModuloFiltrationPreimageClassEquivRange_symm_rangeRestrict_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    (N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n).symm
        ((quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).rangeRestrict
          (QuotientGroup.mk' (UH.principalUnitSubgroup n) x)) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) := by
  rw [N.quotientModuloFiltrationPreimageClassEquivRange_symm_rangeRestrict
    UG UH targetLevel hN n]

/-- First-isomorphism form of a surjective filtration quotient norm map. -/
noncomputable def quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)) :
    (H ⧸ UH.principalUnitSubgroup n) ⧸
        N.filtrationPreimageClassInQuotient UG UH targetLevel n ≃*
      G ⧸ UG.principalUnitSubgroup (targetLevel n) :=
  (QuotientGroup.quotientMulEquivOfEq
      (N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
        UG UH targetLevel hN n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (φ := quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) hSurj)

/--
Establishes the identity `N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective UG UH
targetLevel hN n hSurj (QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel
n) q) = quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q`.
-/
@[simp] theorem quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n))
    (q : H ⧸ UH.principalUnitSubgroup n) :
    N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q := by
  change QuotientGroup.kerLift
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)
      ((QuotientGroup.quotientMulEquivOfEq
        (N.quotientMapOfMapsFiltrationLevels_ker_eq_filtrationPreimageClass
          UG UH targetLevel hN n).symm) (QuotientGroup.mk q)) =
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) q

/--
Establishes the identity `N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective UG UH
targetLevel hN n hSurj (QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel
n) (QuotientGroup.mk' (UH.principalUnitSubgroup n) x)) = QuotientGroup.mk'
(UG.principalUnitSubgroup (targetLevel n)) (N.toHom x)`.
-/
@[simp] theorem quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_mk_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)) (x : H) :
    N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
          (QuotientGroup.mk' (UH.principalUnitSubgroup n) x)) =
      QuotientGroup.mk' (UG.principalUnitSubgroup (targetLevel n))
        (N.toHom x) := by
  rw [N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_mk
    UG UH targetLevel hN n hSurj,
    N.quotientMapOfMapsFiltrationLevels_apply_mk' UG UH targetLevel hN n x]

/-- Under quotient-level surjectivity, the target-valued first-isomorphism
equivalence is the range-valued equivalence followed by the range inclusion. -/
theorem coe_quotientModuloFiltrationPreimageClassEquivRange_eq_targetOfSurjective
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n))
    (z : (H ⧸ UH.principalUnitSubgroup n) ⧸
        N.filtrationPreimageClassInQuotient UG UH targetLevel n) :
    ((N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n z :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range) :
        G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
      N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj z := by
  refine QuotientGroup.induction_on z ?_
  intro q
  change
    ((N.quotientModuloFiltrationPreimageClassEquivRange
        UG UH targetLevel hN n
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range) :
        G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
      N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q)
  rw [N.coe_quotientModuloFiltrationPreimageClassEquivRange_mk
    UG UH targetLevel hN n q,
    N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_mk
      UG UH targetLevel hN n hSurj q]

/--
Establishes the identity `(N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective UG UH
targetLevel hN n hSurj).symm (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q) =
QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q`.
-/
@[simp] theorem quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_symm_map
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n))
    (q : H ⧸ UH.principalUnitSubgroup n) :
    (N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj).symm
        (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q := by
  apply (N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
    UG UH targetLevel hN n hSurj).injective
  calc
    N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj
        ((N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
          UG UH targetLevel hN n hSurj).symm
          (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q)) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n q := by
        exact
          (N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
            UG UH targetLevel hN n hSurj).apply_symm_apply _
    _ =
      N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj
        (QuotientGroup.mk'
          (N.filtrationPreimageClassInQuotient UG UH targetLevel n) q) := by
        rw [N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_mk
          UG UH targetLevel hN n hSurj q]

/--
Establishes the identity `(N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective UG UH
targetLevel hN n hSurj).symm (QuotientGroup.mk' (UG.principalUnitSubgroup (targetLevel n))
(N.toHom x)) = QuotientGroup.mk' (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
(QuotientGroup.mk' (UH.principalUnitSubgroup n) x)`.
-/
@[simp] theorem quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_symm_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)) (x : H) :
    (N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective
        UG UH targetLevel hN n hSurj).symm
        (QuotientGroup.mk' (UG.principalUnitSubgroup (targetLevel n))
          (N.toHom x)) =
      QuotientGroup.mk'
        (N.filtrationPreimageClassInQuotient UG UH targetLevel n)
        (QuotientGroup.mk' (UH.principalUnitSubgroup n) x) := by
  rw [← N.quotientMapOfMapsFiltrationLevels_apply_mk'
    UG UH targetLevel hN n x,
    N.quotientModuloFiltrationPreimageClassEquivTargetOfSurjective_symm_map
      UG UH targetLevel hN n hSurj]

/-- Kernel criterion for the quotient map induced by filtration-compatible
norms. -/
theorem quotientMapOfMapsFiltrationLevels_mk_eq_one_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x : H) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk x) = 1 ↔
      N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [quotientMapOfMapsFiltrationLevels_apply_mk]
  simp

/-- Equality criterion for the quotient map induced by filtration-compatible
norms. -/
theorem quotientMapOfMapsFiltrationLevels_mk_eq_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x y : H) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk x) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk y) ↔
      N.toHom (x / y) ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [quotientMapOfMapsFiltrationLevels_apply_mk,
    quotientMapOfMapsFiltrationLevels_apply_mk]
  simpa [N.toHom.map_div] using
    (QuotientGroup.eq_iff_div_mem
      (N := UG.principalUnitSubgroup (targetLevel n))
      (x := N.toHom x) (y := N.toHom y))

/-- Left-quotient equality criterion for the quotient map induced by
filtration-compatible norms. -/
theorem quotientMapOfMapsFiltrationLevels_mk_eq_iff_inv_mul
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] (x y : H) :
    quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk x) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        (QuotientGroup.mk y) ↔
      N.toHom (y⁻¹ * x) ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [quotientMapOfMapsFiltrationLevels_mk_eq_iff N UG UH targetLevel hN n x y,
    N.toHom.map_div,
    UG.principalUnitSubgroup_div_mem_iff_inv_mul_mem (targetLevel n)
      (N.toHom x) (N.toHom y)]
  simp [N.toHom.map_mul, N.toHom.map_inv]

/-- Quotient-level surjectivity is equivalent to lifting every target element
up to the target filtration subgroup. -/
theorem quotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) ↔
      ∀ g : G, ∃ x : H,
        N.toHom x / g ∈ UG.principalUnitSubgroup (targetLevel n) := by
  constructor
  · intro hsurj g
    rcases hsurj (QuotientGroup.mk g) with ⟨q, hq⟩
    revert hq
    refine QuotientGroup.induction_on q ?_
    intro x hq
    rw [quotientMapOfMapsFiltrationLevels_apply_mk] at hq
    exact ⟨x,
      (QuotientGroup.eq_iff_div_mem
        (N := UG.principalUnitSubgroup (targetLevel n))
        (x := N.toHom x) (y := g)).1 hq⟩
  · intro h gq
    refine QuotientGroup.induction_on gq ?_
    intro g
    rcases h g with ⟨x, hx⟩
    refine ⟨QuotientGroup.mk x, ?_⟩
    rw [quotientMapOfMapsFiltrationLevels_apply_mk]
    exact
      (QuotientGroup.eq_iff_div_mem
        (N := UG.principalUnitSubgroup (targetLevel n))
        (x := N.toHom x) (y := g)).2 hx

/-- A practical quotient-surjectivity criterion: it is enough to lift every
target element modulo the target filtration subgroup. -/
theorem quotientMapOfMapsFiltrationLevels_surjective_of_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ g : G, ∃ x : H,
      N.toHom x / g ∈ UG.principalUnitSubgroup (targetLevel n)) :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) :=
  (N.quotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    UG UH targetLevel hN n).2 hLift

/-- Quotient-map range is top exactly when every target element is a norm
modulo the target filtration subgroup. -/
theorem quotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range = ⊤ ↔
      ∀ g : G, ∃ x : H,
        N.toHom x / g ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [MonoidHom.range_eq_top,
    N.quotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
      UG UH targetLevel hN n]

/-- Left-quotient form of quotient-level surjectivity. -/
theorem quotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) ↔
      ∀ g : G, ∃ x : H,
        g⁻¹ * N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.quotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    UG UH targetLevel hN n]
  constructor
  · intro h g
    rcases h g with ⟨x, hx⟩
    exact ⟨x,
      (UG.principalUnitSubgroup_div_mem_iff_inv_mul_mem (targetLevel n)
        (N.toHom x) g).1 hx⟩
  · intro h g
    rcases h g with ⟨x, hx⟩
    exact ⟨x,
      (UG.principalUnitSubgroup_inv_mul_mem_iff_div_mem (targetLevel n)
        (N.toHom x) g).1 hx⟩

/-- A practical left-quotient criterion for quotient-level surjectivity. -/
theorem quotientMapOfMapsFiltrationLevels_surjective_of_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ g : G, ∃ x : H,
      g⁻¹ * N.toHom x ∈ UG.principalUnitSubgroup (targetLevel n)) :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) :=
  (N.quotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    UG UH targetLevel hN n).2 hLift

/-- Coarsening the target filtration level commutes with the induced quotient
norm map. -/
theorem quotientMapOfMapsFiltrationLevels_comp_targetLevelChange
    {targetLevel' : ℕ → ℕ}
    (hN : MapsFiltrationLevels N UG UH targetLevel)
    (hle : ∀ n, targetLevel' n ≤ targetLevel n) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel' n)).Normal] :
    (UG.quotient_principalUnitSubgroup_mapOfLe (hle n)).comp
        (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel'
        (N.mapsFiltrationLevels_of_le UG UH targetLevel hN hle) n := by
  apply MonoidHom.ext
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  simp [quotientMapOfMapsFiltrationLevels_apply_mk]

/-- The quotient norm maps are natural in the source and target filtration
levels. -/
theorem quotientMapOfMapsFiltrationLevels_sourceLevelChange
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UH.principalUnitSubgroup m).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel m)).Normal] :
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN m).comp
        (UH.quotient_principalUnitSubgroup_mapOfLe hmn) =
      (UG.quotient_principalUnitSubgroup_mapOfLe htarget).comp
        (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) := by
  apply MonoidHom.ext
  intro q
  refine QuotientGroup.induction_on q ?_
  intro x
  simp [quotientMapOfMapsFiltrationLevels_apply_mk]

/-- Surjectivity of a quotient norm map descends when the target filtration
level is coarsened. -/
theorem quotientMapOfMapsFiltrationLevels_surjective_of_targetLevelChange
    {targetLevel' : ℕ → ℕ}
    (hN : MapsFiltrationLevels N UG UH targetLevel)
    (hle : ∀ n, targetLevel' n ≤ targetLevel n) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel' n)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)) :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel'
        (N.mapsFiltrationLevels_of_le UG UH targetLevel hN hle) n) := by
  intro z
  rcases UG.quotient_principalUnitSubgroup_mapOfLe_surjective (hle n) z with
    ⟨y, hy⟩
  rcases hSurj y with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [← N.quotientMapOfMapsFiltrationLevels_comp_targetLevelChange
    UG UH targetLevel hN hle n]
  simp [MonoidHom.comp_apply, hx, hy]

/-- Range-top form of
`quotientMapOfMapsFiltrationLevels_surjective_of_targetLevelChange`. -/
theorem quotientMapOfMapsFiltrationLevels_range_eq_top_of_targetLevelChange
    {targetLevel' : ℕ → ℕ}
    (hN : MapsFiltrationLevels N UG UH targetLevel)
    (hle : ∀ n, targetLevel' n ≤ targetLevel n) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel' n)).Normal]
    (hRange :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range =
        ⊤) :
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel'
      (N.mapsFiltrationLevels_of_le UG UH targetLevel hN hle) n).range =
        ⊤ := by
  rw [MonoidHom.range_eq_top] at hRange ⊢
  exact N.quotientMapOfMapsFiltrationLevels_surjective_of_targetLevelChange
    UG UH targetLevel hN hle n hRange

/-- Surjectivity of quotient norm maps descends along compatible source and
target filtration level changes. -/
theorem quotientMapOfMapsFiltrationLevels_surjective_of_sourceLevelChange
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UH.principalUnitSubgroup m).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel m)).Normal]
    (hSurj : Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n)) :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN m) := by
  intro z
  rcases UG.quotient_principalUnitSubgroup_mapOfLe_surjective htarget z with
    ⟨y, hy⟩
  rcases hSurj y with ⟨x, hx⟩
  refine ⟨UH.quotient_principalUnitSubgroup_mapOfLe hmn x, ?_⟩
  change
    ((quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN m).comp
        (UH.quotient_principalUnitSubgroup_mapOfLe hmn)) x = z
  rw [N.quotientMapOfMapsFiltrationLevels_sourceLevelChange
    UG UH targetLevel hN hmn htarget]
  simp [MonoidHom.comp_apply, hx, hy]

/-- A filtration-compatible norm induces maps on principal-unit subquotients:
`U_H^m/U_H^n → U_G^(targetLevel m)/U_G^(targetLevel n)`. -/
def principalUnitSubquotientMapOfMapsFiltrationLevels
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (_hmn : m ≤ n) (_htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    UH.principalUnitSubquotient m n →*
      UG.principalUnitSubquotient (targetLevel m) (targetLevel n) :=
  UH.principalUnitSubquotientLift m n
    ((UG.principalUnitSubquotientMk (targetLevel m) (targetLevel n)).comp
      (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m))
    (by
      intro x hx
      change UG.principalUnitSubquotientMk (targetLevel m) (targetLevel n)
          (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x) = 1
      rw [UG.principalUnitSubquotient_mk_eq_one_iff]
      exact hN n hx)

/--
The defining evaluation formula for `principalUnitSubquotientMapOfMapsFiltrationLevels` is
`N.principalUnitSubquotientMapOfMapsFiltrationLevels UG UH targetLevel hN hmn htarget
(UH.principalUnitSubquotientMk m n x) = UG.principalUnitSubquotientMk (targetLevel m) (targetLevel
n) (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x)`.
-/
@[simp] theorem principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (x : UH.principalUnitSubgroup m) :
    N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n x) =
      UG.principalUnitSubquotientMk (targetLevel m) (targetLevel n)
        (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x) :=
  rfl

/-- The subquotient norm map agrees with the ambient quotient norm map under
the canonical embeddings of subquotients as classes in ambient quotients. -/
@[simp] theorem coe_principalUnitSubquotientEquivClassInQuotient_map
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (z : UH.principalUnitSubquotient m n) :
    ((UG.principalUnitSubquotientEquivClassInQuotientOfLe htarget
        (N.principalUnitSubquotientMapOfMapsFiltrationLevels
          UG UH targetLevel hN hmn htarget z) :
      UG.principalUnitSubgroupClassInQuotient (targetLevel m)
        (targetLevel n)) :
      G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
      quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
        ((UH.principalUnitSubquotientEquivClassInQuotientOfLe hmn z :
          UH.principalUnitSubgroupClassInQuotient m n) :
          H ⧸ UH.principalUnitSubgroup n) := by
  refine
    AntitoneSubgroupFiltration.principalUnitSubquotient.inductionOn
      UH m n
        (motive := fun z' ↦
          ((UG.principalUnitSubquotientEquivClassInQuotientOfLe htarget
              (N.principalUnitSubquotientMapOfMapsFiltrationLevels
                UG UH targetLevel hN hmn htarget z') :
            UG.principalUnitSubgroupClassInQuotient (targetLevel m)
              (targetLevel n)) :
            G ⧸ UG.principalUnitSubgroup (targetLevel n)) =
          quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n
            ((UH.principalUnitSubquotientEquivClassInQuotientOfLe hmn z' :
              UH.principalUnitSubgroupClassInQuotient m n) :
              H ⧸ UH.principalUnitSubgroup n)) z ?_
  intro x
  simp

/-- The graded-piece form of
`principalUnitSubquotientMapOfMapsFiltrationLevels`. -/
def principalUnitGradedPieceMapOfMapsFiltrationLevels
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal] :
    UH.principalUnitGradedPiece n →*
      UG.principalUnitSubquotient (targetLevel n) (targetLevel (n + 1)) :=
  (N.principalUnitSubquotientMapOfMapsFiltrationLevels
    UG UH targetLevel hN (Nat.le_succ n) htarget).comp
      (UH.principalUnitGradedPieceEquivSubquotient n).toMonoidHom

/--
The defining evaluation formula for `principalUnitGradedPieceMapOfMapsFiltrationLevels` is
`N.principalUnitGradedPieceMapOfMapsFiltrationLevels UG UH targetLevel hN n htarget
(UH.principalUnitGradedPieceMk n x) = UG.principalUnitSubquotientMk (targetLevel n) (targetLevel
(n + 1)) (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n x)`.
-/
@[simp] theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_apply_mk
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal]
    (x : UH.principalUnitSubgroup n) :
    N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n x) =
      UG.principalUnitSubquotientMk (targetLevel n) (targetLevel (n + 1))
        (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN n x) :=
  rfl

/-- Kernel criterion on representatives for the principal-unit subquotient
map induced by a filtration-compatible norm. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_one_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (x : UH.principalUnitSubgroup m) :
    N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n x) = 1 ↔
      N.toHom (x : H) ∈ UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
    UG UH targetLevel hN hmn htarget x]
  simpa [mapLevelOfMapsFiltrationLevels_apply] using
    UG.principalUnitSubquotient_mk_eq_one_iff
      (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x)

/-- Equality criterion on representatives for the principal-unit subquotient
map induced by a filtration-compatible norm, in right-quotient form. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_iff_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (x y : UH.principalUnitSubgroup m) :
    N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n x) =
      N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n y) ↔
      N.toHom ((x / y : UH.principalUnitSubgroup m) : H) ∈
        UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
      UG UH targetLevel hN hmn htarget x,
    N.principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
      UG UH targetLevel hN hmn htarget y]
  simpa [mapLevelOfMapsFiltrationLevels_apply, N.toHom.map_div] using
    UG.principalUnitSubquotient_mk_eq_iff_div_mem
      (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x)
      (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m y)

/-- Equality criterion on representatives for the principal-unit subquotient
map induced by a filtration-compatible norm, in left-quotient form. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_iff_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (x y : UH.principalUnitSubgroup m) :
    N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n x) =
      N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget
        (UH.principalUnitSubquotientMk m n y) ↔
      N.toHom ((y⁻¹ * x : UH.principalUnitSubgroup m) : H) ∈
        UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_iff_div_mem
      UG UH targetLevel hN hmn htarget x y]
  simpa [N.toHom.map_div, N.toHom.map_mul, N.toHom.map_inv] using
    UG.principalUnitSubgroup_div_mem_iff_inv_mul_mem (targetLevel n)
      (N.toHom (x : H)) (N.toHom (y : H))

/-- Surjectivity of the principal-unit subquotient norm map is equivalent to
lifting every target representative modulo the next target level. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Surjective
        (N.principalUnitSubquotientMapOfMapsFiltrationLevels
          UG UH targetLevel hN hmn htarget) ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel m),
        ∃ x : UH.principalUnitSubgroup m,
          N.toHom (x : H) / (y : G) ∈
            UG.principalUnitSubgroup (targetLevel n) := by
  constructor
  · intro hsurj y
    rcases hsurj
        (UG.principalUnitSubquotientMk (targetLevel m) (targetLevel n) y) with
      ⟨z, hz⟩
    revert hz
    refine
      AntitoneSubgroupFiltration.principalUnitSubquotient.inductionOn
        UH m n
          (motive := fun z' ↦
            N.principalUnitSubquotientMapOfMapsFiltrationLevels
                UG UH targetLevel hN hmn htarget z' =
              UG.principalUnitSubquotientMk
                (targetLevel m) (targetLevel n) y →
            ∃ x : UH.principalUnitSubgroup m,
              N.toHom (x : H) / (y : G) ∈
                UG.principalUnitSubgroup (targetLevel n)) z ?_
    intro x hx
    rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
      UG UH targetLevel hN hmn htarget x] at hx
    exact ⟨x, by
      simpa [mapLevelOfMapsFiltrationLevels_apply] using
        (UG.principalUnitSubquotient_mk_eq_iff_div_mem
          (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x) y).1 hx⟩
  · intro h q
    refine
      AntitoneSubgroupFiltration.principalUnitSubquotient.inductionOn
        UG (targetLevel m) (targetLevel n)
          (motive := fun q' ↦
            ∃ a,
              N.principalUnitSubquotientMapOfMapsFiltrationLevels
                UG UH targetLevel hN hmn htarget a = q') q ?_
    intro y
    rcases h y with ⟨x, hx⟩
    refine ⟨UH.principalUnitSubquotientMk m n x, ?_⟩
    rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_apply_mk
      UG UH targetLevel hN hmn htarget x]
    exact
      (UG.principalUnitSubquotient_mk_eq_iff_div_mem
        (mapLevelOfMapsFiltrationLevels N UG UH targetLevel hN m x) y).2
        (by simpa [mapLevelOfMapsFiltrationLevels_apply] using hx)

/-- A practical surjectivity criterion for principal-unit subquotient norm
maps. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_of_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ y : UG.principalUnitSubgroup (targetLevel m),
      ∃ x : UH.principalUnitSubgroup m,
        N.toHom (x : H) / (y : G) ∈
          UG.principalUnitSubgroup (targetLevel n)) :
    Function.Surjective
      (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget) :=
  (N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    UG UH targetLevel hN hmn htarget).2 hLift

/-- Range-top form of the principal-unit subquotient norm map surjectivity
criterion. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget).range = ⊤ ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel m),
        ∃ x : UH.principalUnitSubgroup m,
          N.toHom (x : H) / (y : G) ∈
            UG.principalUnitSubgroup (targetLevel n) := by
  rw [MonoidHom.range_eq_top,
    N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
      UG UH targetLevel hN hmn htarget]

/-- Range-top form of
`principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_of_exists_div_mem`. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_of_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ y : UG.principalUnitSubgroup (targetLevel m),
      ∃ x : UH.principalUnitSubgroup m,
        N.toHom (x : H) / (y : G) ∈
          UG.principalUnitSubgroup (targetLevel n)) :
    (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget).range = ⊤ :=
  (N.principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_div_mem
    UG UH targetLevel hN hmn htarget).2 hLift

/-- Left-quotient form of principal-unit subquotient norm map surjectivity. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Surjective
        (N.principalUnitSubquotientMapOfMapsFiltrationLevels
          UG UH targetLevel hN hmn htarget) ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel m),
        ∃ x : UH.principalUnitSubgroup m,
          (y : G)⁻¹ * N.toHom (x : H) ∈
            UG.principalUnitSubgroup (targetLevel n) := by
  rw [N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    UG UH targetLevel hN hmn htarget]
  constructor
  · intro h y
    rcases h y with ⟨x, hx⟩
    exact ⟨x,
      (UG.principalUnitSubgroup_div_mem_iff_inv_mul_mem (targetLevel n)
        (N.toHom (x : H)) (y : G)).1 hx⟩
  · intro h y
    rcases h y with ⟨x, hx⟩
    exact ⟨x,
      (UG.principalUnitSubgroup_inv_mul_mem_iff_div_mem (targetLevel n)
        (N.toHom (x : H)) (y : G)).1 hx⟩

/-- A practical left-quotient surjectivity criterion for principal-unit
subquotient norm maps. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_of_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ y : UG.principalUnitSubgroup (targetLevel m),
      ∃ x : UH.principalUnitSubgroup m,
        (y : G)⁻¹ * N.toHom (x : H) ∈
          UG.principalUnitSubgroup (targetLevel n)) :
    Function.Surjective
      (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget) :=
  (N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    UG UH targetLevel hN hmn htarget).2 hLift

/-- Range-top left-quotient criterion for principal-unit subquotient norm maps. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal] :
    (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget).range = ⊤ ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel m),
        ∃ x : UH.principalUnitSubgroup m,
          (y : G)⁻¹ * N.toHom (x : H) ∈
            UG.principalUnitSubgroup (targetLevel n) := by
  rw [MonoidHom.range_eq_top,
    N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
      UG UH targetLevel hN hmn htarget]

/-- Range-top form of
`principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_of_exists_inv_mul_mem`. -/
theorem principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_of_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ y : UG.principalUnitSubgroup (targetLevel m),
      ∃ x : UH.principalUnitSubgroup m,
        (y : G)⁻¹ * N.toHom (x : H) ∈
          UG.principalUnitSubgroup (targetLevel n)) :
    (N.principalUnitSubquotientMapOfMapsFiltrationLevels
        UG UH targetLevel hN hmn htarget).range = ⊤ :=
  (N.principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_inv_mul_mem
    UG UH targetLevel hN hmn htarget).2 hLift

/-- Kernel criterion on representatives for the graded-piece norm map. -/
theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_mk_eq_one_iff
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal]
    (x : UH.principalUnitSubgroup n) :
    N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n x) = 1 ↔
      N.toHom (x : H) ∈ UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_one_iff
    UG UH targetLevel hN (Nat.le_succ n) htarget x

/-- Right-quotient equality criterion on representatives for the graded-piece
norm map. -/
theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_mk_eq_iff_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal]
    (x y : UH.principalUnitSubgroup n) :
    N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n x) =
      N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n y) ↔
      N.toHom ((x / y : UH.principalUnitSubgroup n) : H) ∈
        UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_iff_div_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget x y

/-- Left-quotient equality criterion on representatives for the graded-piece
norm map. -/
theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_mk_eq_iff_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal]
    (x y : UH.principalUnitSubgroup n) :
    N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n x) =
      N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget
        (UH.principalUnitGradedPieceMk n y) ↔
      N.toHom ((y⁻¹ * x : UH.principalUnitSubgroup n) : H) ∈
        UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_mk_eq_iff_inv_mul_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget x y

/-- Right-quotient surjectivity criterion for the graded-piece norm map. -/
theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal] :
    Function.Surjective
        (N.principalUnitGradedPieceMapOfMapsFiltrationLevels
          UG UH targetLevel hN n htarget) ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel n),
        ∃ x : UH.principalUnitSubgroup n,
          N.toHom (x : H) / (y : G) ∈
            UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_div_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget

/-- Left-quotient surjectivity criterion for the graded-piece norm map. -/
theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal] :
    Function.Surjective
        (N.principalUnitGradedPieceMapOfMapsFiltrationLevels
          UG UH targetLevel hN n htarget) ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel n),
        ∃ x : UH.principalUnitSubgroup n,
          (y : G)⁻¹ * N.toHom (x : H) ∈
            UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_surjective_iff_exists_inv_mul_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget

/-- Range-top right-quotient criterion for the graded-piece norm map. -/
theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_range_eq_top_iff_exists_div_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal] :
    (N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget).range = ⊤ ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel n),
        ∃ x : UH.principalUnitSubgroup n,
          N.toHom (x : H) / (y : G) ∈
            UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_div_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget

/-- Range-top left-quotient criterion for the graded-piece norm map. -/
theorem principalUnitGradedPieceMapOfMapsFiltrationLevels_range_eq_top_iff_exists_inv_mul_mem
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    (htarget : targetLevel n ≤ targetLevel (n + 1))
    [(UH.principalUnitSubgroup (n + 1)).Normal]
    [(UG.principalUnitSubgroup (targetLevel (n + 1))).Normal] :
    (N.principalUnitGradedPieceMapOfMapsFiltrationLevels
        UG UH targetLevel hN n htarget).range = ⊤ ↔
      ∀ y : UG.principalUnitSubgroup (targetLevel n),
        ∃ x : UH.principalUnitSubgroup n,
          (y : G)⁻¹ * N.toHom (x : H) ∈
            UG.principalUnitSubgroup (targetLevel (n + 1)) :=
  N.principalUnitSubquotientMapOfMapsFiltrationLevels_range_eq_top_iff_exists_inv_mul_mem
    UG UH targetLevel hN (Nat.le_succ n) htarget

/-- Range-top form of
`quotientMapOfMapsFiltrationLevels_surjective_of_sourceLevelChange`. -/
theorem quotientMapOfMapsFiltrationLevels_range_eq_top_of_sourceLevelChange
    (hN : MapsFiltrationLevels N UG UH targetLevel) {m n : ℕ}
    (hmn : m ≤ n) (htarget : targetLevel m ≤ targetLevel n)
    [(UH.principalUnitSubgroup n).Normal]
    [(UH.principalUnitSubgroup m).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    [(UG.principalUnitSubgroup (targetLevel m)).Normal]
    (hRange :
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n).range =
        ⊤) :
    (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN m).range =
        ⊤ := by
  rw [MonoidHom.range_eq_top] at hRange ⊢
  exact N.quotientMapOfMapsFiltrationLevels_surjective_of_sourceLevelChange
    UG UH targetLevel hN hmn htarget hRange

/-- A surjective valued norm induces a surjective map on the quotients by any
compatible filtration level. -/
theorem quotientMapOfMapsFiltrationLevels_surjective_of_surjective
    (hN : MapsFiltrationLevels N UG UH targetLevel) (n : ℕ)
    [(UH.principalUnitSubgroup n).Normal]
    [(UG.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective N.toHom) :
    Function.Surjective
      (quotientMapOfMapsFiltrationLevels N UG UH targetLevel hN n) := by
  intro y
  refine QuotientGroup.induction_on y ?_
  intro g
  rcases hSurj g with ⟨x, rfl⟩
  exact ⟨QuotientGroup.mk x,
    QuotientGroup.map_mk (UH.principalUnitSubgroup n)
      (UG.principalUnitSubgroup (targetLevel n)) N.toHom (fun _ hx => hN n hx) x⟩

end ValuedNorm
end DiscreteValuationField

end

end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.ValueGroup
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace LocalFieldTheory

/-!
# Integer value-group images

This file contains the integer value-group subgroup-image lemmas used by the norm and ramification-image arguments.  The results are purely about
integer-valued multiplicative valuations and integer lcm divisibility.
-/

noncomputable section

namespace DiscreteValuationField

/-- Membership in both integer-multiple value subgroups is the same as
membership in the subgroup cut out by the lcm. -/
theorem int_lcm_dvd_iff_dvd_and_dvd (d e n : ℤ) :
    ((d.lcm e : ℕ) : ℤ) ∣ n ↔ d ∣ n ∧ e ∣ n := by
  have h :=
    (Int.modEq_and_modEq_iff_modEq_lcm
      (a := n) (b := 0) (m := d) (n := e))
  simpa [Int.modEq_iff_dvd] using h.symm

/-- Introduction form for integer lcm divisibility. -/
theorem int_lcm_dvd_of_dvd_of_dvd {d e n : ℤ}
    (hd : d ∣ n) (he : e ∣ n) :
    ((d.lcm e : ℕ) : ℤ) ∣ n :=
  (int_lcm_dvd_iff_dvd_and_dvd d e n).2 ⟨hd, he⟩

/-- The integer-multiple subgroup for `lcm d e` is the intersection of the two
integer-multiple subgroups for `d` and `e`. -/
theorem integerMultipleSubgroup_lcm_eq_inf (d e : ℤ) :
    integerMultipleSubgroup ((d.lcm e : ℕ) : ℤ) =
      integerMultipleSubgroup d ⊓ integerMultipleSubgroup e := by
  ext n
  change n ∈ integerMultipleSubgroup ((d.lcm e : ℕ) : ℤ) ↔
    n ∈ integerMultipleSubgroup d ∧ n ∈ integerMultipleSubgroup e
  rw [mem_integerMultipleSubgroup_iff,
    mem_integerMultipleSubgroup_iff,
    mem_integerMultipleSubgroup_iff]
  exact int_lcm_dvd_iff_dvd_and_dvd d e (Multiplicative.toAdd n)

/-- Inclusion between integer-multiple value subgroups is exactly divisibility
of the corresponding integer steps, with the order reversed. -/
theorem integerMultipleSubgroup_le_iff_dvd (a b : ℤ) :
    integerMultipleSubgroup b ≤ integerMultipleSubgroup a ↔ a ∣ b := by
  constructor
  · intro h
    have hb : Multiplicative.ofAdd b ∈ integerMultipleSubgroup b := by
      rw [ofAdd_mem_integerMultipleSubgroup_iff]
    simpa using h hb
  · intro h
    exact integerMultipleSubgroup_le_of_dvd h

/-- Extract lcm divisibility from two integer-multiple subgroup inclusions. -/
theorem int_lcm_dvd_of_integerMultipleSubgroup_le_of_le
    {n d e : ℤ}
    (hd : integerMultipleSubgroup n ≤ integerMultipleSubgroup d)
    (he : integerMultipleSubgroup n ≤ integerMultipleSubgroup e) :
    ((d.lcm e : ℕ) : ℤ) ∣ n := by
  have hle : integerMultipleSubgroup n ≤
      integerMultipleSubgroup d ⊓ integerMultipleSubgroup e :=
    le_inf hd he
  rw [← integerMultipleSubgroup_lcm_eq_inf d e] at hle
  exact (integerMultipleSubgroup_le_iff_dvd ((d.lcm e : ℕ) : ℤ) n).1 hle

namespace MultiplicativeIntegerValuation

variable {G : Type _} [Group G]

/-- The subgroup of valuation values attained by elements of a subgroup of the
valued group. -/
def subgroupValueSubgroup
    (V : MultiplicativeIntegerValuation G) (S : Subgroup G) :
    Subgroup (Multiplicative ℤ) where
  carrier := {n | ∃ x : G, x ∈ S ∧ V.valuationHom x = n}
  one_mem' := ⟨1, S.one_mem, V.valuationHom.map_one⟩
  mul_mem' := by
    rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, S.mul_mem hx hy, V.valuationHom.map_mul x y⟩
  inv_mem' := by
    rintro a ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, S.inv_mem hx, V.valuationHom.map_inv x⟩

/--
Characterizes `n ∈ V.subgroupValueSubgroup S` by the equivalent condition `∃ x : G, x ∈ S ∧
V.valuationHom x = n`.
-/
@[simp] theorem mem_subgroupValueSubgroup_iff
    (V : MultiplicativeIntegerValuation G) (S : Subgroup G)
    (n : Multiplicative ℤ) :
    n ∈ V.subgroupValueSubgroup S ↔
      ∃ x : G, x ∈ S ∧ V.valuationHom x = n :=
  Iff.rfl

/-- Membership of `Multiplicative.ofAdd n` in a subgroup value image is exactly
the existence of an element of that subgroup whose valuation is `n`. -/
theorem ofAdd_mem_subgroupValueSubgroup_iff
    (V : MultiplicativeIntegerValuation G) (S : Subgroup G) (n : ℤ) :
    Multiplicative.ofAdd n ∈ V.subgroupValueSubgroup S ↔
      ∃ x : G, x ∈ S ∧ V.val x = n := by
  rw [V.mem_subgroupValueSubgroup_iff S (Multiplicative.ofAdd n)]
  constructor
  · rintro ⟨x, hxS, hx⟩
    rw [V.valuationHom_apply] at hx
    exact ⟨x, hxS, Multiplicative.ofAdd.injective hx⟩
  · rintro ⟨x, hxS, hx⟩
    exact ⟨x, hxS, by rw [V.valuationHom_apply, hx]⟩

/-- Subgroup inclusion induces inclusion on the corresponding value images. -/
theorem subgroupValueSubgroup_mono
    (V : MultiplicativeIntegerValuation G) {S T : Subgroup G}
    (hST : S ≤ T) :
    V.subgroupValueSubgroup S ≤ V.subgroupValueSubgroup T := by
  intro n hn
  rw [V.mem_subgroupValueSubgroup_iff S n] at hn
  rw [V.mem_subgroupValueSubgroup_iff T n]
  rcases hn with ⟨x, hxS, hxn⟩
  exact ⟨x, hST hxS, hxn⟩

/-- A subgroup value image lies in an integer-multiple subgroup exactly when
every element of the source subgroup has valuation divisible by that integer. -/
theorem subgroupValueSubgroup_le_integerMultipleSubgroup_iff
    (V : MultiplicativeIntegerValuation G) (S : Subgroup G) (d : ℤ) :
    V.subgroupValueSubgroup S ≤ integerMultipleSubgroup d ↔
      ∀ x : G, x ∈ S → d ∣ V.val x := by
  constructor
  · intro h x hx
    have hxvalue : V.valuationHom x ∈ V.subgroupValueSubgroup S := by
      rw [V.mem_subgroupValueSubgroup_iff]
      exact ⟨x, hx, rfl⟩
    have hxmultiple := h hxvalue
    rw [mem_integerMultipleSubgroup_iff] at hxmultiple
    simpa [_root_.LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.valuationHom]
      using hxmultiple
  · intro h n hn
    rw [V.mem_subgroupValueSubgroup_iff S n] at hn
    rcases hn with ⟨x, hx, rfl⟩
    rw [mem_integerMultipleSubgroup_iff]
    simpa [_root_.LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.valuationHom]
      using h x hx

/-- A lower value-step inclusion for a larger subgroup value image restricts to
any smaller subgroup value image. -/
theorem subgroupValueSubgroup_le_integerMultipleSubgroup_of_le
    (V : MultiplicativeIntegerValuation G) {S T : Subgroup G} {d : ℤ}
    (hST : S ≤ T)
    (hT : V.subgroupValueSubgroup T ≤ integerMultipleSubgroup d) :
    V.subgroupValueSubgroup S ≤ integerMultipleSubgroup d :=
  le_trans (V.subgroupValueSubgroup_mono hST) hT

/-- If a subgroup contains an element of valuation `n`, then the
integer-multiple subgroup generated by `n` lies in the subgroup's value image. -/
theorem integerMultipleSubgroup_le_subgroupValueSubgroup_of_exists_mem_val
    (V : MultiplicativeIntegerValuation G) {S : Subgroup G} {n : ℤ}
    (hn : ∃ x : G, x ∈ S ∧ V.val x = n) :
    integerMultipleSubgroup n ≤ V.subgroupValueSubgroup S := by
  rcases hn with ⟨x, hxS, hxval⟩
  intro m hm
  rw [mem_integerMultipleSubgroup_iff] at hm
  rcases hm with ⟨k, hk⟩
  rw [V.mem_subgroupValueSubgroup_iff]
  refine ⟨x ^ k, S.zpow_mem hxS k, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [V.valuationHom_apply, toAdd_ofAdd, V.val_zpow, hxval]
  exact (mul_comm k n).trans hk.symm

/-- Generator form of the subgroup-image lcm sandwich. -/
theorem int_lcm_dvd_of_exists_mem_val_of_subgroupValueSubgroup_le
    (V : MultiplicativeIntegerValuation G) {S : Subgroup G} {n d e : ℤ}
    (hn : ∃ x : G, x ∈ S ∧ V.val x = n)
    (hd : V.subgroupValueSubgroup S ≤ integerMultipleSubgroup d)
    (he : V.subgroupValueSubgroup S ≤ integerMultipleSubgroup e) :
    ((d.lcm e : ℕ) : ℤ) ∣ n :=
  int_lcm_dvd_of_integerMultipleSubgroup_le_of_le
    (le_trans
      (V.integerMultipleSubgroup_le_subgroupValueSubgroup_of_exists_mem_val hn)
      hd)
    (le_trans
      (V.integerMultipleSubgroup_le_subgroupValueSubgroup_of_exists_mem_val hn)
      he)

/-- Larger common-image form of the lcm sandwich. -/
theorem int_lcm_dvd_of_exists_mem_val_of_le_of_subgroupValueSubgroup_le
    (V : MultiplicativeIntegerValuation G) {S T : Subgroup G} {n d e : ℤ}
    (hn : ∃ x : G, x ∈ S ∧ V.val x = n)
    (hST : S ≤ T)
    (hd : V.subgroupValueSubgroup T ≤ integerMultipleSubgroup d)
    (he : V.subgroupValueSubgroup T ≤ integerMultipleSubgroup e) :
    ((d.lcm e : ℕ) : ℤ) ∣ n :=
  V.int_lcm_dvd_of_exists_mem_val_of_subgroupValueSubgroup_le hn
    (V.subgroupValueSubgroup_le_integerMultipleSubgroup_of_le hST hd)
    (V.subgroupValueSubgroup_le_integerMultipleSubgroup_of_le hST he)

end MultiplicativeIntegerValuation

end DiscreteValuationField

end

end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.AdditiveEquiv
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


/-!
# Additive recoding of multiplicative equivalences

Turns a multiplicative group equivalence into the corresponding equivalence
between the additive recodings of its source and target.
-/

set_option autoImplicit false

namespace LocalFieldTheory

noncomputable section

universe u

/-- Transport a multiplicative equivalence to an additive equivalence. -/
def additiveEquivOfMulEquiv {A B : Type u} [Group A] [Group B] (e : A ≃* B) :
    Additive A ≃+ Additive B where
  toFun := fun a => Additive.ofMul (e (Additive.toMul a))
  invFun := fun b => Additive.ofMul (e.symm (Additive.toMul b))
  left_inv := by
    intro a
    simp
  right_inv := by
    intro b
    simp
  map_add' := by
    intro a b
    ext
    exact e.map_mul _ _

end
end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueUnits
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





/-!
# Residue units

Constructs the quotient of valuation-ring units by first principal units and
identifies it, multiplicatively and additively, with the residue-field units.
-/

set_option autoImplicit false

namespace LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel

/-- The residue-field unit group attached to a valued field. -/
def ResidueUnits (K : Type u) [Field K] [ValuativeRel K] : Type u :=
  𝓀[K]ˣ

/-- The unit group of the residue field is a commutative group. -/
instance residueUnitsCommGroup
    (K : Type u) [Field K] [ValuativeRel K] :
    CommGroup (ResidueUnits K) := by
  change CommGroup 𝓀[K]ˣ
  infer_instance

/-- Explicit comparison with the concrete unit group of the residue field. -/
def residueUnitsConcreteEquiv
    (K : Type u) [Field K] [ValuativeRel K] :
    ResidueUnits K ≃* 𝓀[K]ˣ := by
  change 𝓀[K]ˣ ≃* 𝓀[K]ˣ
  exact MulEquiv.refl _

/-- The concrete residue-unit comparison preserves the underlying residue
unit. -/
@[simp]
theorem residueUnitsConcreteEquiv_apply
    (K : Type u) [Field K] [ValuativeRel K] (u : ResidueUnits K) :
    residueUnitsConcreteEquiv K u = u :=
  rfl

/-- The unit group of the finite residue field is finite. -/
noncomputable instance residueUnitsFinite
    (K : Type u) [Field K] [ValuativeRel K] [Finite 𝓀[K]] :
    Finite (ResidueUnits K) := by
  exact Finite.of_equiv 𝓀[K]ˣ (residueUnitsConcreteEquiv K).symm.toEquiv

/-- Integer units modulo first principal units. -/
@[implicit_reducible]
def IntegerUnitsModPrincipalUnits
    (K : Type u) [Field K] [ValuativeRel K] : Type u :=
  𝒪[K]ˣ ⧸ principalUnits K 1

/-- Valuation-ring units modulo first principal units form a commutative quotient group. -/
@[implicit_reducible]
instance integerUnitsModPrincipalUnitsCommGroup
    (K : Type u) [Field K] [ValuativeRel K] :
    CommGroup (IntegerUnitsModPrincipalUnits K) := by
  change CommGroup (𝒪[K]ˣ ⧸ principalUnits K 1)
  infer_instance

/-- Explicit access to the concrete quotient model. -/
def integerUnitsModPrincipalUnitsConcreteEquiv
    (K : Type u) [Field K] [ValuativeRel K] :
    IntegerUnitsModPrincipalUnits K ≃*
      (𝒪[K]ˣ ⧸ principalUnits K 1) := by
  change (𝒪[K]ˣ ⧸ principalUnits K 1) ≃*
    (𝒪[K]ˣ ⧸ principalUnits K 1)
  exact MulEquiv.refl _

/-- The canonical class of an integer unit modulo first principal units. -/
@[implicit_reducible]
def integerUnitsModPrincipalUnitsMk
    (K : Type u) [Field K] [ValuativeRel K] :
    𝒪[K]ˣ →* IntegerUnitsModPrincipalUnits K := by
  change 𝒪[K]ˣ →* (𝒪[K]ˣ ⧸ principalUnits K 1)
  exact QuotientGroup.mk' (principalUnits K 1)

/-- The concrete quotient equivalence sends a valuation-ring unit to its class modulo first
principal units. -/
@[simp]
theorem integerUnitsModPrincipalUnitsConcreteEquiv_mk
    (K : Type u) [Field K] [ValuativeRel K] (x : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsConcreteEquiv K
        (integerUnitsModPrincipalUnitsMk K x) =
      QuotientGroup.mk x :=
  rfl

/-- Every class modulo first principal units has a valuation-ring unit representative. -/
theorem integerUnitsModPrincipalUnitsMk_surjective
    (K : Type u) [Field K] [ValuativeRel K] :
    Function.Surjective (integerUnitsModPrincipalUnitsMk K) :=
  QuotientGroup.mk'_surjective (principalUnits K 1)

/-- Eliminate a quotient class through the canonical class map. -/
protected theorem IntegerUnitsModPrincipalUnits.inductionOn
    {K : Type u} [Field K] [ValuativeRel K]
    {motive : IntegerUnitsModPrincipalUnits K → Prop}
    (q : IntegerUnitsModPrincipalUnits K)
    (h : ∀ x : 𝒪[K]ˣ, motive (integerUnitsModPrincipalUnitsMk K x)) :
    motive q := by
  change motive (show 𝒪[K]ˣ ⧸ principalUnits K 1 from q)
  refine QuotientGroup.induction_on q ?_
  intro x
  exact h x

/-- Descend a homomorphism that kills the first principal-unit group. -/
def integerUnitsModPrincipalUnitsLift
    {K : Type u} {M : Type*} [Field K] [ValuativeRel K] [Group M]
    (f : 𝒪[K]ˣ →* M) (h : principalUnits K 1 ≤ f.ker) :
    IntegerUnitsModPrincipalUnits K →* M := by
  change (𝒪[K]ˣ ⧸ principalUnits K 1) →* M
  exact QuotientGroup.lift (principalUnits K 1) f h

/-- A map lifted from units modulo first principal units agrees with the original map on
representatives. -/
@[simp]
theorem integerUnitsModPrincipalUnitsLift_mk
    {K : Type u} {M : Type*} [Field K] [ValuativeRel K] [Group M]
    (f : 𝒪[K]ˣ →* M) (h : principalUnits K 1 ≤ f.ker) (x : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsLift f h
        (integerUnitsModPrincipalUnitsMk K x) = f x :=
  rfl

/-- Reduction of valuation-integer units to residue-field units. -/
def integerUnitsToResidueUnits (K : Type u) [Field K] [ValuativeRel K] :
    𝒪[K]ˣ →* ResidueUnits K :=
  Units.map (IsLocalRing.residue 𝒪[K]).toMonoidHom

/-- Reduction of a valuation-ring unit has underlying residue equal to reduction of its underlying
integer. -/
theorem integerUnitsToResidueUnits_apply (K : Type u) [Field K] [ValuativeRel K]
    (x : 𝒪[K]ˣ) :
    ((residueUnitsConcreteEquiv K (integerUnitsToResidueUnits K x) : 𝓀[K]ˣ) :
        𝓀[K]) =
      IsLocalRing.residue 𝒪[K] (x : 𝒪[K]) :=
  rfl

/-- Kernel criterion for reduction on valuation-integer units. -/
theorem mem_ker_integerUnitsToResidueUnits_iff (K : Type u) [Field K] [ValuativeRel K]
    (x : 𝒪[K]ˣ) :
    x ∈ (integerUnitsToResidueUnits K).ker ↔
      IsLocalRing.residue 𝒪[K] (x : 𝒪[K]) = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have h' := congrArg (residueUnitsConcreteEquiv K) h
    have h'' := congrArg Units.val h'
    simpa only [integerUnitsToResidueUnits_apply, map_one, Units.val_one] using h''
  · intro h
    apply (residueUnitsConcreteEquiv K).injective
    apply Units.ext
    simpa only [integerUnitsToResidueUnits_apply, map_one, Units.val_one] using h

/-- The first principal-unit group is the kernel of reduction to residue-field units. -/
theorem principalUnits_one_eq_ker_integerUnitsToResidueUnits
    (K : Type u) [Field K] [ValuativeRel K] :
    principalUnits K 1 = (integerUnitsToResidueUnits K).ker := by
  ext x
  rw [mem_principalUnits_iff, mem_ker_integerUnitsToResidueUnits_iff]
  rw [pow_one]
  rw [← sub_eq_zero]
  rw [← map_one (IsLocalRing.residue 𝒪[K]), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

/-- A valuation-ring unit reduces to one exactly when it is a first principal unit. -/
theorem integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one
    (K : Type u) [Field K] [ValuativeRel K] (x : 𝒪[K]ˣ) :
    integerUnitsToResidueUnits K x = 1 ↔ x ∈ principalUnits K 1 := by
  rw [principalUnits_one_eq_ker_integerUnitsToResidueUnits K, MonoidHom.mem_ker]

/-- Two valuation-ring units have the same residue exactly when their quotient is a first principal
unit. -/
theorem integerUnitsToResidueUnits_eq_iff_div_mem_principalUnits_one
    (K : Type u) [Field K] [ValuativeRel K] (x y : 𝒪[K]ˣ) :
    integerUnitsToResidueUnits K x = integerUnitsToResidueUnits K y ↔
      x / y ∈ principalUnits K 1 := by
  constructor
  · intro h
    rw [← integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one K]
    simp only [div_eq_mul_inv, (integerUnitsToResidueUnits K).map_mul,
      (integerUnitsToResidueUnits K).map_inv, h, mul_inv_cancel]
  · intro h
    have h1 : integerUnitsToResidueUnits K (x / y) = 1 :=
      (integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one K (x / y)).2 h
    have hdiv : integerUnitsToResidueUnits K x / integerUnitsToResidueUnits K y = 1 := by
      simpa only [div_eq_mul_inv, (integerUnitsToResidueUnits K).map_mul,
        (integerUnitsToResidueUnits K).map_inv] using h1
    exact div_eq_one.mp hdiv

/-- Higher principal units reduce to `1` in the residue-field unit group. -/
theorem principalUnits_le_ker_reduction
    (K : Type u) [Field K] [ValuativeRel K] {n : Nat} (hn : 1 ≤ n) :
    principalUnits K n ≤ (integerUnitsToResidueUnits K).ker := by
  rw [← principalUnits_one_eq_ker_integerUnitsToResidueUnits K]
  exact principalUnits_antitone K hn

/-- Every residue-field unit lifts to a valuation-ring unit. -/
theorem integerUnitsToResidueUnits_surjective (K : Type u) [Field K] [ValuativeRel K] :
    Function.Surjective (integerUnitsToResidueUnits K) :=
  IsLocalRing.surjective_units_map_of_local_ringHom _ Ideal.Quotient.mk_surjective
    (inferInstanceAs (IsLocalHom (IsLocalRing.residue 𝒪[K])))

/-- Reduction induces `𝒪[K]ˣ / U¹ ≃ 𝓀[K]ˣ`. -/
def integerUnitsModPrincipalUnitsEquivResidueUnits
    (K : Type u) [Field K] [ValuativeRel K] :
    IntegerUnitsModPrincipalUnits K ≃* ResidueUnits K :=
  (integerUnitsModPrincipalUnitsConcreteEquiv K).trans
    ((QuotientGroup.quotientMulEquivOfEq
      (principalUnits_one_eq_ker_integerUnitsToResidueUnits K)).trans
      (QuotientGroup.quotientKerEquivOfSurjective (integerUnitsToResidueUnits K)
        (integerUnitsToResidueUnits_surjective K)))

/-- The quotient-to-residue-unit equivalence sends a unit class to the reduction of its
representative. -/
@[simp]
theorem integerUnitsModPrincipalUnitsEquivResidueUnits_mk
    (K : Type u) [Field K] [ValuativeRel K] (x : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsEquivResidueUnits K
        (integerUnitsModPrincipalUnitsMk K x) =
      integerUnitsToResidueUnits K x := by
  simp only [integerUnitsModPrincipalUnitsEquivResidueUnits, MulEquiv.trans_apply,
    integerUnitsModPrincipalUnitsConcreteEquiv_mk,
    QuotientGroup.quotientMulEquivOfEq_mk]
  rw [QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply,
    QuotientGroup.kerLift_mk]

/-- The residue-unit quotient equivalence sends a class to `1` exactly for first
principal units. -/
theorem integerUnitsModPrincipalUnitsEquivResidueUnits_mk_eq_one_iff
    (K : Type u) [Field K] [ValuativeRel K] (x : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsEquivResidueUnits K
        (integerUnitsModPrincipalUnitsMk K x) = 1 ↔
      x ∈ principalUnits K 1 := by
  rw [integerUnitsModPrincipalUnitsEquivResidueUnits_mk]
  exact integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one K x

/-- Equality of residue classes is the same as quotient by a first principal unit. -/
theorem integerUnitsModPrincipalUnitsEquivResidueUnits_mk_eq_mk_iff
    (K : Type u) [Field K] [ValuativeRel K] (x y : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsEquivResidueUnits K
        (integerUnitsModPrincipalUnitsMk K x) =
      integerUnitsModPrincipalUnitsEquivResidueUnits K
        (integerUnitsModPrincipalUnitsMk K y) ↔
      x / y ∈ principalUnits K 1 := by
  rw [integerUnitsModPrincipalUnitsEquivResidueUnits_mk,
    integerUnitsModPrincipalUnitsEquivResidueUnits_mk]
  exact integerUnitsToResidueUnits_eq_iff_div_mem_principalUnits_one K x y

/-- Additive form of `𝒪[K]ˣ / U¹ ≃ 𝓀[K]ˣ`. -/
def integerUnitsModPrincipalUnitsAddEquivResidueUnits
    (K : Type u) [Field K] [ValuativeRel K] :
    Additive (IntegerUnitsModPrincipalUnits K) ≃+ Additive (ResidueUnits K) :=
  additiveEquivOfMulEquiv (integerUnitsModPrincipalUnitsEquivResidueUnits K)

/-- Equality in `𝒪[K]ˣ / U¹`, expressed by a first-principal-unit quotient. -/
theorem IntegerUnitsModPrincipalUnits_mk_eq_mk_iff
    (K : Type u) [Field K] [ValuativeRel K] (x y : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsMk K x =
        integerUnitsModPrincipalUnitsMk K y ↔
      x / y ∈ principalUnits K 1 :=
  by
    change (QuotientGroup.mk x : 𝒪[K]ˣ ⧸ principalUnits K 1) =
      QuotientGroup.mk y ↔ _
    exact QuotientGroup.eq_iff_div_mem (N := principalUnits K 1)

/-- Triviality criterion in `𝒪[K]ˣ / U¹`. -/
theorem IntegerUnitsModPrincipalUnits_mk_eq_one_iff
    (K : Type u) [Field K] [ValuativeRel K] (x : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsMk K x = 1 ↔
      x ∈ principalUnits K 1 :=
  by
    change (QuotientGroup.mk x : 𝒪[K]ˣ ⧸ principalUnits K 1) = 1 ↔ _
    exact QuotientGroup.eq_one_iff (N := principalUnits K 1) x

/-- Equality in `𝒪[K]ˣ / U¹` is exactly equality after reduction to residue
units. -/
theorem IntegerUnitsModPrincipalUnits_mk_eq_mk_iff_residue
    (K : Type u) [Field K] [ValuativeRel K] (x y : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsMk K x =
        integerUnitsModPrincipalUnitsMk K y ↔
      integerUnitsToResidueUnits K x = integerUnitsToResidueUnits K y := by
  constructor
  · intro h
    exact (integerUnitsToResidueUnits_eq_iff_div_mem_principalUnits_one K x y).2
      ((IntegerUnitsModPrincipalUnits_mk_eq_mk_iff K x y).1 h)
  · intro h
    exact (IntegerUnitsModPrincipalUnits_mk_eq_mk_iff K x y).2
      ((integerUnitsToResidueUnits_eq_iff_div_mem_principalUnits_one K x y).1 h)

/-- The class of an integer unit in `𝒪[K]ˣ / U¹` is trivial exactly when its
residue is `1`. -/
theorem IntegerUnitsModPrincipalUnits_mk_eq_one_iff_residue_eq_one
    (K : Type u) [Field K] [ValuativeRel K] (x : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsMk K x = 1 ↔
      integerUnitsToResidueUnits K x = 1 := by
  constructor
  · intro h
    exact (integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one K x).2
      ((IntegerUnitsModPrincipalUnits_mk_eq_one_iff K x).1 h)
  · intro h
    exact (IntegerUnitsModPrincipalUnits_mk_eq_one_iff K x).2
      ((integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one K x).1 h)

/-- Additive version of the residue-unit quotient equivalence on quotient representatives. -/
@[simp]
theorem integerUnitsModPrincipalUnitsAddEquivResidueUnits_mk
    (K : Type u) [Field K] [ValuativeRel K] (x : 𝒪[K]ˣ) :
    integerUnitsModPrincipalUnitsAddEquivResidueUnits K
        (Additive.ofMul (integerUnitsModPrincipalUnitsMk K x)) =
      Additive.ofMul (integerUnitsToResidueUnits K x) := by
  exact congrArg Additive.ofMul
    (integerUnitsModPrincipalUnitsEquivResidueUnits_mk K x)

/-- Module form of the residue-unit quotient equivalence. -/
def integerUnitsModPrincipalUnitsIsoResidueUnits
    (K : Type u) [Field K] [ValuativeRel K] :
    CategoryTheory.Iso (ModuleCat.of ℤ (Additive (IntegerUnitsModPrincipalUnits K)))
      (ModuleCat.of ℤ (Additive (ResidueUnits K))) :=
  (integerUnitsModPrincipalUnitsAddEquivResidueUnits K).toIntLinearEquiv.toModuleIso

/-- Cardinality statement transported from the quotient equivalence with residue units. -/
theorem integerUnitsModPrincipalUnits_card_eq_residueUnits_card
    (K : Type u) [Field K] [ValuativeRel K]
    [Finite (IntegerUnitsModPrincipalUnits K)]
    [Finite (ResidueUnits K)] :
    Nat.card (IntegerUnitsModPrincipalUnits K) = Nat.card (ResidueUnits K) :=
  Nat.card_congr (integerUnitsModPrincipalUnitsEquivResidueUnits K).toEquiv

end
end LocalFieldTheory

end
