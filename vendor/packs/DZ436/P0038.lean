-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.FieldTheory.Galois.Basic
public import DZ436.P0036
public import DZ436.P0034
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.ZMod.QuotientGroup
public import GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.Basic
public import DZ436.P0001
public import DZ436.P0004
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.AlgebraTower
public import DZ436.P0032
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.ClassFormation.Valuation
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false
/-! Provides the public declarations in the `LocalClassFieldTheory.ClassFormation.Valuation` Lean module. -/

namespace LocalClassFieldTheory

open LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel
open IsNonarchimedeanLocalField

/-- The actual `Gal(L / K)` action on field units, obtained by applying each
field automorphism to a unit. -/
@[implicit_reducible]
def galoisGroupFieldUnitsMulDistribMulAction
    (K L : Type u) [Field K] [Field L] [Algebra K L] :
    MulDistribMulAction (Gal(L / K)) Lˣ where
  smul σ x := Units.mapEquiv σ.toMulEquiv x
  one_smul := by
    intro x
    ext
    rfl
  mul_smul := by
    intro σ τ x
    ext
    rfl
  smul_mul := by
    intro σ x y
    exact map_mul (Units.mapEquiv σ.toMulEquiv) x y
  smul_one := by
    intro σ
    exact map_one (Units.mapEquiv σ.toMulEquiv)

/-- States the theorem `galoisGroupFieldUnitsMulDistribMulAction_smul`. -/
@[simp]
theorem galoisGroupFieldUnitsMulDistribMulAction_smul
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    (σ : Gal(L / K)) (x : Lˣ) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    σ • x = Units.mapEquiv σ.toMulEquiv x :=
  rfl

/-- The actual `Gal(L / K)` action on integer units.  Its source is the
restriction of the field automorphism to the integral closure `𝒪[L]`. -/
@[implicit_reducible]
def galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    MulDistribMulAction (Gal(L / K)) 𝒪[L]ˣ where
  smul σ x := Units.mapEquiv
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv x
  one_smul := by
    intro x
    ext
    rfl
  mul_smul := by
    intro σ τ x
    ext
    rfl
  smul_mul := by
    intro σ x y
    exact map_mul
      (Units.mapEquiv
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv) x y
  smul_one := by
    intro σ
    exact map_one
      (Units.mapEquiv
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv)

/-- States the theorem `galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure_smul`. -/
@[simp]
theorem galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure_smul
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : 𝒪[L]ˣ) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    σ • x = Units.mapEquiv
      (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv x :=
  rfl

/-- The trivial Galois action on the value group `ℤ`, written
multiplicatively so that it is a multiplicative Galois module. -/
@[implicit_reducible]
def galoisGroupValueGroupMulDistribMulAction
    (K L : Type u) [Field K] [Field L] [Algebra K L] :
    MulDistribMulAction (Gal(L / K)) (Multiplicative Int) where
  smul _ n := n
  one_smul := by intro n; rfl
  mul_smul := by intro _ _ n; rfl
  smul_mul := by intro _ m n; rfl
  smul_one := by intro _; rfl

/-- States the theorem `galoisGroupValueGroupMulDistribMulAction_smul`. -/
@[simp]
theorem galoisGroupValueGroupMulDistribMulAction_smul
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    (σ : Gal(L / K)) (n : Multiplicative Int) :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    σ • n = n :=
  rfl

/-- The inclusion `𝒪_Lˣ → Lˣ` is equivariant for the actual actions. -/
theorem integerUnitsToFieldUnits_galoisGroup_equivariant
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : 𝒪[L]ˣ) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    integerUnitsToFieldUnits L (σ • x) =
      σ • integerUnitsToFieldUnits L x := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupFieldUnitsMulDistribMulAction K L
  ext
  rfl

/-- A Galois automorphism preserves the normalized additive valuation.  The
proof uses only the actual integral-closure restriction to `𝒪_L`, the DVR
normalization of an irreducible uniformizer, and the unit--uniformizer
decomposition of `Lˣ`; no extension-invariant package is assumed. -/
theorem valuationMap_unitsMapEquiv_galoisGroup
    (K L : Type u) [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : Lˣ) :
    valuationMap L
        (Additive.ofMul (Units.mapEquiv σ.toMulEquiv x)) =
      valuationMap L (Additive.ofMul x) := by
  let e : 𝒪[L] ≃+* 𝒪[L] := galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ
  let πO : 𝒪[L] := chosenIntegerRingUniformizer L
  let π : Lˣ := integerRingUniformizerFieldUnit L
  let σπ : Lˣ := Units.mapEquiv σ.toMulEquiv π
  have heπO : Irreducible (e πO) :=
    (MulEquiv.irreducible_iff e.toMulEquiv).2
      (chosenIntegerRingUniformizer_irreducible L)
  have hσπ : (σπ : L) = ((e πO : 𝒪[L]) : L) := by
    rfl
  have hvσπ : v L (Additive.ofMul σπ) = -1 :=
    v_integerRingIrreducibleFieldUnit L (e πO) heπO σπ hσπ
  have hvσπinv : v L (Additive.ofMul σπ⁻¹) = 1 := by
    rw [v_inv, hvσπ]
    norm_num
  let ϖ : Lˣ := inverseIntegerRingUniformizerFieldUnit L
  have hmapϖ : Units.mapEquiv σ.toMulEquiv ϖ = σπ⁻¹ := by
    ext
    rfl
  have hvmapϖ :
      v L (Additive.ofMul (Units.mapEquiv σ.toMulEquiv ϖ)) = 1 := by
    rw [hmapϖ]
    exact hvσπinv
  have hϖ : valuationMap L (Additive.ofMul ϖ) = 1 := by
    exact v_inverseIntegerRingUniformizerFieldUnit L
  let n : Int := valuationMap L (Additive.ofMul x)
  let u : 𝒪[L]ˣ := uniformizerUnitFactor L ϖ hϖ x
  let σu : 𝒪[L]ˣ := Units.mapEquiv e.toMulEquiv u
  have hmapu :
      Units.mapEquiv σ.toMulEquiv (integerUnitsToFieldUnits L u) =
        integerUnitsToFieldUnits L σu := by
    ext
    rfl
  have hvmapu :
      v L (Additive.ofMul
        (Units.mapEquiv σ.toMulEquiv (integerUnitsToFieldUnits L u))) = 0 := by
    rw [hmapu]
    exact v_integerUnitsToFieldUnits L σu
  have hx : integerUnitsToFieldUnits L u * ϖ ^ n = x := by
    simp [u, n]
  have hxσ :
      Units.mapEquiv σ.toMulEquiv x =
        Units.mapEquiv σ.toMulEquiv (integerUnitsToFieldUnits L u) *
          (Units.mapEquiv σ.toMulEquiv ϖ) ^ n := by
    calc
      Units.mapEquiv σ.toMulEquiv x =
          Units.mapEquiv σ.toMulEquiv
            (integerUnitsToFieldUnits L u * ϖ ^ n) :=
        congrArg (Units.mapEquiv σ.toMulEquiv) hx.symm
      _ = Units.mapEquiv σ.toMulEquiv (integerUnitsToFieldUnits L u) *
          (Units.mapEquiv σ.toMulEquiv ϖ) ^ n := by
        simp only [map_mul, map_zpow]
  rw [valuationMap_apply, valuationMap_apply, hxσ, v_mul, v_zpow,
    hvmapu, hvmapϖ, mul_one, zero_add]
  rfl

/-- The normalized valuation on `Lˣ` is equivariant for the actual Galois
action and the trivial action on its value group. -/
theorem valuationUnitsMulHom_galoisGroup_equivariant
    (K L : Type u) [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : Lˣ) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    letI := galoisGroupValueGroupMulDistribMulAction K L
    valuationUnitsMulHom L (σ • x) =
      σ • valuationUnitsMulHom L x := by
  let := galoisGroupFieldUnitsMulDistribMulAction K L
  let := galoisGroupValueGroupMulDistribMulAction K L
  exact congrArg Multiplicative.ofAdd
    (valuationMap_unitsMapEquiv_galoisGroup K L σ x)

/-- Multiplicative and additive presentations of valuation-one/valuation-zero
agree for a field unit. -/
theorem valuationUnitsMulHom_eq_one_iff_valuationMap_eq_zero
    (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (x : Lˣ) :
    valuationUnitsMulHom L x = 1 ↔
      valuationMap L (Additive.ofMul x) = 0 := by
  change valuationUnitsMulHom L x = 1 ↔
    Multiplicative.toAdd (valuationUnitsMulHom L x) = 0
  constructor
  · intro hx
    exact congrArg Multiplicative.toAdd hx
  · intro hx
    apply Multiplicative.toAdd.injective
    exact hx

/-- Exactness at `Lˣ`: the kernel of normalized valuation consists exactly
of the units of the valuation integer ring. -/
theorem valuationUnitsMulHom_eq_one_iff_exists_integerUnit
    (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (x : Lˣ) :
    valuationUnitsMulHom L x = 1 ↔
      ∃ y : 𝒪[L]ˣ, integerUnitsToFieldUnits L y = x := by
  rw [valuationUnitsMulHom_eq_one_iff_valuationMap_eq_zero]
  constructor
  · intro hx
    exact
      (integerUnitsToFieldUnits_mem_range_iff_valuationMap_eq_zero L x).2 hx
  · rintro ⟨y, rfl⟩
    exact
      (integerUnitsToFieldUnits_mem_range_iff_valuationMap_eq_zero L
        (integerUnitsToFieldUnits L y)).1 ⟨y, rfl⟩

/-- Exactness of the multiplicative valuation sequence at `Lˣ`, stated as
the equality of the actual range and kernel subgroups. -/
theorem integerUnitsToFieldUnits_range_eq_ker_valuationUnitsMulHom
    (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] :
    MonoidHom.range (integerUnitsToFieldUnits L) =
      MonoidHom.ker (valuationUnitsMulHom L) := by
  ext x
  change (∃ y : 𝒪[L]ˣ, integerUnitsToFieldUnits L y = x) ↔
    valuationUnitsMulHom L x = 1
  exact (valuationUnitsMulHom_eq_one_iff_exists_integerUnit L x).symm

/-- The multiplicative normalized valuation `Lˣ → Multiplicative ℤ` is
surjective. -/
theorem valuationUnitsMulHom_surjective
    (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] :
    Function.Surjective (valuationUnitsMulHom L) := by
  intro n
  rcases valuationMap_surjective L (Multiplicative.toAdd n) with ⟨x, hx⟩
  refine ⟨Additive.toMul x, ?_⟩
  change Multiplicative.ofAdd (valuationMap L x) = n
  rw [hx]
  rfl

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ValueGroupCohomology
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false
/-! Provides the public declarations in the `LocalClassFieldTheory.ClassFormation.ValueGroupCohomology` Lean module. -/

namespace LocalClassFieldTheory

open LocalFieldTheory

open CyclicCohomology

noncomputable section

open scoped BigOperators

universe u

open CyclicCohomology.ProfiniteCohomology.Herbrand

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L]

/-- On the trivially acted-on value group, the finite-group norm is
multiplication by the order of the Galois group. -/
theorem galoisGroupValueGroup_tateNorm_toAdd (a : Multiplicative Int) :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    Multiplicative.toAdd
        (tateNorm (Gal(L / K)) (Multiplicative Int) a) =
      (Fintype.card (Gal(L / K)) : Int) * Multiplicative.toAdd a := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  have hnorm : tateNorm (Gal(L / K)) (Multiplicative Int) a =
      a ^ Fintype.card (Gal(L / K)) := by
    simp only [tateNorm, galoisGroupValueGroupMulDistribMulAction_smul,
      Finset.prod_const, Finset.card_univ]
  simpa only [toAdd_pow, nsmul_eq_mul] using
    congrArg Multiplicative.toAdd hnorm

/-- Reduction modulo `|G|` on the fixed subgroup of the trivial value-group
module. -/
def galoisGroupValueGroupFixedToZModHom :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    fixedSubgroup (Gal(L / K)) (Multiplicative Int) →*
      Multiplicative (ZMod (Fintype.card (Gal(L / K)))) := by
  letI := galoisGroupValueGroupMulDistribMulAction K L
  exact
    { toFun := fun x => Multiplicative.ofAdd
        ((Multiplicative.toAdd (x : Multiplicative Int) : Int) :
          ZMod (Fintype.card (Gal(L / K))))
      map_one' := by simp
      map_mul' := by
        intro x y
        simp }

/-- States the theorem `galoisGroupValueGroupFixedToZModHom_surjective`. -/
theorem galoisGroupValueGroupFixedToZModHom_surjective :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    Function.Surjective (galoisGroupValueGroupFixedToZModHom K L) := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  intro y
  rcases ZMod.intCast_surjective (Multiplicative.toAdd y) with ⟨z, hz⟩
  let x : fixedSubgroup (Gal(L / K)) (Multiplicative Int) :=
    ⟨Multiplicative.ofAdd z, by intro σ; rfl⟩
  refine ⟨x, ?_⟩
  rw [show galoisGroupValueGroupFixedToZModHom K L x =
      Multiplicative.ofAdd
        ((z : Int) : ZMod (Fintype.card (Gal(L / K)))) by rfl]
  exact congrArg Multiplicative.ofAdd hz

/-- The kernel of reduction modulo `|G|` is exactly the norm subgroup inside
the fixed subgroup. -/
theorem galoisGroupValueGroupFixedToZModHom_ker :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    MonoidHom.ker (galoisGroupValueGroupFixedToZModHom K L) =
      (tateNormSubgroup (Gal(L / K)) (Multiplicative Int)).subgroupOf
        (fixedSubgroup (Gal(L / K)) (Multiplicative Int)) := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    have hx0 :
        ((Multiplicative.toAdd (x : Multiplicative Int) : Int) :
          ZMod (Fintype.card (Gal(L / K)))) = 0 := by
      exact congrArg Multiplicative.toAdd hx
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hx0 with ⟨z, hz⟩
    change (x : Multiplicative Int) ∈
      tateNormSubgroup (Gal(L / K)) (Multiplicative Int)
    refine ⟨Multiplicative.ofAdd z, ?_⟩
    have htoAdd :
        Multiplicative.toAdd
            (tateNorm (Gal(L / K)) (Multiplicative Int)
              (Multiplicative.ofAdd z)) =
          Multiplicative.toAdd (x : Multiplicative Int) := by
      rw [galoisGroupValueGroup_tateNorm_toAdd]
      exact hz.symm
    exact congrArg Multiplicative.ofAdd htoAdd
  · intro hx
    change (x : Multiplicative Int) ∈
      tateNormSubgroup (Gal(L / K)) (Multiplicative Int) at hx
    rcases hx with ⟨z, hz⟩
    rw [tateNormHom_apply] at hz
    exact congrArg Multiplicative.ofAdd (by
      change
        ((Multiplicative.toAdd (x : Multiplicative Int) : Int) :
            ZMod (Fintype.card (Gal(L / K)))) = 0
      rw [← hz, galoisGroupValueGroup_tateNorm_toAdd]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      exact ⟨Multiplicative.toAdd z, rfl⟩)

/-- The actual custom Tate `H⁰` of the trivial value group is `Z/|G|Z`. -/
noncomputable def galoisGroupValueGroupHerbrandH0MulEquivZMod :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    HerbrandH0 (Gal(L / K)) (Multiplicative Int) ≃*
      Multiplicative (ZMod (Fintype.card (Gal(L / K)))) := by
  letI := galoisGroupValueGroupMulDistribMulAction K L
  exact
    (HerbrandH0.equiv
      (G := Gal(L / K)) (A := Multiplicative Int)).trans
      ((QuotientGroup.quotientMulEquivOfEq
        (galoisGroupValueGroupFixedToZModHom_ker K L).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective
          (galoisGroupValueGroupFixedToZModHom K L)
          (galoisGroupValueGroupFixedToZModHom_surjective K L)))

/-- Finiteness of value-group `H⁰`, derived from its explicit cyclic
description rather than assumed as an extra hypothesis. -/
theorem galoisGroupValueGroupHerbrandH0Finite :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    Finite (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  exact Finite.of_equiv
    (Multiplicative (ZMod (Fintype.card (Gal(L / K)))))
    (galoisGroupValueGroupHerbrandH0MulEquivZMod K L).symm.toEquiv

/-- Value-group factor for the local class-field axiom: `#H⁰(G,ℤ)=|G|`. -/
theorem galoisGroupValueGroup_herbrandH0_card :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    letI := galoisGroupValueGroupHerbrandH0Finite K L
    Nat.card (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) =
      Fintype.card (Gal(L / K)) := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  rw [Nat.card_congr (galoisGroupValueGroupHerbrandH0MulEquivZMod K L).toEquiv]
  simp

/-- For a finite Galois extension, the value-group factor is the extension
degree appearing in the local class-field-axiom theorem. -/
theorem galoisGroupValueGroup_herbrandH0_card_eq_finrank [IsGalois K L] :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    letI := galoisGroupValueGroupHerbrandH0Finite K L
    Nat.card (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) =
      Module.finrank K L := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  rw [galoisGroupValueGroup_herbrandH0_card K L]
  exact Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K L)

/-- The norm kernel of the trivial torsion-free value group is zero. -/
theorem galoisGroupValueGroup_normKernelSubgroup_eq_bot :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    normKernelSubgroup (Gal(L / K)) (Multiplicative Int) = ⊥ := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_bot]
    exact congrArg Multiplicative.ofAdd (by
      change Multiplicative.toAdd (x : Multiplicative Int) = 0
      have hnorm :
          (Fintype.card (Gal(L / K)) : Int) *
              Multiplicative.toAdd (x : Multiplicative Int) = 0 := by
        rw [← galoisGroupValueGroup_tateNorm_toAdd K L]
        exact congrArg Multiplicative.toAdd hx
      exact (mul_eq_zero.mp hnorm).resolve_left (by
        exact_mod_cast Fintype.card_ne_zero))
  · exact bot_le

/-- Finiteness of value-group `H⁻¹`, derived from the vanishing of its
norm kernel. -/
theorem galoisGroupValueGroupHerbrandHMinusOneFinite
    (σ : Gal(L / K)) :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    Finite
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) σ) := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  have : Subsingleton
      (normKernelSubgroup (Gal(L / K)) (Multiplicative Int)) := by
    rw [galoisGroupValueGroup_normKernelSubgroup_eq_bot K L]
    infer_instance
  let : Subsingleton
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) σ) :=
    ⟨fun q =>
      HerbrandHMinusOne.inductionOn σ
        (motive := fun q => ∀ r, q = r) q fun x r =>
          HerbrandHMinusOne.inductionOn σ
            (motive := fun r => HerbrandHMinusOne.mk σ x = r) r fun y =>
              congrArg (fun z => HerbrandHMinusOne.mk σ z)
                (Subsingleton.elim x y)⟩
  exact Finite.of_injective
    (fun _ : HerbrandHMinusOne (Gal(L / K))
      (Multiplicative Int) σ => false)
    (fun x y _ => Subsingleton.elim x y)

/-- Value-group factor for the local class-field axiom: `H⁻¹(G,ℤ)` is trivial. -/
theorem galoisGroupValueGroup_herbrandHMinusOne_card_eq_one
    (σ : Gal(L / K)) :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    letI := galoisGroupValueGroupHerbrandHMinusOneFinite K L σ
    Nat.card
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) σ) = 1 := by
  let := galoisGroupValueGroupMulDistribMulAction K L
  have : Subsingleton
      (normKernelSubgroup (Gal(L / K)) (Multiplicative Int)) := by
    rw [galoisGroupValueGroup_normKernelSubgroup_eq_bot K L]
    infer_instance
  let : Subsingleton
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) σ) :=
    ⟨fun q =>
      HerbrandHMinusOne.inductionOn σ
        (motive := fun q => ∀ r, q = r) q fun x r =>
          HerbrandHMinusOne.inductionOn σ
            (motive := fun r => HerbrandHMinusOne.mk σ x = r) r fun y =>
              congrArg (fun z => HerbrandHMinusOne.mk σ z)
                (Subsingleton.elim x y)⟩
  exact Nat.card_unique

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.ClassFormation.ValuationHerbrand
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace LocalClassFieldTheory

open LocalFieldTheory

open CyclicCohomology

/-!
# The valuation sequence and Herbrand quotients

This file applies the Herbrand-quotient multiplicativity theorem to the actual
valuation sequence from integer units through field units to the value group.

All three actions are the concrete actions from `ValuationReal`: the Galois
action on integer and field units, and the trivial action on the value group.
-/

noncomputable section

open scoped ValuativeRel
open CyclicCohomology.ProfiniteCohomology.Herbrand
open IsNonarchimedeanLocalField

variable (K L : Type) [Field K] [ValuativeRel K]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [FiniteDimensional K L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure (ValuativeRel.valuation L).integer
    (ValuativeRel.valuation K).integer L]

omit [FiniteDimensional K L] in
/-- The actual valuation sequence has equivariant maps, is exact at field
units, is injective on integer units, and is surjective onto the value group. -/
theorem valuationHerbrand_shortExact :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    letI := galoisGroupValueGroupMulDistribMulAction K L
    (∀ (σ : Gal(L / K)) (x : (ValuativeRel.valuation L).integerˣ),
        integerUnitsToFieldUnits L (σ • x) =
          σ • integerUnitsToFieldUnits L x) ∧
      (∀ (σ : Gal(L / K)) (x : Lˣ),
        valuationUnitsMulHom L (σ • x) =
          σ • valuationUnitsMulHom L x) ∧
      (∀ x : Lˣ, valuationUnitsMulHom L x = 1 ↔
        ∃ y : (ValuativeRel.valuation L).integerˣ,
          integerUnitsToFieldUnits L y = x) ∧
      Function.Injective (integerUnitsToFieldUnits L) ∧
      Function.Surjective (valuationUnitsMulHom L) := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupFieldUnitsMulDistribMulAction K L
  let := galoisGroupValueGroupMulDistribMulAction K L
  exact ⟨integerUnitsToFieldUnits_galoisGroup_equivariant K L,
    valuationUnitsMulHom_galoisGroup_equivariant K L,
    valuationUnitsMulHom_eq_one_iff_exists_integerUnit L,
    integerUnitsToFieldUnits_injective L,
    valuationUnitsMulHom_surjective L⟩

omit [ValuativeRel K] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure (ValuativeRel.valuation L).integer
      (ValuativeRel.valuation K).integer L] in
/-- The Herbrand quotient of the trivially acted-on value group is defined:
its degree-zero group is finite cyclic and its degree-minus-one group is
trivial. -/
theorem galoisGroupValueGroup_herbrandQuotientDefined
    (g : Gal(L / K)) :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    HerbrandQuotientDefined (Gal(L / K)) (Multiplicative Int) g := by
  exact ⟨galoisGroupValueGroupHerbrandH0Finite K L,
    galoisGroupValueGroupHerbrandHMinusOneFinite K L g⟩

/-- Herbrand-quotient multiplicativity for the actual valuation sequence.  Once the
Herbrand quotient of the integer-unit term is defined, the value-group term
is already defined by `galoisGroupValueGroup_herbrandQuotientDefined`; hence the
field-unit quotient is defined and

`h(G,Lˣ) = h(G,(valuation integer ring of L)ˣ) * h(G,ℤ)`.

The only non-derived finiteness input is `hU`, the two finite low-degree
Herbrand quotients for the actual integer-unit action. -/
theorem valuationHerbrand_multiplicativity_of_integerUnits_defined
    (g : Gal(L / K))
    (hg : ∀ σ : Gal(L / K), σ ∈ Subgroup.zpowers g)
    (hU :
      letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
      HerbrandQuotientDefined (Gal(L / K))
        (ValuativeRel.valuation L).integerˣ g) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    letI := galoisGroupValueGroupMulDistribMulAction K L
    let hZ : HerbrandQuotientDefined (Gal(L / K)) (Multiplicative Int) g :=
      galoisGroupValueGroup_herbrandQuotientDefined K L g
    ∃ hField : HerbrandQuotientDefined (Gal(L / K)) Lˣ g,
      @herbrandQuotient (Gal(L / K)) Lˣ _ _ _
          (galoisGroupFieldUnitsMulDistribMulAction K L) g hField.1 hField.2 =
        @herbrandQuotient (Gal(L / K))
            (ValuativeRel.valuation L).integerˣ _ _ _
            (galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L)
            g hU.1 hU.2 *
          @herbrandQuotient (Gal(L / K)) (Multiplicative Int) _ _ _
            (galoisGroupValueGroupMulDistribMulAction K L) g hZ.1 hZ.2 := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupFieldUnitsMulDistribMulAction K L
  let := galoisGroupValueGroupMulDistribMulAction K L
  let hZ : HerbrandQuotientDefined (Gal(L / K)) (Multiplicative Int) g :=
    galoisGroupValueGroup_herbrandQuotientDefined K L g
  let hseq := valuationHerbrand_shortExact K L
  let hField := herbrandQuotientDefined_middle_of_left_right
    (G := Gal(L / K))
    (A := (ValuativeRel.valuation L).integerˣ)
    (B := Lˣ) (C := Multiplicative Int)
    (integerUnitsToFieldUnits L) (valuationUnitsMulHom L)
    hseq.1 hseq.2.1 hseq.2.2.1 hseq.2.2.2.1 hseq.2.2.2.2
    g hg hU hZ
  refine ⟨hField, ?_⟩
  let : Finite
      (HerbrandH0 (Gal(L / K)) (ValuativeRel.valuation L).integerˣ) := hU.1
  let : Finite
      (HerbrandHMinusOne (Gal(L / K))
        (ValuativeRel.valuation L).integerˣ g) := hU.2
  let : Finite (HerbrandH0 (Gal(L / K)) Lˣ) := hField.1
  let : Finite (HerbrandHMinusOne (Gal(L / K)) Lˣ g) := hField.2
  let : Finite
      (HerbrandH0 (Gal(L / K)) (Multiplicative Int)) := hZ.1
  let : Finite
      (HerbrandHMinusOne (Gal(L / K)) (Multiplicative Int) g) := hZ.2
  exact herbrandQuotient_multiplicative_of_shortExact
    (G := Gal(L / K))
    (A := (ValuativeRel.valuation L).integerˣ)
    (B := Lˣ) (C := Multiplicative Int)
    (integerUnitsToFieldUnits L) (valuationUnitsMulHom L)
    hseq.1 hseq.2.1 hseq.2.2.1 hseq.2.2.2.1 hseq.2.2.2.2
    g hg

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.ClassFormation.Hilbert90
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false
/-!
Provides the public declarations in the
`LocalClassFieldTheory.ClassFormation.Hilbert90` Lean module.
-/

namespace LocalClassFieldTheory

open CyclicCohomology

noncomputable section

/-- The `i = -1` half of the local class-field-axiom theorem on the actual field-unit
representation.  This is Hilbert 90 transported through the cyclic
`H¹ ≃ H⁻¹` comparison. -/
theorem unitsTateHminusOne_card_eq_one
    (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (g : Gal(L / K)) (hg : ∀ σ : Gal(L / K), σ ∈ Subgroup.zpowers g) :
    Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) = 1 := by
  calc
    Nat.card (tateCohomology (Rep.ofAlgebraAutOnUnits K L) (-1)) =
        Nat.card (groupCohomology.H1 (Rep.ofAlgebraAutOnUnits K L)) :=
      Nat.card_congr
        (unitsH1IsoTateHminusOne K L g hg).symm.toLinearEquiv.toEquiv
    _ = 1 := Nat.card_unique

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAbsoluteFrobenius
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace LocalClassFieldTheory

open ClassFormation

/-!
# Finite local reciprocity: Frobenius on an infinite residue extension

The finite Frobenius exponent maps are compatible with restriction.  This
file therefore assembles them in the actual inverse-limit presentation of an
infinite Galois group.  It produces the canonical continuous homomorphism
from the profinite integers to the Galois group of an algebraic Galois
extension of a finite field.

For an algebraic closure this is the Frobenius map compared with the degree
map in finite local reciprocity. The construction itself does not require a
bijectivity hypothesis.
-/

noncomputable section

universe u v

open CategoryTheory Opposite
open FiniteGaloisIntermediateField ProfiniteGrp
variable (k : Type u) (Omega : Type v)
  [Field k] [Fintype k] [Field Omega] [Algebra k Omega]
  [IsGalois k Omega]

/-- The finite Frobenius action on an intermediate field, with finiteness
derived from finite-dimensionality over the finite base. -/
def finiteResidueFrobeniusIntermediate
    (E : FiniteGaloisIntermediateField k Omega) :
    ZHatMul →ₜ* (E ≃ₐ[k] E) := by
  letI : Finite E := Module.finite_of_finite k
  exact finiteResidueFrobeniusFromZHat k E

/-- The compatible finite Frobenius coordinates attached to one profinite
integer. -/
 def residueFrobeniusLimitPoint (z : ZHatMul) :
    limit (InfiniteGalois.asProfiniteGaloisGroupFunctor k Omega) where
  val := fun E => finiteResidueFrobeniusIntermediate k Omega E.unop z
  property := by
    intro E F f
    algebraize [Subsemiring.inclusion <| leOfHom f.1]
    have : IsScalarTower k F.unop E.unop :=
      IsScalarTower.of_algebraMap_eq (congrFun rfl)
    let : Finite F.unop := Module.finite_of_finite k
    let : Finite E.unop := Module.finite_of_finite k
    change AlgEquiv.restrictNormalHom F.unop
        (finiteResidueFrobeniusFromZHat k E.unop z) =
      finiteResidueFrobeniusFromZHat k F.unop z
    exact restrictNormalHom_finiteResidueFrobeniusFromZHat
      (k := k) (E := F.unop) (F := E.unop) z

/-- The compatible Frobenius coordinates as a continuous homomorphism into
the finite-Galois inverse limit. -/
def residueFrobeniusToLimit :
    ZHatMul →ₜ* limit (InfiniteGalois.asProfiniteGaloisGroupFunctor k Omega) where
  toFun := residueFrobeniusLimitPoint k Omega
  map_one' := by
    apply Subtype.ext
    funext E
    exact (finiteResidueFrobeniusIntermediate k Omega E.unop).map_one
  map_mul' x y := by
    apply Subtype.ext
    funext E
    exact (finiteResidueFrobeniusIntermediate k Omega E.unop).map_mul x y
  continuous_toFun := by
    have hcontinuous (E : (FiniteGaloisIntermediateField k Omega)ᵒᵖ) :
        @Continuous ZHatMul (E.unop ≃ₐ[k] E.unop)
          inferInstance (krullTopology k E.unop)
          (finiteResidueFrobeniusIntermediate k Omega E.unop) :=
      (finiteResidueFrobeniusIntermediate k Omega E.unop).continuous_toFun
    let (E : (FiniteGaloisIntermediateField k Omega)ᵒᵖ) :
        TopologicalSpace (E.unop ≃ₐ[k] E.unop) :=
      ((InfiniteGalois.asProfiniteGaloisGroupFunctor k Omega).obj E).toProfinite.toTop.str
    apply Continuous.subtype_mk
    exact continuous_pi fun E => by
      change @Continuous ZHatMul (E.unop ≃ₐ[k] E.unop)
        inferInstance inferInstance
        (finiteResidueFrobeniusIntermediate k Omega E.unop)
      rw [show
        (inferInstance : TopologicalSpace (E.unop ≃ₐ[k] E.unop)) =
          krullTopology k E.unop by
        change (⊥ : TopologicalSpace (E.unop ≃ₐ[k] E.unop)) = krullTopology k E.unop
        exact (@DiscreteTopology.eq_bot _ (krullTopology k E.unop) inferInstance).symm]
      exact hcontinuous E

omit [IsGalois k Omega] in
/-- States the theorem `residueFrobeniusToLimit_apply_component`. -/
@[simp]
theorem residueFrobeniusToLimit_apply_component (z : ZHatMul)
    (E : (FiniteGaloisIntermediateField k Omega)ᵒᵖ) :
    (residueFrobeniusToLimit k Omega z).val E =
      finiteResidueFrobeniusIntermediate k Omega E.unop z :=
  rfl

/-- The canonical continuous Frobenius-parameter homomorphism
`ℤ̂ → Gal(Omega/k)` for a Galois algebraic extension of a finite field. -/
def residueAbsoluteFrobenius : ZHatMul →ₜ* (Omega ≃ₐ[k] Omega) :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    (InfiniteGalois.continuousMulEquivToLimit k Omega).symm).comp
    (residueFrobeniusToLimit k Omega)

/-- Restricting the assembled Frobenius to a finite Galois intermediate
field gives exactly the finite Frobenius coordinate. -/
theorem restrictNormalHom_residueAbsoluteFrobenius
    (z : ZHatMul) (E : FiniteGaloisIntermediateField k Omega) :
    AlgEquiv.restrictNormalHom E (residueAbsoluteFrobenius k Omega z) =
      finiteResidueFrobeniusIntermediate k Omega E z := by
  have hcomponent := congrArg (fun q => q.val (op E))
    ((InfiniteGalois.continuousMulEquivToLimit k Omega).apply_symm_apply
      (residueFrobeniusToLimit k Omega z))
  exact hcomponent

/-- The element `1 ∈ ℤ̂` gives the actual arithmetic Frobenius on every
finite Galois residue subextension. -/
theorem restrictNormalHom_residueAbsoluteFrobenius_one
    (E : FiniteGaloisIntermediateField k Omega) :
    AlgEquiv.restrictNormalHom E
        (residueAbsoluteFrobenius k Omega
          (Multiplicative.ofAdd (1 : ZHat))) =
      FiniteField.frobeniusAlgEquivOfAlgebraic k E := by
  rw [restrictNormalHom_residueAbsoluteFrobenius]
  let : Finite E := Module.finite_of_finite k
  exact finiteResidueFrobeniusFromZHat_one k E

/-- Arithmetic Frobenius on an algebraic Galois extension restricts to
arithmetic Frobenius on every finite Galois intermediate field. -/
theorem restrictNormalHom_frobeniusAlgEquivOfAlgebraic
    (E : FiniteGaloisIntermediateField k Omega) :
    AlgEquiv.restrictNormalHom E
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Omega) =
      FiniteField.frobeniusAlgEquivOfAlgebraic k E := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E Omega).injective
  calc
    algebraMap E Omega
        ((AlgEquiv.restrictNormalHom E
          (FiniteField.frobeniusAlgEquivOfAlgebraic k Omega)) x) =
        FiniteField.frobeniusAlgEquivOfAlgebraic k Omega
          (algebraMap E Omega x) :=
      AlgEquiv.restrictNormal_commutes
        (FiniteField.frobeniusAlgEquivOfAlgebraic k Omega) E x
    _ = algebraMap E Omega
        (FiniteField.frobeniusAlgEquivOfAlgebraic k E x) := by
      simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
      exact (map_pow (algebraMap E Omega) x (Fintype.card k)).symm

/-- The distinguished element `1 ∈ ℤ̂` acts on the whole algebraic Galois
extension by the actual arithmetic Frobenius. -/
@[simp]
theorem residueAbsoluteFrobenius_one :
    residueAbsoluteFrobenius k Omega
        (Multiplicative.ofAdd (1 : ZHat)) =
      FiniteField.frobeniusAlgEquivOfAlgebraic k Omega := by
  apply (InfiniteGalois.continuousMulEquivToLimit k Omega).injective
  apply Subtype.ext
  funext E
  change AlgEquiv.restrictNormalHom E.unop
      (residueAbsoluteFrobenius k Omega
        (Multiplicative.ofAdd (1 : ZHat))) =
    AlgEquiv.restrictNormalHom E.unop
      (FiniteField.frobeniusAlgEquivOfAlgebraic k Omega)
  rw [restrictNormalHom_residueAbsoluteFrobenius_one,
    restrictNormalHom_frobeniusAlgEquivOfAlgebraic]

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAbsoluteDegree
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

namespace LocalClassFieldTheory

open ClassFormation

/-!
# Finite local reciprocity: the absolute residue degree map

For a finite field `k`, arithmetic Frobenius identifies the absolute Galois
group of `k` with the profinite integers.  This file proves the missing
global statement from the compatible finite Frobenius coordinates:

* every positive integer occurs as the degree of an actual finite Galois
  intermediate field of `AlgebraicClosure k`;
* those fields detect every finite coordinate of `ℤ̂`, hence the assembled
  Frobenius map is injective;
* its compact image is all of the absolute Galois group;
* inversion gives the continuous degree map of the finite local reciprocity construction.
-/

noncomputable section

universe u

open CategoryTheory Opposite
open FiniteGaloisIntermediateField ProfiniteGrp
open Polynomial

variable (k : Type u) [Field k] [Fintype k]

 instance finiteFieldRingCharPrime : Fact (ringChar k).Prime :=
  ⟨CharP.char_is_prime k (ringChar k)⟩

 noncomputable instance absoluteGaloisGroupT2 :
    T2Space (Field.absoluteGaloisGroup k) := by
  unfold Field.absoluteGaloisGroup
  exact krullTopology_t2

/-- A chosen embedding of the degree-`n` finite extension of `k` into its
algebraic closure. -/
noncomputable def finiteResidueExtensionEmbedding (n : ℕ) [NeZero n] :
    FiniteField.Extension k (ringChar k) n →ₐ[k] AlgebraicClosure k :=
  IsAlgClosed.lift

/-- The image in `AlgebraicClosure k` of the chosen degree-`n` extension. -/
noncomputable def finiteResidueIntermediateField (n : ℕ) [NeZero n] :
    IntermediateField k (AlgebraicClosure k) :=
  (⊤ : IntermediateField k (FiniteField.Extension k (ringChar k) n)).map
    (finiteResidueExtensionEmbedding k n)

/-- The chosen degree-`n` extension is isomorphic to its image in the
algebraic closure. -/
noncomputable def finiteResidueExtensionEquivIntermediate (n : ℕ) [NeZero n] :
    FiniteField.Extension k (ringChar k) n ≃ₐ[k]
      finiteResidueIntermediateField k n :=
  IntermediateField.topEquiv.symm.trans
    (IntermediateField.equivMap ⊤ (finiteResidueExtensionEmbedding k n))

/-- For every `n > 0`, an actual degree-`n` finite Galois intermediate field
inside `AlgebraicClosure k`. -/
noncomputable def finiteResidueGaloisIntermediateField (n : ℕ) [NeZero n] :
    FiniteGaloisIntermediateField k (AlgebraicClosure k) where
  toIntermediateField := finiteResidueIntermediateField k n
  finiteDimensional := Module.Finite.equiv
    (finiteResidueExtensionEquivIntermediate k n).toLinearEquiv
  isGalois := IsGalois.of_algEquiv
    (finiteResidueExtensionEquivIntermediate k n)

/-- The canonical finite residue subextension of level `n` has degree `n`. -/
@[simp]
theorem finrank_finiteResidueGaloisIntermediateField (n : ℕ) [NeZero n] :
    Module.finrank k (finiteResidueGaloisIntermediateField k n) = n := by
  calc
    Module.finrank k (finiteResidueGaloisIntermediateField k n) =
        Module.finrank k (FiniteField.Extension k (ringChar k) n) :=
      (finiteResidueExtensionEquivIntermediate k n).toLinearEquiv.finrank_eq.symm
    _ = n := FiniteField.finrank_extension k (ringChar k) n

/-- Finite extensions of every degree detect all profinite coordinates, so
the assembled Frobenius map on the algebraic closure is injective. -/
theorem residueAbsoluteFrobenius_algebraicClosure_injective :
    Function.Injective
      (residueAbsoluteFrobenius k (AlgebraicClosure k)) := by
  intro z w hzw
  apply Multiplicative.ext
  apply ZHat.ext
  intro n hn
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let E := finiteResidueGaloisIntermediateField k n
  have hrestriction := congrArg (AlgEquiv.restrictNormalHom E) hzw
  rw [restrictNormalHom_residueAbsoluteFrobenius (z := z) (E := E),
    restrictNormalHom_residueAbsoluteFrobenius (z := w) (E := E)] at hrestriction
  let : Finite E := Module.finite_of_finite k
  change finiteResidueFrobeniusFromZHat k E z =
    finiteResidueFrobeniusFromZHat k E w at hrestriction
  rw [finiteResidueFrobeniusFromZHat_apply,
    finiteResidueFrobeniusFromZHat_apply] at hrestriction
  have hcoordinate := congrArg Multiplicative.toAdd
    (finiteResidueFrobeniusExponentHom_injective k E hrestriction)
  have hdegree : Module.finrank k E = n := by
    exact finrank_finiteResidueGaloisIntermediateField k n
  simp only [toAdd_ofAdd] at hcoordinate
  change zHatReduction (Module.finrank k E) Module.finrank_pos z.toAdd =
    zHatReduction (Module.finrank k E) Module.finrank_pos w.toAdd at hcoordinate
  have hdiv : n ∣ Module.finrank k E := by simp [hdegree]
  have hcast := congrArg (ZMod.castHom hdiv (ZMod n)) hcoordinate
  rw [zHatReduction_transition hn Module.finrank_pos hdiv z.toAdd,
    zHatReduction_transition hn Module.finrank_pos hdiv w.toAdd] at hcast
  exact hcast

/-- In an algebraic closure of a finite field, the fixed points of arithmetic
Frobenius are exactly the elements of the base field. -/
theorem mem_range_algebraMap_iff_frobenius_fixed
    (x : AlgebraicClosure k) :
    x ∈ Set.range (algebraMap k (AlgebraicClosure k)) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) x = x := by
  constructor
  · rintro ⟨a, rfl⟩
    simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    rw [← map_pow, FiniteField.pow_card]
  · intro hx
    have hxpow : x ^ Fintype.card k = x := by
      simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] using hx
    let p : k[X] := X ^ Fintype.card k - X
    have hpne : p ≠ 0 := by
      exact FiniteField.X_pow_card_sub_X_ne_zero Fintype.one_lt_card
    have hxroot : x ∈ p.rootSet (AlgebraicClosure k) := by
      rw [Polynomial.mem_rootSet_of_ne hpne]
      simp [p, hxpow]
    have hsplits : (p.map (algebraMap k k)).Splits := by
      simpa only [p] using (FiniteField.isSplittingField_sub k k).splits
    have himage := hsplits.image_rootSet
      (Algebra.ofId k (AlgebraicClosure k))
    rw [← himage] at hxroot
    rcases hxroot with ⟨a, _ha, hax⟩
    exact ⟨a, hax⟩

/-- The compact image of the assembled Frobenius map, as a closed subgroup
of the absolute Galois group. -/
noncomputable def residueAbsoluteFrobeniusRange :
    ClosedSubgroup (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) where
  toSubgroup :=
    (residueAbsoluteFrobenius k (AlgebraicClosure k)).toMonoidHom.range
  isClosed' := by
    change IsClosed
      (Set.range (residueAbsoluteFrobenius k (AlgebraicClosure k)))
    exact (isCompact_range
      (residueAbsoluteFrobenius k
        (AlgebraicClosure k)).continuous_toFun).isClosed

/-- The compact Frobenius image fixes no elements beyond the base finite
field. -/
theorem fixedField_residueAbsoluteFrobeniusRange :
    IntermediateField.fixedField
        (residueAbsoluteFrobeniusRange k).toSubgroup = ⊥ := by
  apply le_antisymm
  · intro x hx
    have hfrobenius_mem :
        FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) ∈
          residueAbsoluteFrobeniusRange k := by
      change FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k) ∈
        (residueAbsoluteFrobenius k
          (AlgebraicClosure k)).toMonoidHom.range
      exact ⟨Multiplicative.ofAdd (1 : ZHat),
        residueAbsoluteFrobenius_one k (AlgebraicClosure k)⟩
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxFrobenius := hx
      (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))
      hfrobenius_mem
    rw [IntermediateField.mem_bot]
    exact (mem_range_algebraMap_iff_frobenius_fixed k x).mpr hxFrobenius
  · exact bot_le

/-- The closed Frobenius image is the whole absolute Galois group. -/
theorem residueAbsoluteFrobeniusRange_eq_top :
    (residueAbsoluteFrobeniusRange k).toSubgroup = ⊤ := by
  have hfixed := InfiniteGalois.fixingSubgroup_fixedField
    (residueAbsoluteFrobeniusRange k)
  rw [fixedField_residueAbsoluteFrobeniusRange,
    IntermediateField.fixingSubgroup_bot] at hfixed
  exact hfixed.symm

/-- The assembled Frobenius map onto the absolute Galois group of a finite
field is surjective. -/
theorem residueAbsoluteFrobenius_algebraicClosure_surjective :
    Function.Surjective
      (residueAbsoluteFrobenius k (AlgebraicClosure k)) := by
  intro sigma
  have hsigma : sigma ∈ (residueAbsoluteFrobeniusRange k).toSubgroup := by
    rw [residueAbsoluteFrobeniusRange_eq_top]
    exact Subgroup.mem_top sigma
  exact hsigma

/-- The Frobenius parameter map is a bijection for the algebraic closure of
a finite field. -/
theorem residueAbsoluteFrobenius_algebraicClosure_bijective :
    Function.Bijective
      (residueAbsoluteFrobenius k (AlgebraicClosure k)) :=
  ⟨residueAbsoluteFrobenius_algebraicClosure_injective k,
    residueAbsoluteFrobenius_algebraicClosure_surjective k⟩

/-- The underlying multiplicative equivalence between profinite integers and
the absolute Galois group of a finite field. -/
noncomputable def residueAbsoluteFrobeniusMulEquiv :
    ZHatMul ≃* Field.absoluteGaloisGroup k :=
  MulEquiv.ofBijective
    (residueAbsoluteFrobenius k (AlgebraicClosure k)).toMonoidHom
    (residueAbsoluteFrobenius_algebraicClosure_bijective k)

/-- Arithmetic Frobenius gives a topological group equivalence
`ℤ̂ ≃ Gal(k̄/k)`. -/
noncomputable def residueAbsoluteFrobeniusEquiv :
    ZHatMul ≃ₜ* Field.absoluteGaloisGroup k where
  toMulEquiv := residueAbsoluteFrobeniusMulEquiv k
  continuous_toFun :=
    (residueAbsoluteFrobenius k
      (AlgebraicClosure k)).continuous_toFun
  continuous_invFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (residueAbsoluteFrobeniusMulEquiv k).toEquiv)
      (residueAbsoluteFrobenius k
        (AlgebraicClosure k)).continuous_toFun

/-- **Finite local reciprocity, absolute residue degree.**  The inverse of arithmetic
Frobenius coordinates, as a continuous surjective homomorphism
`Gal(k̄/k) → ℤ̂`. -/
noncomputable def residueAbsoluteDegree :
    Field.absoluteGaloisGroup k →ₜ* ZHatMul :=
  ContinuousMonoidHom.toContinuousMonoidHom
    (residueAbsoluteFrobeniusEquiv k).symm

/-- The degree map is normalized by sending arithmetic Frobenius to `1`. -/
@[simp]
theorem residueAbsoluteDegree_frobenius :
    residueAbsoluteDegree k
        (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)) =
      Multiplicative.ofAdd (1 : ZHat) := by
  apply (residueAbsoluteFrobeniusEquiv k).injective
  change (residueAbsoluteFrobeniusEquiv k)
      ((residueAbsoluteFrobeniusEquiv k).symm
        (FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))) =
    (residueAbsoluteFrobeniusEquiv k)
      (Multiplicative.ofAdd (1 : ZHat))
  exact ((residueAbsoluteFrobeniusEquiv k).apply_symm_apply
    (show Field.absoluteGaloisGroup k from
      FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))).trans
    (residueAbsoluteFrobenius_one k (AlgebraicClosure k)).symm

/-- On every finite Galois residue subextension, the absolute degree of an
automorphism is exactly its canonical Frobenius exponent.  This is the
finite-coordinate compatibility needed when the residue degree map is pulled
back to the absolute Galois group of a local field. -/
theorem finiteResidueFrobeniusIntermediate_residueAbsoluteDegree
    (sigma : Field.absoluteGaloisGroup k)
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k)) :
    finiteResidueFrobeniusIntermediate k (AlgebraicClosure k) E
        (residueAbsoluteDegree k sigma) =
      AlgEquiv.restrictNormalHom E sigma := by
  calc
    finiteResidueFrobeniusIntermediate k (AlgebraicClosure k) E
        (residueAbsoluteDegree k sigma) =
        AlgEquiv.restrictNormalHom E
          (residueAbsoluteFrobenius k (AlgebraicClosure k)
            (residueAbsoluteDegree k sigma)) :=
      (restrictNormalHom_residueAbsoluteFrobenius
        (k := k) (Omega := AlgebraicClosure k)
        (z := residueAbsoluteDegree k sigma) E).symm
    _ = AlgEquiv.restrictNormalHom E sigma := by
      exact congrArg (AlgEquiv.restrictNormalHom E)
        ((residueAbsoluteFrobeniusEquiv k).apply_symm_apply sigma)

/-- Coordinate form of
`finiteResidueFrobeniusIntermediate_residueAbsoluteDegree`: reducing the
absolute degree modulo `[E:k]` and exponentiating arithmetic Frobenius gives
the actual restriction of the automorphism to `E`. -/
theorem finiteResidueFrobeniusExponentHom_degree_coordinate
    (sigma : Field.absoluteGaloisGroup k)
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k)) :
    letI : Finite E := Module.finite_of_finite k
    finiteResidueFrobeniusExponentHom k E
        (Multiplicative.ofAdd
          (zHatReduction (Module.finrank k E) Module.finrank_pos
            (residueAbsoluteDegree k sigma).toAdd)) =
      AlgEquiv.restrictNormalHom E sigma := by
  let : Finite E := Module.finite_of_finite k
  exact finiteResidueFrobeniusIntermediate_residueAbsoluteDegree k sigma E

/-- Equivalently, the inverse finite Frobenius coordinate of a restriction
is the reduction of the absolute degree modulo the residue extension degree. -/
theorem finiteResidueFrobeniusExponentEquiv_symm_restrict
    (sigma : Field.absoluteGaloisGroup k)
    (E : FiniteGaloisIntermediateField k (AlgebraicClosure k)) :
    letI : Finite E := Module.finite_of_finite k
    (finiteResidueFrobeniusExponentEquiv k E).symm
        (AlgEquiv.restrictNormalHom E sigma) =
      Multiplicative.ofAdd
        (zHatReduction (Module.finrank k E) Module.finrank_pos
          (residueAbsoluteDegree k sigma).toAdd) := by
  let : Finite E := Module.finite_of_finite k
  apply (finiteResidueFrobeniusExponentEquiv k E).injective
  rw [(finiteResidueFrobeniusExponentEquiv k E).apply_symm_apply]
  exact (finiteResidueFrobeniusExponentHom_degree_coordinate k sigma E).symm

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.SeparableNormProduct
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Separable field norms as products of embeddings

For a finite separable extension, the field norm becomes the product over all
base-field embeddings after mapping into a separably closed ambient field.
The ambient field need not be a normal extension of the base field.
-/

noncomputable section

open scoped BigOperators

namespace LocalClassFieldTheory

noncomputable local instance finiteSeparableAlgHomFintypeForNormProduct
    {k E T : Type} [Field k] [Field E] [Field T]
    [Algebra k E] [Algebra k T]
    [FiniteDimensional k E] [Algebra.IsSeparable k E] :
    Fintype (E →ₐ[k] T) :=
  PowerBasis.AlgHom.fintype (Field.powerBasisOfFiniteOfSeparable k E)

/-- The embeddings of a finite separable tower above a power-basis generator
split into embeddings of the lower field and their extensions. -/
theorem prod_embeddings_algebraMap_powerBasisGen_eq
    (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsSepClosed Ω]
    {L E : Type} [Field L] [Field E]
    [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    [FiniteDimensional k L] [Algebra.IsSeparable k L]
    [Algebra.IsSeparable k E] [FiniteDimensional k E]
    (pb : PowerBasis k L) :
    ∏ σ : E →ₐ[k] Ω, σ (algebraMap L E pb.gen) =
      ((@Finset.univ (L →ₐ[k] Ω) (PowerBasis.AlgHom.fintype pb)).prod
        (fun σ => σ pb.gen)) ^ Module.finrank L E := by
  have : FiniteDimensional L E := FiniteDimensional.right k L E
  have : Algebra.IsSeparable L E :=
    Algebra.isSeparable_tower_top_of_isSeparable k L E
  let : Fintype (L →ₐ[k] Ω) := PowerBasis.AlgHom.fintype pb
  rw [Fintype.prod_equiv algHomEquivSigma
    (fun σ : E →ₐ[k] Ω => σ (algebraMap L E pb.gen))
    (fun σ => σ.1 pb.gen)]
  rw [← Finset.univ_sigma_univ, Finset.prod_sigma, ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun σ _ => ?_
    let : Algebra L Ω := σ.toRingHom.toAlgebra
    simp_rw [Finset.prod_const]
    congr
    rw [Finset.card_univ, Fintype.card_eq_nat_card]
    exact AlgHom.natCard_of_splits L E Ω (fun x =>
      IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable L x))
  · intro σ
    change σ (algebraMap L E pb.gen) =
      (σ.comp (IsScalarTower.toAlgHom k L E)) pb.gen
    exact (AlgHom.comp_apply σ (IsScalarTower.toAlgHom k L E) pb.gen).symm

/-- Mapping the norm of an element of a finite separable extension into a
separably closed field gives the product of all base-field embeddings. -/
theorem algebraMap_norm_eq_prod_embeddings_of_isSepClosed
    (k Ω E : Type) [Field k] [Field Ω] [Field E]
    [Algebra k Ω] [IsSepClosed Ω] [Algebra k E]
    [FiniteDimensional k E] [Algebra.IsSeparable k E]
    (x : E) :
    algebraMap k Ω (Algebra.norm k x) = ∏ σ : E →ₐ[k] Ω, σ x := by
  have hx := Algebra.IsSeparable.isIntegral k x
  let : Algebra.IsSeparable k
      (IntermediateField.adjoin k ({x} : Set E)) :=
    Algebra.isSeparable_tower_bot_of_isSeparable k
      (IntermediateField.adjoin k ({x} : Set E)) E
  rw [Algebra.norm_eq_norm_adjoin k x, map_pow,
    ← IntermediateField.adjoin.powerBasis_gen hx,
    Algebra.norm_eq_prod_embeddings_gen Ω
      (IntermediateField.adjoin.powerBasis hx)
      (IsSepClosed.splits_codomain _
        (Algebra.IsSeparable.isSeparable k
          (IntermediateField.adjoin.powerBasis hx).gen))]
  · simpa only [IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.AdjoinSimple.algebraMap_gen] using
      (prod_embeddings_algebraMap_powerBasisGen_eq
        (L := IntermediateField.adjoin k ({x} : Set E)) (E := E)
        k Ω (IntermediateField.adjoin.powerBasis hx)).symm
  · exact Algebra.IsSeparable.isSeparable k _

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.UnramifiedNormSubgroup
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Unramified norm subgroups

For a nonarchimedean local field, the norm subgroup of an unramified
extension of degree n is characterized by divisibility of the normalized
valuation by n. This file packages that subgroup, its quotient map, and
the canonical identification of the quotient with ZMod n.
-/

noncomputable section

universe u

namespace LocalClassFieldTheory

/-- The normalized valuation map reduced modulo a positive or zero degree n. -/
noncomputable def valuationModDegree (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) :
    Additive Kˣ →+ ZMod n :=
  (Int.castAddHom (ZMod n)).comp (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K)

/-- Evaluates the normalized valuation map after reduction modulo `n`. -/
@[simp]
theorem valuationModDegree_apply (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) (x : Additive Kˣ) :
    valuationModDegree K n x =
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K x : ZMod n) :=
  rfl

/-- The normalized valuation remains surjective after reduction modulo `n`. -/
theorem valuationModDegree_surjective (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) :
    Function.Surjective (valuationModDegree K n) := by
  intro z
  rcases ZMod.intCast_surjective z with ⟨m, rfl⟩
  rcases LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_surjective K m with ⟨x, hx⟩
  exact ⟨x, by simp [hx]⟩

/-- A reduced valuation vanishes exactly when `n` divides the original valuation. -/
theorem valuationModDegree_eq_zero_iff_dvd (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) (x : Additive Kˣ) :
    valuationModDegree K n x = 0 ↔
      (n : Int) ∣ LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K x := by
  rw [valuationModDegree_apply]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd
    (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K x) n

/-- Two reduced valuations agree exactly when `n` divides their difference. -/
theorem valuationModDegree_eq_iff_dvd_sub (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) (x y : Additive Kˣ) :
    valuationModDegree K n x = valuationModDegree K n y ↔
      (n : Int) ∣
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K x -
          LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K y := by
  rw [← sub_eq_zero, ← map_sub, valuationModDegree_eq_zero_iff_dvd, map_sub]

/-- Multiplicative form of the normalized valuation map modulo a degree. -/
noncomputable def valuationModDegreeMulHom (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) :
    Kˣ →* Multiplicative (ZMod n) :=
  AddMonoidHom.toMultiplicativeRight (valuationModDegree K n)

/-- Evaluates the multiplicative form of the valuation-modulo-degree map. -/
@[simp]
theorem valuationModDegreeMulHom_apply (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) (x : Kˣ) :
    valuationModDegreeMulHom K n x =
      Multiplicative.ofAdd
        (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) : ZMod n) :=
  rfl

/-- The multiplicative valuation-modulo-degree map is surjective. -/
theorem valuationModDegreeMulHom_surjective (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) :
    Function.Surjective (valuationModDegreeMulHom K n) := by
  intro z
  rcases valuationModDegree_surjective K n (Multiplicative.toAdd z) with ⟨x, hx⟩
  refine ⟨Additive.toMul x, ?_⟩
  apply Multiplicative.toAdd.injective
  simpa using hx

/-- A unit maps to one exactly when its valuation is divisible by `n`. -/
theorem valuationModDegreeMulHom_eq_one_iff_dvd (K : Type u) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) (x : Kˣ) :
    valuationModDegreeMulHom K n x = 1 ↔
      (n : Int) ∣
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) := by
  change valuationModDegree K n (Additive.ofMul x) = 0 ↔ _
  exact valuationModDegree_eq_zero_iff_dvd K n (Additive.ofMul x)

/-- Two units have the same image exactly when `n` divides their valuation difference. -/
theorem valuationModDegreeMulHom_eq_iff_dvd_sub (K : Type u) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) (x y : Kˣ) :
    valuationModDegreeMulHom K n x = valuationModDegreeMulHom K n y ↔
      (n : Int) ∣
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) -
          LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul y) := by
  change valuationModDegree K n (Additive.ofMul x) =
      valuationModDegree K n (Additive.ofMul y) ↔ _
  exact valuationModDegree_eq_iff_dvd_sub K n (Additive.ofMul x) (Additive.ofMul y)

/-- The unramified norm subgroup of degree `n`: field units whose normalized
valuation lies in `nℤ`. -/
def unramifiedNormSubgroup (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) : Subgroup Kˣ where
  carrier := {x | (n : Int) ∣
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x)}
  one_mem' := by
    change (n : Int) ∣
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul (1 : Kˣ))
    rw [show Additive.ofMul (1 : Kˣ) = 0 by rfl, map_zero]
    exact dvd_zero (n : Int)
  mul_mem' := by
    intro x y hx hy
    change (n : Int) ∣
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul (x * y))
    rw [show Additive.ofMul (x * y) = Additive.ofMul x + Additive.ofMul y by rfl,
      map_add]
    exact dvd_add hx hy
  inv_mem' := by
    intro x hx
    change (n : Int) ∣
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x⁻¹)
    rw [show Additive.ofMul x⁻¹ = -Additive.ofMul x by rfl, map_neg]
    exact dvd_neg.mpr hx

/-- Characterizes the unramified norm subgroup by divisibility of the normalized valuation. -/
theorem mem_unramifiedNormSubgroup_iff (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) (x : Kˣ) :
    x ∈ unramifiedNormSubgroup K n ↔
      (n : Int) ∣ LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) :=
  Iff.rfl

/-- The quotient map from field units to degree-`n` unramified norm classes. -/
def unramifiedNormClass (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) :
    Kˣ →* Kˣ ⧸ unramifiedNormSubgroup K n :=
  QuotientGroup.mk' (unramifiedNormSubgroup K n)

/-- Every unramified norm class is represented by a field unit. -/
theorem unramifiedNormClass_surjective (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) :
    Function.Surjective (unramifiedNormClass K n) :=
  QuotientGroup.mk'_surjective (unramifiedNormSubgroup K n)

/-- The kernel of the quotient map is the unramified norm subgroup. -/
theorem unramifiedNormClass_ker (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Nat) :
    MonoidHom.ker (unramifiedNormClass K n) =
      unramifiedNormSubgroup K n :=
  QuotientGroup.ker_mk' (N := unramifiedNormSubgroup K n)

/-- A unit has trivial norm class exactly when its valuation is divisible by the degree. -/
theorem unramifiedNormClass_eq_one_iff (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) (x : Kˣ) :
    unramifiedNormClass K n x = 1 ↔
      (n : Int) ∣ LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) := by
  exact (QuotientGroup.eq_one_iff (N := unramifiedNormSubgroup K n) x).trans
    (mem_unramifiedNormSubgroup_iff K n x)

/-- A unit has trivial norm class exactly when it belongs to the unramified norm subgroup. -/
theorem unramifiedNormClass_eq_one_iff_mem (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) (x : Kˣ) :
    unramifiedNormClass K n x = 1 ↔ x ∈ unramifiedNormSubgroup K n := by
  rw [unramifiedNormClass_eq_one_iff, mem_unramifiedNormSubgroup_iff]

/-- The unramified norm subgroup is the kernel of the multiplicative reduced valuation. -/
theorem unramifiedNormSubgroup_eq_ker_valuationModDegreeMulHom (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) :
    MonoidHom.ker (valuationModDegreeMulHom K n) = unramifiedNormSubgroup K n := by
  ext x
  rw [MonoidHom.mem_ker, mem_unramifiedNormSubgroup_iff,
    valuationModDegreeMulHom_eq_one_iff_dvd]

/-- Membership in the unramified norm subgroup is detected by the reduced valuation. -/
theorem mem_unramifiedNormSubgroup_iff_valuationModDegreeMulHom_eq_one
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : Nat) (x : Kˣ) :
    x ∈ unramifiedNormSubgroup K n ↔ valuationModDegreeMulHom K n x = 1 := by
  rw [mem_unramifiedNormSubgroup_iff, valuationModDegreeMulHom_eq_one_iff_dvd]

/-- The valuation quotient model
`Kˣ / {x | n ∣ v(x)} ≃ Z/nZ`, in multiplicative notation. -/
noncomputable def unramifiedNormQuotientEquivZMod (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) :
    Kˣ ⧸ unramifiedNormSubgroup K n ≃* Multiplicative (ZMod n) :=
  (QuotientGroup.quotientMulEquivOfEq
    (unramifiedNormSubgroup_eq_ker_valuationModDegreeMulHom K n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (valuationModDegreeMulHom K n)
      (valuationModDegreeMulHom_surjective K n))

/-- The quotient equivalence sends a unit class to its valuation modulo the degree. -/
@[simp]
theorem unramifiedNormQuotientEquivZMod_mk (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) (x : Kˣ) :
    unramifiedNormQuotientEquivZMod K n (QuotientGroup.mk x) =
      valuationModDegreeMulHom K n x := by
  simp only [unramifiedNormQuotientEquivZMod, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  rw [QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply,
    QuotientGroup.kerLift_mk]

/-- Cardinality of the valuation quotient for arbitrary `n`.  This statement
remains meaningful at `n = 0`, when `ZMod 0` and the quotient are infinite. -/
theorem unramifiedNormQuotient_cardinal_eq_zmod (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) :
    Cardinal.mk (Kˣ ⧸ unramifiedNormSubgroup K n) =
      Cardinal.lift (Cardinal.mk (ZMod n)) := by
  simpa only [Cardinal.lift_id'] using Cardinal.mk_congr_lift
    ((unramifiedNormQuotientEquivZMod K n).toEquiv.trans
      (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n))

/-- A nonzero valuation modulus gives a finite norm quotient. -/
noncomputable instance finiteUnramifiedNormQuotient (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) [NeZero n] : Finite (Kˣ ⧸ unramifiedNormSubgroup K n) :=
  Finite.of_equiv (Multiplicative (ZMod n))
    (unramifiedNormQuotientEquivZMod K n).symm.toEquiv

/-- For nonzero degree, the unramified norm quotient has cardinality equal to that degree. -/
theorem unramifiedNormQuotient_card_eq_degree (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) [NeZero n] :
    Nat.card (Kˣ ⧸ unramifiedNormSubgroup K n) = n := by
  calc
    Nat.card (Kˣ ⧸ unramifiedNormSubgroup K n) =
        Nat.card (Multiplicative (ZMod n)) :=
      Nat.card_congr (unramifiedNormQuotientEquivZMod K n).toEquiv
    _ = Nat.card (ZMod n) := Nat.card_congr Multiplicative.toAdd
    _ = n := Nat.card_zmod n

/-- Two units define the same norm class exactly when the degree divides their valuation difference. -/
theorem unramifiedNormClass_eq_iff (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) (x y : Kˣ) :
    unramifiedNormClass K n x =
        unramifiedNormClass K n y ↔
      (n : Int) ∣
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) -
          LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul y) := by
  change (QuotientGroup.mk x : Kˣ ⧸ unramifiedNormSubgroup K n) =
      QuotientGroup.mk y ↔ _
  constructor
  · intro h
    have hmap := congrArg (unramifiedNormQuotientEquivZMod K n) h
    rw [unramifiedNormQuotientEquivZMod_mk,
      unramifiedNormQuotientEquivZMod_mk] at hmap
    exact (valuationModDegreeMulHom_eq_iff_dvd_sub K n x y).1 hmap
  · intro h
    apply (unramifiedNormQuotientEquivZMod K n).injective
    rw [unramifiedNormQuotientEquivZMod_mk,
      unramifiedNormQuotientEquivZMod_mk]
    exact (valuationModDegreeMulHom_eq_iff_dvd_sub K n x y).2 h

/-- The quotient images agree exactly when the reduced valuation difference vanishes. -/
theorem unramifiedNormQuotientEquivZMod_eq_iff_valuation_sub_eq_zero (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (n : Nat) (x y : Kˣ) :
    unramifiedNormQuotientEquivZMod K n
        (unramifiedNormClass K n x) =
        unramifiedNormQuotientEquivZMod K n
          (unramifiedNormClass K n y) ↔
      ((LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) -
          LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul y) : Int) :
        ZMod n) = 0 := by
  change unramifiedNormQuotientEquivZMod K n
        (QuotientGroup.mk x : Kˣ ⧸ unramifiedNormSubgroup K n) =
        unramifiedNormQuotientEquivZMod K n
          (QuotientGroup.mk y : Kˣ ⧸ unramifiedNormSubgroup K n) ↔ _
  rw [unramifiedNormQuotientEquivZMod_mk,
    unramifiedNormQuotientEquivZMod_mk, valuationModDegreeMulHom_apply,
    valuationModDegreeMulHom_apply]
  change
    (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) : ZMod n) =
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul y) : ZMod n) ↔
    ((LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) -
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul y) : Int) :
      ZMod n) = 0
  rw [Int.cast_sub, sub_eq_zero]


end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Unramified.Uniformizer
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Actual unramified norm quotient uniformizer

This file connects the real valuation quotient
`Kˣ / unramifiedNormSubgroup K n` from `NormSubgroup` with the chosen
inverse DVR uniformizer from `IdealQuotients`.  This is the unramified norm calculation
uniformizer side of the local reciprocity construction, kept below
`NormSubgroup` to avoid importing the chosen-uniformizer layer into the generic
valuation quotient API.
-/

noncomputable section

universe u

namespace LocalClassFieldTheory


open scoped ValuativeRel
open LocalFieldTheory

/-- the unramified norm calculation, valuation-quotient side: the chosen inverse prime
element has normalized value `1`, hence its class maps to `1 : ZMod n`.
This is the uniformizer-side source matching the normalized Frobenius model. -/
theorem unramifiedNormQuotientEquivZMod_inverseIntegerRingUniformizerFieldUnit
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : Nat) :
    unramifiedNormQuotientEquivZMod K n
        (QuotientGroup.mk (inverseIntegerRingUniformizerFieldUnit K) :
          Kˣ ⧸ unramifiedNormSubgroup K n) =
      Multiplicative.ofAdd (1 : ZMod n) := by
  rw [unramifiedNormQuotientEquivZMod_mk, valuationModDegreeMulHom_apply,
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
    v_inverseIntegerRingUniformizerFieldUnit]
  simp

/-- Powers of the chosen inverse prime element in the valuation quotient. -/
theorem unramifiedNormQuotientEquivZMod_inverseIntegerRingUniformizerFieldUnit_zpow
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : Nat) (m : Int) :
    unramifiedNormQuotientEquivZMod K n
        ((QuotientGroup.mk (inverseIntegerRingUniformizerFieldUnit K) :
          Kˣ ⧸ unramifiedNormSubgroup K n) ^ m) =
      Multiplicative.ofAdd (m : ZMod n) := by
  rw [map_zpow,
    unramifiedNormQuotientEquivZMod_inverseIntegerRingUniformizerFieldUnit]
  rw [← ofAdd_zsmul]
  simp [zsmul_eq_mul]

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.TopologicalAbelianizationCongr
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Functoriality of topological abelianization under equivalence

A continuous multiplicative equivalence carries the closure of the
commutator subgroup onto the corresponding closure.  It therefore descends
to a continuous multiplicative equivalence of topological abelianizations.
-/

noncomputable section

namespace LocalClassFieldTheory

universe u v

variable {G : Type u} {H : Type v}
  [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

 theorem topologicalCommutatorClosure_le_comap
    (e : G ≃ₜ* H) :
    (commutator G).topologicalClosure ≤
      (commutator H).topologicalClosure.comap
        e.toMulEquiv.toMonoidHom := by
  apply Subgroup.topologicalClosure_minimal
  · intro x hx
    change e x ∈ (commutator H).topologicalClosure
    apply Subgroup.le_topologicalClosure
    have hmap :
        (commutator G).map e.toMulEquiv.toMonoidHom =
          commutator H := by
      rw [map_commutator_eq]
      have hrange : e.toMulEquiv.toMonoidHom.range = ⊤ :=
        MonoidHom.range_eq_top.mpr e.surjective
      rw [hrange]
      rfl
    rw [← hmap]
    exact Subgroup.mem_map_of_mem e.toMulEquiv.toMonoidHom hx
  · exact (Subgroup.isClosed_topologicalClosure _).preimage e.continuous

 def topologicalAbelianizationMap (e : G ≃ₜ* H) :
    TopologicalAbelianization G →* TopologicalAbelianization H :=
  QuotientGroup.map
    (commutator G).topologicalClosure
    (commutator H).topologicalClosure
    e.toMulEquiv.toMonoidHom
    (topologicalCommutatorClosure_le_comap e)

@[simp]
private theorem topologicalAbelianizationMap_mk
    (e : G ≃ₜ* H) (x : G) :
    topologicalAbelianizationMap e (QuotientGroup.mk x) =
      QuotientGroup.mk (e x) :=
  rfl

 theorem topologicalAbelianizationMap_continuous
    (e : G ≃ₜ* H) :
    Continuous (topologicalAbelianizationMap e) := by
  apply (QuotientGroup.isQuotientMap_mk
    (commutator G).topologicalClosure).continuous_iff.2
  change Continuous (QuotientGroup.mk ∘ e.toHomeomorph)
  exact QuotientGroup.continuous_mk.comp e.continuous

 def topologicalAbelianizationMulEquiv (e : G ≃ₜ* H) :
    TopologicalAbelianization G ≃* TopologicalAbelianization H where
  toFun := topologicalAbelianizationMap e
  invFun := topologicalAbelianizationMap e.symm
  left_inv q := by
    refine q.inductionOn' ?_
    intro x
    simp
  right_inv q := by
    refine q.inductionOn' ?_
    intro x
    simp
  map_mul' x y := map_mul (topologicalAbelianizationMap e) x y

/-- A continuous multiplicative equivalence induces the canonical
continuous multiplicative equivalence of topological abelianizations. -/
noncomputable def topologicalAbelianizationCongr (e : G ≃ₜ* H) :
    TopologicalAbelianization G ≃ₜ* TopologicalAbelianization H :=
  { topologicalAbelianizationMulEquiv e with
    continuous_toFun := topologicalAbelianizationMap_continuous e
    continuous_invFun := topologicalAbelianizationMap_continuous e.symm }

/-- States the theorem `topologicalAbelianizationCongr_mk`. -/
@[simp]
theorem topologicalAbelianizationCongr_mk
    (e : G ≃ₜ* H) (x : G) :
    topologicalAbelianizationCongr e (QuotientGroup.mk x) =
      QuotientGroup.mk (e x) :=
  rfl

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FiniteAbelianFamilyRigidity
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Rigidity from a cyclic quotient and subgroup data

A finite abelian quotient is determined by its action on all intermediate
subgroups together with its action on a sufficiently large cyclic quotient.
The group-theoretic statement below isolates the part of uniqueness of a
coherent local Artin family that does not involve fields or valuations.
-/

namespace LocalClassFieldTheory

/-- Two homomorphisms into an abelian group coincide if every subgroup
containing a value of the first also contains the corresponding value of the
second, and if they agree after passage to a cyclic quotient whose generator
order annihilates the target. In the local Artin application the cyclic
quotient is supplied by an unramified extension. -/
theorem monoidHom_ext_of_cyclic_quotient_and_subgroups
    {A G C : Type*} [Group A] [Group G] [Group C]
    (f g : A →* G) (β : G →* C) (u : A)
    (hgenerator : Subgroup.zpowers (β (f u)) = ⊤)
    (hexponent : ∀ z : G, z ^ orderOf (β (f u)) = 1)
    (hsubgroups : ∀ (S : Subgroup G) (x : A), f x ∈ S → g x ∈ S)
    (hquotient : ∀ x : A, β (g x) = β (f x)) :
    f = g := by
  have hfix (x : A) (hx : β (f x) = β (f u)) : g x = f x := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
      (hsubgroups (Subgroup.zpowers (f x)) x (Subgroup.mem_zpowers (f x)))
    have hpow : (β (f u)) ^ k = (β (f u)) ^ (1 : ℤ) := by
      calc
        (β (f u)) ^ k = (β (f x)) ^ k := by rw [hx]
        _ = β ((f x) ^ k) := (map_zpow β (f x) k).symm
        _ = β (g x) := congrArg β hk
        _ = β (f x) := hquotient x
        _ = β (f u) := hx
        _ = (β (f u)) ^ (1 : ℤ) := (zpow_one _).symm
    have hmod : k ≡ 1 [ZMOD orderOf (β (f u))] :=
      (zpow_eq_zpow_iff_modEq).mp hpow
    have hdiv : (orderOf (f x) : ℤ) ∣ k - 1 :=
      (Int.natCast_dvd_natCast.mpr
        (orderOf_dvd_of_pow_eq_one (hexponent (f x)))).trans hmod.symm.dvd
    calc
      g x = (f x) ^ k := hk.symm
      _ = (f x) ^ (1 : ℤ) := (orderOf_dvd_sub_iff_zpow_eq_zpow).mp hdiv
      _ = f x := zpow_one _
  have hu : g u = f u := hfix u rfl
  apply MonoidHom.ext
  intro x
  have hxmem : β (f x) ∈ Subgroup.zpowers (β (f u)) := by
    rw [hgenerator]
    exact Subgroup.mem_top _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hxmem
  have hy : β (f (x * u ^ (1 - m))) = β (f u) := by
    calc
      β (f (x * u ^ (1 - m))) =
          β (f x) * (β (f u)) ^ (1 - m) := by
            rw [map_mul, map_zpow, map_mul, map_zpow]
      _ = (β (f u)) ^ m * (β (f u)) ^ (1 - m) := by rw [hm]
      _ = (β (f u)) ^ (m + (1 - m)) := (zpow_add ..).symm
      _ = β (f u) := by
        have hsum : m + (1 - m) = (1 : ℤ) := by omega
        rw [hsum, zpow_one]
  have hxy : g x * (f u) ^ (1 - m) = f x * (f u) ^ (1 - m) := by
    simpa only [map_mul, map_zpow, hu] using hfix (x * u ^ (1 - m)) hy
  exact (mul_right_cancel hxy).symm

end LocalClassFieldTheory

end
