-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0023
public import DZ436.P0022
public import DZ436.P0006
public import DZ436.P0019
public import DZ436.P0014
public import DZ436.P0015
public import DZ436.P0040
public import DZ436.P0027
public import DZ436.P0017
public import DZ436.P0044
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Sets.Opens
public import DZ436.P0046
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import DZ436.P0025

@[expose] public section

-- Begin source: ValuedFieldTheory.Ramification.GaloisValuation.AbsoluteGalois.FiniteLevelValuationRestriction
section











































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








































set_option autoImplicit false

namespace RamificationTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.HenselianDVF

/-!
# Finite-level valuation restriction for absolute Galois arguments

This file isolates the valuation-restriction and separable-power lemmas
used to pass from absolute Galois questions to finite intermediate fields.
-/

noncomputable section

universe u v w z

namespace ValuationSubring

variable {K : Type u} [Field K] (A : ValuationSubring K)

/-- Membership in a valuation subring is detected by any positive natural
power.

This is useful in absolute arguments: after moving an element into a finite
separable level only after taking a positive power, valuation-subring
membership can be pulled back to the original element. -/
theorem mem_iff_pow_mem (x : K) {n : ℕ} (hn : 0 < n) :
    x ∈ A ↔ x ^ n ∈ A := by
  constructor
  · intro hx
    exact A.toSubring.pow_mem hx n
  · intro hxpow
    induction n with
    | zero =>
        cases hn
    | succ n ih =>
        by_cases hn0 : n = 0
        · simpa [hn0] using hxpow
        · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
          by_cases hx0 : x = 0
          · simp [hx0]
          rcases A.mem_or_inv_mem x with hx | hxinv
          · exact hx
          · have hxpred : x ^ n ∈ A := by
              have hmul : x ^ (n + 1) * x⁻¹ ∈ A :=
                A.mul_mem _ _ hxpow hxinv
              have hpow : x ^ (n + 1) * x⁻¹ = x ^ n := by
                rw [pow_succ, mul_assoc, mul_inv_cancel₀, mul_one]
                exact hx0
              simpa [hpow] using hmul
            exact ih hnpos hxpred

/-- States the theorem `mem_of_pow_mem`. -/
theorem mem_of_pow_mem (x : K) {n : ℕ} (hn : 0 < n) (hx : x ^ n ∈ A) :
    x ∈ A :=
  (mem_iff_pow_mem A x hn).2 hx

/-- States the theorem `pow_mem_iff_mem`. -/
theorem pow_mem_iff_mem (x : K) {n : ℕ} (hn : 0 < n) :
    x ^ n ∈ A ↔ x ∈ A :=
  (mem_iff_pow_mem A x hn).symm

section RestrictIntermediateField

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]

/-- Restrict a valuation subring of an ambient field to an intermediate field. -/
def restrictIntermediateField
    (A : ValuationSubring Ω) (E : IntermediateField K Ω) :
    ValuationSubring E :=
  A.comap (algebraMap E Ω)

/-- States the theorem `restrictIntermediateField_eq_comap`. -/
@[simp] theorem restrictIntermediateField_eq_comap
    (A : ValuationSubring Ω) (E : IntermediateField K Ω) :
    (restrictIntermediateField A E) = A.comap (algebraMap E Ω) :=
  rfl

/-- States the theorem `mem_restrictIntermediateField_iff`. -/
@[simp] theorem mem_restrictIntermediateField_iff
    (A : ValuationSubring Ω) (E : IntermediateField K Ω) (x : E) :
    x ∈ (restrictIntermediateField A E) ↔ (x : Ω) ∈ A :=
  Iff.rfl

/-- States the theorem `restrictIntermediateField_hasExtension`. -/
theorem restrictIntermediateField_hasExtension
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [_root_.Valuation.HasExtension v A.valuation]
    (E : IntermediateField K Ω) :
    _root_.Valuation.HasExtension v ((restrictIntermediateField A E)).valuation := by
  apply _root_.Valuation.HasExtension.ofComapInteger
  ext x
  simp only [Subring.mem_comap, Valuation.mem_integer_iff,
    ValuationSubring.valuation_le_one_iff,
    mem_restrictIntermediateField_iff]
  change algebraMap E Ω (algebraMap K E x) ∈ A ↔ v x ≤ 1
  rw [← IsScalarTower.algebraMap_apply K E Ω x]
  rw [← A.valuation_le_one_iff (algebraMap K Ω x)]
  exact _root_.Valuation.HasExtension.val_map_le_one_iff
    (vR := v) (vA := A.valuation) x

open scoped Pointwise

/-- Membership in the inverse translate is the same as membership after
applying the automorphism. -/
theorem mem_inv_smul_iff_apply_mem
    (A : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (z : Ω) :
    z ∈ σ⁻¹ • A ↔ σ z ∈ A := by
  simpa [AlgEquiv.smul_def] using
    (ValuationSubring.mem_inv_pointwise_smul_iff
      (g := σ) (S := A) (x := z))

/-- Membership in an automorphic translate is membership after applying the
inverse automorphism. -/
theorem mem_smul_valuationSubring_iff
    (A : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (z : Ω) :
    z ∈ σ • A ↔ σ⁻¹ z ∈ A := by
  simpa [AlgEquiv.smul_def] using
    (ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
      (g := σ) (S := A) (x := z))

/-- A `K`-algebra automorphic translate of an extension valuation subring is
again an extension of the base valuation. -/
theorem smul_hasExtension
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [_root_.Valuation.HasExtension v A.valuation]
    (σ : Ω ≃ₐ[K] Ω) :
    _root_.Valuation.HasExtension v (σ • A).valuation := by
  apply _root_.Valuation.HasExtension.ofComapInteger
  ext x
  simp [ValuationSubring.integer_valuation, Valuation.mem_integer_iff]
  rw [Subring.mem_pointwise_smul_iff_inv_smul_mem]
  have hcomm : (σ⁻¹) (algebraMap K Ω x) = algebraMap K Ω x :=
    (σ⁻¹).commutes x
  change (σ⁻¹) (algebraMap K Ω x) ∈ A.toSubring ↔ v x ≤ 1
  rw [hcomm]
  change (algebraMap K Ω x) ∈ A ↔ v x ≤ 1
  rw [← A.valuation_le_one_iff (algebraMap K Ω x)]
  exact _root_.Valuation.HasExtension.val_map_le_one_iff
    (vR := v) (vA := A.valuation) x

/-- Restricting an automorphic translate to an intermediate field preserves
the extension property over the base valuation. -/
theorem restrictIntermediateField_smul_hasExtension
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [_root_.Valuation.HasExtension v A.valuation]
    (σ : Ω ≃ₐ[K] Ω) (E : IntermediateField K Ω) :
    _root_.Valuation.HasExtension v ((restrictIntermediateField (σ • A) E)).valuation := by
  have hσ : _root_.Valuation.HasExtension v (σ • A).valuation :=
    smul_hasExtension v A σ
  exact restrictIntermediateField_hasExtension
    (v := v) (A := σ • A) E

/-- The inverse translate used in absolute Galois stabilization also restricts
to an extension of the base valuation. -/
theorem restrictIntermediateField_inv_smul_hasExtension
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [_root_.Valuation.HasExtension v A.valuation]
    (σ : Ω ≃ₐ[K] Ω) (E : IntermediateField K Ω) :
    _root_.Valuation.HasExtension v ((restrictIntermediateField (σ⁻¹ • A) E)).valuation :=
  restrictIntermediateField_smul_hasExtension v A σ⁻¹ E

/-- Under finite-level uniqueness, the restriction of `A` is equal to the
restriction of its inverse automorphic translate. -/
theorem restrictIntermediateField_eq_inv_smul_restrictIntermediateField_of_unique
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [_root_.Valuation.HasExtension v A.valuation]
    (E : IntermediateField K Ω)
    (huniq :
      ∀ (B : ValuationSubring E)
        [_root_.Valuation.HasExtension v B.valuation],
          (restrictIntermediateField A E) = B)
    (σ : Ω ≃ₐ[K] Ω) :
    (restrictIntermediateField A E) = (restrictIntermediateField (σ⁻¹ • A) E) := by
  have hC : _root_.Valuation.HasExtension v
      ((restrictIntermediateField (σ⁻¹ • A) E)).valuation :=
    restrictIntermediateField_inv_smul_hasExtension v A σ E
  exact huniq ((restrictIntermediateField (σ⁻¹ • A) E))

/-- If the restricted valuation on a finite level is the unique extension of
the base valuation, then every ambient `K`-automorphism preserves membership
in the ambient valuation subring on that level. -/
theorem mem_algEquiv_apply_iff_of_restrictIntermediateField_unique
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [_root_.Valuation.HasExtension v A.valuation]
    (E : IntermediateField K Ω)
    (huniq :
      ∀ (B : ValuationSubring E)
        [_root_.Valuation.HasExtension v B.valuation],
          (restrictIntermediateField A E) = B)
    (σ : Ω ≃ₐ[K] Ω) (x : E) :
    ((x : Ω) ∈ A) ↔ σ (x : Ω) ∈ A := by
  let B : ValuationSubring E := (restrictIntermediateField A E)
  let C : ValuationSubring E := (restrictIntermediateField (σ⁻¹ • A) E)
  have hBC : B = C := by
    simpa [B, C] using
      restrictIntermediateField_eq_inv_smul_restrictIntermediateField_of_unique
        v A E huniq σ
  constructor
  · intro hx
    have hxB : x ∈ B := by
      simpa [B] using hx
    have hxC : x ∈ C := by
      simpa [hBC] using hxB
    have hxInv : (x : Ω) ∈ σ⁻¹ • A := by
      simpa [C] using hxC
    exact (mem_inv_smul_iff_apply_mem A σ (x : Ω)).1 hxInv
  · intro hxσ
    have hxInv : (x : Ω) ∈ σ⁻¹ • A := by
      exact (mem_inv_smul_iff_apply_mem A σ (x : Ω)).2 hxσ
    have hxC : x ∈ C := by
      simpa [C] using hxInv
    have hxB : x ∈ B := by
      simpa [hBC] using hxC
    simpa [B] using hxB

/-- A Henselian-DVF unique-extension package on the finite level supplies the
membership preservation core needed for the absolute power route. -/
theorem mem_algEquiv_apply_iff_of_restrictIntermediateField_henselianUnique
    (base : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, w} K)
    (A : ValuationSubring Ω)
    [_root_.Valuation.HasExtension base.valuation A.valuation]
    (E : IntermediateField K Ω)
    (target : ValuationTheory.DiscreteValuationField.HenselianDVF.{v, z} E)
    (hA : target.valuation.valuationSubring = (restrictIntermediateField A E))
    (huniq :
      HasUniqueValuationExtension.{u, w, v, z, v}
        base target)
    (σ : Ω ≃ₐ[K] Ω) (x : E) :
    ((x : Ω) ∈ A) ↔ σ (x : Ω) ∈ A := by
  refine
    mem_algEquiv_apply_iff_of_restrictIntermediateField_unique
      base.valuation A E ?_ σ x
  intro B hB
  have htarget :
      target.valuation.valuationSubring = B := by
    have hsub :=
      valuationSubring_eq_of_hasUniqueValuationExtension
          base target huniq B.valuation
    simpa [ValuationSubring.valuationSubring_valuation] using hsub
  exact hA.symm.trans htarget

end RestrictIntermediateField

end ValuationSubring

/-- A power of an algebraic element lies in a finite separable intermediate
field.

This packages the standard reduction through the separable closure: an
algebraic extension is purely inseparable over its separable closure, so a
positive power of the element lands in the separable closure, and adjoining
that power gives the finite separable level. -/
theorem exists_finite_separable_intermediate_pow_mem
    {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (z : Ω) :
    ∃ n : ℕ, ∃ E : IntermediateField K Ω,
      0 < n ∧ FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧ z ^ n ∈ E := by
  let S : IntermediateField K Ω := separableClosure K Ω
  let q : ℕ := ringExpChar S
  have hq : 0 < q := by
    dsimp [q, ringExpChar]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
  obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem S q z
  refine ⟨q ^ m, IntermediateField.adjoin K ({z ^ (q ^ m)} : Set Ω),
    pow_pos hq m, ?_, ?_, ?_⟩
  · exact IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K) (z ^ (q ^ m)))
  · have hmem : z ^ (q ^ m) ∈ separableClosure K Ω := by
      have hmem' : algebraMap S Ω y ∈ separableClosure K Ω := by
        simp [S, y.2]
      simpa [hy] using hmem'
    exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
      (F := K) (E := Ω)).2 (mem_separableClosure_iff.1 hmem)
  · exact IntermediateField.mem_adjoin_simple_self K (z ^ (q ^ m))

/-- A positive power of any algebraic element is separable over the base. -/
theorem exists_pow_isSeparable_of_isAlgebraic
    {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (z : Ω) :
    ∃ n : ℕ, 0 < n ∧ IsSeparable K (z ^ n) := by
  obtain ⟨n, E, hn, _hFin, hSep, hzE⟩ :=
    RamificationTheory.exists_finite_separable_intermediate_pow_mem (K := K) z
  let : Algebra.IsSeparable K E := hSep
  exact ⟨n, hn, (mem_separableClosure_iff).1 ((le_separableClosure K Ω E) hzE)⟩


end

end RamificationTheory

end

-- Begin source: ValuedFieldTheory.Ramification.GaloisValuation.AbsoluteGalois.AbsoluteRamification
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace RamificationTheory

open ValuationTheory

/-!
# Absolute Galois ramification

This file develops the decomposition and inertia subgroups of an absolute
Galois group after the finite-level valuation-restriction layer.
-/

noncomputable section

universe u v w z

namespace Field
namespace absoluteGaloisGroup

open scoped Topology Pointwise
open CategoryTheory

section AbsoluteRamification

variable (K : Type u) [Field K]

/-- Absolute Galois automorphisms commute with natural powers in the algebraic
closure. -/
theorem apply_pow
    (σ : Field.absoluteGaloisGroup K) (z : AlgebraicClosure K) (n : ℕ) :
    (show Gal(AlgebraicClosure K / K) from σ) (z ^ n) =
      ((show Gal(AlgebraicClosure K / K) from σ) z) ^ n := by
  exact map_pow (show Gal(AlgebraicClosure K / K) from σ) z n

/-- Provides the instance `absoluteGaloisGroupMulSemiringActionAlgebraicClosure`. -/
noncomputable instance absoluteGaloisGroupMulSemiringActionAlgebraicClosure :
    MulSemiringAction
      (Field.absoluteGaloisGroup K) (AlgebraicClosure K) := by
  change MulSemiringAction
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (AlgebraicClosure K)
  infer_instance

/-- The absolute decomposition subgroup attached to a chosen valuation subring
of the algebraic closure. -/
abbrev decompositionSubgroup
    (A : ValuationSubring (AlgebraicClosure K)) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  A.decompositionSubgroup K

/-- Provides the instance `decompositionSubgroupMulSemiringAction`. -/
instance decompositionSubgroupMulSemiringAction
    (A : ValuationSubring (AlgebraicClosure K)) :
    MulSemiringAction (decompositionSubgroup K A) A := by
  change MulSemiringAction (A.decompositionSubgroup K) A
  infer_instance

/-- The absolute decomposition subgroup is the stabilizer of the chosen
valuation subring. -/
theorem decompositionSubgroup_eq_stabilizer
    (A : ValuationSubring (AlgebraicClosure K)) :
    decompositionSubgroup K A =
      MulAction.stabilizer (Field.absoluteGaloisGroup K) A :=
  rfl

/-- Membership in the absolute decomposition subgroup is stabilization of the
chosen valuation subring. -/
@[simp] theorem mem_decompositionSubgroup_iff
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ decompositionSubgroup K A ↔ σ • A = A := by
  rw [decompositionSubgroup_eq_stabilizer, MulAction.mem_stabilizer_iff]

/-- Absolute decomposition is all of `G_K` exactly when every absolute
automorphism stabilizes the chosen valuation subring. -/
theorem decompositionSubgroup_eq_top_iff_forall_smul_eq
    (A : ValuationSubring (AlgebraicClosure K)) :
    decompositionSubgroup K A = ⊤ ↔
      ∀ σ : Field.absoluteGaloisGroup K, σ • A = A := by
  constructor
  · intro hA σ
    rw [← mem_decompositionSubgroup_iff (K := K) A σ]
    rw [hA]
    exact Subgroup.mem_top σ
  · intro hA
    ext σ
    rw [mem_decompositionSubgroup_iff]
    simp [hA σ]

/-- Route-P core for the absolute decomposition group: if every finite
separable intermediate restriction of the ambient valuation subring is the
unique extension of the base valuation, then the absolute decomposition group
is all of `G_K`.

The proof reduces an arbitrary algebraic element to a positive power in a
finite separable intermediate field, uses finite-level uniqueness there, and
returns to the original element by valuation-subring power membership. -/
theorem decompositionSubgroup_eq_top_of_finite_separable_restrictUnique
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension v A.valuation]
    (huniq :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∀ (B : ValuationSubring E)
            [_root_.Valuation.HasExtension v B.valuation],
              (RamificationTheory.ValuationSubring.restrictIntermediateField A E) = B) :
    decompositionSubgroup K A = ⊤ := by
  have hpres
      (σ : Field.absoluteGaloisGroup K) (z : AlgebraicClosure K) :
      z ∈ A ↔ (show Gal(AlgebraicClosure K / K) from σ) z ∈ A := by
    obtain ⟨n, E, hn, hFin, hSep, hzpowE⟩ :=
      RamificationTheory.exists_finite_separable_intermediate_pow_mem (K := K) z
    let : FiniteDimensional K E := hFin
    let : Algebra.IsSeparable K E := hSep
    let x : E := ⟨z ^ n, hzpowE⟩
    have hlevel :
        ((x : AlgebraicClosure K) ∈ A) ↔
          (show Gal(AlgebraicClosure K / K) from σ)
            (x : AlgebraicClosure K) ∈ A := by
      exact
        RamificationTheory.ValuationSubring.mem_algEquiv_apply_iff_of_restrictIntermediateField_unique
          (v := v) (A := A) (E := E) (huniq E)
          (show Gal(AlgebraicClosure K / K) from σ) x
    have hpow :
        z ^ n ∈ A ↔
          (show Gal(AlgebraicClosure K / K) from σ) (z ^ n) ∈ A := by
      simpa [x] using hlevel
    have hpowmap :
        z ^ n ∈ A ↔
          ((show Gal(AlgebraicClosure K / K) from σ) z) ^ n ∈ A := by
      simpa [apply_pow (K := K) σ z n] using hpow
    exact (RamificationTheory.ValuationSubring.mem_iff_pow_mem A z hn).trans
      (hpowmap.trans
        (RamificationTheory.ValuationSubring.mem_iff_pow_mem A
          ((show Gal(AlgebraicClosure K / K) from σ) z) hn).symm)
  rw [decompositionSubgroup_eq_top_iff_forall_smul_eq]
  intro σ
  ext z
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change (show Gal(AlgebraicClosure K / K) from σ⁻¹) z ∈ A ↔ z ∈ A
  exact (hpres σ⁻¹ z).symm

/-- Target-free finite-level membership preservation on a finite separable
intermediate field, assuming the restricted valuation subring is the unique
extension of the base valuation on that level. -/
theorem valuationSubring_mem_preserved_on_finite_separable_intermediate_of_restrictUnique
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (huniq :
      ∀ (B : ValuationSubring E)
        [_root_.Valuation.HasExtension F.valuation B.valuation],
          (RamificationTheory.ValuationSubring.restrictIntermediateField A E) = B)
    (σ : Field.absoluteGaloisGroup K) (x : E) :
    ((x : AlgebraicClosure K) ∈ A) ↔
      (show Gal(AlgebraicClosure K / K) from σ) (x : AlgebraicClosure K) ∈ A :=
  RamificationTheory.ValuationSubring.mem_algEquiv_apply_iff_of_restrictIntermediateField_unique
    (v := F.valuation) (A := A) (E := E) huniq
    (show Gal(AlgebraicClosure K / K) from σ) x

/-- Target-free finite-level membership preservation from the integral
valuation-ring frontier on that finite separable level. -/
theorem valuationSubring_mem_preserved_on_finite_separable_intermediate_of_integral
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (hintegral :
      ∀ (B : ValuationSubring E)
        [_root_.Valuation.HasExtension F.valuation B.valuation],
          Algebra.IsIntegral F.valuation.valuationSubring
            B.valuation.valuationSubring)
    (σ : Field.absoluteGaloisGroup K) (x : E) :
    ((x : AlgebraicClosure K) ∈ A) ↔
      (show Gal(AlgebraicClosure K / K) from σ) (x : AlgebraicClosure K) ∈ A := by
  exact
    valuationSubring_mem_preserved_on_finite_separable_intermediate_of_restrictUnique
      (K := K) (F := F) (A := A) (E := E)
      (huniq := by
        intro B _
        have hAExt : _root_.Valuation.HasExtension F.valuation
            ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation :=
          RamificationTheory.ValuationSubring.restrictIntermediateField_hasExtension
            (v := F.valuation) (A := A) E
        have hAInt : Algebra.IsIntegral F.valuation.valuationSubring
            ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation.valuationSubring :=
          hintegral ((RamificationTheory.ValuationSubring.restrictIntermediateField A E))
        have hBInt : Algebra.IsIntegral F.valuation.valuationSubring
            B.valuation.valuationSubring :=
          hintegral B
        have hsub :
            ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation.valuationSubring =
              B.valuation.valuationSubring := by
          ext z
          constructor
          · intro hz
            have hz_int : z ∈ integralClosure F.valuation.valuationSubring E :=
              ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_mem_integralClosure_of_isIntegral
                (L := E) F.valuation ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation ⟨z, hz⟩
            exact
              ValuationTheory.DiscreteValuationField.Valuation.integralClosure_mem_valuationSubring_of_hasExtension
                (L := E) F.valuation B.valuation ⟨z, hz_int⟩
          · intro hz
            have hz_int : z ∈ integralClosure F.valuation.valuationSubring E :=
              ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_mem_integralClosure_of_isIntegral
                (L := E) F.valuation B.valuation ⟨z, hz⟩
            exact
              ValuationTheory.DiscreteValuationField.Valuation.integralClosure_mem_valuationSubring_of_hasExtension
                (L := E) F.valuation ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation ⟨z, hz_int⟩
        calc
          RamificationTheory.ValuationSubring.restrictIntermediateField A E =
              (RamificationTheory.ValuationSubring.restrictIntermediateField A E).valuation.valuationSubring :=
            (ValuationSubring.valuationSubring_valuation _).symm
          _ = B.valuation.valuationSubring := hsub
          _ = B := ValuationSubring.valuationSubring_valuation B)
      (σ := σ) (x := x)

/-- Module-finite variant of finite-level membership preservation. -/
theorem valuationSubring_mem_preserved_on_finite_separable_intermediate_of_moduleFinite
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (hfinite :
      ∀ (B : ValuationSubring E)
        [_root_.Valuation.HasExtension F.valuation B.valuation],
          Module.Finite F.valuation.valuationSubring
            B.valuation.valuationSubring)
    (σ : Field.absoluteGaloisGroup K) (x : E) :
    ((x : AlgebraicClosure K) ∈ A) ↔
      (show Gal(AlgebraicClosure K / K) from σ) (x : AlgebraicClosure K) ∈ A :=
  valuationSubring_mem_preserved_on_finite_separable_intermediate_of_integral
    (K := K) (F := F) (A := A) (E := E)
    (hintegral := by
      intro B _
      let : Module.Finite F.valuation.valuationSubring
          B.valuation.valuationSubring :=
        hfinite B
      infer_instance)
    (σ := σ) (x := x)

/-- Finite-level membership preservation from a Henselian-DVF unique-extension
package on that level. -/
theorem valuationSubring_mem_preserved_on_finite_separable_intermediate
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (target : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, w} E)
    (hA : target.valuation.valuationSubring = (RamificationTheory.ValuationSubring.restrictIntermediateField A E))
    (huniq :
      ValuationTheory.DiscreteValuationField.HenselianDVF.HasUniqueValuationExtension.{u, v, u, w, u}
        F target)
    (σ : Field.absoluteGaloisGroup K) (x : E) :
    ((x : AlgebraicClosure K) ∈ A) ↔
      (show Gal(AlgebraicClosure K / K) from σ) (x : AlgebraicClosure K) ∈ A :=
  RamificationTheory.ValuationSubring.mem_algEquiv_apply_iff_of_restrictIntermediateField_henselianUnique
    (base := F) (A := A) (E := E) (target := target) hA huniq
    (show Gal(AlgebraicClosure K / K) from σ) x

/-- Henselian-DVF specialization of the target-free Route-P core. -/
theorem decompositionSubgroup_eq_top_of_henselianDVF_restrictUnique
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (huniq :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∀ (B : ValuationSubring E)
            [_root_.Valuation.HasExtension F.valuation B.valuation],
              (RamificationTheory.ValuationSubring.restrictIntermediateField A E) = B) :
    decompositionSubgroup K A = ⊤ :=
  decompositionSubgroup_eq_top_of_finite_separable_restrictUnique
    (K := K) (v := F.valuation) (A := A) (huniq := huniq)

/-- Absolute decomposition is top once every finite separable intermediate
extension valuation ring is integral over the base valuation ring.

This is the target-free form of the Henselian finite-level frontier: the
remaining local Henselian argument only has to prove the displayed integrality
predicate, without packaging the restricted valuation rings as `HenselianDVF`s. -/
theorem decompositionSubgroup_eq_top_of_finite_separable_integral
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (hintegral :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∀ (B : ValuationSubring E)
            [_root_.Valuation.HasExtension F.valuation B.valuation],
              Algebra.IsIntegral F.valuation.valuationSubring
                B.valuation.valuationSubring) :
    decompositionSubgroup K A = ⊤ := by
  apply decompositionSubgroup_eq_top_of_henselianDVF_restrictUnique
    (F := F) (A := A)
  intro E _ _ B _
  have hAExt : _root_.Valuation.HasExtension F.valuation
      ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation :=
    RamificationTheory.ValuationSubring.restrictIntermediateField_hasExtension
      (v := F.valuation) (A := A) E
  have hAInt : Algebra.IsIntegral F.valuation.valuationSubring
      ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation.valuationSubring :=
    hintegral E ((RamificationTheory.ValuationSubring.restrictIntermediateField A E))
  have hBInt : Algebra.IsIntegral F.valuation.valuationSubring
      B.valuation.valuationSubring :=
    hintegral E B
  have hsub :
      ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation.valuationSubring =
        B.valuation.valuationSubring := by
    ext z
    constructor
    · intro hz
      have hz_int : z ∈ integralClosure F.valuation.valuationSubring E :=
        ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_mem_integralClosure_of_isIntegral
          (L := E) F.valuation ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation ⟨z, hz⟩
      exact
        ValuationTheory.DiscreteValuationField.Valuation.integralClosure_mem_valuationSubring_of_hasExtension
          (L := E) F.valuation B.valuation ⟨z, hz_int⟩
    · intro hz
      have hz_int : z ∈ integralClosure F.valuation.valuationSubring E :=
        ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_mem_integralClosure_of_isIntegral
          (L := E) F.valuation B.valuation ⟨z, hz⟩
      exact
        ValuationTheory.DiscreteValuationField.Valuation.integralClosure_mem_valuationSubring_of_hasExtension
          (L := E) F.valuation ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation ⟨z, hz_int⟩
  calc
    RamificationTheory.ValuationSubring.restrictIntermediateField A E =
        (RamificationTheory.ValuationSubring.restrictIntermediateField A E).valuation.valuationSubring :=
      (ValuationSubring.valuationSubring_valuation _).symm
    _ = B.valuation.valuationSubring := hsub
    _ = B := ValuationSubring.valuationSubring_valuation B

/-- Absolute decomposition is top once every finite separable intermediate
extension valuation ring is finite over the base valuation ring.

This is the module-finite variant of
`decompositionSubgroup_eq_top_of_finite_separable_integral`; it converts finite
algebra extensions to integral extensions before applying the integral route. -/
theorem decompositionSubgroup_eq_top_of_finite_separable_moduleFinite
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (hfinite :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∀ (B : ValuationSubring E)
            [_root_.Valuation.HasExtension F.valuation B.valuation],
              Module.Finite F.valuation.valuationSubring
                B.valuation.valuationSubring) :
    decompositionSubgroup K A = ⊤ :=
  decompositionSubgroup_eq_top_of_finite_separable_integral
    (K := K) F A
    (by
      intro E _ _ B _
      let : Module.Finite F.valuation.valuationSubring
          B.valuation.valuationSubring :=
        hfinite E B
      infer_instance)

/-- Absolute decomposition is top once every finite separable intermediate
restriction is supplied as a Henselian-DVF finite-level unique extension. -/
theorem decompositionSubgroup_eq_top_of_finite_separable_henselianUnique
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (huniq :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∃ target : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, w} E,
            target.valuation.valuationSubring = (RamificationTheory.ValuationSubring.restrictIntermediateField A E) ∧
              ValuationTheory.DiscreteValuationField.HenselianDVF.HasUniqueValuationExtension.{u, v, u, w, u}
                F target) :
    decompositionSubgroup K A = ⊤ := by
  apply decompositionSubgroup_eq_top_of_finite_separable_restrictUnique
    (v := F.valuation) (A := A)
  intro E _ _ B _
  rcases huniq E with ⟨target, hA, htargetUnique⟩
  have htarget :
      target.valuation.valuationSubring = B := by
    have hsub :=
      ValuationTheory.DiscreteValuationField.HenselianDVF.valuationSubring_eq_of_hasUniqueValuationExtension
        F target htargetUnique B.valuation
    simpa [ValuationSubring.valuationSubring_valuation] using hsub
  exact hA.symm.trans htarget

/-- Plan-facing name for the absolute Henselian-DVF power route.  The finite
separable level Henselian-DVF targets and unique-extension proofs remain
explicit because constructing them is the remaining local finite-extension
frontier. -/
theorem decompositionSubgroup_eq_top_of_henselianDVF_powerRoute
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (huniq :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∃ target : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, w} E,
            target.valuation.valuationSubring = (RamificationTheory.ValuationSubring.restrictIntermediateField A E) ∧
              ValuationTheory.DiscreteValuationField.HenselianDVF.HasUniqueValuationExtension.{u, v, u, w, u}
                F target) :
    decompositionSubgroup K A = ⊤ :=
  decompositionSubgroup_eq_top_of_finite_separable_henselianUnique
    (K := K) F A huniq

/-- If every absolute automorphism stabilizes the chosen valuation subring, the
absolute decomposition group is all of `G_K`. -/
theorem decompositionSubgroup_eq_top_of_forall_smul_eq
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : ∀ σ : Field.absoluteGaloisGroup K, σ • A = A) :
    decompositionSubgroup K A = ⊤ :=
  (decompositionSubgroup_eq_top_iff_forall_smul_eq (K := K) A).2 hA

/-- Moving the chosen valuation subring by an absolute Galois element conjugates
the corresponding absolute decomposition subgroup. -/
theorem decompositionSubgroup_pointwise_smul
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : Field.absoluteGaloisGroup K) :
    decompositionSubgroup K (σ • A) =
      Subgroup.map (MulAut.conj σ).toMonoidHom
        (decompositionSubgroup K A) := by
  ext τ
  change τ ∈ MulAction.stabilizer (Field.absoluteGaloisGroup K) (σ • A) ↔
    τ ∈ Subgroup.map (MulAut.conj σ).toMonoidHom
      (MulAction.stabilizer (Field.absoluteGaloisGroup K) A)
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hτ
    refine ⟨σ⁻¹ * τ * σ, ?_, ?_⟩
    · change (σ⁻¹ * τ * σ) • A = A
      calc
        (σ⁻¹ * τ * σ) • A = σ⁻¹ • (τ • (σ • A)) := by
          simp [smul_smul, mul_assoc]
        _ = σ⁻¹ • (σ • A) := by rw [hτ]
        _ = A := by simp [smul_smul]
    · simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨η, hη, rfl⟩
    change η • A = A at hη
    calc
      (MulAut.conj σ η) • (σ • A) =
          σ • (η • (σ⁻¹ • (σ • A))) := by
        simp [MulAut.conj_apply, smul_smul, mul_assoc]
      _ = σ • (η • A) := by simp [smul_smul]
      _ = σ • A := by rw [hη]

/-- The absolute inertia subgroup attached to a chosen valuation subring of the
algebraic closure. -/
noncomputable abbrev inertiaSubgroup
    (A : ValuationSubring (AlgebraicClosure K)) :
    Subgroup (decompositionSubgroup K A) :=
  A.inertiaSubgroup K

/-- The absolute decomposition-group action on the residue field of the chosen
valuation subring. -/
noncomputable def decompositionResidueAction
    (A : ValuationSubring (AlgebraicClosure K)) :
    decompositionSubgroup K A →*
      (IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A) :=
  MulSemiringAction.toRingAut
    (decompositionSubgroup K A) (IsLocalRing.ResidueField A)

/-- Absolute inertia is the kernel of the decomposition action on the residue
field of the chosen valuation subring. -/
theorem inertiaSubgroup_eq_ker
    (A : ValuationSubring (AlgebraicClosure K)) :
    inertiaSubgroup K A =
      MonoidHom.ker (decompositionResidueAction K A) :=
  rfl

/-- States the theorem `decompositionResidueAction_ker`. -/
theorem decompositionResidueAction_ker
    (A : ValuationSubring (AlgebraicClosure K)) :
    MonoidHom.ker (decompositionResidueAction K A) =
      inertiaSubgroup K A :=
  rfl

/-- Provides the instance `inertiaSubgroup_normal`. -/
instance inertiaSubgroup_normal
    (A : ValuationSubring (AlgebraicClosure K)) :
    (inertiaSubgroup K A).Normal := by
  rw [inertiaSubgroup_eq_ker]
  infer_instance

/-- Membership in absolute inertia is triviality of the induced residue-field
automorphism. -/
@[simp] theorem mem_inertiaSubgroup_iff
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : decompositionSubgroup K A) :
    σ ∈ inertiaSubgroup K A ↔
      decompositionResidueAction K A σ = 1 := by
  rw [inertiaSubgroup_eq_ker, MonoidHom.mem_ker]

/-- Exactness at the absolute decomposition subgroup for
`I_A -> D_A -> Aut(k_A)`. -/
theorem inertiaSubtype_mulExact_decompositionResidueAction
    (A : ValuationSubring (AlgebraicClosure K)) :
    Function.MulExact
      (inertiaSubgroup K A).subtype
      (decompositionResidueAction K A) := by
  rw [MonoidHom.mulExact_iff, decompositionResidueAction_ker]
  exact (Subgroup.range_subtype _).symm

/-- Absolute inertia as a subgroup of the ambient absolute Galois group. -/
noncomputable abbrev inertiaSubgroupInAbsolute
    (A : ValuationSubring (AlgebraicClosure K)) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  Subgroup.map (decompositionSubgroup K A).subtype (inertiaSubgroup K A)

/-- Ambient absolute inertia lies in absolute decomposition. -/
theorem inertiaSubgroupInAbsolute_le_decompositionSubgroup
    (A : ValuationSubring (AlgebraicClosure K)) :
    inertiaSubgroupInAbsolute K A ≤ decompositionSubgroup K A := by
  rintro σ ⟨τ, _hτ, rfl⟩
  exact τ.property

/-- Ambient absolute inertia membership is decomposition membership plus
triviality of the induced residue-field automorphism. -/
theorem mem_inertiaSubgroupInAbsolute_iff
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ inertiaSubgroupInAbsolute K A ↔
      ∃ hσ : σ ∈ decompositionSubgroup K A,
        decompositionResidueAction K A ⟨σ, hσ⟩ = 1 := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.property, (mem_inertiaSubgroup_iff K A τ).1 hτ⟩
  · rintro ⟨hσ, hres⟩
    refine ⟨⟨σ, hσ⟩, ?_, rfl⟩
    exact (mem_inertiaSubgroup_iff K A ⟨σ, hσ⟩).2 hres

/-- Ambient absolute inertia is the whole decomposition subgroup exactly when
the decomposition residue action is trivial. -/
theorem inertiaSubgroupInAbsolute_eq_decompositionSubgroup_iff
    (A : ValuationSubring (AlgebraicClosure K)) :
    inertiaSubgroupInAbsolute K A = decompositionSubgroup K A ↔
      decompositionResidueAction K A = 1 := by
  constructor
  · intro hA
    ext σ x
    have hmem : (σ : Field.absoluteGaloisGroup K) ∈
        inertiaSubgroupInAbsolute K A := by
      rw [hA]
      exact σ.property
    rcases (mem_inertiaSubgroupInAbsolute_iff K A σ).1 hmem with
      ⟨hσ, hres⟩
    have hσeq :
        (⟨(σ : Field.absoluteGaloisGroup K), hσ⟩ :
          decompositionSubgroup K A) = σ := by
      ext
      rfl
    have hresx := congrArg
      (fun e : IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A =>
        e x) hres
    simpa [hσeq] using hresx
  · intro hA
    ext σ
    constructor
    · intro hσ
      exact (inertiaSubgroupInAbsolute_le_decompositionSubgroup (K := K) A) hσ
    · intro hσ
      rw [mem_inertiaSubgroupInAbsolute_iff]
      exact ⟨hσ, by rw [hA]; rfl⟩

/-- Ambient absolute inertia is trivial exactly when the decomposition residue
action is injective. -/
theorem inertiaSubgroupInAbsolute_eq_bot_iff_decompositionResidueAction_injective
    (A : ValuationSubring (AlgebraicClosure K)) :
    inertiaSubgroupInAbsolute K A = ⊥ ↔
      Function.Injective (decompositionResidueAction K A) := by
  rw [← MonoidHom.ker_eq_bot_iff (decompositionResidueAction K A),
    decompositionResidueAction_ker]
  constructor
  · intro hA
    exact (Subgroup.map_eq_bot_iff_of_injective
      (H := inertiaSubgroup K A)
      (f := (decompositionSubgroup K A).subtype)
      (by
        intro x y hxy
        exact Subtype.ext hxy)).1
        (by simpa [inertiaSubgroupInAbsolute] using hA)
  · intro hA
    exact (Subgroup.map_eq_bot_iff_of_injective
      (H := inertiaSubgroup K A)
      (f := (decompositionSubgroup K A).subtype)
      (by
        intro x y hxy
        exact Subtype.ext hxy)).2 hA

/-- Ambient absolute inertia is all of `G_K` exactly when decomposition is all
of `G_K` and the decomposition residue action is trivial. -/
theorem inertiaSubgroupInAbsolute_eq_top_iff
    (A : ValuationSubring (AlgebraicClosure K)) :
    inertiaSubgroupInAbsolute K A = ⊤ ↔
      decompositionSubgroup K A = ⊤ ∧ decompositionResidueAction K A = 1 := by
  constructor
  · intro hA
    have hD : decompositionSubgroup K A = ⊤ := by
      rw [eq_top_iff]
      intro σ _hσ
      exact (inertiaSubgroupInAbsolute_le_decompositionSubgroup (K := K) A) (by
        rw [hA]
        exact Subgroup.mem_top σ)
    refine ⟨hD, ?_⟩
    rw [← inertiaSubgroupInAbsolute_eq_decompositionSubgroup_iff (K := K) A]
    rw [hA, hD]
  · rintro ⟨hD, hres⟩
    rw [eq_top_iff]
    intro σ _hσ
    rw [mem_inertiaSubgroupInAbsolute_iff]
    have hσ : σ ∈ decompositionSubgroup K A := by
      rw [hD]
      exact Subgroup.mem_top σ
    exact ⟨hσ, by rw [hres]; rfl⟩

/-- If the absolute decomposition subgroup is all of `G_K`, every absolute
automorphism can be viewed as a decomposition element. -/
def toDecompositionSubgroupOfEqTop
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    Field.absoluteGaloisGroup K →*
      decompositionSubgroup K A where
  toFun σ := ⟨σ, by rw [hA]; exact Subgroup.mem_top σ⟩
  map_one' := by
    ext
    rfl
  map_mul' _ _ := by
    ext
    rfl

/-- States the theorem `toDecompositionSubgroupOfEqTop_coe`. -/
@[simp] theorem toDecompositionSubgroupOfEqTop_coe
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    (toDecompositionSubgroupOfEqTop K A hA σ :
      Field.absoluteGaloisGroup K) = σ :=
  rfl

/-- When `D_A = G_K`, the decomposition residue action becomes an ambient
absolute Galois action on the residue field. -/
noncomputable def absoluteResidueActionOfDecompositionSubgroupEqTop
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    Field.absoluteGaloisGroup K →*
      (IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A) :=
  (decompositionResidueAction K A).comp
    (toDecompositionSubgroupOfEqTop K A hA)

/-- States the theorem `absoluteResidueActionOfDecompositionSubgroupEqTop_apply`. -/
@[simp] theorem absoluteResidueActionOfDecompositionSubgroupEqTop_apply
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    absoluteResidueActionOfDecompositionSubgroupEqTop K A hA σ =
      decompositionResidueAction K A
        (toDecompositionSubgroupOfEqTop K A hA σ) :=
  rfl

/-- Under `D_A = G_K`, the ambient residue-action range is the decomposition
residue-action range. -/
theorem absoluteResidueActionOfDecompositionSubgroupEqTop_range
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    MonoidHom.range
        (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA) =
      MonoidHom.range (decompositionResidueAction K A) := by
  ext φ
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨toDecompositionSubgroupOfEqTop K A hA σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨(σ : Field.absoluteGaloisGroup K), ?_⟩
    have hσeq :
        toDecompositionSubgroupOfEqTop K A hA
            (σ : Field.absoluteGaloisGroup K) = σ := by
      ext
      rfl
    simp [absoluteResidueActionOfDecompositionSubgroupEqTop, hσeq]

/-- The ambient residue action attached to `D_A = G_K` has kernel equal to
ambient absolute inertia. -/
theorem absoluteResidueActionOfDecompositionSubgroupEqTop_ker
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    MonoidHom.ker
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA) =
        inertiaSubgroupInAbsolute K A := by
  ext σ
  rw [MonoidHom.mem_ker, mem_inertiaSubgroupInAbsolute_iff]
  constructor
  · intro hσ
    refine ⟨by rw [hA]; exact Subgroup.mem_top σ, ?_⟩
    simpa [absoluteResidueActionOfDecompositionSubgroupEqTop,
      toDecompositionSubgroupOfEqTop] using hσ
  · rintro ⟨hσD, hres⟩
    have hσeq :
        (toDecompositionSubgroupOfEqTop K A hA σ :
          decompositionSubgroup K A) = ⟨σ, hσD⟩ := by
      ext
      rfl
    simpa [absoluteResidueActionOfDecompositionSubgroupEqTop, hσeq] using hres

/-- Exactness at `G_K` for the ambient residue action under `D_A = G_K`. -/
theorem inertiaSubgroupInAbsoluteSubtype_mulExact_absoluteResidueActionOfDecompositionSubgroupEqTop
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    Function.MulExact
      (inertiaSubgroupInAbsolute K A).subtype
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA) := by
  rw [MonoidHom.mulExact_iff,
    absoluteResidueActionOfDecompositionSubgroupEqTop_ker]
  exact (Subgroup.range_subtype _).symm

/-- Proof-dependent Henselian-DVF-facing absolute residue action.  The
Henselian top theorem is kept as an explicit argument; once
`decompositionSubgroup_eq_top_of_henselianDVF` is available, this is the stable
name used downstream without changing the residue-action target. -/
noncomputable def absoluteResidueActionOfHenselianDVF
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (hA : decompositionSubgroup K A = ⊤) :
    MonoidHom (Field.absoluteGaloisGroup K)
      (RingEquiv (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A)) :=
  absoluteResidueActionOfDecompositionSubgroupEqTop K A hA

/-- States the theorem `absoluteResidueActionOfHenselianDVF_apply`. -/
@[simp] theorem absoluteResidueActionOfHenselianDVF_apply
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (hA : decompositionSubgroup K A = ⊤)
    (sigma : Field.absoluteGaloisGroup K) :
    absoluteResidueActionOfHenselianDVF K F A hA sigma =
      absoluteResidueActionOfDecompositionSubgroupEqTop K A hA sigma :=
  rfl

/-- Kernel of the proof-dependent Henselian-DVF-facing absolute residue action. -/
theorem absoluteResidueActionOfHenselianDVF_ker
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (hA : decompositionSubgroup K A = ⊤) :
    MonoidHom.ker (absoluteResidueActionOfHenselianDVF K F A hA) =
      inertiaSubgroupInAbsolute K A :=
  absoluteResidueActionOfDecompositionSubgroupEqTop_ker K A hA

/-- Exactness for the proof-dependent Henselian-DVF-facing absolute residue
action. -/
theorem inertiaSubgroupInAbsoluteSubtype_mulExact_absoluteResidueActionOfHenselianDVF
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [_root_.Valuation.HasExtension F.valuation A.valuation]
    (hA : decompositionSubgroup K A = ⊤) :
    Function.MulExact
      (inertiaSubgroupInAbsolute K A).subtype
      (absoluteResidueActionOfHenselianDVF K F A hA) := by
  rw [MonoidHom.mulExact_iff,
    absoluteResidueActionOfHenselianDVF_ker]
  exact (Subgroup.range_subtype _).symm

/-- Kernel membership for the ambient residue action under `D_A = G_K`. -/
theorem absoluteResidueActionOfDecompositionSubgroupEqTop_eq_one_iff_mem_inertia
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    absoluteResidueActionOfDecompositionSubgroupEqTop K A hA σ = 1 ↔
      σ ∈ inertiaSubgroupInAbsolute K A := by
  rw [← MonoidHom.mem_ker,
    absoluteResidueActionOfDecompositionSubgroupEqTop_ker]

/-- Equality of ambient residue actions, in right-quotient form. -/
theorem absoluteResidueActionOfDecompositionSubgroupEqTop_eq_iff_div_mem_inertia
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ τ : Field.absoluteGaloisGroup K) :
    absoluteResidueActionOfDecompositionSubgroupEqTop K A hA σ =
        absoluteResidueActionOfDecompositionSubgroupEqTop K A hA τ ↔
      σ / τ ∈ inertiaSubgroupInAbsolute K A := by
  rw [← absoluteResidueActionOfDecompositionSubgroupEqTop_ker
      (K := K) A hA]
  exact (MonoidHom.div_mem_ker_iff
    (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA)).symm

/-- Under `D_A = G_K`, ambient absolute inertia is normal in `G_K`. -/
theorem inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    (inertiaSubgroupInAbsolute K A).Normal := by
  rw [← absoluteResidueActionOfDecompositionSubgroupEqTop_ker K A hA]
  infer_instance

/-- Equality of ambient residue actions, in left-quotient form. -/
theorem absoluteResidueActionOfDecompositionSubgroupEqTop_eq_iff_inv_mul_mem_inertia
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ τ : Field.absoluteGaloisGroup K) :
    absoluteResidueActionOfDecompositionSubgroupEqTop K A hA σ =
        absoluteResidueActionOfDecompositionSubgroupEqTop K A hA τ ↔
      τ⁻¹ * σ ∈ inertiaSubgroupInAbsolute K A := by
  rw [absoluteResidueActionOfDecompositionSubgroupEqTop_eq_iff_div_mem_inertia
    (K := K) A hA σ τ]
  simpa [div_eq_mul_inv] using
    ((inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top
        (K := K) A hA).mem_comm_iff (a := σ) (b := τ⁻¹))

/-- The ambient residue action under `D_A = G_K` is injective exactly when
ambient inertia is trivial. -/
theorem absoluteResidueActionOfDecompositionSubgroupEqTop_injective_iff_inertia_eq_bot
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    Function.Injective
        (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA) ↔
      inertiaSubgroupInAbsolute K A = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff
    (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA),
    absoluteResidueActionOfDecompositionSubgroupEqTop_ker]

/-- Under `D_A = G_K`, quotienting the absolute Galois group by the kernel of
the ambient residue action gives the range of that action.  The kernel is
identified with ambient inertia by
`absoluteResidueActionOfDecompositionSubgroupEqTop_ker`. -/
noncomputable def absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    Field.absoluteGaloisGroup K ⧸
        MonoidHom.ker
          (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA) ≃*
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).range :=
  QuotientGroup.quotientKerEquivRange
    (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA)

/-- States the theorem `absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop_mk`. -/
@[simp] theorem absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop_mk
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop
        K A hA
        (QuotientGroup.mk'
          (MonoidHom.ker
            (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA)) σ) =
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).rangeRestrict
        σ :=
  rfl

/-- Under `D_A = G_K`, quotienting the absolute Galois group by ambient
inertia gives the range of the ambient residue action. -/
noncomputable def absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    letI : (inertiaSubgroupInAbsolute K A).Normal :=
      inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
    Field.absoluteGaloisGroup K ⧸ inertiaSubgroupInAbsolute K A ≃*
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).range := by
  letI : (inertiaSubgroupInAbsolute K A).Normal :=
    inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
  exact (QuotientGroup.quotientMulEquivOfEq
      (absoluteResidueActionOfDecompositionSubgroupEqTop_ker K A hA).symm).trans
    (absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop K A hA)

/-- States the theorem `absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop_mk`. -/
@[simp] theorem absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop_mk
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    letI : (inertiaSubgroupInAbsolute K A).Normal :=
      inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
    absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop
        K A hA
        (QuotientGroup.mk' (inertiaSubgroupInAbsolute K A) σ) =
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).rangeRestrict
        σ := by
  let : (inertiaSubgroupInAbsolute K A).Normal :=
    inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
  change
    absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop
        K A hA
        (QuotientGroup.mk'
          (MonoidHom.ker
            (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA)) σ) =
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).rangeRestrict σ
  rfl

/-- States the theorem `absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop_symm_rangeRestrict`. -/
@[simp] theorem absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop_symm_rangeRestrict
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    letI : (inertiaSubgroupInAbsolute K A).Normal :=
      inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
    (absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop
        K A hA).symm
        ((absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).rangeRestrict
          σ) =
      QuotientGroup.mk' (inertiaSubgroupInAbsolute K A) σ := by
  let : (inertiaSubgroupInAbsolute K A).Normal :=
    inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
  apply
    (absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop
      K A hA).injective
  rw [absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop_mk]
  exact
    (absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop
      K A hA).apply_symm_apply
      ((absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).rangeRestrict σ)

/-- Absolute decomposition modulo inertia is the range of the residue-field
action. -/
noncomputable def decompositionQuotientInertiaEquivResidueActionRange
    (A : ValuationSubring (AlgebraicClosure K)) :
    decompositionSubgroup K A ⧸ inertiaSubgroup K A ≃*
      (decompositionResidueAction K A).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (decompositionResidueAction_ker K A).symm).trans
    (QuotientGroup.quotientKerEquivRange
      (decompositionResidueAction K A))

/-- States the theorem `decompositionQuotientInertiaEquivResidueActionRange_mk`. -/
@[simp] theorem decompositionQuotientInertiaEquivResidueActionRange_mk
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : decompositionSubgroup K A) :
    decompositionQuotientInertiaEquivResidueActionRange K A
        (QuotientGroup.mk' (inertiaSubgroup K A) σ) =
      (decompositionResidueAction K A).rangeRestrict σ :=
  rfl

/-- States the theorem `decompositionQuotientInertiaEquivResidueActionRange_symm_rangeRestrict`. -/
@[simp] theorem decompositionQuotientInertiaEquivResidueActionRange_symm_rangeRestrict
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : decompositionSubgroup K A) :
    (decompositionQuotientInertiaEquivResidueActionRange K A).symm
        ((decompositionResidueAction K A).rangeRestrict σ) =
      QuotientGroup.mk' (inertiaSubgroup K A) σ := by
  apply (decompositionQuotientInertiaEquivResidueActionRange K A).injective
  rw [decompositionQuotientInertiaEquivResidueActionRange_mk]
  exact (decompositionQuotientInertiaEquivResidueActionRange K A).apply_symm_apply
    ((decompositionResidueAction K A).rangeRestrict σ)

end AbsoluteRamification

end absoluteGaloisGroup
end Field

end

end RamificationTheory

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.DecompositionField
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Decomposition field

The decomposition field is the fixed field of the decomposition group.  This
formulation uses absolute values and therefore includes the archimedean case.
-/

noncomputable section

universe u v

namespace HilbertRamification

open scoped Pointwise Topology

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The decomposition-field definition: the decomposition field `Z_w` of a
absolute value `w` over `K`. -/
abbrev absoluteValueDecompositionField (w : AbsoluteValue L ℝ) :
    IntermediateField K L :=
  IntermediateField.fixedField (absoluteValueDecompositionGroup K w)

@[simp] theorem mem_absoluteValueDecompositionField_iff
    (w : AbsoluteValue L ℝ) (x : L) :
    x ∈ absoluteValueDecompositionField K w ↔
      ∀ σ ∈ absoluteValueDecompositionGroup K w, σ x = x :=
  IntermediateField.mem_fixedField_iff (H := absoluteValueDecompositionGroup K w) x

/-- The decomposition group is closed in the Krull topology.  A failure to
preserve the valuation class is witnessed by one element `x`; the coset of
the open subgroup fixing `K(x)` is then contained in the complement. -/
theorem absoluteValueDecompositionGroup_isClosed
    [Algebra.IsAlgebraic K L] (w : AbsoluteValue L ℝ) :
    IsClosed (absoluteValueDecompositionGroup K w : Set (L ≃ₐ[K] L)) where
  isOpen_compl := isOpen_iff_mem_nhds.mpr fun σ hσ => by
    rw [Set.mem_compl_iff, SetLike.mem_coe,
      mem_absoluteValueDecompositionGroup_iff] at hσ
    rcases Classical.not_forall.mp hσ with ⟨x, hx⟩
    let E : IntermediateField K L := IntermediateField.adjoin K {x}
    let : FiniteDimensional K E :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral x)
    apply mem_nhds_iff.mpr
    refine ⟨σ • (E.fixingSubgroup : Set (L ≃ₐ[K] L)), ?_, ?_, ?_⟩
    · intro τ hτ
      rcases Set.mem_smul_set.mp hτ with ⟨g, hg, rfl⟩
      rw [Set.mem_compl_iff, SetLike.mem_coe,
        mem_absoluteValueDecompositionGroup_iff]
      intro hmem
      apply hx
      have hgx : g x = x :=
        (IntermediateField.mem_fixingSubgroup_iff E g).mp hg x
          (IntermediateField.subset_adjoin (F := K) (S := {x}) (by simp))
      simpa [AlgEquiv.mul_apply, hgx] using hmem x
    · exact E.fixingSubgroup_isOpen.smul σ
    · exact ⟨1, E.fixingSubgroup.one_mem, by simp⟩

/-- For a finite or infinite Galois extension, the decomposition group is the
subgroup fixing its decomposition field. -/
theorem absoluteValueDecompositionField_fixingSubgroup_eq
    [IsGalois K L] (w : AbsoluteValue L ℝ) :
    (absoluteValueDecompositionField K w).fixingSubgroup =
      absoluteValueDecompositionGroup K w := by
  let H : ClosedSubgroup (L ≃ₐ[K] L) :=
    ⟨absoluteValueDecompositionGroup K w, absoluteValueDecompositionGroup_isClosed K w⟩
  exact InfiniteGalois.fixingSubgroup_fixedField H

end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldExtension
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Decomposition-field extension comparison

This file starts with clause (i): the restriction of `w` to its decomposition
field has a unique extension back to `L`.  The proof works for finite or
infinite Galois extensions and for archimedean or nonarchimedean valuations.
-/

noncomputable section

universe u v

namespace AlgebraicNumberTheory
namespace Valuations

/-- Restriction of an absolute value on `L` to an intermediate field. -/
def absoluteValueRestrictIntermediateField
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (E : IntermediateField K L) : AbsoluteValue E ℝ :=
  w.comp (f := algebraMap E L) (algebraMap E L).injective

@[simp] theorem absoluteValueRestrictIntermediateField_apply
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (E : IntermediateField K L) (x : E) :
    absoluteValueRestrictIntermediateField w E x = w (x : L) :=
  rfl

/-- Restricting an extension to an intermediate field that contains the base
preserves nontriviality. -/
theorem absoluteValueRestrictIntermediateField_isNontrivial
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) (E : IntermediateField K L) :
    (absoluteValueRestrictIntermediateField w.1 E).IsNontrivial := by
  rcases hvK with ⟨a, ha, hva⟩
  refine ⟨algebraMap K E a, ?_, ?_⟩
  · intro hzero
    apply ha
    apply (algebraMap K E).injective
    simpa using hzero
  change w.1 (algebraMap E L (algebraMap K E a)) ≠ 1
  rw [← IsScalarTower.algebraMap_apply K E L, w.2 a]
  exact hva

/-- Regard `w` as an exact extension of its restriction to an intermediate
field. -/
def absoluteValueExtensionOverRestriction
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (E : IntermediateField K L) :
    AbsoluteValueExtension
      (absoluteValueRestrictIntermediateField w E) L :=
  ⟨w, fun _ => rfl⟩

/-- The decomposition-field extension comparison: `w|Z_w` has exactly one
extension to `L`. -/
theorem decompositionField_unique_extension_over_decompositionField
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (w' : AbsoluteValueExtension
      (absoluteValueRestrictIntermediateField w.1
        (HilbertRamification.absoluteValueDecompositionField K w.1)) L) :
    w' = absoluteValueExtensionOverRestriction w.1
      (HilbertRamification.absoluteValueDecompositionField K w.1) := by
  let Z := HilbertRamification.absoluteValueDecompositionField K w.1
  let wZ := absoluteValueRestrictIntermediateField w.1 Z
  let wLZ : AbsoluteValueExtension wZ L :=
    absoluteValueExtensionOverRestriction w.1 Z
  have hwZ : wZ.IsNontrivial :=
    absoluteValueRestrictIntermediateField_isNontrivial vK hvK w Z
  rcases absoluteValueConjugacy wZ hwZ wLZ w' with ⟨σ, hσ⟩
  let σK : L ≃ₐ[K] L :=
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
      (K := K) (M := Z) σ
  have hfix : σK ∈ Z.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let z : Z := ⟨x, hx⟩
    simpa [σK, z,
      RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars]
      using σ.commutes z
  have hD : σK ∈ HilbertRamification.absoluteValueDecompositionGroup K w.1 := by
    rw [← HilbertRamification.absoluteValueDecompositionField_fixingSubgroup_eq K w.1]
    exact hfix
  have hstab :
      absoluteValueExtensionConjugate vK w σK = w :=
    (HilbertRamification.mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      vK hvK w σK).mp hD
  apply Subtype.ext
  have hw' := congrArg Subtype.val hσ
  calc
    w'.1 = (absoluteValueExtensionConjugate wZ wLZ σ).1 := hw'
    _ = (absoluteValueExtensionConjugate vK w σK).1 := rfl
    _ = w.1 := congrArg Subtype.val hstab

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.AlgebraicLocalization
section


















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















set_option autoImplicit false

/-!
# Localization and decomposition comparison for decomposition groups

For a possibly infinite Galois extension, this file constructs the canonical
isomorphism between the decomposition group of an exact absolute value and
the Galois group of the localization over the completed base field.  The
localization is algebraic, not the
whole metric completion in infinite degree.
-/

noncomputable section

universe u v

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

section LocalizationLift

variable (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L)

/-- The ring equivalence of the normed copy of `L` attached to an automorphism
which preserves `w`. -/
def valuationPreservingWithAbsRingEquiv
    (σ : L ≃ₐ[K] L) : WithAbs w.1 ≃+* WithAbs w.1 :=
  (WithAbs.equiv w.1).trans
    (σ.toRingEquiv.trans (WithAbs.equiv w.1).symm)

@[simp] theorem valuationPreservingWithAbsRingEquiv_apply
    (σ : L ≃ₐ[K] L) (x : L) :
    WithAbs.equiv w.1
        (valuationPreservingWithAbsRingEquiv vK w σ
          ((WithAbs.equiv w.1).symm x)) = σ x :=
  rfl

theorem valuationPreservingWithAbsRingEquiv_isometry
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) :
    Isometry (valuationPreservingWithAbsRingEquiv vK w σ) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
  exact hσ (WithAbs.equiv w.1 x)

theorem valuationPreservingWithAbsRingEquiv_symm_isometry
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) :
    Isometry (valuationPreservingWithAbsRingEquiv vK w σ).symm := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
  have h := hσ (σ⁻¹ (WithAbs.equiv w.1 x))
  simpa [valuationPreservingWithAbsRingEquiv] using h.symm

/-- A valuation-preserving automorphism of `L` extends functorially to a ring
automorphism of the metric completion of `(L,w)`. -/
def valuationPreservingCompletionRingEquiv
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) :
    w.1.Completion ≃+* w.1.Completion :=
  ((AbsoluteValue.Completion.equiv w.1).trans
    (UniformSpace.Completion.mapRingEquiv
      (valuationPreservingWithAbsRingEquiv vK w σ)
      (valuationPreservingWithAbsRingEquiv_isometry vK w σ hσ).continuous
      (valuationPreservingWithAbsRingEquiv_symm_isometry vK w σ hσ).continuous)).trans
    (AbsoluteValue.Completion.equiv w.1).symm

@[simp] theorem valuationPreservingCompletionRingEquiv_toCompletion
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) (x : L) :
    valuationPreservingCompletionRingEquiv vK w σ hσ
        (AbsoluteValue.toCompletion w.1 x) =
      AbsoluteValue.toCompletion w.1 (σ x) := by
  simp only [AbsoluteValue.toCompletion_apply, valuationPreservingCompletionRingEquiv,
    RingEquiv.trans_apply, AbsoluteValue.Completion.equiv_apply,
    AbsoluteValue.Completion.toCompletion_coe, UniformSpace.Completion.mapRingEquiv_apply,
    UniformSpace.Completion.map_coe
      (valuationPreservingWithAbsRingEquiv_isometry vK w σ hσ).uniformContinuous,
    AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.ofCompletion_coe]
  rfl

/-- The extended automorphism fixes the embedded completed base field. -/
theorem valuationPreservingCompletionRingEquiv_completionMap
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x)
    (x : vK.Completion) :
    valuationPreservingCompletionRingEquiv vK w σ hσ
        (AbsoluteValue.completionMap vK w.1 w.2 x) =
      AbsoluteValue.completionMap vK w.1 w.2 x := by
  have hfun :
      (fun y : vK.Completion =>
        valuationPreservingCompletionRingEquiv vK w σ hσ
          (AbsoluteValue.completionMap vK w.1 w.2 y)) =
        AbsoluteValue.completionMap vK w.1 w.2 := by
    apply AbsoluteValue.Completion.ext
    · have hcont : Continuous (valuationPreservingCompletionRingEquiv vK w σ hσ) := by
        have hmap : Continuous (UniformSpace.Completion.map
            (valuationPreservingWithAbsRingEquiv vK w σ)) :=
          UniformSpace.Completion.continuous_map
        have hcomp := (AbsoluteValue.Completion.continuous_ofCompletion w.1).comp
          (hmap.comp (AbsoluteValue.Completion.continuous_toCompletion w.1))
        convert hcomp using 1
        funext z
        simp only [valuationPreservingCompletionRingEquiv, RingEquiv.trans_apply,
          AbsoluteValue.Completion.equiv_apply, AbsoluteValue.Completion.equiv_symm_apply,
          UniformSpace.Completion.mapRingEquiv_apply, Function.comp_apply]
      exact hcont.comp (AbsoluteValue.completionMap_isometry vK w.1 w.2).continuous
    · exact (AbsoluteValue.completionMap_isometry vK w.1 w.2).continuous
    · intro y
      have hy : (y : vK.Completion) =
          algebraMap K vK.Completion (WithAbs.equiv vK y) := by
        rw [← AbsoluteValue.toCompletion_eq_algebraMap]
        simp
      rw [hy, AbsoluteValue.completionMap_coe]
      change
        valuationPreservingCompletionRingEquiv vK w σ hσ
            (AbsoluteValue.toCompletion w.1
              (algebraMap K L (WithAbs.equiv vK y))) =
          AbsoluteValue.toCompletion w.1
            (algebraMap K L (WithAbs.equiv vK y))
      rw [valuationPreservingCompletionRingEquiv_toCompletion, σ.commutes]
  exact congrFun hfun x

/-- The completion lift preserves the algebraic localization `L K_v`. -/
theorem valuationPreservingCompletionRingEquiv_mem_localization
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x)
    {z : w.1.Completion} (hz : z ∈ AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    valuationPreservingCompletionRingEquiv vK w σ hσ z ∈
      AbsoluteValue.algebraicLocalization vK w.1 w.2 := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  refine IntermediateField.adjoin_induction
    (F := vK.Completion) (s := Set.range (AbsoluteValue.toCompletion w.1))
    (motive := fun x _ => valuationPreservingCompletionRingEquiv vK w σ hσ x ∈ E)
    ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    rcases hx with ⟨a, rfl⟩
    rw [valuationPreservingCompletionRingEquiv_toCompletion]
    exact IntermediateField.subset_adjoin vK.Completion _ ⟨σ a, rfl⟩
  · intro x
    change
      valuationPreservingCompletionRingEquiv vK w σ hσ
          (AbsoluteValue.completionMap vK w.1 w.2 x) ∈ E
    rw [valuationPreservingCompletionRingEquiv_completionMap]
    exact E.algebraMap_mem x
  · intro x y hx hy hx' hy'
    simpa only [map_add] using E.add_mem hx' hy'
  · intro x hx hx'
    simpa only [map_inv₀] using E.inv_mem hx'
  · intro x y hx hy hx' hy'
    simpa only [map_mul] using E.mul_mem hx' hy'

/-- The inverse completion lift also preserves `L K_v`. -/
theorem valuationPreservingCompletionRingEquiv_symm_mem_localization
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x)
    {z : w.1.Completion} (hz : z ∈ AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    (valuationPreservingCompletionRingEquiv vK w σ hσ).symm z ∈
      AbsoluteValue.algebraicLocalization vK w.1 w.2 := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  refine IntermediateField.adjoin_induction
    (F := vK.Completion) (s := Set.range (AbsoluteValue.toCompletion w.1))
    (motive := fun x _ => (valuationPreservingCompletionRingEquiv vK w σ hσ).symm x ∈ E)
    ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    rcases hx with ⟨a, rfl⟩
    have hgen := valuationPreservingCompletionRingEquiv_toCompletion
      vK w σ hσ (σ⁻¹ a)
    have hsymm :
        (valuationPreservingCompletionRingEquiv vK w σ hσ).symm
            (AbsoluteValue.toCompletion w.1 a) =
          AbsoluteValue.toCompletion w.1 (σ⁻¹ a) := by
      rw [← (valuationPreservingCompletionRingEquiv vK w σ hσ).injective.eq_iff,
        (valuationPreservingCompletionRingEquiv vK w σ hσ).apply_symm_apply]
      simpa using hgen.symm
    rw [hsymm]
    exact IntermediateField.subset_adjoin vK.Completion _ ⟨σ⁻¹ a, rfl⟩
  · intro x
    have hbase := valuationPreservingCompletionRingEquiv_completionMap
      vK w σ hσ x
    have hsymm :
        (valuationPreservingCompletionRingEquiv vK w σ hσ).symm
            (AbsoluteValue.completionMap vK w.1 w.2 x) =
          AbsoluteValue.completionMap vK w.1 w.2 x := by
      rw [← (valuationPreservingCompletionRingEquiv vK w σ hσ).injective.eq_iff,
        (valuationPreservingCompletionRingEquiv vK w σ hσ).apply_symm_apply]
      exact hbase.symm
    change
      (valuationPreservingCompletionRingEquiv vK w σ hσ).symm
          (AbsoluteValue.completionMap vK w.1 w.2 x) ∈ E
    rw [hsymm]
    exact E.algebraMap_mem x
  · intro x y hx hy hx' hy'
    simpa only [map_add] using E.add_mem hx' hy'
  · intro x hx hx'
    simpa only [map_inv₀] using E.inv_mem hx'
  · intro x y hx hy hx' hy'
    simpa only [map_mul] using E.mul_mem hx' hy'

/-- A valuation-preserving automorphism of `L` extends to a
`K_v`-automorphism of the algebraic localization. -/
def valuationPreservingLocalizationAlgEquiv
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
      AbsoluteValue.algebraicLocalization vK w.1 w.2 := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let e := valuationPreservingCompletionRingEquiv vK w σ hσ
  exact
    { toFun := fun z =>
        ⟨e z, valuationPreservingCompletionRingEquiv_mem_localization
          vK w σ hσ z.property⟩
      invFun := fun z =>
        ⟨e.symm z,
          valuationPreservingCompletionRingEquiv_symm_mem_localization
            vK w σ hσ z.property⟩
      left_inv := fun z => by
        apply Subtype.ext
        exact e.symm_apply_apply z
      right_inv := fun z => by
        apply Subtype.ext
        exact e.apply_symm_apply z
      map_mul' := fun x y => by
        apply Subtype.ext
        exact e.map_mul x y
      map_add' := fun x y => by
        apply Subtype.ext
        exact e.map_add x y
      commutes' := fun x => by
        apply Subtype.ext
        exact valuationPreservingCompletionRingEquiv_completionMap
          vK w σ hσ x }

@[simp] theorem valuationPreservingLocalizationAlgEquiv_toLocalization
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : L, w.1 (σ x) = w.1 x) (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    valuationPreservingLocalizationAlgEquiv vK w σ hσ
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (σ x) := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  apply Subtype.ext
  exact valuationPreservingCompletionRingEquiv_toCompletion vK w σ hσ x

end LocalizationLift

section DecompositionEquiv

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
  (w : AbsoluteValueExtension vK L)

include hvK

/-- Membership in the decomposition group supplies equality, not merely
equivalence, of the normalized absolute-value representatives. -/
theorem absoluteValueDecompositionGroup_preserves_absoluteValue
    (σ : absoluteValueDecompositionGroup K w.1) (x : L) :
    w.1 ((σ : L ≃ₐ[K] L) x) = w.1 x := by
  have hσ :=
    (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      vK hvK w (σ : L ≃ₐ[K] L)).mp σ.property
  have hx := congrArg (fun q : AbsoluteValueExtension vK L => q.1 x) hσ
  simpa [absoluteValueExtensionConjugate,
    absoluteValueConjugate, AbsoluteValue.comp] using hx

omit hvK

variable [IsGalois K L]

include hvK

/-- Every automorphism of the algebraic localization over `K_v` preserves its
unique extended absolute value. -/
theorem localizationAbsoluteValue_algEquiv
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2)
    (x :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2 (τ x) =
      AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2 x := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let vhat := AbsoluteValue.completionAbsoluteValue vK
  let wloc := AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
  let : Algebra.IsAlgebraic vK.Completion E :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.1 w.2
  let R := AbsoluteValue.uniqueAlgebraicExtension
    (K := vK.Completion) (L := E) vhat
    (AbsoluteValue.completionAbsoluteValue_complete vK)
    (AbsoluteValue.completionAbsoluteValue_isNontrivial vK hvK)
  have hwloc : wloc = R.extension := by
    apply R.unique
    intro y
    exact AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 y
  let wconj : AbsoluteValue E ℝ :=
    wloc.comp (f := τ.toRingEquiv.toRingHom) τ.injective
  have hwconj : wconj = R.extension := by
    apply R.unique
    intro y
    change wloc (τ (algebraMap vK.Completion E y)) = vhat y
    rw [τ.commutes]
    exact AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 y
  have h := congrArg (fun q : AbsoluteValue E ℝ => q x)
    (hwconj.trans hwloc.symm)
  exact h

omit hvK

/-- Restrict a local automorphism to `L`.  Normality of `L/K` ensures that
the image of the dense algebraic copy of `L` is again that copy. -/
def localizationAlgEquivRestrict
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2) : L ≃ₐ[K] L := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let i : L →+* E := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  letI : Algebra K E := (i.comp (algebraMap K L)).toAlgebra
  let iAlg : L →ₐ[K] E :=
    { __ := i
      commutes' := fun x => by
        change i (algebraMap K L x) = (i.comp (algebraMap K L)) x
        rfl }
  letI : Algebra L E := i.toAlgebra
  letI : IsScalarTower K L E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let τK : E ≃ₐ[K] E :=
    { __ := τ.toRingEquiv
      commutes' := fun x => by
        change τ (i (algebraMap K L x)) = i (algebraMap K L x)
        rw [AbsoluteValue.toAlgebraicLocalization_algebraMap, τ.commutes] }
  exact Normal.algHomEquivAut K E L (τK.toAlgHom.comp iAlg)

/-- The normality restriction is characterized by its action on the embedded
copy of `L`. -/
theorem localizationAlgEquivRestrict_toLocalization
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2)
    (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        (localizationAlgEquivRestrict vK w τ x) =
      τ (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let i : L →+* E := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let : Algebra K E := (i.comp (algebraMap K L)).toAlgebra
  let iAlg : L →ₐ[K] E :=
    { __ := i
      commutes' := fun x => by
        change i (algebraMap K L x) = (i.comp (algebraMap K L)) x
        rfl }
  let : Algebra L E := i.toAlgebra
  let : IsScalarTower K L E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let τK : E ≃ₐ[K] E :=
    { __ := τ.toRingEquiv
      commutes' := fun y => by
        change τ (i (algebraMap K L y)) = i (algebraMap K L y)
        rw [AbsoluteValue.toAlgebraicLocalization_algebraMap, τ.commutes] }
  change i (Normal.algHomEquivAut K E L (τK.toAlgHom.comp iAlg) x) =
    τ (i x)
  simpa [iAlg, τK, AlgHom.restrictNormal', RingHom.algebraMap_toAlgebra] using
    ((τK.toAlgHom.comp iAlg).restrictNormal_commutes L x)

/-- Restriction of a local automorphism belongs to the decomposition group. -/
def localizationToDecompositionGroup
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    absoluteValueDecompositionGroup K w.1 := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  let σ := localizationAlgEquivRestrict vK w τ
  refine ⟨σ, ?_⟩
  intro x
  have habs : w.1 (σ x) = w.1 x := by
    calc
      w.1 (σ x) = AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (σ x)) :=
        (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 (σ x)).symm
      _ = AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (τ (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x)) := by
        rw [localizationAlgEquivRestrict_toLocalization]
      _ = AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) :=
        localizationAbsoluteValue_algEquiv vK hvK w τ _
      _ = w.1 x :=
        AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 x
  rw [habs]

include hvK

/-- Extend an element of the decomposition group from `L` to the algebraic
localization `L_w`. -/
def decompositionGroupToLocalization
    (σ : absoluteValueDecompositionGroup K w.1) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
      AbsoluteValue.algebraicLocalization vK w.1 w.2 :=
  valuationPreservingLocalizationAlgEquiv vK w (σ : L ≃ₐ[K] L)
    (absoluteValueDecompositionGroup_preserves_absoluteValue vK hvK w σ)

omit [IsGalois K L] in
@[simp] theorem decompositionGroupToLocalization_toLocalization
    (σ : absoluteValueDecompositionGroup K w.1) (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    decompositionGroupToLocalization vK hvK w σ
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 ((σ : L ≃ₐ[K] L) x) :=
  valuationPreservingLocalizationAlgEquiv_toLocalization vK w
    (σ : L ≃ₐ[K] L)
    (absoluteValueDecompositionGroup_preserves_absoluteValue vK hvK w σ) x

omit hvK

include hvK

/-- Restriction after extension is the original element of the decomposition
group. -/
theorem localizationToDecompositionGroup_decompositionGroupToLocalization
    (σ : absoluteValueDecompositionGroup K w.1) :
    localizationToDecompositionGroup vK hvK w
        (decompositionGroupToLocalization vK hvK w σ) = σ := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let i := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  apply i.injective
  calc
    i ((localizationToDecompositionGroup vK hvK w
          (decompositionGroupToLocalization vK hvK w σ) :
        L ≃ₐ[K] L) x) =
        decompositionGroupToLocalization vK hvK w σ (i x) :=
      localizationAlgEquivRestrict_toLocalization vK w
        (decompositionGroupToLocalization vK hvK w σ) x
    _ = i ((σ : L ≃ₐ[K] L) x) :=
      decompositionGroupToLocalization_toLocalization vK hvK w σ x

/-- Extension after restriction is the original local automorphism. -/
theorem decompositionGroupToLocalization_localizationToDecompositionGroup
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    decompositionGroupToLocalization vK hvK w
        (localizationToDecompositionGroup vK hvK w τ) = τ := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let i := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let ρ := decompositionGroupToLocalization vK hvK w
    (localizationToDecompositionGroup vK hvK w τ)
  have hρ : ρ.toAlgHom = τ.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    intro z hz
    rcases hz with ⟨x, rfl⟩
    change ρ (i x) = τ (i x)
    rw [decompositionGroupToLocalization_toLocalization]
    change i (localizationAlgEquivRestrict vK w τ x) = τ (i x)
    exact localizationAlgEquivRestrict_toLocalization vK w τ x
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hρ x

omit hvK

include hvK

omit [IsGalois K L] in
/-- Extension from the decomposition group respects composition. -/
theorem decompositionGroupToLocalization_mul
    (σ τ : absoluteValueDecompositionGroup K w.1) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    decompositionGroupToLocalization vK hvK w (σ * τ) =
      decompositionGroupToLocalization vK hvK w σ *
        decompositionGroupToLocalization vK hvK w τ := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let i := AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
  let ρL := decompositionGroupToLocalization vK hvK w (σ * τ)
  let ρR := decompositionGroupToLocalization vK hvK w σ *
    decompositionGroupToLocalization vK hvK w τ
  have hρ : ρL.toAlgHom = ρR.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    intro z hz
    rcases hz with ⟨x, rfl⟩
    change ρL (i x) = ρR (i x)
    calc
      ρL (i x) = i (((σ * τ : absoluteValueDecompositionGroup K w.1) :
          L ≃ₐ[K] L) x) :=
        decompositionGroupToLocalization_toLocalization vK hvK w (σ * τ) x
      _ = i ((σ : L ≃ₐ[K] L) ((τ : L ≃ₐ[K] L) x)) := rfl
      _ = decompositionGroupToLocalization vK hvK w σ
          (i ((τ : L ≃ₐ[K] L) x)) :=
        (decompositionGroupToLocalization_toLocalization
          vK hvK w σ ((τ : L ≃ₐ[K] L) x)).symm
      _ = decompositionGroupToLocalization vK hvK w σ
          (decompositionGroupToLocalization vK hvK w τ (i x)) := by
        exact congrArg (decompositionGroupToLocalization vK hvK w σ)
          (decompositionGroupToLocalization_toLocalization
            vK hvK w τ x).symm
      _ = ρR (i x) := rfl
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hρ x

omit hvK

include hvK

/-- The localization and decomposition comparison (decomposition groups): for a possibly infinite Galois
extension, the decomposition group at `w` is canonically isomorphic to the
Galois group of the algebraic localization over `K_v`. -/
def decompositionGroupEquivAlgebraicLocalizationAut :
    absoluteValueDecompositionGroup K w.1 ≃*
      (letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
       letI : SMul K w.1.Completion := hK.toSMul
       letI := AbsoluteValue.completionAlgebra vK w.1 w.2
       AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
         AbsoluteValue.algebraicLocalization vK w.1 w.2) where
  toFun := decompositionGroupToLocalization vK hvK w
  invFun := localizationToDecompositionGroup vK hvK w
  left_inv := localizationToDecompositionGroup_decompositionGroupToLocalization
    vK hvK w
  right_inv :=
    decompositionGroupToLocalization_localizationToDecompositionGroup vK hvK w
  map_mul' := decompositionGroupToLocalization_mul vK hvK w

@[simp] theorem localizationRamificationGroups_decompositionGroupEquiv_apply
    (σ : absoluteValueDecompositionGroup K w.1) :
    decompositionGroupEquivAlgebraicLocalizationAut vK hvK w σ =
      decompositionGroupToLocalization vK hvK w σ :=
  rfl

@[simp] theorem localizationRamificationGroups_decompositionGroupEquiv_symm_apply
    (τ :
      letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI := AbsoluteValue.completionAlgebra vK w.1 w.2
      AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
        AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    (decompositionGroupEquivAlgebraicLocalizationAut vK hvK w).symm τ =
      localizationToDecompositionGroup vK hvK w τ :=
  rfl

@[simp] theorem localizationRamificationGroups_decompositionGroupEquiv_toLocalization
    (σ : absoluteValueDecompositionGroup K w.1) (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    decompositionGroupEquivAlgebraicLocalizationAut vK hvK w σ
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 ((σ : L ≃ₐ[K] L) x) :=
  decompositionGroupToLocalization_toLocalization vK hvK w σ x

omit hvK

end DecompositionEquiv

end HilbertRamification

end

end
