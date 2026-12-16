-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0161
public import DZ436.P0154
public import DZ436.P0156
public import DZ436.P0163
public import DZ436.P0160
public import DZ436.P0158
public import DZ436.P0148
public import DZ436.P0034
public import DZ436.P0030

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.ChangedCompletedPrimitiveAction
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
# The completed theta-intertwining theorem: primitive action for the changed completed level

The theta relation in the completed theta-intertwining theorem uses the source parameter `u⁻¹T`.  We first
prove, genuinely by Eisenstein over `(AlgebraicClosure κ)[[T]]`, that its
primitive polynomial stays irreducible over the completed maximal-unramified
Laurent field.  We then enumerate its roots by source Lubin--Tate unit
brackets and show that every such primitive point generates the splitting
field.

The theta unit `u` and a source Lubin--Tate bracket unit `a` are deliberately
kept as distinct parameters.  Repository index `n` is division level `n + 1`.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicChangedCompletedPrimitiveActionBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

/-- The image of the source unit `u⁻¹` in
`(AlgebraicClosure κ)[[T]]`. -/
noncomputable def equalCharacteristicChangedCompletedSourceUnit
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) :
    (AlgebraicClosure F.residueField)⟦X⟧ˣ :=
  Units.map
    (PowerSeries.map
      (algebraMap F.residueField (AlgebraicClosure F.residueField)))
    (equalCharacteristicThetaSourceUnit u)

/-- The integral primitive polynomial for source parameter `u⁻¹T`,
after coefficientwise extension to `(AlgebraicClosure κ)[[T]]`. -/
noncomputable def equalCharacteristicChangedCompletedIntegralPrimitivePolynomial
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Polynomial (AlgebraicClosure F.residueField)⟦X⟧ :=
  (equalCharacteristicChangedIntegralPrimitivePolynomial F
      (equalCharacteristicThetaSourceUnit u) n).map
    (PowerSeries.map
      (algebraMap F.residueField (AlgebraicClosure F.residueField)))

/-- The changed integral primitive polynomial remains monic after scalar extension. -/
theorem equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_monic
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial F u n).Monic :=
  (equalCharacteristicChangedIntegralPrimitivePolynomial_monic F
    (equalCharacteristicThetaSourceUnit u) n).map _

/-- The completed integral primitive polynomial has degree `(q - 1) * q ^ n`. -/
theorem equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_natDegree
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial F u n).natDegree =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  rw [equalCharacteristicChangedCompletedIntegralPrimitivePolynomial,
    (equalCharacteristicChangedIntegralPrimitivePolynomial_monic F
      (equalCharacteristicThetaSourceUnit u) n).natDegree_map,
    equalCharacteristicChangedIntegralPrimitivePolynomial_natDegree]

/-- Passage from the changed integral polynomial to Laurent series agrees
with the completed coefficientwise base change. -/
theorem equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_map
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial F u n).map
        (algebraMap (AlgebraicClosure F.residueField)⟦X⟧
          (equalCharacteristicCompletedUnramifiedField F.residueField)) =
      equalCharacteristicChangedCompletedPrimitivePolynomial F u n := by
  rw [equalCharacteristicChangedCompletedIntegralPrimitivePolynomial,
    Polynomial.map_map,
    equalCharacteristicPowerSeriesLaurent_baseChange_commutes,
    ← Polynomial.map_map]
  rfl

/-- Modulo `T`, the completed changed primitive polynomial is its single
leading monomial. -/
theorem equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_map_constantCoeff
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial F u n).map
        (PowerSeries.constantCoeff
          (R := AlgebraicClosure F.residueField)) =
      Polynomial.X ^
        ((Nat.card F.residueField - 1) * Nat.card F.residueField ^ n) := by
  rw [equalCharacteristicChangedCompletedIntegralPrimitivePolynomial,
    Polynomial.map_map]
  have hcomp :
      (PowerSeries.constantCoeff
          (R := AlgebraicClosure F.residueField)).comp
          (PowerSeries.map
            (algebraMap F.residueField (AlgebraicClosure F.residueField))) =
        (algebraMap F.residueField (AlgebraicClosure F.residueField)).comp
          (PowerSeries.constantCoeff (R := F.residueField)) := by
    ext f
    simp only [RingHom.comp_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  rw [hcomp, ← Polynomial.map_map,
    equalCharacteristicChangedIntegralPrimitivePolynomial_map_constantCoeff]
  simp

/-- The constant coefficient is the mapped unit times `T`, rather than
merely `T`; this is the point at which the source `u⁻¹T` matters. -/
theorem equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_coeff_zero
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial F u n).coeff 0 =
      (equalCharacteristicChangedCompletedSourceUnit F u :
        (AlgebraicClosure F.residueField)⟦X⟧) * PowerSeries.X := by
  rw [equalCharacteristicChangedCompletedIntegralPrimitivePolynomial,
    Polynomial.coeff_map,
    equalCharacteristicChangedIntegralPrimitivePolynomial_coeff_zero]
  simp [equalCharacteristicChangedIntegralUniformizer,
    equalCharacteristicChangedCompletedSourceUnit]

private theorem equalCharacteristicChangedCompletedIntegralUniformizer_notMem_span_X_sq
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) :
    (equalCharacteristicChangedCompletedSourceUnit F u :
        (AlgebraicClosure F.residueField)⟦X⟧) * PowerSeries.X ∉
      (Ideal.span
        ({PowerSeries.X} :
          Set (AlgebraicClosure F.residueField)⟦X⟧)) ^ 2 := by
  intro h
  let a := equalCharacteristicChangedCompletedSourceUnit F u
  have hmul :=
    ((Ideal.span
      ({PowerSeries.X} :
        Set (AlgebraicClosure F.residueField)⟦X⟧)) ^ 2).mul_mem_left
      ((a⁻¹ : (AlgebraicClosure F.residueField)⟦X⟧ˣ) :
        (AlgebraicClosure F.residueField)⟦X⟧) h
  have hcancel :
      ((a⁻¹ : (AlgebraicClosure F.residueField)⟦X⟧ˣ) :
        (AlgebraicClosure F.residueField)⟦X⟧) *
          ((a : (AlgebraicClosure F.residueField)⟦X⟧) * PowerSeries.X) =
        PowerSeries.X := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [hcancel] at hmul
  exact powerSeries_X_notMem_span_X_sq
    (AlgebraicClosure F.residueField) hmul

/-- The completed integral source polynomial is genuinely Eisenstein at
`(T)`. -/
theorem equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_isEisensteinAt
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial F u n).IsEisensteinAt
      (Ideal.span
        ({PowerSeries.X} :
          Set (AlgebraicClosure F.residueField)⟦X⟧)) := by
  let Q := equalCharacteristicChangedCompletedIntegralPrimitivePolynomial F u n
  let d := (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n
  have hmonic : Q.Monic :=
    equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_monic F u n
  refine hmonic.isEisensteinAt_of_mem_of_notMem
    PowerSeries.span_X_isPrime.ne_top ?_ ?_
  · intro i hi
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    have hcoeff :
        PowerSeries.constantCoeff
            ((equalCharacteristicChangedCompletedIntegralPrimitivePolynomial
              F u n).coeff i) =
          (Polynomial.X ^ d :
            Polynomial (AlgebraicClosure F.residueField)).coeff i := by
      simpa only [Polynomial.coeff_map, d] using
        congrArg
          (fun p : Polynomial (AlgebraicClosure F.residueField) ↦ p.coeff i)
          (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_map_constantCoeff
            F u n)
    have hid : i < d := by
      simpa [Q, d,
        equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_natDegree]
        using hi
    simpa [d, Polynomial.coeff_X_pow, ne_of_lt hid] using hcoeff
  · rw [equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_coeff_zero]
    exact equalCharacteristicChangedCompletedIntegralUniformizer_notMem_span_X_sq F u

/-- The completed integral primitive polynomial is irreducible by Eisenstein's criterion. -/
theorem equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_irreducible
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Irreducible
      (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial F u n) := by
  apply
    (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_isEisensteinAt
      F u n).irreducible
      PowerSeries.span_X_isPrime
      (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_monic
        F u n).isPrimitive
  rw [equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_natDegree]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (Nat.pow_pos Nat.card_pos)

/-- The source primitive polynomial remains irreducible over the completed
maximal-unramified Laurent field. -/
theorem equalCharacteristicChangedCompletedPrimitivePolynomial_irreducible
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Irreducible (equalCharacteristicChangedCompletedPrimitivePolynomial F u n) := by
  have hmap :
      Irreducible
        ((equalCharacteristicChangedCompletedIntegralPrimitivePolynomial F u n).map
          (algebraMap (AlgebraicClosure F.residueField)⟦X⟧
            (equalCharacteristicCompletedUnramifiedField F.residueField))) :=
    (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_monic
      F u n).irreducible_iff_irreducible_map_fraction_map.mp
      (equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_irreducible
        F u n)
  rwa [equalCharacteristicChangedCompletedIntegralPrimitivePolynomial_map] at hmap

/-- The coefficientwise Laurent base map into the changed completed level. -/
noncomputable def equalCharacteristicChangedCompletedLevelBaseHom
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    F.residueField⸨X⸩ →+*
      equalCharacteristicChangedCompletedLevelField F u n :=
  (algebraMap
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedLevelField F u n)).comp
    (algebraMap F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField))

/-- The residue-field coefficient map into the changed completed level. -/
noncomputable def equalCharacteristicChangedCompletedLevelResidueHom
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    F.residueField →+*
      equalCharacteristicChangedCompletedLevelField F u n :=
  (equalCharacteristicChangedCompletedLevelBaseHom F u n).comp
    (algebraMap F.residueField F.residueField⸨X⸩)

/-- The completed base map sends the changed source uniformizer to the level uniformizer. -/
@[simp]
theorem equalCharacteristicChangedCompletedLevelBaseHom_sourceUniformizer
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedCompletedLevelBaseHom F u n
        (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u)) =
      equalCharacteristicChangedCompletedLevelUniformizer F u n := by
  rw [equalCharacteristicChangedCompletedLevelBaseHom, RingHom.comp_apply]
  rfl

/-- The chosen changed completed primitive point is nonzero. -/
theorem equalCharacteristicChangedCompletedPrimitiveRoot_ne_zero
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedCompletedPrimitiveRoot F u n ≠ 0 := by
  intro hzero
  apply equalCharacteristicChangedCompletedPrimitiveRoot_not_torsion_pred F u n
  change equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicChangedCompletedLevelUniformizer F u n) n
      (equalCharacteristicChangedCompletedPrimitiveRoot F u n) = 0
  rw [hzero, map_zero]

/-- The source LT bracket image attached to a bracket unit `a`.  The theta
unit is the separate parameter `u`. -/
noncomputable def equalCharacteristicChangedCompletedUnitRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicChangedCompletedLevelField F u n :=
  equalCharacteristicLubinTateAmbientBracket F
    (equalCharacteristicChangedCompletedLevelResidueHom F u n)
    (equalCharacteristicChangedCompletedLevelUniformizer F u n) (n + 1)
    (a : F.residueField⟦X⟧)
    (equalCharacteristicChangedCompletedPrimitiveRoot F u n)

private theorem equalCharacteristicChangedActionPiPolynomial_eval₂
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (f : F.residueField⸨X⸩ →+* A) (x : A) :
    Polynomial.eval₂ f x
        (equalCharacteristicChangedPiPolynomial F
          (equalCharacteristicThetaSourceUnit u)) =
      equalCharacteristicLubinTateAmbientPiEnd F
        (f (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) x := by
  rw [equalCharacteristicChangedPiPolynomial_eq]
  simp [equalCharacteristicLubinTateAmbientPiEnd_apply]

private theorem equalCharacteristicChangedActionPiPolynomialIterate_eval₂
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (f : F.residueField⸨X⸩ →+* A) (n : ℕ) (x : A) :
    Polynomial.eval₂ f x
        (equalCharacteristicChangedPiPolynomialIterate F
          (equalCharacteristicThetaSourceUnit u) n) =
      equalCharacteristicLubinTateAmbientPiIterate F
        (f (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) n x := by
  have hfun :
      (fun y : A ↦ Polynomial.eval₂ f y
        (equalCharacteristicChangedPiPolynomial F
          (equalCharacteristicThetaSourceUnit u))) =
      (fun y : A ↦ equalCharacteristicLubinTateAmbientPiEnd F
        (f (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) y) := by
    funext y
    exact equalCharacteristicChangedActionPiPolynomial_eval₂ F u f y
  calc
    Polynomial.eval₂ f x
        (equalCharacteristicChangedPiPolynomialIterate F
          (equalCharacteristicThetaSourceUnit u) n) =
        (fun y : A ↦ Polynomial.eval₂ f y
          (equalCharacteristicChangedPiPolynomial F
            (equalCharacteristicThetaSourceUnit u)))^[n] x := by
      rw [equalCharacteristicChangedPiPolynomialIterate,
        Polynomial.iterate_comp_eval₂, Polynomial.eval₂_X]
    _ = (fun y : A ↦ equalCharacteristicLubinTateAmbientPiEnd F
        (f (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) y)^[n] x := by
      exact congrArg (fun g : A → A ↦ g^[n] x) hfun
    _ = equalCharacteristicLubinTateAmbientPiIterate F
        (f (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) n x :=
      (equalCharacteristicLubinTateAmbientPiIterate_eq_function_iterate F
        (f (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) n x).symm

private theorem equalCharacteristicChangedActionPrimitivePolynomial_eval₂
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (f : F.residueField⸨X⸩ →+* A) (n : ℕ) (x : A) :
    Polynomial.eval₂ f x
        (equalCharacteristicChangedPrimitivePolynomial F
          (equalCharacteristicThetaSourceUnit u) n) =
      equalCharacteristicLubinTateAmbientPiIterate F
          (f (equalCharacteristicChangedLaurentUniformizer F
            (equalCharacteristicThetaSourceUnit u))) n x ^
          (Nat.card F.residueField - 1) +
        f (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u)) := by
  rw [equalCharacteristicChangedPrimitivePolynomial_eq,
    Polynomial.eval₂_add, Polynomial.eval₂_pow,
    equalCharacteristicChangedActionPiPolynomialIterate_eval₂,
    Polynomial.eval₂_C]

/-- Every source LT unit bracket of the chosen point is again a root of the
completed source primitive polynomial. -/
theorem equalCharacteristicChangedCompletedUnitRoot_isRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (a : F.residueField⟦X⟧ˣ) :
    ((equalCharacteristicChangedCompletedPrimitivePolynomial F u n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicChangedCompletedLevelField F u n))).IsRoot
      (equalCharacteristicChangedCompletedUnitRoot F u n a) := by
  let z := equalCharacteristicChangedCompletedUnitRoot F u n a
  let x := equalCharacteristicChangedCompletedPrimitiveRoot F u n
  let t := equalCharacteristicChangedCompletedLevelUniformizer F u n
  let ι := equalCharacteristicChangedCompletedLevelResidueHom F u n
  let c := PowerSeries.coeff 0 (a : F.residueField⟦X⟧)
  have hc : c ≠ 0 := powerSeries_unit_coeff_zero_ne_zero a
  have hcpow : c ^ (Nat.card F.residueField - 1) = 1 := by
    let := Fintype.ofFinite F.residueField
    simpa only [Nat.card_eq_fintype_card] using
      FiniteField.pow_card_sub_one_eq_one c hc
  have hziterate :
      equalCharacteristicLubinTateAmbientPiIterate F t n z =
        ι c * equalCharacteristicLubinTateAmbientPiIterate F t n x := by
    simpa [z, x, t, ι, c, equalCharacteristicChangedCompletedUnitRoot] using
      equalCharacteristicLubinTateAmbientPrimitive_iterate_bracket F
        (equalCharacteristicChangedCompletedLevelResidueHom F u n)
        (equalCharacteristicChangedCompletedLevelUniformizer F u n) n
        (a : F.residueField⟦X⟧)
        (equalCharacteristicChangedCompletedPrimitiveRoot F u n)
        (equalCharacteristicChangedCompletedPrimitiveRoot_torsion F u n)
  have hxEquation :=
    equalCharacteristicChangedCompletedPrimitiveRoot_equation F u n
  have hzEquation :
      equalCharacteristicLubinTateAmbientPiIterate F t n z ^
            (Nat.card F.residueField - 1) + t = 0 := by
    rw [hziterate, mul_pow, ← map_pow, hcpow, map_one, one_mul]
    exact hxEquation
  change Polynomial.eval z
      ((equalCharacteristicChangedCompletedPrimitivePolynomial F u n).map
        (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicChangedCompletedLevelField F u n))) = 0
  unfold equalCharacteristicChangedCompletedPrimitivePolynomial
  rw [Polynomial.eval_map, Polynomial.eval₂_map,
    equalCharacteristicChangedActionPrimitivePolynomial_eval₂]
  have ht :
      ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicChangedCompletedLevelField F u n)).comp
          (algebraMap F.residueField⸨X⸩
            (equalCharacteristicCompletedUnramifiedField F.residueField)))
          (equalCharacteristicChangedLaurentUniformizer F
            (equalCharacteristicThetaSourceUnit u)) =
        equalCharacteristicChangedCompletedLevelUniformizer F u n := by
    rfl
  rw [ht]
  exact hzEquation

/-- A source LT bracket is a polynomial expression in its input over the
completed-unramified base. -/
theorem equalCharacteristicChangedCompletedAmbientBracket_mem_adjoin
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n m : ℕ)
    (a : F.residueField⟦X⟧)
    (z : equalCharacteristicChangedCompletedLevelField F u n) :
    equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicChangedCompletedLevelResidueHom F u n)
        (equalCharacteristicChangedCompletedLevelUniformizer F u n) m a z ∈
      Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({z} : Set (equalCharacteristicChangedCompletedLevelField F u n)) := by
  let A := equalCharacteristicCompletedUnramifiedField F.residueField
  let E := equalCharacteristicChangedCompletedLevelField F u n
  let t : E := equalCharacteristicChangedCompletedLevelUniformizer F u n
  let S : Subalgebra A E := Algebra.adjoin A ({z} : Set E)
  have hz : z ∈ S := Algebra.subset_adjoin (Set.mem_singleton z)
  have ht : t ∈ S := by
    change algebraMap A E
      (equalCharacteristicChangedCompletedBaseUniformizer F u) ∈ S
    exact S.algebraMap_mem _
  have hcoeff (c : F.residueField) :
      equalCharacteristicChangedCompletedLevelResidueHom F u n c ∈ S := by
    rw [equalCharacteristicChangedCompletedLevelResidueHom, RingHom.comp_apply,
      equalCharacteristicChangedCompletedLevelBaseHom, RingHom.comp_apply]
    exact S.algebraMap_mem _
  have hiterate (i : ℕ) :
      equalCharacteristicLubinTateAmbientPiIterate F t i z ∈ S := by
    induction i with
    | zero =>
        simpa [equalCharacteristicLubinTateAmbientPiIterate_zero] using hz
    | succ i ih =>
        rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
          ← equalCharacteristicLubinTateAmbientPiEnd_iterate,
          equalCharacteristicLubinTateAmbientPiEnd_apply]
        exact S.add_mem (S.pow_mem ih _) (S.mul_mem ht ih)
  rw [equalCharacteristicLubinTateAmbientBracket_apply]
  exact S.sum_mem fun i _ ↦ S.mul_mem (hcoeff _) (hiterate i)

/-- The visible source unit parameter root. -/
noncomputable def equalCharacteristicChangedCompletedUnitParameterRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicChangedCompletedLevelField F u n :=
  equalCharacteristicChangedCompletedUnitRoot F u n
    (equalCharacteristicLubinTateUnitParameterUnit F n a)

/-- Distinct visible source unit parameters give distinct roots. -/
theorem equalCharacteristicChangedCompletedUnitParameterRoot_injective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Function.Injective
      (equalCharacteristicChangedCompletedUnitParameterRoot F u n) := by
  intro a b hab
  apply equalCharacteristicLubinTateUnitParameter_eq_of_coeff_eq F n a b
  exact equalCharacteristicLubinTateAmbientPrimitive_bracket_eq_coeff F
    (equalCharacteristicChangedCompletedLevelResidueHom F u n)
    (equalCharacteristicChangedCompletedLevelUniformizer F u n) n
    (equalCharacteristicChangedCompletedPrimitiveRoot F u n)
    (equalCharacteristicChangedCompletedPrimitiveRoot_torsion F u n)
    (equalCharacteristicChangedCompletedPrimitiveRoot_not_torsion_pred F u n)
    (equalCharacteristicLubinTateUnitParameterSeries F n a)
    (equalCharacteristicLubinTateUnitParameterSeries F n b) hab

/-- Each unit parameter produces a root of the changed completed primitive polynomial. -/
theorem equalCharacteristicChangedCompletedUnitParameterRoot_isRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    ((equalCharacteristicChangedCompletedPrimitivePolynomial F u n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicChangedCompletedLevelField F u n))).IsRoot
      (equalCharacteristicChangedCompletedUnitParameterRoot F u n a) := by
  simpa [equalCharacteristicChangedCompletedUnitParameterRoot] using
    equalCharacteristicChangedCompletedUnitRoot_isRoot F u n
      (equalCharacteristicLubinTateUnitParameterUnit F n a)

/-- The completed source primitive polynomial is separable. -/
theorem equalCharacteristicChangedCompletedPrimitivePolynomial_separable
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).Separable := by
  unfold equalCharacteristicChangedCompletedPrimitivePolynomial
  exact (equalCharacteristicChangedPrimitivePolynomial_separable F
    (equalCharacteristicThetaSourceUnit u) n).map

/-- A visible source unit parameter as an element of the full root set. -/
noncomputable def equalCharacteristicChangedCompletedUnitParameterRootSet
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).rootSet
      (equalCharacteristicChangedCompletedLevelField F u n) :=
  ⟨equalCharacteristicChangedCompletedUnitParameterRoot F u n a,
    Polynomial.mem_rootSet.mpr
      ⟨(equalCharacteristicChangedCompletedPrimitivePolynomial_monic F u n).ne_zero,
        by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]
          exact equalCharacteristicChangedCompletedUnitParameterRoot_isRoot F u n a⟩⟩

/-- Distinct unit parameters give distinct completed primitive roots. -/
theorem equalCharacteristicChangedCompletedUnitParameterRootSet_injective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Function.Injective
      (equalCharacteristicChangedCompletedUnitParameterRootSet F u n) := by
  intro a b hab
  apply equalCharacteristicChangedCompletedUnitParameterRoot_injective F u n
  exact congrArg Subtype.val hab

/-- The completed changed primitive polynomial has the expected number of
roots in its splitting field. -/
theorem equalCharacteristicChangedCompletedPrimitiveRootSet_natCard
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Nat.card
        ((equalCharacteristicChangedCompletedPrimitivePolynomial F u n).rootSet
          (equalCharacteristicChangedCompletedLevelField F u n)) =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  rw [Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree
      (equalCharacteristicChangedCompletedPrimitivePolynomial_separable F u n)
      (equalCharacteristicChangedCompletedPrimitivePolynomial_splits F u n),
    equalCharacteristicChangedCompletedPrimitivePolynomial_natDegree]

/-- Visible source LT unit parameters enumerate every primitive root. -/
theorem equalCharacteristicChangedCompletedUnitParameterRootSet_bijective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Function.Bijective
      (equalCharacteristicChangedCompletedUnitParameterRootSet F u n) := by
  apply (Nat.bijective_iff_injective_and_card
    (equalCharacteristicChangedCompletedUnitParameterRootSet F u n)).mpr
  exact
    ⟨equalCharacteristicChangedCompletedUnitParameterRootSet_injective F u n,
      (equalCharacteristicLubinTateUnitParameter_natCard F n).trans
        (equalCharacteristicChangedCompletedPrimitiveRootSet_natCard F u n).symm⟩

/-- Every visible parameter root is a source bracket polynomial in the
chosen primitive point. -/
theorem equalCharacteristicChangedCompletedUnitParameterRoot_mem_adjoin
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicChangedCompletedUnitParameterRoot F u n a ∈
      Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({equalCharacteristicChangedCompletedPrimitiveRoot F u n} :
          Set (equalCharacteristicChangedCompletedLevelField F u n)) := by
  let A := equalCharacteristicCompletedUnramifiedField F.residueField
  let E := equalCharacteristicChangedCompletedLevelField F u n
  let x : E := equalCharacteristicChangedCompletedPrimitiveRoot F u n
  let t : E := equalCharacteristicChangedCompletedLevelUniformizer F u n
  let S : Subalgebra A E := Algebra.adjoin A ({x} : Set E)
  have hx : x ∈ S := Algebra.subset_adjoin (Set.mem_singleton x)
  have ht : t ∈ S := by
    change algebraMap A E
      (equalCharacteristicChangedCompletedBaseUniformizer F u) ∈ S
    exact S.algebraMap_mem _
  have hcoeff (c : F.residueField) :
      equalCharacteristicChangedCompletedLevelResidueHom F u n c ∈ S := by
    rw [equalCharacteristicChangedCompletedLevelResidueHom, RingHom.comp_apply,
      equalCharacteristicChangedCompletedLevelBaseHom, RingHom.comp_apply]
    exact S.algebraMap_mem _
  have hiterate (i : ℕ) :
      equalCharacteristicLubinTateAmbientPiIterate F t i x ∈ S := by
    induction i with
    | zero =>
        simpa [equalCharacteristicLubinTateAmbientPiIterate_zero] using hx
    | succ i ih =>
        rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
          ← equalCharacteristicLubinTateAmbientPiEnd_iterate,
          equalCharacteristicLubinTateAmbientPiEnd_apply]
        exact S.add_mem (S.pow_mem ih _) (S.mul_mem ht ih)
  change equalCharacteristicLubinTateAmbientBracket F
      (equalCharacteristicChangedCompletedLevelResidueHom F u n) t (n + 1)
      (equalCharacteristicLubinTateUnitParameterSeries F n a) x ∈ S
  rw [equalCharacteristicLubinTateAmbientBracket_apply]
  exact S.sum_mem fun i _ ↦ S.mul_mem (hcoeff _) (hiterate i)

/-- Every root lies in the subfield generated by the chosen primitive
point. -/
theorem equalCharacteristicChangedCompletedPrimitiveRootSet_subset_adjoin
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ((equalCharacteristicChangedCompletedPrimitivePolynomial F u n).rootSet
        (equalCharacteristicChangedCompletedLevelField F u n) :
      Set (equalCharacteristicChangedCompletedLevelField F u n)) ⊆
      Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({equalCharacteristicChangedCompletedPrimitiveRoot F u n} :
          Set (equalCharacteristicChangedCompletedLevelField F u n)) := by
  intro y hy
  let yroot :=
    (show (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).rootSet
        (equalCharacteristicChangedCompletedLevelField F u n) from ⟨y, hy⟩)
  obtain ⟨a, ha⟩ :=
    (equalCharacteristicChangedCompletedUnitParameterRootSet_bijective
      F u n).surjective yroot
  have hay : equalCharacteristicChangedCompletedUnitParameterRoot F u n a = y :=
    congrArg Subtype.val ha
  rw [← hay]
  exact equalCharacteristicChangedCompletedUnitParameterRoot_mem_adjoin F u n a

/-- The chosen primitive source point generates its completed splitting
field. -/
theorem equalCharacteristicChangedCompletedPrimitiveRoot_adjoin_eq_top
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({equalCharacteristicChangedCompletedPrimitiveRoot F u n} :
          Set (equalCharacteristicChangedCompletedLevelField F u n)) = ⊤ := by
  have hall :
      Algebra.adjoin
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          ((equalCharacteristicChangedCompletedPrimitivePolynomial F u n).rootSet
            (equalCharacteristicChangedCompletedLevelField F u n) :
            Set (equalCharacteristicChangedCompletedLevelField F u n)) ≤
        Algebra.adjoin
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          ({equalCharacteristicChangedCompletedPrimitiveRoot F u n} :
            Set (equalCharacteristicChangedCompletedLevelField F u n)) :=
    Algebra.adjoin_le
      (equalCharacteristicChangedCompletedPrimitiveRootSet_subset_adjoin F u n)
  rw [equalCharacteristicChangedCompletedPrimitivePolynomial_adjoin_rootSet] at hall
  exact top_unique hall

/-- Every source LT unit bracket of the primitive point is itself a
primitive generator of the completed level field. -/
theorem equalCharacteristicChangedCompletedUnitRoot_adjoin_eq_top
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (a : F.residueField⟦X⟧ˣ) :
    Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({equalCharacteristicChangedCompletedUnitRoot F u n a} :
          Set (equalCharacteristicChangedCompletedLevelField F u n)) = ⊤ := by
  let x := equalCharacteristicChangedCompletedPrimitiveRoot F u n
  let y := equalCharacteristicChangedCompletedUnitRoot F u n a
  let ι := equalCharacteristicChangedCompletedLevelResidueHom F u n
  let t := equalCharacteristicChangedCompletedLevelUniformizer F u n
  have hrecover :
      equalCharacteristicLubinTateAmbientBracket F ι t (n + 1)
          ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) y = x := by
    change equalCharacteristicLubinTateAmbientBracket F ι t (n + 1)
        ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
        (equalCharacteristicLubinTateAmbientBracket F ι t (n + 1)
          (a : F.residueField⟦X⟧) x) = x
    rw [← equalCharacteristicLubinTateAmbientBracket_mul_apply_of_torsion
      F ι t (n + 1)
      ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
      (a : F.residueField⟦X⟧) x
      (equalCharacteristicChangedCompletedPrimitiveRoot_torsion F u n)]
    have hmul :
        ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) *
            (a : F.residueField⟦X⟧) = 1 := by
      exact Units.inv_mul a
    rw [hmul]
    simp [equalCharacteristicLubinTateAmbientBracket_apply]
  have hxmem :
      x ∈ Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({y} : Set (equalCharacteristicChangedCompletedLevelField F u n)) := by
    rw [← hrecover]
    exact equalCharacteristicChangedCompletedAmbientBracket_mem_adjoin
      F u n (n + 1)
      ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) y
  have hle :
      Algebra.adjoin
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          ({x} : Set (equalCharacteristicChangedCompletedLevelField F u n)) ≤
        Algebra.adjoin
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          ({y} : Set (equalCharacteristicChangedCompletedLevelField F u n)) := by
    apply Algebra.adjoin_le
    intro z hz
    simpa only [Set.mem_singleton_iff] using hz ▸ hxmem
  rw [show Algebra.adjoin
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      ({x} : Set (equalCharacteristicChangedCompletedLevelField F u n)) = ⊤ by
        simpa [x] using
          equalCharacteristicChangedCompletedPrimitiveRoot_adjoin_eq_top F u n]
      at hle
  exact top_unique hle

/-- The chosen changed primitive point is integral over the completed
maximal-unramified base. -/
theorem equalCharacteristicChangedCompletedPrimitiveRoot_isIntegral
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IsIntegral
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedPrimitiveRoot F u n) := by
  refine ⟨equalCharacteristicChangedCompletedPrimitivePolynomial F u n,
    equalCharacteristicChangedCompletedPrimitivePolynomial_monic F u n, ?_⟩
  rw [← Polynomial.eval_map]
  exact equalCharacteristicChangedCompletedPrimitiveRoot_isRoot F u n

/-- The completed source primitive polynomial is the minimal polynomial of
the chosen primitive point. -/
theorem equalCharacteristicChangedCompletedPrimitiveRoot_minpoly
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    minpoly (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicChangedCompletedPrimitiveRoot F u n) =
      equalCharacteristicChangedCompletedPrimitivePolynomial F u n := by
  have hroot :
      Polynomial.aeval (equalCharacteristicChangedCompletedPrimitiveRoot F u n)
          (equalCharacteristicChangedCompletedPrimitivePolynomial F u n) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact equalCharacteristicChangedCompletedPrimitiveRoot_isRoot F u n
  have hmin := minpoly.eq_of_irreducible
    (equalCharacteristicChangedCompletedPrimitivePolynomial_irreducible F u n)
    hroot
  rw [(equalCharacteristicChangedCompletedPrimitivePolynomial_monic F u n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

/-- The power basis generated by the completed primitive source point. -/
noncomputable def equalCharacteristicChangedCompletedPrimitivePowerBasis
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    PowerBasis
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedLevelField F u n) :=
  PowerBasis.ofAdjoinEqTop
    (equalCharacteristicChangedCompletedPrimitiveRoot_isIntegral F u n)
    (equalCharacteristicChangedCompletedPrimitiveRoot_adjoin_eq_top F u n)

/-- The completed primitive power basis has the distinguished root as generator. -/
@[simp]
theorem equalCharacteristicChangedCompletedPrimitivePowerBasis_gen
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedPrimitivePowerBasis F u n).gen =
      equalCharacteristicChangedCompletedPrimitiveRoot F u n :=
  PowerBasis.ofAdjoinEqTop_gen _ _

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusFixedFieldPrimitive
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: the fixed-field primitive point over the completed base

The direct theta value has the changed completed primitive polynomial as
its minimal polynomial over the completed maximal-unramified Laurent field.
Comparing degrees shows that this point generates the whole completed level.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldCompletedPrimitiveBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

/-- Provides the instance `equalCharacteristicCompletedFrobeniusIdentificationLevelCharP`. -/
instance equalCharacteristicCompletedFrobeniusIdentificationLevelCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    CharP (equalCharacteristicCompletedLevelField F n)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)).injective
    F.residueCharacteristic

private theorem equalCharacteristicDirectTargetCompletedPrimitivePolynomial_eq
    (F : LocalField.{u, v} K)
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedCompletedPrimitivePolynomial F a⁻¹ n =
      (equalCharacteristicChangedPrimitivePolynomial F a n).map
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicCompletedUnramifiedField F.residueField)) := by
  simp [equalCharacteristicChangedCompletedPrimitivePolynomial,
    equalCharacteristicThetaSourceUnit]

private theorem
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isRoot_targetCompleted
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ((equalCharacteristicChangedCompletedPrimitivePolynomial F a⁻¹ n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n))).IsRoot
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n) := by
  rw [equalCharacteristicDirectTargetCompletedPrimitivePolynomial_eq,
    Polynomial.map_map]
  simpa [equalCharacteristicCompletedLevelBaseHom] using
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isRoot_target F a n

/-- States the theorem `equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isIntegral_completedBase`. -/
theorem
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isIntegral_completedBase
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IsIntegral (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n) := by
  refine ⟨equalCharacteristicChangedCompletedPrimitivePolynomial F a⁻¹ n,
    equalCharacteristicChangedCompletedPrimitivePolynomial_monic F a⁻¹ n, ?_⟩
  rw [← Polynomial.eval_map]
  exact
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isRoot_targetCompleted
      F a n

private theorem
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_minpoly_completedBase
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    minpoly (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
          equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicChangedCompletedPrimitivePolynomial F a⁻¹ n := by
  have hroot : Polynomial.aeval
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n)
      (equalCharacteristicChangedCompletedPrimitivePolynomial F a⁻¹ n) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact
      equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isRoot_targetCompleted
        F a n
  have hmin := minpoly.eq_of_irreducible
    (equalCharacteristicChangedCompletedPrimitivePolynomial_irreducible F a⁻¹ n)
    hroot
  rw [(equalCharacteristicChangedCompletedPrimitivePolynomial_monic F a⁻¹ n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

/-- The fixed target primitive point generates the standard completed level
over the completed maximal-unramified Laurent field. -/
theorem
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_adjoin_completedBase_eq_top
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IntermediateField.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({(equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
          equalCharacteristicCompletedLevelField F n)} :
          Set (equalCharacteristicCompletedLevelField F n)) = ⊤ := by
  apply (Field.primitive_element_iff_minpoly_natDegree_eq
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
      equalCharacteristicCompletedLevelField F n)).2
  rw [equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_minpoly_completedBase,
    equalCharacteristicChangedCompletedPrimitivePolynomial_natDegree]
  let pb := equalCharacteristicCompletedPrimitivePowerBasis F n
  calc
    (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n =
        (equalCharacteristicCompletedPrimitivePolynomial F n).natDegree :=
      (equalCharacteristicCompletedPrimitivePolynomial_natDegree F n).symm
    _ = (minpoly (equalCharacteristicCompletedUnramifiedField F.residueField)
        pb.gen).natDegree := by
      rw [show pb.gen = equalCharacteristicCompletedPrimitiveRoot F n by
        exact equalCharacteristicCompletedPrimitivePowerBasis_gen F n]
      rw [equalCharacteristicCompletedPrimitiveRoot_minpoly]
    _ = pb.dim := pb.natDegree_minpoly
    _ = Module.finrank
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n) := pb.finrank.symm

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusFixedFieldPowerBasis
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: the fixed primitive completed power basis

The direct theta value supplies the power basis used to descend coefficients
of elements fixed by the prescribed completed Frobenius.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldCompletedPowerBasisBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

/-- Defines `equalCharacteristicDirectThetaCompletedPowerBasis`. -/
noncomputable def equalCharacteristicDirectThetaCompletedPowerBasis
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    PowerBasis (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) := by
  apply PowerBasis.ofAdjoinEqTop
    (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isIntegral_completedBase
      F a n)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isIntegral_completedBase
        F a n).isAlgebraic,
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_adjoin_completedBase_eq_top,
    IntermediateField.top_toSubalgebra]

/-- States the theorem `equalCharacteristicDirectThetaCompletedPowerBasis_gen`. -/
@[simp]
theorem equalCharacteristicDirectThetaCompletedPowerBasis_gen
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicDirectThetaCompletedPowerBasis F a n).gen =
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n) :=
  PowerBasis.ofAdjoinEqTop_gen _ _

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusFixedFieldCoefficientDescent
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: coefficient descent in the completed fixed field

Expansion in the direct-theta power basis turns Frobenius fixedness into
coefficientwise fixedness.  The coefficients therefore descend from the
completed unramified field to the original Laurent base.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldCoefficientDescentBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldCoefficientDescentLevelAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  RingHom.toAlgebra
    ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)).comp
      (algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)))

local instance
    equalCharacteristicCompletedFrobeniusFixedFieldCoefficientDescentScalarTower
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- States the theorem `equalCharacteristicCompletedFrobenius_fixed_mem_adjoin_directTheta`. -/
theorem equalCharacteristicCompletedFrobenius_fixed_mem_adjoin_directTheta
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : equalCharacteristicCompletedLevelField F n)
    (hx : equalCharacteristicCompletedFrobeniusAlgEquiv F a n x = x) :
    x ∈ IntermediateField.adjoin F.residueField⸨X⸩
      ({(equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n)} :
        Set (equalCharacteristicCompletedLevelField F n)) := by
  let A := equalCharacteristicCompletedUnramifiedField F.residueField
  let E := equalCharacteristicCompletedLevelField F n
  let phi := equalCharacteristicCompletedUnramifiedFrobenius F.residueField
  let delta := equalCharacteristicCompletedFrobeniusAlgEquiv F a n
  let y : E := equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n
  let pb : PowerBasis A E :=
    equalCharacteristicDirectThetaCompletedPowerBasis F a n
  let S : IntermediateField F.residueField⸨X⸩ E :=
    IntermediateField.adjoin F.residueField⸨X⸩ ({y} : Set E)
  have hdeltaCoeff (c : A) :
      delta (algebraMap A E c) = algebraMap A E (phi c) := by
    change equalCharacteristicCompletedFrobeniusLiftEquiv F n a⁻¹
        (algebraMap A E c) = algebraMap A E
          (equalCharacteristicCompletedUnramifiedFrobenius F.residueField c)
    exact equalCharacteristicCompletedFrobeniusLiftEquiv_algebraMap F n a⁻¹ c
  have hdeltaY : delta y = y := by
    change equalCharacteristicCompletedFrobeniusAlgEquiv F a n
        (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n : E) = _
    rw [equalCharacteristicCompletedFrobeniusAlgEquiv_apply]
    exact equalCharacteristicCompletedFrobeniusLift_directThetaFixed F a n
  have hdeltaBasis (i : Fin pb.dim) :
      delta (pb.basis i) = pb.basis i := by
    rw [pb.coe_basis, map_pow, show pb.gen = y by
      exact equalCharacteristicDirectThetaCompletedPowerBasis_gen F a n, hdeltaY]
  have hsemisum :
      (∑ i : Fin pb.dim, phi (pb.basis.repr x i) • pb.basis i) = x := by
    calc
      (∑ i : Fin pb.dim, phi (pb.basis.repr x i) • pb.basis i) =
          delta (∑ i : Fin pb.dim, pb.basis.repr x i • pb.basis i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          hdeltaCoeff, hdeltaBasis]
      _ = delta x := by rw [pb.basis.sum_repr]
      _ = x := hx
  have hcoeff (i : Fin pb.dim) :
      phi (pb.basis.repr x i) = pb.basis.repr x i := by
    have hrepr := congrArg pb.basis.repr hsemisum
    have hi := congrArg (fun c ↦ c i) hrepr
    simp only [map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single', mul_one] at hi
    rw [Finsupp.finsetSum_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa only [Finsupp.single_eq_same] using hi
    · intro j hj hji
      exact Finsupp.single_eq_of_ne hji.symm
    · simp
  change x ∈ S
  rw [← pb.basis.sum_repr x]
  apply S.sum_mem
  intro i hi
  rw [pb.coe_basis, Algebra.smul_def]
  apply S.mul_mem
  · rcases
      (equalCharacteristicCompletedUnramifiedFrobenius_fixed_iff
        (k := F.residueField) (pb.basis.repr x i)).1 (hcoeff i) with
      ⟨c, hc⟩
    change algebraMap A E (pb.basis.repr x i) ∈ S
    rw [← hc]
    exact S.algebraMap_mem c
  · have hgen : pb.gen ∈ S := by
      rw [show pb.gen = y by
        exact equalCharacteristicDirectThetaCompletedPowerBasis_gen F a n]
      exact IntermediateField.mem_adjoin_simple_self F.residueField⸨X⸩ y
    simpa using S.pow_mem hgen i.val

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusFixedFieldGeneration
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: generation of the completed Frobenius fixed field

The coefficient-descent inclusion and the already proved fixedness of the
direct theta value identify the fixed field with its simple Laurent-base
extension.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldGenerationBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldGenerationLevelAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  RingHom.toAlgebra
    ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)).comp
      (algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)))

local instance
    equalCharacteristicCompletedFrobeniusFixedFieldGenerationScalarTower
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The Frobenius fixed field is exactly the finite target Lubin--Tate level
generated by `theta(lambda)` inside the completed field. -/
theorem equalCharacteristicCompletedFrobeniusFixedField_eq_adjoin_directTheta
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedFrobeniusFixedField F a n =
      IntermediateField.adjoin F.residueField⸨X⸩
        ({(equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
          equalCharacteristicCompletedLevelField F n)} :
          Set (equalCharacteristicCompletedLevelField F n)) := by
  apply le_antisymm
  · intro x hx
    apply equalCharacteristicCompletedFrobenius_fixed_mem_adjoin_directTheta F a n x
    change x ∈ IntermediateField.fixedField
      (equalCharacteristicCompletedFrobeniusSubgroup F a n) at hx
    exact (IntermediateField.mem_fixedField_iff
      (H := equalCharacteristicCompletedFrobeniusSubgroup F a n) x).1 hx
      (equalCharacteristicCompletedFrobeniusAlgEquiv F a n)
      (Subgroup.mem_zpowers _)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact
      equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_mem_fixedField
        F a n

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusFixedFieldDegree
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: degree of the completed Frobenius fixed field

The direct theta value has the changed primitive polynomial over `k((T))`.
Together with the fixed-field generation theorem this gives the exact extension degree `(q - 1) q^n`.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldDegreeBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldDegreeLevelAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  RingHom.toAlgebra
    ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)).comp
      (algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)))

local instance
    equalCharacteristicCompletedFrobeniusFixedFieldDegreeScalarTower
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldDegreeAlgebra
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedFrobeniusFixedField F a n) :=
  Subalgebra.algebra
    (equalCharacteristicCompletedFrobeniusFixedField F a n).toSubalgebra

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldDegreeSMul
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    SMul F.residueField⸨X⸩
      (equalCharacteristicCompletedFrobeniusFixedField F a n) :=
  @Algebra.toSMul _ _ _ _
    (equalCharacteristicCompletedFrobeniusFixedFieldDegreeAlgebra F a n)

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedFieldDegreeModule
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Module F.residueField⸨X⸩
      (equalCharacteristicCompletedFrobeniusFixedField F a n) :=
  @Algebra.toModule _ _ _ _
    (equalCharacteristicCompletedFrobeniusFixedFieldDegreeAlgebra F a n)

private theorem
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isIntegral_laurentBase
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IsIntegral F.residueField⸨X⸩
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n) := by
  refine ⟨equalCharacteristicChangedPrimitivePolynomial F a n,
    equalCharacteristicChangedPrimitivePolynomial_monic F a n, ?_⟩
  rw [← Polynomial.eval_map]
  exact equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isRoot_target F a n

private theorem
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_minpoly_laurentBase
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    minpoly F.residueField⸨X⸩
        (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
          equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicChangedPrimitivePolynomial F a n := by
  have hroot : Polynomial.aeval
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n)
      (equalCharacteristicChangedPrimitivePolynomial F a n) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isRoot_target F a n
  have hmin := minpoly.eq_of_irreducible
    (equalCharacteristicChangedPrimitivePolynomial_irreducible F a n) hroot
  rw [(equalCharacteristicChangedPrimitivePolynomial_monic F a n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

/-- The fixed field has the exact degree of the target division level `n + 1`:
`[Sigma : k((T))] = (q - 1) q^n`. -/
theorem equalCharacteristicCompletedFrobeniusFixedField_finrank
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Module.finrank F.residueField⸨X⸩
        (equalCharacteristicCompletedFrobeniusFixedField F a n) =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  let E := IntermediateField.adjoin F.residueField⸨X⸩
    ({(equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
      equalCharacteristicCompletedLevelField F n)} :
      Set (equalCharacteristicCompletedLevelField F n))
  let EAlgebra : Algebra F.residueField⸨X⸩ E :=
    Subalgebra.algebra E.toSubalgebra
  let ESMul : SMul F.residueField⸨X⸩ E :=
    @Algebra.toSMul _ _ _ _ EAlgebra
  let EModule : Module F.residueField⸨X⸩ E :=
    @Algebra.toModule _ _ _ _ EAlgebra
  have hfield : equalCharacteristicCompletedFrobeniusFixedField F a n = E :=
    equalCharacteristicCompletedFrobeniusFixedField_eq_adjoin_directTheta F a n
  calc
    Module.finrank F.residueField⸨X⸩
        (equalCharacteristicCompletedFrobeniusFixedField F a n) =
      Module.finrank F.residueField⸨X⸩ E :=
        (IntermediateField.equivOfEq hfield).toLinearEquiv.finrank_eq
    _ = (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
      dsimp only [E]
      rw [IntermediateField.adjoin.finrank
          (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isIntegral_laurentBase
            F a n),
        equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_minpoly_laurentBase,
        equalCharacteristicChangedPrimitivePolynomial_natDegree]

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusFixedNorm
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: the fixed-field prime element and its norm

The fixed field of the prescribed completed Frobenius lift is the finite
Lubin--Tate level for the changed uniformizer `aT`.  Under this
identification its generator is the distinguished element
`pi_delta = theta(lambda)`.  Its minimal polynomial is the genuine changed
primitive Eisenstein polynomial, and the chosen sign convention gives
`N(-pi_delta) = aT`.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicCompletedFrobeniusFixedNormBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra (LaurentSeries F.residueField)
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

noncomputable local instance equalCharacteristicCompletedFrobeniusFixedNormLevelAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  RingHom.toAlgebra
    ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)).comp
      (algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)))

local instance equalCharacteristicCompletedFrobeniusFixedNormScalarTower
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedNormChangedLevelAlgebra
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Algebra (LaurentSeries F.residueField)
      (equalCharacteristicChangedLevelField F a n) :=
  letI : Algebra (LaurentSeries F.residueField)
      (SeparableClosure (LaurentSeries F.residueField)) :=
    (separableClosure (LaurentSeries F.residueField)
      (AlgebraicClosure (LaurentSeries F.residueField))).algebra'
  Subalgebra.algebra
    (equalCharacteristicChangedLevelField F a n).toSubalgebra

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedNormChangedLevelSMul
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    SMul (LaurentSeries F.residueField)
      (equalCharacteristicChangedLevelField F a n) :=
  @Algebra.toSMul _ _ _ _
    (equalCharacteristicCompletedFrobeniusFixedNormChangedLevelAlgebra
      F a n)

noncomputable local instance
    equalCharacteristicCompletedFrobeniusFixedNormChangedLevelModule
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Module (LaurentSeries F.residueField)
      (equalCharacteristicChangedLevelField F a n) :=
  @Algebra.toModule _ _ _ _
    (equalCharacteristicCompletedFrobeniusFixedNormChangedLevelAlgebra
      F a n)

/-- The target `aT` Lubin--Tate level is the fixed field of the prescribed
completed Frobenius lift. -/
noncomputable def equalCharacteristicCompletedFrobeniusTargetLevelEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedLevelField F a n
      ≃ₐ[LaurentSeries F.residueField]
        equalCharacteristicCompletedFrobeniusFixedField F a n := by
  let f := equalCharacteristicDirectTargetLevelFieldToFixedField F a n
  letI : FiniteDimensional (LaurentSeries F.residueField)
      (equalCharacteristicChangedLevelField F a n) :=
    equalCharacteristicChangedLevelField_finiteDimensional F a n
  letI : FiniteDimensional (LaurentSeries F.residueField)
      (equalCharacteristicCompletedFrobeniusFixedField F a n) :=
    FiniteDimensional.of_finrank_pos (by
      rw [equalCharacteristicCompletedFrobeniusFixedField_finrank]
      exact Nat.mul_pos
        (Nat.sub_pos_of_lt
          (Finite.one_lt_card : 1 < Nat.card F.residueField))
        (Nat.pow_pos Nat.card_pos))
  apply AlgEquiv.ofBijective f
  refine ⟨f.injective, ?_⟩
  have hdim : Module.finrank (LaurentSeries F.residueField)
      (equalCharacteristicChangedLevelField F a n) =
      Module.finrank (LaurentSeries F.residueField)
        (equalCharacteristicCompletedFrobeniusFixedField F a n) := by
    rw [equalCharacteristicChangedLevelField_finrank,
      equalCharacteristicCompletedFrobeniusFixedField_finrank]
  exact
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) hdim).mp
      f.injective

/-- States the theorem `equalCharacteristicCompletedFrobeniusTargetLevelEquiv_generator`. -/
@[simp]
theorem equalCharacteristicCompletedFrobeniusTargetLevelEquiv_generator
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedFrobeniusTargetLevelEquiv F a n
        (equalCharacteristicChangedLevelGenerator F a n) =
      ⟨(equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
          equalCharacteristicCompletedLevelField F n),
        equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_mem_fixedField
          F a n⟩ := by
  simp only [equalCharacteristicCompletedFrobeniusTargetLevelEquiv]
  exact equalCharacteristicDirectTargetLevelFieldToFixedField_generator F a n

/-- The distinguished element `pi_delta = theta(lambda)`, regarded as an element of
the fixed field. -/
noncomputable def equalCharacteristicCompletedFrobeniusPrimeElement
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedFrobeniusFixedField F a n :=
  ⟨(equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
      equalCharacteristicCompletedLevelField F n),
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_mem_fixedField
      F a n⟩

/-- States the theorem `equalCharacteristicCompletedFrobeniusPrimeElement_eq_equiv_generator`. -/
theorem equalCharacteristicCompletedFrobeniusPrimeElement_eq_equiv_generator
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedFrobeniusPrimeElement F a n =
      equalCharacteristicCompletedFrobeniusTargetLevelEquiv F a n
        (equalCharacteristicChangedLevelGenerator F a n) := by
  rw [equalCharacteristicCompletedFrobeniusTargetLevelEquiv_generator]
  rfl

/-- The minimal polynomial of the fixed-field generator is precisely the
target primitive polynomial for `aT`. -/
theorem equalCharacteristicCompletedFrobeniusPrimeElement_minpoly
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    minpoly (LaurentSeries F.residueField)
        (equalCharacteristicCompletedFrobeniusPrimeElement F a n) =
      equalCharacteristicChangedPrimitivePolynomial F a n := by
  rw [equalCharacteristicCompletedFrobeniusPrimeElement_eq_equiv_generator,
    minpoly.algEquiv_eq]
  simpa [equalCharacteristicChangedLevelGenerator,
    equalCharacteristicChangedLevelField,
    IntermediateField.minpoly_gen] using
    (equalCharacteristicChangedPrimitivePolynomial_eq_minpoly F a n).symm

/-- The genuine integral minimal polynomial is Eisenstein at `(T)`.  This is
the prime-element (uniformizer) certificate used in the proof of the completed theta-intertwining theorem. -/
theorem equalCharacteristicCompletedFrobeniusPrimeElement_eisenstein
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPrimitivePolynomial F a n).IsEisensteinAt
        (Ideal.span ({PowerSeries.X} : Set F.residueField⟦X⟧)) ∧
      (equalCharacteristicChangedIntegralPrimitivePolynomial F a n).map
          (algebraMap F.residueField⟦X⟧
            (LaurentSeries F.residueField)) =
        minpoly (LaurentSeries F.residueField)
          (equalCharacteristicCompletedFrobeniusPrimeElement F a n) := by
  constructor
  · exact
      equalCharacteristicChangedIntegralPrimitivePolynomial_isEisensteinAt
        F a n
  · change equalCharacteristicChangedPrimitivePolynomial F a n =
      minpoly (LaurentSeries F.residueField)
        (equalCharacteristicCompletedFrobeniusPrimeElement F a n)
    exact (equalCharacteristicCompletedFrobeniusPrimeElement_minpoly F a n).symm

/-- The completed theta-intertwining theorem, with the canonical sign:
`N_{Sigma/k((T))}(-pi_delta) = aT`. -/
theorem equalCharacteristicCompletedFrobenius_norm_neg_primeElement
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Algebra.norm (LaurentSeries F.residueField)
        (-equalCharacteristicCompletedFrobeniusPrimeElement F a n) =
      equalCharacteristicChangedLaurentUniformizer F a := by
  rw [equalCharacteristicCompletedFrobeniusPrimeElement_eq_equiv_generator,
    ← map_neg]
  rw [Algebra.norm_eq_of_algEquiv]
  exact equalCharacteristicChanged_norm_neg_levelGenerator F a n

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.All
section



































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
































set_option autoImplicit false

/-!
# Completed Lubin--Tate levels in equal characteristic

Public aggregate for completed level fields, Frobenius fixed fields, and
completed norm calculations.
-/

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.HigherUnits
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: higher units in the Laurent-series model

The power-series coefficient ring `k[[T]]` is the canonical integer ring of
`k((T))`.  The induced equivalence on units carries the explicit kernel used
in the Lubin--Tate construction to the canonical principal-unit filtration.
The construction uses index `n`, while the corresponding division-level
unit group is `U^(n+1)`.
-/

noncomputable section

open scoped LaurentSeries PowerSeries ValuativeRel WithZero

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable {K : Type u} [Field K]

private theorem ringEquiv_map_maximalIdeal
    {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    Ideal.map e.toRingHom (IsLocalRing.maximalIdeal R) =
      IsLocalRing.maximalIdeal S := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change e x ∈ IsLocalRing.maximalIdeal S
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro h
    have h' := h.map e.symm.toRingHom
    exact hx (by simpa using h')
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    apply Ideal.mem_map_of_mem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    intro h
    exact hy (h.map e.toRingHom)

private theorem ringEquiv_map_maximalIdeal_pow
    {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) :
    Ideal.map e.toRingHom (IsLocalRing.maximalIdeal R ^ n) =
      IsLocalRing.maximalIdeal S ^ n := by
  rw [Ideal.map_pow, ringEquiv_map_maximalIdeal]

private theorem ringEquiv_mem_maximalIdeal_pow_iff
    {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : R) :
    e x ∈ IsLocalRing.maximalIdeal S ^ n ↔
      x ∈ IsLocalRing.maximalIdeal R ^ n := by
  rw [← ringEquiv_map_maximalIdeal_pow e n]
  constructor
  · intro hx
    rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).1 hx with
      ⟨y, hy, hey⟩
    exact e.injective hey ▸ hy
  · exact Ideal.mem_map_of_mem e.toRingHom

/-- The genuine equivalence between power-series units and the units of the
canonical integer ring of the Laurent-series field. -/
noncomputable def equalCharacteristicPowerSeriesUnitsEquivLaurentInteger
    (k : Type u) [Field k] :
    letI : ValuativeRel k⸨X⸩ := ValuativeRel.ofValuation
      (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)
    k⟦X⟧ˣ ≃* 𝒪[k⸨X⸩]ˣ := by
  letI : ValuativeRel k⸨X⸩ := ValuativeRel.ofValuation
    (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)
  exact Units.mapEquiv
    (powerSeriesEquivLaurentValuativeInteger k).toMulEquiv

/-- States the theorem `equalCharacteristicPowerSeriesUnitsEquivLaurentInteger_mem_iff`. -/
theorem equalCharacteristicPowerSeriesUnitsEquivLaurentInteger_mem_iff
    (k : Type u) [Field k] (n : ℕ) (a : k⟦X⟧ˣ) :
    letI : ValuativeRel k⸨X⸩ := ValuativeRel.ofValuation
      (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)
    equalCharacteristicPowerSeriesUnitsEquivLaurentInteger k a ∈
        principalUnits k⸨X⸩ n ↔
      (a : k⟦X⟧) - 1 ∈
        Ideal.span ({PowerSeries.X ^ n} : Set k⟦X⟧) := by
  let : ValuativeRel k⸨X⸩ := ValuativeRel.ofValuation
    (Valued.v : Valuation k⸨X⸩ ℤᵐ⁰)
  rw [mem_principalUnits_iff]
  change powerSeriesEquivLaurentValuativeInteger k
      (a : k⟦X⟧) - 1 ∈
        IsLocalRing.maximalIdeal 𝒪[k⸨X⸩] ^ n ↔ _
  simpa [PowerSeries.maximalIdeal_eq_span_X,
    Ideal.span_singleton_pow] using
    (ringEquiv_mem_maximalIdeal_pow_iff
      (powerSeriesEquivLaurentValuativeInteger k) n
      ((a : k⟦X⟧) - 1))

/-- The explicit Lubin--Tate higher-unit kernel is exactly the canonical
principal-unit group `U^(n+1)` under the integer-unit equivalence. -/
theorem equalCharacteristicLubinTateHigherUnitSubgroup_map_eq_principalUnits
    (F : LocalField.{u, v} K) (n : ℕ) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    (equalCharacteristicLubinTateHigherUnitSubgroup F n).map
        (equalCharacteristicPowerSeriesUnitsEquivLaurentInteger
          F.residueField).toMonoidHom =
      principalUnits F.residueField⸨X⸩ (n + 1) := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  let E := equalCharacteristicPowerSeriesUnitsEquivLaurentInteger
    F.residueField
  ext u
  constructor
  · rintro ⟨a, ha, rfl⟩
    apply
      (equalCharacteristicPowerSeriesUnitsEquivLaurentInteger_mem_iff
        F.residueField (n + 1) a).2
    exact (mem_equalCharacteristicLubinTateHigherUnitSubgroup F n a).1 ha
  · intro hu
    refine ⟨E.symm u, ?_, ?_⟩
    · apply
        (mem_equalCharacteristicLubinTateHigherUnitSubgroup F n
          (E.symm u)).2
      apply
        (equalCharacteristicPowerSeriesUnitsEquivLaurentInteger_mem_iff
          F.residueField (n + 1) (E.symm u)).1
      simpa [E] using hu
    · exact E.apply_symm_apply u

/-- After inclusion of integer units into field units, the explicit higher
unit kernel is the canonical field subgroup `U^(n+1)`. -/
theorem equalCharacteristicLubinTateHigherUnitSubgroup_map_eq_fieldPrincipalUnits
    (F : LocalField.{u, v} K) (n : ℕ) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    ((equalCharacteristicLubinTateHigherUnitSubgroup F n).map
        (equalCharacteristicPowerSeriesUnitsEquivLaurentInteger
          F.residueField).toMonoidHom).map
        (integerUnitsToFieldUnits F.residueField⸨X⸩) =
      LocalFieldTheory.fieldPrincipalUnits F.residueField⸨X⸩ (n + 1) := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  rw [equalCharacteristicLubinTateHigherUnitSubgroup_map_eq_principalUnits]
  rfl

private theorem equalCharacteristicLubinTateAmbientBracket_primitiveRoot_eq_iff_mem_higherUnitSubgroup
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (u : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (u : F.residueField⟦X⟧)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
      chosenEqualCharacteristicLubinTatePrimitiveRoot F n ↔
        u ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n := by
  let I : Ideal F.residueField⟦X⟧ :=
    Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧)
  constructor
  · intro hfix
    change equalCharacteristicLubinTateUnitReduction F n u = 1
    apply Units.ext
    change equalCharacteristicLubinTateTruncatedRingMk F n
        (u : F.residueField⟦X⟧) =
      equalCharacteristicLubinTateTruncatedRingMk F n 1
    apply equalCharacteristicLubinTatePrimitiveEvaluation_injective F n
    rw [equalCharacteristicLubinTatePrimitiveEvaluation_mk,
      equalCharacteristicLubinTatePrimitiveEvaluation_mk]
    apply Subtype.ext
    change equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (u : F.residueField⟦X⟧)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1) 1
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
    rw [equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion F
      (equalCharacteristicSeparableCoefficientHom F)
      (equalCharacteristicSeparableUniformizer F) (n + 1)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n)]
    exact hfix
  · intro hu
    change equalCharacteristicLubinTateUnitReduction F n u = 1 at hu
    have hq := congrArg Units.val hu
    change equalCharacteristicLubinTateTruncatedRingMk F n
        (u : F.residueField⟦X⟧) =
      equalCharacteristicLubinTateTruncatedRingMk F n 1 at hq
    have heval := congrArg
      (equalCharacteristicLubinTatePrimitiveEvaluation F n) hq
    rw [equalCharacteristicLubinTatePrimitiveEvaluation_mk,
      equalCharacteristicLubinTatePrimitiveEvaluation_mk] at heval
    have hval := congrArg Subtype.val heval
    change equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (u : F.residueField⟦X⟧)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1) 1
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) at hval
    exact hval.trans
      (equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n))

/-- The `[u⁻¹]` action occurring in the completed theta-intertwining theorem fixes the standard primitive
division-level `n + 1` division point exactly when `u` is an `(n + 1)`-st higher
unit.  This is the faithful-action kernel needed in the proof of the explicit norm-subgroup computation. -/
theorem equalCharacteristicLubinTateAmbientBracket_inv_primitiveRoot_eq_iff_mem_higherUnitSubgroup
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (u : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        ((u⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
      chosenEqualCharacteristicLubinTatePrimitiveRoot F n ↔
        u ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n := by
  constructor
  · intro hfix
    have hinv :=
      (equalCharacteristicLubinTateAmbientBracket_primitiveRoot_eq_iff_mem_higherUnitSubgroup
        F n u⁻¹).1 hfix
    have hu := (equalCharacteristicLubinTateHigherUnitSubgroup F n).inv_mem hinv
    simpa using hu
  · intro hu
    apply
      (equalCharacteristicLubinTateAmbientBracket_primitiveRoot_eq_iff_mem_higherUnitSubgroup
        F n u⁻¹).2
    exact (equalCharacteristicLubinTateHigherUnitSubgroup F n).inv_mem hu

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.UnitTransport
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: power-series units as Laurent field units

This file packages the genuine composite

`k[[T]]ˣ ≃ 𝒪[k((T))]ˣ → k((T))ˣ`

used in the sharp norm-subgroup calculation.  Its range is the full
valuation-zero unit subgroup, and it carries the explicit Lubin--Tate kernel
to the higher-unit subgroup `U^(n+1)`.  The same composite is definitionally the
Laurent unit multiplying `T` in the changed uniformizer of the completed theta-intertwining theorem.
-/

noncomputable section


open scoped LaurentSeries PowerSeries ValuativeRel

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable {K : Type u} [Field K]

/-- The canonical inclusion of a power-series unit into the Laurent field
unit group, through the actual valuation ring. -/
noncomputable def equalCharacteristicPowerSeriesUnitToLaurentFieldUnit
    (F : LocalField.{u, v} K) :
    F.residueField⟦X⟧ˣ →* F.residueField⸨X⸩ˣ := by
  letI : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  exact
    (integerUnitsToFieldUnits F.residueField⸨X⸩).comp
      (equalCharacteristicPowerSeriesUnitsEquivLaurentInteger
        F.residueField).toMonoidHom

/-- The canonical unit inclusion is the Laurent unit used in the changed
uniformizer `uT` of the completed theta-intertwining theorem. -/
@[simp]
theorem equalCharacteristicPowerSeriesUnitToLaurentFieldUnit_apply
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicPowerSeriesUnitToLaurentFieldUnit F a =
      equalCharacteristicChangedLaurentUnit F a := by
  apply Units.ext
  rfl

/-- In the field unit group, the changed uniformizer is the product of its
power-series unit factor and `T`. -/
theorem equalCharacteristicChangedLaurentUniformizerUnit_eq_unit_mul
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicChangedLaurentUniformizerUnit F a =
      equalCharacteristicChangedLaurentUnit F a *
        equalCharacteristicLaurentUniformizerUnit F := by
  apply Units.ext
  exact equalCharacteristicChangedLaurentUniformizer_eq_unit_mul F a

/-- Multiplication by `T` does not change norm membership for a Lubin--Tate
level, because both `T⁻¹` and `T` are already norms.  Thus the prime norm
`uT` used in the completed theta-intertwining theorem detects exactly whether the unit `u` is a norm. -/
theorem equalCharacteristicChangedLaurentUniformizerUnit_mem_normSubgroup_iff
    {K₀ : Type} [Field K₀]
    (F : LocalField K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicChangedLaurentUniformizerUnit F a ∈
        equalCharacteristicLubinTateNormSubgroup F n ↔
      equalCharacteristicChangedLaurentUnit F a ∈
        equalCharacteristicLubinTateNormSubgroup F n := by
  let N := equalCharacteristicLubinTateNormSubgroup F n
  let T := equalCharacteristicLaurentUniformizerUnit F
  have hTinv : T⁻¹ ∈ N :=
    equalCharacteristicLubinTate_normalizedUniformizer_mem_normSubgroup F n
  have hT : T ∈ N := by
    simpa using N.inv_mem hTinv
  constructor
  · intro hprod
    rw [equalCharacteristicChangedLaurentUniformizerUnit_eq_unit_mul] at hprod
    have h := N.mul_mem hprod hTinv
    change equalCharacteristicChangedLaurentUnit F a ∈ N
    simpa [T, mul_assoc] using h
  · intro hu
    rw [equalCharacteristicChangedLaurentUniformizerUnit_eq_unit_mul]
    change
      equalCharacteristicChangedLaurentUnit F a * T ∈ N
    exact N.mul_mem hu hT

/-- The positive-valuation inverse prime norm used by the normalized
normalized additive valuation has the same norm-membership test. -/
theorem equalCharacteristicChangedLaurentUniformizerUnit_inv_mem_normSubgroup_iff
    {K₀ : Type} [Field K₀]
    (F : LocalField K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    (equalCharacteristicChangedLaurentUniformizerUnit F a)⁻¹ ∈
        equalCharacteristicLubinTateNormSubgroup F n ↔
      equalCharacteristicChangedLaurentUnit F a ∈
        equalCharacteristicLubinTateNormSubgroup F n := by
  let N := equalCharacteristicLubinTateNormSubgroup F n
  constructor
  · intro hinv
    apply
      (equalCharacteristicChangedLaurentUniformizerUnit_mem_normSubgroup_iff
        F n a).1
    simpa using N.inv_mem hinv
  · intro hu
    exact N.inv_mem
      ((equalCharacteristicChangedLaurentUniformizerUnit_mem_normSubgroup_iff
        F n a).2 hu)

/-- Every valuation-zero Laurent field unit, and only such a unit, comes
from a power-series unit under the canonical inclusion. -/
theorem equalCharacteristicPowerSeriesUnitToLaurentFieldUnit_range
    (F : LocalField.{u, v} K) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    MonoidHom.range (equalCharacteristicPowerSeriesUnitToLaurentFieldUnit F) =
      LocalFieldTheory.localBaseUnitSubgroup F.residueField⸨X⸩ := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  let e := equalCharacteristicPowerSeriesUnitsEquivLaurentInteger
    F.residueField
  change MonoidHom.range
      ((integerUnitsToFieldUnits F.residueField⸨X⸩).comp e.toMonoidHom) =
    MonoidHom.range (integerUnitsToFieldUnits F.residueField⸨X⸩)
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e a, rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨e.symm b, ?_⟩
    simp [e]

/-- The explicit Lubin--Tate higher-unit kernel maps to the canonical field
principal-unit group `U^(n+1)` in one step. -/
theorem equalCharacteristicLubinTateHigherUnitSubgroup_map_toLaurentField_eq
    (F : LocalField.{u, v} K) (n : ℕ) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    (equalCharacteristicLubinTateHigherUnitSubgroup F n).map
        (equalCharacteristicPowerSeriesUnitToLaurentFieldUnit F) =
      LocalFieldTheory.fieldPrincipalUnits F.residueField⸨X⸩ (n + 1) := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  simpa only [equalCharacteristicPowerSeriesUnitToLaurentFieldUnit,
    Subgroup.map_map] using
    (equalCharacteristicLubinTateHigherUnitSubgroup_map_eq_fieldPrincipalUnits
      F n)

end EqualCharacteristic
end LubinTate

end

end
