-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0165
public import DZ436.P0072
public import DZ436.P0133
public import DZ436.P0009
public import DZ436.P0115
public import DZ436.P0079
public import DZ436.P0097
public import DZ436.P0102
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0154
public import DZ436.P0036
public import DZ436.P0164
public import DZ436.P0156
public import DZ436.P0161
public import Mathlib.FieldTheory.SplittingField.IsSplittingField

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Ramification.DisplacementValuation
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
# Valuation of primitive-point displacement

This module computes the normalized additive valuation of the displacement of
the chosen primitive Lubin--Tate point from the first visible coefficient of
the corresponding unit parameter.
-/

noncomputable section

open scoped LaurentSeries Pointwise PowerSeries

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LubinTate.EqualCharacteristic
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v y

variable {K : Type u} [Field K]

section ChosenRamificationTarget

variable {K₀ : Type} [Field K₀]

section PrimitivePointDisplacementValuation

attribute [local instance]
  equalCharacteristicLubinTateLevelField_finiteDimensional_forDisplacementValuation
  equalCharacteristicLubinTateLevelField_isGalois_forDisplacementValuation

 noncomputable def equalCharacteristicLubinTateCoefficientInteger
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (c : F.residueField) :
    (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring :=
  integerMap
    (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
    (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF
    (equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring F
      (PowerSeries.C c))

@[simp]
private theorem equalCharacteristicLubinTateCoefficientInteger_zero
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateCoefficientInteger F n 0 = 0 := by
  simp [equalCharacteristicLubinTateCoefficientInteger]

@[simp]
private theorem equalCharacteristicLubinTateCoefficientInteger_coe
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (c : F.residueField) :
    (equalCharacteristicLubinTateCoefficientInteger F n c).val =
        algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n)
          (algebraMap F.residueField F.residueField⸨X⸩ c) := by
  rfl

 noncomputable def equalCharacteristicLubinTatePiEndInteger
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ)
    (x :
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring) :
    (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring :=
  x ^ Nat.card F.residueField +
    integerMap
        (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
        (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF
        (equalCharacteristicLubinTateBaseUniformizerInteger F) * x

@[simp]
private theorem equalCharacteristicLubinTatePiEndInteger_coe
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ)
    (x :
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring) :
    (equalCharacteristicLubinTatePiEndInteger F n x).val =
      equalCharacteristicLubinTateAmbientPiEnd F
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n)
          (equalCharacteristicLaurentUniformizer F))
        x.val := by
  simp [equalCharacteristicLubinTatePiEndInteger,
    equalCharacteristicLubinTateAmbientPiEnd_apply,
    integerMap_apply,
    equalCharacteristicLubinTateBaseUniformizerInteger_coe]

 noncomputable def equalCharacteristicLubinTatePiIterateInteger
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    ℕ →
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
  | 0 => equalCharacteristicLubinTatePrimitivePointInteger F n
  | i + 1 =>
      equalCharacteristicLubinTatePiEndInteger F n
        (equalCharacteristicLubinTatePiIterateInteger F n i)

private theorem equalCharacteristicLubinTateAmbientPiIterate_succ_left
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n i : ℕ) (x : equalCharacteristicLubinTateLevelField F n) :
    equalCharacteristicLubinTateAmbientPiIterate F
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n)
          (equalCharacteristicLaurentUniformizer F))
        (i + 1) x =
      equalCharacteristicLubinTateAmbientPiEnd F
          (algebraMap F.residueField⸨X⸩
            (equalCharacteristicLubinTateLevelField F n)
            (equalCharacteristicLaurentUniformizer F))
        (equalCharacteristicLubinTateAmbientPiIterate F
          (algebraMap F.residueField⸨X⸩
            (equalCharacteristicLubinTateLevelField F n)
            (equalCharacteristicLaurentUniformizer F))
          i x) := by
  change
    ((equalCharacteristicLubinTateAmbientPiEnd F
      (algebraMap F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelField F n)
        (equalCharacteristicLaurentUniformizer F))) ^ (i + 1)) x =
      equalCharacteristicLubinTateAmbientPiEnd F
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n)
          (equalCharacteristicLaurentUniformizer F))
        (((equalCharacteristicLubinTateAmbientPiEnd F
          (algebraMap F.residueField⸨X⸩
            (equalCharacteristicLubinTateLevelField F n)
            (equalCharacteristicLaurentUniformizer F))) ^ i) x)
  rw [pow_succ']
  rfl

@[simp]
private theorem equalCharacteristicLubinTatePiIterateInteger_coe
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n i : ℕ) :
    (equalCharacteristicLubinTatePiIterateInteger F n i).val =
      equalCharacteristicLubinTateAmbientPiIterate F
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n)
          (equalCharacteristicLaurentUniformizer F))
        i (equalCharacteristicLubinTateLevelPowerBasis F n).gen := by
  induction i with
  | zero =>
      simp [equalCharacteristicLubinTatePiIterateInteger]
  | succ i ih =>
      rw [equalCharacteristicLubinTatePiIterateInteger,
        equalCharacteristicLubinTatePiEndInteger_coe, ih,
        equalCharacteristicLubinTateAmbientPiIterate_succ_left]

private theorem equalCharacteristicLubinTateCoefficientInteger_isUnit
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) {c : F.residueField} (hc : c ≠ 0) :
    IsUnit (equalCharacteristicLubinTateCoefficientInteger F n c) := by
  rw [equalCharacteristicLubinTateCoefficientInteger,
    integerMap_isUnit_iff]
  have hC : IsUnit (PowerSeries.C c : F.residueField⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa using hc
  exact
    (equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring F).toRingHom.isUnit_map
      hC

private theorem equalCharacteristicLubinTateCoefficientInteger_addVal
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) {c : F.residueField} (hc : c ≠ 0) :
    IsDiscreteValuationRing.addVal
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (equalCharacteristicLubinTateCoefficientInteger F n c) = 0 :=
  (IsDiscreteValuationRing.addVal_eq_zero_iff).2
    (equalCharacteristicLubinTateCoefficientInteger_isUnit F n hc)

private theorem equalCharacteristicLubinTatePiIterateInteger_addVal
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n i : ℕ) (hi : i ≤ n) :
    IsDiscreteValuationRing.addVal
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (equalCharacteristicLubinTatePiIterateInteger F n i) =
      (Nat.card F.residueField ^ i : ℕ) := by
  induction i with
  | zero =>
      simpa [equalCharacteristicLubinTatePiIterateInteger] using
        equalCharacteristicLubinTatePrimitivePointInteger_addVal F n
  | succ i ih =>
      let target := equalCharacteristicLubinTateLevelCompleteDVF F n
      let q := Nat.card F.residueField
      let d := (q - 1) * q ^ n
      let y := equalCharacteristicLubinTatePiIterateInteger F n i
      have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
      have hiy :
          IsDiscreteValuationRing.addVal target.valuationSubring y =
            (q ^ i : ℕ) := by
        exact ih hi'
      have hT :
          IsDiscreteValuationRing.addVal target.valuationSubring
              (integerMap
                (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
                target.toDVF
                (equalCharacteristicLubinTateBaseUniformizerInteger F)) =
            (d : ℕ) := by
        exact
          equalCharacteristicLubinTateBaseUniformizerInteger_map_addVal_eq_degree
            F n
      have hpow :
          IsDiscreteValuationRing.addVal target.valuationSubring (y ^ q) =
            (q ^ (i + 1) : ℕ) := by
        rw [IsDiscreteValuationRing.addVal_pow, hiy]
        simp [nsmul_eq_mul, pow_succ, Nat.mul_comm]
      have hmul :
          IsDiscreteValuationRing.addVal target.valuationSubring
              (integerMap
                  (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
                  target.toDVF
                  (equalCharacteristicLubinTateBaseUniformizerInteger F) *
                y) =
            (d + q ^ i : ℕ) := by
        rw [IsDiscreteValuationRing.addVal_mul, hT, hiy]
        rfl
      have hqone : 1 < q := by
        exact (Finite.one_lt_card : 1 < Nat.card F.residueField)
      have hqpos : 0 < q := Nat.zero_lt_one.trans hqone
      have hpowle : q ^ (i + 1) ≤ q ^ n :=
        Nat.pow_le_pow_right hqpos hi
      have hqsub : 1 ≤ q - 1 := by
        omega
      have hdegreele : q ^ n ≤ d := by
        calc
          q ^ n = 1 * q ^ n := by simp
          _ ≤ (q - 1) * q ^ n := Nat.mul_le_mul_right (q ^ n) hqsub
      have htailpos : 0 < q ^ i := Nat.pow_pos hqpos
      have hnatlt : q ^ (i + 1) < d + q ^ i :=
        hpowle.trans_lt (hdegreele.trans_lt (Nat.lt_add_of_pos_right htailpos))
      have henatlt : (q ^ (i + 1) : ℕ∞) < (d + q ^ i : ℕ) := by
        exact_mod_cast hnatlt
      have hdistinct :
          IsDiscreteValuationRing.addVal target.valuationSubring (y ^ q) ≠
            IsDiscreteValuationRing.addVal target.valuationSubring
              (integerMap
                  (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
                  target.toDVF
                  (equalCharacteristicLubinTateBaseUniformizerInteger F) *
                y) := by
        rw [hpow, hmul]
        exact ne_of_lt henatlt
      rw [equalCharacteristicLubinTatePiIterateInteger,
        equalCharacteristicLubinTatePiEndInteger]
      rw [(IsDiscreteValuationRing.addVal target.valuationSubring).map_add_of_distinct_val
        hdistinct, hpow, hmul]
      rw [min_eq_left]
      exact henatlt.le

 noncomputable def equalCharacteristicLubinTateBracketInteger
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (u : F.residueField⟦X⟧) :
    (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring :=
  ∑ i ∈ Finset.range (n + 1),
    equalCharacteristicLubinTateCoefficientInteger F n
        (PowerSeries.coeff i u) *
      equalCharacteristicLubinTatePiIterateInteger F n i

@[simp]
private theorem equalCharacteristicLubinTateBracketInteger_coe
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (u : F.residueField⟦X⟧) :
    (equalCharacteristicLubinTateBracketInteger F n u).val =
      equalCharacteristicLubinTateAmbientBracket F
        ((algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n)).comp
            (algebraMap F.residueField F.residueField⸨X⸩))
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n)
          (equalCharacteristicLaurentUniformizer F))
        (n + 1) u (equalCharacteristicLubinTateLevelPowerBasis F n).gen := by
  rw [equalCharacteristicLubinTateBracketInteger,
    equalCharacteristicLubinTateAmbientBracket_apply]
  let j :
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation.valuationSubring →+*
        equalCharacteristicLubinTateLevelField F n :=
    (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation.valuationSubring.subtype
  let term : ℕ →
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation.valuationSubring :=
    fun i => equalCharacteristicLubinTateCoefficientInteger F n (PowerSeries.coeff i u) *
      equalCharacteristicLubinTatePiIterateInteger F n i
  change
    j (∑ i ∈ Finset.range (n + 1), term i) =
      _
  have hsum (s : Finset ℕ) :
      j (∑ i ∈ s, term i) = ∑ i ∈ s, j (term i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, j.map_zero]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [RingHom.map_add j (term i) (∑ k ∈ s, term k), ih]
  rw [hsum (Finset.range (n + 1))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [j.map_mul]
  change
    (equalCharacteristicLubinTateCoefficientInteger F n
        (PowerSeries.coeff i u)).val *
        (equalCharacteristicLubinTatePiIterateInteger F n i).val =
      _
  rw [equalCharacteristicLubinTateCoefficientInteger_coe,
    equalCharacteristicLubinTatePiIterateInteger_coe]
  rfl

private theorem natCast_lt_addVal_finsetSum_of_forall_lt
    {R I : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (c : ℕ) (s : Finset I) (f : I → R)
    (h : ∀ i ∈ s,
      (c : ℕ∞) < IsDiscreteValuationRing.addVal R (f i)) :
    (c : ℕ∞) <
      IsDiscreteValuationRing.addVal R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hmin :
          (c : ℕ∞) <
            min
              (IsDiscreteValuationRing.addVal R (f i))
              (IsDiscreteValuationRing.addVal R (∑ j ∈ s, f j)) :=
        lt_min (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
      exact hmin.trans_le IsDiscreteValuationRing.addVal_add

private theorem equalCharacteristicLubinTateBracketInteger_addVal_eq_order
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (u : F.residueField⟦X⟧)
    (hu : u ≠ 0) (hk : u.order.toNat ≤ n) :
    IsDiscreteValuationRing.addVal
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (equalCharacteristicLubinTateBracketInteger F n u) =
      (Nat.card F.residueField ^ u.order.toNat : ℕ) := by
  classical
  let target := equalCharacteristicLubinTateLevelCompleteDVF F n
  let q := Nat.card F.residueField
  let k := u.order.toNat
  let term :
      ℕ → target.valuationSubring := fun i =>
    equalCharacteristicLubinTateCoefficientInteger F n
        (PowerSeries.coeff i u) *
      equalCharacteristicLubinTatePiIterateInteger F n i
  let s := Finset.range (n + 1)
  have hk_mem : k ∈ s := by
    simpa [s, k] using hk
  have hkcoeff : PowerSeries.coeff k u ≠ 0 := by
    exact PowerSeries.coeff_order hu
  have hterm :
      IsDiscreteValuationRing.addVal target.valuationSubring (term k) =
        (q ^ k : ℕ) := by
    change
      IsDiscreteValuationRing.addVal target.valuationSubring
          (equalCharacteristicLubinTateCoefficientInteger F n
              (PowerSeries.coeff k u) *
            equalCharacteristicLubinTatePiIterateInteger F n k) =
        _
    rw [IsDiscreteValuationRing.addVal_mul,
      equalCharacteristicLubinTateCoefficientInteger_addVal F n hkcoeff,
      equalCharacteristicLubinTatePiIterateInteger_addVal F n k hk,
      zero_add]
  have hqone : 1 < q := by
    exact (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have htailTerm :
      ∀ i ∈ s.erase k,
        (q ^ k : ℕ∞) <
          IsDiscreteValuationRing.addVal target.valuationSubring (term i) := by
    intro i hi
    have his : i ∈ s := (Finset.mem_erase.mp hi).2
    have hine : i ≠ k := (Finset.mem_erase.mp hi).1
    have hin : i ≤ n := by
      simpa [s, Nat.lt_succ_iff] using his
    rcases lt_or_gt_of_ne hine with hik | hki
    · have hcoeffzero : PowerSeries.coeff i u = 0 := by
        exact PowerSeries.coeff_of_lt_order_toNat i (by simpa [k] using hik)
      simp [term, hcoeffzero]
    · by_cases hcoeffzero : PowerSeries.coeff i u = 0
      · simp [term, hcoeffzero]
      · have hpowlt : q ^ k < q ^ i :=
          Nat.pow_lt_pow_right hqone hki
        change
          (q ^ k : ℕ∞) <
            IsDiscreteValuationRing.addVal target.valuationSubring
              (equalCharacteristicLubinTateCoefficientInteger F n
                  (PowerSeries.coeff i u) *
                equalCharacteristicLubinTatePiIterateInteger F n i)
        rw [IsDiscreteValuationRing.addVal_mul,
          equalCharacteristicLubinTateCoefficientInteger_addVal F n hcoeffzero,
          equalCharacteristicLubinTatePiIterateInteger_addVal F n i hin,
          zero_add]
        exact_mod_cast hpowlt
  have htail :
      (q ^ k : ℕ∞) <
        IsDiscreteValuationRing.addVal target.valuationSubring
          (∑ i ∈ s.erase k, term i) :=
    natCast_lt_addVal_finsetSum_of_forall_lt
      (q ^ k) (s.erase k) term htailTerm
  have hdistinct :
      IsDiscreteValuationRing.addVal target.valuationSubring (term k) ≠
        IsDiscreteValuationRing.addVal target.valuationSubring
          (∑ i ∈ s.erase k, term i) := by
    rw [hterm]
    exact ne_of_lt htail
  rw [equalCharacteristicLubinTateBracketInteger]
  change
    IsDiscreteValuationRing.addVal target.valuationSubring
        (∑ i ∈ s, term i) = _
  rw [← Finset.add_sum_erase s term hk_mem]
  rw [(IsDiscreteValuationRing.addVal target.valuationSubring).map_add_of_distinct_val
    hdistinct, hterm]
  rw [min_eq_left]
  exact htail.le

/-- The first nonzero coefficient of a nontrivial visible parameter occurs
at an index at most `n`. -/
theorem equalCharacteristicLubinTateUnitParameterSeries_sub_one_order_toNat_le
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n)
    (hu : equalCharacteristicLubinTateUnitParameterSeries F n a - 1 ≠ 0) :
    (equalCharacteristicLubinTateUnitParameterSeries F n a - 1).order.toNat ≤
      n := by
  let u := equalCharacteristicLubinTateUnitParameterSeries F n a - 1
  let k := u.order.toNat
  have hkcoeff : PowerSeries.coeff k u ≠ 0 :=
    PowerSeries.coeff_order hu
  by_contra hk
  have hnk : n < k := Nat.lt_of_not_ge hk
  have hk0 : k ≠ 0 := by omega
  have hklarge : ¬ k - 1 < n := by omega
  apply hkcoeff
  simp [u, equalCharacteristicLubinTateUnitParameterSeries, hk0, hklarge]

private theorem equalCharacteristicLubinTateBracketInteger_coe_eq_aeval
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (u : F.residueField⟦X⟧) :
    (equalCharacteristicLubinTateBracketInteger F n u).val =
      Polynomial.aeval (equalCharacteristicLubinTateLevelPowerBasis F n).gen
        (equalCharacteristicLubinTateBracketPolynomial F (n + 1) u) := by
  rw [equalCharacteristicLubinTateBracketInteger_coe]
  symm
  change
    Polynomial.eval₂
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n))
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen
        (equalCharacteristicLubinTateBracketPolynomial F (n + 1) u) =
      _
  exact
    equalCharacteristicLubinTateBracketPolynomial_eval₂ F
      (algebraMap F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelField F n))
      (n + 1) u (equalCharacteristicLubinTateLevelPowerBasis F n).gen

private theorem
    equalCharacteristicLubinTatePrimitivePointInteger_displacement_eq_bracketInteger
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ)
    (sigma : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩))
    (a : equalCharacteristicLubinTateUnitParameter F n)
    (ha :
      sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen) :
    valuationSubringAutOfUniqueExtension
          (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
            F n)
          sigma (equalCharacteristicLubinTatePrimitivePointInteger F n) -
        equalCharacteristicLubinTatePrimitivePointInteger F n =
      equalCharacteristicLubinTateBracketInteger F n
        (equalCharacteristicLubinTateUnitParameterSeries F n a - 1) := by
  apply Subtype.ext
  rw [
    equalCharacteristicLubinTatePrimitivePointInteger_displacement_coe_eq_aeval
      F n sigma a ha,
    equalCharacteristicLubinTateBracketInteger_coe_eq_aeval]

private theorem
    equalCharacteristicLubinTatePrimitivePointInteger_displacement_addVal
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ)
    (sigma : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩))
    (a : equalCharacteristicLubinTateUnitParameter F n)
    (ha :
      sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen)
    (hu : equalCharacteristicLubinTateUnitParameterSeries F n a - 1 ≠ 0) :
    IsDiscreteValuationRing.addVal
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (valuationSubringAutOfUniqueExtension
            (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
              F n)
            sigma (equalCharacteristicLubinTatePrimitivePointInteger F n) -
          equalCharacteristicLubinTatePrimitivePointInteger F n) =
      (Nat.card F.residueField ^
        (equalCharacteristicLubinTateUnitParameterSeries F n a - 1).order.toNat :
          ℕ) := by
  rw [
    equalCharacteristicLubinTatePrimitivePointInteger_displacement_eq_bracketInteger
      F n sigma a ha]
  exact
    equalCharacteristicLubinTateBracketInteger_addVal_eq_order F n
      (equalCharacteristicLubinTateUnitParameterSeries F n a - 1) hu
      (equalCharacteristicLubinTateUnitParameterSeries_sub_one_order_toNat_le
        F n a hu)

/-- A nonidentity automorphism has a genuinely nonzero visible coefficient
difference from the identity parameter. -/
theorem
    equalCharacteristicLubinTateUnitParameterSeries_sub_one_ne_zero_of_sigma_ne_one
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ)
    (sigma : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩))
    (a : equalCharacteristicLubinTateUnitParameter F n)
    (ha :
      sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen)
    (hsigma : sigma ≠ 1) :
    equalCharacteristicLubinTateUnitParameterSeries F n a - 1 ≠ 0 := by
  intro hu
  apply hsigma
  have hseries :
      equalCharacteristicLubinTateUnitParameterSeries F n a = 1 :=
    sub_eq_zero.mp hu
  have hone :
      equalCharacteristicLubinTateLevelBracket F n (n + 1) 1
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen := by
    apply Subtype.ext
    change
      equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1) 1
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
        chosenEqualCharacteristicLubinTatePrimitiveRoot F n
    exact
      equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n)
  apply AlgEquiv.coe_toAlgHom_injective
  apply (equalCharacteristicLubinTateLevelPowerBasis F n).algHom_ext
  change
    sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
      (equalCharacteristicLubinTateLevelPowerBasis F n).gen
  calc
    sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen := ha
    _ = equalCharacteristicLubinTateLevelBracket F n (n + 1) 1
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen := by
            rw [hseries]
    _ = (equalCharacteristicLubinTateLevelPowerBasis F n).gen := hone

/-- If `k` is the first visible coefficient where a nonidentity Galois
parameter differs from `1`, then its displacement of the primitive
uniformizer has normalized additive valuation exactly `q^k`. -/
theorem
    equalCharacteristicLubinTatePrimitivePointInteger_displacement_addVal_of_ne_one
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ)
    (sigma : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩))
    (a : equalCharacteristicLubinTateUnitParameter F n)
    (ha :
      sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen)
    (hsigma : sigma ≠ 1) :
    IsDiscreteValuationRing.addVal
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (valuationSubringAutOfUniqueExtension
            (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
              F n)
            sigma (equalCharacteristicLubinTatePrimitivePointInteger F n) -
          equalCharacteristicLubinTatePrimitivePointInteger F n) =
      (Nat.card F.residueField ^
        (equalCharacteristicLubinTateUnitParameterSeries F n a - 1).order.toNat :
          ℕ) := by
  exact
    equalCharacteristicLubinTatePrimitivePointInteger_displacement_addVal
      F n sigma a ha
      (equalCharacteristicLubinTateUnitParameterSeries_sub_one_ne_zero_of_sigma_ne_one
        F n sigma a ha hsigma)

end PrimitivePointDisplacementValuation


end ChosenRamificationTarget

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Ramification.LowerGroups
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
# Lower ramification groups of equal-characteristic Lubin--Tate levels

This module identifies the actual lower ramification groups attached to the
chosen complete valuation, both by visible unit-parameter coefficients and by
their exact cardinalities.
-/

noncomputable section

open scoped LaurentSeries Pointwise PowerSeries

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LubinTate.EqualCharacteristic
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v y

variable {K : Type u} [Field K]

section ChosenRamificationTarget

variable {K₀ : Type} [Field K₀]

/-- The actual real lower ramification group of the explicit
equal-characteristic Lubin--Tate level, formed from the chosen
integral-closure valuation. -/
noncomputable def equalCharacteristicLubinTateRealLowerRamificationGroup
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (s : ℝ) :
    Subgroup Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩) :=
  RamificationTheory.HilbertRamification.Higher.lowerRamificationGroup
    (base := (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF)
    (target := (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF)
    (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
      F n)
    s

/-- Finite-dimensionality for the explicit level while computing its lower
ramification groups. -/
noncomputable local instance
    equalCharacteristicLubinTateLevelField_finiteDimensional_forLowerGroups
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
  equalCharacteristicLubinTateLevelField_finiteDimensional F n

/-- Galoisness for the explicit level while computing its lower
ramification groups. -/
noncomputable local instance
    equalCharacteristicLubinTateLevelField_isGalois_forLowerGroups
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    IsGalois F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
  equalCharacteristicLubinTateLevelField_isGalois F n

/-- At a natural lower index, membership in the actual Lubin--Tate lower
ramification group is detected by the displacement of its primitive
uniformizer alone. -/
theorem
    mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_primitivePoint
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n i : ℕ)
    (sigma : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩)) :
    sigma ∈ equalCharacteristicLubinTateRealLowerRamificationGroup
        F n (i : ℝ) ↔
      ((i + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
          (valuationSubringAutOfUniqueExtension
              (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
                F n)
              sigma (equalCharacteristicLubinTatePrimitivePointInteger F n) -
            equalCharacteristicLubinTatePrimitivePointInteger F n) := by
  change
    sigma ∈ lowerRamificationGroup
        (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          F n) (i : ℝ) ↔ _
  constructor
  · intro hsigma
    have hall :=
      (mem_lowerRamificationGroup_nat_iff
        (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          F n)
        i sigma).mp hsigma
    exact
      (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
        (valuationSubringAutOfUniqueExtension
            (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
              F n)
            sigma (equalCharacteristicLubinTatePrimitivePointInteger F n) -
          equalCharacteristicLubinTatePrimitivePointInteger F n)
        (i + 1)).mp
        (hall (equalCharacteristicLubinTatePrimitivePointInteger F n))
  · intro hdisplacement
    apply
      (mem_lowerRamificationGroup_nat_iff
        (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          F n)
        i sigma).mpr
    intro z
    apply
      valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin
        (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          F n)
    · exact
        (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
          (valuationSubringAutOfUniqueExtension
              (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
                F n)
              sigma (equalCharacteristicLubinTatePrimitivePointInteger F n) -
            equalCharacteristicLubinTatePrimitivePointInteger F n)
          (i + 1)).mpr hdisplacement
    · exact
        (equalCharacteristicLubinTatePrimitivePointInteger_adjoin_eq_top
          F n).symm.le
          (show z ∈
              (⊤ : Subalgebra
                (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
                (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring) from
            by simp)

/-- Elementwise lower-ramification form: if a nonidentity
automorphism first differs from the identity unit parameter in degree `k`,
then it belongs to the natural lower group `G_i` exactly when
`i + 1 ≤ q^k`. -/
theorem
    mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_parameterPower_of_ne_one
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n i : ℕ)
    (sigma : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩))
    (a : equalCharacteristicLubinTateUnitParameter F n)
    (ha :
      sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen)
    (hsigma : sigma ≠ 1) :
    sigma ∈ equalCharacteristicLubinTateRealLowerRamificationGroup
        F n (i : ℝ) ↔
      ((i + 1 : ℕ) : ℕ∞) ≤
        (Nat.card F.residueField ^
          (equalCharacteristicLubinTateUnitParameterSeries F n a - 1).order.toNat :
            ℕ) := by
  rw [
    mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_primitivePoint]
  rw [
    equalCharacteristicLubinTatePrimitivePointInteger_displacement_addVal_of_ne_one
      F n sigma a ha hsigma]

/-- The explicit finite unit-parameter bijection with the Galois group of the
chosen equal-characteristic Lubin--Tate level. -/
noncomputable def equalCharacteristicLubinTateUnitParameterEquivGal
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateUnitParameter F n ≃
      Gal((equalCharacteristicLubinTateLevelField F n) /
        LaurentSeries F.residueField) :=
  Equiv.ofBijective
    (equalCharacteristicLubinTateUnitParameterToGal F n)
    ⟨equalCharacteristicLubinTateUnitParameterToGal_injective F n,
      equalCharacteristicLubinTateUnitParameterToGal_surjective F n⟩

@[simp]
theorem equalCharacteristicLubinTateUnitParameterEquivGal_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterEquivGal F n a =
      equalCharacteristicLubinTateUnitParameterToGal F n a :=
  rfl

/-- For the automorphism attached to a finite unit parameter, membership in a
natural lower group is the parameter-power inequality, with the identity case
included explicitly and no side hypotheses. -/
theorem mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_parameterPower
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n i : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterToGal F n a ∈
        equalCharacteristicLubinTateRealLowerRamificationGroup F n (i : ℝ) ↔
      equalCharacteristicLubinTateUnitParameterToGal F n a = 1 ∨
        ((i + 1 : ℕ) : ℕ∞) ≤
          (Nat.card F.residueField ^
            (equalCharacteristicLubinTateUnitParameterSeries F n a - 1).order.toNat :
              ℕ) := by
  let sigma :=
    equalCharacteristicLubinTateUnitParameterToGal F n a
  have ha :
      sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen := by
    calc
      sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
          equalCharacteristicLubinTateUnitParameterLevelRoot F n a := by
            exact equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_gen F n a
      _ = equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen :=
        (equalCharacteristicLubinTateLevelBracket_gen F n a).symm
  by_cases hsigma : sigma = 1
  · constructor
    · exact fun _ => Or.inl hsigma
    · intro _
      simp [sigma, hsigma]
  · rw [
      mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_parameterPower_of_ne_one
        F n i sigma a ha hsigma]
    change _ ↔ sigma = 1 ∨ _
    exact (or_iff_right hsigma).symm

 def equalCharacteristicLubinTateOneUnitParameter
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTateUnitParameter F n :=
  equalCharacteristicLubinTateUnitParameterOfCoefficients F n 1 (fun _ => 0)

@[simp]
private theorem equalCharacteristicLubinTateOneUnitParameterSeries
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTateUnitParameterSeries F n
        (equalCharacteristicLubinTateOneUnitParameter F n) = 1 := by
  ext i
  cases i with
  | zero =>
      simp [equalCharacteristicLubinTateOneUnitParameter,
        equalCharacteristicLubinTateUnitParameterOfCoefficients]
  | succ i =>
      by_cases hi : i < n
      · let j : Fin n := ⟨i, hi⟩
        simpa [j, equalCharacteristicLubinTateOneUnitParameter,
            equalCharacteristicLubinTateUnitParameterOfCoefficients] using
          equalCharacteristicLubinTateUnitParameterSeries_coeff_succ
            F n (equalCharacteristicLubinTateOneUnitParameter F n) j
      · simp [equalCharacteristicLubinTateUnitParameterSeries,
          equalCharacteristicLubinTateOneUnitParameter,
          equalCharacteristicLubinTateUnitParameterOfCoefficients]

@[simp]
private theorem equalCharacteristicLubinTateOneUnitParameterToGal
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateUnitParameterToGal F n
        (equalCharacteristicLubinTateOneUnitParameter F n) = 1 := by
  let a := equalCharacteristicLubinTateOneUnitParameter F n
  let sigma := equalCharacteristicLubinTateUnitParameterToGal F n a
  have ha :
      sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen := by
    calc
      sigma (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
          equalCharacteristicLubinTateUnitParameterLevelRoot F n a := by
            exact equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_gen F n a
      _ = equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen :=
        (equalCharacteristicLubinTateLevelBracket_gen F n a).symm
  by_contra hsigma
  have hne :=
    equalCharacteristicLubinTateUnitParameterSeries_sub_one_ne_zero_of_sigma_ne_one
      F n sigma a ha hsigma
  apply hne
  simp [a, equalCharacteristicLubinTateOneUnitParameterSeries]

private theorem equalCharacteristicLubinTateUnitParameterToGal_eq_one_iff
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterToGal F n a = 1 ↔
      a = equalCharacteristicLubinTateOneUnitParameter F n := by
  constructor
  · intro ha
    apply equalCharacteristicLubinTateUnitParameterToGal_injective F n
    rw [ha, equalCharacteristicLubinTateOneUnitParameterToGal]
  · rintro rfl
    exact equalCharacteristicLubinTateOneUnitParameterToGal F n

@[simp]
private theorem equalCharacteristicLubinTateUnitParameterSeries_sub_one_eq_zero_iff
    (F : LocalField.{u, v} K)
    (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterSeries F n a - 1 = 0 ↔
      a = equalCharacteristicLubinTateOneUnitParameter F n := by
  constructor
  · intro ha
    have hseries :
        equalCharacteristicLubinTateUnitParameterSeries F n a = 1 :=
      sub_eq_zero.mp ha
    apply equalCharacteristicLubinTateUnitParameter_eq_of_coeff_eq F n
    intro i hi
    rw [hseries, equalCharacteristicLubinTateOneUnitParameterSeries]
  · rintro rfl
    rw [equalCharacteristicLubinTateOneUnitParameterSeries, sub_self]

/-- At the lower endpoint `q^k - 1`, membership is equivalent to vanishing of
the first `k` coefficients of the visible difference from the identity. -/
theorem mem_equalCharacteristicLubinTateRealLowerRamificationGroup_pow_sub_one_iff_coeff_zero
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterToGal F n a ∈
        equalCharacteristicLubinTateRealLowerRamificationGroup F n
          ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) ↔
      ∀ j < k,
        PowerSeries.coeff j
            (equalCharacteristicLubinTateUnitParameterSeries F n a - 1) = 0 := by
  let q := Nat.card F.residueField
  let u := equalCharacteristicLubinTateUnitParameterSeries F n a - 1
  have hqone : 1 < q :=
    (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have hqpos : 0 < q := Nat.zero_lt_one.trans hqone
  have hqpow : 1 ≤ q ^ k := by
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hqpos))
  rw [
    mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_parameterPower,
    Nat.sub_add_cancel hqpow]
  change
    equalCharacteristicLubinTateUnitParameterToGal F n a = 1 ∨
        ((q ^ k : ℕ) : ℕ∞) ≤ ((q ^ u.order.toNat : ℕ) : ℕ∞) ↔
      ∀ j < k, PowerSeries.coeff j u = 0
  constructor
  · rintro (hsigma | hpow)
    · have ha :
          a = equalCharacteristicLubinTateOneUnitParameter F n :=
        (equalCharacteristicLubinTateUnitParameterToGal_eq_one_iff
          F n a).mp hsigma
      subst a
      simp [u, equalCharacteristicLubinTateOneUnitParameterSeries]
    · intro j hj
      have hpowNat : q ^ k ≤ q ^ u.order.toNat := by
        exact_mod_cast hpow
      have hkorder : k ≤ u.order.toNat := by
        by_contra hk
        have horderlt : u.order.toNat < k := Nat.lt_of_not_ge hk
        have hp :=
          Nat.pow_lt_pow_right hqone horderlt
        omega
      exact
        PowerSeries.coeff_of_lt_order_toNat j
          (lt_of_lt_of_le hj hkorder)
  · intro hcoeff
    by_cases ha :
        a = equalCharacteristicLubinTateOneUnitParameter F n
    · left
      exact
        (equalCharacteristicLubinTateUnitParameterToGal_eq_one_iff
          F n a).mpr ha
    · right
      have hu : u ≠ 0 := by
        intro hu
        apply ha
        exact
          (equalCharacteristicLubinTateUnitParameterSeries_sub_one_eq_zero_iff
            F n a).mp hu
      have horder : (k : ℕ∞) ≤ u.order :=
        PowerSeries.nat_le_order u k hcoeff
      have hordertop : u.order ≠ ⊤ := by
        intro htop
        exact hu (PowerSeries.order_eq_top.mp htop)
      have hcoe : ((u.order.toNat : ℕ) : ℕ∞) = u.order :=
        ENat.natCast_toNat hordertop
      have hkorder : k ≤ u.order.toNat := by
        rw [← hcoe] at horder
        exact_mod_cast horder
      have hpowNat : q ^ k ≤ q ^ u.order.toNat :=
        Nat.pow_le_pow_right hqpos hkorder
      exact_mod_cast hpowNat

 def equalCharacteristicLubinTateUnitParameterVanishesBefore
    (F : LocalField.{u, v} K) (n k : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) : Prop :=
  a.constantUnit = 1 ∧
    ∀ i : Fin n, i.val + 1 < k → a.higherCoeff i = 0

 theorem equalCharacteristicLubinTateUnitParameter_coeff_zero_iff_vanishesBefore
    (F : LocalField.{u, v} K)
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    (∀ j < k,
        PowerSeries.coeff j
            (equalCharacteristicLubinTateUnitParameterSeries F n a - 1) = 0) ↔
      equalCharacteristicLubinTateUnitParameterVanishesBefore
        F n k a := by
  constructor
  · intro hcoeff
    constructor
    · apply Units.ext
      have hzero := hcoeff 0 hk
      rw [map_sub] at hzero
      have hconstant :
          (a.constantUnit : F.residueField) = 1 := by
        simpa only [
          equalCharacteristicLubinTateUnitParameterSeries_coeff_zero,
          PowerSeries.coeff_one, ite_eq_left] using sub_eq_zero.mp hzero
      exact hconstant
    · intro i hi
      have hcoeffi := hcoeff (i.val + 1) hi
      rw [map_sub,
        equalCharacteristicLubinTateUnitParameterSeries_coeff_succ,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero i.val)] at hcoeffi
      simpa using hcoeffi
  · rintro ⟨hconstant, hhigher⟩ j hj
    cases j with
    | zero =>
        rw [map_sub,
          equalCharacteristicLubinTateUnitParameterSeries_coeff_zero,
          PowerSeries.coeff_one, ite_eq_left rfl, hconstant]
        simp
    | succ j =>
        have hjn : j < n := by omega
        let i : Fin n := ⟨j, hjn⟩
        have hi : i.val + 1 < k := by simpa [i] using hj
        have hz := hhigher i hi
        rw [map_sub]
        change
          PowerSeries.coeff (i.val + 1)
              (equalCharacteristicLubinTateUnitParameterSeries F n a) -
            PowerSeries.coeff (i.val + 1) 1 = 0
        rw [equalCharacteristicLubinTateUnitParameterSeries_coeff_succ,
          PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero j)]
        simpa [i] using hz

 def equalCharacteristicLubinTateTailIndex
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (j : Fin (n + 1 - k)) : Fin n :=
  ⟨k - 1 + j.val, by omega⟩

 def equalCharacteristicLubinTateTailOffset
    (n k : ℕ) (_hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (i : Fin n) (hi : k ≤ i.val + 1) : Fin (n + 1 - k) :=
  ⟨i.val + 1 - k, by omega⟩

 theorem equalCharacteristicLubinTateTailIndex_offset
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (i : Fin n) (hi : k ≤ i.val + 1) :
    equalCharacteristicLubinTateTailIndex n k hk hkn
        (equalCharacteristicLubinTateTailOffset n k hk hkn i hi) = i := by
  apply Fin.ext
  simp [equalCharacteristicLubinTateTailIndex,
    equalCharacteristicLubinTateTailOffset]
  omega

 theorem equalCharacteristicLubinTateTailOffset_index
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (j : Fin (n + 1 - k)) :
    equalCharacteristicLubinTateTailOffset n k hk hkn
        (equalCharacteristicLubinTateTailIndex n k hk hkn j)
        (by
          simp [equalCharacteristicLubinTateTailIndex]
          omega) = j := by
  apply Fin.ext
  simp [equalCharacteristicLubinTateTailIndex,
    equalCharacteristicLubinTateTailOffset]
  omega

 def equalCharacteristicLubinTateUnitParameterVanishesBeforeEquiv
    (F : LocalField.{u, v} K)
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    {a : equalCharacteristicLubinTateUnitParameter F n //
      equalCharacteristicLubinTateUnitParameterVanishesBefore
        F n k a} ≃
      (Fin (n + 1 - k) → F.residueField) where
  toFun a j :=
    a.1.higherCoeff
      (equalCharacteristicLubinTateTailIndex n k hk hkn j)
  invFun g :=
    ⟨equalCharacteristicLubinTateUnitParameterOfCoefficients F n 1
        (fun i =>
          if hi : k ≤ i.val + 1 then
            g (equalCharacteristicLubinTateTailOffset
              n k hk hkn i hi)
          else 0),
      by
        constructor
        · rfl
        · intro i hi
          simp [equalCharacteristicLubinTateUnitParameterOfCoefficients,
            not_le.mpr hi]⟩
  left_inv a := by
    apply Subtype.ext
    apply equalCharacteristicLubinTateUnitParameter_ext F n
    · change 1 = a.1.constantUnit
      exact a.2.1.symm
    · funext i
      by_cases hi : k ≤ i.val + 1
      · change
          (if h : k ≤ i.val + 1 then
              a.1.higherCoeff
                (equalCharacteristicLubinTateTailIndex n k hk hkn
                  (equalCharacteristicLubinTateTailOffset
                    n k hk hkn i h))
            else 0) =
            a.1.higherCoeff i
        rw [dite_eq_left hi,
          equalCharacteristicLubinTateTailIndex_offset
            n k hk hkn i]
      · change
          (if h : k ≤ i.val + 1 then
              a.1.higherCoeff
                (equalCharacteristicLubinTateTailIndex n k hk hkn
                  (equalCharacteristicLubinTateTailOffset
                    n k hk hkn i h))
            else 0) =
            a.1.higherCoeff i
        rw [dite_eq_right hi]
        exact (a.2.2 i (Nat.lt_of_not_ge hi)).symm
  right_inv g := by
    funext j
    change
      (if hi :
          k ≤
            (equalCharacteristicLubinTateTailIndex
              n k hk hkn j).val + 1 then
          g (equalCharacteristicLubinTateTailOffset n k hk hkn
            (equalCharacteristicLubinTateTailIndex
              n k hk hkn j) hi)
        else 0) = g j
    have hi :
        k ≤
          (equalCharacteristicLubinTateTailIndex
            n k hk hkn j).val + 1 := by
      simp [equalCharacteristicLubinTateTailIndex]
      omega
    rw [dite_eq_left hi,
      equalCharacteristicLubinTateTailOffset_index n k hk hkn j]

private theorem equalCharacteristicLubinTateUnitParameterVanishesBefore_natCard
    (F : LocalField.{u, v} K)
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    Nat.card
        {a : equalCharacteristicLubinTateUnitParameter F n //
          equalCharacteristicLubinTateUnitParameterVanishesBefore
            F n k a} =
      Nat.card F.residueField ^ (n + 1 - k) := by
  rw [Nat.card_congr
      (equalCharacteristicLubinTateUnitParameterVanishesBeforeEquiv
        F n k hk hkn),
    Nat.card_fun, Nat.card_fin]

 noncomputable def
    equalCharacteristicLubinTateRealLowerRamificationGroupEquivVanishesBefore
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    equalCharacteristicLubinTateRealLowerRamificationGroup F n
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) ≃
      {a : equalCharacteristicLubinTateUnitParameter F n //
        equalCharacteristicLubinTateUnitParameterVanishesBefore
          F n k a} where
  toFun sigma := by
    let e := equalCharacteristicLubinTateUnitParameterEquivGal F n
    let a := e.symm sigma.1
    refine ⟨a, ?_⟩
    apply
      (equalCharacteristicLubinTateUnitParameter_coeff_zero_iff_vanishesBefore
        F n k hk hkn a).mp
    apply
      (mem_equalCharacteristicLubinTateRealLowerRamificationGroup_pow_sub_one_iff_coeff_zero
        F n k a).mp
    change e (e.symm sigma.1) ∈
      equalCharacteristicLubinTateRealLowerRamificationGroup F n
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)
    simpa using sigma.2
  invFun a := by
    let e := equalCharacteristicLubinTateUnitParameterEquivGal F n
    refine ⟨e a.1, ?_⟩
    change equalCharacteristicLubinTateUnitParameterToGal F n a.1 ∈
      equalCharacteristicLubinTateRealLowerRamificationGroup F n
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)
    apply
      (mem_equalCharacteristicLubinTateRealLowerRamificationGroup_pow_sub_one_iff_coeff_zero
        F n k a.1).mpr
    exact
      (equalCharacteristicLubinTateUnitParameter_coeff_zero_iff_vanishesBefore
        F n k hk hkn a.1).mpr a.2
  left_inv sigma := by
    apply Subtype.ext
    exact
      (equalCharacteristicLubinTateUnitParameterEquivGal F n).apply_symm_apply
        sigma.1
  right_inv a := by
    apply Subtype.ext
    exact
      (equalCharacteristicLubinTateUnitParameterEquivGal F n).symm_apply_apply
        a.1

/-- For `1 ≤ k ≤ n + 1`, the lower group at `q^k - 1` has order
`q^(n + 1 - k)`. -/
theorem equalCharacteristicLubinTateRealLowerRamificationGroup_natCard_pow_sub_one
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    Nat.card
        (equalCharacteristicLubinTateRealLowerRamificationGroup F n
          ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)) =
      Nat.card F.residueField ^ (n + 1 - k) := by
  rw [Nat.card_congr
      (equalCharacteristicLubinTateRealLowerRamificationGroupEquivVanishesBefore
        F n k hk hkn),
    equalCharacteristicLubinTateUnitParameterVanishesBefore_natCard
      F n k hk hkn]

/-- On the whole interval `q^(k-1) ≤ r < q^k`, lower-group membership is
controlled by the same first-`k` coefficient condition. -/
theorem mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_coeff_zero_of_pow_interval
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k r : ℕ) (hk : 1 ≤ k)
    (hlow : Nat.card F.residueField ^ (k - 1) ≤ r)
    (hhigh : r < Nat.card F.residueField ^ k)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterToGal F n a ∈
        equalCharacteristicLubinTateRealLowerRamificationGroup F n (r : ℝ) ↔
      ∀ j < k,
        PowerSeries.coeff j
            (equalCharacteristicLubinTateUnitParameterSeries F n a - 1) = 0 := by
  let q := Nat.card F.residueField
  let u := equalCharacteristicLubinTateUnitParameterSeries F n a - 1
  have hqone : 1 < q :=
    (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have hqpos : 0 < q := Nat.zero_lt_one.trans hqone
  change q ^ (k - 1) ≤ r at hlow
  change r < q ^ k at hhigh
  rw [
    mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_parameterPower]
  change
    equalCharacteristicLubinTateUnitParameterToGal F n a = 1 ∨
        (((r + 1 : ℕ) : ℕ∞) ≤ ((q ^ u.order.toNat : ℕ) : ℕ∞)) ↔
      ∀ j < k, PowerSeries.coeff j u = 0
  constructor
  · rintro (hsigma | hpow)
    · have ha :
          a = equalCharacteristicLubinTateOneUnitParameter F n :=
        (equalCharacteristicLubinTateUnitParameterToGal_eq_one_iff
          F n a).mp hsigma
      subst a
      simp [u, equalCharacteristicLubinTateOneUnitParameterSeries]
    · intro j hj
      have hpowNat : r + 1 ≤ q ^ u.order.toNat := by
        exact_mod_cast hpow
      have hlower : q ^ (k - 1) < q ^ u.order.toNat :=
        lt_of_le_of_lt hlow (lt_of_lt_of_le (Nat.lt_succ_self r) hpowNat)
      have hkorder : k ≤ u.order.toNat := by
        have hpred : k - 1 < u.order.toNat := by
          by_contra hnot
          have horder : u.order.toNat ≤ k - 1 :=
            Nat.le_of_not_gt hnot
          have hp :=
            Nat.pow_le_pow_right hqpos horder
          omega
        omega
      exact
        PowerSeries.coeff_of_lt_order_toNat j
          (lt_of_lt_of_le hj hkorder)
  · intro hcoeff
    by_cases ha :
        a = equalCharacteristicLubinTateOneUnitParameter F n
    · left
      exact
        (equalCharacteristicLubinTateUnitParameterToGal_eq_one_iff
          F n a).mpr ha
    · right
      have hu : u ≠ 0 := by
        intro hu
        apply ha
        exact
          (equalCharacteristicLubinTateUnitParameterSeries_sub_one_eq_zero_iff
            F n a).mp hu
      have horder : (k : ℕ∞) ≤ u.order :=
        PowerSeries.nat_le_order u k hcoeff
      have hordertop : u.order ≠ ⊤ := by
        intro htop
        exact hu (PowerSeries.order_eq_top.mp htop)
      have hcoe : ((u.order.toNat : ℕ) : ℕ∞) = u.order :=
        ENat.natCast_toNat hordertop
      have hkorder : k ≤ u.order.toNat := by
        rw [← hcoe] at horder
        exact_mod_cast horder
      have hpowNat : r + 1 ≤ q ^ u.order.toNat :=
        (by omega : r + 1 ≤ q ^ k).trans
          (Nat.pow_le_pow_right hqpos hkorder)
      exact_mod_cast hpowNat

/-- The lower-group order is constant on `q^(k-1) ≤ r < q^k`. -/
theorem equalCharacteristicLubinTateRealLowerRamificationGroup_natCard_of_pow_interval
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k r : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (hlow : Nat.card F.residueField ^ (k - 1) ≤ r)
    (hhigh : r < Nat.card F.residueField ^ k) :
    Nat.card
        (equalCharacteristicLubinTateRealLowerRamificationGroup F n (r : ℝ)) =
      Nat.card F.residueField ^ (n + 1 - k) := by
  have hgroup :
      equalCharacteristicLubinTateRealLowerRamificationGroup F n (r : ℝ) =
        equalCharacteristicLubinTateRealLowerRamificationGroup F n
          ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) := by
    ext sigma
    let e := equalCharacteristicLubinTateUnitParameterEquivGal F n
    let a := e.symm sigma
    have hsigma : e a = sigma := e.apply_symm_apply sigma
    rw [← hsigma]
    change
      equalCharacteristicLubinTateUnitParameterToGal F n a ∈
          equalCharacteristicLubinTateRealLowerRamificationGroup F n (r : ℝ) ↔
        equalCharacteristicLubinTateUnitParameterToGal F n a ∈
          equalCharacteristicLubinTateRealLowerRamificationGroup F n
            ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)
    rw [
      mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_coeff_zero_of_pow_interval
        F n k r hk hlow hhigh a,
      mem_equalCharacteristicLubinTateRealLowerRamificationGroup_pow_sub_one_iff_coeff_zero]
  rw [hgroup,
    equalCharacteristicLubinTateRealLowerRamificationGroup_natCard_pow_sub_one
      F n k hk hkn]


end ChosenRamificationTarget

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.LowerRamification
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Lower ramification groups of standard Lubin--Tate levels

This file places the genuine real lower ramification filtration on a standard
Lubin--Tate level.  Since the integral closure is generated by the primitive
Lubin--Tate uniformizer, membership at a natural index is detected by the
displacement of that one element.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The actual real lower ramification group of a standard Lubin--Tate
level, formed using its integral-closure valuation. -/
noncomputable def standardLubinTateRealLowerRamificationGroup
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (s : ℝ) :
    Subgroup Gal((standardLubinTateLevelField hπ n) / K) :=
  lowerRamificationGroup
    (base := F.toCompleteDVF.toDVF)
    (target := (standardLubinTateLevelCompleteDVF hπ n).toDVF)
    (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension hπ n)
    s

noncomputable local instance
    standardLubinTateLevelField_finiteDimensional_forLowerRamification
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    FiniteDimensional K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_finiteDimensional hπ n

noncomputable local instance
    standardLubinTateLevelField_isGalois_forLowerRamification
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsGalois K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_isGalois hπ n

/-- At a natural lower index, an automorphism belongs to the lower
ramification group exactly when its displacement of the primitive
Lubin--Tate uniformizer has additive valuation at least `i + 1`. -/
theorem mem_standardLubinTateRealLowerRamificationGroup_nat_iff_primitivePoint
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n i : ℕ)
    (σ : Gal((standardLubinTateLevelField hπ n) / K)) :
    σ ∈ standardLubinTateRealLowerRamificationGroup hπ n (i : ℝ) ↔
      ((i + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (valuationSubringAutOfUniqueExtension
              (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
                hπ n)
              σ (standardLubinTatePrimitivePointInteger hπ n) -
            standardLubinTatePrimitivePointInteger hπ n) := by
  change
    σ ∈ lowerRamificationGroup
        (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          hπ n) (i : ℝ) ↔ _
  constructor
  · intro hσ
    have hall :=
      (mem_lowerRamificationGroup_nat_iff
        (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          hπ n)
        i σ).mp hσ
    exact
      (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
        (valuationSubringAutOfUniqueExtension
            (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
              hπ n)
            σ (standardLubinTatePrimitivePointInteger hπ n) -
          standardLubinTatePrimitivePointInteger hπ n)
        (i + 1)).mp
        (hall (standardLubinTatePrimitivePointInteger hπ n))
  · intro hdisplacement
    apply
      (mem_lowerRamificationGroup_nat_iff
        (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          hπ n)
        i σ).mpr
    intro z
    apply
      valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin
        (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          hπ n)
    · exact
        (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
          (valuationSubringAutOfUniqueExtension
              (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
                hπ n)
              σ (standardLubinTatePrimitivePointInteger hπ n) -
            standardLubinTatePrimitivePointInteger hπ n)
          (i + 1)).mpr hdisplacement
    · exact
        (standardLubinTatePrimitivePointInteger_adjoin_eq_top hπ n).symm.le
          (show z ∈
              (⊤ : Subalgebra F.valuationSubring
                (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) from
            by simp)

/-- At a nonnegative real lower index, the standard lower group is already
the group at the natural-number ceiling of that index. -/
theorem standardLubinTateRealLowerRamificationGroup_eq_natCeil
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    standardLubinTateRealLowerRamificationGroup hπ n s =
      standardLubinTateRealLowerRamificationGroup
        hπ n (⌈s⌉₊ : ℝ) := by
  have hexponent :
      realRamificationExponent s =
        realRamificationExponent (⌈s⌉₊ : ℝ) := by
    rw [realRamificationExponent_nat]
    unfold realRamificationExponent
    rw [Int.ceil_toNat, Nat.ceil_add_one hs]
  have hideal :
      realRamificationIdeal
          (standardLubinTateLevelCompleteDVF hπ n).toDVF s =
        realRamificationIdeal
          (standardLubinTateLevelCompleteDVF hπ n).toDVF
          (⌈s⌉₊ : ℝ) := by
    unfold realRamificationIdeal
    rw [hexponent]
  unfold standardLubinTateRealLowerRamificationGroup
  ext σ
  change
    (∀ a, _ ∈
      realRamificationIdeal
        (standardLubinTateLevelCompleteDVF hπ n).toDVF s) ↔
      ∀ a, _ ∈
        realRamificationIdeal
          (standardLubinTateLevelCompleteDVF hπ n).toDVF
          (⌈s⌉₊ : ℝ)
  rw [hideal]

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.LowerRamificationFormula
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Explicit lower ramification groups of finite Lubin--Tate levels

The displacement formula for a primitive Lubin--Tate point identifies the
lower ramification filtration with the principal-unit filtration transported
to the finite-level Galois group.  At the break `q ^ k - 1`, and throughout
the interval `q ^ (k - 1) ≤ r < q ^ k`, the group is the image of `U_F^k`.
Its cardinality is therefore `q ^ (n + 1 - k)`.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The primitive-point displacement threshold for a finite parameter is
equivalent to membership in the corresponding finite principal-unit
subgroup. -/
theorem
    standardLubinTateUnitParameterToGal_displacement_addVal_ge_iff_mem_parameterSubgroup
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) (k : ℕ)
    (hkn : k ≤ n + 1) :
    ((Nat.card F.residueField ^ k : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (valuationSubringAutOfUniqueExtension
              (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
                hπ n)
              (standardLubinTateUnitParameterToGal F hπ n a)
              (standardLubinTatePrimitivePointInteger hπ n) -
            standardLubinTatePrimitivePointInteger hπ n) ↔
      a ∈ standardLubinTateUnitParameterSubgroup F n k := by
  rw [
    standardLubinTateUnitParameterToGal_displacement_addVal_ge_iff_chosenRepresentative_mem
      F hπ n a k hkn]
  simpa only [standardLubinTateUnitParameterChosenRepresentative_spec] using
    (standardLubinTateUnitParameterClass_mem_subgroup_iff
      F n k hkn
      (standardLubinTateUnitParameterChosenRepresentative F n a)).symm

/-- At the lower break `q ^ k - 1`, the real lower ramification group is the
Galois image of the `k`-th finite principal-unit subgroup. -/
theorem
    standardLubinTateRealLowerRamificationGroup_pow_sub_one_eq_galoisParameterSubgroup
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    standardLubinTateRealLowerRamificationGroup hπ n
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) =
      standardLubinTateGaloisParameterSubgroup F hπ n k := by
  ext σ
  obtain ⟨a, rfl⟩ :=
    standardLubinTateUnitParameterToGal_surjective F hπ n σ
  have hkpos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  have hqpow : 1 ≤ Nat.card F.residueField ^ k :=
    (Nat.one_lt_pow hkpos.ne'
      (Finite.one_lt_card : 1 < Nat.card F.residueField)).le
  rw [mem_standardLubinTateRealLowerRamificationGroup_nat_iff_primitivePoint,
    Nat.sub_add_cancel hqpow,
    standardLubinTateUnitParameterToGal_displacement_addVal_ge_iff_mem_parameterSubgroup
      F hπ n a k hkn,
    standardLubinTateUnitParameterToGal_mem_galoisParameterSubgroup_iff]

/-- The lower ramification group at `q ^ k - 1` has order
`q ^ (n + 1 - k)`. -/
theorem standardLubinTateRealLowerRamificationGroup_pow_sub_one_natCard
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    Nat.card
        (standardLubinTateRealLowerRamificationGroup hπ n
          ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)) =
      Nat.card F.residueField ^ (n + 1 - k) := by
  rw [
    standardLubinTateRealLowerRamificationGroup_pow_sub_one_eq_galoisParameterSubgroup
      F hπ n k hk hkn,
    standardLubinTateGaloisParameterSubgroup_natCard F hπ n k hk hkn]

/-- On a full power interval, the primitive-point displacement threshold for
a finite parameter is equivalent to membership in the `k`-th finite
principal-unit subgroup. -/
theorem
    standardLubinTateUnitParameterToGal_interval_displacement_iff_mem_parameterSubgroup
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) (k r : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (hlower : Nat.card F.residueField ^ (k - 1) ≤ r)
    (hupper : r < Nat.card F.residueField ^ k) :
    (((r + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (valuationSubringAutOfUniqueExtension
              (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
                hπ n)
              (standardLubinTateUnitParameterToGal F hπ n a)
              (standardLubinTatePrimitivePointInteger hπ n) -
            standardLubinTatePrimitivePointInteger hπ n)) ↔
      a ∈ standardLubinTateUnitParameterSubgroup F n k := by
  rw [standardLubinTateUnitParameterToGal_apply_primitivePointInteger]
  rw [
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem_of_pow_interval
      hπ n (standardLubinTateUnitParameterChosenRepresentative F n a)
      k r hk hkn hlower hupper]
  simpa only [standardLubinTateUnitParameterChosenRepresentative_spec] using
    (standardLubinTateUnitParameterClass_mem_subgroup_iff
      F n k hkn
      (standardLubinTateUnitParameterChosenRepresentative F n a)).symm

/-- Throughout `q ^ (k - 1) ≤ r < q ^ k`, the real lower ramification group
is the Galois image of the `k`-th finite principal-unit subgroup. -/
theorem
    standardLubinTateRealLowerRamificationGroup_eq_galoisParameterSubgroup_of_pow_interval
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k r : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (hlower : Nat.card F.residueField ^ (k - 1) ≤ r)
    (hupper : r < Nat.card F.residueField ^ k) :
    standardLubinTateRealLowerRamificationGroup hπ n (r : ℝ) =
      standardLubinTateGaloisParameterSubgroup F hπ n k := by
  ext σ
  obtain ⟨a, rfl⟩ :=
    standardLubinTateUnitParameterToGal_surjective F hπ n σ
  rw [mem_standardLubinTateRealLowerRamificationGroup_nat_iff_primitivePoint,
    standardLubinTateUnitParameterToGal_interval_displacement_iff_mem_parameterSubgroup
      F hπ n a k r hk hkn hlower hupper,
    standardLubinTateUnitParameterToGal_mem_galoisParameterSubgroup_iff]

/-- Throughout a full power interval, the real lower ramification group has
order `q ^ (n + 1 - k)`. -/
theorem
    standardLubinTateRealLowerRamificationGroup_natCard_of_pow_interval
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k r : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (hlower : Nat.card F.residueField ^ (k - 1) ≤ r)
    (hupper : r < Nat.card F.residueField ^ k) :
    Nat.card
        (standardLubinTateRealLowerRamificationGroup hπ n (r : ℝ)) =
      Nat.card F.residueField ^ (n + 1 - k) := by
  rw [
    standardLubinTateRealLowerRamificationGroup_eq_galoisParameterSubgroup_of_pow_interval
      F hπ n k r hk hkn hlower hupper,
    standardLubinTateGaloisParameterSubgroup_natCard F hπ n k hk hkn]

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.UnitQuotientCard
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
# LubinTate the explicit norm-subgroup computation: cardinality of the standard Lubin--Tate quotient

At repository level `n`, reduction modulo `T^(n+1)` identifies the quotient
of the power-series unit group by its explicit higher-unit kernel with the
units of the truncated power-series ring.  Its elements are parametrized by
one nonzero constant coefficient and `n` arbitrary further coefficients, so
the quotient has cardinality `(q - 1) q^n`.

The power-series/integer-ring equivalence, the light quotient equivalence
from the unramified norm-index formula, and the normalized Laurent uniformizer then give
the same cardinality for `K^x / (<T^-1> U^(n+1))`.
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

 noncomputable def unitParameterReduction
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTateUnitParameter F n →
      (equalCharacteristicLubinTateTruncatedRing F n)ˣ :=
  fun a => equalCharacteristicLubinTateUnitReduction F n
    (equalCharacteristicLubinTateUnitParameterUnit F n a)

 theorem unitParameterReduction_injective
    (F : LocalField.{u, v} K) (n : ℕ) :
    Function.Injective (unitParameterReduction F n) := by
  intro a b hab
  apply equalCharacteristicLubinTateUnitParameter_eq_of_coeff_eq F n a b
  intro i hi
  have hmk := congrArg Units.val hab
  change equalCharacteristicLubinTateTruncatedRingMk F n
      (equalCharacteristicLubinTateUnitParameterSeries F n a) =
    equalCharacteristicLubinTateTruncatedRingMk F n
      (equalCharacteristicLubinTateUnitParameterSeries F n b) at hmk
  have hdvd : PowerSeries.X ^ (n + 1) ∣
      equalCharacteristicLubinTateUnitParameterSeries F n a -
        equalCharacteristicLubinTateUnitParameterSeries F n b := by
    rw [← Ideal.mem_span_singleton,
      ← equalCharacteristicLubinTateTruncatedRingMk_eq_iff F n]
    exact hmk
  have hz := PowerSeries.X_pow_dvd_iff.mp hdvd i
    (Nat.lt_succ_iff.mpr hi)
  rw [map_sub, sub_eq_zero] at hz
  exact hz

 theorem unitParameterReduction_surjective
    (F : LocalField.{u, v} K) (n : ℕ) :
    Function.Surjective (unitParameterReduction F n) := by
  intro z
  obtain ⟨u, hu⟩ :=
    equalCharacteristicLubinTateUnitReduction_surjective F n z
  let a : equalCharacteristicLubinTateUnitParameter F n :=
    equalCharacteristicLubinTateUnitParameterOfCoefficients F n
      (Units.map (PowerSeries.constantCoeff (R := F.residueField)) u)
      (fun i => PowerSeries.coeff (i + 1) (u : F.residueField⟦X⟧))
  refine ⟨a, ?_⟩
  change equalCharacteristicLubinTateUnitReduction F n
      (equalCharacteristicLubinTateUnitParameterUnit F n a) = z
  rw [← hu]
  apply Units.ext
  change equalCharacteristicLubinTateTruncatedRingMk F n
      (equalCharacteristicLubinTateUnitParameterSeries F n a) =
    equalCharacteristicLubinTateTruncatedRingMk F n
      (u : F.residueField⟦X⟧)
  rw [equalCharacteristicLubinTateTruncatedRingMk_eq_iff,
    Ideal.mem_span_singleton]
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro j hj
  rw [map_sub, sub_eq_zero]
  cases j with
  | zero =>
      rw [equalCharacteristicLubinTateUnitParameterSeries_coeff_zero]
      change PowerSeries.constantCoeff (u : F.residueField⟦X⟧) =
        PowerSeries.coeff 0 (u : F.residueField⟦X⟧)
      exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm
  | succ j =>
      have hjn : j < n := by omega
      have hcoeff :=
        equalCharacteristicLubinTateUnitParameterSeries_coeff_succ
          F n a ⟨j, hjn⟩
      change PowerSeries.coeff (j + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a) =
        a.higherCoeff ⟨j, hjn⟩ at hcoeff
      rw [hcoeff]
      rfl

 noncomputable def unitParameterReductionEquiv
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTateUnitParameter F n ≃
      (equalCharacteristicLubinTateTruncatedRing F n)ˣ :=
  Equiv.ofBijective (unitParameterReduction F n)
    ⟨unitParameterReduction_injective F n,
      unitParameterReduction_surjective F n⟩

private theorem truncatedUnitsFinite
    (F : LocalField.{u, v} K) (n : ℕ) :
    Finite (equalCharacteristicLubinTateTruncatedRing F n)ˣ :=
  Finite.of_equiv (equalCharacteristicLubinTateUnitParameter F n)
    (unitParameterReductionEquiv F n)

theorem unitQuotientFinite
    (F : LocalField.{u, v} K) (n : ℕ) :
    Finite
      (F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n) := by
  let : Finite (equalCharacteristicLubinTateTruncatedRing F n)ˣ :=
    truncatedUnitsFinite F n
  exact
    Finite.of_equiv (equalCharacteristicLubinTateTruncatedRing F n)ˣ
      (equalCharacteristicLubinTateUnitQuotientEquivTruncatedUnits
        F n).symm.toEquiv

/-- The explicit unit quotient at repository level `n` has order
`(q - 1) q^n`, where `q` is the residue-field cardinality. -/
theorem equalCharacteristicLubinTateUnitQuotient_natCard
    (F : LocalField.{u, v} K) (n : ℕ) :
    letI : Finite
        (F.residueField⟦X⟧ˣ ⧸
          equalCharacteristicLubinTateHigherUnitSubgroup F n) :=
      unitQuotientFinite F n
    Nat.card
        (F.residueField⟦X⟧ˣ ⧸
          equalCharacteristicLubinTateHigherUnitSubgroup F n) =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  let : Finite
      (F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n) :=
    unitQuotientFinite F n
  let : Finite (equalCharacteristicLubinTateTruncatedRing F n)ˣ :=
    truncatedUnitsFinite F n
  calc
    Nat.card
        (F.residueField⟦X⟧ˣ ⧸
          equalCharacteristicLubinTateHigherUnitSubgroup F n) =
        Nat.card (equalCharacteristicLubinTateTruncatedRing F n)ˣ :=
      Nat.card_congr
        (equalCharacteristicLubinTateUnitQuotientEquivTruncatedUnits
          F n).toEquiv
    _ = Nat.card (equalCharacteristicLubinTateUnitParameter F n) :=
      Nat.card_congr
        (unitParameterReductionEquiv F n).symm
    _ = (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n :=
      equalCharacteristicLubinTateUnitParameter_natCard F n

/-- The canonical power-series unit quotient is the integer-unit quotient of
the Laurent valuation ring at the same depth. -/
 noncomputable def
    unitQuotientCard_powerSeriesQuotientEquivLaurentIntegerQuotient
    (F : LocalField.{u, v} K) (n : ℕ) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n ≃*
      IntegerUnitsPrincipalQuot F.residueField⸨X⸩ (n + 1) := by
  let B := F.residueField⸨X⸩
  letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let e := equalCharacteristicPowerSeriesUnitsEquivLaurentInteger
    F.residueField
  let phi : F.residueField⟦X⟧ˣ →*
      IntegerUnitsPrincipalQuot B (n + 1) :=
    (integerUnitsPrincipalQuotMk B (n + 1)).comp e.toMonoidHom
  have hsurjective : Function.Surjective phi := by
    intro q
    obtain ⟨a, rfl⟩ :=
      integerUnitsPrincipalQuotMk_surjective B (n + 1) q
    refine ⟨e.symm a, ?_⟩
    change integerUnitsPrincipalQuotMk B (n + 1)
      (e (e.symm a)) = integerUnitsPrincipalQuotMk B (n + 1) a
    rw [e.apply_symm_apply]
  have hker : MonoidHom.ker phi =
      equalCharacteristicLubinTateHigherUnitSubgroup F n := by
    ext a
    change integerUnitsPrincipalQuotMk B (n + 1) (e a) = 1 ↔
      a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n
    rw [integerUnitsPrincipalQuotMk_eq_one_iff]
    exact
      (equalCharacteristicPowerSeriesUnitsEquivLaurentInteger_mem_iff
        F.residueField (n + 1) a).trans
        (mem_equalCharacteristicLubinTateHigherUnitSubgroup F n a).symm
  exact
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective phi hsurjective)

theorem uniformizerPrincipalQuotientFinite
    (F : LocalField.{u, v} K) (n : ℕ) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField F.residueField⸨X⸩ :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    Finite
      (F.residueField⸨X⸩ˣ ⧸
        LocalFieldTheory.uniformizerPrincipalSubgroup F.residueField⸨X⸩
          (equalCharacteristicLaurentUniformizerUnit F)⁻¹ 1 (n + 1)) := by
  let B := F.residueField⸨X⸩
  let pi : Bˣ := (equalCharacteristicLaurentUniformizerUnit F)⁻¹
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : Finite
      (F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n) :=
    unitQuotientFinite F n
  let : Finite (IntegerUnitsPrincipalQuot B (n + 1)) :=
    Finite.of_equiv
      (F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n)
      (unitQuotientCard_powerSeriesQuotientEquivLaurentIntegerQuotient
        F n).toEquiv
  have hpi : valuationMap B (Additive.ofMul pi) = 1 := by
    simpa [B, pi] using
      equalCharacteristicLaurentUniformizerUnit_inv_valuationMap F
  exact Finite.of_equiv (IntegerUnitsPrincipalQuot B (n + 1))
    (LocalFieldTheory.uniformizerPrincipalQuotientEquivIntegerUnitsPrincipalQuotient
      B pi hpi (n + 1)).symm.toEquiv

/-- The standard subgroup generated by the normalized Laurent uniformizer
and `U^(n+1)` has quotient cardinality `(q - 1) q^n`. -/
theorem equalCharacteristicLubinTateUniformizerPrincipalQuotient_natCard
    (F : LocalField.{u, v} K) (n : ℕ) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField F.residueField⸨X⸩ :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : Finite
        (F.residueField⸨X⸩ˣ ⧸
          LocalFieldTheory.uniformizerPrincipalSubgroup F.residueField⸨X⸩
            (equalCharacteristicLaurentUniformizerUnit F)⁻¹ 1 (n + 1)) :=
      uniformizerPrincipalQuotientFinite F n
    Nat.card
        (F.residueField⸨X⸩ˣ ⧸
          LocalFieldTheory.uniformizerPrincipalSubgroup F.residueField⸨X⸩
            (equalCharacteristicLaurentUniformizerUnit F)⁻¹ 1 (n + 1)) =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  let B := F.residueField⸨X⸩
  let pi : Bˣ := (equalCharacteristicLaurentUniformizerUnit F)⁻¹
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : Finite
      (Bˣ ⧸
        LocalFieldTheory.uniformizerPrincipalSubgroup B pi 1 (n + 1)) := by
    simpa [B, pi] using uniformizerPrincipalQuotientFinite F n
  let : Finite
      (F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n) :=
    unitQuotientFinite F n
  let : Finite (IntegerUnitsPrincipalQuot B (n + 1)) :=
    Finite.of_equiv
      (F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n)
      (unitQuotientCard_powerSeriesQuotientEquivLaurentIntegerQuotient
        F n).toEquiv
  have hpi : valuationMap B (Additive.ofMul pi) = 1 := by
    simpa [B, pi] using
      equalCharacteristicLaurentUniformizerUnit_inv_valuationMap F
  calc
    Nat.card
        (Bˣ ⧸ LocalFieldTheory.uniformizerPrincipalSubgroup B pi 1 (n + 1)) =
        Nat.card (IntegerUnitsPrincipalQuot B (n + 1)) :=
      Nat.card_congr
        (LocalFieldTheory.uniformizerPrincipalQuotientEquivIntegerUnitsPrincipalQuotient
          B pi hpi (n + 1)).toEquiv
    _ = Nat.card
        (F.residueField⟦X⟧ˣ ⧸
          equalCharacteristicLubinTateHigherUnitSubgroup F n) :=
      Nat.card_congr
        (unitQuotientCard_powerSeriesQuotientEquivLaurentIntegerQuotient
          F n).symm.toEquiv
    _ = (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n :=
      equalCharacteristicLubinTateUnitQuotient_natCard F n

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.All
section


















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















set_option autoImplicit false

/-!
# Reusable Lubin--Tate norm calculations in equal characteristic

Public aggregate for higher-unit norms, containment of the standard subgroup
in the finite-level norm subgroup, and the corresponding finite quotient
calculation.  The exact norm-subgroup equality, which uses finite local
reciprocity, is exported by
`LocalClassFieldTheory.LubinTateApplication`.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.NormSubgroup
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Lubin--Tate application: the exact norm subgroup

The reusable Lubin--Tate layer proves containment of the standard subgroup and
computes its quotient.  Finite local reciprocity computes the norm-subgroup
index here, in the application layer, so the containment becomes an equality.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

namespace LubinTate
namespace EqualCharacteristic

open LocalClassFieldTheory

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable {K : Type} [Field K]

/-- The explicit norm-subgroup formula, with repository level `n` representing the canonical
level `n+1`: the norm subgroup is exactly `(T⁻¹) × U^(n+1)`. -/
theorem equalCharacteristicLubinTateNormSubgroup_eq_uniformizerPrincipalSubgroup
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    equalCharacteristicLubinTateNormSubgroup F n =
      LocalFieldTheory.uniformizerPrincipalSubgroup F.residueField⸨X⸩
        (equalCharacteristicLaurentUniformizerUnit F)⁻¹ 1 (n + 1) := by
  let B := F.residueField⸨X⸩
  let pi : Bˣ := (equalCharacteristicLaurentUniformizerUnit F)⁻¹
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let H := LocalFieldTheory.uniformizerPrincipalSubgroup B pi 1 (n + 1)
  let N := equalCharacteristicLubinTateNormSubgroup F n
  let d := (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n
  have hindexH : H.index = d := by
    rw [Subgroup.index_eq_card]
    simpa [B, H, pi, d] using
      (equalCharacteristicLubinTateUniformizerPrincipalQuotient_natCard F n)
  have hindexN : N.index = d := by
    simpa [N, d] using
      (equalCharacteristicLubinTateNormSubgroup_index F n)
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  let _ : H.FiniteIndex := ⟨by
    rw [hindexH]
    exact Nat.ne_of_gt hdpos⟩
  have hHN : H ≤ N := by
    exact
      equalCharacteristicLubinTate_uniformizerPrincipalSubgroup_le_normSubgroup
        F n
  apply Eq.symm
  apply le_antisymm hHN
  by_contra hNH
  have hne : H ≠ N := by
    intro heq
    apply hNH
    rw [heq]
  have hstrict : H < N := lt_of_le_of_ne hHN hne
  have hi := Subgroup.index_strictAnti hstrict
  rw [hindexH, hindexN] at hi
  exact Nat.lt_irrefl _ hi

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.LevelFieldTower
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Towers of equal-characteristic Lubin--Tate level fields

The primitive roots used to define the finite levels are chosen independently
inside one separable closure.  This file proves that the resulting standard
level fields nevertheless form an increasing tower.
-/

noncomputable section

open scoped LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The `(n - m)`-fold Lubin--Tate predecessor of a primitive level-`n + 1`
point is a root of the primitive level-`m + 1` polynomial. -/
theorem equalCharacteristicLubinTatePrimitivePredecessor_isRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {m n : ℕ} (hmn : m ≤ n) :
    let y :=
      equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicSeparableUniformizer F) (n - m)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
    ((equalCharacteristicLubinTatePrimitivePolynomial F m).map
      (equalCharacteristicSeparableBaseHom F)).IsRoot y := by
  let y :=
    equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicSeparableUniformizer F) (n - m)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
  have hyEquation :
      equalCharacteristicLubinTateAmbientPiIterate F
          (equalCharacteristicSeparableUniformizer F) m y ^
            (Nat.card F.residueField - 1) +
        equalCharacteristicSeparableUniformizer F = 0 := by
    rw [show
      equalCharacteristicLubinTateAmbientPiIterate F
          (equalCharacteristicSeparableUniformizer F) m y =
        equalCharacteristicLubinTateAmbientPiIterate F
          (equalCharacteristicSeparableUniformizer F) n
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) by
      simp only [y]
      rw [← equalCharacteristicLubinTateAmbientPiIterate_add,
        Nat.add_sub_of_le hmn]]
    exact chosenEqualCharacteristicLubinTatePrimitiveRoot_equation F n
  change Polynomial.eval y
      ((equalCharacteristicLubinTatePrimitivePolynomial F m).map
        (equalCharacteristicSeparableBaseHom F)) = 0
  rw [Polynomial.eval_map,
    equalCharacteristicLubinTatePrimitivePolynomial_eval₂]
  exact hyEquation

/-- The independently chosen equal-characteristic Lubin--Tate level fields
form an increasing tower inside the fixed separable closure. -/
theorem equalCharacteristicLubinTateLevelField_mono
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {m n : ℕ} (hmn : m ≤ n) :
    equalCharacteristicLubinTateLevelField F m ≤
      equalCharacteristicLubinTateLevelField F n := by
  let B := F.residueField⸨X⸩
  let S := SeparableClosure B
  let E := equalCharacteristicLubinTateLevelField F n
  let p := equalCharacteristicLubinTatePrimitivePolynomial F m
  let y : S :=
    equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicSeparableUniformizer F) (n - m)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
  have hy_mem : y ∈ E := by
    exact
      chosenEqualCharacteristicLubinTatePrimitiveRoot_piIterate_mem_levelField
        F n (n - m)
  let yE : E := ⟨y, hy_mem⟩
  have hyp : (p.map (algebraMap B E)).IsRoot yE := by
    have hroot :=
      equalCharacteristicLubinTatePrimitivePredecessor_isRoot F hmn
    change Polynomial.eval y
        ((equalCharacteristicLubinTatePrimitivePolynomial F m).map
          (equalCharacteristicSeparableBaseHom F)) = 0 at hroot
    change Polynomial.eval yE (p.map (algebraMap B E)) = 0
    apply E.val.injective
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂]
    have hcomp :
        E.val.toRingHom.comp (algebraMap B E) = algebraMap B S := by
      ext x
      rfl
    rw [hcomp]
    simpa [yE, p, Polynomial.eval₂_eq_eval_map,
      equalCharacteristicSeparableBaseHom_eq_algebraMap] using hroot
  have hp_minpoly : p = minpoly B yE := by
    apply minpoly.eq_of_irreducible_of_monic
      (equalCharacteristicLubinTatePrimitivePolynomial_irreducible F m)
      _ (equalCharacteristicLubinTatePrimitivePolynomial_monic F m)
    simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hyp
  let : FiniteDimensional B E :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let : IsGalois B E :=
    equalCharacteristicLubinTateLevelField_isGalois F n
  have hp_split_E : (p.map (algebraMap B E)).Splits := by
    rw [hp_minpoly]
    exact IsGalois.splits B yE
  have hp_split_S : (p.map (algebraMap B S)).Splits := by
    have h := hp_split_E.map E.val.toRingHom
    simpa [Polynomial.map_map] using h
  have hchosen_mem :
      chosenEqualCharacteristicLubinTatePrimitiveRoot F m ∈ E := by
    apply
      (IntermediateField.splits_iff_mem
        (F := E) hp_split_S).1 hp_split_E
    rw [Polynomial.mem_rootSet']
    constructor
    · exact
        ((equalCharacteristicLubinTatePrimitivePolynomial_monic F m).map
          (algebraMap B S)).ne_zero
    · simpa [Polynomial.aeval_def, p,
        equalCharacteristicSeparableBaseHom_eq_algebraMap] using
        chosenEqualCharacteristicLubinTatePrimitiveRoot_isRoot F m
  change IntermediateField.adjoin B
      {chosenEqualCharacteristicLubinTatePrimitiveRoot F m} ≤ E
  rw [IntermediateField.adjoin_le_iff]
  simpa using hchosen_mem

end EqualCharacteristic
end LubinTate

end

end
