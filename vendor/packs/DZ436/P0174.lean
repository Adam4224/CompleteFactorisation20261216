-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0169
public import DZ436.P0170
public import DZ436.P0165
public import DZ436.P0055
public import DZ436.P0161
public import DZ436.P0164
public import DZ436.P0163
public import DZ436.P0160
public import DZ436.P0154
public import DZ436.P0156
public import DZ436.P0158
public import DZ436.P0148
public import DZ436.P0127
public import DZ436.P0143
public import DZ436.P0097
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import DZ436.P0107
public import DZ436.P0108
public import DZ436.P0088
public import DZ436.P0102
public import DZ436.P0123
public import DZ436.P0114
public import DZ436.P0094

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Ramification.Core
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
# Herbrand function and upper ramification groups of Lubin--Tate levels

The lower-group calculation is integrated here to compute the actual Herbrand
function and the resulting upper ramification groups of the chosen
equal-characteristic Lubin--Tate level.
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

attribute [local instance]
  equalCharacteristicLubinTateLevelField_finiteDimensional_forLowerGroups
  equalCharacteristicLubinTateLevelField_isGalois_forLowerGroups

 theorem
    equalCharacteristicLubinTateUnitParameterToGal_mem_lowerRamificationGroup_zero
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterToGal F n a ∈
      equalCharacteristicLubinTateRealLowerRamificationGroup F n 0 := by
  have hqpos :
      0 < Nat.card F.residueField :=
    Nat.zero_lt_one.trans
      (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have hpow :
      1 ≤
        Nat.card F.residueField ^
          (equalCharacteristicLubinTateUnitParameterSeries F n a - 1).order.toNat :=
    Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ (Nat.ne_of_gt hqpos))
  have hm :
      equalCharacteristicLubinTateUnitParameterToGal F n a ∈
        equalCharacteristicLubinTateRealLowerRamificationGroup F n
          ((0 : ℕ) : ℝ) :=
    (mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_parameterPower
      F n 0 a).mpr (Or.inr (by exact_mod_cast hpow))
  simpa only [Nat.cast_zero] using hm

 noncomputable def
    equalCharacteristicLubinTateUnitParameterEquivLowerRamificationGroupZero
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateUnitParameter F n ≃
      equalCharacteristicLubinTateRealLowerRamificationGroup F n 0 where
  toFun a :=
    ⟨equalCharacteristicLubinTateUnitParameterToGal F n a,
      equalCharacteristicLubinTateUnitParameterToGal_mem_lowerRamificationGroup_zero
        F n a⟩
  invFun sigma :=
    (equalCharacteristicLubinTateUnitParameterEquivGal F n).symm sigma.1
  left_inv a :=
    (equalCharacteristicLubinTateUnitParameterEquivGal F n).symm_apply_apply a
  right_inv sigma := by
    apply Subtype.ext
    exact
      (equalCharacteristicLubinTateUnitParameterEquivGal F n).apply_symm_apply
        sigma.1

private theorem equalCharacteristicLubinTateRealLowerRamificationGroup_zero_natCard
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    Nat.card (equalCharacteristicLubinTateRealLowerRamificationGroup F n 0) =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  calc
    Nat.card (equalCharacteristicLubinTateRealLowerRamificationGroup F n 0) =
        Nat.card (equalCharacteristicLubinTateUnitParameter F n) :=
      (Nat.card_congr
        (equalCharacteristicLubinTateUnitParameterEquivLowerRamificationGroupZero
          F n)).symm
    _ = (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n :=
      equalCharacteristicLubinTateUnitParameter_natCard F n

 noncomputable def
    equalCharacteristicLubinTateLowerRamificationFiltration
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration
      Gal((equalCharacteristicLubinTateLevelField F n) /
        LaurentSeries F.residueField) :=
  lowerRamificationFiltrationOfUniqueExtension
    (base := (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF)
    (target := (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF)
    (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
      F n)

private theorem equalCharacteristicLubinTateHerbrandSlope_eq_of_pow_interval
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k i : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (hlow : Nat.card F.residueField ^ (k - 1) ≤ i + 1)
    (hhigh : i + 1 < Nat.card F.residueField ^ k) :
    RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandSlope
        (equalCharacteristicLubinTateLowerRamificationFiltration F n) i =
      (Nat.card F.residueField ^ (n + 1 - k) : ℕ) /
        ((Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n : ℕ) := by
  rw [
    RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandSlope]
  change
    (Nat.card
        (equalCharacteristicLubinTateRealLowerRamificationGroup F n
          ((i + 1 : ℕ) : ℝ)) : ℝ) /
        Nat.card
          (equalCharacteristicLubinTateRealLowerRamificationGroup F n
            ((0 : ℕ) : ℝ)) =
      _
  rw [
    equalCharacteristicLubinTateRealLowerRamificationGroup_natCard_of_pow_interval
      F n k (i + 1) hk hkn hlow hhigh,
    show
      Nat.card
          (equalCharacteristicLubinTateRealLowerRamificationGroup F n
            ((0 : ℕ) : ℝ)) =
        (Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n by
      simpa only [Nat.cast_zero] using
        equalCharacteristicLubinTateRealLowerRamificationGroup_zero_natCard
          F n]

private theorem equalCharacteristicLubinTateHerbrandValueNat_pow_sub_one
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hkn : k ≤ n + 1) :
    RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandValueNat
        (equalCharacteristicLubinTateLowerRamificationFiltration F n)
        (Nat.card F.residueField ^ k - 1) =
      (k : ℝ) := by
  let q := Nat.card F.residueField
  let filtration :=
    equalCharacteristicLubinTateLowerRamificationFiltration F n
  have hqone : 1 < q :=
    (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have hqpos : 0 < q := Nat.zero_lt_one.trans hqone
  revert hkn
  induction k with
  | zero =>
      intro _
      simp
  | succ k ih =>
      intro hsucc
      have hkn : k ≤ n := by omega
      have ihval := ih (by omega : k ≤ n + 1)
      let a := q ^ k - 1
      let b := q ^ (k + 1) - q ^ k
      have hqpowpos : 1 ≤ q ^ k :=
        Nat.one_le_iff_ne_zero.mpr
          (pow_ne_zero _ (Nat.ne_of_gt hqpos))
      have hqpowle : q ^ k ≤ q ^ (k + 1) :=
        Nat.pow_le_pow_right hqpos (Nat.le_succ k)
      have hdecomp : q ^ (k + 1) - 1 = a + b := by
        dsimp [a, b]
        omega
      have hslope :
          ∀ x ∈ Finset.range b,
            RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandSlope
                filtration (a + x) =
              (q ^ (n + 1 - (k + 1)) : ℕ) /
                ((q - 1) * q ^ n : ℕ) := by
        intro x hx
        apply
          equalCharacteristicLubinTateHerbrandSlope_eq_of_pow_interval
            F n (k + 1) (a + x) (by omega) hsucc
        · change q ^ k ≤ a + x + 1
          dsimp [a]
          omega
        · change a + x + 1 < q ^ (k + 1)
          have hxlt : x < b := Finset.mem_range.mp hx
          dsimp [a, b] at *
          omega
      have hb : b = (q - 1) * q ^ k := by
        dsimp [b]
        calc
          q ^ (k + 1) - q ^ k = q * q ^ k - q ^ k := by
            rw [pow_succ, Nat.mul_comm]
          _ = (q - 1) * q ^ k := by
            rw [Nat.mul_sub_right_distrib]
            simp
      have hexponent : n + 1 - (k + 1) = n - k := by omega
      have hpowSplit : q ^ n = q ^ k * q ^ (n - k) := by
        rw [← pow_add]
        congr
        omega
      have hproduct :
          b * q ^ (n + 1 - (k + 1)) = (q - 1) * q ^ n := by
        rw [hb, hexponent, hpowSplit]
        simp [Nat.mul_assoc]
      have hdenpos : 0 < (q - 1) * q ^ n :=
        Nat.mul_pos (Nat.sub_pos_of_lt hqone) (Nat.pow_pos hqpos)
      have htail :
          (∑ x ∈ Finset.range b,
              RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandSlope
                filtration (a + x)) = 1 := by
        calc
          _ = ∑ _x ∈ Finset.range b,
                ((q ^ (n + 1 - (k + 1)) : ℕ) /
                  ((q - 1) * q ^ n : ℕ) : ℝ) := by
              apply Finset.sum_congr rfl
              intro x hx
              exact hslope x hx
          _ = (b : ℝ) *
                ((q ^ (n + 1 - (k + 1)) : ℕ) /
                  ((q - 1) * q ^ n : ℕ) : ℝ) := by
              simp
          _ = 1 := by
              rw [← mul_div_assoc, ← Nat.cast_mul, hproduct, div_self]
              exact_mod_cast (Nat.ne_of_gt hdenpos)
      change
        (∑ i ∈ Finset.range (q ^ (k + 1) - 1),
          RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandSlope
            filtration i) = ((k + 1 : ℕ) : ℝ)
      rw [hdecomp, Finset.sum_range_add]
      change
        RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandValueNat
            filtration a +
          (∑ x ∈ Finset.range b,
            RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandSlope
              filtration (a + x)) =
          ((k + 1 : ℕ) : ℝ)
      rw [show a = q ^ k - 1 by rfl, ihval, htail]
      norm_num

/-- The Herbrand function of the chosen equal-characteristic Lubin--Tate
level and its chosen complete discrete valuation. -/
noncomputable def equalCharacteristicLubinTateHerbrandFunction
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (s : ℝ) : ℝ :=
  herbrandFunctionOfUniqueExtension
    (base := (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF)
    (target := (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF)
    (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
      F n)
    s

/-- The lower endpoints `q^k - 1` map to the integral upper endpoints `k`.
This also includes the harmless endpoint `k = 0`. -/
theorem equalCharacteristicLubinTateHerbrandFunction_pow_sub_one
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hkn : k ≤ n + 1) :
    equalCharacteristicLubinTateHerbrandFunction F n
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) =
      (k : ℝ) := by
  change
    RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction
        (equalCharacteristicLubinTateLowerRamificationFiltration F n)
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) =
      (k : ℝ)
  rw [
    RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_nat]
  exact
    equalCharacteristicLubinTateHerbrandValueNat_pow_sub_one
      F n k hkn

/-- The actual real upper ramification group of the chosen
equal-characteristic Lubin--Tate level valuation. -/
noncomputable def equalCharacteristicLubinTateRealUpperRamificationGroup
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (s : ℝ) :
    Subgroup Gal((equalCharacteristicLubinTateLevelField F n) /
      LaurentSeries F.residueField) :=
  upperRamificationGroupOfUniqueExtension
    (base := (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF)
    (target := (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF)
    (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
      F n)
    s

/-- At an integral upper index `k ≤ n + 1`, the actual upper group is the
actual lower group at `q^k - 1`. -/
theorem
    equalCharacteristicLubinTateRealUpperRamificationGroup_nat_eq_lower_pow_sub_one
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hkn : k ≤ n + 1) :
    equalCharacteristicLubinTateRealUpperRamificationGroup F n (k : ℝ) =
      equalCharacteristicLubinTateRealLowerRamificationGroup F n
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) := by
  let : FiniteDimensional (LaurentSeries F.residueField)
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  change
    upperRamificationGroupOfUniqueExtension
        (base := (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF)
        (target := (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF)
        (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          F n)
        (k : ℝ) =
      lowerRamificationGroup
        (base := (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF)
        (target := (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF)
        (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          F n)
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)
  rw [← equalCharacteristicLubinTateHerbrandFunction_pow_sub_one F n k hkn]
  exact
    upperRamificationGroupOfUniqueExtension_herbrandFunction
      (base := (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF)
      (target := (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF)
      (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
        F n)
      ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)

/-- For `1 ≤ k ≤ n + 1`, the integral upper group has order
`q^(n + 1 - k)`. -/
theorem equalCharacteristicLubinTateRealUpperRamificationGroup_natCard
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    Nat.card
        (equalCharacteristicLubinTateRealUpperRamificationGroup
          F n (k : ℝ)) =
      Nat.card F.residueField ^ (n + 1 - k) := by
  rw [
    equalCharacteristicLubinTateRealUpperRamificationGroup_nat_eq_lower_pow_sub_one
      F n k hkn,
    equalCharacteristicLubinTateRealLowerRamificationGroup_natCard_pow_sub_one
      F n k hk hkn]

/-- Parameter membership in the integral upper group is equivalent to
vanishing of the first `k` visible coefficients. -/
theorem
    mem_equalCharacteristicLubinTateRealUpperRamificationGroup_nat_iff_coeff_zero
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hkn : k ≤ n + 1)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterToGal F n a ∈
        equalCharacteristicLubinTateRealUpperRamificationGroup
          F n (k : ℝ) ↔
      ∀ j < k,
        PowerSeries.coeff j
            (equalCharacteristicLubinTateUnitParameterSeries F n a - 1) = 0 := by
  rw [
    equalCharacteristicLubinTateRealUpperRamificationGroup_nat_eq_lower_pow_sub_one
      F n k hkn,
    mem_equalCharacteristicLubinTateRealLowerRamificationGroup_pow_sub_one_iff_coeff_zero]


end ChosenRamificationTarget

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Ramification.All
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.RealIndexSteps
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Real-index steps for equal-characteristic Lubin--Tate levels

This file packages the ceiling behavior of the chosen real lower filtration
and the integral values of its inverse Herbrand function.  Together they show
that, on the positive range covered by an explicit finite Lubin--Tate level,
the real upper filtration is constant on the natural-ceiling steps.
-/

noncomputable section

open scoped LaurentSeries

namespace LubinTate

open LubinTate.EqualCharacteristic
open LocalFieldTheory.DiscreteValuationField
open RamificationTheory.HilbertRamification.Higher

universe v

variable {K₀ : Type} [Field K₀]

/-- Finite-dimensionality for explicit levels while forming the real-index
Herbrand functions in this module. -/
noncomputable local instance
    equalCharacteristicLubinTateLevelField_finiteDimensional_forRealIndexSteps
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
  equalCharacteristicLubinTateLevelField_finiteDimensional F n

/-- Galoisness for explicit levels while forming the real-index Herbrand
functions in this module. -/
noncomputable local instance
    equalCharacteristicLubinTateLevelField_isGalois_forRealIndexSteps
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    IsGalois F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
  equalCharacteristicLubinTateLevelField_isGalois F n

/-- At a nonnegative real lower index, the chosen equal-characteristic
Lubin--Tate lower group is the group at the natural-number ceiling. -/
theorem
    equalCharacteristicLubinTateRealLowerRamificationGroup_eq_natCeil
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    equalCharacteristicLubinTateRealLowerRamificationGroup F n s =
      equalCharacteristicLubinTateRealLowerRamificationGroup
        F n (⌈s⌉₊ : ℝ) := by
  have hexponent :
      realRamificationExponent s =
        realRamificationExponent (⌈s⌉₊ : ℝ) := by
    rw [realRamificationExponent_nat]
    unfold realRamificationExponent
    rw [Int.ceil_toNat, Nat.ceil_add_one hs]
  have hideal :
      realRamificationIdeal
          (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF s =
        realRamificationIdeal
          (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF
          (⌈s⌉₊ : ℝ) := by
    unfold realRamificationIdeal
    rw [hexponent]
  unfold equalCharacteristicLubinTateRealLowerRamificationGroup
  ext sigma
  change
    (∀ a, _ ∈
      realRamificationIdeal
        (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF s) ↔
      ∀ a, _ ∈
        realRamificationIdeal
          (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF
          (⌈s⌉₊ : ℝ)
  rw [hideal]

/-- The inverse Herbrand function attached to the chosen complete-DVF
structure on an equal-characteristic Lubin--Tate level. -/
noncomputable def equalCharacteristicLubinTateInverseHerbrandFunction
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (t : ℝ) : ℝ :=
  inverseHerbrandFunctionOfUniqueExtension
    (base := (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF)
    (target := (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF)
    (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
      F n)
    t

/-- At every integral upper endpoint visible at level `n + 1`, the chosen
inverse Herbrand function returns the lower endpoint `q^k - 1`. -/
theorem
    equalCharacteristicLubinTateInverseHerbrandFunction_nat_eq_pow_sub_one
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hkn : k ≤ n + 1) :
    equalCharacteristicLubinTateInverseHerbrandFunction F n (k : ℝ) =
      ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) := by
  change
    inverseHerbrandFunctionOfUniqueExtension
        (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          F n)
        (k : ℝ) =
      ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)
  rw [← equalCharacteristicLubinTateHerbrandFunction_pow_sub_one F n k hkn]
  exact
    inverseHerbrandFunctionOfUniqueExtension_eta
      (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
        F n)
      ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)

/-- On a lower-numbering power interval, the chosen lower group is the group
at the right endpoint `q^k - 1`. -/
theorem
    equalCharacteristicLubinTateRealLowerRamificationGroup_nat_eq_pow_sub_one_of_pow_interval
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k r : ℕ) (hk : 1 ≤ k)
    (hlow : Nat.card F.residueField ^ (k - 1) ≤ r)
    (hhigh : r < Nat.card F.residueField ^ k) :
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

/-- On the positive range visible at level `n + 1`, the chosen real upper
filtration is the natural-ceiling step extension of its integral values. -/
theorem
    equalCharacteristicLubinTateRealUpperRamificationGroup_eq_natCeil
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (t : ℝ)
    (hk : 1 ≤ ⌈t⌉₊) (hkn : ⌈t⌉₊ ≤ n + 1) :
    equalCharacteristicLubinTateRealUpperRamificationGroup F n t =
      equalCharacteristicLubinTateRealUpperRamificationGroup
        F n (⌈t⌉₊ : ℝ) := by
  let k : ℕ := ⌈t⌉₊
  let q : ℕ := Nat.card F.residueField
  let ψ : ℝ → ℝ :=
    equalCharacteristicLubinTateInverseHerbrandFunction F n
  have hk' : 1 ≤ k := by
    simpa only [k] using hk
  have hkn' : k ≤ n + 1 := by
    simpa only [k] using hkn
  have ht_interval : ((k - 1 : ℕ) : ℝ) < t ∧ t ≤ (k : ℝ) := by
    apply (Nat.ceil_eq_iff (by omega : k ≠ 0)).mp
    rfl
  have hψ_strict : StrictMono ψ := by
    dsimp only [ψ, equalCharacteristicLubinTateInverseHerbrandFunction]
    exact
      inverseHerbrandFunctionOfUniqueExtension_strictMono
        (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          F n)
  have hψ_endpoint :
      ∀ j : ℕ, j ≤ n + 1 →
        ψ (j : ℝ) = ((q ^ j - 1 : ℕ) : ℝ) := by
    intro j hj
    simpa only [ψ, q] using
      equalCharacteristicLubinTateInverseHerbrandFunction_nat_eq_pow_sub_one
        F n j hj
  have hψ_zero : ψ 0 = 0 := by
    simpa using hψ_endpoint 0 (by omega)
  have hψ_nonneg : 0 ≤ ψ t := by
    calc
      0 = ψ 0 := hψ_zero.symm
      _ ≤ ψ t := hψ_strict.monotone (by
        exact (Nat.one_le_ceil_iff.mp hk).le)
  have hψ_lower :
      (((q ^ (k - 1) - 1 : ℕ) : ℝ)) < ψ t := by
    calc
      (((q ^ (k - 1) - 1 : ℕ) : ℝ)) =
          ψ ((k - 1 : ℕ) : ℝ) :=
        (hψ_endpoint (k - 1) (by omega)).symm
      _ < ψ t := hψ_strict ht_interval.1
  have hψ_upper :
      ψ t ≤ ((q ^ k - 1 : ℕ) : ℝ) := by
    calc
      ψ t ≤ ψ (k : ℝ) := hψ_strict.monotone ht_interval.2
      _ = ((q ^ k - 1 : ℕ) : ℝ) := hψ_endpoint k hkn'
  have hqone : 1 < q := by
    simpa only [q] using
      (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have hqpos : 0 < q := Nat.zero_lt_one.trans hqone
  have hqpow_previous : 1 ≤ q ^ (k - 1) := by
    exact
      Nat.one_le_iff_ne_zero.mpr
        (pow_ne_zero _ (Nat.ne_of_gt hqpos))
  have hqpow_current : 1 ≤ q ^ k := by
    exact
      Nat.one_le_iff_ne_zero.mpr
        (pow_ne_zero _ (Nat.ne_of_gt hqpos))
  have hlow : q ^ (k - 1) ≤ ⌈ψ t⌉₊ := by
    rw [← Nat.sub_add_cancel hqpow_previous]
    exact Nat.add_one_le_ceil_iff.mpr hψ_lower
  have hceil_upper : ⌈ψ t⌉₊ ≤ q ^ k - 1 :=
    Nat.ceil_le.mpr hψ_upper
  have hhigh : ⌈ψ t⌉₊ < q ^ k := by
    omega
  change
    equalCharacteristicLubinTateRealUpperRamificationGroup F n t =
      equalCharacteristicLubinTateRealUpperRamificationGroup F n (k : ℝ)
  rw [
    equalCharacteristicLubinTateRealUpperRamificationGroup_nat_eq_lower_pow_sub_one
      F n k hkn']
  change
    equalCharacteristicLubinTateRealLowerRamificationGroup F n (ψ t) =
      equalCharacteristicLubinTateRealLowerRamificationGroup F n
        ((q ^ k - 1 : ℕ) : ℝ)
  calc
    equalCharacteristicLubinTateRealLowerRamificationGroup F n (ψ t) =
        equalCharacteristicLubinTateRealLowerRamificationGroup
          F n (⌈ψ t⌉₊ : ℝ) :=
      equalCharacteristicLubinTateRealLowerRamificationGroup_eq_natCeil
        F n (ψ t) hψ_nonneg
    _ =
        equalCharacteristicLubinTateRealLowerRamificationGroup F n
          ((q ^ k - 1 : ℕ) : ℝ) :=
      equalCharacteristicLubinTateRealLowerRamificationGroup_nat_eq_pow_sub_one_of_pow_interval
        F n k ⌈ψ t⌉₊ hk' hlow hhigh

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.UnitQuotientGalois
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
# Equal-characteristic Lubin--Tate unit quotients and Galois groups

This file constructs the finite-level Galois action of a power-series unit
with the local-Artin orientation: `a` sends the chosen primitive generator
to `[a⁻¹]`.  Its kernel is the `(n + 1)`-st higher-unit subgroup, so the
action descends to a multiplicative equivalence from the finite unit
quotient to the Galois group.
-/

noncomputable section

open scoped LaurentSeries PowerSeries Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LubinTate.EqualCharacteristic

variable {K : Type u} [Field K]

/-- The finite-level root obtained from the Artin-oriented bracket `[a⁻¹]`. -/
noncomputable def equalCharacteristicLubinTateArtinUnitLevelRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateLevelField F n :=
  equalCharacteristicLubinTateLevelBracket F n (n + 1)
    ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
    (equalCharacteristicLubinTateLevelPowerBasis F n).gen

/-- The Artin-oriented unit root annihilates the generator's minimal
polynomial. -/
theorem equalCharacteristicLubinTateArtinUnitLevelRoot_aeval_minpoly
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    Polynomial.aeval
        (equalCharacteristicLubinTateArtinUnitLevelRoot F n a)
        (minpoly F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen) = 0 := by
  rw [equalCharacteristicLubinTateLevelPowerBasis_minpoly]
  let ι : equalCharacteristicLubinTateLevelField F n →ₐ[
      F.residueField⸨X⸩] SeparableClosure F.residueField⸨X⸩ :=
    (equalCharacteristicLubinTateLevelField F n).val
  apply ι.injective
  change ι (Polynomial.aeval
      (equalCharacteristicLubinTateArtinUnitLevelRoot F n a)
      (equalCharacteristicLubinTatePrimitivePolynomial F n)) = ι 0
  rw [← Polynomial.aeval_algHom_apply (f := ι), map_zero]
  rw [Polynomial.aeval_def,
    ← equalCharacteristicSeparableBaseHom_eq_algebraMap]
  change Polynomial.eval₂
      (equalCharacteristicSeparableBaseHom F)
      (equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n))
      (equalCharacteristicLubinTatePrimitivePolynomial F n) = 0
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    (equalCharacteristicLubinTatePrimitivePolynomial_isRoot_bracket
      F n a⁻¹)

/-- The finite-level algebra endomorphism with Artin orientation. -/
noncomputable def equalCharacteristicLubinTateArtinUnitAlgHom
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateLevelField F n →ₐ[F.residueField⸨X⸩]
      equalCharacteristicLubinTateLevelField F n :=
  (equalCharacteristicLubinTateLevelPowerBasis F n).lift
    (equalCharacteristicLubinTateArtinUnitLevelRoot F n a)
    (equalCharacteristicLubinTateArtinUnitLevelRoot_aeval_minpoly F n a)

@[simp]
theorem equalCharacteristicLubinTateArtinUnitAlgHom_apply_gen
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateArtinUnitAlgHom F n a
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
      equalCharacteristicLubinTateArtinUnitLevelRoot F n a :=
  (equalCharacteristicLubinTateLevelPowerBasis F n).lift_gen _ _

/-- The finite-level Galois automorphism whose generator action is
`[a⁻¹]`. -/
noncomputable def equalCharacteristicLubinTateArtinUnitAlgEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateLevelField F n ≃ₐ[F.residueField⸨X⸩]
      equalCharacteristicLubinTateLevelField F n := by
  letI : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  exact AlgEquiv.ofBijective
    (equalCharacteristicLubinTateArtinUnitAlgHom F n a)
    (AlgHom.bijective (equalCharacteristicLubinTateArtinUnitAlgHom F n a))

@[simp]
theorem equalCharacteristicLubinTateArtinUnitAlgEquiv_apply_gen
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateArtinUnitAlgEquiv F n a
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
      equalCharacteristicLubinTateArtinUnitLevelRoot F n a := by
  rw [equalCharacteristicLubinTateArtinUnitAlgEquiv,
    AlgEquiv.ofBijective_apply,
    equalCharacteristicLubinTateArtinUnitAlgHom_apply_gen]

theorem equalCharacteristicLubinTateArtinUnitAlgEquiv_one
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateArtinUnitAlgEquiv F n 1 = 1 := by
  apply MulSemiringAction.toAlgHom_injective F.residueField⸨X⸩
    (equalCharacteristicLubinTateLevelField F n)
  apply (equalCharacteristicLubinTateLevelPowerBasis F n).algHom_ext
  simp only [MulSemiringAction.toAlgHom_apply, one_smul,
    AlgEquiv.smul_def]
  rw [equalCharacteristicLubinTateArtinUnitAlgEquiv_apply_gen]
  apply Subtype.ext
  change
    equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (((1 : F.residueField⟦X⟧ˣ)⁻¹ :
          F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
      chosenEqualCharacteristicLubinTatePrimitiveRoot F n
  simpa using
    (equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion F
      (equalCharacteristicSeparableCoefficientHom F)
      (equalCharacteristicSeparableUniformizer F) (n + 1)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n))

theorem equalCharacteristicLubinTateArtinUnitAlgEquiv_mul
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a b : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateArtinUnitAlgEquiv F n (a * b) =
      equalCharacteristicLubinTateArtinUnitAlgEquiv F n a *
        equalCharacteristicLubinTateArtinUnitAlgEquiv F n b := by
  apply MulSemiringAction.toAlgHom_injective F.residueField⸨X⸩
    (equalCharacteristicLubinTateLevelField F n)
  apply (equalCharacteristicLubinTateLevelPowerBasis F n).algHom_ext
  simp only [MulSemiringAction.toAlgHom_apply, mul_smul,
    AlgEquiv.smul_def]
  rw [equalCharacteristicLubinTateArtinUnitAlgEquiv_apply_gen,
    equalCharacteristicLubinTateArtinUnitAlgEquiv_apply_gen]
  unfold equalCharacteristicLubinTateArtinUnitLevelRoot
  have hmap :
      equalCharacteristicLubinTateArtinUnitAlgEquiv F n a
          (equalCharacteristicLubinTateLevelBracket F n (n + 1)
            ((b⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
            (equalCharacteristicLubinTateLevelPowerBasis F n).gen) =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          ((b⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
          (equalCharacteristicLubinTateArtinUnitAlgEquiv F n a
            (equalCharacteristicLubinTateLevelPowerBasis F n).gen) := by
    simpa only [AlgEquiv.toAlgHom_apply] using
      (equalCharacteristicLubinTateLevelBracket_map F n (n + 1)
        ((b⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
        (equalCharacteristicLubinTateArtinUnitAlgEquiv F n a).toAlgHom
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen)
  rw [hmap, equalCharacteristicLubinTateArtinUnitAlgEquiv_apply_gen]
  apply Subtype.ext
  change
    equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        ((((a * b)⁻¹ : F.residueField⟦X⟧ˣ)) :
          F.residueField⟦X⟧)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        ((b⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
        (equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1)
          ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n))
  rw [← equalCharacteristicLubinTateAmbientBracket_mul_apply_of_torsion
    F (equalCharacteristicSeparableCoefficientHom F)
    (equalCharacteristicSeparableUniformizer F) (n + 1)
    ((b⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
    ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
    (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n)]
  congr 2

/-- Power-series units acting on the finite Lubin--Tate level with Artin
orientation. -/
noncomputable def equalCharacteristicLubinTateArtinUnitToGal
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    F.residueField⟦X⟧ˣ →*
      Gal((equalCharacteristicLubinTateLevelField F n) /
        F.residueField⸨X⸩) where
  toFun := equalCharacteristicLubinTateArtinUnitAlgEquiv F n
  map_one' := equalCharacteristicLubinTateArtinUnitAlgEquiv_one F n
  map_mul' := equalCharacteristicLubinTateArtinUnitAlgEquiv_mul F n

@[simp]
theorem equalCharacteristicLubinTateArtinUnitToGal_apply_gen
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateArtinUnitToGal F n a
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
      equalCharacteristicLubinTateArtinUnitLevelRoot F n a :=
  equalCharacteristicLubinTateArtinUnitAlgEquiv_apply_gen F n a

/-- The kernel of the Artin-oriented explicit unit action is the level
higher-unit subgroup. -/
theorem equalCharacteristicLubinTateArtinUnitToGal_ker
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    MonoidHom.ker (equalCharacteristicLubinTateArtinUnitToGal F n) =
      equalCharacteristicLubinTateHigherUnitSubgroup F n := by
  ext a
  rw [MonoidHom.mem_ker]
  constructor
  · intro ha
    have hgen := congrArg
      (fun σ : Gal((equalCharacteristicLubinTateLevelField F n) /
          F.residueField⸨X⸩) =>
        σ (equalCharacteristicLubinTateLevelPowerBasis F n).gen) ha
    rw [equalCharacteristicLubinTateArtinUnitToGal_apply_gen] at hgen
    simp only [AlgEquiv.one_apply] at hgen
    have hgen' := congrArg Subtype.val hgen
    change
      equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1)
          ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
        chosenEqualCharacteristicLubinTatePrimitiveRoot F n at hgen'
    exact
      (equalCharacteristicLubinTateAmbientBracket_inv_primitiveRoot_eq_iff_mem_higherUnitSubgroup
        F n a).1 hgen'
  · intro ha
    apply MulSemiringAction.toAlgHom_injective F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n)
    apply (equalCharacteristicLubinTateLevelPowerBasis F n).algHom_ext
    simp only [MulSemiringAction.toAlgHom_apply, one_smul,
      AlgEquiv.smul_def]
    rw [equalCharacteristicLubinTateArtinUnitToGal_apply_gen]
    apply Subtype.ext
    exact
      (equalCharacteristicLubinTateAmbientBracket_inv_primitiveRoot_eq_iff_mem_higherUnitSubgroup
        F n a).2 ha

/-- A visible finite parameter is obtained from the Artin-oriented unit
action by inverting its represented power-series unit. -/
theorem equalCharacteristicLubinTateArtinUnitToGal_parameterUnit_inv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (p : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateArtinUnitToGal F n
        (equalCharacteristicLubinTateUnitParameterUnit F n p)⁻¹ =
      equalCharacteristicLubinTateUnitParameterAlgEquiv F n p := by
  apply MulSemiringAction.toAlgHom_injective F.residueField⸨X⸩
    (equalCharacteristicLubinTateLevelField F n)
  apply (equalCharacteristicLubinTateLevelPowerBasis F n).algHom_ext
  simp only [MulSemiringAction.toAlgHom_apply, AlgEquiv.smul_def]
  rw [equalCharacteristicLubinTateArtinUnitToGal_apply_gen,
    equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_gen]
  apply Subtype.ext
  simp only [equalCharacteristicLubinTateArtinUnitLevelRoot,
    equalCharacteristicLubinTateLevelBracket_coe,
    equalCharacteristicLubinTateUnitParameterLevelRoot_coe,
    equalCharacteristicLubinTateUnitParameterRoot, inv_inv,
    equalCharacteristicLubinTateUnitParameterUnit_val,
    equalCharacteristicLubinTateLevelPowerBasis_gen_coe]

/-- Every finite-level Galois automorphism is induced by an Artin-oriented
power-series unit. -/
theorem equalCharacteristicLubinTateArtinUnitToGal_surjective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Surjective
      (equalCharacteristicLubinTateArtinUnitToGal F n) := by
  intro σ
  obtain ⟨p, hp⟩ :=
    equalCharacteristicLubinTateLevelField_exists_unitParameter F n σ
  refine ⟨(equalCharacteristicLubinTateUnitParameterUnit F n p)⁻¹, ?_⟩
  exact (equalCharacteristicLubinTateArtinUnitToGal_parameterUnit_inv
    F n p).trans hp.symm

/-- The Artin-oriented explicit finite-level reciprocity equivalence from
the unit quotient. -/
noncomputable def equalCharacteristicLubinTateArtinUnitQuotientEquivGal
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n ≃*
      Gal((equalCharacteristicLubinTateLevelField F n) /
        F.residueField⸨X⸩) :=
  (QuotientGroup.quotientMulEquivOfEq
      (equalCharacteristicLubinTateArtinUnitToGal_ker F n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (equalCharacteristicLubinTateArtinUnitToGal F n)
      (equalCharacteristicLubinTateArtinUnitToGal_surjective F n))

@[simp]
theorem equalCharacteristicLubinTateArtinUnitQuotientEquivGal_mk
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateArtinUnitQuotientEquivGal F n
        (QuotientGroup.mk a) =
      equalCharacteristicLubinTateArtinUnitToGal F n a := by
  simp only [equalCharacteristicLubinTateArtinUnitQuotientEquivGal,
    MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- On a representative, the quotient-to-Galois equivalence is the inverse
orientation of the existing quotient action on the primitive torsion
point. -/
theorem
    equalCharacteristicLubinTateArtinUnitQuotientEquivGal_mk_apply_gen_coe
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    ((equalCharacteristicLubinTateArtinUnitQuotientEquivGal F n
          (QuotientGroup.mk a))
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen :
      SeparableClosure F.residueField⸨X⸩) =
      (equalCharacteristicLubinTateUnitQuotientAutomorphismEquiv F n
        (QuotientGroup.mk a⁻¹)
        (⟨chosenEqualCharacteristicLubinTatePrimitiveRoot F n,
          chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n⟩ :
          equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
            (equalCharacteristicSeparableUniformizer F) (n + 1))).1 := by
  rw [equalCharacteristicLubinTateArtinUnitQuotientEquivGal_mk,
    equalCharacteristicLubinTateArtinUnitToGal_apply_gen]
  rw [equalCharacteristicLubinTateUnitQuotientAutomorphismEquiv_mk_apply]
  rfl

/-- Kernel membership in pointwise form. -/
theorem equalCharacteristicLubinTateArtinUnitToGal_eq_one_iff
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateArtinUnitToGal F n a = 1 ↔
      a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n := by
  rw [← MonoidHom.mem_ker,
    equalCharacteristicLubinTateArtinUnitToGal_ker]

/-- The explicit congruence criterion for trivial finite-level action. -/
theorem equalCharacteristicLubinTateArtinUnitToGal_eq_one_iff_sub_one_mem
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateArtinUnitToGal F n a = 1 ↔
      (a : F.residueField⟦X⟧) - 1 ∈
        Ideal.span
          ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧) :=
  (equalCharacteristicLubinTateArtinUnitToGal_eq_one_iff F n a).trans
    (mem_equalCharacteristicLubinTateHigherUnitSubgroup F n a)

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.All
section


















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















set_option autoImplicit false

/-!
# Finite Lubin--Tate levels in equal characteristic

Public aggregate for division torsion, finite level fields, and their Galois
and norm structure.
-/

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.UpperRamification
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Herbrand functions and upper groups of standard Lubin--Tate levels

This file names the lower filtration, Herbrand function, inverse Herbrand
function, and genuine real upper ramification groups attached to the chosen
integral-closure valuation on a standard finite Lubin--Tate level.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open RamificationTheory.HilbertRamification.Higher

variable {K : Type u} [Field K]

noncomputable local instance
    standardLubinTateLevelField_finiteDimensional_forUpperRamification
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    FiniteDimensional K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_finiteDimensional hπ n

noncomputable local instance
    standardLubinTateLevelField_isGalois_forUpperRamification
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsGalois K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_isGalois hπ n

/-- The lower ramification filtration packaged for the Herbrand API. -/
noncomputable def standardLubinTateLowerRamificationFiltration
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration
      Gal((standardLubinTateLevelField hπ n) / K) :=
  lowerRamificationFiltrationOfUniqueExtension
    (base := F.toCompleteDVF.toDVF)
    (target := (standardLubinTateLevelCompleteDVF hπ n).toDVF)
    (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension hπ n)

/-- The Herbrand function of a standard finite Lubin--Tate level. -/
noncomputable def standardLubinTateHerbrandFunction
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (s : ℝ) : ℝ :=
  herbrandFunctionOfUniqueExtension
    (base := F.toCompleteDVF.toDVF)
    (target := (standardLubinTateLevelCompleteDVF hπ n).toDVF)
    (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension hπ n)
    s

/-- The inverse Herbrand function of a standard finite Lubin--Tate level. -/
noncomputable def standardLubinTateInverseHerbrandFunction
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (t : ℝ) : ℝ :=
  inverseHerbrandFunctionOfUniqueExtension
    (base := F.toCompleteDVF.toDVF)
    (target := (standardLubinTateLevelCompleteDVF hπ n).toDVF)
    (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension hπ n)
    t

/-- The genuine real upper ramification group of a standard finite
Lubin--Tate level. -/
noncomputable def standardLubinTateRealUpperRamificationGroup
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (t : ℝ) :
    Subgroup Gal((standardLubinTateLevelField hπ n) / K) :=
  upperRamificationGroupOfUniqueExtension
    (base := F.toCompleteDVF.toDVF)
    (target := (standardLubinTateLevelCompleteDVF hπ n).toDVF)
    (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension hπ n)
    t

/-- Evaluating the upper filtration at a Herbrand value recovers the
corresponding lower group. -/
theorem standardLubinTateRealUpperRamificationGroup_herbrandFunction
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (s : ℝ) :
    standardLubinTateRealUpperRamificationGroup hπ n
        (standardLubinTateHerbrandFunction hπ n s) =
      standardLubinTateRealLowerRamificationGroup hπ n s := by
  exact
    upperRamificationGroupOfUniqueExtension_herbrandFunction
      (base := F.toCompleteDVF.toDVF)
      (target := (standardLubinTateLevelCompleteDVF hπ n).toDVF)
      (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension hπ n)
      s

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.HerbrandFormula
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
# Herbrand formula for finite Lubin--Tate levels

The explicit lower ramification groups determine the slopes of the Herbrand
function.  Summing those slopes sends the lower breaks `q ^ k - 1` to the
integral upper breaks `k`.  Consequently the upper ramification group at `k`
is the Galois image of the `k`-th principal-unit subgroup and has order
`q ^ (n + 1 - k)`.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open RamificationTheory.DiscreteValuationField
open RamificationTheory.HilbertRamification.Higher

variable {K : Type u} [Field K]

noncomputable local instance
    standardLubinTateLevelField_finiteDimensional_forHerbrandFormula
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    FiniteDimensional K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_finiteDimensional hπ n

noncomputable local instance
    standardLubinTateLevelField_isGalois_forHerbrandFormula
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsGalois K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_isGalois hπ n

private theorem standardLubinTateUnitParameterSubgroup_zero_eq_top
    (F : LocalField.{u, v} K) (n : ℕ) :
    standardLubinTateUnitParameterSubgroup F n 0 = ⊤ := by
  apply top_unique
  intro a _ha
  rw [← standardLubinTateUnitParameterChosenRepresentative_spec F n a]
  exact
    (standardLubinTateUnitParameterClass_mem_subgroup_iff
      F n 0 (Nat.zero_le (n + 1))
      (standardLubinTateUnitParameterChosenRepresentative F n a)).2 (by
        simp)

private theorem standardLubinTateRealLowerRamificationGroup_zero_eq_top
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateRealLowerRamificationGroup hπ n 0 = ⊤ := by
  ext σ
  obtain ⟨a, rfl⟩ :=
    standardLubinTateUnitParameterToGal_surjective F hπ n σ
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num]
  rw [mem_standardLubinTateRealLowerRamificationGroup_nat_iff_primitivePoint]
  have hmem : a ∈ standardLubinTateUnitParameterSubgroup F n 0 := by
    rw [standardLubinTateUnitParameterSubgroup_zero_eq_top]
    exact Subgroup.mem_top a
  have hge :=
    (standardLubinTateUnitParameterToGal_displacement_addVal_ge_iff_mem_parameterSubgroup
      F hπ n a 0 (Nat.zero_le (n + 1))).2 hmem
  constructor
  · intro _
    exact Subgroup.mem_top _
  · intro _
    simpa only [pow_zero, zero_add] using hge

private theorem standardLubinTateRealLowerRamificationGroup_zero_natCard
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    Nat.card (standardLubinTateRealLowerRamificationGroup hπ n 0) =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  rw [standardLubinTateRealLowerRamificationGroup_zero_eq_top F hπ n,
    Subgroup.card_top,
    standardLubinTateLevelField_natCard_gal (F := F) hπ n,
    standardLubinTateLevelField_finrank (F := F) hπ n]

/-- On a lower-numbering power interval, the Herbrand slope is the ratio of
the corresponding lower-group order to the inertia-group order. -/
theorem standardLubinTateHerbrandSlope_eq_of_pow_interval
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k i : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (hlow : Nat.card F.residueField ^ (k - 1) ≤ i + 1)
    (hhigh : i + 1 < Nat.card F.residueField ^ k) :
    AntitoneNormalSubgroupFiltration.herbrandSlope
        (standardLubinTateLowerRamificationFiltration hπ n) i =
      (Nat.card F.residueField ^ (n + 1 - k) : ℕ) /
        ((Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n : ℕ) := by
  rw [AntitoneNormalSubgroupFiltration.herbrandSlope]
  change
    (Nat.card
        (standardLubinTateRealLowerRamificationGroup hπ n
          ((i + 1 : ℕ) : ℝ)) : ℝ) /
        Nat.card
          (standardLubinTateRealLowerRamificationGroup hπ n
            ((0 : ℕ) : ℝ)) =
      _
  rw [standardLubinTateRealLowerRamificationGroup_natCard_of_pow_interval
      F hπ n k (i + 1) hk hkn hlow hhigh,
    show
      Nat.card
          (standardLubinTateRealLowerRamificationGroup hπ n
            ((0 : ℕ) : ℝ)) =
        (Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n by
      simpa only [Nat.cast_zero] using
        standardLubinTateRealLowerRamificationGroup_zero_natCard F hπ n]

private theorem standardLubinTateHerbrandValueNat_pow_sub_one
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hkn : k ≤ n + 1) :
    AntitoneNormalSubgroupFiltration.herbrandValueNat
        (standardLubinTateLowerRamificationFiltration hπ n)
        (Nat.card F.residueField ^ k - 1) =
      (k : ℝ) := by
  let q := Nat.card F.residueField
  let filtration :=
    standardLubinTateLowerRamificationFiltration hπ n
  have hqone : 1 < q :=
    (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have hqpos : 0 < q := Nat.zero_lt_one.trans hqone
  revert hkn
  induction k with
  | zero =>
      intro _
      simp
  | succ k ih =>
      intro hsucc
      have hkn : k ≤ n := by omega
      have ihval := ih (by omega : k ≤ n + 1)
      let a := q ^ k - 1
      let b := q ^ (k + 1) - q ^ k
      have hqpowpos : 1 ≤ q ^ k :=
        Nat.one_le_iff_ne_zero.mpr
          (pow_ne_zero _ (Nat.ne_of_gt hqpos))
      have hqpowle : q ^ k ≤ q ^ (k + 1) :=
        Nat.pow_le_pow_right hqpos (Nat.le_succ k)
      have hdecomp : q ^ (k + 1) - 1 = a + b := by
        dsimp [a, b]
        omega
      have hslope :
          ∀ x ∈ Finset.range b,
            AntitoneNormalSubgroupFiltration.herbrandSlope
                filtration (a + x) =
              (q ^ (n + 1 - (k + 1)) : ℕ) /
                ((q - 1) * q ^ n : ℕ) := by
        intro x hx
        apply
          standardLubinTateHerbrandSlope_eq_of_pow_interval
            F hπ n (k + 1) (a + x) (by omega) hsucc
        · change q ^ k ≤ a + x + 1
          dsimp [a]
          omega
        · change a + x + 1 < q ^ (k + 1)
          have hxlt : x < b := Finset.mem_range.mp hx
          dsimp [a, b] at *
          omega
      have hb : b = (q - 1) * q ^ k := by
        dsimp [b]
        calc
          q ^ (k + 1) - q ^ k = q * q ^ k - q ^ k := by
            rw [pow_succ, Nat.mul_comm]
          _ = (q - 1) * q ^ k := by
            rw [Nat.mul_sub_right_distrib]
            simp
      have hexponent : n + 1 - (k + 1) = n - k := by omega
      have hpowSplit : q ^ n = q ^ k * q ^ (n - k) := by
        rw [← pow_add]
        congr
        omega
      have hproduct :
          b * q ^ (n + 1 - (k + 1)) = (q - 1) * q ^ n := by
        rw [hb, hexponent, hpowSplit]
        simp [Nat.mul_assoc]
      have hdenpos : 0 < (q - 1) * q ^ n :=
        Nat.mul_pos (Nat.sub_pos_of_lt hqone) (Nat.pow_pos hqpos)
      have htail :
          (∑ x ∈ Finset.range b,
              AntitoneNormalSubgroupFiltration.herbrandSlope
                filtration (a + x)) = 1 := by
        calc
          _ = ∑ _x ∈ Finset.range b,
                ((q ^ (n + 1 - (k + 1)) : ℕ) /
                  ((q - 1) * q ^ n : ℕ) : ℝ) := by
              apply Finset.sum_congr rfl
              intro x hx
              exact hslope x hx
          _ = (b : ℝ) *
                ((q ^ (n + 1 - (k + 1)) : ℕ) /
                  ((q - 1) * q ^ n : ℕ) : ℝ) := by
              simp
          _ = 1 := by
              rw [← mul_div_assoc, ← Nat.cast_mul, hproduct, div_self]
              exact_mod_cast (Nat.ne_of_gt hdenpos)
      change
        (∑ i ∈ Finset.range (q ^ (k + 1) - 1),
          AntitoneNormalSubgroupFiltration.herbrandSlope filtration i) =
            ((k + 1 : ℕ) : ℝ)
      rw [hdecomp, Finset.sum_range_add]
      change
        AntitoneNormalSubgroupFiltration.herbrandValueNat filtration a +
            (∑ x ∈ Finset.range b,
              AntitoneNormalSubgroupFiltration.herbrandSlope
                filtration (a + x)) =
          ((k + 1 : ℕ) : ℝ)
      rw [show a = q ^ k - 1 by rfl, ihval, htail]
      norm_num

/-- The lower endpoints `q ^ k - 1` map to the integral upper endpoints
`k`, including the endpoint `k = 0`. -/
theorem standardLubinTateHerbrandFunction_pow_sub_one
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hkn : k ≤ n + 1) :
    standardLubinTateHerbrandFunction hπ n
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) =
      (k : ℝ) := by
  change
    AntitoneNormalSubgroupFiltration.herbrandFunction
        (standardLubinTateLowerRamificationFiltration hπ n)
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) =
      (k : ℝ)
  rw [AntitoneNormalSubgroupFiltration.herbrandFunction_nat]
  exact standardLubinTateHerbrandValueNat_pow_sub_one
    F hπ n k hkn

/-- At an integral upper endpoint, the inverse Herbrand function returns the
lower endpoint `q ^ k - 1`. -/
theorem standardLubinTateInverseHerbrandFunction_nat_eq_pow_sub_one
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hkn : k ≤ n + 1) :
    standardLubinTateInverseHerbrandFunction hπ n (k : ℝ) =
      ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) := by
  change
    inverseHerbrandFunctionOfUniqueExtension
        (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          hπ n)
        (k : ℝ) =
      ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)
  rw [← standardLubinTateHerbrandFunction_pow_sub_one F hπ n k hkn]
  exact
    inverseHerbrandFunctionOfUniqueExtension_eta
      (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
        hπ n)
      ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)

/-- At an integral upper index, the upper group is the lower group at the
corresponding power break. -/
theorem
    standardLubinTateRealUpperRamificationGroup_nat_eq_lower_pow_sub_one
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hkn : k ≤ n + 1) :
    standardLubinTateRealUpperRamificationGroup hπ n (k : ℝ) =
      standardLubinTateRealLowerRamificationGroup hπ n
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) := by
  rw [← standardLubinTateHerbrandFunction_pow_sub_one F hπ n k hkn]
  exact
    standardLubinTateRealUpperRamificationGroup_herbrandFunction
      hπ n ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ)

/-- For `1 ≤ k ≤ n + 1`, the integral upper group is the Galois image of
the `k`-th finite principal-unit subgroup. -/
theorem
    standardLubinTateRealUpperRamificationGroup_nat_eq_galoisParameterSubgroup
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    standardLubinTateRealUpperRamificationGroup hπ n (k : ℝ) =
      standardLubinTateGaloisParameterSubgroup F hπ n k := by
  rw [
    standardLubinTateRealUpperRamificationGroup_nat_eq_lower_pow_sub_one
      F hπ n k hkn,
    standardLubinTateRealLowerRamificationGroup_pow_sub_one_eq_galoisParameterSubgroup
      F hπ n k hk hkn]

/-- For `1 ≤ k ≤ n + 1`, the integral upper group has order
`q ^ (n + 1 - k)`. -/
theorem standardLubinTateRealUpperRamificationGroup_natCard
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    Nat.card
        (standardLubinTateRealUpperRamificationGroup hπ n (k : ℝ)) =
      Nat.card F.residueField ^ (n + 1 - k) := by
  rw [
    standardLubinTateRealUpperRamificationGroup_nat_eq_galoisParameterSubgroup
      F hπ n k hk hkn,
    standardLubinTateGaloisParameterSubgroup_natCard F hπ n k hk hkn]

/-- On a lower-numbering power interval, the lower group is the group at the
right endpoint `q ^ k - 1`. -/
theorem standardLubinTateRealLowerRamificationGroup_eq_break_of_pow_interval
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k r : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (hlow : Nat.card F.residueField ^ (k - 1) ≤ r)
    (hhigh : r < Nat.card F.residueField ^ k) :
    standardLubinTateRealLowerRamificationGroup hπ n (r : ℝ) =
      standardLubinTateRealLowerRamificationGroup hπ n
        ((Nat.card F.residueField ^ k - 1 : ℕ) : ℝ) := by
  rw [
    standardLubinTateRealLowerRamificationGroup_eq_galoisParameterSubgroup_of_pow_interval
      F hπ n k r hk hkn hlow hhigh,
    standardLubinTateRealLowerRamificationGroup_pow_sub_one_eq_galoisParameterSubgroup
      F hπ n k hk hkn]

/-- On the positive range visible at level `n + 1`, the real upper
filtration is the natural-ceiling extension of its integral values. -/
theorem standardLubinTateRealUpperRamificationGroup_eq_natCeil
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (t : ℝ)
    (hk : 1 ≤ ⌈t⌉₊) (hkn : ⌈t⌉₊ ≤ n + 1) :
    standardLubinTateRealUpperRamificationGroup hπ n t =
      standardLubinTateRealUpperRamificationGroup
        hπ n (⌈t⌉₊ : ℝ) := by
  let k : ℕ := ⌈t⌉₊
  let q : ℕ := Nat.card F.residueField
  let ψ : ℝ → ℝ :=
    standardLubinTateInverseHerbrandFunction hπ n
  have hk' : 1 ≤ k := by
    simpa only [k] using hk
  have hkn' : k ≤ n + 1 := by
    simpa only [k] using hkn
  have ht_interval : ((k - 1 : ℕ) : ℝ) < t ∧ t ≤ (k : ℝ) := by
    apply (Nat.ceil_eq_iff (by omega : k ≠ 0)).mp
    rfl
  have hψ_strict : StrictMono ψ := by
    dsimp only [ψ, standardLubinTateInverseHerbrandFunction]
    exact
      inverseHerbrandFunctionOfUniqueExtension_strictMono
        (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          hπ n)
  have hψ_endpoint :
      ∀ j : ℕ, j ≤ n + 1 →
        ψ (j : ℝ) = ((q ^ j - 1 : ℕ) : ℝ) := by
    intro j hj
    simpa only [ψ, q] using
      standardLubinTateInverseHerbrandFunction_nat_eq_pow_sub_one
        F hπ n j hj
  have hψ_zero : ψ 0 = 0 := by
    simpa using hψ_endpoint 0 (by omega)
  have hψ_nonneg : 0 ≤ ψ t := by
    calc
      0 = ψ 0 := hψ_zero.symm
      _ ≤ ψ t := hψ_strict.monotone (by
        exact (Nat.one_le_ceil_iff.mp hk).le)
  have hψ_lower :
      (((q ^ (k - 1) - 1 : ℕ) : ℝ)) < ψ t := by
    calc
      (((q ^ (k - 1) - 1 : ℕ) : ℝ)) =
          ψ ((k - 1 : ℕ) : ℝ) :=
        (hψ_endpoint (k - 1) (by omega)).symm
      _ < ψ t := hψ_strict ht_interval.1
  have hψ_upper :
      ψ t ≤ ((q ^ k - 1 : ℕ) : ℝ) := by
    calc
      ψ t ≤ ψ (k : ℝ) := hψ_strict.monotone ht_interval.2
      _ = ((q ^ k - 1 : ℕ) : ℝ) := hψ_endpoint k hkn'
  have hqone : 1 < q := by
    simpa only [q] using
      (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have hqpos : 0 < q := Nat.zero_lt_one.trans hqone
  have hqpow_previous : 1 ≤ q ^ (k - 1) := by
    exact
      Nat.one_le_iff_ne_zero.mpr
        (pow_ne_zero _ (Nat.ne_of_gt hqpos))
  have hqpow_current : 1 ≤ q ^ k := by
    exact
      Nat.one_le_iff_ne_zero.mpr
        (pow_ne_zero _ (Nat.ne_of_gt hqpos))
  have hlow : q ^ (k - 1) ≤ ⌈ψ t⌉₊ := by
    rw [← Nat.sub_add_cancel hqpow_previous]
    exact Nat.add_one_le_ceil_iff.mpr hψ_lower
  have hceil_upper : ⌈ψ t⌉₊ ≤ q ^ k - 1 :=
    Nat.ceil_le.mpr hψ_upper
  have hhigh : ⌈ψ t⌉₊ < q ^ k := by
    omega
  change
    standardLubinTateRealUpperRamificationGroup hπ n t =
      standardLubinTateRealUpperRamificationGroup hπ n (k : ℝ)
  rw [
    standardLubinTateRealUpperRamificationGroup_nat_eq_lower_pow_sub_one
      F hπ n k hkn']
  change
    standardLubinTateRealLowerRamificationGroup hπ n (ψ t) =
      standardLubinTateRealLowerRamificationGroup hπ n
        ((q ^ k - 1 : ℕ) : ℝ)
  calc
    standardLubinTateRealLowerRamificationGroup hπ n (ψ t) =
        standardLubinTateRealLowerRamificationGroup
          hπ n (⌈ψ t⌉₊ : ℝ) :=
      standardLubinTateRealLowerRamificationGroup_eq_natCeil
        hπ n (ψ t) hψ_nonneg
    _ =
        standardLubinTateRealLowerRamificationGroup hπ n
          ((q ^ k - 1 : ℕ) : ℝ) :=
      standardLubinTateRealLowerRamificationGroup_eq_break_of_pow_interval
        F hπ n k ⌈ψ t⌉₊ hk' hkn' hlow hhigh

/-- On the positive visible range, the real upper group is the Galois image
at its natural-ceiling principal-unit level. -/
theorem
    standardLubinTateRealUpperRamificationGroup_eq_galoisParameterSubgroup_of_ceil
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (t : ℝ)
    (hk : 1 ≤ ⌈t⌉₊) (hkn : ⌈t⌉₊ ≤ n + 1) :
    standardLubinTateRealUpperRamificationGroup hπ n t =
      standardLubinTateGaloisParameterSubgroup F hπ n ⌈t⌉₊ := by
  rw [standardLubinTateRealUpperRamificationGroup_eq_natCeil
      F hπ n t hk hkn,
    standardLubinTateRealUpperRamificationGroup_nat_eq_galoisParameterSubgroup
      F hπ n ⌈t⌉₊ hk hkn]

/-- On the positive visible range, the real upper group has the order
prescribed by its natural-ceiling principal-unit level. -/
theorem standardLubinTateRealUpperRamificationGroup_natCard_of_ceil
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (t : ℝ)
    (hk : 1 ≤ ⌈t⌉₊) (hkn : ⌈t⌉₊ ≤ n + 1) :
    Nat.card (standardLubinTateRealUpperRamificationGroup hπ n t) =
      Nat.card F.residueField ^ (n + 1 - ⌈t⌉₊) := by
  rw [
    standardLubinTateRealUpperRamificationGroup_eq_galoisParameterSubgroup_of_ceil
      F hπ n t hk hkn,
    standardLubinTateGaloisParameterSubgroup_natCard
      F hπ n ⌈t⌉₊ hk hkn]

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.LevelFieldTower
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The tower of standard Lubin--Tate level fields

The primitive roots defining the standard finite levels are chosen
independently in one separable closure.  Exact torsion and normality show
that the resulting simple fields nevertheless form an increasing tower.
-/

noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The polynomial predecessor of the primitive level-`n + 1` generator,
regarded as an element of the level-`n + 1` field itself. -/
noncomputable def standardLubinTatePrimitivePredecessorInLevelField
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {m n : ℕ} (_hmn : m ≤ n) :
    standardLubinTateLevelField hπ n :=
  Polynomial.eval₂
    (algebraMap K (standardLubinTateLevelField hπ n))
    (standardLubinTateLevelGenerator hπ n)
    (standardLubinTatePolynomialIterateOverField F π (n - m))

/-- Coercing the internal predecessor to the separable closure gives the
ambient polynomial predecessor used by the exact-torsion theorem. -/
@[simp]
theorem standardLubinTatePrimitivePredecessorInLevelField_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {m n : ℕ} (hmn : m ≤ n) :
    (standardLubinTatePrimitivePredecessorInLevelField hπ hmn :
        SeparableClosure K) =
      (standardLubinTatePolynomialIterateOverSeparableClosure
        F π (n - m)).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n) := by
  let E := standardLubinTateLevelField hπ n
  let ι : E →ₐ[K] SeparableClosure K := E.val
  change ι.toRingHom
      (Polynomial.eval₂ (algebraMap K E)
        (standardLubinTateLevelGenerator hπ n)
        (standardLubinTatePolynomialIterateOverField F π (n - m))) =
    _
  rw [Polynomial.hom_eval₂]
  have hcomp :
      ι.toRingHom.comp (algebraMap K E) =
        algebraMap K (SeparableClosure K) := by
    ext x
    rfl
  rw [hcomp]
  change Polynomial.eval₂ (algebraMap K (SeparableClosure K))
      ((standardLubinTateLevelGenerator hπ n : E) : SeparableClosure K)
      (standardLubinTatePolynomialIterateOverField F π (n - m)) =
    _
  rw [standardLubinTateLevelGenerator_coe]
  simp [standardLubinTatePolynomialIterateOverField,
    standardLubinTatePolynomialIterateOverSeparableClosure,
    Polynomial.eval_map, Polynomial.eval₂_map]

/-- The independently chosen standard Lubin--Tate level fields form an
increasing tower inside the fixed separable closure. -/
theorem standardLubinTateLevelField_mono
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {m n : ℕ} (hmn : m ≤ n) :
    standardLubinTateLevelField hπ m ≤
      standardLubinTateLevelField hπ n := by
  let S := SeparableClosure K
  let E := standardLubinTateLevelField hπ n
  let p := standardLubinTatePrimitivePolynomialOverField F π m
  let yE : E :=
    standardLubinTatePrimitivePredecessorInLevelField hπ hmn
  have hyp : (p.map (algebraMap K E)).IsRoot yE := by
    have hroot :=
      chosenStandardLubinTatePrimitivePredecessor_isRoot hπ hmn
    change Polynomial.eval
      ((standardLubinTatePolynomialIterateOverSeparableClosure
        F π (n - m)).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n))
      (p.map (algebraMap K S)) = 0 at hroot
    change Polynomial.eval yE (p.map (algebraMap K E)) = 0
    apply E.val.injective
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂]
    have hcomp :
        E.val.toRingHom.comp (algebraMap K E) =
          algebraMap K S := by
      ext x
      rfl
    rw [hcomp]
    simpa [yE, p, Polynomial.eval₂_eq_eval_map] using hroot
  have hp_minpoly : p = minpoly K yE := by
    apply minpoly.eq_of_irreducible_of_monic
      (standardLubinTatePrimitivePolynomialOverField_irreducible hπ m)
      _ (standardLubinTatePrimitivePolynomialOverField_monic F π m)
    simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hyp
  let : FiniteDimensional K E :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsGalois K E :=
    standardLubinTateLevelField_isGalois hπ n
  have hp_split_E : (p.map (algebraMap K E)).Splits := by
    rw [hp_minpoly]
    exact IsGalois.splits K yE
  have hp_split_S : (p.map (algebraMap K S)).Splits := by
    have h := hp_split_E.map E.val.toRingHom
    simpa [Polynomial.map_map] using h
  have hchosen_mem :
      chosenStandardLubinTatePrimitiveRoot hπ m ∈ E := by
    apply
      (IntermediateField.splits_iff_mem
        (F := E) hp_split_S).1 hp_split_E
    rw [Polynomial.mem_rootSet']
    constructor
    · exact
        ((standardLubinTatePrimitivePolynomialOverField_monic F π m).map
          (algebraMap K S)).ne_zero
    · simpa [Polynomial.aeval_def, p] using
        chosenStandardLubinTatePrimitiveRoot_isRoot hπ m
  change IntermediateField.adjoin K
      {chosenStandardLubinTatePrimitiveRoot hπ m} ≤ E
  rw [IntermediateField.adjoin_le_iff]
  simpa using hchosen_mem

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FormalModule.All
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Equal-characteristic Lubin--Tate formal modules

Public aggregate for the Lubin--Tate action and its division-module
endomorphisms.
-/

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.All
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Equal-characteristic Lubin--Tate theory

Public aggregate for the equal-characteristic Lubin--Tate construction.  It
includes the Laurent-series model, finite and completed Lubin--Tate levels,
and the Frobenius and theta constructions.  The local-class-field-theory
norm-subgroup calculation and its transport live in
`LocalClassFieldTheory.LubinTateApplication`.

Each mathematical stage has a reader-facing aggregate below
`LubinTate.EqualCharacteristic`; declarations remain in the matching
namespace.
-/

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.MultiplicativeEvaluation.All
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.All
section




























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

























set_option autoImplicit false

/-!
# P-adic Lubin--Tate theory

Aggregate for the multiplicative Lubin--Tate series and its completed-level,
Frobenius, residue, fixed-field, and changed-uniformizer constructions.
-/

end
