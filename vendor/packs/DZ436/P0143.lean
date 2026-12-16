-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0127
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.PowerSeries.Ideal

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FormalModule.LubinTateAction
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Equal-characteristic Lubin--Tate action

This file proves the algebraic identities needed to turn the finite brackets
from `EqualCharacteristicLubinTateEnd` into the action of
`(κ⟦T⟧ / T^n)ˣ` on the `T^n`-division points.
-/

noncomputable section

open scoped PowerSeries LaurentSeries

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

private theorem addMonoidHom_map_finset_sum
    {A I : Type*} [AddCommMonoid A]
    (f : AddMonoid.End A) (s : Finset I) (g : I → A) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (f.map_add _ _).trans
        (congrArg (fun x ↦ f (g i) + x) ih)

/-- Delete the constant coefficient of a power series and shift all
remaining coefficients down by one place. -/
noncomputable def equalCharacteristicPowerSeriesTail
    {k : Type*} [Semiring k] (a : k⟦X⟧) : k⟦X⟧ :=
  PowerSeries.mk fun i ↦ PowerSeries.coeff (i + 1) a

/-- States the theorem `equalCharacteristicPowerSeriesTail_coeff`. -/
@[simp]
theorem equalCharacteristicPowerSeriesTail_coeff
    {k : Type*} [Semiring k] (a : k⟦X⟧) (i : ℕ) :
    PowerSeries.coeff i (equalCharacteristicPowerSeriesTail a) =
      PowerSeries.coeff (i + 1) a := by
  simp [equalCharacteristicPowerSeriesTail]

/-- Split a power series into its constant coefficient and shifted tail. -/
theorem equalCharacteristicPowerSeries_eq_X_mul_tail_add_C
    {k : Type*} [Semiring k] (a : k⟦X⟧) :
    a = PowerSeries.X * equalCharacteristicPowerSeriesTail a +
      PowerSeries.C (PowerSeries.coeff 0 a) := by
  simpa [equalCharacteristicPowerSeriesTail,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      PowerSeries.eq_X_mul_shift_add_const a

/-- Product rule for the shifted tail:
`tail(ab) = C(a₀) tail(b) + tail(a)b`. -/
theorem equalCharacteristicPowerSeriesTail_mul
    {k : Type*} [CommRing k] (a b : k⟦X⟧) :
    equalCharacteristicPowerSeriesTail (a * b) =
      PowerSeries.C (PowerSeries.coeff 0 a) *
          equalCharacteristicPowerSeriesTail b +
        equalCharacteristicPowerSeriesTail a * b := by
  apply PowerSeries.X_mul_injective
  have ha := equalCharacteristicPowerSeries_eq_X_mul_tail_add_C a
  have hb := equalCharacteristicPowerSeries_eq_X_mul_tail_add_C b
  have hab := equalCharacteristicPowerSeries_eq_X_mul_tail_add_C (a * b)
  have hcoeff :
      PowerSeries.coeff 0 (a * b) =
        PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  calc
    PowerSeries.X * equalCharacteristicPowerSeriesTail (a * b) =
        a * b - PowerSeries.C (PowerSeries.coeff 0 (a * b)) := by
      calc
        _ =
            (PowerSeries.X * equalCharacteristicPowerSeriesTail (a * b) +
                PowerSeries.C (PowerSeries.coeff 0 (a * b))) -
              PowerSeries.C (PowerSeries.coeff 0 (a * b)) := by ring
        _ = a * b - PowerSeries.C (PowerSeries.coeff 0 (a * b)) := by
          rw [← hab]
    _ = a * b - PowerSeries.C
          (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) := by
      rw [hcoeff]
    _ =
        (PowerSeries.X * equalCharacteristicPowerSeriesTail a +
            PowerSeries.C (PowerSeries.coeff 0 a)) * b -
          PowerSeries.C
            (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) := by
      exact congrArg
        (fun z : k⟦X⟧ ↦
          z * b - PowerSeries.C
            (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b)) ha
    _ = PowerSeries.X * (equalCharacteristicPowerSeriesTail a * b) +
          (PowerSeries.C (PowerSeries.coeff 0 a) * b -
            PowerSeries.C
              (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b)) := by
      ring
    _ = PowerSeries.X * (equalCharacteristicPowerSeriesTail a * b) +
          PowerSeries.X *
            (PowerSeries.C (PowerSeries.coeff 0 a) *
              equalCharacteristicPowerSeriesTail b) := by
      congr 1
      calc
        PowerSeries.C (PowerSeries.coeff 0 a) * b -
            PowerSeries.C
              (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) =
            PowerSeries.C (PowerSeries.coeff 0 a) *
                (PowerSeries.X * equalCharacteristicPowerSeriesTail b +
                  PowerSeries.C (PowerSeries.coeff 0 b)) -
              PowerSeries.C
                (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) := by
          exact congrArg
            (fun z : k⟦X⟧ ↦
              PowerSeries.C (PowerSeries.coeff 0 a) * z -
                PowerSeries.C
                  (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b)) hb
        _ = PowerSeries.X *
            (PowerSeries.C (PowerSeries.coeff 0 a) *
              equalCharacteristicPowerSeriesTail b) := by
          rw [mul_add,
            ← map_mul (PowerSeries.C : k →+* k⟦X⟧)]
          ring
    _ = PowerSeries.X *
          (PowerSeries.C (PowerSeries.coeff 0 a) *
              equalCharacteristicPowerSeriesTail b +
            equalCharacteristicPowerSeriesTail a * b) := by
      ring

/-- A point killed by the `n`-fold distinguished endomorphism. -/
def IsEqualCharacteristicLubinTateTorsion
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (x : F.residueField⸨X⸩) : Prop :=
  equalCharacteristicLubinTatePiIterate F n x = 0

/-- Iterating `e` `i+j` times is the same as first iterating `j` times and
then `i` times. -/
theorem equalCharacteristicLubinTatePiIterate_add
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (i j : ℕ) (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTatePiIterate F (i + j) x =
      equalCharacteristicLubinTatePiIterate F i
        (equalCharacteristicLubinTatePiIterate F j x) := by
  change
    ((equalCharacteristicLubinTatePiEnd F) ^ (i + j)) x =
      ((equalCharacteristicLubinTatePiEnd F) ^ i)
        (((equalCharacteristicLubinTatePiEnd F) ^ j) x)
  rw [pow_add]
  rfl

/-- A point killed at level `n` is killed at every higher level. -/
theorem equalCharacteristicLubinTatePiIterate_eq_zero_of_le
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {n m : ℕ} (hnm : n ≤ m) (x : F.residueField⸨X⸩)
    (hx : IsEqualCharacteristicLubinTateTorsion F n x) :
    equalCharacteristicLubinTatePiIterate F m x = 0 := by
  rw [← Nat.sub_add_cancel hnm,
    equalCharacteristicLubinTatePiIterate_add, hx, map_zero]

/-- If `x` is killed at level `n+1`, then `e(x)` is killed at level `n`. -/
theorem equalCharacteristicLubinTatePiEnd_torsion_pred
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (x : F.residueField⸨X⸩)
    (hx : IsEqualCharacteristicLubinTateTorsion F (n + 1) x) :
    IsEqualCharacteristicLubinTateTorsion F n
      (equalCharacteristicLubinTatePiEnd F x) := by
  exact hx

/-- Recursive evaluation formula for a finite bracket. -/
theorem equalCharacteristicLubinTateBracket_succ_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧)
    (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTateBracket F (n + 1) a x =
      algebraMap F.residueField F.residueField⸨X⸩
          (PowerSeries.coeff 0 a) * x +
        equalCharacteristicLubinTateBracket F n
          (equalCharacteristicPowerSeriesTail a)
          (equalCharacteristicLubinTatePiEnd F x) := by
  rw [equalCharacteristicLubinTateBracket_apply,
    Finset.sum_range_succ', add_comm,
    equalCharacteristicLubinTateBracket_apply]
  apply congrArg₂
    (fun y z : F.residueField⸨X⸩ ↦ y + z)
  · rfl
  · apply Finset.sum_congr rfl
    intro i hi
    rw [equalCharacteristicPowerSeriesTail_coeff,
      equalCharacteristicLubinTatePiIterate_succ]

/-- States the theorem `equalCharacteristicLubinTatePiIterate_one`. -/
@[simp]
theorem equalCharacteristicLubinTatePiIterate_one
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTatePiIterate F 1 x =
      equalCharacteristicLubinTatePiEnd F x := by
  simp [equalCharacteristicLubinTatePiIterate]

/-- The distinguished endomorphism commutes with all of its iterates. -/
theorem equalCharacteristicLubinTatePiEnd_iterate
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (i : ℕ) (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTatePiEnd F
        (equalCharacteristicLubinTatePiIterate F i x) =
      equalCharacteristicLubinTatePiIterate F i
        (equalCharacteristicLubinTatePiEnd F x) := by
  calc
    equalCharacteristicLubinTatePiEnd F
        (equalCharacteristicLubinTatePiIterate F i x) =
        equalCharacteristicLubinTatePiIterate F 1
          (equalCharacteristicLubinTatePiIterate F i x) :=
      (equalCharacteristicLubinTatePiIterate_one F
        (equalCharacteristicLubinTatePiIterate F i x)).symm
    _ = equalCharacteristicLubinTatePiIterate F (1 + i) x :=
      (equalCharacteristicLubinTatePiIterate_add F 1 i x).symm
    _ = equalCharacteristicLubinTatePiIterate F (i + 1) x := by
      rw [Nat.one_add]
    _ = equalCharacteristicLubinTatePiIterate F i
        (equalCharacteristicLubinTatePiIterate F 1 x) :=
      equalCharacteristicLubinTatePiIterate_add F i 1 x
    _ = equalCharacteristicLubinTatePiIterate F i
        (equalCharacteristicLubinTatePiEnd F x) := by
      exact congrArg (equalCharacteristicLubinTatePiIterate F i)
        (equalCharacteristicLubinTatePiIterate_one F x)

/-- A bracket is linear for the residue-field coefficient action on its
argument. -/
theorem equalCharacteristicLubinTateBracket_coefficient_mul_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧) (c : F.residueField)
    (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTateBracket F n a
        (algebraMap F.residueField F.residueField⸨X⸩ c * x) =
      algebraMap F.residueField F.residueField⸨X⸩ c *
        equalCharacteristicLubinTateBracket F n a x := by
  rw [equalCharacteristicLubinTateBracket_apply,
    equalCharacteristicLubinTateBracket_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [equalCharacteristicLubinTatePiIterate_coefficient_mul]
  ring

/-- Multiplying the coefficient series by the constant series `C(c)` has
the same effect as multiplying the bracket value by `c`. -/
theorem equalCharacteristicLubinTateBracket_C_mul_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (c : F.residueField) (a : F.residueField⟦X⟧)
    (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTateBracket F n (PowerSeries.C c * a) x =
      algebraMap F.residueField F.residueField⸨X⸩ c *
        equalCharacteristicLubinTateBracket F n a x := by
  rw [equalCharacteristicLubinTateBracket_apply,
    equalCharacteristicLubinTateBracket_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [PowerSeries.coeff_C_mul,
    (algebraMap F.residueField F.residueField⸨X⸩).map_mul]
  ring

/-- The bracket commutes with the distinguished endomorphism. -/
theorem equalCharacteristicLubinTatePiEnd_bracket
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧)
    (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTatePiEnd F
        (equalCharacteristicLubinTateBracket F n a x) =
      equalCharacteristicLubinTateBracket F n a
        (equalCharacteristicLubinTatePiEnd F x) := by
  rw [equalCharacteristicLubinTateBracket_apply,
    addMonoidHom_map_finset_sum,
    equalCharacteristicLubinTateBracket_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [equalCharacteristicLubinTatePiEnd_coefficient_mul,
    equalCharacteristicLubinTatePiEnd_iterate]

/-- On a point killed by `e^n`, the `(n+1)`-term bracket equals the
`n`-term bracket. -/
theorem equalCharacteristicLubinTateBracket_succ_eq_of_torsion
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧)
    (x : F.residueField⸨X⸩)
    (hx : IsEqualCharacteristicLubinTateTorsion F n x) :
    equalCharacteristicLubinTateBracket F (n + 1) a x =
      equalCharacteristicLubinTateBracket F n a x := by
  rw [equalCharacteristicLubinTateBracket_apply,
    Finset.sum_range_succ, equalCharacteristicLubinTateBracket_apply,
    hx, mul_zero, add_zero]

/-- If `x` is killed by `e^(n+1)`, applying `e` to an `(n+1)`-term bracket
drops it to the `n`-term bracket at `e(x)`. -/
theorem equalCharacteristicLubinTatePiEnd_bracket_succ_of_torsion
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧)
    (x : F.residueField⸨X⸩)
    (hx : IsEqualCharacteristicLubinTateTorsion F (n + 1) x) :
    equalCharacteristicLubinTatePiEnd F
        (equalCharacteristicLubinTateBracket F (n + 1) a x) =
      equalCharacteristicLubinTateBracket F n a
        (equalCharacteristicLubinTatePiEnd F x) := by
  rw [equalCharacteristicLubinTatePiEnd_bracket]
  exact equalCharacteristicLubinTateBracket_succ_eq_of_torsion
    F n a (equalCharacteristicLubinTatePiEnd F x)
      (equalCharacteristicLubinTatePiEnd_torsion_pred F n x hx)

/-- Multiplicativity of the genuine truncated Lubin--Tate brackets on
`e^n`-division points. -/
theorem equalCharacteristicLubinTateBracket_mul_apply_of_torsion
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a b : F.residueField⟦X⟧)
    (x : F.residueField⸨X⸩)
    (hx : IsEqualCharacteristicLubinTateTorsion F n x) :
    equalCharacteristicLubinTateBracket F n (a * b) x =
      equalCharacteristicLubinTateBracket F n a
        (equalCharacteristicLubinTateBracket F n b x) := by
  induction n generalizing a b x with
  | zero =>
      simp [equalCharacteristicLubinTateBracket_apply]
  | succ n ih =>
      have hxpred :
          IsEqualCharacteristicLubinTateTorsion F n
            (equalCharacteristicLubinTatePiEnd F x) :=
        equalCharacteristicLubinTatePiEnd_torsion_pred F n x hx
      have hcoeff :
          PowerSeries.coeff 0 (a * b) =
            PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
      calc
        equalCharacteristicLubinTateBracket F (n + 1) (a * b) x =
            algebraMap F.residueField F.residueField⸨X⸩
                (PowerSeries.coeff 0 (a * b)) * x +
              equalCharacteristicLubinTateBracket F n
                (equalCharacteristicPowerSeriesTail (a * b))
                (equalCharacteristicLubinTatePiEnd F x) :=
          equalCharacteristicLubinTateBracket_succ_apply F n (a * b) x
        _ =
            algebraMap F.residueField F.residueField⸨X⸩
                (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) * x +
              equalCharacteristicLubinTateBracket F n
                (PowerSeries.C (PowerSeries.coeff 0 a) *
                    equalCharacteristicPowerSeriesTail b +
                  equalCharacteristicPowerSeriesTail a * b)
                (equalCharacteristicLubinTatePiEnd F x) := by
          rw [hcoeff, equalCharacteristicPowerSeriesTail_mul]
        _ =
            algebraMap F.residueField F.residueField⸨X⸩
                (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) * x +
              (equalCharacteristicLubinTateBracket F n
                  (PowerSeries.C (PowerSeries.coeff 0 a) *
                    equalCharacteristicPowerSeriesTail b)
                  (equalCharacteristicLubinTatePiEnd F x) +
                equalCharacteristicLubinTateBracket F n
                  (equalCharacteristicPowerSeriesTail a * b)
                  (equalCharacteristicLubinTatePiEnd F x)) := by
          congr 1
          exact congrArg
            (fun f : AddMonoid.End F.residueField⸨X⸩ ↦
              f (equalCharacteristicLubinTatePiEnd F x))
            (equalCharacteristicLubinTateBracket_add F n
              (PowerSeries.C (PowerSeries.coeff 0 a) *
                equalCharacteristicPowerSeriesTail b)
              (equalCharacteristicPowerSeriesTail a * b))
        _ =
            algebraMap F.residueField F.residueField⸨X⸩
                (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) * x +
              (algebraMap F.residueField F.residueField⸨X⸩
                    (PowerSeries.coeff 0 a) *
                  equalCharacteristicLubinTateBracket F n
                    (equalCharacteristicPowerSeriesTail b)
                    (equalCharacteristicLubinTatePiEnd F x) +
                equalCharacteristicLubinTateBracket F n
                  (equalCharacteristicPowerSeriesTail a)
                  (equalCharacteristicLubinTateBracket F n b
                    (equalCharacteristicLubinTatePiEnd F x))) := by
          rw [equalCharacteristicLubinTateBracket_C_mul_apply,
            ih (equalCharacteristicPowerSeriesTail a) b
              (equalCharacteristicLubinTatePiEnd F x) hxpred]
        _ =
            algebraMap F.residueField F.residueField⸨X⸩
                (PowerSeries.coeff 0 a) *
              (algebraMap F.residueField F.residueField⸨X⸩
                    (PowerSeries.coeff 0 b) * x +
                equalCharacteristicLubinTateBracket F n
                  (equalCharacteristicPowerSeriesTail b)
                  (equalCharacteristicLubinTatePiEnd F x)) +
              equalCharacteristicLubinTateBracket F n
                (equalCharacteristicPowerSeriesTail a)
                (equalCharacteristicLubinTateBracket F n b
                  (equalCharacteristicLubinTatePiEnd F x)) := by
          rw [(algebraMap F.residueField
            F.residueField⸨X⸩).map_mul]
          ring
        _ =
            algebraMap F.residueField F.residueField⸨X⸩
                (PowerSeries.coeff 0 a) *
              equalCharacteristicLubinTateBracket F (n + 1) b x +
              equalCharacteristicLubinTateBracket F n
                (equalCharacteristicPowerSeriesTail a)
                (equalCharacteristicLubinTatePiEnd F
                  (equalCharacteristicLubinTateBracket F (n + 1) b x)) := by
          rw [equalCharacteristicLubinTatePiEnd_bracket_succ_of_torsion
              F n b x hx,
            equalCharacteristicLubinTateBracket_succ_apply]
        _ =
            equalCharacteristicLubinTateBracket F (n + 1) a
              (equalCharacteristicLubinTateBracket F (n + 1) b x) :=
          (equalCharacteristicLubinTateBracket_succ_apply F n a
            (equalCharacteristicLubinTateBracket F (n + 1) b x)).symm

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FormalModule.AmbientBracketAction
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The finite Lubin–Tate bracket construction: Lubin--Tate brackets in an ambient extension field

Division points do not in general lie in the base Laurent-series field.  This
file therefore constructs the same genuine brackets in an arbitrary ambient
field `A` of the same characteristic, from a chosen coefficient embedding
`ι : κ →+* A` and the image `t : A` of the Laurent-series uniformizer.  The
construction will be specialized to a separable closure when forming the
Lubin--Tate level fields.
-/

noncomputable section

open scoped PowerSeries LaurentSeries

universe u v w

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

private theorem ambientAddMonoidEnd_mul_apply
    {A : Type*} [AddCommMonoid A]
    (f g : AddMonoid.End A) (x : A) :
    (f * g) x = f (g x) :=
  rfl

private theorem ambientAddMonoidEnd_sum_apply
    {A I : Type*} [AddCommMonoid A]
    (s : Finset I) (f : I → AddMonoid.End A) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      change f i x + (∑ j ∈ s, f j) x = f i x + ∑ j ∈ s, f j x
      rw [ih]

private theorem ambientAddMonoidHom_map_finset_sum
    {A I : Type*} [AddCommMonoid A]
    (f : AddMonoid.End A) (s : Finset I) (g : I → A) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (f.map_add _ _).trans
        (congrArg (fun x ↦ f (g i) + x) ih)

/-- The distinguished endomorphism `Y ↦ Y^q + tY` in an ambient field. -/
noncomputable def equalCharacteristicLubinTateAmbientPiEnd
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t : A) : AddMonoid.End A where
  toFun x :=
    iterateFrobenius A F.residueCharacteristic
        (CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F) x +
      t * x
  map_zero' := by simp
  map_add' x y := by
    rw [(iterateFrobenius A F.residueCharacteristic
      (CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F)).map_add,
      mul_add]
    abel

/-- The ambient `π`-endomorphism is Frobenius plus multiplication by `t`. -/
@[simp]
theorem equalCharacteristicLubinTateAmbientPiEnd_apply
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t x : A) :
    equalCharacteristicLubinTateAmbientPiEnd F t x =
      x ^ Nat.card F.residueField + t * x := by
  change
    iterateFrobenius A F.residueCharacteristic
        (CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F) x +
      t * x = _
  rw [iterateFrobenius_def]
  rw [CompleteDVF.higherPrincipalUnitGroup.residueField_card_eq_residueCharacteristic_pow_iwasawaResidueRank F]

/-- Multiplication by an embedded residue-field coefficient. -/
noncomputable def equalCharacteristicLubinTateAmbientCoefficientEnd
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A]
    (ι : F.residueField →+* A) (a : F.residueField) :
    AddMonoid.End A where
  toFun x := ι a * x
  map_zero' := mul_zero _
  map_add' := mul_add _

/-- A coefficient endomorphism acts by multiplication by the embedded coefficient. -/
@[simp]
theorem equalCharacteristicLubinTateAmbientCoefficientEnd_apply
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A]
    (ι : F.residueField →+* A) (a : F.residueField) (x : A) :
    equalCharacteristicLubinTateAmbientCoefficientEnd F ι a x = ι a * x :=
  rfl

/-- The distinguished endomorphism commutes with the embedded coefficient
field. -/
theorem equalCharacteristicLubinTateAmbientPiEnd_coefficient_mul
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (a : F.residueField) (x : A) :
    equalCharacteristicLubinTateAmbientPiEnd F t (ι a * x) =
      ι a * equalCharacteristicLubinTateAmbientPiEnd F t x := by
  let : Fintype F.residueField := Fintype.ofFinite F.residueField
  rw [equalCharacteristicLubinTateAmbientPiEnd_apply,
    equalCharacteristicLubinTateAmbientPiEnd_apply, mul_pow, ← ι.map_pow]
  have ha : a ^ Nat.card F.residueField = a := by
    simpa only [Nat.card_eq_fintype_card] using FiniteField.pow_card a
  rw [ha]
  ring

/-- The `i`-fold iterate of the ambient distinguished endomorphism. -/
noncomputable def equalCharacteristicLubinTateAmbientPiIterate
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t : A) (i : ℕ) : AddMonoid.End A :=
  (equalCharacteristicLubinTateAmbientPiEnd F t) ^ i

/-- The zeroth ambient `π`-iterate is the identity. -/
@[simp]
theorem equalCharacteristicLubinTateAmbientPiIterate_zero
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t x : A) :
    equalCharacteristicLubinTateAmbientPiIterate F t 0 x = x := by
  simp [equalCharacteristicLubinTateAmbientPiIterate]

/-- A successor ambient `π`-iterate applies one more `π`-endomorphism. -/
@[simp]
theorem equalCharacteristicLubinTateAmbientPiIterate_succ
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t : A) (i : ℕ) (x : A) :
    equalCharacteristicLubinTateAmbientPiIterate F t (i + 1) x =
      equalCharacteristicLubinTateAmbientPiIterate F t i
        (equalCharacteristicLubinTateAmbientPiEnd F t x) := by
  change
    ((equalCharacteristicLubinTateAmbientPiEnd F t) ^ (i + 1)) x =
      ((equalCharacteristicLubinTateAmbientPiEnd F t) ^ i)
        (equalCharacteristicLubinTateAmbientPiEnd F t x)
  rw [pow_succ]
  rfl

/-- Ambient iterates commute with residue-field scalar multiplication. -/
theorem equalCharacteristicLubinTateAmbientPiIterate_coefficient_mul
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (i : ℕ) (a : F.residueField) (x : A) :
    equalCharacteristicLubinTateAmbientPiIterate F t i (ι a * x) =
      ι a * equalCharacteristicLubinTateAmbientPiIterate F t i x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
      rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
        equalCharacteristicLubinTateAmbientPiEnd_coefficient_mul,
        ih, equalCharacteristicLubinTateAmbientPiIterate_succ]

/-- The genuine finite bracket in the ambient field. -/
noncomputable def equalCharacteristicLubinTateAmbientBracket
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧) : AddMonoid.End A :=
  ∑ i ∈ Finset.range n,
    equalCharacteristicLubinTateAmbientCoefficientEnd F ι
        (PowerSeries.coeff i a) *
      equalCharacteristicLubinTateAmbientPiIterate F t i

/-- Ambient bracket evaluation expands as the finite coefficient-and-iterate sum. -/
theorem equalCharacteristicLubinTateAmbientBracket_apply
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧) (x : A) :
    equalCharacteristicLubinTateAmbientBracket F ι t n a x =
      ∑ i ∈ Finset.range n,
        ι (PowerSeries.coeff i a) *
          equalCharacteristicLubinTateAmbientPiIterate F t i x := by
  rw [equalCharacteristicLubinTateAmbientBracket,
    ambientAddMonoidEnd_sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ambientAddMonoidEnd_mul_apply,
    equalCharacteristicLubinTateAmbientCoefficientEnd_apply]

/-- The ambient bracket of the zero series is the zero endomorphism. -/
@[simp]
theorem equalCharacteristicLubinTateAmbientBracket_zero
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A) (n : ℕ) :
    equalCharacteristicLubinTateAmbientBracket F ι t n 0 = 0 := by
  apply AddMonoidHom.ext
  intro x
  change
    equalCharacteristicLubinTateAmbientBracket F ι t n 0 x =
      (0 : AddMonoid.End A) x
  rw [equalCharacteristicLubinTateAmbientBracket_apply]
  simp

/-- The ambient bracket is additive in its power-series parameter. -/
@[simp]
theorem equalCharacteristicLubinTateAmbientBracket_add
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a b : F.residueField⟦X⟧) :
    equalCharacteristicLubinTateAmbientBracket F ι t n (a + b) =
      equalCharacteristicLubinTateAmbientBracket F ι t n a +
        equalCharacteristicLubinTateAmbientBracket F ι t n b := by
  apply AddMonoidHom.ext
  intro x
  change
    equalCharacteristicLubinTateAmbientBracket F ι t n (a + b) x =
      equalCharacteristicLubinTateAmbientBracket F ι t n a x +
        equalCharacteristicLubinTateAmbientBracket F ι t n b x
  rw [equalCharacteristicLubinTateAmbientBracket_apply,
    equalCharacteristicLubinTateAmbientBracket_apply,
    equalCharacteristicLubinTateAmbientBracket_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(PowerSeries.coeff i).map_add, ι.map_add, add_mul]

/-- The ambient bracket of a constant acts by the embedded scalar. -/
@[simp]
theorem equalCharacteristicLubinTateAmbientBracket_C
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField) :
    equalCharacteristicLubinTateAmbientBracket F ι t (n + 1)
        (PowerSeries.C a) =
      equalCharacteristicLubinTateAmbientCoefficientEnd F ι a := by
  apply AddMonoidHom.ext
  intro x
  change
    equalCharacteristicLubinTateAmbientBracket F ι t (n + 1)
        (PowerSeries.C a) x =
      equalCharacteristicLubinTateAmbientCoefficientEnd F ι a x
  rw [equalCharacteristicLubinTateAmbientBracket_apply,
    equalCharacteristicLubinTateAmbientCoefficientEnd_apply]
  classical
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C,
      equalCharacteristicLubinTateAmbientPiIterate]
  · intro i hi hi0
    simp [PowerSeries.coeff_C, hi0]
  · simp

/-- Ambient iterates add their exponents under composition. -/
theorem equalCharacteristicLubinTateAmbientPiIterate_add
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t : A) (i j : ℕ) (x : A) :
    equalCharacteristicLubinTateAmbientPiIterate F t (i + j) x =
      equalCharacteristicLubinTateAmbientPiIterate F t i
        (equalCharacteristicLubinTateAmbientPiIterate F t j x) := by
  change
    ((equalCharacteristicLubinTateAmbientPiEnd F t) ^ (i + j)) x =
      ((equalCharacteristicLubinTateAmbientPiEnd F t) ^ i)
        (((equalCharacteristicLubinTateAmbientPiEnd F t) ^ j) x)
  rw [pow_add]
  rfl

/-- A point in an ambient field killed by the level-`n` iterate. -/
def IsEqualCharacteristicLubinTateAmbientTorsion
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t : A) (n : ℕ) (x : A) : Prop :=
  equalCharacteristicLubinTateAmbientPiIterate F t n x = 0

/-- A level-`n` ambient torsion point is killed at every higher level. -/
theorem equalCharacteristicLubinTateAmbientPiIterate_eq_zero_of_le
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t : A) {n m : ℕ} (hnm : n ≤ m) (x : A)
    (hx : IsEqualCharacteristicLubinTateAmbientTorsion F t n x) :
    equalCharacteristicLubinTateAmbientPiIterate F t m x = 0 := by
  rw [← Nat.sub_add_cancel hnm,
    equalCharacteristicLubinTateAmbientPiIterate_add, hx, map_zero]

/-- The image under `e` of level `n+1` torsion has level `n`. -/
theorem equalCharacteristicLubinTateAmbientPiEnd_torsion_pred
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t : A) (n : ℕ) (x : A)
    (hx : IsEqualCharacteristicLubinTateAmbientTorsion F t (n + 1) x) :
    IsEqualCharacteristicLubinTateAmbientTorsion F t n
      (equalCharacteristicLubinTateAmbientPiEnd F t x) :=
  hx

/-- Recursive evaluation formula for an ambient bracket. -/
theorem equalCharacteristicLubinTateAmbientBracket_succ_apply
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧) (x : A) :
    equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) a x =
      ι (PowerSeries.coeff 0 a) * x +
        equalCharacteristicLubinTateAmbientBracket F ι t n
          (equalCharacteristicPowerSeriesTail a)
          (equalCharacteristicLubinTateAmbientPiEnd F t x) := by
  rw [equalCharacteristicLubinTateAmbientBracket_apply,
    Finset.sum_range_succ', add_comm,
    equalCharacteristicLubinTateAmbientBracket_apply]
  apply congrArg₂ (fun y z : A ↦ y + z)
  · rfl
  · apply Finset.sum_congr rfl
    intro i hi
    rw [equalCharacteristicPowerSeriesTail_coeff,
      equalCharacteristicLubinTateAmbientPiIterate_succ]

/-- The first ambient `π`-iterate is the ambient `π`-endomorphism. -/
@[simp]
theorem equalCharacteristicLubinTateAmbientPiIterate_one
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t x : A) :
    equalCharacteristicLubinTateAmbientPiIterate F t 1 x =
      equalCharacteristicLubinTateAmbientPiEnd F t x := by
  simp [equalCharacteristicLubinTateAmbientPiIterate]

/-- The distinguished ambient endomorphism commutes with its iterates. -/
theorem equalCharacteristicLubinTateAmbientPiEnd_iterate
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t : A) (i : ℕ) (x : A) :
    equalCharacteristicLubinTateAmbientPiEnd F t
        (equalCharacteristicLubinTateAmbientPiIterate F t i x) =
      equalCharacteristicLubinTateAmbientPiIterate F t i
        (equalCharacteristicLubinTateAmbientPiEnd F t x) := by
  calc
    equalCharacteristicLubinTateAmbientPiEnd F t
        (equalCharacteristicLubinTateAmbientPiIterate F t i x) =
        equalCharacteristicLubinTateAmbientPiIterate F t 1
          (equalCharacteristicLubinTateAmbientPiIterate F t i x) :=
      (equalCharacteristicLubinTateAmbientPiIterate_one F t
        (equalCharacteristicLubinTateAmbientPiIterate F t i x)).symm
    _ = equalCharacteristicLubinTateAmbientPiIterate F t (1 + i) x :=
      (equalCharacteristicLubinTateAmbientPiIterate_add F t 1 i x).symm
    _ = equalCharacteristicLubinTateAmbientPiIterate F t (i + 1) x := by
      rw [Nat.one_add]
    _ = equalCharacteristicLubinTateAmbientPiIterate F t i
        (equalCharacteristicLubinTateAmbientPiIterate F t 1 x) :=
      equalCharacteristicLubinTateAmbientPiIterate_add F t i 1 x
    _ = equalCharacteristicLubinTateAmbientPiIterate F t i
        (equalCharacteristicLubinTateAmbientPiEnd F t x) := by
      exact congrArg (equalCharacteristicLubinTateAmbientPiIterate F t i)
        (equalCharacteristicLubinTateAmbientPiIterate_one F t x)

/-- Ambient brackets are linear for the embedded coefficient action. -/
theorem equalCharacteristicLubinTateAmbientBracket_coefficient_mul_apply
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧) (c : F.residueField) (x : A) :
    equalCharacteristicLubinTateAmbientBracket F ι t n a (ι c * x) =
      ι c * equalCharacteristicLubinTateAmbientBracket F ι t n a x := by
  rw [equalCharacteristicLubinTateAmbientBracket_apply,
    equalCharacteristicLubinTateAmbientBracket_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [equalCharacteristicLubinTateAmbientPiIterate_coefficient_mul]
  ring

/-- Multiplication of coefficient series by `C(c)` scales an ambient
bracket by `ι(c)`. -/
theorem equalCharacteristicLubinTateAmbientBracket_C_mul_apply
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (c : F.residueField) (a : F.residueField⟦X⟧) (x : A) :
    equalCharacteristicLubinTateAmbientBracket F ι t n
        (PowerSeries.C c * a) x =
      ι c * equalCharacteristicLubinTateAmbientBracket F ι t n a x := by
  rw [equalCharacteristicLubinTateAmbientBracket_apply,
    equalCharacteristicLubinTateAmbientBracket_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [PowerSeries.coeff_C_mul, ι.map_mul]
  ring

/-- The ambient bracket commutes with the distinguished endomorphism. -/
theorem equalCharacteristicLubinTateAmbientPiEnd_bracket
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧) (x : A) :
    equalCharacteristicLubinTateAmbientPiEnd F t
        (equalCharacteristicLubinTateAmbientBracket F ι t n a x) =
      equalCharacteristicLubinTateAmbientBracket F ι t n a
        (equalCharacteristicLubinTateAmbientPiEnd F t x) := by
  rw [equalCharacteristicLubinTateAmbientBracket_apply,
    ambientAddMonoidHom_map_finset_sum,
    equalCharacteristicLubinTateAmbientBracket_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [equalCharacteristicLubinTateAmbientPiEnd_coefficient_mul,
    equalCharacteristicLubinTateAmbientPiEnd_iterate]

/-- On level-`n` torsion, adding the `(n+1)`-st bracket term changes
nothing. -/
theorem equalCharacteristicLubinTateAmbientBracket_succ_eq_of_torsion
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧) (x : A)
    (hx : IsEqualCharacteristicLubinTateAmbientTorsion F t n x) :
    equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) a x =
      equalCharacteristicLubinTateAmbientBracket F ι t n a x := by
  rw [equalCharacteristicLubinTateAmbientBracket_apply,
    Finset.sum_range_succ,
    equalCharacteristicLubinTateAmbientBracket_apply,
    hx, mul_zero, add_zero]

/-- Applying `e` to an `(n+1)`-term bracket on level `n+1` torsion drops
the bracket level by one. -/
theorem equalCharacteristicLubinTateAmbientPiEnd_bracket_succ_of_torsion
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧) (x : A)
    (hx : IsEqualCharacteristicLubinTateAmbientTorsion F t (n + 1) x) :
    equalCharacteristicLubinTateAmbientPiEnd F t
        (equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) a x) =
      equalCharacteristicLubinTateAmbientBracket F ι t n a
        (equalCharacteristicLubinTateAmbientPiEnd F t x) := by
  rw [equalCharacteristicLubinTateAmbientPiEnd_bracket]
  exact equalCharacteristicLubinTateAmbientBracket_succ_eq_of_torsion
    F ι t n a (equalCharacteristicLubinTateAmbientPiEnd F t x)
      (equalCharacteristicLubinTateAmbientPiEnd_torsion_pred F t n x hx)

/-- Multiplicativity of the genuine truncated brackets on ambient
`e^n`-division points. -/
theorem equalCharacteristicLubinTateAmbientBracket_mul_apply_of_torsion
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a b : F.residueField⟦X⟧) (x : A)
    (hx : IsEqualCharacteristicLubinTateAmbientTorsion F t n x) :
    equalCharacteristicLubinTateAmbientBracket F ι t n (a * b) x =
      equalCharacteristicLubinTateAmbientBracket F ι t n a
        (equalCharacteristicLubinTateAmbientBracket F ι t n b x) := by
  induction n generalizing a b x with
  | zero =>
      simp [equalCharacteristicLubinTateAmbientBracket_apply]
  | succ n ih =>
      have hxpred :
          IsEqualCharacteristicLubinTateAmbientTorsion F t n
            (equalCharacteristicLubinTateAmbientPiEnd F t x) :=
        equalCharacteristicLubinTateAmbientPiEnd_torsion_pred F t n x hx
      have hcoeff :
          PowerSeries.coeff 0 (a * b) =
            PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
      calc
        equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) (a * b) x =
            ι (PowerSeries.coeff 0 (a * b)) * x +
              equalCharacteristicLubinTateAmbientBracket F ι t n
                (equalCharacteristicPowerSeriesTail (a * b))
                (equalCharacteristicLubinTateAmbientPiEnd F t x) :=
          equalCharacteristicLubinTateAmbientBracket_succ_apply
            F ι t n (a * b) x
        _ =
            ι (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) * x +
              equalCharacteristicLubinTateAmbientBracket F ι t n
                (PowerSeries.C (PowerSeries.coeff 0 a) *
                    equalCharacteristicPowerSeriesTail b +
                  equalCharacteristicPowerSeriesTail a * b)
                (equalCharacteristicLubinTateAmbientPiEnd F t x) := by
          rw [hcoeff, equalCharacteristicPowerSeriesTail_mul]
        _ =
            ι (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) * x +
              (equalCharacteristicLubinTateAmbientBracket F ι t n
                  (PowerSeries.C (PowerSeries.coeff 0 a) *
                    equalCharacteristicPowerSeriesTail b)
                  (equalCharacteristicLubinTateAmbientPiEnd F t x) +
                equalCharacteristicLubinTateAmbientBracket F ι t n
                  (equalCharacteristicPowerSeriesTail a * b)
                  (equalCharacteristicLubinTateAmbientPiEnd F t x)) := by
          congr 1
          exact congrArg
            (fun f : AddMonoid.End A ↦
              f (equalCharacteristicLubinTateAmbientPiEnd F t x))
            (equalCharacteristicLubinTateAmbientBracket_add F ι t n
              (PowerSeries.C (PowerSeries.coeff 0 a) *
                equalCharacteristicPowerSeriesTail b)
              (equalCharacteristicPowerSeriesTail a * b))
        _ =
            ι (PowerSeries.coeff 0 a * PowerSeries.coeff 0 b) * x +
              (ι (PowerSeries.coeff 0 a) *
                  equalCharacteristicLubinTateAmbientBracket F ι t n
                    (equalCharacteristicPowerSeriesTail b)
                    (equalCharacteristicLubinTateAmbientPiEnd F t x) +
                equalCharacteristicLubinTateAmbientBracket F ι t n
                  (equalCharacteristicPowerSeriesTail a)
                  (equalCharacteristicLubinTateAmbientBracket F ι t n b
                    (equalCharacteristicLubinTateAmbientPiEnd F t x))) := by
          rw [equalCharacteristicLubinTateAmbientBracket_C_mul_apply,
            ih (equalCharacteristicPowerSeriesTail a) b
              (equalCharacteristicLubinTateAmbientPiEnd F t x) hxpred]
        _ =
            ι (PowerSeries.coeff 0 a) *
              (ι (PowerSeries.coeff 0 b) * x +
                equalCharacteristicLubinTateAmbientBracket F ι t n
                  (equalCharacteristicPowerSeriesTail b)
                  (equalCharacteristicLubinTateAmbientPiEnd F t x)) +
              equalCharacteristicLubinTateAmbientBracket F ι t n
                (equalCharacteristicPowerSeriesTail a)
                (equalCharacteristicLubinTateAmbientBracket F ι t n b
                  (equalCharacteristicLubinTateAmbientPiEnd F t x)) := by
          rw [ι.map_mul]
          ring
        _ =
            ι (PowerSeries.coeff 0 a) *
              equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) b x +
              equalCharacteristicLubinTateAmbientBracket F ι t n
                (equalCharacteristicPowerSeriesTail a)
                (equalCharacteristicLubinTateAmbientPiEnd F t
                  (equalCharacteristicLubinTateAmbientBracket F ι t
                    (n + 1) b x)) := by
          rw [equalCharacteristicLubinTateAmbientPiEnd_bracket_succ_of_torsion
              F ι t n b x hx,
            equalCharacteristicLubinTateAmbientBracket_succ_apply]
        _ =
            equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) a
              (equalCharacteristicLubinTateAmbientBracket F ι t
                (n + 1) b x) :=
          (equalCharacteristicLubinTateAmbientBracket_succ_apply F ι t n a
            (equalCharacteristicLubinTateAmbientBracket F ι t
              (n + 1) b x)).symm

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.AmbientDivisionTorsion
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Ambient Lubin--Tate division groups

The kernel of the `n`-fold distinguished endomorphism in any ambient field is
stable under all truncated brackets.  Units of `κ⟦T⟧` therefore act on it by
actual additive automorphisms.  This is the version needed in the separable
closure, where the nonzero division points live.
-/

noncomputable section

open scoped PowerSeries LaurentSeries

universe u v w

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The level-`n` division group inside an ambient field. -/
noncomputable def equalCharacteristicLubinTateAmbientTorsionAddSubgroup
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t : A) (n : ℕ) : AddSubgroup A :=
  (equalCharacteristicLubinTateAmbientPiIterate F t n).ker

/-- States the theorem `mem_equalCharacteristicLubinTateAmbientTorsionAddSubgroup`. -/
@[simp]
theorem mem_equalCharacteristicLubinTateAmbientTorsionAddSubgroup
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (t : A) (n : ℕ) (x : A) :
    x ∈ equalCharacteristicLubinTateAmbientTorsionAddSubgroup F t n ↔
      IsEqualCharacteristicLubinTateAmbientTorsion F t n x :=
  Iff.rfl

/-- Every iterate of `e` commutes with every ambient bracket. -/
theorem equalCharacteristicLubinTateAmbientPiIterate_bracket
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (i n : ℕ) (a : F.residueField⟦X⟧) (x : A) :
    equalCharacteristicLubinTateAmbientPiIterate F t i
        (equalCharacteristicLubinTateAmbientBracket F ι t n a x) =
      equalCharacteristicLubinTateAmbientBracket F ι t n a
        (equalCharacteristicLubinTateAmbientPiIterate F t i x) := by
  induction i generalizing x with
  | zero =>
      simp [equalCharacteristicLubinTateAmbientPiIterate_zero]
  | succ i ih =>
      rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
        equalCharacteristicLubinTateAmbientPiEnd_bracket, ih,
        equalCharacteristicLubinTateAmbientPiIterate_succ]

/-- Every bracket preserves the ambient division group. -/
theorem equalCharacteristicLubinTateAmbientBracket_torsion
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧) (x : A)
    (hx : IsEqualCharacteristicLubinTateAmbientTorsion F t n x) :
    IsEqualCharacteristicLubinTateAmbientTorsion F t n
      (equalCharacteristicLubinTateAmbientBracket F ι t n a x) := by
  rw [IsEqualCharacteristicLubinTateAmbientTorsion,
    equalCharacteristicLubinTateAmbientPiIterate_bracket,
    hx, map_zero]

/-- The endomorphism of the ambient level-`n` division group induced by a
bracket. -/
noncomputable def equalCharacteristicLubinTateAmbientTorsionEnd
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧) :
    AddMonoid.End
      (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F t n) where
  toFun x :=
    ⟨equalCharacteristicLubinTateAmbientBracket F ι t n a x.1,
      equalCharacteristicLubinTateAmbientBracket_torsion
        F ι t n a x.1 x.2⟩
  map_zero' := by
    apply Subtype.ext
    exact (equalCharacteristicLubinTateAmbientBracket F ι t n a).map_zero
  map_add' x y := by
    apply Subtype.ext
    exact (equalCharacteristicLubinTateAmbientBracket F ι t n a).map_add
      x.1 y.1

/-- States the theorem `equalCharacteristicLubinTateAmbientTorsionEnd_apply`. -/
@[simp]
theorem equalCharacteristicLubinTateAmbientTorsionEnd_apply
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧)
    (x : equalCharacteristicLubinTateAmbientTorsionAddSubgroup F t n) :
    (equalCharacteristicLubinTateAmbientTorsionEnd F ι t n a x).1 =
      equalCharacteristicLubinTateAmbientBracket F ι t n a x.1 :=
  rfl

/-- The bracket of `1` fixes all ambient division points, also at level
zero. -/
theorem equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (x : A)
    (hx : IsEqualCharacteristicLubinTateAmbientTorsion F t n x) :
    equalCharacteristicLubinTateAmbientBracket F ι t n 1 x = x := by
  cases n with
  | zero =>
      have hx0 : x = 0 := by
        simpa [IsEqualCharacteristicLubinTateAmbientTorsion,
          equalCharacteristicLubinTateAmbientPiIterate_zero] using hx
      subst x
      exact (equalCharacteristicLubinTateAmbientBracket F ι t 0 1).map_zero
  | succ n =>
      have h := congrArg (fun f : AddMonoid.End A ↦ f x)
        (equalCharacteristicLubinTateAmbientBracket_C F ι t n 1)
      simpa [equalCharacteristicLubinTateAmbientCoefficientEnd_apply] using h

/-- A unit power series acts by an automorphism of every ambient division
group. -/
noncomputable def equalCharacteristicLubinTateAmbientTorsionUnitAut
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    AddEquiv
      (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F t n)
      (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F t n) where
  toFun := equalCharacteristicLubinTateAmbientTorsionEnd F ι t n
    (a : F.residueField⟦X⟧)
  invFun := equalCharacteristicLubinTateAmbientTorsionEnd F ι t n
    (↑(a⁻¹) : F.residueField⟦X⟧)
  left_inv x := by
    apply Subtype.ext
    change equalCharacteristicLubinTateAmbientBracket F ι t n
      (↑(a⁻¹) : F.residueField⟦X⟧)
        (equalCharacteristicLubinTateAmbientBracket F ι t n
          (a : F.residueField⟦X⟧) x.1) = x.1
    rw [← equalCharacteristicLubinTateAmbientBracket_mul_apply_of_torsion
      F ι t n (↑(a⁻¹) : F.residueField⟦X⟧)
        (a : F.residueField⟦X⟧) x.1 x.2]
    simpa using
      equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion
        F ι t n x.1 x.2
  right_inv x := by
    apply Subtype.ext
    change equalCharacteristicLubinTateAmbientBracket F ι t n
      (a : F.residueField⟦X⟧)
        (equalCharacteristicLubinTateAmbientBracket F ι t n
          (↑(a⁻¹) : F.residueField⟦X⟧) x.1) = x.1
    rw [← equalCharacteristicLubinTateAmbientBracket_mul_apply_of_torsion
      F ι t n (a : F.residueField⟦X⟧)
        (↑(a⁻¹) : F.residueField⟦X⟧) x.1 x.2]
    simpa using
      equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion
        F ι t n x.1 x.2
  map_add' x y :=
    (equalCharacteristicLubinTateAmbientTorsionEnd F ι t n
      (a : F.residueField⟦X⟧)).map_add x y

/-- States the theorem `equalCharacteristicLubinTateAmbientTorsionUnitAut_apply`. -/
@[simp]
theorem equalCharacteristicLubinTateAmbientTorsionUnitAut_apply
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧ˣ)
    (x : equalCharacteristicLubinTateAmbientTorsionAddSubgroup F t n) :
    (equalCharacteristicLubinTateAmbientTorsionUnitAut F ι t n a x).1 =
      equalCharacteristicLubinTateAmbientBracket F ι t n
        (a : F.residueField⟦X⟧) x.1 :=
  rfl

/-- Equality of the first `n` coefficients makes two ambient brackets
equal. -/
theorem equalCharacteristicLubinTateAmbientBracket_eq_of_coeff_eq
    (F : LocalField.{u, v} K)
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a b : F.residueField⟦X⟧)
    (hab : ∀ i < n, PowerSeries.coeff i a = PowerSeries.coeff i b) :
    equalCharacteristicLubinTateAmbientBracket F ι t n a =
      equalCharacteristicLubinTateAmbientBracket F ι t n b := by
  apply AddMonoidHom.ext
  intro x
  change
    equalCharacteristicLubinTateAmbientBracket F ι t n a x =
      equalCharacteristicLubinTateAmbientBracket F ι t n b x
  rw [equalCharacteristicLubinTateAmbientBracket_apply,
    equalCharacteristicLubinTateAmbientBracket_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hab i (Finset.mem_range.mp hi)]

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.DivisionPolynomial
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The uniformizer norm identity: equal-characteristic Lubin--Tate division polynomials

Let `P(Y)=Y^q+TY`.  Its `n`-fold compositional iterate has degree `q^n`.
The polynomial

`Q_(n+1)(Y) = P^[n](Y)^(q-1) + T`

cuts out the primitive level-`n+1` division points.  Here we construct these
polynomials over `κ((T))`, prove the degree calculation, and choose an actual
primitive root in the separable closure.
-/

noncomputable section

open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

 instance equalCharacteristicDivisionBaseCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] :
    CharP F.residueField⸨X⸩ F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap F.residueField F.residueField⸨X⸩).injective
    F.residueCharacteristic

 instance equalCharacteristicDivisionClosureCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] :
    CharP (SeparableClosure F.residueField⸨X⸩)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap F.residueField⸨X⸩
      (SeparableClosure F.residueField⸨X⸩)).injective
    F.residueCharacteristic

/-- The base Lubin--Tate polynomial `Y^q + TY` over `κ((T))`. -/
noncomputable def equalCharacteristicLubinTatePiPolynomial
    (F : LocalField.{u, v} K) :
    Polynomial F.residueField⸨X⸩ :=
  Polynomial.X ^ Nat.card F.residueField +
    Polynomial.C (equalCharacteristicLaurentUniformizer F) * Polynomial.X

/-- The Laurent-series parameter `T` is nonzero. -/
theorem equalCharacteristicLaurentUniformizer_ne_zero
    (F : LocalField.{u, v} K) :
    equalCharacteristicLaurentUniformizer F ≠ 0 := by
  rw [equalCharacteristicLaurentUniformizer]
  change HahnSeries.ofPowerSeries ℤ F.residueField PowerSeries.X ≠ 0
  intro hX
  apply (PowerSeries.X_ne_zero (R := F.residueField))
  apply (HahnSeries.ofPowerSeries_injective
    (Γ := ℤ) (R := F.residueField))
  simpa only [map_zero] using hX

/-- The base Lubin--Tate polynomial has degree `q`. -/
theorem equalCharacteristicLubinTatePiPolynomial_natDegree
    (F : LocalField.{u, v} K) :
    (equalCharacteristicLubinTatePiPolynomial F).natDegree =
      Nat.card F.residueField := by
  rw [equalCharacteristicLubinTatePiPolynomial]
  calc
    (Polynomial.X ^ Nat.card F.residueField +
        Polynomial.C (equalCharacteristicLaurentUniformizer F) *
          Polynomial.X).natDegree =
        (Polynomial.X ^ Nat.card F.residueField).natDegree :=
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by
        rw [Polynomial.natDegree_X_pow,
          Polynomial.natDegree_C_mul_X _
            (equalCharacteristicLaurentUniformizer_ne_zero F)]
        exact (Finite.one_lt_card : 1 < Nat.card F.residueField))
    _ = Nat.card F.residueField := Polynomial.natDegree_X_pow _

/-- The `n`-fold compositional iterate of the base Lubin--Tate polynomial,
starting from `Y`. -/
noncomputable def equalCharacteristicLubinTatePiPolynomialIterate
    (F : LocalField.{u, v} K) (n : ℕ) :
    Polynomial F.residueField⸨X⸩ :=
  (equalCharacteristicLubinTatePiPolynomial F).comp^[n] Polynomial.X

/-- The `n`-fold iterate has degree `q^n`. -/
theorem equalCharacteristicLubinTatePiPolynomialIterate_natDegree
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTatePiPolynomialIterate F n).natDegree =
      Nat.card F.residueField ^ n := by
  rw [equalCharacteristicLubinTatePiPolynomialIterate,
    Polynomial.natDegree_iterate_comp,
    equalCharacteristicLubinTatePiPolynomial_natDegree,
    Polynomial.natDegree_X, mul_one]

/-- The polynomial whose roots are exactly the primitive level-`n+1`
division points. -/
noncomputable def equalCharacteristicLubinTatePrimitivePolynomial
    (F : LocalField.{u, v} K) (n : ℕ) :
    Polynomial F.residueField⸨X⸩ :=
  equalCharacteristicLubinTatePiPolynomialIterate F n ^
      (Nat.card F.residueField - 1) +
    Polynomial.C (equalCharacteristicLaurentUniformizer F)

/-- The primitive level-`n+1` polynomial has the expected positive degree
`(q-1)q^n`. -/
theorem equalCharacteristicLubinTatePrimitivePolynomial_natDegree
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTatePrimitivePolynomial F n).natDegree =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  rw [equalCharacteristicLubinTatePrimitivePolynomial]
  have hpos :
      0 < (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n :=
    Nat.mul_pos (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_pow,
      equalCharacteristicLubinTatePiPolynomialIterate_natDegree]
  · rw [Polynomial.natDegree_pow,
      equalCharacteristicLubinTatePiPolynomialIterate_natDegree,
      Polynomial.natDegree_C]
    exact hpos

/-- Evaluation of the base polynomial in any ambient field is the ambient
distinguished endomorphism. -/
theorem equalCharacteristicLubinTatePiPolynomial_eval₂
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A) (x : A) :
    Polynomial.eval₂ φ x (equalCharacteristicLubinTatePiPolynomial F) =
      equalCharacteristicLubinTateAmbientPiEnd F
        (φ (equalCharacteristicLaurentUniformizer F)) x := by
  simp [equalCharacteristicLubinTatePiPolynomial,
    equalCharacteristicLubinTateAmbientPiEnd_apply]

/-- The additive-endomorphism iterate agrees with ordinary function
iteration. -/
theorem equalCharacteristicLubinTateAmbientPiIterate_eq_function_iterate
    (F : LocalField.{u, v} K)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (t : A) (n : ℕ) (x : A) :
    equalCharacteristicLubinTateAmbientPiIterate F t n x =
      (fun y : A ↦ equalCharacteristicLubinTateAmbientPiEnd F t y)^[n] x := by
  induction n generalizing x with
  | zero => simp [equalCharacteristicLubinTateAmbientPiIterate_zero]
  | succ n ih =>
      rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
        Function.iterate_succ_apply, ih]

/-- Evaluation of the compositional division polynomial is the actual
ambient iterate of `e`. -/
theorem equalCharacteristicLubinTatePiPolynomialIterate_eval₂
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A) (n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (equalCharacteristicLubinTatePiPolynomialIterate F n) =
      equalCharacteristicLubinTateAmbientPiIterate F
        (φ (equalCharacteristicLaurentUniformizer F)) n x := by
  have hfun :
      (fun y : A ↦ Polynomial.eval₂ φ y
        (equalCharacteristicLubinTatePiPolynomial F)) =
      (fun y : A ↦ equalCharacteristicLubinTateAmbientPiEnd F
        (φ (equalCharacteristicLaurentUniformizer F)) y) := by
    funext y
    exact equalCharacteristicLubinTatePiPolynomial_eval₂ F φ y
  calc
    Polynomial.eval₂ φ x
        (equalCharacteristicLubinTatePiPolynomialIterate F n) =
        (fun y : A ↦ Polynomial.eval₂ φ y
          (equalCharacteristicLubinTatePiPolynomial F))^[n] x := by
      rw [equalCharacteristicLubinTatePiPolynomialIterate,
        Polynomial.iterate_comp_eval₂, Polynomial.eval₂_X]
    _ =
        (fun y : A ↦ equalCharacteristicLubinTateAmbientPiEnd F
          (φ (equalCharacteristicLaurentUniformizer F)) y)^[n] x := by
      exact congrArg (fun f : A → A ↦ f^[n] x) hfun
    _ = equalCharacteristicLubinTateAmbientPiIterate F
        (φ (equalCharacteristicLaurentUniformizer F)) n x :=
      (equalCharacteristicLubinTateAmbientPiIterate_eq_function_iterate
        F (φ (equalCharacteristicLaurentUniformizer F)) n x).symm

/-- The residue-field cardinality is zero in the Laurent-series base field. -/
theorem residueField_natCard_cast_eq_zero
    (F : LocalField.{u, v} K) :
    (Nat.card F.residueField : F.residueField⸨X⸩) = 0 := by
  let := Fintype.ofFinite F.residueField
  rw [Nat.card_eq_fintype_card]
  rw [← map_natCast
      (algebraMap F.residueField F.residueField⸨X⸩)
      (Fintype.card F.residueField),
    Nat.cast_card_eq_zero F.residueField, map_zero]

/-- The derivative of `Y^q+TY` is the nonzero constant `T`. -/
theorem equalCharacteristicLubinTatePiPolynomial_derivative
    (F : LocalField.{u, v} K) :
    (equalCharacteristicLubinTatePiPolynomial F).derivative =
      Polynomial.C (equalCharacteristicLaurentUniformizer F) := by
  simp [equalCharacteristicLubinTatePiPolynomial,
    Polynomial.derivative_pow, residueField_natCard_cast_eq_zero F]

/-- Recursive description of the compositional iterates. -/
theorem equalCharacteristicLubinTatePiPolynomialIterate_succ
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTatePiPolynomialIterate F (n + 1) =
      (equalCharacteristicLubinTatePiPolynomial F).comp
        (equalCharacteristicLubinTatePiPolynomialIterate F n) := by
  rw [equalCharacteristicLubinTatePiPolynomialIterate,
    Function.iterate_succ_apply']
  rfl

/-- The derivative of the `n`-fold division polynomial is the nonzero
constant `T^n`. -/
theorem equalCharacteristicLubinTatePiPolynomialIterate_derivative
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTatePiPolynomialIterate F n).derivative =
      Polynomial.C (equalCharacteristicLaurentUniformizer F ^ n) := by
  induction n with
  | zero =>
      simp [equalCharacteristicLubinTatePiPolynomialIterate]
  | succ n ih =>
      rw [equalCharacteristicLubinTatePiPolynomialIterate_succ,
        Polynomial.derivative_comp, ih,
        equalCharacteristicLubinTatePiPolynomial_derivative]
      simp [pow_succ]

/-- Every iterated division polynomial is separable. -/
theorem equalCharacteristicLubinTatePiPolynomialIterate_separable
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTatePiPolynomialIterate F n).Separable := by
  rw [Polynomial.separable_def']
  refine ⟨0,
    Polynomial.C ((equalCharacteristicLaurentUniformizer F ^ n)⁻¹), ?_⟩
  rw [equalCharacteristicLubinTatePiPolynomialIterate_derivative]
  simp only [zero_mul, zero_add]
  rw [← map_mul,
    inv_mul_cancel₀ (pow_ne_zero n
      (equalCharacteristicLaurentUniformizer_ne_zero F)), map_one]

/-- The next division polynomial factors as the preceding one times the
primitive factor. -/
theorem equalCharacteristicLubinTatePiPolynomialIterate_succ_factor
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTatePiPolynomialIterate F (n + 1) =
      equalCharacteristicLubinTatePiPolynomialIterate F n *
        equalCharacteristicLubinTatePrimitivePolynomial F n := by
  have hq : Nat.card F.residueField ≠ 0 :=
    ne_of_gt (Nat.zero_lt_one.trans
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
  rw [equalCharacteristicLubinTatePiPolynomialIterate_succ,
    equalCharacteristicLubinTatePiPolynomial,
    equalCharacteristicLubinTatePrimitivePolynomial]
  simp only [Polynomial.add_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp]
  rw [← pow_sub_one_mul hq]
  ring

/-- The primitive factor is separable because it divides the next separable
division polynomial. -/
theorem equalCharacteristicLubinTatePrimitivePolynomial_separable
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTatePrimitivePolynomial F n).Separable := by
  apply Polynomial.Separable.of_dvd
    (equalCharacteristicLubinTatePiPolynomialIterate_separable F (n + 1))
  exact ⟨equalCharacteristicLubinTatePiPolynomialIterate F n,
    by simpa [mul_comm] using
      (equalCharacteristicLubinTatePiPolynomialIterate_succ_factor F n)⟩

/-- The canonical base embedding into the chosen separable closure. -/
noncomputable def equalCharacteristicSeparableBaseHom
    (F : LocalField.{u, v} K) :
    F.residueField⸨X⸩ →+* SeparableClosure F.residueField⸨X⸩ where
  toFun x :=
    ⟨algebraMap F.residueField⸨X⸩
        (AlgebraicClosure F.residueField⸨X⸩) x,
      (separableClosure F.residueField⸨X⸩
        (AlgebraicClosure F.residueField⸨X⸩)).algebraMap_mem x⟩
  map_zero' := by
    apply Subtype.ext
    exact (algebraMap F.residueField⸨X⸩
      (AlgebraicClosure F.residueField⸨X⸩)).map_zero
  map_one' := by
    apply Subtype.ext
    exact (algebraMap F.residueField⸨X⸩
      (AlgebraicClosure F.residueField⸨X⸩)).map_one
  map_add' x y := by
    apply Subtype.ext
    exact (algebraMap F.residueField⸨X⸩
      (AlgebraicClosure F.residueField⸨X⸩)).map_add x y
  map_mul' x y := by
    apply Subtype.ext
    exact (algebraMap F.residueField⸨X⸩
      (AlgebraicClosure F.residueField⸨X⸩)).map_mul x y

/-- The coefficient embedding of the residue field into the chosen
separable closure of `κ((T))`. -/
noncomputable def equalCharacteristicSeparableCoefficientHom
    (F : LocalField.{u, v} K) :
    F.residueField →+* SeparableClosure F.residueField⸨X⸩ :=
  (equalCharacteristicSeparableBaseHom F).comp
    (algebraMap F.residueField F.residueField⸨X⸩)

/-- The image of `T` in the chosen separable closure. -/
noncomputable def equalCharacteristicSeparableUniformizer
    (F : LocalField.{u, v} K) :
    SeparableClosure F.residueField⸨X⸩ :=
  equalCharacteristicSeparableBaseHom F
      (equalCharacteristicLaurentUniformizer F)

/-- A primitive level-`n+1` division polynomial has a root in the separable
closure.  Separability of this polynomial is established below before the
root is used to define the level field. -/
theorem exists_equalCharacteristicLubinTatePrimitivePolynomial_root
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    ∃ x : SeparableClosure F.residueField⸨X⸩,
      ((equalCharacteristicLubinTatePrimitivePolynomial F n).map
        (equalCharacteristicSeparableBaseHom F)).IsRoot x := by
  let φ := equalCharacteristicSeparableBaseHom F
  let Q := equalCharacteristicLubinTatePrimitivePolynomial F n
  have hnat : 0 < (Q.map φ).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective φ.injective,
      equalCharacteristicLubinTatePrimitivePolynomial_natDegree]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  have hdeg : (Q.map φ).degree ≠ 0 := by
    exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hnat)
  have hsep : (Q.map φ).Separable :=
    (equalCharacteristicLubinTatePrimitivePolynomial_separable F n).map
  exact IsSepClosed.exists_root (Q.map φ) hdeg hsep

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.PrimitiveIrreducible
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The uniformizer norm identity: irreducibility of the equal-characteristic primitive polynomial

The primitive level-`n+1` polynomial is lifted from `κ((T))` to `κ[[T]]`.
Modulo `T` this lift is the single monomial `Y ^ ((q - 1) * q ^ n)`, while
its constant coefficient is exactly `T`.  It is therefore Eisenstein at
`(T)`, and Gauss's lemma gives irreducibility over `κ((T))`.
-/

noncomputable section

open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The integral lift `Y ^ q + T * Y` of the equal-characteristic
Lubin--Tate polynomial. -/
noncomputable def equalCharacteristicLubinTateIntegralPiPolynomial
    (F : LocalField.{u, v} K) :
    Polynomial F.residueField⟦X⟧ :=
  Polynomial.X ^ Nat.card F.residueField +
    Polynomial.C (PowerSeries.X : F.residueField⟦X⟧) * Polynomial.X

/-- The integral Lubin–Tate `π`-polynomial is monic. -/
theorem equalCharacteristicLubinTateIntegralPiPolynomial_monic
    (F : LocalField.{u, v} K) :
    (equalCharacteristicLubinTateIntegralPiPolynomial F).Monic := by
  rw [equalCharacteristicLubinTateIntegralPiPolynomial]
  refine (Polynomial.monic_X_pow _).add_of_left ?_
  rw [Polynomial.degree_C_mul_X (PowerSeries.X_ne_zero),
    Polynomial.degree_X_pow]
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- The integral Lubin–Tate `π`-polynomial has degree equal to the residue-field cardinality. -/
theorem equalCharacteristicLubinTateIntegralPiPolynomial_natDegree
    (F : LocalField.{u, v} K) :
    (equalCharacteristicLubinTateIntegralPiPolynomial F).natDegree =
      Nat.card F.residueField := by
  rw [equalCharacteristicLubinTateIntegralPiPolynomial]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow _
  · rw [Polynomial.natDegree_X_pow,
      Polynomial.natDegree_C_mul_X _ (PowerSeries.X_ne_zero)]
    exact (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- The compositional division polynomial over `κ[[T]]`. -/
noncomputable def equalCharacteristicLubinTateIntegralPiPolynomialIterate
    (F : LocalField.{u, v} K) (n : ℕ) :
    Polynomial F.residueField⟦X⟧ :=
  (equalCharacteristicLubinTateIntegralPiPolynomial F).comp^[n] Polynomial.X

/-- The `n`-fold integral `π`-iterate has degree `q ^ n`. -/
theorem equalCharacteristicLubinTateIntegralPiPolynomialIterate_natDegree
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPiPolynomialIterate F n).natDegree =
      Nat.card F.residueField ^ n := by
  rw [equalCharacteristicLubinTateIntegralPiPolynomialIterate,
    Polynomial.natDegree_iterate_comp,
    equalCharacteristicLubinTateIntegralPiPolynomial_natDegree,
    Polynomial.natDegree_X, mul_one]

/-- A successor integral `π`-iterate is obtained by one further composition. -/
theorem equalCharacteristicLubinTateIntegralPiPolynomialIterate_succ
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTateIntegralPiPolynomialIterate F (n + 1) =
      (equalCharacteristicLubinTateIntegralPiPolynomial F).comp
        (equalCharacteristicLubinTateIntegralPiPolynomialIterate F n) := by
  rw [equalCharacteristicLubinTateIntegralPiPolynomialIterate,
    Function.iterate_succ_apply']
  rfl

/-- Every iterate of the integral Lubin–Tate `π`-polynomial is monic. -/
theorem equalCharacteristicLubinTateIntegralPiPolynomialIterate_monic
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPiPolynomialIterate F n).Monic := by
  induction n with
  | zero => simp [equalCharacteristicLubinTateIntegralPiPolynomialIterate]
  | succ n ih =>
      rw [equalCharacteristicLubinTateIntegralPiPolynomialIterate_succ]
      exact (equalCharacteristicLubinTateIntegralPiPolynomial_monic F).comp ih
        (by
          rw [equalCharacteristicLubinTateIntegralPiPolynomialIterate_natDegree]
          exact pow_ne_zero n (ne_of_gt
            (Nat.zero_lt_one.trans
              (Finite.one_lt_card : 1 < Nat.card F.residueField))))

/-- Base change carries the integral `π`-polynomial to the Laurent-field `π`-polynomial. -/
theorem equalCharacteristicLubinTateIntegralPiPolynomial_map
    (F : LocalField.{u, v} K) :
    (equalCharacteristicLubinTateIntegralPiPolynomial F).map
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩) =
      equalCharacteristicLubinTatePiPolynomial F := by
  simp [equalCharacteristicLubinTateIntegralPiPolynomial,
    equalCharacteristicLubinTatePiPolynomial,
    equalCharacteristicLaurentUniformizer]

/-- Base change commutes with iteration of the integral `π`-polynomial. -/
theorem equalCharacteristicLubinTateIntegralPiPolynomialIterate_map
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPiPolynomialIterate F n).map
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩) =
      equalCharacteristicLubinTatePiPolynomialIterate F n := by
  induction n with
  | zero =>
      simp [equalCharacteristicLubinTateIntegralPiPolynomialIterate,
        equalCharacteristicLubinTatePiPolynomialIterate]
  | succ n ih =>
      rw [equalCharacteristicLubinTateIntegralPiPolynomialIterate_succ,
        equalCharacteristicLubinTatePiPolynomialIterate_succ,
        Polynomial.map_comp,
        equalCharacteristicLubinTateIntegralPiPolynomial_map, ih]

/-- Reducing coefficients sends the integral `π`-polynomial to `X ^ q`. -/
theorem equalCharacteristicLubinTateIntegralPiPolynomial_map_constantCoeff
    (F : LocalField.{u, v} K) :
    (equalCharacteristicLubinTateIntegralPiPolynomial F).map
        (PowerSeries.constantCoeff (R := F.residueField)) =
      Polynomial.X ^ Nat.card F.residueField := by
  simp [equalCharacteristicLubinTateIntegralPiPolynomial]

/-- Reducing coefficients sends the `n`-fold integral `π`-iterate to `X ^ (q ^ n)`. -/
theorem equalCharacteristicLubinTateIntegralPiPolynomialIterate_map_constantCoeff
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPiPolynomialIterate F n).map
        (PowerSeries.constantCoeff (R := F.residueField)) =
      Polynomial.X ^ (Nat.card F.residueField ^ n) := by
  induction n with
  | zero =>
      simp [equalCharacteristicLubinTateIntegralPiPolynomialIterate]
  | succ n ih =>
      rw [equalCharacteristicLubinTateIntegralPiPolynomialIterate_succ,
        Polynomial.map_comp,
        equalCharacteristicLubinTateIntegralPiPolynomial_map_constantCoeff,
        ih]
      simp [← pow_mul, pow_succ]

/-- Every integral `π`-iterate vanishes at zero. -/
theorem equalCharacteristicLubinTateIntegralPiPolynomialIterate_eval_zero
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPiPolynomialIterate F n).eval 0 = 0 := by
  induction n with
  | zero =>
      simp [equalCharacteristicLubinTateIntegralPiPolynomialIterate]
  | succ n ih =>
      rw [equalCharacteristicLubinTateIntegralPiPolynomialIterate_succ,
        Polynomial.eval_comp, ih]
      simp [equalCharacteristicLubinTateIntegralPiPolynomial,
        ne_of_gt (Nat.zero_lt_one.trans
          (Finite.one_lt_card : 1 < Nat.card F.residueField))]

/-- The integral lift of the primitive level-`n+1` polynomial. -/
noncomputable def equalCharacteristicLubinTateIntegralPrimitivePolynomial
    (F : LocalField.{u, v} K) (n : ℕ) :
    Polynomial F.residueField⟦X⟧ :=
  equalCharacteristicLubinTateIntegralPiPolynomialIterate F n ^
      (Nat.card F.residueField - 1) +
    Polynomial.C (PowerSeries.X : F.residueField⟦X⟧)

/-- The integral primitive polynomial has degree `(q - 1) * q ^ n`. -/
theorem equalCharacteristicLubinTateIntegralPrimitivePolynomial_natDegree
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPrimitivePolynomial F n).natDegree =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  rw [equalCharacteristicLubinTateIntegralPrimitivePolynomial]
  have hpos :
      0 < (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n :=
    Nat.mul_pos (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_pow,
      equalCharacteristicLubinTateIntegralPiPolynomialIterate_natDegree]
  · rw [Polynomial.natDegree_pow,
      equalCharacteristicLubinTateIntegralPiPolynomialIterate_natDegree,
      Polynomial.natDegree_C]
    exact hpos

/-- The integral primitive polynomial is monic. -/
theorem equalCharacteristicLubinTateIntegralPrimitivePolynomial_monic
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPrimitivePolynomial F n).Monic := by
  rw [equalCharacteristicLubinTateIntegralPrimitivePolynomial]
  let A := equalCharacteristicLubinTateIntegralPiPolynomialIterate F n
  have hA : A.Monic :=
    equalCharacteristicLubinTateIntegralPiPolynomialIterate_monic F n
  have hmain : (A ^ (Nat.card F.residueField - 1)).Monic :=
    hA.pow _
  refine hmain.add_of_left ?_
  rw [Polynomial.degree_C (PowerSeries.X_ne_zero),
    Polynomial.degree_eq_natDegree hmain.ne_zero,
    Polynomial.natDegree_pow,
    equalCharacteristicLubinTateIntegralPiPolynomialIterate_natDegree]
  exact_mod_cast Nat.mul_pos
    (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (Nat.pow_pos Nat.card_pos)

/-- Base change carries the integral primitive polynomial to its Laurent-field counterpart. -/
theorem equalCharacteristicLubinTateIntegralPrimitivePolynomial_map
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPrimitivePolynomial F n).map
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩) =
      equalCharacteristicLubinTatePrimitivePolynomial F n := by
  simp [equalCharacteristicLubinTateIntegralPrimitivePolynomial,
    equalCharacteristicLubinTatePrimitivePolynomial,
    equalCharacteristicLubinTateIntegralPiPolynomialIterate_map,
    equalCharacteristicLaurentUniformizer]

/-- Reducing the integral primitive polynomial yields its leading monomial. -/
theorem equalCharacteristicLubinTateIntegralPrimitivePolynomial_map_constantCoeff
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPrimitivePolynomial F n).map
        (PowerSeries.constantCoeff (R := F.residueField)) =
      Polynomial.X ^
        ((Nat.card F.residueField - 1) * Nat.card F.residueField ^ n) := by
  simp [equalCharacteristicLubinTateIntegralPrimitivePolynomial,
    equalCharacteristicLubinTateIntegralPiPolynomialIterate_map_constantCoeff,
    ← pow_mul, Nat.mul_comm]

/-- The integral primitive polynomial has constant coefficient `X`. -/
theorem equalCharacteristicLubinTateIntegralPrimitivePolynomial_coeff_zero
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPrimitivePolynomial F n).coeff 0 =
      (PowerSeries.X : F.residueField⟦X⟧) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [equalCharacteristicLubinTateIntegralPrimitivePolynomial,
    equalCharacteristicLubinTateIntegralPiPolynomialIterate_eval_zero,
    ne_of_gt (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))]

/-- The power-series parameter `X` does not lie in the square of its principal ideal. -/
theorem powerSeries_X_notMem_span_X_sq
    (k : Type*) [Field k] :
    (PowerSeries.X : k⟦X⟧) ∉
      (Ideal.span ({PowerSeries.X} : Set k⟦X⟧)) ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro h
  obtain ⟨a, ha⟩ := h
  have hunit : IsUnit (PowerSeries.X : k⟦X⟧) := by
    rw [isUnit_iff_dvd_one]
    refine ⟨a, ?_⟩
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := k))
    simpa [pow_two, mul_assoc] using ha.symm
  exact PowerSeries.X_prime.not_isUnit hunit

/-- The integral primitive polynomial is Eisenstein at `(T)`. -/
theorem equalCharacteristicLubinTateIntegralPrimitivePolynomial_isEisensteinAt
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTateIntegralPrimitivePolynomial F n).IsEisensteinAt
      (Ideal.span ({PowerSeries.X} : Set F.residueField⟦X⟧)) := by
  let Q := equalCharacteristicLubinTateIntegralPrimitivePolynomial F n
  let d := (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n
  have hmonic : Q.Monic :=
    equalCharacteristicLubinTateIntegralPrimitivePolynomial_monic F n
  refine hmonic.isEisensteinAt_of_mem_of_notMem
    PowerSeries.span_X_isPrime.ne_top ?_ ?_
  · intro i hi
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    have hcoeff :
        PowerSeries.constantCoeff
            ((equalCharacteristicLubinTateIntegralPrimitivePolynomial F n).coeff i) =
          (Polynomial.X ^ d : Polynomial F.residueField).coeff i := by
      simpa only [Polynomial.coeff_map, d] using
        congrArg (fun p : Polynomial F.residueField ↦ p.coeff i)
          (equalCharacteristicLubinTateIntegralPrimitivePolynomial_map_constantCoeff F n)
    have hid : i < d := by
      simpa [Q, d,
        equalCharacteristicLubinTateIntegralPrimitivePolynomial_natDegree] using hi
    simpa [d, Polynomial.coeff_X_pow, ne_of_lt hid] using hcoeff
  · rw [equalCharacteristicLubinTateIntegralPrimitivePolynomial_coeff_zero]
    exact powerSeries_X_notMem_span_X_sq F.residueField

/-- The integral primitive polynomial is irreducible by Eisenstein's criterion. -/
theorem equalCharacteristicLubinTateIntegralPrimitivePolynomial_irreducible
    (F : LocalField.{u, v} K) (n : ℕ) :
    Irreducible (equalCharacteristicLubinTateIntegralPrimitivePolynomial F n) := by
  apply (equalCharacteristicLubinTateIntegralPrimitivePolynomial_isEisensteinAt F n).irreducible
    PowerSeries.span_X_isPrime
    (equalCharacteristicLubinTateIntegralPrimitivePolynomial_monic F n).isPrimitive
  rw [equalCharacteristicLubinTateIntegralPrimitivePolynomial_natDegree]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (Nat.pow_pos Nat.card_pos)

/-- The primitive polynomial over `κ((T))` is monic. -/
theorem equalCharacteristicLubinTatePrimitivePolynomial_monic
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTatePrimitivePolynomial F n).Monic := by
  rw [← equalCharacteristicLubinTateIntegralPrimitivePolynomial_map]
  exact (equalCharacteristicLubinTateIntegralPrimitivePolynomial_monic F n).map _

/-- The primitive level-`n+1` polynomial over `κ((T))` is irreducible. -/
theorem equalCharacteristicLubinTatePrimitivePolynomial_irreducible
    (F : LocalField.{u, v} K) (n : ℕ) :
    Irreducible (equalCharacteristicLubinTatePrimitivePolynomial F n) := by
  have hmap :
      Irreducible
        ((equalCharacteristicLubinTateIntegralPrimitivePolynomial F n).map
          (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩)) :=
    (equalCharacteristicLubinTateIntegralPrimitivePolynomial_monic F n).irreducible_iff_irreducible_map_fraction_map.mp
      (equalCharacteristicLubinTateIntegralPrimitivePolynomial_irreducible F n)
  simpa [equalCharacteristicLubinTateIntegralPrimitivePolynomial_map] using hmap

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.PrimitiveTorsion
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The uniformizer norm identity: primitive equal-characteristic division points

The primitive factor `Q_(n+1)` constructed in the preceding file has roots
which are killed by the `(n+1)`-st Lubin--Tate iterate but not by the `n`-th
iterate.  This file chooses one such root in the fixed separable closure and
records that exact-level property.  No irreducibility or Galois assertion is
used here.
-/

noncomputable section

open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- A chosen root of the primitive level-`n+1` division polynomial in the
fixed separable closure of `κ((T))`. -/
noncomputable def chosenEqualCharacteristicLubinTatePrimitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) : SeparableClosure F.residueField⸨X⸩ :=
  Classical.choose
    (exists_equalCharacteristicLubinTatePrimitivePolynomial_root F n)

/-- The chosen primitive division point is a root of `Q_(n+1)`. -/
theorem chosenEqualCharacteristicLubinTatePrimitiveRoot_isRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    ((equalCharacteristicLubinTatePrimitivePolynomial F n).map
      (equalCharacteristicSeparableBaseHom F)).IsRoot
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) :=
  Classical.choose_spec
    (exists_equalCharacteristicLubinTatePrimitivePolynomial_root F n)

/-- Evaluation of `Q_(n+1)` is the defining primitive-division equation. -/
theorem equalCharacteristicLubinTatePrimitivePolynomial_eval₂
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A) (n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (equalCharacteristicLubinTatePrimitivePolynomial F n) =
      equalCharacteristicLubinTateAmbientPiIterate F
          (φ (equalCharacteristicLaurentUniformizer F)) n x ^
          (Nat.card F.residueField - 1) +
        φ (equalCharacteristicLaurentUniformizer F) := by
  rw [equalCharacteristicLubinTatePrimitivePolynomial,
    Polynomial.eval₂_add, Polynomial.eval₂_pow,
    equalCharacteristicLubinTatePiPolynomialIterate_eval₂,
    Polynomial.eval₂_C]

/-- The chosen root satisfies the primitive-division equation. -/
theorem chosenEqualCharacteristicLubinTatePrimitiveRoot_equation
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicSeparableUniformizer F) n
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) ^
          (Nat.card F.residueField - 1) +
      equalCharacteristicSeparableUniformizer F = 0 := by
  have hroot := chosenEqualCharacteristicLubinTatePrimitiveRoot_isRoot F n
  change Polynomial.eval
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
      ((equalCharacteristicLubinTatePrimitivePolynomial F n).map
        (equalCharacteristicSeparableBaseHom F)) = 0 at hroot
  rw [Polynomial.eval_map,
    equalCharacteristicLubinTatePrimitivePolynomial_eval₂] at hroot
  exact hroot

/-- A primitive level-`n+1` point is killed by the next division
polynomial. -/
theorem chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicSeparableUniformizer F) (n + 1)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) := by
  change equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicSeparableUniformizer F) (n + 1)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) = 0
  have hroot := chosenEqualCharacteristicLubinTatePrimitiveRoot_isRoot F n
  have hfactor := congrArg
    (Polynomial.eval₂ (equalCharacteristicSeparableBaseHom F)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n))
    (equalCharacteristicLubinTatePiPolynomialIterate_succ_factor F n)
  rw [Polynomial.eval₂_mul] at hfactor
  have hQ : Polynomial.eval₂ (equalCharacteristicSeparableBaseHom F)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
      (equalCharacteristicLubinTatePrimitivePolynomial F n) = 0 := by
    simpa [Polynomial.IsRoot, Polynomial.eval_map] using hroot
  rw [hQ, mul_zero] at hfactor
  rw [equalCharacteristicLubinTatePiPolynomialIterate_eval₂] at hfactor
  exact hfactor

/-- The chosen root is not already a level-`n` division point. -/
theorem chosenEqualCharacteristicLubinTatePrimitiveRoot_not_torsion_pred
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    ¬ IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicSeparableUniformizer F) n
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) := by
  intro hpred
  have heq := chosenEqualCharacteristicLubinTatePrimitiveRoot_equation F n
  rw [hpred, zero_pow, zero_add] at heq
  · apply equalCharacteristicLaurentUniformizer_ne_zero F
    apply (equalCharacteristicSeparableBaseHom F).injective
    simpa [equalCharacteristicSeparableUniformizer] using heq
  · exact Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- In particular, a primitive division point is nonzero. -/
theorem chosenEqualCharacteristicLubinTatePrimitiveRoot_ne_zero
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    chosenEqualCharacteristicLubinTatePrimitiveRoot F n ≠ 0 := by
  intro hzero
  apply chosenEqualCharacteristicLubinTatePrimitiveRoot_not_torsion_pred F n
  change equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicSeparableUniformizer F) n
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) = 0
  rw [hzero, map_zero]

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.LevelField
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The uniformizer norm identity: equal-characteristic Lubin--Tate level fields

The level-`n+1` field is the simple extension generated by a primitive
division point.  Eisenstein irreducibility identifies its minimal polynomial
with the primitive division polynomial and gives the exact degree
`(q - 1) q^n`.
-/

noncomputable section


open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The explicit base embedding used to choose division roots is the
canonical algebra map of the separable closure. -/
theorem equalCharacteristicSeparableBaseHom_eq_algebraMap
    (F : LocalField.{u, v} K) :
    equalCharacteristicSeparableBaseHom F =
      algebraMap F.residueField⸨X⸩
        (SeparableClosure F.residueField⸨X⸩) := by
  ext x
  rfl

/-- The simple extension generated by the chosen primitive level-`n+1`
division point. -/
@[reducible] noncomputable def equalCharacteristicLubinTateLevelField
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    IntermediateField F.residueField⸨X⸩
      (SeparableClosure F.residueField⸨X⸩) :=
  IntermediateField.adjoin F.residueField⸨X⸩
    {chosenEqualCharacteristicLubinTatePrimitiveRoot F n}

/-- The canonical base algebra on a Lubin--Tate level field.

Naming this structure lets downstream files install the intended algebra
locally without unfolding the separable-closure construction. -/
@[reducible] noncomputable def equalCharacteristicLubinTateLevelFieldAlgebra
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) := by
  change Algebra F.residueField⸨X⸩
    (IntermediateField.adjoin F.residueField⸨X⸩
      {chosenEqualCharacteristicLubinTatePrimitiveRoot F n})
  infer_instance

/-- Defines `equalCharacteristicLubinTateLevelFieldSMul`. -/
@[reducible] noncomputable def equalCharacteristicLubinTateLevelFieldSMul
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    SMul F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) := by
  change SMul F.residueField⸨X⸩
    (IntermediateField.adjoin F.residueField⸨X⸩
      {chosenEqualCharacteristicLubinTatePrimitiveRoot F n})
  infer_instance

/-- Defines `equalCharacteristicLubinTateLevelFieldModule`. -/
@[reducible] noncomputable def equalCharacteristicLubinTateLevelFieldModule
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Module F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) := by
  change Module F.residueField⸨X⸩
    (IntermediateField.adjoin F.residueField⸨X⸩
      {chosenEqualCharacteristicLubinTatePrimitiveRoot F n})
  infer_instance

/-- The primitive division point is integral over `κ((T))`. -/
theorem chosenEqualCharacteristicLubinTatePrimitiveRoot_isIntegral
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    IsIntegral F.residueField⸨X⸩
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) := by
  refine ⟨equalCharacteristicLubinTatePrimitivePolynomial F n,
    equalCharacteristicLubinTatePrimitivePolynomial_monic F n, ?_⟩
  rw [← equalCharacteristicSeparableBaseHom_eq_algebraMap]
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_isRoot F n)

/-- The Eisenstein primitive polynomial is exactly the minimal polynomial
of the chosen primitive division point. -/
theorem equalCharacteristicLubinTatePrimitivePolynomial_eq_minpoly
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTatePrimitivePolynomial F n =
      minpoly F.residueField⸨X⸩
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) := by
  apply minpoly.eq_of_irreducible_of_monic
    (equalCharacteristicLubinTatePrimitivePolynomial_irreducible F n)
    _
    (equalCharacteristicLubinTatePrimitivePolynomial_monic F n)
  rw [Polynomial.aeval_def,
    ← equalCharacteristicSeparableBaseHom_eq_algebraMap]
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_isRoot F n)

/-- Every equal-characteristic Lubin--Tate level field is finite over the
Laurent-series base. -/
theorem equalCharacteristicLubinTateLevelField_finiteDimensional
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) := by
  exact IntermediateField.adjoin.finiteDimensional
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_isIntegral F n)

/-- The exact degree of the primitive level-`n+1` extension. -/
theorem equalCharacteristicLubinTateLevelField_finrank
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Module.finrank F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelField F n) =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  change Module.finrank F.residueField⸨X⸩
      (IntermediateField.adjoin F.residueField⸨X⸩
        {chosenEqualCharacteristicLubinTatePrimitiveRoot F n}) = _
  rw [IntermediateField.adjoin.finrank
      (chosenEqualCharacteristicLubinTatePrimitiveRoot_isIntegral F n),
    ← equalCharacteristicLubinTatePrimitivePolynomial_eq_minpoly,
    equalCharacteristicLubinTatePrimitivePolynomial_natDegree]

end EqualCharacteristic
end LubinTate

end

end
