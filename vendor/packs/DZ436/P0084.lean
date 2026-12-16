-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0081
public import DZ436.P0082
public import DZ436.P0079
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.NumberTheory.Padics.RingHoms
public import DZ436.P0055
public import DZ436.P0072

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.Analytic.LogExpSeries.PrincipalUnitExp
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
/-!
Restricts the exponential series to deep additive ideals and shows that its values lie in the
corresponding principal-unit subgroups.
-/

open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology
noncomputable section

attribute [local instance] Classical.propDecidable

universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

/-- The exponential-series value, viewed as a first principal unit. -/
noncomputable def principalUnitExpSeriesOfWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1 := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  have hlt :
      v (expSeriesFieldOfWithZeroValuation v x hnK - 1) <
        (1 : WithZero (Multiplicative ℤ)) :=
    valuation_expSeriesField_sub_one_lt_one_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx hcomplete
  let a : F.valuationSubring :=
    ⟨expSeriesFieldOfWithZeroValuation v x hnK - 1,
      (CompleteDVF.mem_valuationSubring_iff F
        (expSeriesFieldOfWithZeroValuation v x hnK - 1)).2
        (by
          change v (expSeriesFieldOfWithZeroValuation v x hnK - 1) ≤ 1
          exact le_of_lt hlt)⟩
  have ha : a ∈ F.maximalIdeal ^ 1 := by
    have ha0 : a ∈ F.maximalIdeal := by
      rw [CompleteDVF.mem_maximalIdeal_iff]
      change v (expSeriesFieldOfWithZeroValuation v x hnK - 1) < 1
      exact hlt
    simpa [pow_one] using ha0
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup
      F (n := 1) le_rfl a ha

/-- Sharp ramified endpoint form of the exponential: if `a ∈ m^n` and
`n > e/(p-1)`, then `Exp(a)` is a principal unit in `U^n`. -/
noncomputable def principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let x : K := ((a : F.valuationSubring) : K)
  have hxthreshold :
      ∀ hx : x ≠ 0,
        (e : ℚ) / ((p : ℚ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ) := by
    intro hx
    have hge :
        (n : ℤ) ≤
          (ofWithZeroValuation v).val (Units.mk0 x hx) := by
      simpa [F, x] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n
          (a := (a : F.valuationSubring)) a.property hx
    exact lt_of_lt_of_le hlevel (by exact_mod_cast hge)
  have hbLe :
      v (expSeriesFieldOfWithZeroValuation v x hnK - 1) ≤
        (1 : WithZero (Multiplicative ℤ)) := by
    by_cases hx : x = 0
    · simp [x, hx]
    · have hv :
          v (expSeriesFieldOfWithZeroValuation v x hnK - 1) = v x :=
        valuation_expSeriesField_sub_one_eq_self_ofWithZeroValuation_scaled_of_threshold
          (v := v) (p := p) e (x := x) hx hnK hnval
          (hxthreshold hx) hcomplete
      have hxInt : v x ≤ (1 : WithZero (Multiplicative ℤ)) := by
        have hxMem : x ∈ F.valuation.valuationSubring := by
          change ((a : F.valuationSubring) : K) ∈ F.valuation.valuationSubring
          exact (a : F.valuationSubring).property
        have hxBound := (CompleteDVF.mem_valuationSubring_iff F x).1 hxMem
        change v x ≤ 1 at hxBound
        exact hxBound
      simpa [hv] using hxInt
  let b : F.valuationSubring :=
    ⟨expSeriesFieldOfWithZeroValuation v x hnK - 1,
      (CompleteDVF.mem_valuationSubring_iff F
        (expSeriesFieldOfWithZeroValuation v x hnK - 1)).2
        (by
          change v (expSeriesFieldOfWithZeroValuation v x hnK - 1) ≤ 1
          exact hbLe)⟩
  have hbmem : b ∈ F.maximalIdeal ^ n := by
    apply
      mem_maximalIdeal_pow_ofWithZeroValuation_val_ge
        (v := v) (π := π) hπ hπval n b
    intro hbne
    by_cases hx : x = 0
    · have hbzero : (b : K) = 0 := by
        simp [b, x, hx]
      exact False.elim (hbne hbzero)
    · have hv :
          v (b : K) = v x := by
        simpa [b] using
          valuation_expSeriesField_sub_one_eq_self_ofWithZeroValuation_scaled_of_threshold
            (v := v) (p := p) e (x := x) hx hnK hnval
            (hxthreshold hx) hcomplete
      have hge :
          (n : ℤ) ≤
            (ofWithZeroValuation v).val (Units.mk0 x hx) := by
        simpa [F, x] using
          ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
            (v := v) (π := π) hπ hπval n
            (a := (a : F.valuationSubring)) a.property hx
      have hvaleq :
          (ofWithZeroValuation v).val (Units.mk0 (b : K) hbne) =
            (ofWithZeroValuation v).val (Units.mk0 x hx) := by
        simp [ofWithZeroValuation_val, hv]
      rw [hvaleq]
      exact hge
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup
      F hn b hbmem

/--
The underlying field value of the scaled exponential-series principal unit is the corresponding
field exponential series.
-/
@[simp] theorem principalUnitExpSeries_maximalIdealPow_val_ofWithZeroValuationScaled
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
    ((((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnK hnval hcomplete a : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n) :
        F.valuationSubringˣ) : F.valuationSubring) : K) =
      expSeriesFieldOfWithZeroValuation v
        (((a : F.valuationSubring) : K)) hnK := by
  simp [principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled]

/-- Scaled principal-unit exponential additivity on the sharp convergence threshold:
`Exp(a+b)=Exp(a)Exp(b)` for `a,b ∈ m^n`. -/
theorem principalUnitExpSeries_maximalIdealPow_add_eq_mul_ofWithZeroValuationScaled
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a b :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnK hnval hcomplete (a + b) =
      principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnK hnval hcomplete a *
        principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnK hnval hcomplete b := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let x : K := ((a : F.valuationSubring) : K)
  let y : K := ((b : F.valuationSubring) : K)
  have hlevelR : (e : ℝ) / ((p : ℝ) - 1) < (n : ℝ) := by
    exact_mod_cast hlevel
  have hxthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ) := by
    intro hx
    have hge :
        (n : ℤ) ≤
          (ofWithZeroValuation v).val (Units.mk0 x hx) := by
      simpa [F, x] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n
          (a := (a : F.valuationSubring)) a.property hx
    exact lt_of_lt_of_le hlevelR (by exact_mod_cast hge)
  have hythreshold : ∀ hy : y ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 y hy) : ℝ) := by
    intro hy
    have hge :
        (n : ℤ) ≤
          (ofWithZeroValuation v).val (Units.mk0 y hy) := by
      simpa [F, y] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n
          (a := (b : F.valuationSubring)) b.property hy
    exact lt_of_lt_of_le hlevelR (by exact_mod_cast hge)
  have hfield :
      expSeriesFieldOfWithZeroValuation v (x + y) hnK =
        expSeriesFieldOfWithZeroValuation v x hnK *
          expSeriesFieldOfWithZeroValuation v y hnK :=
    expSeriesField_add_eq_mul_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x y hnK hnval hxthreshold hythreshold
      hcomplete
  apply Subtype.ext
  apply Units.ext
  apply Subtype.ext
  simpa [F, x, y] using hfield

/-- The additive parameter `x = u - 1` attached to a first principal unit. -/
noncomputable def principalUnitSubOneOfWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) : K :=
  (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
      (completeDVFOfWithZeroValuation v).valuationSubring) : K) - 1

/--
Establishes the identity `principalUnitSubOneOfWithZeroValuation v
(principalUnitExpSeriesOfWithZeroValuation (v := v) (p := p) x hnK hnval hvx hcomplete) =
expSeriesFieldOfWithZeroValuation v x hnK - 1`.
-/
@[simp] theorem principalUnitSubOne_expSeries_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitSubOneOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) =
      expSeriesFieldOfWithZeroValuation v x hnK - 1 := by
  simp [principalUnitSubOneOfWithZeroValuation,
    principalUnitExpSeriesOfWithZeroValuation]

/-- The additive parameter of the principal-unit exponential has the same
valuation as its input. -/
theorem principalUnitSubOne_expSeries_valuation_eq_self_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    v (principalUnitSubOneOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete)) =
      v x := by
  rw [principalUnitSubOne_expSeries_ofWithZeroValuation]
  exact
    valuation_expSeriesField_sub_one_eq_self_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) (x := x) hx hnK hnval hvx hcomplete

/-- The principal-unit exponential has nonzero additive parameter for nonzero
input. -/
theorem principalUnitSubOne_expSeries_ne_zero_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitSubOneOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) ≠ 0 := by
  rw [principalUnitSubOne_expSeries_ofWithZeroValuation]
  exact
    expSeriesField_sub_one_ne_zero_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) (x := x) hx hnK hnval hvx hcomplete

/-- The additive parameter of the principal-unit exponential has the same
integer valuation as its input. -/
theorem principalUnitSubOne_expSeries_ofWithZeroValuation_val_eq_self
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hne : principalUnitSubOneOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) ≠ 0) :
    (ofWithZeroValuation v).val
        (Units.mk0
          (principalUnitSubOneOfWithZeroValuation v
            (principalUnitExpSeriesOfWithZeroValuation
              (v := v) (p := p) x hnK hnval hvx hcomplete)) hne) =
      (ofWithZeroValuation v).val (Units.mk0 x hx) := by
  exact
    ofWithZeroValuation_val_eq_of_valuation_eq v
      (principalUnitSubOne_expSeries_valuation_eq_self_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnK hnval hvx hcomplete)

/-- The usual logarithm threshold is preserved by the additive parameter of
the principal-unit exponential. -/
theorem principalUnitSubOne_expSeries_threshold_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hne : principalUnitSubOneOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) ≠ 0) :
    1 / ((p : ℚ) - 1) <
      ((ofWithZeroValuation v).val
        (Units.mk0
          (principalUnitSubOneOfWithZeroValuation v
            (principalUnitExpSeriesOfWithZeroValuation
              (v := v) (p := p) x hnK hnval hvx hcomplete)) hne) : ℚ) := by
  have hval :
      (ofWithZeroValuation v).val
          (Units.mk0
            (principalUnitSubOneOfWithZeroValuation v
              (principalUnitExpSeriesOfWithZeroValuation
                (v := v) (p := p) x hnK hnval hvx hcomplete)) hne) =
        (ofWithZeroValuation v).val (Units.mk0 x hx) :=
    principalUnitSubOne_expSeries_ofWithZeroValuation_val_eq_self
      (v := v) (p := p) (x := x) hx hnK hnval hvx hcomplete hne
  rw [hval]
  exact hthreshold

/--
The underlying field value of the exponential-series principal unit is the field exponential
series.
-/
@[simp] theorem principalUnitExpSeries_val_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
    ((((principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete :
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) : F.valuationSubringˣ) :
          F.valuationSubring) : K) =
      expSeriesFieldOfWithZeroValuation v x hnK := by
  simp [principalUnitExpSeriesOfWithZeroValuation]

/-- The principal-unit exponential has valuation one after forgetting back to
the field. -/
theorem principalUnitExpSeries_val_valuation_eq_one_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
    v ((((principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete :
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) : F.valuationSubringˣ) :
          F.valuationSubring) : K) =
      (1 : WithZero (Multiplicative ℤ)) := by
  have hval :=
    principalUnitExpSeries_val_ofWithZeroValuation
      (v := v) (p := p) x hnK hnval hvx hcomplete
  dsimp at hval ⊢
  rw [hval]
  exact
    valuation_expSeriesField_eq_one_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx hcomplete

/-- The principal-unit exponential sends zero to the identity. -/
@[simp] theorem principalUnitExpSeries_zero_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitExpSeriesOfWithZeroValuation
      (v := v) (p := p) (0 : K) hnK hnval
      (valuation_zero_lt_exp_neg_one (K := K) v) hcomplete =
      (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  apply Subtype.ext
  apply Units.ext
  apply Subtype.ext
  simp

/-- The principal-unit exponential has trivial kernel at the identity on the
normalized convergence ball. -/
theorem principalUnitExpSeries_eq_one_iff_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K}
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete =
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) ↔
      x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hne :
        principalUnitSubOneOfWithZeroValuation v
          (principalUnitExpSeriesOfWithZeroValuation
            (v := v) (p := p) x hnK hnval hvx hcomplete) ≠ 0 :=
      principalUnitSubOne_expSeries_ne_zero_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnK hnval hvx hcomplete
    have hzero :
        principalUnitSubOneOfWithZeroValuation v
          (principalUnitExpSeriesOfWithZeroValuation
            (v := v) (p := p) x hnK hnval hvx hcomplete) = 0 := by
      simp [h, principalUnitSubOneOfWithZeroValuation]
    exact hne hzero
  · intro hx
    subst x
    simp

/--
The underlying field value of the product of two exponential-series principal units is the product
of their field exponential series.
-/
@[simp] theorem principalUnitExpSeries_mul_val_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hvy : v y < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
    (((((principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) x hnK hnval hvx hcomplete) *
        (principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) y hnK hnval hvy hcomplete) :
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) : F.valuationSubringˣ) :
          F.valuationSubring) : K) =
      expSeriesFieldOfWithZeroValuation v x hnK *
        expSeriesFieldOfWithZeroValuation v y hnK := by
  simp

/-- Principal-unit exponential multiplicativity on the normalized convergence
ball.  This is the principal-unit form of the field-side identity
`exp(x+y)=exp(x)exp(y)`. -/
theorem principalUnitExpSeries_add_eq_mul_ofWithZeroValuation
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hvy : v y < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (x + y) hnK hnval
        (valuation_add_lt_exp_neg_one_of_lt_exp_neg_one v hvx hvy)
        hcomplete =
      (principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) x hnK hnval hvx hcomplete) *
        (principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) y hnK hnval hvy hcomplete) := by
  apply Subtype.ext
  apply Units.ext
  apply Subtype.ext
  simpa [principalUnitExpSeriesOfWithZeroValuation] using
    expSeriesField_add_eq_mul_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x y hnK hnval hvx hvy hcomplete

/-- The principal-unit exponential of `-x` is a left inverse to the
principal-unit exponential of `x`. -/
theorem principalUnitExpSeries_neg_mul_self_eq_one_ofWithZeroValuation
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (-x) hnK hnval
        (by simpa using hvx) hcomplete) *
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) =
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  have hmul :=
    principalUnitExpSeries_add_eq_mul_ofWithZeroValuation
      (v := v) (p := p) (-x) x hnK hnval (by simpa using hvx) hvx
      hcomplete
  simpa [neg_add_cancel] using hmul.symm

/-- The principal-unit exponential of `-x` is a right inverse to the
principal-unit exponential of `x`. -/
theorem principalUnitExpSeries_mul_neg_self_eq_one_ofWithZeroValuation
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) *
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (-x) hnK hnval
        (by simpa using hvx) hcomplete) =
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  have hmul :=
    principalUnitExpSeries_add_eq_mul_ofWithZeroValuation
      (v := v) (p := p) x (-x) hnK hnval hvx (by simpa using hvx)
      hcomplete
  simpa [add_neg_cancel] using hmul.symm

/-- Principal-unit inverse form of the exponential identity:
`Exp(-x) = Exp(x)⁻¹`. -/
theorem principalUnitExpSeries_neg_eq_inv_self_ofWithZeroValuation
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (-x) hnK hnval
        (by simpa using hvx) hcomplete =
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete)⁻¹ := by
  exact
    eq_inv_of_mul_eq_one_left
      (principalUnitExpSeries_neg_mul_self_eq_one_ofWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete)

/-- Principal-unit inverse form of the exponential identity:
`Exp(x)⁻¹ = Exp(-x)`. -/
theorem principalUnitExpSeries_inv_eq_neg_self_ofWithZeroValuation
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete)⁻¹ =
      principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (-x) hnK hnval
        (by simpa using hvx) hcomplete := by
  exact
    inv_eq_of_mul_eq_one_right
      (principalUnitExpSeries_mul_neg_self_eq_one_ofWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete)

/-- The principal-unit exponential as a homomorphism from the additive
convergence ball, written multiplicatively via `Multiplicative`. -/
noncomputable def principalUnitExpSeriesHomOfWithZeroValuation
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    Multiplicative (expConvergenceAddSubgroupOfWithZeroValuation v) →*
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1 where
  toFun x :=
    principalUnitExpSeriesOfWithZeroValuation
      (v := v) (p := p) (x.toAdd : K) hnK hnval x.toAdd.property
      hcomplete
  map_one' := by
    simp
  map_mul' := by
    intro x y
    simpa using
      principalUnitExpSeries_add_eq_mul_ofWithZeroValuation
        (v := v) (p := p) (x.toAdd : K) (y.toAdd : K)
        hnK hnval x.toAdd.property y.toAdd.property hcomplete

/--
Establishes the identity `principalUnitExpSeriesHomOfWithZeroValuation (v := v) (p := p) hnK hnval
hcomplete (Multiplicative.ofAdd x) = principalUnitExpSeriesOfWithZeroValuation (v := v) (p := p)
(x : K) hnK hnval x.property hcomplete`.
-/
@[simp] theorem principalUnitExpSeriesHom_apply_ofAdd
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (x : expConvergenceAddSubgroupOfWithZeroValuation v) :
    principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete
        (Multiplicative.ofAdd x) =
      principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (x : K) hnK hnval x.property hcomplete :=
  rfl

/-- The kernel condition for the principal-unit exponential homomorphism. -/
theorem principalUnitExpSeriesHom_eq_one_iff_ofWithZeroValuation
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (x : Multiplicative (expConvergenceAddSubgroupOfWithZeroValuation v)) :
    principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete x = 1 ↔
      x = 1 := by
  constructor
  · intro hx
    have hx0 :
        ((x.toAdd : expConvergenceAddSubgroupOfWithZeroValuation v) : K) =
          0 := by
      exact
        (principalUnitExpSeries_eq_one_iff_ofWithZeroValuation
          (v := v) (p := p)
          (x := ((x.toAdd : expConvergenceAddSubgroupOfWithZeroValuation v) : K))
          hnK hnval x.toAdd.property hcomplete).1
          (by
            simpa [principalUnitExpSeriesHomOfWithZeroValuation] using hx)
    have hxSub :
        x.toAdd =
          (0 : expConvergenceAddSubgroupOfWithZeroValuation v) :=
      Subtype.ext hx0
    apply Multiplicative.ext
    simpa using hxSub
  · intro hx
    simp [hx]

/-- The principal-unit exponential homomorphism has trivial kernel on the
normalized convergence ball. -/
theorem principalUnitExpSeriesHom_injective_ofWithZeroValuation
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    Function.Injective
      (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete) := by
  rw [injective_iff_map_eq_one']
  intro x
  exact
    principalUnitExpSeriesHom_eq_one_iff_ofWithZeroValuation
      (v := v) (p := p) hnK hnval hcomplete x

/-- Kernel-trivial form of injectivity for the principal-unit exponential
homomorphism. -/
theorem principalUnitExpSeriesHom_ker_eq_bot_ofWithZeroValuation
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete).ker = ⊥ := by
  exact
    (MonoidHom.ker_eq_bot_iff _).2
      (principalUnitExpSeriesHom_injective_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete)

/-- The principal-unit exponential identifies the additive convergence ball
with its image in the first principal-unit group. -/
noncomputable def principalUnitExpSeriesMulEquivRangeOfWithZeroValuation
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    Multiplicative (expConvergenceAddSubgroupOfWithZeroValuation v) ≃*
      (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete).range :=
  MonoidHom.ofInjective
    (principalUnitExpSeriesHom_injective_ofWithZeroValuation
      (v := v) (p := p) hnK hnval hcomplete)

/--
Establishes the identity `((principalUnitExpSeriesMulEquivRangeOfWithZeroValuation (v := v) (p :=
p) hnK hnval hcomplete x : (principalUnitExpSeriesHomOfWithZeroValuation (v := v) (p := p) hnK
hnval hcomplete).range) : (CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation
v)) 1) = principalUnitExpSeriesHomOfWithZeroValuation (v := v) (p := p) hnK hnval hcomplete x`.
-/
@[simp] theorem principalUnitExpSeriesMulEquivRange_apply_coe
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (x : Multiplicative (expConvergenceAddSubgroupOfWithZeroValuation v)) :
    ((principalUnitExpSeriesMulEquivRangeOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete x :
      (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete).range) :
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) =
      principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete x :=
  MonoidHom.ofInjective_apply
    (principalUnitExpSeriesHom_injective_ofWithZeroValuation
      (v := v) (p := p) hnK hnval hcomplete)

/--
Establishes the identity `((principalUnitExpSeriesMulEquivRangeOfWithZeroValuation (v := v) (p :=
p) hnK hnval hcomplete (Multiplicative.ofAdd x) : (principalUnitExpSeriesHomOfWithZeroValuation (v
:= v) (p := p) hnK hnval hcomplete).range) : (CompleteDVF.higherPrincipalUnitGroup
(completeDVFOfWithZeroValuation v)) 1) = principalUnitExpSeriesOfWithZeroValuation (v := v) (p :=
p) (x : K) hnK hnval x.property hcomplete`.
-/
@[simp] theorem principalUnitExpSeriesMulEquivRange_apply_ofAdd_coe
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (x : expConvergenceAddSubgroupOfWithZeroValuation v) :
    ((principalUnitExpSeriesMulEquivRangeOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete
        (Multiplicative.ofAdd x) :
      (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete).range) :
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) =
      principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (x : K) hnK hnval x.property hcomplete := by
  simp

/--
Establishes the identity `principalUnitExpSeriesHomOfWithZeroValuation (v := v) (p := p) hnK hnval
hcomplete ((principalUnitExpSeriesMulEquivRangeOfWithZeroValuation (v := v) (p := p) hnK hnval
hcomplete).symm u) = u`.
-/
@[simp] theorem principalUnitExpSeriesHom_apply_mulEquivRange_symm
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (u :
      (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete).range) :
    principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete
        ((principalUnitExpSeriesMulEquivRangeOfWithZeroValuation
          (v := v) (p := p) hnK hnval hcomplete).symm u) =
      u := by
  exact
    MonoidHom.apply_ofInjective_symm
      (principalUnitExpSeriesHom_injective_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete) u

/-- A first principal unit has additive parameter of valuation strictly below
one, which is the convergence hypothesis for the logarithm series. -/
theorem principalUnitSubOne_val_lt_one_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    v (principalUnitSubOneOfWithZeroValuation v u) <
      (1 : WithZero (Multiplicative ℤ)) := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  have hu :
      ((u : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈
        F.maximalIdeal := by
    have hmemPow :
        ((u : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈
          F.maximalIdeal ^ 1 :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff
        (F := F) 1 (u : F.valuationSubringˣ)).1 u.property
    have hpow : F.maximalIdeal ^ 1 = F.maximalIdeal := by
      change F.maximalIdeal ^ (Nat.succ 0) = F.maximalIdeal
      rw [pow_succ, pow_zero, one_mul]
    rwa [hpow] at hmemPow
  have hlt := (CompleteDVF.mem_maximalIdeal_iff F
    (((u : F.valuationSubringˣ) : F.valuationSubring) - 1)).1 hu
  change v ((((u : F.valuationSubringˣ) : F.valuationSubring) - 1 :
    F.valuationSubring) : K) < (1 : WithZero (Multiplicative ℤ)) at hlt
  simpa [principalUnitSubOneOfWithZeroValuation, F] using hlt

/-- The additive parameter `u - 1` of a first principal unit is
topologically nilpotent in the valued-field topology. -/
theorem principalUnitSubOne_isTopologicallyNilpotent_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    IsTopologicallyNilpotent
      (principalUnitSubOneOfWithZeroValuation v u) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    isTopologicallyNilpotent_ofWithZeroValuation_lt_one
      (v := v) (principalUnitSubOne_val_lt_one_ofWithZeroValuation v u)

/-- The pair of additive parameters attached to two first principal units is
a valid two-variable power-series evaluation point. -/
theorem principalUnitSubOne_pair_hasEval_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    MvPowerSeries.HasEval
      (fun i : Fin 2 =>
        if i = 0 then principalUnitSubOneOfWithZeroValuation v u
        else principalUnitSubOneOfWithZeroValuation v w) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    mvPowerSeries_hasEval_fin_two
      (principalUnitSubOne_isTopologicallyNilpotent_ofWithZeroValuation v u)
      (principalUnitSubOne_isTopologicallyNilpotent_ofWithZeroValuation v w)

/--
Establishes the identity `principalUnitSubOneOfWithZeroValuation v (1 :
(CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) = 0`.
-/
@[simp] theorem principalUnitSubOne_one_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v] :
    principalUnitSubOneOfWithZeroValuation v
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) =
      0 := by
  simp [principalUnitSubOneOfWithZeroValuation]

/-- For a first principal unit, the additive parameter `u - 1` vanishes
exactly at the identity. -/
theorem principalUnitSubOne_eq_zero_iff_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    principalUnitSubOneOfWithZeroValuation v u = 0 ↔
      u = (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  constructor
  · intro h
    apply Subtype.ext
    apply Units.ext
    apply Subtype.ext
    simpa [principalUnitSubOneOfWithZeroValuation, F] using
      (sub_eq_zero.mp h)
  · intro h
    subst u
    simp [principalUnitSubOneOfWithZeroValuation]

/-- The additive parameter of a product of first principal units is
`(u - 1) + (w - 1) + (u - 1)(w - 1)`.  This is the algebraic input for the
formal identity `log((1 + x)(1 + y)) = log(1 + x) + log(1 + y)`. -/
theorem principalUnitSubOne_mul_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    principalUnitSubOneOfWithZeroValuation v (u * w) =
      principalUnitSubOneOfWithZeroValuation v u +
        principalUnitSubOneOfWithZeroValuation v w +
          principalUnitSubOneOfWithZeroValuation v u *
            principalUnitSubOneOfWithZeroValuation v w := by
  simp [principalUnitSubOneOfWithZeroValuation]
  ring

/-- Additive parameter of the product of two exponential-series principal
units, expressed on the field side. -/
theorem principalUnitSubOne_expSeries_mul_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hvy : v y < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitSubOneOfWithZeroValuation v
      ((principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) x hnK hnval hvx hcomplete) *
        (principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) y hnK hnval hvy hcomplete)) =
      (expSeriesFieldOfWithZeroValuation v x hnK - 1) +
        (expSeriesFieldOfWithZeroValuation v y hnK - 1) +
          (expSeriesFieldOfWithZeroValuation v x hnK - 1) *
            (expSeriesFieldOfWithZeroValuation v y hnK - 1) := by
  rw [principalUnitSubOne_mul_ofWithZeroValuation]
  simp

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.TopologyModelTypes
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Type-level topology models for principal units

Adic principal units, discrete finite quotients, and the prodiscrete inverse limit are
represented by distinct wrapper types so that their topologies cannot be confused by instance
selection.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

/-! ## Topology is part of the type

The algebraic quotient and inverse-limit types above deliberately carry no
preferred topology.  The following models distinguish the topologies used in
the p-adic action at the type level.  In particular, no theorem below can
silently reinterpret the same quotient as both a quotient-topological and a
discrete space.
-/

/-- The topology on additive first principal units induced by the maximal-
ideal adic topology on the valuation ring. -/
@[implicit_reducible]
noncomputable def principalUnitAdicTopology
    (F : CompleteDVF.{u, v} K) :
    TopologicalSpace
      (Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) := by
  letI : TopologicalSpace F.valuationSubring :=
    (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
  exact inferInstance

/-- First principal units with their canonical adic topology fixed in the
type. -/
structure AdicPrincipalUnits (F : CompleteDVF.{u, v} K) where
  /-- The underlying additive principal unit. -/
  val : Additive
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)

namespace AdicPrincipalUnits

/-- The carrier equivalence of the adic model. -/
def equiv (F : CompleteDVF.{u, v} K) :
    AdicPrincipalUnits F ≃
      Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) where
  toFun := AdicPrincipalUnits.val
  invFun := fun x => ⟨x⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

/--
Equips the target with its canonical `TopologicalSpace` structure, namely `TopologicalSpace
(AdicPrincipalUnits F)`.
-/
noncomputable instance (F : CompleteDVF.{u, v} K) :
    TopologicalSpace (AdicPrincipalUnits F) :=
  (principalUnitAdicTopology F).induced AdicPrincipalUnits.val

/-- Forget the wrapper while retaining the topology recorded in its type. -/
noncomputable def homeomorph (F : CompleteDVF.{u, v} K) :
    AdicPrincipalUnits F ≃ₜ
      WithTopology
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1))
        (principalUnitAdicTopology F) where
  toEquiv := (equiv F).trans
    (WithTopology.equiv _ (principalUnitAdicTopology F)).symm
  continuous_toFun := by
    let : TopologicalSpace
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :=
      principalUnitAdicTopology F
    change Continuous fun x : AdicPrincipalUnits F =>
      WithTopology.toTopology (principalUnitAdicTopology F) x.val
    exact
      (WithTopology.continuous_toTopology (principalUnitAdicTopology F)).comp
        continuous_induced_dom
  continuous_invFun := by
    let : TopologicalSpace
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :=
      principalUnitAdicTopology F
    change Continuous fun x : WithTopology
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1))
        (principalUnitAdicTopology F) =>
      (⟨x.ofTopology⟩ : AdicPrincipalUnits F)
    exact
      continuous_induced_rng.2
        (WithTopology.continuous_ofTopology (principalUnitAdicTopology F))

/--
Equips the target with its canonical `AddCommGroup` structure, namely `AddCommGroup
(AdicPrincipalUnits F)`.
-/
instance (F : CompleteDVF.{u, v} K) : AddCommGroup (AdicPrincipalUnits F) :=
  (equiv F).addCommGroup

/-- Put a first principal unit into the canonical adic model. -/
def of (F : CompleteDVF.{u, v} K)
    (x : Additive
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    AdicPrincipalUnits F :=
  ⟨x⟩

/-- Establishes the identity `(of F x).val = x`. -/
@[simp] theorem val_of (F : CompleteDVF.{u, v} K)
    (x : Additive
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    (of F x).val = x := rfl

/-- Establishes the identity `of F x.val = x`. -/
@[simp] theorem of_val (F : CompleteDVF.{u, v} K)
    (x : AdicPrincipalUnits F) : of F x.val = x := by
  cases x
  rfl

/-- The algebraic equivalence underlying the adic model. -/
def addEquiv (F : CompleteDVF.{u, v} K) :
    AdicPrincipalUnits F ≃+
      Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :=
  (equiv F).addEquiv

end AdicPrincipalUnits

/-- The `n`-th principal-unit quotient with its mathematically intended
discrete topology fixed in the type.  Its carrier is finite when `F` is a
`LocalField`, but not for an arbitrary `CompleteDVF`. -/
structure DiscretePrincipalUnitQuotient
    (F : CompleteDVF.{u, v} K) (n : ℕ) where
  /-- The underlying quotient class. -/
  val : Additive (Internal.principalUnitQuotientCarrier F n)

namespace DiscretePrincipalUnitQuotient

/-- Establishes the identity `x = y`. -/
@[ext]
theorem ext {F : CompleteDVF.{u, v} K} {n : ℕ}
    {x y : DiscretePrincipalUnitQuotient F n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- The carrier equivalence of a discrete coordinate. -/
def equiv (F : CompleteDVF.{u, v} K) (n : ℕ) :
    DiscretePrincipalUnitQuotient F n ≃
      Additive (Internal.principalUnitQuotientCarrier F n) where
  toFun := DiscretePrincipalUnitQuotient.val
  invFun := fun x => ⟨x⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

/--
Equips the target with its canonical `TopologicalSpace` structure, namely `TopologicalSpace
(DiscretePrincipalUnitQuotient F n)`.
-/
instance (F : CompleteDVF.{u, v} K) (n : ℕ) :
    TopologicalSpace (DiscretePrincipalUnitQuotient F n) := ⊥

/--
Equips the target with its canonical `DiscreteTopology` structure, namely `DiscreteTopology
(DiscretePrincipalUnitQuotient F n)`.
-/
instance (F : CompleteDVF.{u, v} K) (n : ℕ) :
    DiscreteTopology (DiscretePrincipalUnitQuotient F n) :=
  ⟨rfl⟩

/--
Equips the target with its canonical `AddCommGroup` structure, namely `AddCommGroup
(DiscretePrincipalUnitQuotient F n)`.
-/
instance (F : CompleteDVF.{u, v} K) (n : ℕ) :
    AddCommGroup (DiscretePrincipalUnitQuotient F n) :=
  (equiv F n).addCommGroup

/-- Algebraic equivalence forgetting the discrete coordinate wrapper. -/
def addEquiv (F : CompleteDVF.{u, v} K) (n : ℕ) :
    DiscretePrincipalUnitQuotient F n ≃+
      Additive (Internal.principalUnitQuotientCarrier F n) :=
  (equiv F n).addEquiv

/-- The defining evaluation formula for `addEquiv` is `addEquiv F n x = x.val`. -/
@[simp] theorem addEquiv_apply (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : DiscretePrincipalUnitQuotient F n) :
    addEquiv F n x = x.val :=
  rfl

/-- Put a quotient class into its discrete model. -/
def of (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : Additive (Internal.principalUnitQuotientCarrier F n)) :
    DiscretePrincipalUnitQuotient F n :=
  ⟨x⟩

/-- The defining evaluation formula for `addEquiv` is `(addEquiv F n).symm x = of F n x`. -/
@[simp] theorem addEquiv_symm_apply (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : Additive (Internal.principalUnitQuotientCarrier F n)) :
    (addEquiv F n).symm x = of F n x :=
  rfl

/-- Establishes the identity `(of F n x).val = x`. -/
@[simp] theorem val_of (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : Additive (Internal.principalUnitQuotientCarrier F n)) :
    (of F n x).val = x := rfl

/-- Establishes the identity `addEquiv F n (of F n x) = x`. -/
@[simp] theorem addEquiv_of (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : Additive (Internal.principalUnitQuotientCarrier F n)) :
    addEquiv F n (of F n x) = x := by
  rw [addEquiv_apply, val_of]

/-- Establishes the identity `of F n x.val = x`. -/
@[simp] theorem of_val (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : DiscretePrincipalUnitQuotient F n) :
    of F n x.val = x := by
  cases x
  rfl

end DiscretePrincipalUnitQuotient

/-- The product topology of the discrete coordinates on the additive
principal-unit inverse limit. -/
@[implicit_reducible]
noncomputable def principalUnitProdiscreteTopology
    (F : CompleteDVF.{u, v} K) :
    TopologicalSpace (Additive (Internal.principalUnitInverseLimitCarrier F)) := by
  letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⊥
  exact inferInstance

/-- The principal-unit inverse limit with its prodiscrete topology fixed in
the type.  For a local field, the coordinate quotients are finite and this
specializes to the usual profinite topology. -/
structure PrincipalUnitProdiscreteLimit (F : CompleteDVF.{u, v} K) where
  /-- The underlying compatible family. -/
  val : Additive (Internal.principalUnitInverseLimitCarrier F)

namespace PrincipalUnitProdiscreteLimit

/-- The carrier equivalence of the prodiscrete inverse-limit model. -/
def equiv (F : CompleteDVF.{u, v} K) :
    PrincipalUnitProdiscreteLimit F ≃
      Additive (Internal.principalUnitInverseLimitCarrier F) where
  toFun := PrincipalUnitProdiscreteLimit.val
  invFun := fun x => ⟨x⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

/--
Equips the target with its canonical `TopologicalSpace` structure, namely `TopologicalSpace
(PrincipalUnitProdiscreteLimit F)`.
-/
noncomputable instance (F : CompleteDVF.{u, v} K) :
    TopologicalSpace (PrincipalUnitProdiscreteLimit F) :=
  (principalUnitProdiscreteTopology F).induced PrincipalUnitProdiscreteLimit.val

/-- Forget the wrapper while retaining its fixed prodiscrete topology. -/
noncomputable def homeomorph (F : CompleteDVF.{u, v} K) :
    PrincipalUnitProdiscreteLimit F ≃ₜ
      WithTopology
        (Additive (Internal.principalUnitInverseLimitCarrier F))
        (principalUnitProdiscreteTopology F) where
  toEquiv := (equiv F).trans
    (WithTopology.equiv _ (principalUnitProdiscreteTopology F)).symm
  continuous_toFun := by
    let : TopologicalSpace
        (Additive (Internal.principalUnitInverseLimitCarrier F)) :=
      principalUnitProdiscreteTopology F
    change Continuous fun x : PrincipalUnitProdiscreteLimit F =>
      WithTopology.toTopology (principalUnitProdiscreteTopology F) x.val
    exact
      (WithTopology.continuous_toTopology (principalUnitProdiscreteTopology F)).comp
        continuous_induced_dom
  continuous_invFun := by
    let : TopologicalSpace
        (Additive (Internal.principalUnitInverseLimitCarrier F)) :=
      principalUnitProdiscreteTopology F
    change Continuous fun x : WithTopology
        (Additive (Internal.principalUnitInverseLimitCarrier F))
        (principalUnitProdiscreteTopology F) =>
      (⟨x.ofTopology⟩ : PrincipalUnitProdiscreteLimit F)
    exact
      continuous_induced_rng.2
        (WithTopology.continuous_ofTopology (principalUnitProdiscreteTopology F))

/--
Equips the target with its canonical `AddCommGroup` structure, namely `AddCommGroup
(PrincipalUnitProdiscreteLimit F)`.
-/
instance (F : CompleteDVF.{u, v} K) :
    AddCommGroup (PrincipalUnitProdiscreteLimit F) :=
  (equiv F).addCommGroup

/-- The algebraic equivalence forgetting the type-level prodiscrete model. -/
def addEquiv (F : CompleteDVF.{u, v} K) :
    PrincipalUnitProdiscreteLimit F ≃+
      Additive (Internal.principalUnitInverseLimitCarrier F) :=
  (equiv F).addEquiv

/-- The defining evaluation formula for `addEquiv` is `addEquiv F x = x.val`. -/
@[simp] theorem addEquiv_apply (F : CompleteDVF.{u, v} K)
    (x : PrincipalUnitProdiscreteLimit F) :
    addEquiv F x = x.val :=
  rfl

/-- Put a compatible family into its prodiscrete model. -/
def of (F : CompleteDVF.{u, v} K)
    (x : Additive (Internal.principalUnitInverseLimitCarrier F)) :
    PrincipalUnitProdiscreteLimit F :=
  ⟨x⟩

/-- The defining evaluation formula for `addEquiv` is `(addEquiv F).symm x = of F x`. -/
@[simp] theorem addEquiv_symm_apply (F : CompleteDVF.{u, v} K)
    (x : Additive (Internal.principalUnitInverseLimitCarrier F)) :
    (addEquiv F).symm x = of F x :=
  rfl

/-- Establishes the identity `(of F x).val = x`. -/
@[simp] theorem val_of (F : CompleteDVF.{u, v} K)
    (x : Additive (Internal.principalUnitInverseLimitCarrier F)) :
    (of F x).val = x := rfl

/-- Establishes the identity `of F x.val = x`. -/
@[simp] theorem of_val (F : CompleteDVF.{u, v} K)
    (x : PrincipalUnitProdiscreteLimit F) : of F x.val = x := by
  cases x
  rfl

/-- Evaluation at one discrete coordinate, as an additive homomorphism. -/
def coordinate (F : CompleteDVF.{u, v} K) (n : ℕ) :
    PrincipalUnitProdiscreteLimit F →+
      DiscretePrincipalUnitQuotient F n :=
  (DiscretePrincipalUnitQuotient.addEquiv F n).symm.toAddMonoidHom.comp
    ((MonoidHom.toAdditive
      (Internal.principalUnitInverseLimitCarrierEval F n)).comp
        (addEquiv F).toAddMonoidHom)

/--
The defining evaluation formula for `coordinate` is `coordinate F n x =
DiscretePrincipalUnitQuotient.of F n (Additive.ofMul
(Internal.principalUnitInverseLimitCarrierEval F n (Additive.toMul (addEquiv F x))))`.
-/
@[simp] theorem coordinate_apply (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : PrincipalUnitProdiscreteLimit F) :
    coordinate F n x = DiscretePrincipalUnitQuotient.of F n
      (Additive.ofMul
        (Internal.principalUnitInverseLimitCarrierEval F n
          (Additive.toMul (addEquiv F x)))) :=
  rfl

end PrincipalUnitProdiscreteLimit

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.QuotientTransition
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Transitions between principal-unit quotients

These additive maps use the concrete principal-unit filtration of a complete
discrete valuation field. Neither finiteness nor a scalar action is required.
-/

noncomputable section

namespace LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup

open ValuationTheory.DiscreteValuationField
open Internal

universe u v

variable {K : Type u} [Field K]

/-- Additive form of a transition between principal-unit quotients. -/
def Internal.principalUnitQuotientCarrierTransitionAdd
    (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n) :
    Additive (Internal.principalUnitQuotientCarrier F n) →+
      Additive (Internal.principalUnitQuotientCarrier F m) where
  toFun x := Additive.ofMul
    (principalUnitQuotientCarrierTransition F hmn (Additive.toMul x))
  map_zero' := by
    change Additive.ofMul
        (principalUnitQuotientCarrierTransition F hmn 1) = Additive.ofMul 1
    rw [map_one]
  map_add' x y := by
    change Additive.ofMul
        (principalUnitQuotientCarrierTransition F hmn
          (Additive.toMul x * Additive.toMul y)) =
      Additive.ofMul
        (principalUnitQuotientCarrierTransition F hmn (Additive.toMul x) *
          principalUnitQuotientCarrierTransition F hmn (Additive.toMul y))
    rw [map_mul]

namespace DiscretePrincipalUnitQuotient

/-- Reduction between two wrapped discrete quotient coordinates. -/
def transition (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n) :
    DiscretePrincipalUnitQuotient F n →+
      DiscretePrincipalUnitQuotient F m where
  toFun x := of F m
    (Internal.principalUnitQuotientCarrierTransitionAdd F hmn x.val)
  map_zero' := by
    apply (addEquiv F m).injective
    change Internal.principalUnitQuotientCarrierTransitionAdd F hmn 0 = 0
    exact (Internal.principalUnitQuotientCarrierTransitionAdd F hmn).map_zero
  map_add' x y := by
    apply (addEquiv F m).injective
    change Internal.principalUnitQuotientCarrierTransitionAdd F hmn
        (x.val + y.val) =
      Internal.principalUnitQuotientCarrierTransitionAdd F hmn x.val +
        Internal.principalUnitQuotientCarrierTransitionAdd F hmn y.val
    exact (Internal.principalUnitQuotientCarrierTransitionAdd F hmn).map_add x.val y.val

/-- The wrapped transition has the original additive transition as its value. -/
@[simp] theorem val_transition
    (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n)
    (x : DiscretePrincipalUnitQuotient F n) :
    (transition F hmn x).val =
      Internal.principalUnitQuotientCarrierTransitionAdd F hmn x.val :=
  rfl

end DiscretePrincipalUnitQuotient

end LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.InverseLimitTopology
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Topology of the principal-unit inverse limit

This module identifies first principal units algebraically and topologically with the
inverse limit of their finite principal-unit quotients.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

/-- Embed `U^1/U^(n+1)` as its class inside `O^*/U^(n+1)`. -/
noncomputable def Internal.principalUnitQuotientCarrierToFull
    (F : CompleteDVF.{u, v} K) (n : ℕ) :
    Internal.principalUnitQuotientCarrier F n →*
      F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1) :=
  ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
      1 (n + 1)).subtype.comp
    ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientEquivClassInQuotientOfLe
      (Nat.le_add_left 1 n)).toMonoidHom

/--
Establishes the identity `principalUnitQuotientCarrierToFull F n
((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk 1 (n + 1) x) =
(QuotientGroup.mk (x : F.valuationSubringˣ) : F.valuationSubringˣ ⧸
(CompleteDVF.higherPrincipalUnitGroup F) (n + 1))`.
-/
@[simp] theorem Internal.principalUnitQuotientCarrierToFull_mk
    (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    principalUnitQuotientCarrierToFull F n
        ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
          1 (n + 1) x) =
      (QuotientGroup.mk (x : F.valuationSubringˣ) :
        F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) := by
  exact
    (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).coe_principalUnitSubquotientEquivClassInQuotientOfLe_mk
        (Nat.le_add_left 1 n) x

/--
The specified map is injective: `Function.Injective (principalUnitQuotientCarrierToFull F n)`.
-/
theorem Internal.principalUnitQuotientCarrierToFull_injective
    (F : CompleteDVF.{u, v} K) (n : ℕ) :
    Function.Injective (principalUnitQuotientCarrierToFull F n) := by
  exact Subtype.val_injective.comp
    ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientEquivClassInQuotientOfLe
        (Nat.le_add_left 1 n)).injective

/-- A first principal unit, viewed as a point of its class inside the full
finite unit quotient. -/
def Internal.principalUnitToClassInFullQuotient
    (F : CompleteDVF.{u, v} K) (n : ℕ) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →*
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
        1 (n + 1) where
  toFun x :=
    ⟨QuotientGroup.mk (x : F.valuationSubringˣ),
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient_mk_mem
        x.property⟩
  map_one' := by ext; rfl
  map_mul' x y := by ext; rfl

/--
Establishes the identity `((higherPrincipalUnitGroup.toPrincipalUnitFiltration
F).principalUnitSubquotientEquivClassInQuotientOfLe (Nat.le_add_left 1 n)).symm
(principalUnitToClassInFullQuotient F n x) = (higherPrincipalUnitGroup.toPrincipalUnitFiltration
F).principalUnitSubquotientMk 1 (n + 1) x`.
-/
@[simp] theorem Internal.principalUnitQuotientCarrierEquivClass_symm_toClass
    (F : CompleteDVF.{u, v} K) (n : ℕ)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientEquivClassInQuotientOfLe
          (Nat.le_add_left 1 n)).symm
        (principalUnitToClassInFullQuotient F n x) =
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
        1 (n + 1) x := by
  apply ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientEquivClassInQuotientOfLe
      (Nat.le_add_left 1 n)).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  exact ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).coe_principalUnitSubquotientEquivClassInQuotientOfLe_mk
      (Nat.le_add_left 1 n) x).symm

/--
Establishes the identity `higherUnitQuotientTransition F hmn (principalUnitQuotientCarrierToFull F
n q) = principalUnitQuotientCarrierToFull F m (principalUnitQuotientCarrierTransition F hmn q)`.
-/
theorem Internal.principalUnitQuotientCarrierToFull_transition
    (F : CompleteDVF.{u, v} K) {m n : ℕ} (hmn : m ≤ n)
    (q : Internal.principalUnitQuotientCarrier F n) :
    higherUnitQuotientTransition F hmn
        (principalUnitQuotientCarrierToFull F n q) =
      principalUnitQuotientCarrierToFull F m
        (principalUnitQuotientCarrierTransition F hmn q) := by
  refine
    AntitoneSubgroupFiltration.principalUnitSubquotient.inductionOn
      (motive := fun q =>
        higherUnitQuotientTransition F hmn
            (principalUnitQuotientCarrierToFull F n q) =
          principalUnitQuotientCarrierToFull F m
            (principalUnitQuotientCarrierTransition F hmn q))
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F) 1 (n + 1) q ?_
  intro x
  exact (congrArg (higherUnitQuotientTransition F hmn)
    (principalUnitQuotientCarrierToFull_mk F n x)).trans
      (principalUnitQuotientCarrierToFull_mk F m x).symm

/-- Forget that every coordinate is represented by a first principal unit. -/
noncomputable def Internal.principalUnitInverseLimitCarrierToFull
    (F : CompleteDVF.{u, v} K) :
    Internal.principalUnitInverseLimitCarrier F →*
      Internal.higherUnitInverseLimitCarrier F where
  toFun q :=
    ⟨fun n => principalUnitQuotientCarrierToFull F n (q.1 n), by
      intro m n hmn
      rw [principalUnitQuotientCarrierToFull_transition, q.2 hmn]⟩
  map_one' := by
    apply Subtype.ext
    funext n
    change principalUnitQuotientCarrierToFull F n 1 = 1
    exact map_one _
  map_mul' q r := by
    apply Subtype.ext
    funext n
    change principalUnitQuotientCarrierToFull F n (q.1 n * r.1 n) =
      principalUnitQuotientCarrierToFull F n (q.1 n) *
        principalUnitQuotientCarrierToFull F n (r.1 n)
    exact map_mul _ _ _

/-- Canonical carrier map from `U^1` to its level-quotient limit. -/
def Internal.principalUnitToInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →*
      Internal.principalUnitInverseLimitCarrier F where
  toFun x :=
    ⟨fun n =>
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
          1 (n + 1) x, by
      intro m n hmn
      exact principalUnitQuotientCarrierTransition_mk F hmn x⟩
  map_one' := by ext n; rfl
  map_mul' x y := by ext n; rfl

/--
Establishes the identity `principalUnitInverseLimitCarrierToFull F
(principalUnitToInverseLimitCarrier F x) = unitsEquivHigherUnitQuotientInverseLimit F (x :
F.valuationSubringˣ)`.
-/
theorem Internal.principalUnitInverseLimitCarrierToFull_to
    (F : CompleteDVF.{u, v} K) (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    principalUnitInverseLimitCarrierToFull F
        (principalUnitToInverseLimitCarrier F x) =
      unitsEquivHigherUnitQuotientInverseLimit F
        (x : F.valuationSubringˣ) := by
  ext n
  simp only [compatibleGroupFamiliesEval_apply]
  rw [unitsEquivHigherUnitQuotientInverseLimit_apply]
  exact principalUnitQuotientCarrierToFull_mk F n x

/-- Establishes the identity `principalUnitQuotientCarrierToFull F 0 q = 1`. -/
theorem Internal.principalUnitQuotientCarrierToFull_zero_eq_one
    (F : CompleteDVF.{u, v} K)
    (q : Internal.principalUnitQuotientCarrier F 0) :
    principalUnitQuotientCarrierToFull F 0 q = 1 := by
  refine
    AntitoneSubgroupFiltration.principalUnitSubquotient.inductionOn
      (motive := fun q => principalUnitQuotientCarrierToFull F 0 q = 1)
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F) 1 1 q ?_
  intro x
  exact (principalUnitQuotientCarrierToFull_mk F 0 x).trans
    ((QuotientGroup.eq_one_iff (x : F.valuationSubringˣ)).2 x.property)

/-- Recover a first principal unit from a compatible family of its finite
classes, by applying the adic inverse-limit equivalence to the underlying full unit family. -/
noncomputable def Internal.principalUnitInverseLimitCarrierInv
    (F : CompleteDVF.{u, v} K)
    (q : Internal.principalUnitInverseLimitCarrier F) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 := by
  let e := unitsEquivHigherUnitQuotientInverseLimit F
  let qfull := principalUnitInverseLimitCarrierToFull F q
  refine ⟨e.symm qfull, ?_⟩
  rw [← QuotientGroup.eq_one_iff]
  calc
    (QuotientGroup.mk (e.symm qfull) :
        F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) =
        (e (e.symm qfull)).1 0 :=
      (unitsEquivHigherUnitQuotientInverseLimit_apply F (e.symm qfull) 0).symm
    _ = qfull.1 0 := by rw [e.apply_symm_apply]
    _ = 1 := principalUnitQuotientCarrierToFull_zero_eq_one F (q.1 0)

/--
Establishes the identity `unitsEquivHigherUnitQuotientInverseLimit F
(principalUnitInverseLimitCarrierInv F q : F.valuationSubringˣ) =
principalUnitInverseLimitCarrierToFull F q`.
-/
theorem Internal.unitsEquiv_principalUnitInverseLimitCarrierInv
    (F : CompleteDVF.{u, v} K)
    (q : Internal.principalUnitInverseLimitCarrier F) :
    unitsEquivHigherUnitQuotientInverseLimit F
        (principalUnitInverseLimitCarrierInv F q : F.valuationSubringˣ) =
      principalUnitInverseLimitCarrierToFull F q := by
  exact (unitsEquivHigherUnitQuotientInverseLimit F).apply_symm_apply _

/-- Algebraic restriction of the adic inverse-limit equivalence:
`U^1` is the inverse limit of `U^1/U^(n+1)`. -/
noncomputable def Internal.principalUnitMulEquivInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Internal.principalUnitInverseLimitCarrier F where
  toFun := principalUnitToInverseLimitCarrier F
  invFun := principalUnitInverseLimitCarrierInv F
  left_inv x := by
    apply Subtype.ext
    change
      (unitsEquivHigherUnitQuotientInverseLimit F).symm
          (principalUnitInverseLimitCarrierToFull F
            (principalUnitToInverseLimitCarrier F x)) =
        (x : F.valuationSubringˣ)
    rw [principalUnitInverseLimitCarrierToFull_to]
    exact (unitsEquivHigherUnitQuotientInverseLimit F).symm_apply_apply _
  right_inv q := by
    ext n
    apply principalUnitQuotientCarrierToFull_injective F n
    change
      principalUnitQuotientCarrierToFull F n
          ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
            1 (n + 1) (principalUnitInverseLimitCarrierInv F q)) =
        principalUnitQuotientCarrierToFull F n (q.1 n)
    rw [principalUnitQuotientCarrierToFull_mk]
    calc
      (QuotientGroup.mk
          (principalUnitInverseLimitCarrierInv F q : F.valuationSubringˣ) :
          F.valuationSubringˣ ⧸ (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (n + 1)) =
          (unitsEquivHigherUnitQuotientInverseLimit F
            (principalUnitInverseLimitCarrierInv F q :
              F.valuationSubringˣ)).1 n :=
        (unitsEquivHigherUnitQuotientInverseLimit_apply F _ n).symm
      _ = (principalUnitInverseLimitCarrierToFull F q).1 n := by
        rw [unitsEquiv_principalUnitInverseLimitCarrierInv]
      _ = principalUnitQuotientCarrierToFull F n (q.1 n) := rfl
  map_mul' x y := by
    exact (principalUnitToInverseLimitCarrier F).map_mul x y

/-- Topological restriction of the adic inverse-limit equivalence: with the adic topology on `U^1` and
the product topology of the discrete quotient coordinates,
`U^1` is homeomorphic to `lim U^1/U^(n+1)`. -/
noncomputable def Internal.principalUnitHomeomorphInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) :
    letI : TopologicalSpace F.valuationSubring :=
      (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
    letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
      fun _ => ⊥
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃ₜ
      Internal.principalUnitInverseLimitCarrier F := by
  let pi := chosenPrincipalUnitPadicUniformizer F
  letI : TopologicalSpace F.valuationSubring :=
    (uniformizerPowerIdeal pi 1).adicTopology
  letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⊥
  letI : (n : ℕ) → DiscreteTopology (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⟨rfl⟩
  let fullQuotientTopology (n : ℕ) : TopologicalSpace
      (F.valuationSubringˣ ⧸
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
          (n + 1)) := ⊥
  letI : (n : ℕ) → TopologicalSpace
      (F.valuationSubringˣ ⧸
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
          (n + 1)) :=
    fullQuotientTopology
  letI : (n : ℕ) → DiscreteTopology
      (F.valuationSubringˣ ⧸
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
          (n + 1)) :=
    fun _ => ⟨rfl⟩
  let e := principalUnitMulEquivInverseLimitCarrier F
  let hfull := Internal.unitsHomeomorphHigherUnitQuotientInverseLimit F
  refine
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change Continuous fun x => e x
    exact Continuous.subtype_mk
      (continuous_pi fun n => by
        change Continuous fun x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 =>
          (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
            1 (n + 1) x
        have hfullCoord : Continuous fun x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 =>
            (QuotientGroup.mk (x : F.valuationSubringˣ) :
              F.valuationSubringˣ ⧸
                (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
                  (n + 1)) := by
          have hsub : Continuous fun x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 =>
              (x : F.valuationSubringˣ) := continuous_subtype_val
          have hcoord : Continuous fun z : Internal.higherUnitInverseLimitCarrier F =>
              z.1 n :=
            (continuous_apply n).comp continuous_subtype_val
          have h := hcoord.comp (hfull.continuous.comp hsub)
          convert h using 1
          funext x
          have hx :=
            Internal.unitsHomeomorphHigherUnitQuotientInverseLimit_apply
              F (x : F.valuationSubringˣ) n
          simpa only [hfull, Function.comp_apply] using hx.symm
        let f := principalUnitQuotientCarrierToFull F n
        let decode :
            (F.valuationSubringˣ ⧸
              (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
                (n + 1)) →
              Internal.principalUnitQuotientCarrier F n :=
          Function.invFun f
        have hdecode : Continuous decode :=
          continuous_of_discreteTopology
        have hstage : Continuous fun x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 =>
            decode
              (QuotientGroup.mk (x : F.valuationSubringˣ) :
                F.valuationSubringˣ ⧸
                  (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
                    (n + 1)) :=
          hdecode.comp hfullCoord
        convert hstage using 1
        funext x
        symm
        change Function.invFun f
            (QuotientGroup.mk (x : F.valuationSubringˣ) :
              F.valuationSubringˣ ⧸
                (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
                  (n + 1)) =
          (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
            1 (n + 1) x
        rw [← principalUnitQuotientCarrierToFull_mk F n x]
        exact Function.leftInverse_invFun
          (principalUnitQuotientCarrierToFull_injective F n) _)
      (fun x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 => by
        intro i j hij
        exact (e x).2 hij)
  · have hToFull : Continuous fun q : Internal.principalUnitInverseLimitCarrier F =>
        principalUnitInverseLimitCarrierToFull F q := by
      exact Continuous.subtype_mk
        (continuous_pi fun n => by
          change Continuous fun q : Internal.principalUnitInverseLimitCarrier F =>
            principalUnitQuotientCarrierToFull F n (q.1 n)
          exact continuous_of_discreteTopology.comp
            ((continuous_apply n).comp continuous_subtype_val))
        (fun q : Internal.principalUnitInverseLimitCarrier F => by
          intro i j hij
          exact (principalUnitInverseLimitCarrierToFull F q).2 hij)
    have hInvFull : Continuous fun q : Internal.principalUnitInverseLimitCarrier F =>
        hfull.symm (principalUnitInverseLimitCarrierToFull F q) :=
      hfull.continuous_symm.comp hToFull
    change Continuous fun q => e.symm q
    exact Continuous.subtype_mk
      (by
        convert hInvFull using 1
        funext q
        change
          (principalUnitInverseLimitCarrierInv F q : F.valuationSubringˣ) =
            hfull.symm (principalUnitInverseLimitCarrierToFull F q)
        apply hfull.injective
        rw [hfull.apply_symm_apply]
        ext n
        change
          (hfull
            (principalUnitInverseLimitCarrierInv F q :
              F.valuationSubringˣ)).1 n =
            (principalUnitInverseLimitCarrierToFull F q).1 n
        calc
          (hfull
              (principalUnitInverseLimitCarrierInv F q :
                F.valuationSubringˣ)).1 n =
              (QuotientGroup.mk
                (principalUnitInverseLimitCarrierInv F q :
                  F.valuationSubringˣ) :
              F.valuationSubringˣ ⧸
                (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F)
                  (n + 1)) := by
            simpa only [hfull] using
              (Internal.unitsHomeomorphHigherUnitQuotientInverseLimit_apply F
                (principalUnitInverseLimitCarrierInv F q :
                  F.valuationSubringˣ) n)
          _ =
              (unitsEquivHigherUnitQuotientInverseLimit F
                (principalUnitInverseLimitCarrierInv F q :
                  F.valuationSubringˣ)).1 n :=
            (unitsEquivHigherUnitQuotientInverseLimit_apply F _ n).symm
          _ = (principalUnitInverseLimitCarrierToFull F q).1 n := by
            rw [unitsEquiv_principalUnitInverseLimitCarrierInv])
      (fun q : Internal.principalUnitInverseLimitCarrier F => (e.symm q).property)

/--
The defining evaluation formula for `Internal.principalUnitMulEquivInverseLimitCarrier` is
`principalUnitInverseLimitCarrierEval F n (principalUnitMulEquivInverseLimitCarrier F x) =
(higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk 1 (n + 1) x`.
-/
@[simp] theorem Internal.principalUnitMulEquivInverseLimitCarrier_apply
    (F : CompleteDVF.{u, v} K)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) (n : ℕ) :
    principalUnitInverseLimitCarrierEval F n
        (principalUnitMulEquivInverseLimitCarrier F x) =
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotientMk
        1 (n + 1) x :=
  rfl



/-- Additive form of the algebraic restriction `U^1 ≃ lim U^1/U^(n+1)`. -/
noncomputable def Internal.principalUnitAddEquivInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) :
    Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) ≃+
      Additive (Internal.principalUnitInverseLimitCarrier F) where
  toFun x := Additive.ofMul
    (principalUnitMulEquivInverseLimitCarrier F (Additive.toMul x))
  invFun x := Additive.ofMul
    ((principalUnitMulEquivInverseLimitCarrier F).symm (Additive.toMul x))
  left_inv x := by
    change Additive.ofMul
        ((principalUnitMulEquivInverseLimitCarrier F).symm
          (principalUnitMulEquivInverseLimitCarrier F (Additive.toMul x))) = x
    rw [(principalUnitMulEquivInverseLimitCarrier F).symm_apply_apply]
    rfl
  right_inv x := by
    change Additive.ofMul
        (principalUnitMulEquivInverseLimitCarrier F
          ((principalUnitMulEquivInverseLimitCarrier F).symm
            (Additive.toMul x))) = x
    rw [(principalUnitMulEquivInverseLimitCarrier F).apply_symm_apply]
    rfl
  map_add' x y := by
    change Additive.ofMul
        (principalUnitMulEquivInverseLimitCarrier F
          (Additive.toMul x * Additive.toMul y)) =
      Additive.ofMul
        (principalUnitMulEquivInverseLimitCarrier F (Additive.toMul x) *
          principalUnitMulEquivInverseLimitCarrier F (Additive.toMul y))
    rw [map_mul]

/-- Additive form of the topological inverse-limit equivalence. -/
noncomputable def Internal.principalUnitAddHomeomorphInverseLimitCarrier
    (F : CompleteDVF.{u, v} K) :
    letI : TopologicalSpace F.valuationSubring :=
      (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
    letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
      fun _ => ⊥
    Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) ≃ₜ
      Additive (Internal.principalUnitInverseLimitCarrier F) :=
  Internal.principalUnitHomeomorphInverseLimitCarrier F

/--
The principal-unit homeomorphism to the inverse-limit carrier has the same underlying map as the
algebraic additive equivalence.
-/
@[simp]
theorem Internal.principalUnitAddHomeomorphInverseLimitCarrier_apply
    (F : CompleteDVF.{u, v} K)
    (x : Additive
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    letI : TopologicalSpace F.valuationSubring :=
      (uniformizerPowerIdeal (chosenPrincipalUnitPadicUniformizer F) 1).adicTopology
    letI : (n : ℕ) → TopologicalSpace
        (Internal.principalUnitQuotientCarrier F n) := fun _ => ⊥
    Internal.principalUnitAddHomeomorphInverseLimitCarrier F x =
      Internal.principalUnitAddEquivInverseLimitCarrier F x :=
  rfl

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.FiniteQuotientPadicModule
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# P-adic modules on finite principal-unit quotients

Finite principal-unit quotients have the expected residue-characteristic exponent.
Reduction of p-adic integers therefore supplies canonical module structures, compatible with
the transition maps.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

/-! ## The finite-coordinate p-adic actions -/

/-- The residue degree `f`, chosen from the finite-field identity `q = p^f`. -/
noncomputable def principalUnitResidueDegree
    (F : LocalField.{u, v} K) : ℕ+ := by
  letI := Fintype.ofFinite F.residueField
  exact Classical.choose
    (FiniteField.card F.residueField F.residueCharacteristic)

/--
Establishes the identity `F.residueCharacteristic.Prime ∧ Nat.card F.residueField =
F.residueCharacteristic ^ (principalUnitResidueDegree F : ℕ)`.
-/
theorem residueCharacteristic_prime_and_card_eq_pow_residueDegree
    (F : LocalField.{u, v} K) :
    F.residueCharacteristic.Prime ∧
      Nat.card F.residueField =
        F.residueCharacteristic ^ (principalUnitResidueDegree F : ℕ) := by
  let := Fintype.ofFinite F.residueField
  have h := Classical.choose_spec
    (FiniteField.card F.residueField F.residueCharacteristic)
  refine ⟨h.1, ?_⟩
  simpa [principalUnitResidueDegree, Nat.card_eq_fintype_card] using h.2

/-- The finite-field cardinality identity uniquely determines the residue
degree selected above. -/
theorem principalUnitResidueDegree_unique
    (F : LocalField.{u, v} K) (d : ℕ+)
    (hcard :
      Nat.card F.residueField =
        F.residueCharacteristic ^ (d : ℕ)) :
    d = principalUnitResidueDegree F := by
  have hselected :=
    residueCharacteristic_prime_and_card_eq_pow_residueDegree F
  apply Subtype.ext
  apply Nat.pow_right_injective hselected.1.two_le
  exact hcard.symm.trans hselected.2

/-- The type in `Finite (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)` is finite. -/
instance Internal.principalUnitQuotientCarrier_finite
    (F : LocalField.{u, v} K) (n : ℕ) :
    Finite (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := by
  have : Finite
      (F.valuationSubringˣ ⧸
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) (n + 1)) :=
    higherPrincipalUnitGroup.finite_unitsModHigherPrincipalUnitGroup_of_finite_residue
      F.toCompleteDVF (n + 1)
  exact Finite.of_injective
    (principalUnitQuotientCarrierToFull F.toCompleteDVF n)
    (principalUnitQuotientCarrierToFull_injective F.toCompleteDVF n)

/-- The `n`-th first-principal-unit quotient has cardinality `p^(f*n)`. -/
theorem Internal.card_principalUnitQuotientCarrier_eq_residueCharacteristic_pow
    (F : LocalField.{u, v} K) (n : ℕ) :
    Nat.card (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =
      F.residueCharacteristic ^ ((principalUnitResidueDegree F : ℕ) * n) := by
  have hcard :=
    higherPrincipalUnitGroup.card_principalUnitSubquotient_one_eq_residue_pow_of_uniformizer
      F.toCompleteDVF
      (chosenPrincipalUnitPadicUniformizer_isUniformizer F.toCompleteDVF)
      (Nat.le_add_left 1 n)
  rw [show n + 1 - 1 = n by omega] at hcard
  have hcard' :
      Nat.card (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =
        Nat.card F.residueField ^ n := by
    let e :
        Internal.principalUnitQuotientCarrier F.toCompleteDVF n ≃
          (higherPrincipalUnitGroup F.toCompleteDVF 1 ⧸
            (higherPrincipalUnitGroup F.toCompleteDVF (n + 1)).subgroupOf
              (higherPrincipalUnitGroup F.toCompleteDVF 1)) := by
      change
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration
            F.toCompleteDVF).principalUnitSubquotient 1 (n + 1) ≃
          ((higherPrincipalUnitGroup.toPrincipalUnitFiltration
              F.toCompleteDVF).principalUnitSubgroup 1 ⧸
            ((higherPrincipalUnitGroup.toPrincipalUnitFiltration
              F.toCompleteDVF).principalUnitSubgroup (n + 1)).subgroupOf
                ((higherPrincipalUnitGroup.toPrincipalUnitFiltration
                  F.toCompleteDVF).principalUnitSubgroup 1))
      exact
        (AntitoneSubgroupFiltration.principalUnitSubquotientConcreteEquiv
          (higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF)
          1 (n + 1)).toEquiv
    let : Finite
        (higherPrincipalUnitGroup F.toCompleteDVF 1 ⧸
          (higherPrincipalUnitGroup F.toCompleteDVF (n + 1)).subgroupOf
            (higherPrincipalUnitGroup F.toCompleteDVF 1)) :=
      Finite.of_equiv
        (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)
        e
    calc
      Nat.card (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =
          Nat.card
            (higherPrincipalUnitGroup F.toCompleteDVF 1 ⧸
              (higherPrincipalUnitGroup F.toCompleteDVF (n + 1)).subgroupOf
                (higherPrincipalUnitGroup F.toCompleteDVF 1)) :=
        Nat.card_congr e
      _ = Nat.card F.residueField ^ n := by
        exact hcard
  rw [hcard',
    (residueCharacteristic_prime_and_card_eq_pow_residueDegree F).2,
    pow_mul]

/-- The type in `Finite (DiscretePrincipalUnitQuotient F.toCompleteDVF n)` is finite. -/
instance discretePrincipalUnitQuotientFinite
    (F : LocalField.{u, v} K) (n : ℕ) :
    Finite (DiscretePrincipalUnitQuotient F.toCompleteDVF n) :=
  Finite.of_injective
    (fun x : DiscretePrincipalUnitQuotient F.toCompleteDVF n => x.val)
    (DiscretePrincipalUnitQuotient.equiv F.toCompleteDVF n).injective

/-- A wrapped level quotient has the expected local-field cardinality
`p^(f*n)`. -/
theorem card_discretePrincipalUnitQuotient_eq_residueCharacteristic_pow
    (F : LocalField.{u, v} K) (n : ℕ) :
    Nat.card (DiscretePrincipalUnitQuotient F.toCompleteDVF n) =
      F.residueCharacteristic ^ ((principalUnitResidueDegree F : ℕ) * n) := by
  rw [show
    Nat.card (DiscretePrincipalUnitQuotient F.toCompleteDVF n) =
        Nat.card
          (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) by
    exact
      Nat.card_congr
        (DiscretePrincipalUnitQuotient.equiv F.toCompleteDVF n)]
  calc
    Nat.card
        (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) =
        Nat.card
          (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) :=
      Nat.card_congr Additive.toMul
    _ = F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n) :=
      Internal.card_principalUnitQuotientCarrier_eq_residueCharacteristic_pow F n

/-- Lagrange's theorem gives the exact exponent bound needed to reduce a
p-adic scalar modulo `p^(f*n)`. -/
theorem Internal.principalUnitQuotientCarrier_pow_residueCharacteristic_pow_eq_one
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : Internal.principalUnitQuotientCarrier F.toCompleteDVF n) :
    x ^ (F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n)) = 1 := by
  rw [← card_principalUnitQuotientCarrier_eq_residueCharacteristic_pow F n]
  exact pow_card_eq_one'

/--
Establishes the identity `(F.residueCharacteristic ^ ((principalUnitResidueDegree F : ℕ) * n)) • x
= 0`.
-/
theorem Internal.principalUnitQuotientCarrier_nsmul_residueCharacteristic_pow_eq_zero
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :
    (F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n)) • x = 0 := by
  change Additive.ofMul
      ((Additive.toMul x) ^ (F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n))) = Additive.ofMul 1
  rw [principalUnitQuotientCarrier_pow_residueCharacteristic_pow_eq_one]

/-- The exact exponent bound, stated on the canonical discrete wrapper. -/
theorem discretePrincipalUnitQuotient_nsmul_residueCharacteristic_pow_eq_zero
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : DiscretePrincipalUnitQuotient F.toCompleteDVF n) :
    (F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n)) • x = 0 := by
  apply (DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n).injective
  simpa only [map_nsmul, map_zero,
    DiscretePrincipalUnitQuotient.addEquiv_apply] using
    Internal.principalUnitQuotientCarrier_nsmul_residueCharacteristic_pow_eq_zero
      F n x.val

/-- The canonical `ZMod (p^(f*n))`-module on the `n`-th finite coordinate. -/
@[implicit_reducible]
noncomputable def Internal.principalUnitQuotientCarrierZModModule
    (F : LocalField.{u, v} K) (n : ℕ) :
    Module
      (ZMod (F.residueCharacteristic ^
        ((principalUnitResidueDegree F : ℕ) * n)))
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :=
  AddCommGroup.zmodModule
    (n := F.residueCharacteristic ^
      ((principalUnitResidueDegree F : ℕ) * n))
    (G := Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n))
    (principalUnitQuotientCarrier_nsmul_residueCharacteristic_pow_eq_zero F n)

/-- Restriction of scalars along `Z_p -> ZMod (p^(f*n))`. -/
noncomputable instance Internal.principalUnitQuotientCarrierPadicModule
    (F : LocalField.{u, v} K) (n : ℕ) :
    Module ℤ_[F.residueCharacteristic]
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) := by
  letI := principalUnitQuotientCarrierZModModule F n
  exact Module.compHom _
    (PadicInt.toZModPow ((principalUnitResidueDegree F : ℕ) * n))

/--
Equips the target in `Module ℤ_[F.residueCharacteristic] (DiscretePrincipalUnitQuotient
F.toCompleteDVF n)` with the indicated module structure.
-/
noncomputable instance discretePrincipalUnitQuotientPadicModule
    (F : LocalField.{u, v} K) (n : ℕ) :
    Module ℤ_[F.residueCharacteristic]
      (DiscretePrincipalUnitQuotient F.toCompleteDVF n) :=
  AddEquiv.module
    (β := Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n))
    ℤ_[F.residueCharacteristic]
    (DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n)

/--
Establishes the identity `DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n (a • x) = a •
DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n x`.
-/
@[simp]
theorem DiscretePrincipalUnitQuotient.addEquiv_map_smul
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : ℤ_[F.residueCharacteristic])
    (x : DiscretePrincipalUnitQuotient F.toCompleteDVF n) :
    DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n (a • x) =
      a • DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n x :=
  rfl

/-- The finite-coordinate scalar written explicitly through reduction of a
p-adic integer modulo `p^(f*n)`. -/
noncomputable def Internal.principalUnitQuotientCarrierPadicScalar
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :
    Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := by
  letI := principalUnitQuotientCarrierZModModule F n
  exact PadicInt.toZModPow
    ((principalUnitResidueDegree F : ℕ) * n) a • x

/-- Establishes the identity `principalUnitQuotientCarrierPadicScalar F n a x = a • x`. -/
@[simp] theorem Internal.principalUnitQuotientCarrierPadicScalar_eq_smul
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :
    principalUnitQuotientCarrierPadicScalar F n a x = a • x :=
  rfl

/-- Joint continuity of the p-adic scalar action on one finite discrete
coordinate. -/
theorem Internal.continuous_principalUnitQuotientCarrierPadicScalar
    (F : LocalField.{u, v} K) (n : ℕ) :
    letI : TopologicalSpace
        (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := ⊥
    Continuous fun z : ℤ_[F.residueCharacteristic] ×
        Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =>
      principalUnitQuotientCarrierPadicScalar F n z.1 z.2 := by
  let p := F.residueCharacteristic
  let f : ℕ := principalUnitResidueDegree F
  let : TopologicalSpace
      (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := ⊥
  let : DiscreteTopology
      (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := ⟨rfl⟩
  let : TopologicalSpace (ZMod (p ^ (f * n))) := ⊥
  let : DiscreteTopology (ZMod (p ^ (f * n))) := ⟨rfl⟩
  let : Module (ZMod (p ^ (f * n)))
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) := by
    simpa [p, f] using principalUnitQuotientCarrierZModModule F n
  have hred : Continuous fun z : ℤ_[F.residueCharacteristic] ×
      Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =>
      PadicInt.toZModPow (f * n) z.1 :=
    (Internal.continuous_padicIntToZModPow p (f * n)).comp continuous_fst
  have hact : Continuous fun z : ZMod (p ^ (f * n)) ×
      Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =>
      z.1 • z.2 :=
    continuous_of_discreteTopology
  change Continuous fun z : ℤ_[F.residueCharacteristic] ×
      Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) =>
    PadicInt.toZModPow (f * n) z.1 • z.2
  exact hact.comp (hred.prodMk continuous_snd)

/--
The specified map is continuous: `Continuous fun z : ℤ_[F.residueCharacteristic] ×
DiscretePrincipalUnitQuotient F.toCompleteDVF n => z.1 • z.2`.
-/
theorem continuous_discretePrincipalUnitQuotientPadic_smul
    (F : LocalField.{u, v} K) (n : ℕ) :
    Continuous fun z : ℤ_[F.residueCharacteristic] ×
        DiscretePrincipalUnitQuotient F.toCompleteDVF n =>
      z.1 • z.2 := by
  let : TopologicalSpace
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) := ⊥
  let : DiscreteTopology
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) := ⟨rfl⟩
  let e : DiscretePrincipalUnitQuotient F.toCompleteDVF n ≃ₜ
      Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n) :=
    { toEquiv := DiscretePrincipalUnitQuotient.equiv F.toCompleteDVF n
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hpair : Continuous fun z : ℤ_[F.residueCharacteristic] ×
      DiscretePrincipalUnitQuotient F.toCompleteDVF n =>
      (z.1, e z.2) :=
    continuous_fst.prodMk (e.continuous.comp continuous_snd)
  have h := e.continuous_symm.comp
    ((Internal.continuous_principalUnitQuotientCarrierPadicScalar F n).comp hpair)
  refine h.congr fun z => ?_
  apply e.injective
  simp only [Function.comp_apply, e.apply_symm_apply]
  change
    Internal.principalUnitQuotientCarrierPadicScalar F n z.1
        (DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n z.2) =
      DiscretePrincipalUnitQuotient.addEquiv F.toCompleteDVF n (z.1 • z.2)
  rw [Internal.principalUnitQuotientCarrierPadicScalar_eq_smul,
    DiscretePrincipalUnitQuotient.addEquiv_map_smul]

/-- Reduction between finite principal-unit quotients is `Z_p`-linear.  The
key point is compatibility of `toZModPow` with the cast from level `f*n` to
level `f*m`. -/
theorem Internal.principalUnitQuotientCarrierTransitionAdd_map_smul
    (F : LocalField.{u, v} K) {m n : ℕ} (hmn : m ≤ n)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) :
    principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn (a • x) =
      a • principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn x := by
  let f : ℕ := principalUnitResidueDegree F
  let p : ℕ := F.residueCharacteristic
  have hlevels : f * m ≤ f * n := Nat.mul_le_mul_left f hmn
  let sourceModule : Module (ZMod (p ^ (f * n)))
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF n)) := by
    simpa [p, f] using principalUnitQuotientCarrierZModModule F n
  let targetModule : Module (ZMod (p ^ (f * m)))
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF m)) := by
    simpa [p, f] using principalUnitQuotientCarrierZModModule F m
  let targetModuleAtN : Module (ZMod (p ^ (f * n)))
      (Additive (Internal.principalUnitQuotientCarrier F.toCompleteDVF m)) :=
    Module.compHom _
      (ZMod.castHom (pow_dvd_pow p hlevels) (ZMod (p ^ (f * m))))
  change
    principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn
        (PadicInt.toZModPow (f * n) a • x) =
      PadicInt.toZModPow (f * m) a •
        principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn x
  calc
    principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn
        (PadicInt.toZModPow (f * n) a • x) =
        PadicInt.toZModPow (f * n) a •
          principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn x :=
      ZMod.map_smul
        (principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn)
        _ _
    _ = (PadicInt.toZModPow (f * n) a).cast •
          principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn x := rfl
    _ = PadicInt.toZModPow (f * m) a •
          principalUnitQuotientCarrierTransitionAdd F.toCompleteDVF hmn x := by
      rw [PadicInt.cast_toZModPow (f * m) (f * n) hlevels]

namespace DiscretePrincipalUnitQuotient

/-- Wrapped coordinate reduction is `Z_p`-linear. -/
noncomputable def transitionLinear
    (F : LocalField.{u, v} K) {m n : ℕ} (hmn : m ≤ n) :
    DiscretePrincipalUnitQuotient F.toCompleteDVF n →ₗ[
      ℤ_[F.residueCharacteristic]]
      DiscretePrincipalUnitQuotient F.toCompleteDVF m where
  toFun := transition F.toCompleteDVF hmn
  map_add' := fun x y => (transition F.toCompleteDVF hmn).map_add x y
  map_smul' a x := by
    have hx : (a • x).val = a • x.val := by
      simpa only [addEquiv_apply] using
        addEquiv_map_smul F n a x
    have hy :
        (a • transition F.toCompleteDVF hmn x).val =
          a • (transition F.toCompleteDVF hmn x).val := by
      simpa only [addEquiv_apply] using
        addEquiv_map_smul F m a (transition F.toCompleteDVF hmn x)
    apply (addEquiv F.toCompleteDVF m).injective
    simpa only [addEquiv_apply, val_transition, RingHom.id_apply, hx, hy] using
      Internal.principalUnitQuotientCarrierTransitionAdd_map_smul
        F hmn a x.val

end DiscretePrincipalUnitQuotient

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end

end
