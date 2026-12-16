-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0085
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.Analytic.LogExpSeries.Homomorphisms
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
/-!
Packages the convergent logarithm and exponential series as additive and multiplicative
homomorphisms on their natural nonarchimedean domains.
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

/-- Finite logarithm polynomials of a first principal unit. -/
noncomputable def principalUnitLogPartialSumOfWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) : K :=
  logOnePlusPartialSumField (principalUnitSubOneOfWithZeroValuation v u) hnK N

/-- Establishes the identity `principalUnitLogPartialSumOfWithZeroValuation v u hnK 0 = 0`. -/
@[simp] theorem principalUnitLogPartialSum_zero_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    principalUnitLogPartialSumOfWithZeroValuation v u hnK 0 = 0 := by
  simp [principalUnitLogPartialSumOfWithZeroValuation]

/--
Establishes the identity `principalUnitLogPartialSumOfWithZeroValuation v u hnK 1 =
principalUnitSubOneOfWithZeroValuation v u`.
-/
@[simp] theorem principalUnitLogPartialSum_one_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    principalUnitLogPartialSumOfWithZeroValuation v u hnK 1 =
      principalUnitSubOneOfWithZeroValuation v u := by
  simp [principalUnitLogPartialSumOfWithZeroValuation]

/--
Establishes the identity `principalUnitLogSeriesOfWithZeroValuation v (1 :
(CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) hnK = 0`.
-/
@[simp] theorem principalUnitLogSeries_one_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    principalUnitLogSeriesOfWithZeroValuation v
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
        hnK = 0 := by
  simp [principalUnitLogSeriesOfWithZeroValuation]

/-- Above the usual `1/(p-1)` threshold, the principal-unit logarithm has the
same valuation as the additive parameter `u - 1`. -/
theorem principalUnitLogSeries_valuation_eq_subOne_of_inv_sub_one_lt
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0)
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    v (principalUnitLogSeriesOfWithZeroValuation v u hnK) =
      v (principalUnitSubOneOfWithZeroValuation v u) := by
  have hvx :
      v (principalUnitSubOneOfWithZeroValuation v u) <
        (1 : WithZero (Multiplicative ℤ)) :=
    principalUnitSubOne_val_lt_one_ofWithZeroValuation v u
  simpa [principalUnitLogSeriesOfWithZeroValuation] using
    valuation_logOnePlusSeriesField_eq_self_of_inv_sub_one_lt
      (v := v) (p := p)
      (x := principalUnitSubOneOfWithZeroValuation v u) hne
      hnK hnval hvx hthreshold hcomplete

/-- Above the usual `1/(p-1)` threshold, the principal-unit logarithm is
nonzero away from the identity. -/
theorem principalUnitLogSeries_ne_zero_of_inv_sub_one_lt
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0)
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v u hnK ≠ 0 := by
  intro hzero
  have hv :
      v (principalUnitLogSeriesOfWithZeroValuation v u hnK) =
        v (principalUnitSubOneOfWithZeroValuation v u) :=
    principalUnitLogSeries_valuation_eq_subOne_of_inv_sub_one_lt
      (v := v) (p := p) u hnK hnval hne hthreshold hcomplete
  rw [hzero, map_zero] at hv
  exact ((_root_.Valuation.ne_zero_iff v).2 hne) hv.symm

/-- On a threshold-controlled principal-unit domain, the logarithm has kernel
exactly the identity element. -/
theorem principalUnitLogSeries_eq_zero_iff_subOne_eq_zero_of_inv_sub_one_lt
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hthreshold : ∀ hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0,
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v u hnK = 0 ↔
      principalUnitSubOneOfWithZeroValuation v u = 0 := by
  constructor
  · intro hlog
    by_contra hne
    exact
      (principalUnitLogSeries_ne_zero_of_inv_sub_one_lt
        (v := v) (p := p) u hnK hnval hne (hthreshold hne) hcomplete)
        hlog
  · intro hsub
    simp [principalUnitLogSeriesOfWithZeroValuation, hsub]

/-- On a threshold-controlled principal-unit domain, the logarithm has kernel
exactly the identity. -/
theorem principalUnitLogSeries_eq_zero_iff_eq_one_of_inv_sub_one_lt
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hthreshold : ∀ hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0,
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v u hnK = 0 ↔
      u = (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  rw [principalUnitLogSeries_eq_zero_iff_subOne_eq_zero_of_inv_sub_one_lt
    (v := v) (p := p) u hnK hnval hthreshold hcomplete]
  exact principalUnitSubOne_eq_zero_iff_ofWithZeroValuation v u

/-- If `u - 1` lies in the normalized exponential convergence ball and the
logarithm threshold holds, then `Log(u)` also lies in the exponential
convergence ball. -/
theorem principalUnitLogSeries_val_lt_exp_neg_one_of_subOne_val_lt_exp_neg_one
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0)
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hsubExp :
      v (principalUnitSubOneOfWithZeroValuation v u) <
        WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    v (principalUnitLogSeriesOfWithZeroValuation v u hnK) <
      WithZero.exp (-1 : ℤ) := by
  have hv :
      v (principalUnitLogSeriesOfWithZeroValuation v u hnK) =
        v (principalUnitSubOneOfWithZeroValuation v u) :=
    principalUnitLogSeries_valuation_eq_subOne_of_inv_sub_one_lt
      (v := v) (p := p) u hnK hnval hne hthreshold hcomplete
  rw [hv]
  exact hsubExp

/-- On a threshold-controlled domain where `Log(u)` lies in the exponential
convergence ball, the composite `Exp(Log(u))` has kernel exactly the identity. -/
theorem principalUnitExpSeries_logSeries_eq_one_iff_eq_one_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnKexp : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hnKlog : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hvlogExp :
      v (principalUnitLogSeriesOfWithZeroValuation v u hnKlog) <
        WithZero.exp (-1 : ℤ))
    (hthreshold : ∀ hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0,
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p)
        (principalUnitLogSeriesOfWithZeroValuation v u hnKlog)
        hnKexp hnvalExp hvlogExp hcomplete =
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) ↔
      u = (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  rw [principalUnitExpSeries_eq_one_iff_ofWithZeroValuation
    (v := v) (p := p)
    (x := principalUnitLogSeriesOfWithZeroValuation v u hnKlog)
    hnKexp hnvalExp hvlogExp hcomplete]
  exact
    principalUnitLogSeries_eq_zero_iff_eq_one_of_inv_sub_one_lt
      (v := v) (p := p) u hnKlog hnvalLog hthreshold hcomplete

/-- On the common convergence and threshold domain, the composite
`Log(Exp(x))` has the same valuation as `x`. -/
theorem principalUnitLogSeries_expSeries_valuation_eq_self_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnKexp : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hnKlog : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    v (principalUnitLogSeriesOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnKexp hnvalExp hvx hcomplete) hnKlog) =
      v x := by
  let u :=
    principalUnitExpSeriesOfWithZeroValuation
      (v := v) (p := p) x hnKexp hnvalExp hvx hcomplete
  have hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0 := by
    dsimp [u]
    exact
      principalUnitSubOne_expSeries_ne_zero_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnKexp hnvalExp hvx hcomplete
  have hthresholdSub :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ) := by
    dsimp [u]
    exact
      principalUnitSubOne_expSeries_threshold_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnKexp hnvalExp hvx hthreshold
        hcomplete hne
  have hvlog :
      v (principalUnitLogSeriesOfWithZeroValuation v u hnKlog) =
        v (principalUnitSubOneOfWithZeroValuation v u) :=
    principalUnitLogSeries_valuation_eq_subOne_of_inv_sub_one_lt
      (v := v) (p := p) u hnKlog hnvalLog hne hthresholdSub hcomplete
  have hvsub :
      v (principalUnitSubOneOfWithZeroValuation v u) = v x := by
    dsimp [u]
    exact
      principalUnitSubOne_expSeries_valuation_eq_self_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnKexp hnvalExp hvx hcomplete
  exact hvlog.trans hvsub

/-- On the common convergence and threshold domain, `Log(Exp(x))` is nonzero
for nonzero `x`. -/
theorem principalUnitLogSeries_expSeries_ne_zero_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnKexp : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hnKlog : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnKexp hnvalExp hvx hcomplete) hnKlog ≠ 0 := by
  intro hzero
  have hv :
      v (principalUnitLogSeriesOfWithZeroValuation v
        (principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) x hnKexp hnvalExp hvx hcomplete) hnKlog) =
        v x :=
    principalUnitLogSeries_expSeries_valuation_eq_self_ofWithZeroValuation
      (v := v) (p := p) (x := x) hx hnKexp hnvalExp hnKlog hnvalLog
      hvx hthreshold hcomplete
  rw [hzero, map_zero] at hv
  exact ((_root_.Valuation.ne_zero_iff v).2 hx) hv.symm

/-- On the common convergence and threshold domain, the composite
`Log ∘ Exp` has trivial kernel. -/
theorem principalUnitLogSeries_expSeries_eq_zero_iff_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K}
    (hnKexp : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hnKlog : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hthreshold : ∀ hx : x ≠ 0,
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnKexp hnvalExp hvx hcomplete) hnKlog = 0 ↔
      x = 0 := by
  constructor
  · intro hlog
    by_contra hx
    exact
      (principalUnitLogSeries_expSeries_ne_zero_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnKexp hnvalExp hnKlog hnvalLog
        hvx (hthreshold hx) hcomplete) hlog
  · intro hx
    subst x
    have hExp :
        principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) (0 : K) hnKexp hnvalExp hvx hcomplete =
          (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :=
      (principalUnitExpSeries_eq_one_iff_ofWithZeroValuation
        (v := v) (p := p) (x := (0 : K)) hnKexp hnvalExp hvx hcomplete).2 rfl
    simp [hExp]

/-- Product of principal units, rewritten as the `log(1 + z)` argument for
`z = (u - 1) + (w - 1) + (u - 1)(w - 1)`. -/
theorem principalUnitLogSeries_mul_argument_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK =
      logOnePlusSeriesFieldOfWithZeroValuation v
        (principalUnitSubOneOfWithZeroValuation v u +
          principalUnitSubOneOfWithZeroValuation v w +
            principalUnitSubOneOfWithZeroValuation v u *
              principalUnitSubOneOfWithZeroValuation v w) hnK := by
  simp [principalUnitLogSeriesOfWithZeroValuation,
    principalUnitSubOne_mul_ofWithZeroValuation]

/-- Finite-logarithm-polynomial version of
`principalUnitLogSeries_mul_argument_ofWithZeroValuation`. -/
theorem principalUnitLogPartialSum_mul_argument_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) :
    principalUnitLogPartialSumOfWithZeroValuation v (u * w) hnK N =
      logOnePlusPartialSumField
        (principalUnitSubOneOfWithZeroValuation v u +
          principalUnitSubOneOfWithZeroValuation v w +
            principalUnitSubOneOfWithZeroValuation v u *
              principalUnitSubOneOfWithZeroValuation v w) hnK N := by
  simp [principalUnitLogPartialSumOfWithZeroValuation,
    principalUnitSubOne_mul_ofWithZeroValuation]

/-- The logarithm series for a product of first principal units, written with
the explicit product argument `(u - 1) + (w - 1) + (u - 1)(w - 1)`. -/
theorem hasSum_principalUnitLogSeries_mul_argument_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        signedLogSeriesTermField
          (principalUnitSubOneOfWithZeroValuation v u +
            principalUnitSubOneOfWithZeroValuation v w +
              principalUnitSubOneOfWithZeroValuation v u *
                principalUnitSubOneOfWithZeroValuation v w) hnK n)
      (principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hvu :
      v (principalUnitSubOneOfWithZeroValuation v u) <
        (1 : WithZero (Multiplicative ℤ)) :=
    principalUnitSubOne_val_lt_one_ofWithZeroValuation v u
  have hvw :
      v (principalUnitSubOneOfWithZeroValuation v w) <
        (1 : WithZero (Multiplicative ℤ)) :=
    principalUnitSubOne_val_lt_one_ofWithZeroValuation v w
  have hsum :=
    hasSum_signedLogSeriesTermField_logOnePlusSeriesField_mul_argument
      (v := v) (p := p)
      (principalUnitSubOneOfWithZeroValuation v u)
      (principalUnitSubOneOfWithZeroValuation v w)
      hnK hnval hvu hvw hcomplete
  simpa [principalUnitLogSeries_mul_argument_ofWithZeroValuation] using hsum

/-- Finite logarithm polynomials for a product of first principal units
converge to the product logarithm-series value, in the explicit
`(u - 1) + (w - 1) + (u - 1)(w - 1)` argument form. -/
theorem tendsto_principalUnitLogPartialSum_mul_argument_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun N : ℕ =>
        logOnePlusPartialSumField
          (principalUnitSubOneOfWithZeroValuation v u +
            principalUnitSubOneOfWithZeroValuation v w +
              principalUnitSubOneOfWithZeroValuation v u *
                principalUnitSubOneOfWithZeroValuation v w) hnK N)
      atTop (𝓝 (principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_principalUnitLogSeries_mul_argument_ofWithZeroValuation
      (v := v) (p := p) u w hnK hnval hcomplete
  simpa [logOnePlusPartialSumField] using hsum.tendsto_sum_nat

/-- The principal-unit logarithm series has the value
`principalUnitLogSeriesOfWithZeroValuation`. -/
theorem hasSum_principalUnitLogSeries_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        signedLogSeriesTermField
          (principalUnitSubOneOfWithZeroValuation v u) hnK n)
      (principalUnitLogSeriesOfWithZeroValuation v u hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hvx :
      v (principalUnitSubOneOfWithZeroValuation v u) <
        (1 : WithZero (Multiplicative ℤ)) :=
    principalUnitSubOne_val_lt_one_ofWithZeroValuation v u
  simpa [principalUnitLogSeriesOfWithZeroValuation] using
    hasSum_signedLogSeriesTermField_logOnePlusSeriesField_ofWithZeroValuation_of_lt_one
      (v := v) (p := p)
      (principalUnitSubOneOfWithZeroValuation v u) hnK hnval hvx hcomplete

/-- The finite logarithm polynomials of a first principal unit converge to the
principal-unit logarithm-series value. -/
theorem tendsto_principalUnitLogPartialSum_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun N : ℕ =>
        principalUnitLogPartialSumOfWithZeroValuation v u hnK N)
      atTop (𝓝 (principalUnitLogSeriesOfWithZeroValuation v u hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hvx :
      v (principalUnitSubOneOfWithZeroValuation v u) <
        (1 : WithZero (Multiplicative ℤ)) :=
    principalUnitSubOne_val_lt_one_ofWithZeroValuation v u
  simpa [principalUnitLogPartialSumOfWithZeroValuation,
    principalUnitLogSeriesOfWithZeroValuation] using
    tendsto_logOnePlusPartialSumField_ofWithZeroValuation_of_lt_one
      (v := v) (p := p)
      (principalUnitSubOneOfWithZeroValuation v u) hnK hnval hvx hcomplete

/-- The termwise sum of the two principal-unit logarithm series has value
`Log(u) + Log(w)`. -/
theorem hasSum_principalUnitLogSeries_add_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        signedLogSeriesTermField
            (principalUnitSubOneOfWithZeroValuation v u) hnK n +
          signedLogSeriesTermField
            (principalUnitSubOneOfWithZeroValuation v w) hnK n)
      (principalUnitLogSeriesOfWithZeroValuation v u hnK +
        principalUnitLogSeriesOfWithZeroValuation v w hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    (hasSum_principalUnitLogSeries_ofWithZeroValuation
      (v := v) (p := p) u hnK hnval hcomplete).add
      (hasSum_principalUnitLogSeries_ofWithZeroValuation
        (v := v) (p := p) w hnK hnval hcomplete)

/-- Finite logarithm polynomials for two principal units add term by term. -/
theorem principalUnitLogPartialSum_add_eq_sum_add_terms_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) :
    principalUnitLogPartialSumOfWithZeroValuation v u hnK N +
        principalUnitLogPartialSumOfWithZeroValuation v w hnK N =
      ∑ n ∈ Finset.range N,
        (signedLogSeriesTermField
            (principalUnitSubOneOfWithZeroValuation v u) hnK n +
          signedLogSeriesTermField
            (principalUnitSubOneOfWithZeroValuation v w) hnK n) := by
  simpa [principalUnitLogPartialSumOfWithZeroValuation] using
    logOnePlusPartialSumField_add_eq_sum_add_terms
      (principalUnitSubOneOfWithZeroValuation v u)
      (principalUnitSubOneOfWithZeroValuation v w) hnK N

/-- The sum of two finite principal-unit logarithm polynomials converges to
`Log(u) + Log(w)`. -/
theorem tendsto_principalUnitLogPartialSum_add_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun N : ℕ =>
        principalUnitLogPartialSumOfWithZeroValuation v u hnK N +
          principalUnitLogPartialSumOfWithZeroValuation v w hnK N)
      atTop
      (𝓝 (principalUnitLogSeriesOfWithZeroValuation v u hnK +
        principalUnitLogSeriesOfWithZeroValuation v w hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hu :=
    tendsto_principalUnitLogPartialSum_ofWithZeroValuation
      (v := v) (p := p) u hnK hnval hcomplete
  have hw :=
    tendsto_principalUnitLogPartialSum_ofWithZeroValuation
      (v := v) (p := p) w hnK hnval hcomplete
  exact hu.add hw

/-- If two convergent field-valued sequences differ by a sequence converging
to zero, then their limits agree.  This is the topological endpoint used to
turn the formal logarithm product defect into actual additivity of the local
logarithm. -/
theorem eq_of_tendsto_sub_zero
    [TopologicalSpace K] [T2Space K] [ContinuousAdd K] [ContinuousNeg K]
    {f g : ℕ → K} {a b : K}
    (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b))
    (hsub : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    a = b := by
  have hfg :
      Tendsto (fun n => (f n - g n) + g n) atTop (𝓝 (0 + b)) :=
    hsub.add hg
  have hf' : Tendsto f atTop (𝓝 b) := by
    simpa [sub_eq_add_neg, add_assoc] using hfg
  exact tendsto_nhds_unique hf hf'

/-- The principal-unit logarithm product defect is the same as the field-level
defect for the two additive parameters `u - 1` and `w - 1`. -/
theorem principalUnitLogPartialSum_product_defect_eq_field_defect_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) :
    principalUnitLogPartialSumOfWithZeroValuation v (u * w) hnK N -
        (principalUnitLogPartialSumOfWithZeroValuation v u hnK N +
          principalUnitLogPartialSumOfWithZeroValuation v w hnK N) =
      logOnePlusPartialSumField
          (principalUnitSubOneOfWithZeroValuation v u +
            principalUnitSubOneOfWithZeroValuation v w +
              principalUnitSubOneOfWithZeroValuation v u *
                principalUnitSubOneOfWithZeroValuation v w) hnK N -
        (logOnePlusPartialSumField
            (principalUnitSubOneOfWithZeroValuation v u) hnK N +
          logOnePlusPartialSumField
            (principalUnitSubOneOfWithZeroValuation v w) hnK N) := by
  rw [principalUnitLogPartialSum_mul_argument_ofWithZeroValuation]
  simp [principalUnitLogPartialSumOfWithZeroValuation]

/-- Principal-unit logarithm additivity reduced to the one remaining analytic
bridge: the difference between the product logarithm partial sums and the
sum of the two logarithm partial sums tends to zero.  The formal identity
proved above supplies the coefficient cancellation for this defect; this
lemma records the exact topological endpoint needed by the field-unit logarithm theorem. -/
theorem principalUnitLogSeries_mul_eq_add_of_tendsto_defect_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      Tendsto
        (fun N : ℕ =>
          principalUnitLogPartialSumOfWithZeroValuation v (u * w) hnK N -
            (principalUnitLogPartialSumOfWithZeroValuation v u hnK N +
              principalUnitLogPartialSumOfWithZeroValuation v w hnK N))
        atTop (𝓝 (0 : K))) :
    principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK =
      principalUnitLogSeriesOfWithZeroValuation v u hnK +
        principalUnitLogSeriesOfWithZeroValuation v w hnK := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hprod :=
    tendsto_principalUnitLogPartialSum_ofWithZeroValuation
      (v := v) (p := p) (u * w) hnK hnval hcomplete
  have hadd :=
    tendsto_principalUnitLogPartialSum_add_ofWithZeroValuation
      (v := v) (p := p) u w hnK hnval hcomplete
  exact
    eq_of_tendsto_sub_zero
      (K := K) hprod hadd hdefect

/-- Field-level version of
`principalUnitLogSeries_mul_eq_add_of_tendsto_defect_ofWithZeroValuation`.
After this reduction, the remaining analytic work for the field-unit logarithm theorem is to
prove that the displayed field-level defect tends to zero from the formal
coefficient identity. -/
theorem principalUnitLogSeries_mul_eq_add_of_tendsto_field_defect_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      Tendsto
        (fun N : ℕ =>
          logOnePlusPartialSumField
              (principalUnitSubOneOfWithZeroValuation v u +
                principalUnitSubOneOfWithZeroValuation v w +
                  principalUnitSubOneOfWithZeroValuation v u *
                    principalUnitSubOneOfWithZeroValuation v w) hnK N -
            (logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u) hnK N +
              logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v w) hnK N))
        atTop (𝓝 (0 : K))) :
    principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK =
      principalUnitLogSeriesOfWithZeroValuation v u hnK +
        principalUnitLogSeriesOfWithZeroValuation v w hnK := by
  apply principalUnitLogSeries_mul_eq_add_of_tendsto_defect_ofWithZeroValuation
    (v := v) (p := p) u w hnK hnval hcomplete
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  simpa [principalUnitLogPartialSum_product_defect_eq_field_defect_ofWithZeroValuation
    (v := v) u w hnK] using hdefect

/-- Principal-unit logarithm as a multiplicative homomorphism, conditional only
on the remaining field-level defect convergence.  The codomain is written as
`Multiplicative K`, so multiplication there is addition in the local field. -/
noncomputable def principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K))) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1 →*
      Multiplicative K where
  toFun u := Multiplicative.ofAdd
    (principalUnitLogSeriesOfWithZeroValuation v u hnK)
  map_one' := by
    simp
  map_mul' u w := by
    change
      Multiplicative.ofAdd
          (principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK) =
        Multiplicative.ofAdd
          (principalUnitLogSeriesOfWithZeroValuation v u hnK +
            principalUnitLogSeriesOfWithZeroValuation v w hnK)
    rw [principalUnitLogSeries_mul_eq_add_of_tendsto_field_defect_ofWithZeroValuation
      (v := v) (p := p) u w hnK hnval hcomplete (hdefect u w)]

/--
Establishes the identity `Multiplicative.toAdd
(principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation (v := v) (p := p) hnK hnval
hcomplete hdefect u) = principalUnitLogSeriesOfWithZeroValuation v u hnK`.
-/
@[simp] theorem principalUnitLogSeriesHom_apply_toAdd_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K)))
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    Multiplicative.toAdd
        (principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
          (v := v) (p := p) hnK hnval hcomplete hdefect u) =
      principalUnitLogSeriesOfWithZeroValuation v u hnK := by
  rfl

/-- A homomorphism on first principal units extends to the three-factor
decomposition of `Kˣ` by killing the Teichmuller root factor and the
uniformizer factor.  This is the algebraic extension shape used in the field-unit logarithm theorem after the principal-unit logarithm has been proved additive. -/
noncomputable def fieldUnitDecompositionLogHomOfPrincipalUnitHom
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) :
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F →*
      Multiplicative A where
  toFun z := φ z.1.2
  map_one' := by
    simp
  map_mul' z w := by
    simp

/--
The defining evaluation formula for `fieldUnitDecompositionLogHomOfPrincipalUnitHom` is
`fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ z = φ z.1.2`.
-/
@[simp] theorem fieldUnitDecompositionLogHomOfPrincipalUnitHom_apply
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (z : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F) :
    fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ z = φ z.1.2 :=
  rfl

/--
Establishes the identity `fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ ((ζ, 1), (1 :
Multiplicative ℤ)) = 1`.
-/
@[simp] theorem fieldUnitDecompositionLogHomOfPrincipalUnitHom_root
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (ζ : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ
        ((ζ, 1), (1 : Multiplicative ℤ)) = 1 := by
  simp

/--
Establishes the identity `fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ (((1 :
CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u), (1 : Multiplicative ℤ)) = φ
u`.
-/
@[simp] theorem fieldUnitDecompositionLogHomOfPrincipalUnitHom_principal
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ
        (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u),
          (1 : Multiplicative ℤ)) = φ u := by
  simp

/--
Establishes the identity `fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ (((1 :
CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), (1 :
(CompleteDVF.higherPrincipalUnitGroup F) 1)), Multiplicative.ofAdd m) = 1`.
-/
@[simp] theorem fieldUnitDecompositionLogHomOfPrincipalUnitHom_uniformizer
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (m : ℤ) :
    fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ
        (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F),
            (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)),
          Multiplicative.ofAdd m) = 1 := by
  simp

/-- A field-unit logarithm homomorphism obtained from a chosen the uniformizer–residue–principal-unit decomposition
three-factor decomposition and a principal-unit logarithm homomorphism. -/
noncomputable def fieldUnitLogHomOfPrincipalUnitHom
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) :
    Kˣ →* Multiplicative A :=
  (fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ).comp
    e.symm.toMonoidHom

/--
The defining evaluation formula for `fieldUnitLogHomOfPrincipalUnitHom` is
`fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = φ ((e.symm x).1.2)`.
-/
@[simp] theorem fieldUnitLogHomOfPrincipalUnitHom_apply
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (x : Kˣ) :
    fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x =
      φ ((e.symm x).1.2) :=
  rfl

/-- Establishes the identity `fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = φ z.1.2`. -/
theorem fieldUnitLogHomOfPrincipalUnitHom_apply_of_decomposition_eq
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (z : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F)
    {x : Kˣ} (hx : e z = x) :
    fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = φ z.1.2 := by
  subst x
  simp

/-- Establishes the identity `fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = 1`. -/
theorem fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_root_decomposition
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (ζ : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)
    {x : Kˣ}
    (hx : e ((ζ, 1), (1 : Multiplicative ℤ)) = x) :
    fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = 1 := by
  simpa using
    fieldUnitLogHomOfPrincipalUnitHom_apply_of_decomposition_eq
      (F := F) e φ ((ζ, 1), (1 : Multiplicative ℤ)) hx

/-- Establishes the identity `fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = φ u`. -/
theorem fieldUnitLogHomOfPrincipalUnitHom_eq_of_principal_decomposition
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) {x : Kˣ}
    (hx :
      e (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F),
          u), (1 : Multiplicative ℤ)) = x) :
    fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = φ u := by
  simpa using
    fieldUnitLogHomOfPrincipalUnitHom_apply_of_decomposition_eq
      (F := F) e φ
      (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u),
        (1 : Multiplicative ℤ)) hx

/-- Establishes the identity `fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = 1`. -/
theorem fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_uniformizer_decomposition
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (m : ℤ) {x : Kˣ}
    (hx :
      e (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F),
          (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)),
        Multiplicative.ofAdd m) = x) :
    fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = 1 := by
  simpa using
    fieldUnitLogHomOfPrincipalUnitHom_apply_of_decomposition_eq
      (F := F) e φ
      (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F),
          (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)),
        Multiplicative.ofAdd m) hx

/-- public root-factor value of the field-unit logarithm constructed from
the complete-DVF uniformizer decomposition. -/
theorem fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_completeDVF_root
    (F : CompleteDVF K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (ζ : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    fieldUnitLogHomOfPrincipalUnitHom
        (F := F)
        (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ) φ
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ)) = 1 := by
  apply fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_root_decomposition
    (F := F)
    (e :=
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ)
    (φ := φ) (ζ := ζ)
  simp [_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]

/-- public principal-unit value of the field-unit logarithm constructed
from the complete-DVF uniformizer decomposition. -/
theorem fieldUnitLogHomOfPrincipalUnitHom_eq_of_completeDVF_principal
    (F : CompleteDVF K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    fieldUnitLogHomOfPrincipalUnitHom
        (F := F)
        (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ) φ
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (u : F.valuationSubringˣ)) = φ u := by
  apply fieldUnitLogHomOfPrincipalUnitHom_eq_of_principal_decomposition
    (F := F)
    (e :=
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ)
    (φ := φ) (u := u)
  simp [_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]

/-- public uniformizer value of the field-unit logarithm constructed from
the complete-DVF uniformizer decomposition: the selected uniformizer is sent to
zero, written as `1` in `Multiplicative A`. -/
theorem fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_completeDVF_uniformizer
    (F : CompleteDVF K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) :
    fieldUnitLogHomOfPrincipalUnitHom
        (F := F)
        (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ) φ
        (Units.mk0 (π : K) hπ.ne_zero) = 1 := by
  apply fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_uniformizer_decomposition
    (F := F)
    (e :=
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ)
    (φ := φ) (m := 1)
  simp [_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]

/-- Conditional field-unit logarithm for the field-unit logarithm theorem: once the remaining
field-level defect convergence proves additivity on `U¹`, the resulting
principal-unit logarithm extends over a chosen field-unit decomposition by
sending the root and uniformizer factors to zero. -/
noncomputable def fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    (e :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors
          (completeDVFOfWithZeroValuation v) ≃* Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K))) :
    Kˣ →* Multiplicative K :=
  fieldUnitLogHomOfPrincipalUnitHom
    (F := completeDVFOfWithZeroValuation v) e
    (principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
      (v := v) (p := p) hnK hnval hcomplete hdefect)

/-- public conditional logarithm on `Kˣ`, using the complete-DVF
uniformizer decomposition supplied by the uniformizer–residue–principal-unit decomposition.  This is the same
construction as `fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation`,
with the decomposition chosen canonically from a uniformizer. -/
noncomputable def fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K))) :
    Kˣ →* Multiplicative K :=
  fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
    (v := v) (p := p)
    (e :=
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        (completeDVFOfWithZeroValuation v) hπ)
    hnK hnval hcomplete hdefect

/-- On first principal units, the public conditional field-unit logarithm
agrees with the principal-unit logarithm. -/
theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_principal
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K)))
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
        (v := v) (p := p) hπ hnK hnval hcomplete hdefect
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
          (completeDVFOfWithZeroValuation v) (u : _)) =
      principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete hdefect u := by
  simpa [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer,
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation] using
    fieldUnitLogHomOfPrincipalUnitHom_eq_of_completeDVF_principal
      (F := completeDVFOfWithZeroValuation v) hπ
      (principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete hdefect) u

/-- Additive-value form of the preceding principal-unit evaluation: on `U¹`,
the public field-unit logarithm is the principal-unit logarithm series. -/
theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_principal_toAdd
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K)))
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    Multiplicative.toAdd
        (fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
          (v := v) (p := p) hπ hnK hnval hcomplete hdefect
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
            (completeDVFOfWithZeroValuation v) (u : _))) =
      principalUnitLogSeriesOfWithZeroValuation v u hnK := by
  rw [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_principal
    (v := v) (p := p) hπ hnK hnval hcomplete hdefect u]
  rfl

/-- Teichmuller root factors have logarithm zero for the public
conditional field-unit logarithm. -/
theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_root
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K)))
    (ζ :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup
        (completeDVFOfWithZeroValuation v)) :
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
        (v := v) (p := p) hπ hnK hnval hcomplete hdefect
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
          (completeDVFOfWithZeroValuation v) (ζ : _)) = 1 := by
  simpa [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer,
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation] using
    fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_completeDVF_root
      (F := completeDVFOfWithZeroValuation v) hπ
      (principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete hdefect) ζ

/-- Additive-value form of the Teichmuller-root evaluation: root factors have
field-unit logarithm `0`. -/
theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_root_toAdd
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K)))
    (ζ :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup
        (completeDVFOfWithZeroValuation v)) :
    Multiplicative.toAdd
        (fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
          (v := v) (p := p) hπ hnK hnval hcomplete hdefect
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
            (completeDVFOfWithZeroValuation v) (ζ : _))) = 0 := by
  rw [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_root
    (v := v) (p := p) hπ hnK hnval hcomplete hdefect ζ]
  rfl

/-- The selected uniformizer has logarithm zero for the public conditional
field-unit logarithm. -/
theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_uniformizer
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K))) :
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
        (v := v) (p := p) hπ hnK hnval hcomplete hdefect
        (Units.mk0 (π : K) hπ.ne_zero) = 1 := by
  simpa [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer,
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation] using
    fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_completeDVF_uniformizer
      (F := completeDVFOfWithZeroValuation v) hπ
      (principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete hdefect)

/-- Additive-value form of the uniformizer evaluation: the selected
uniformizer has field-unit logarithm `0`. -/
theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_uniformizer_toAdd
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K))) :
    Multiplicative.toAdd
        (fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
          (v := v) (p := p) hπ hnK hnval hcomplete hdefect
          (Units.mk0 (π : K) hπ.ne_zero)) = 0 := by
  rw [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_uniformizer
    (v := v) (p := p) hπ hnK hnval hcomplete hdefect]
  rfl

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Analytic.FieldUnitLogExtension
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Extending the logarithm to the field-unit group

The logarithm on first principal units does not extend by killing a chosen
uniformizer.  Its uniformizer value must instead be chosen so that the
distinguished rational prime has logarithm zero.  This file isolates that
algebraic construction.
-/

noncomputable section

universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

/-- Extend a homomorphism on first principal units to the three factors in
the uniformizer–residue–principal-unit decomposition, killing the residue-root factor and assigning the additive
value `c` to one power of the chosen uniformizer. -/
noncomputable def fieldUnitDecompositionLogHomWithUniformizerValue
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A) :
    CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F →*
      Multiplicative A where
  toFun z :=
    φ z.1.2 * Multiplicative.ofAdd (Multiplicative.toAdd z.2 • c)
  map_one' := by simp
  map_mul' z w := by
    apply Multiplicative.toAdd.injective
    change
      Multiplicative.toAdd (φ (z.1.2 * w.1.2)) +
          (Multiplicative.toAdd z.2 + Multiplicative.toAdd w.2) • c =
        (Multiplicative.toAdd (φ z.1.2) + Multiplicative.toAdd z.2 • c) +
          (Multiplicative.toAdd (φ w.1.2) + Multiplicative.toAdd w.2 • c)
    rw [φ.map_mul]
    simp only [toAdd_mul, add_zsmul]
    abel

/--
The defining evaluation formula for `fieldUnitDecompositionLogHomWithUniformizerValue` is
`fieldUnitDecompositionLogHomWithUniformizerValue F φ c z = φ z.1.2 * Multiplicative.ofAdd
(Multiplicative.toAdd z.2 • c)`.
-/
@[simp] theorem fieldUnitDecompositionLogHomWithUniformizerValue_apply
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (z : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F) :
    fieldUnitDecompositionLogHomWithUniformizerValue F φ c z =
      φ z.1.2 * Multiplicative.ofAdd (Multiplicative.toAdd z.2 • c) :=
  rfl

/--
Establishes the identity `fieldUnitDecompositionLogHomWithUniformizerValue F φ c ((ζ, 1), (1 :
Multiplicative ℤ)) = 1`.
-/
@[simp] theorem fieldUnitDecompositionLogHomWithUniformizerValue_root
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (ζ : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    fieldUnitDecompositionLogHomWithUniformizerValue F φ c
        ((ζ, 1), (1 : Multiplicative ℤ)) = 1 := by
  simp

/--
Establishes the identity `fieldUnitDecompositionLogHomWithUniformizerValue F φ c (((1 :
CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u), (1 : Multiplicative ℤ)) = φ
u`.
-/
@[simp] theorem fieldUnitDecompositionLogHomWithUniformizerValue_principal
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    fieldUnitDecompositionLogHomWithUniformizerValue F φ c
        (((1 : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u),
          (1 : Multiplicative ℤ)) = φ u := by
  simp

/--
Establishes the identity `fieldUnitDecompositionLogHomWithUniformizerValue F φ c (((1 :
CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), (1 :
(CompleteDVF.higherPrincipalUnitGroup F) 1)), Multiplicative.ofAdd m) = Multiplicative.ofAdd (m •
c)`.
-/
@[simp] theorem fieldUnitDecompositionLogHomWithUniformizerValue_uniformizer
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (m : ℤ) :
    fieldUnitDecompositionLogHomWithUniformizerValue F φ c
        (((1 : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F),
            (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)),
          Multiplicative.ofAdd m) = Multiplicative.ofAdd (m • c) := by
  simp

/-- Transport the corrected factor logarithm across a chosen the uniformizer–residue–principal-unit decomposition
decomposition of the field-unit group. -/
noncomputable def fieldUnitLogHomWithUniformizerValue
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A) :
    Kˣ →* Multiplicative A :=
  (fieldUnitDecompositionLogHomWithUniformizerValue F φ c).comp
    d.symm.toMonoidHom

/--
The defining evaluation formula for `fieldUnitLogHomWithUniformizerValue` is
`fieldUnitLogHomWithUniformizerValue F d φ c x = φ (d.symm x).1.2 * Multiplicative.ofAdd
(Multiplicative.toAdd (d.symm x).2 • c)`.
-/
@[simp] theorem fieldUnitLogHomWithUniformizerValue_apply
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A) (x : Kˣ) :
    fieldUnitLogHomWithUniformizerValue F d φ c x =
      φ (d.symm x).1.2 *
        Multiplicative.ofAdd (Multiplicative.toAdd (d.symm x).2 • c) :=
  rfl

/--
Establishes the identity `fieldUnitLogHomWithUniformizerValue F d φ c x = φ z.1.2 *
Multiplicative.ofAdd (Multiplicative.toAdd z.2 • c)`.
-/
theorem fieldUnitLogHomWithUniformizerValue_apply_of_decomposition_eq
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (z : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F)
    {x : Kˣ} (hx : d z = x) :
    fieldUnitLogHomWithUniformizerValue F d φ c x =
      φ z.1.2 * Multiplicative.ofAdd (Multiplicative.toAdd z.2 • c) := by
  subst x
  simp

/-- Establishes the identity `fieldUnitLogHomWithUniformizerValue F d φ c x = φ u`. -/
theorem fieldUnitLogHomWithUniformizerValue_eq_of_principal_decomposition
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) {x : Kˣ}
    (hx :
      d (((1 : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u),
          (1 : Multiplicative ℤ)) = x) :
    fieldUnitLogHomWithUniformizerValue F d φ c x = φ u := by
  simpa using
    fieldUnitLogHomWithUniformizerValue_apply_of_decomposition_eq
      F d φ c
      (((1 : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u),
        (1 : Multiplicative ℤ)) hx

/-- On first principal units, the corrected field logarithm agrees with the
given principal-unit logarithm, for the decomposition supplied by a chosen
uniformizer. -/
theorem fieldUnitLogHomWithUniformizerValue_eq_of_completeDVF_principal
    (F : CompleteDVF K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    fieldUnitLogHomWithUniformizerValue F
        (CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ) φ c
        (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (u : F.valuationSubringˣ)) = φ u := by
  apply fieldUnitLogHomWithUniformizerValue_eq_of_principal_decomposition
    (F := F)
    (d :=
      CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ)
    (φ := φ) (c := c) (u := u)
  simp [CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]

/-- Continuity of the corrected logarithm on the three decomposition factors.
The uniformizer coordinate is discrete, while continuity on the principal-unit
coordinate is exactly the supplied continuity of `φ`. -/
theorem continuous_fieldUnitDecompositionLogHomWithUniformizerValue
    [TopologicalSpace K] (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (hφ : Continuous φ) :
    Continuous (fieldUnitDecompositionLogHomWithUniformizerValue F φ c) := by
  have hprincipal :
      Continuous
        (fun z :
            CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F =>
          φ z.1.2) :=
    hφ.comp (continuous_snd.comp continuous_fst)
  have huniformizer :
      Continuous
        (fun z :
            CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F =>
          Multiplicative.ofAdd (Multiplicative.toAdd z.2 • c)) := by
    have hdisc :
        Continuous
          (fun m : Multiplicative ℤ =>
            Multiplicative.ofAdd (Multiplicative.toAdd m • c)) :=
      continuous_of_discreteTopology
    exact hdisc.comp continuous_snd
  exact hprincipal.mul huniformizer

/-- Continuity after transporting the corrected factor logarithm across the
topological decomposition from the uniformizer–residue–principal-unit decomposition. -/
theorem continuous_fieldUnitLogHomWithUniformizerValue
    [TopologicalSpace K] (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃ₜ* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (hφ : Continuous φ) :
    Continuous (fieldUnitLogHomWithUniformizerValue F d.toMulEquiv φ c) := by
  exact
    (continuous_fieldUnitDecompositionLogHomWithUniformizerValue F φ c hφ).comp
      d.symm.continuous

/-- The uniformizer value forced by the requirement that a distinguished
field unit `a` have logarithm zero.  The nonzero-exponent condition needed for
that conclusion is stated separately. -/
noncomputable def uniformizerLogValueKilling
    (F : CompleteDVF K) [Finite F.residueField] [CharZero K]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative K) (a : Kˣ) : K :=
  -(((Multiplicative.toAdd (d.symm a).2 : ℤ) : K)⁻¹ *
      Multiplicative.toAdd (φ (d.symm a).1.2))

/-- With the forced uniformizer value, the distinguished field unit is sent
to zero (written as `1` in `Multiplicative K`) whenever its uniformizer
exponent is nonzero. -/
theorem fieldUnitLogHomWithUniformizerValue_uniformizerLogValueKilling
    (F : CompleteDVF K) [Finite F.residueField] [CharZero K]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative K) (a : Kˣ)
    (ha : Multiplicative.toAdd (d.symm a).2 ≠ 0) :
    fieldUnitLogHomWithUniformizerValue F d φ
        (uniformizerLogValueKilling F d φ a) a = 1 := by
  apply Multiplicative.toAdd.injective
  change
    Multiplicative.toAdd (φ (d.symm a).1.2) +
        Multiplicative.toAdd (d.symm a).2 •
          uniformizerLogValueKilling F d φ a = 0
  rw [uniformizerLogValueKilling]
  simp [zsmul_eq_mul, ha]

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PadicField
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The concrete p-adic field `ℚ_[p]`

This file is the first concrete example leaf for the DVF navigation library.
It deliberately uses mathlib's public p-adic objects directly in theorem
statements instead of introducing public aliases for `ℚ_[p]` or its unit group.
-/

noncomputable section

namespace LocalFieldTheory.DiscreteValuationField
namespace Examples
namespace Qp

open Filter
open scoped Topology
open scoped WithZero

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

/-- The neighbourhood filter on `ℚ_[p]` induced by `Padic.mulValuation`.
This keeps statements below on the valuation topology instead of the ambient
metric topology selected by the global `ℚ_[p]` instance. -/
noncomputable def padicMulValuationNhds
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : Filter ℚ_[p] :=
  @nhds ℚ_[p] (@UniformSpace.toTopologicalSpace ℚ_[p]
    (Valued.mk' (Padic.mulValuation (p := p))).toUniformSpace) x

/-- Characterization of the named neighbourhood filter by the topology
transported from `Padic.mulValuation`. -/
theorem padicMulValuationNhds_eq_valuedNhds
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    padicMulValuationNhds p x =
      @nhds ℚ_[p] (@UniformSpace.toTopologicalSpace ℚ_[p]
        (Valued.mk' (Padic.mulValuation (p := p))).toUniformSpace) x :=
  rfl

/-- The DVR valuation on `ℚ_[p]` obtained from the discrete valuation ring
`ℤ_[p]`.  This is the chosen-valuation side of the local-field structure theory,
the local-field structure classification, for the basic `p`-adic field. -/
abbrev padicDVRValuation (p : ℕ) [Fact p.Prime] :
    _root_.Valuation ℚ_[p] ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]

/-- The valuation subring of the DVR valuation on `ℚ_[p]` is the usual
`p`-adic integer ring. -/
noncomputable def padicIntEquivValuationSubring
    (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃+* (padicDVRValuation p).valuationSubring :=
  IsDiscreteValuationRing.equivValuationSubring (A := ℤ_[p]) (K := ℚ_[p])

/-- The valuation-subring equivalence is the usual inclusion into `ℚ_[p]`
after forgetting the integrality proof. -/
@[simp]
theorem padicIntEquivValuationSubring_coe
    (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    ((padicIntEquivValuationSubring p x :
        (padicDVRValuation p).valuationSubring) : ℚ_[p]) =
      (x : ℚ_[p]) :=
  rfl

/-- The residue field of `ℤ_[p]` is `ZMod p`. -/
noncomputable def padicIntResidueFieldEquivZMod
    (p : ℕ) [Fact p.Prime] :
    IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p :=
  PadicInt.residueField

/-- The residue field of `ℤ_[p]` is finite. -/
theorem padicInt_residueField_finite
    (p : ℕ) [Fact p.Prime] :
    Finite (IsLocalRing.ResidueField ℤ_[p]) :=
  Finite.of_equiv (ZMod p)
    (padicIntResidueFieldEquivZMod p).symm.toEquiv

/-- The valuation in `(padicDVRValuation p).IsRankOneDiscrete` is rank-one and discrete. -/
instance padicDVRValuation_isRankOneDiscrete
    (p : ℕ) [Fact p.Prime] :
    (padicDVRValuation p).IsRankOneDiscrete := by
  dsimp [padicDVRValuation]
  infer_instance

/-- The canonical prime element has normalized value `exp (-1)` for the
chosen DVR valuation on `ℚ_[p]`. -/
theorem padicDVRValuation_apply_p
    (p : ℕ) [Fact p.Prime] :
    padicDVRValuation p (p : ℚ_[p]) =
      WithZero.exp (-1 : ℤ) := by
  change (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
      (((p : ℤ_[p]) : ℚ_[p])) = WithZero.exp (-1 : ℤ)
  calc
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
        (((p : ℤ_[p]) : ℚ_[p])) =
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation
          (p : ℤ_[p]) := by
      simpa using
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_of_algebraMap
          (K := ℚ_[p]) (p : ℤ_[p])
    _ = WithZero.exp (-1 : ℤ) :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_singleton
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
        (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
        PadicInt.maximalIdeal_eq_span_p

/-- The canonical prime element is a uniformizer for the chosen DVR
valuation on `ℚ_[p]`. -/
theorem padicDVRValuation_isUniformizer_p
    (p : ℕ) [Fact p.Prime] :
    (padicDVRValuation p).IsUniformizer (p : ℚ_[p]) :=
  WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
    (padicDVRValuation p) (p : ℚ_[p])
    (padicDVRValuation_apply_p p)

/-- The valuation subring of the DVR valuation on `ℚ_[p]` is complete for its
maximal-ideal topology.  The proof transports mathlib's adic completeness of
`ℤ_[p]` across the explicit valuation-subring equivalence. -/
theorem padicDVRValuation_isAdicComplete
    (p : ℕ) [Fact p.Prime] :
    IsAdicComplete
      (IsLocalRing.maximalIdeal (padicDVRValuation p).valuationSubring)
      (padicDVRValuation p).valuationSubring := by
  let e : ℤ_[p] ≃+* (padicDVRValuation p).valuationSubring :=
    padicIntEquivValuationSubring p
  let : Algebra ℤ_[p] (padicDVRValuation p).valuationSubring :=
    e.toRingHom.toAlgebra
  let eLin : ℤ_[p] ≃ₗ[ℤ_[p]] (padicDVRValuation p).valuationSubring :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := by
        intro r x
        change e (r * x) =
          (algebraMap ℤ_[p] (padicDVRValuation p).valuationSubring r) * e x
        simp [RingHom.algebraMap_toAlgebra] }
  have hcompleteZp :
      IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] :=
    inferInstance
  let : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] :=
    hcompleteZp
  have hcompleteAsZp :
      IsAdicComplete
        (IsLocalRing.maximalIdeal ℤ_[p])
        (padicDVRValuation p).valuationSubring :=
    isAdicComplete_of_linearEquiv
      (M := ℤ_[p]) (N := (padicDVRValuation p).valuationSubring)
      (IsLocalRing.maximalIdeal ℤ_[p]) eLin
  have hcompleteMap :
      IsAdicComplete
        ((IsLocalRing.maximalIdeal ℤ_[p]).map
          (algebraMap ℤ_[p] (padicDVRValuation p).valuationSubring))
        (padicDVRValuation p).valuationSubring :=
    (isAdicComplete_map_algebraMap_iff
      (I := IsLocalRing.maximalIdeal ℤ_[p])
      (S := (padicDVRValuation p).valuationSubring)).2 hcompleteAsZp
  have hmem (x : ℤ_[p]) :
      algebraMap ℤ_[p] (padicDVRValuation p).valuationSubring x ∈
          IsLocalRing.maximalIdeal (padicDVRValuation p).valuationSubring ↔
        x ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hx hunit
      exact hx (hunit.map (algebraMap ℤ_[p]
        (padicDVRValuation p).valuationSubring))
    · intro hx hunit
      apply hx
      have hpre := hunit.map e.symm.toRingHom
      simpa [RingHom.algebraMap_toAlgebra] using hpre
  have hmapMax :
      (IsLocalRing.maximalIdeal ℤ_[p]).map
          (algebraMap ℤ_[p] (padicDVRValuation p).valuationSubring) =
        IsLocalRing.maximalIdeal (padicDVRValuation p).valuationSubring := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact (hmem x).2 hx
    · intro y hy
      have hx :
          e.symm y ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        apply (hmem (e.symm y)).1
        simpa [RingHom.algebraMap_toAlgebra] using hy
      have hmap :=
        Ideal.mem_map_of_mem
          (algebraMap ℤ_[p] (padicDVRValuation p).valuationSubring) hx
      simpa [RingHom.algebraMap_toAlgebra] using hmap
  simpa [hmapMax] using hcompleteMap

/-- The standard `p`-adic valuation is complete as a discrete valuation. -/
instance padicDVRValuation_isCompleteDiscrete
    (p : ℕ) [Fact p.Prime] :
    Valuation.IsCompleteDiscrete (padicDVRValuation p) where
  isAdicComplete := padicDVRValuation_isAdicComplete p

/-- The concrete complete-DVF package for the `p`-adic field `ℚ_[p]`. -/
noncomputable def padicCompleteDVF
    (p : ℕ) [Fact p.Prime] :
    CompleteDVF ℚ_[p] where
  ValueGroup := ℤᵐ⁰
  valuation := padicDVRValuation p
  instCompleteDiscrete := inferInstance

/-- The residue field of the complete-DVF package on `ℚ_[p]` is finite. -/
theorem padicCompleteDVF_residueField_finite
    (p : ℕ) [Fact p.Prime] :
    Finite (padicCompleteDVF p).residueField := by
  let e : ℤ_[p] ≃+* (padicDVRValuation p).valuationSubring :=
    padicIntEquivValuationSubring p
  let : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    padicInt_residueField_finite p
  have hfiniteVal :
      Finite (IsLocalRing.ResidueField
        (padicDVRValuation p).valuationSubring) :=
    Finite.of_equiv (IsLocalRing.ResidueField ℤ_[p])
      (IsLocalRing.ResidueField.mapEquiv e)
  simpa [padicCompleteDVF, CompleteDVF.residueField,
    CompleteDVF.valuationSubring, CompleteDVF.toDVF] using hfiniteVal

/-- The residue field of the concrete complete-DVF package on `ℚ_[p]` has
cardinality exactly `p`. -/
theorem padicCompleteDVF_residueField_card
    (p : ℕ) [Fact p.Prime] :
    Nat.card (padicCompleteDVF p).residueField = p := by
  let eO : ℤ_[p] ≃+* (padicDVRValuation p).valuationSubring :=
    padicIntEquivValuationSubring p
  let eRes :
      IsLocalRing.ResidueField (padicDVRValuation p).valuationSubring ≃+*
        ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv eO).symm.trans
      (padicIntResidueFieldEquivZMod p)
  change
    Nat.card
        (IsLocalRing.ResidueField
          (padicDVRValuation p).valuationSubring) =
      p
  calc
    Nat.card
        (IsLocalRing.ResidueField
          (padicDVRValuation p).valuationSubring) =
        Nat.card (ZMod p) :=
      Nat.card_congr eRes.toEquiv
    _ = p := Nat.card_zmod p

/-- The local-field structure theory, the local-field structure classification, `p`-adic base-field direction:
`ℚ_[p]` is a local field in the chosen-complete-DVF sense used in this
formalization. -/
noncomputable def padicLocalField
    (p : ℕ) [Fact p.Prime] :
    LocalField ℚ_[p] := by
  let F : CompleteDVF ℚ_[p] := padicCompleteDVF p
  haveI : Finite F.residueField := by
    simpa [F] using padicCompleteDVF_residueField_finite p
  exact { toCompleteDVF := F }

/-- mathlib's bundled p-adic multiplicative valuation has the expected value
on nonzero natural-number denominators. -/
theorem padic_mulValuation_natCast_of_ne_zero
    (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    Padic.mulValuation (p := p) ((n : ℕ) : ℚ_[p]) =
      WithZero.exp (-(padicValNat p n : ℤ)) := by
  have hnQp : (((n : ℕ) : ℚ_[p]) ≠ 0) :=
    Nat.cast_ne_zero.mpr hn
  simp [Padic.mulValuation, hnQp, Nat.padicValNat_def]

/-- Successor form of the natural-number denominator valuation used in the
logarithm-series estimate. -/
theorem padic_mulValuation_logSeries_denominator
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Padic.mulValuation (p := p) ((n + 1 : ℕ) : ℚ_[p]) =
      WithZero.exp (-(padicValNat p (n + 1) : ℤ)) := by
  simpa using
    padic_mulValuation_natCast_of_ne_zero
      p (n + 1) (Nat.succ_ne_zero n)

/-- Factorial-denominator form used by the exponential-series estimate. -/
theorem padic_mulValuation_expSeries_denominator
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Padic.mulValuation (p := p) ((n.factorial : ℕ) : ℚ_[p]) =
      WithZero.exp (-(padicValNat p n.factorial : ℤ)) := by
  simpa using
    padic_mulValuation_natCast_of_ne_zero
      p n.factorial (Nat.factorial_ne_zero n)

/-- Standard p-adic specialization of the logarithm-term convergence estimate:
if `v x < 1` for mathlib's `Padic.mulValuation`, then the unsigned
logarithm-series terms tend to zero. -/
theorem tendsto_zero_logSeriesTermField_padic_mulValuation_of_lt_one
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p])
    (hvx : Padic.mulValuation (p := p) x <
      (1 : WithZero (Multiplicative ℤ))) :
    Tendsto
      (fun n : ℕ =>
        MultiplicativeIntegerValuation.logSeriesTermField x
          (fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) n)
      atTop (padicMulValuationNhds p (0 : ℚ_[p])) := by
  rw [padicMulValuationNhds_eq_valuedNhds]
  exact
    MultiplicativeIntegerValuation.tendsto_zero_logSeriesTermField_ofWithZeroValuation_of_lt_one
      (v := Padic.mulValuation (p := p)) (p := p) x
      (fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (padic_mulValuation_logSeries_denominator p) hvx

/-- Signed version of
`tendsto_zero_logSeriesTermField_padic_mulValuation_of_lt_one`. -/
theorem tendsto_zero_signedLogSeriesTermField_padic_mulValuation_of_lt_one
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p])
    (hvx : Padic.mulValuation (p := p) x <
      (1 : WithZero (Multiplicative ℤ))) :
    Tendsto
      (fun n : ℕ =>
        MultiplicativeIntegerValuation.signedLogSeriesTermField x
          (fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) n)
      atTop (padicMulValuationNhds p (0 : ℚ_[p])) := by
  rw [padicMulValuationNhds_eq_valuedNhds]
  exact
    MultiplicativeIntegerValuation.tendsto_zero_signedLogSeriesTermField_ofWithZeroValuation_of_lt_one
      (v := Padic.mulValuation (p := p)) (p := p) x
      (fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (padic_mulValuation_logSeries_denominator p) hvx

/-- Standard p-adic specialization of the exponential-term convergence
estimate on the radius `v x < exp (-1)`. -/
theorem tendsto_zero_expSeriesTermField_padic_mulValuation_of_lt_exp_neg_one
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p])
    (hvx : Padic.mulValuation (p := p) x < WithZero.exp (-1 : ℤ)) :
    Tendsto
      (fun n : ℕ =>
        MultiplicativeIntegerValuation.expSeriesTermField x
          (fun n => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) n)
      atTop (padicMulValuationNhds p (0 : ℚ_[p])) := by
  rw [padicMulValuationNhds_eq_valuedNhds]
  exact
    MultiplicativeIntegerValuation.tendsto_zero_expSeriesTermField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := Padic.mulValuation (p := p)) (p := p) x
      (fun n => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (padic_mulValuation_expSeries_denominator p) hvx

/-- Membership in mathlib's `p^m`-power roots of unity inside the actual
p-adic unit group is the usual unit equation. -/
theorem mem_rootsOfUnity_padic_iff
    (p m : ℕ) [Fact p.Prime] (ζ : (ℚ_[p])ˣ) :
    ζ ∈ rootsOfUnity (p ^ m) ℚ_[p] ↔ ζ ^ (p ^ m) = 1 :=
  mem_rootsOfUnity (p ^ m) ζ

/-- The same roots-of-unity criterion after coercing the p-adic unit to
`ℚ_[p]`. -/
theorem mem_rootsOfUnity_padic_iff_coe_pow
    (p m : ℕ) [Fact p.Prime] (ζ : (ℚ_[p])ˣ) :
    ζ ∈ rootsOfUnity (p ^ m) ℚ_[p] ↔
      ((ζ : ℚ_[p]) ^ (p ^ m) = 1) :=
  mem_rootsOfUnity' (p ^ m) ζ

/-- The identity p-adic unit lies in every finite p-power roots-of-unity
subgroup. -/
theorem one_mem_rootsOfUnity_padic
    (p m : ℕ) [Fact p.Prime] :
    (1 : (ℚ_[p])ˣ) ∈ rootsOfUnity (p ^ m) ℚ_[p] :=
  (mem_rootsOfUnity_padic_iff p m 1).2 (by simp)

/-- A primitive p-adic `p^m`-power root is a root of mathlib's corresponding
cyclotomic polynomial over `ℚ_[p]`. -/
theorem primitiveRoot_isRoot_cyclotomic_padic
    (p m : ℕ) [Fact p.Prime] {ζ : ℚ_[p]}
    (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    (Polynomial.cyclotomic (p ^ m) ℚ_[p]).IsRoot ζ := by
  exact IsPrimitiveRoot.isRoot_cyclotomic
    (pow_pos (Fact.out : Nat.Prime p).pos m) hζ

end Qp
end Examples
end LocalFieldTheory.DiscreteValuationField

end

end
