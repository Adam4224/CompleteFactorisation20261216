-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0091
public import DZ436.P0036
public import DZ436.P0043
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0046
public import DZ436.P0009
public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveAction
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The standard Lubin--Tate action on primitive division points

The formal scalar endomorphism `[a]` is in general an infinite power
series.  It is therefore evaluated on the primitive point only after that
point has been placed in the complete integral closure constructed in
`PrimitiveUniformizer`.  Unit scalars preserve the exact torsion level, so
their analytic values are again roots of the primitive division
polynomial.

The action is faithful precisely modulo the higher principal-unit subgroup
`U^(n + 1)`.  This is the finite-level congruence needed to descend the
action from valuation-ring units to the standard finite unit parameters.
-/

noncomputable section

open scoped Polynomial PowerSeries

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open ValuationTheory.DiscreteValuationField

variable {K : Type u} [Field K]

namespace SameUniformizer

variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

/-- The standard Lubin--Tate series itself has the prescribed linear term
`π X`. -/
private theorem standardLubinTateSeries_hasLinearTerm
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    HasLinearTerm (standardLubinTateSeries hπ).toPowerSeries
      (fun _ : Unit => π) := by
  have hlinear :
      (standardLubinTateSeries hπ).toPowerSeries -
          linearForm (fun _ : Unit => π) =
        (PowerSeries.X : PowerSeries F.valuationSubring) ^
          Nat.card F.residueField := by
    simp [LubinTateSeries.standardLubinTateSeries_toPowerSeries,
      standardLubinTatePowerSeries, linearForm]
    rw [PowerSeries.C_apply, PowerSeries.X_apply]
    ring
  rw [HasLinearTerm, hlinear, ← PowerSeries.order_eq_order,
    PowerSeries.order_X_pow]
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- The scalar endomorphism attached to the uniformizer is the defining
standard Lubin--Tate series. -/
theorem standardLubinTateEndomorphism_uniformizer
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    standardLubinTateEndomorphism hπ π =
      (standardLubinTateSeries hπ).toPowerSeries := by
  apply
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardLubinTateSeries hπ) (standardLubinTateSeries hπ)
      (fun _ : Unit => π)
      (standardLubinTateEndomorphism_hasLinearTerm hπ π)
      (standardLubinTateEndomorphism_intertwines hπ π)
      (standardLubinTateSeries_hasLinearTerm hπ)
  rw [Intertwines]
  change
    MvPowerSeries.subst
        (fun _ : Unit =>
          (standardLubinTateSeries hπ).toPowerSeries)
        (standardLubinTateSeries hπ).toPowerSeries =
      MvPowerSeries.subst
        (fun i : Unit =>
          inVariable (standardLubinTateSeries hπ) i)
        (standardLubinTateSeries hπ).toPowerSeries
  congr 1
  funext i
  cases i
  exact
    (PowerSeries.X_subst
      (standardLubinTateSeries hπ).toPowerSeries).symm

end SameUniformizer

section AnalyticAction

variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

 noncomputable local instance
    standardLubinTatePrimitiveActionCoefficientUniformSpace :
    UniformSpace F.valuationSubring :=
  ⊥

 noncomputable local instance
    standardLubinTatePrimitiveActionTargetWithIdeal
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal

 noncomputable local instance
    standardLubinTatePrimitiveActionTargetCompleteSpace
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

 noncomputable local instance
    standardLubinTatePrimitiveActionTargetT2Space
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

 noncomputable local instance
    standardLubinTatePrimitiveActionAlgebra
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Algebra F.valuationSubring
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  (standardLubinTateLevelCoefficientHom hπ n).toAlgebra

/-- Analytic addition in the standard formal group on the integer ring of a
finite level. -/
noncomputable def standardLubinTateFormalAdd
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x y :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  MvPowerSeries.eval₂
    (standardLubinTateLevelCoefficientHom hπ n) ![x, y]
    (SameUniformizer.standardFormalGroupPowerSeries hπ)

/-- Analytic evaluation of scalar addition is addition in the standard
formal group. -/
theorem standardLubinTateEndomorphismEvalAt_add
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a b : F.valuationSubring) :
    standardLubinTateEndomorphismEvalAt hπ n x hx (a + b) =
      standardLubinTateFormalAdd hπ n
        (standardLubinTateEndomorphismEvalAt hπ n x hx a)
        (standardLubinTateEndomorphismEvalAt hπ n x hx b) := by
  let ea := SameUniformizer.standardLubinTateEndomorphism hπ a
  let eb := SameUniformizer.standardLubinTateEndomorphism hπ b
  have hea0 : PowerSeries.constantCoeff ea = 0 :=
    (SameUniformizer.standardLubinTateEndomorphism_hasLinearTerm
      hπ a).constantCoeff_eq_zero
  have heb0 : PowerSeries.constantCoeff eb = 0 :=
    (SameUniformizer.standardLubinTateEndomorphism_hasLinearTerm
      hπ b).constantCoeff_eq_zero
  have hab :
      MvPowerSeries.HasSubst (![ea, eb] :
        Fin 2 → PowerSeries F.valuationSubring) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero
      (fun i => by
        fin_cases i
        · exact hea0
        · exact heb0)
  rw [standardLubinTateEndomorphismEvalAt,
    SameUniformizer.standardLubinTateEndomorphism_add]
  simp only [standardLubinTateFormalAdd,
    standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom]
  have hcoeff :
      algebraMap F.valuationSubring
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring =
        standardLubinTateLevelCoefficientHom hπ n := by
    rfl
  have hsubst :=
    MvPowerSeries.eval₂_subst
      (R := F.valuationSubring) (S := F.valuationSubring)
      (T :=
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
      (a := (![ea, eb] :
        Fin 2 → PowerSeries F.valuationSubring))
      hab (b := fun _ : Unit => x) (PowerSeries.hasEval hx)
      (SameUniformizer.standardFormalGroupPowerSeries hπ)
  rw [hcoeff] at hsubst
  have hvalues :
      (fun s : Fin 2 =>
        MvPowerSeries.eval₂
          (standardLubinTateLevelCoefficientHom hπ n)
          (fun _ : Unit => x) (![ea, eb] s)) =
        ![
          MvPowerSeries.eval₂
            (standardLubinTateLevelCoefficientHom hπ n)
            (fun _ : Unit => x) ea,
          MvPowerSeries.eval₂
            (standardLubinTateLevelCoefficientHom hπ n)
            (fun _ : Unit => x) eb] := by
    funext s
    fin_cases s <;> rfl
  rw [hvalues] at hsubst
  simpa only [ea, eb, standardLubinTateEndomorphismEvalAt,
    standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂,
    Function.const_apply] using hsubst

/-- At the primitive point, addition of scalars is analytic formal-group
addition of their values. -/
theorem standardLubinTateEndomorphismValue_add
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (a b : F.valuationSubring) :
    standardLubinTateEndomorphismValue hπ n (a + b) =
      standardLubinTateFormalAdd hπ n
        (standardLubinTateEndomorphismValue hπ n a)
        (standardLubinTateEndomorphismValue hπ n b) :=
  standardLubinTateEndomorphismEvalAt_add hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n) a b

private theorem standardLubinTateEndomorphismEvalAt_eq_of_point_eq
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x y : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) (a : F.valuationSubring) :
    standardLubinTateEndomorphismEvalAt hπ n x hx a =
      standardLubinTateEndomorphismEvalAt hπ n y hy a := by
  subst y
  rfl

/-- Every standard scalar endomorphism fixes the zero point. -/
theorem standardLubinTateEndomorphismEvalAt_zero_point
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (a : F.valuationSubring) :
    standardLubinTateEndomorphismEvalAt hπ n 0
        PowerSeries.HasEval.zero a = 0 := by
  have h :=
    standardLubinTateEndomorphismEvalAt_mul hπ n 0
      PowerSeries.HasEval.zero a 0
  simpa using h.symm

/-- A unit scalar acts injectively on the topologically nilpotent elements
of a finite-level integer ring. -/
theorem standardLubinTateEndomorphismEvalAt_unit_injective
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ)
    {x y : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy :
      standardLubinTateEndomorphismEvalAt hπ n x hx
          (u : F.valuationSubring) =
        standardLubinTateEndomorphismEvalAt hπ n y hy
          (u : F.valuationSubring)) :
    x = y := by
  let ux :=
    standardLubinTateEndomorphismEvalAt hπ n x hx
      (u : F.valuationSubring)
  let uy :=
    standardLubinTateEndomorphismEvalAt hπ n y hy
      (u : F.valuationSubring)
  let hux : PowerSeries.HasEval ux :=
    standardLubinTateEndomorphismEvalAt_hasEval hπ n x hx
      (u : F.valuationSubring)
  let huy : PowerSeries.HasEval uy :=
    standardLubinTateEndomorphismEvalAt_hasEval hπ n y hy
      (u : F.valuationSubring)
  calc
    x =
        standardLubinTateEndomorphismEvalAt hπ n x hx
          (((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
            (u : F.valuationSubring)) := by simp
    _ =
        standardLubinTateEndomorphismEvalAt hπ n ux hux
          ((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring) :=
      standardLubinTateEndomorphismEvalAt_mul hπ n x hx
        ((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring)
        (u : F.valuationSubring)
    _ =
        standardLubinTateEndomorphismEvalAt hπ n uy huy
          ((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring) := by
      apply
        standardLubinTateEndomorphismEvalAt_eq_of_point_eq
          hπ n ux uy hux huy
      exact hxy
    _ =
        standardLubinTateEndomorphismEvalAt hπ n y hy
          (((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring) *
            (u : F.valuationSubring)) :=
      (standardLubinTateEndomorphismEvalAt_mul hπ n y hy
        ((u⁻¹ : F.valuationSubringˣ) : F.valuationSubring)
        (u : F.valuationSubring)).symm
    _ = y := by simp

/-- Evaluating `[π ^ r]` is the same as evaluating the `r`-fold standard
division-polynomial iterate. -/
theorem standardLubinTateEndomorphismEvalAt_uniformizer_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (r : ℕ) :
    standardLubinTateEndomorphismEvalAt hπ n x hx (π ^ r) =
      Polynomial.eval₂
        (standardLubinTateLevelCoefficientHom hπ n) x
        (standardLubinTatePolynomialIterate F π r) := by
  induction r with
  | zero =>
      simp [standardLubinTatePolynomialIterate_zero]
  | succ r ih =>
      rw [pow_succ',
        standardLubinTateEndomorphismEvalAt_mul]
      rw [standardLubinTateEndomorphismEvalAt,
        SameUniformizer.standardLubinTateEndomorphism_uniformizer,
        ← standardLubinTatePolynomial_toPowerSeries_eq_series hπ,
        standardLubinTateLevelPowerSeriesEval_coe, ih,
        standardLubinTatePolynomialIterate_succ,
        Polynomial.eval₂_comp]

/-- A valuation-ring unit acts on the chosen primitive point by analytic
evaluation of its standard scalar endomorphism. -/
noncomputable def standardLubinTatePrimitivePointIntegerAction
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  standardLubinTateEndomorphismValue hπ n
    (u : F.valuationSubring)

/-- A unit translate of the primitive point is still topologically
nilpotent. -/
theorem standardLubinTatePrimitivePointIntegerAction_hasEval
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    PowerSeries.HasEval
      (standardLubinTatePrimitivePointIntegerAction hπ n u) :=
  standardLubinTateEndomorphismValue_hasEval hπ n
    (u : F.valuationSubring)

/-- The unit `1` fixes the chosen primitive point. -/
@[simp]
theorem standardLubinTatePrimitivePointIntegerAction_one
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTatePrimitivePointIntegerAction hπ n 1 =
      standardLubinTatePrimitivePointInteger hπ n := by
  simp [standardLubinTatePrimitivePointIntegerAction]

/-- Multiplication of unit parameters is composition of their analytic
actions. -/
theorem standardLubinTatePrimitivePointIntegerAction_mul
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u w : F.valuationSubringˣ) :
    standardLubinTatePrimitivePointIntegerAction hπ n (u * w) =
      standardLubinTateEndomorphismEvalAt hπ n
        (standardLubinTatePrimitivePointIntegerAction hπ n w)
        (standardLubinTatePrimitivePointIntegerAction_hasEval hπ n w)
        (u : F.valuationSubring) := by
  simpa [standardLubinTatePrimitivePointIntegerAction] using
    standardLubinTateEndomorphismValue_mul hπ n
      (u : F.valuationSubring) (w : F.valuationSubring)

/-- The primitive level-`n + 1` point has exact scalar annihilator
`m^(n + 1)`. -/
theorem standardLubinTateEndomorphismValue_eq_zero_iff_mem_maximalIdeal_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (a : F.valuationSubring) :
    standardLubinTateEndomorphismValue hπ n a = 0 ↔
      a ∈ F.toCompleteDVF.maximalIdeal ^ (n + 1) := by
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  let hlambda := standardLubinTatePrimitivePointInteger_hasEval hπ n
  constructor
  · intro haZero
    by_cases ha : a = 0
    · subst a
      exact (F.toCompleteDVF.maximalIdeal ^ (n + 1)).zero_mem
    have hπirr : Irreducible π :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
        (F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ)
    obtain ⟨r, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπirr
    let z :=
      standardLubinTateEndomorphismEvalAt hπ n lambda hlambda
        (π ^ r)
    let hz : PowerSeries.HasEval z :=
      standardLubinTateEndomorphismEvalAt_hasEval hπ n
        lambda hlambda (π ^ r)
    have huzero :
        standardLubinTateEndomorphismEvalAt hπ n z hz
            (u : F.valuationSubring) = 0 := by
      calc
        standardLubinTateEndomorphismEvalAt hπ n z hz
            (u : F.valuationSubring) =
            standardLubinTateEndomorphismValue hπ n
              ((u : F.valuationSubring) * π ^ r) := by
          exact
            (standardLubinTateEndomorphismEvalAt_mul hπ n
              lambda hlambda (u : F.valuationSubring) (π ^ r)).symm
        _ = standardLubinTateEndomorphismValue hπ n a := by
          rw [hu]
        _ = 0 := haZero
    have hzZero : z = 0 := by
      apply
        standardLubinTateEndomorphismEvalAt_unit_injective
          hπ n u hz PowerSeries.HasEval.zero
      rw [huzero,
        standardLubinTateEndomorphismEvalAt_zero_point]
    have hnr : n + 1 ≤ r := by
      by_contra hnot
      have hrn : r ≤ n := by omega
      have hne :=
        standardLubinTatePrimitivePointInteger_iterate_ne_zero_of_le
          hπ n hrn
      apply hne
      change
        Polynomial.eval₂
            (standardLubinTateLevelCoefficientHom hπ n) lambda
            (standardLubinTatePolynomialIterate F π r) = 0
      calc
        _ =
            standardLubinTateEndomorphismEvalAt hπ n lambda hlambda
              (π ^ r) :=
          (standardLubinTateEndomorphismEvalAt_uniformizer_pow
            hπ n lambda hlambda r).symm
        _ = 0 := by simpa [z] using hzZero
    rw [F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rw [hu]
    rcases pow_dvd_pow π hnr with ⟨c, hc⟩
    refine ⟨(u : F.valuationSubring) * c, ?_⟩
    rw [hc]
    ring
  · intro ha
    rw [F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨d, hd⟩
    have ha' : a = d * π ^ (n + 1) := by
      rw [hd, mul_comm]
    have hkill :
        standardLubinTateEndomorphismValue hπ n (π ^ (n + 1)) =
          0 := by
      rw [standardLubinTateEndomorphismValue,
        standardLubinTateEndomorphismEvalAt_uniformizer_pow]
      simpa [standardLubinTateLevelCoefficientHom] using
        standardLubinTatePrimitivePointInteger_iterate_succ_eq_zero
          hπ n
    calc
      standardLubinTateEndomorphismValue hπ n a =
          standardLubinTateEndomorphismValue hπ n
            (d * π ^ (n + 1)) := by rw [ha']
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTateEndomorphismValue hπ n
              (π ^ (n + 1)))
            (standardLubinTateEndomorphismValue_hasEval hπ n
              (π ^ (n + 1))) d :=
        standardLubinTateEndomorphismValue_mul hπ n d
          (π ^ (n + 1))
      _ =
          standardLubinTateEndomorphismEvalAt hπ n 0
            PowerSeries.HasEval.zero d := by
        apply
          standardLubinTateEndomorphismEvalAt_eq_of_point_eq
            hπ n
        exact hkill
      _ = 0 :=
        standardLubinTateEndomorphismEvalAt_zero_point hπ n d

/-- A unit fixes the primitive level-`n + 1` point exactly when it belongs
to `U^(n + 1)`. -/
theorem
    standardLubinTatePrimitivePointIntegerAction_eq_self_iff_mem_higherPrincipalUnitGroup
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    standardLubinTatePrimitivePointIntegerAction hπ n u =
        standardLubinTatePrimitivePointInteger hπ n ↔
      u ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF
        (n + 1) := by
  rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff]
  constructor
  · intro hu
    apply
      (standardLubinTateEndomorphismValue_eq_zero_iff_mem_maximalIdeal_pow
        hπ n ((u : F.valuationSubring) - 1)).mp
    have huone :
        standardLubinTateEndomorphismValue hπ n
            (u : F.valuationSubring) =
          standardLubinTateEndomorphismValue hπ n 1 := by
      calc
        standardLubinTateEndomorphismValue hπ n
            (u : F.valuationSubring) =
            standardLubinTatePrimitivePointIntegerAction hπ n u :=
          rfl
        _ = standardLubinTatePrimitivePointInteger hπ n := hu
        _ = standardLubinTateEndomorphismValue hπ n 1 :=
          (standardLubinTateEndomorphismValue_one hπ n).symm
    calc
      standardLubinTateEndomorphismValue hπ n
          ((u : F.valuationSubring) - 1) =
          standardLubinTateFormalAdd hπ n
            (standardLubinTateEndomorphismValue hπ n
              (u : F.valuationSubring))
            (standardLubinTateEndomorphismValue hπ n (-1)) := by
              simpa [sub_eq_add_neg] using
                standardLubinTateEndomorphismValue_add hπ n
                  (u : F.valuationSubring) (-1)
      _ =
          standardLubinTateFormalAdd hπ n
            (standardLubinTateEndomorphismValue hπ n 1)
            (standardLubinTateEndomorphismValue hπ n (-1)) := by
              rw [huone]
      _ = standardLubinTateEndomorphismValue hπ n (1 + (-1)) :=
        (standardLubinTateEndomorphismValue_add hπ n 1 (-1)).symm
      _ = 0 := by simp
  · intro hu
    have hzero :
        standardLubinTateEndomorphismValue hπ n
            ((u : F.valuationSubring) - 1) = 0 :=
      (standardLubinTateEndomorphismValue_eq_zero_iff_mem_maximalIdeal_pow
        hπ n ((u : F.valuationSubring) - 1)).2 hu
    change
      standardLubinTateEndomorphismValue hπ n
          (u : F.valuationSubring) =
        standardLubinTatePrimitivePointInteger hπ n
    calc
      standardLubinTateEndomorphismValue hπ n
          (u : F.valuationSubring) =
          standardLubinTateEndomorphismValue hπ n
            (1 + ((u : F.valuationSubring) - 1)) := by
              congr 1
              ring
      _ =
          standardLubinTateFormalAdd hπ n
            (standardLubinTateEndomorphismValue hπ n 1)
            (standardLubinTateEndomorphismValue hπ n
              ((u : F.valuationSubring) - 1)) :=
        standardLubinTateEndomorphismValue_add hπ n 1
          ((u : F.valuationSubring) - 1)
      _ =
          standardLubinTateFormalAdd hπ n
            (standardLubinTateEndomorphismValue hπ n 1)
            (standardLubinTateEndomorphismValue hπ n 0) := by
              rw [hzero, standardLubinTateEndomorphismValue_zero]
      _ = standardLubinTateEndomorphismValue hπ n (1 + 0) :=
        (standardLubinTateEndomorphismValue_add hπ n 1 0).symm
      _ = standardLubinTatePrimitivePointInteger hπ n := by simp

/-- Two unit actions give the same primitive integer point exactly when
their quotient lies in `U^(n + 1)`. -/
theorem
    standardLubinTatePrimitivePointIntegerAction_eq_iff_div_mem_higherPrincipalUnitGroup
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u w : F.valuationSubringˣ) :
    standardLubinTatePrimitivePointIntegerAction hπ n u =
        standardLubinTatePrimitivePointIntegerAction hπ n w ↔
      u / w ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF
        (n + 1) := by
  constructor
  · intro huw
    apply
      (standardLubinTatePrimitivePointIntegerAction_eq_self_iff_mem_higherPrincipalUnitGroup
        hπ n (u / w)).mp
    calc
      standardLubinTatePrimitivePointIntegerAction hπ n (u / w) =
          standardLubinTatePrimitivePointIntegerAction hπ n
            (w⁻¹ * u) := by
              congr 1
              simp [div_eq_mul_inv, mul_comm]
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTatePrimitivePointIntegerAction hπ n u)
            (standardLubinTatePrimitivePointIntegerAction_hasEval hπ n u)
            ((w⁻¹ : F.valuationSubringˣ) : F.valuationSubring) :=
        standardLubinTatePrimitivePointIntegerAction_mul hπ n w⁻¹ u
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTatePrimitivePointIntegerAction hπ n w)
            (standardLubinTatePrimitivePointIntegerAction_hasEval hπ n w)
            ((w⁻¹ : F.valuationSubringˣ) : F.valuationSubring) := by
              apply
                standardLubinTateEndomorphismEvalAt_eq_of_point_eq
                  hπ n
              exact huw
      _ =
          standardLubinTatePrimitivePointIntegerAction hπ n (w⁻¹ * w) :=
        (standardLubinTatePrimitivePointIntegerAction_mul
          hπ n w⁻¹ w).symm
      _ = standardLubinTatePrimitivePointInteger hπ n := by simp
  · intro huw
    have hfixed :=
      (standardLubinTatePrimitivePointIntegerAction_eq_self_iff_mem_higherPrincipalUnitGroup
        hπ n (u / w)).2 huw
    calc
      standardLubinTatePrimitivePointIntegerAction hπ n u =
          standardLubinTatePrimitivePointIntegerAction hπ n
            (w * (u / w)) := by
              congr 1
              simp [div_eq_mul_inv, mul_left_comm]
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTatePrimitivePointIntegerAction hπ n (u / w))
            (standardLubinTatePrimitivePointIntegerAction_hasEval
              hπ n (u / w))
            (w : F.valuationSubring) :=
        standardLubinTatePrimitivePointIntegerAction_mul hπ n w (u / w)
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTatePrimitivePointInteger hπ n)
            (standardLubinTatePrimitivePointInteger_hasEval hπ n)
            (w : F.valuationSubring) := by
              apply
                standardLubinTateEndomorphismEvalAt_eq_of_point_eq
                  hπ n
              exact hfixed
      _ = standardLubinTatePrimitivePointIntegerAction hπ n w := rfl

/-- The analytic unit action, viewed in the finite-level field. -/
noncomputable def standardLubinTatePrimitiveLevelAction
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    standardLubinTateLevelField hπ n :=
  (standardLubinTatePrimitivePointIntegerAction hπ n u).val

/-- The natural embedding of the finite-level integer ring into the fixed
separable closure. -/
noncomputable def standardLubinTateLevelIntegerToSeparableClosure
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring →+*
      SeparableClosure K :=
  (standardLubinTateLevelField hπ n).val.toRingHom.comp
    (standardLubinTateLevelCompleteDVF hπ n).valuation.valuationSubring.subtype

/-- The natural embedding of the finite-level integer ring into the fixed
separable closure is injective. -/
theorem standardLubinTateLevelIntegerToSeparableClosure_injective
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Function.Injective
      (standardLubinTateLevelIntegerToSeparableClosure hπ n) := by
  intro x y hxy
  change
    (standardLubinTateLevelField hπ n).val
        x.val =
      (standardLubinTateLevelField hπ n).val
        y.val at hxy
  apply Subtype.ext
  exact (standardLubinTateLevelField hπ n).val.injective hxy

/-- On base coefficients, the level-integer embedding is the fixed
embedding of the base field into its separable closure. -/
theorem standardLubinTateLevelIntegerToSeparableClosure_comp_coefficientHom
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTateLevelIntegerToSeparableClosure hπ n).comp
        (standardLubinTateLevelCoefficientHom hπ n) =
      (algebraMap K (SeparableClosure K)).comp
        (algebraMap F.valuationSubring K) := by
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply]
  change
    ((standardLubinTateLevelField hπ n).val
      ((standardLubinTateLevelCoefficientHom hπ n) a :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring).val) =
      algebraMap K (SeparableClosure K)
        (algebraMap F.valuationSubring K a)
  rw [standardLubinTateLevelCoefficientHom_apply]
  exact (standardLubinTateLevelField hπ n).val.commutes
    (algebraMap F.valuationSubring K a)

/-- The analytic unit action, transported from the level integer ring to
the chosen finite-level field. -/
noncomputable def standardLubinTatePrimitiveRootAction
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    SeparableClosure K :=
  standardLubinTateLevelIntegerToSeparableClosure hπ n
    (standardLubinTatePrimitivePointIntegerAction hπ n u)

/-- Coercing the finite-level action to the fixed separable closure gives
the primitive-root action. -/
@[simp]
theorem standardLubinTatePrimitiveLevelAction_coe
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    ((standardLubinTatePrimitiveLevelAction hπ n u :
        standardLubinTateLevelField hπ n) : SeparableClosure K) =
      standardLubinTatePrimitiveRootAction hπ n u :=
  rfl

/-- The identity unit fixes the chosen primitive root. -/
@[simp]
theorem standardLubinTatePrimitiveRootAction_one
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTatePrimitiveRootAction hπ n 1 =
      chosenStandardLubinTatePrimitiveRoot hπ n := by
  change
    standardLubinTateLevelIntegerToSeparableClosure hπ n
        (standardLubinTatePrimitivePointIntegerAction hπ n 1) =
      chosenStandardLubinTatePrimitiveRoot hπ n
  rw [standardLubinTatePrimitivePointIntegerAction_one]
  change
    ((standardLubinTatePrimitivePointInteger hπ n).val : SeparableClosure K) =
      chosenStandardLubinTatePrimitiveRoot hπ n
  rw [standardLubinTatePrimitivePointInteger_coe]
  exact standardLubinTateLevelGenerator_coe hπ n

/-- Equality of primitive-root actions can be checked already in the
finite-level integer ring. -/
theorem standardLubinTatePrimitiveRootAction_eq_iff_integerAction_eq
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u w : F.valuationSubringˣ) :
    standardLubinTatePrimitiveRootAction hπ n u =
        standardLubinTatePrimitiveRootAction hπ n w ↔
      standardLubinTatePrimitivePointIntegerAction hπ n u =
        standardLubinTatePrimitivePointIntegerAction hπ n w := by
  change
    standardLubinTateLevelIntegerToSeparableClosure hπ n
        (standardLubinTatePrimitivePointIntegerAction hπ n u) =
      standardLubinTateLevelIntegerToSeparableClosure hπ n
        (standardLubinTatePrimitivePointIntegerAction hπ n w) ↔
      standardLubinTatePrimitivePointIntegerAction hπ n u =
        standardLubinTatePrimitivePointIntegerAction hπ n w
  constructor
  · intro h
    exact
      (standardLubinTateLevelIntegerToSeparableClosure_injective hπ n) h
  · exact congrArg (standardLubinTateLevelIntegerToSeparableClosure hπ n)

/-- Two unit actions give the same primitive root exactly when their
quotient lies in `U^(n + 1)`. -/
theorem
    standardLubinTatePrimitiveRootAction_eq_iff_div_mem_higherPrincipalUnitGroup
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u w : F.valuationSubringˣ) :
    standardLubinTatePrimitiveRootAction hπ n u =
        standardLubinTatePrimitiveRootAction hπ n w ↔
      u / w ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF
        (n + 1) := by
  rw [standardLubinTatePrimitiveRootAction_eq_iff_integerAction_eq,
    standardLubinTatePrimitivePointIntegerAction_eq_iff_div_mem_higherPrincipalUnitGroup]

/-- Unit parameters in the same higher-principal-unit coset give the same
primitive root. -/
theorem
    standardLubinTatePrimitiveRootAction_eq_of_div_mem_higherPrincipalUnitGroup
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    {u w : F.valuationSubringˣ}
    (huw :
      u / w ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF
        (n + 1)) :
    standardLubinTatePrimitiveRootAction hπ n u =
      standardLubinTatePrimitiveRootAction hπ n w :=
  (standardLubinTatePrimitiveRootAction_eq_iff_div_mem_higherPrincipalUnitGroup
    hπ n u w).2 huw

/-- A unit translate of the chosen primitive point is again a root of the
level-`n + 1` primitive division polynomial. -/
theorem standardLubinTatePrimitiveRootAction_isRoot
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (u : F.valuationSubringˣ) :
    ((standardLubinTatePrimitivePolynomialOverField F π n).map
      (algebraMap K (SeparableClosure K))).IsRoot
        (standardLubinTatePrimitiveRootAction hπ n u) := by
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  let hlambda : PowerSeries.HasEval lambda :=
    standardLubinTatePrimitivePointInteger_hasEval hπ n
  let y := standardLubinTatePrimitivePointIntegerAction hπ n u
  let hy : PowerSeries.HasEval y :=
    standardLubinTatePrimitivePointIntegerAction_hasEval hπ n u
  have hkillLambda :
      standardLubinTateEndomorphismValue hπ n (π ^ (n + 1)) = 0 := by
    rw [standardLubinTateEndomorphismValue,
      standardLubinTateEndomorphismEvalAt_uniformizer_pow]
    simpa [standardLubinTateLevelCoefficientHom] using
      standardLubinTatePrimitivePointInteger_iterate_succ_eq_zero hπ n
  have hySucc :
      Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n) y
          (standardLubinTatePolynomialIterate F π (n + 1)) = 0 := by
    rw [← standardLubinTateEndomorphismEvalAt_uniformizer_pow
      hπ n y hy (n + 1)]
    calc
      standardLubinTateEndomorphismEvalAt hπ n y hy
          (π ^ (n + 1)) =
          standardLubinTateEndomorphismValue hπ n
            (π ^ (n + 1) * (u : F.valuationSubring)) := by
        simpa [y, standardLubinTatePrimitivePointIntegerAction] using
          (standardLubinTateEndomorphismValue_mul hπ n
            (π ^ (n + 1)) (u : F.valuationSubring)).symm
      _ =
          standardLubinTateEndomorphismValue hπ n
            ((u : F.valuationSubring) * π ^ (n + 1)) := by
        rw [mul_comm]
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTateEndomorphismValue hπ n (π ^ (n + 1)))
            (standardLubinTateEndomorphismValue_hasEval hπ n
              (π ^ (n + 1)))
            (u : F.valuationSubring) :=
        standardLubinTateEndomorphismValue_mul hπ n
          (u : F.valuationSubring) (π ^ (n + 1))
      _ =
          standardLubinTateEndomorphismEvalAt hπ n 0
            PowerSeries.HasEval.zero (u : F.valuationSubring) := by
        apply
          standardLubinTateEndomorphismEvalAt_eq_of_point_eq
            hπ n
        exact hkillLambda
      _ = 0 :=
        standardLubinTateEndomorphismEvalAt_zero_point hπ n
          (u : F.valuationSubring)
  have hyN :
      Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n) y
          (standardLubinTatePolynomialIterate F π n) ≠ 0 := by
    intro hyNZero
    have hyEvalZero :
        standardLubinTateEndomorphismEvalAt hπ n y hy (π ^ n) = 0 := by
      rw [standardLubinTateEndomorphismEvalAt_uniformizer_pow]
      exact hyNZero
    let z := standardLubinTateEndomorphismValue hπ n (π ^ n)
    let hz : PowerSeries.HasEval z :=
      standardLubinTateEndomorphismValue_hasEval hπ n (π ^ n)
    have huzero :
        standardLubinTateEndomorphismEvalAt hπ n z hz
            (u : F.valuationSubring) = 0 := by
      calc
        standardLubinTateEndomorphismEvalAt hπ n z hz
            (u : F.valuationSubring) =
            standardLubinTateEndomorphismValue hπ n
              ((u : F.valuationSubring) * π ^ n) := by
          simpa [z] using
            (standardLubinTateEndomorphismValue_mul hπ n
              (u : F.valuationSubring) (π ^ n)).symm
        _ =
            standardLubinTateEndomorphismValue hπ n
              (π ^ n * (u : F.valuationSubring)) := by
          rw [mul_comm]
        _ =
            standardLubinTateEndomorphismEvalAt hπ n y hy (π ^ n) := by
          simpa [y, standardLubinTatePrimitivePointIntegerAction] using
            standardLubinTateEndomorphismValue_mul hπ n
              (π ^ n) (u : F.valuationSubring)
        _ = 0 := hyEvalZero
    have hzZero : z = 0 := by
      apply
        standardLubinTateEndomorphismEvalAt_unit_injective
          hπ n u hz PowerSeries.HasEval.zero
      rw [huzero,
        standardLubinTateEndomorphismEvalAt_zero_point]
    have hne :=
      standardLubinTatePrimitivePointInteger_iterate_ne_zero_of_le
        hπ n (show n ≤ n from le_rfl)
    apply hne
    change
      Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n) lambda
          (standardLubinTatePolynomialIterate F π n) = 0
    calc
      _ =
          standardLubinTateEndomorphismEvalAt hπ n lambda hlambda
            (π ^ n) :=
        (standardLubinTateEndomorphismEvalAt_uniformizer_pow
          hπ n lambda hlambda n).symm
      _ = standardLubinTateEndomorphismValue hπ n (π ^ n) := rfl
      _ = 0 := by simpa [z] using hzZero
  have hfactor :=
    congrArg
      (Polynomial.eval₂
        (standardLubinTateLevelCoefficientHom hπ n) y)
      (standardLubinTatePolynomialIterate_succ_factor F π n)
  rw [hySucc, Polynomial.eval₂_mul] at hfactor
  have hprimitive :
      Polynomial.eval₂
          (standardLubinTateLevelCoefficientHom hπ n) y
          (standardLubinTatePrimitivePolynomial F π n) = 0 :=
    (mul_eq_zero.mp hfactor.symm).resolve_left hyN
  have hprimitiveMap :=
    congrArg (standardLubinTateLevelIntegerToSeparableClosure hπ n)
      hprimitive
  rw [map_zero, Polynomial.hom_eval₂,
    standardLubinTateLevelIntegerToSeparableClosure_comp_coefficientHom]
      at hprimitiveMap
  simpa [Polynomial.IsRoot,
    standardLubinTatePrimitivePolynomialOverField,
    standardLubinTatePrimitiveRootAction,
    Polynomial.eval_map, Polynomial.eval₂_map, y] using hprimitiveMap

end AnalyticAction

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.FiniteParameters
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finite unit parameters for standard Lubin--Tate levels

For a local field `F`, the unit parameters visible at primitive level `n + 1`
are the valuation-ring units modulo the higher principal-unit subgroup
`U^(n + 1)`.  This file records that quotient, chooses representatives, and
computes its cardinality as

`(q - 1) * q ^ n`,

where `q` is the residue-field cardinality.  The final declarations descend
the standard Lubin--Tate action on the chosen primitive point to this finite
parameter quotient.
-/

noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF

variable {K : Type u} [Field K]

/-- The finite unit parameters visible on the primitive level-`n + 1`
standard Lubin--Tate torsion point. -/
def standardLubinTateUnitParameter
    (F : LocalField.{u, v} K) (n : ℕ) : Type u :=
  F.valuationSubringˣ ⧸
    CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)

/-- The finite unit parameter quotient carries its canonical commutative
group structure. -/
instance standardLubinTateUnitParameter_commGroup
    (F : LocalField.{u, v} K) (n : ℕ) :
    CommGroup (standardLubinTateUnitParameter F n) := by
  change CommGroup
    (F.valuationSubringˣ ⧸
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1))
  infer_instance

/-- The canonical class of a valuation-ring unit at primitive level
`n + 1`. -/
def standardLubinTateUnitParameterClass
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.valuationSubringˣ →* standardLubinTateUnitParameter F n :=
  QuotientGroup.mk'
    (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1))

/-- The finite-level unit parameter space is finite. -/
noncomputable instance standardLubinTateUnitParameter_finite
    (F : LocalField.{u, v} K) (n : ℕ) :
    Finite (standardLubinTateUnitParameter F n) := by
  change Finite
    (F.valuationSubringˣ ⧸
      CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1))
  exact
    higherPrincipalUnitGroup.finite_unitsModHigherPrincipalUnitGroup_of_finite_residue
      F.toCompleteDVF (n + 1)

/-- A chosen valuation-ring unit representing a finite unit parameter. -/
noncomputable def standardLubinTateUnitParameterChosenRepresentative
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : standardLubinTateUnitParameter F n) :
    F.valuationSubringˣ :=
  Classical.choose
    (QuotientGroup.mk'_surjective
      (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) a)

/-- The chosen representative has the prescribed quotient class. -/
@[simp]
theorem standardLubinTateUnitParameterChosenRepresentative_spec
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterClass F n
        (standardLubinTateUnitParameterChosenRepresentative F n a) = a :=
  Classical.choose_spec
    (QuotientGroup.mk'_surjective
      (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) a)

/-- Two valuation-ring units determine the same finite parameter exactly
when their quotient belongs to `U^(n + 1)`. -/
theorem standardLubinTateUnitParameterClass_eq_iff_div_mem
    (F : LocalField.{u, v} K) (n : ℕ)
    (a b : F.valuationSubringˣ) :
    standardLubinTateUnitParameterClass F n a =
        standardLubinTateUnitParameterClass F n b ↔
      a / b ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1) := by
  change
    QuotientGroup.mk'
        (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) a =
      QuotientGroup.mk'
        (CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) b ↔
      _
  exact QuotientGroup.eq_iff_div_mem

/-- The finite standard unit parameter set has cardinality
`(q - 1) * q ^ n`. -/
theorem standardLubinTateUnitParameter_natCard
    (F : LocalField.{u, v} K) (n : ℕ) :
    Nat.card (standardLubinTateUnitParameter F n) =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  let D := F.toCompleteDVF
  let U := CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration D
  let Q :=
    F.valuationSubringˣ ⧸
      CompleteDVF.higherPrincipalUnitGroup D (n + 1)
  let H : Subgroup Q :=
    U.principalUnitSubgroupClassInQuotient 1 (n + 1)
  have hlevel : 1 ≤ n + 1 := by omega
  obtain ⟨π, hπ⟩ := F.exists_uniformizer
  have hquotient :
      Nat.card (Q ⧸ H) = Nat.card F.residueField - 1 := by
    calc
      Nat.card (Q ⧸ H) =
          Nat.card
            (F.valuationSubringˣ ⧸
              CompleteDVF.higherPrincipalUnitGroup D 1) := by
        exact Nat.card_congr
          (U.quotientModuloPrincipalUnitClassEquivQuotientOfLe
            hlevel).toEquiv
      _ = Nat.card F.residueFieldˣ := by
        exact Nat.card_congr
          (higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits D).toEquiv
      _ = Nat.card F.residueField - 1 := Nat.card_units F.residueField
  have hsubquotient :
      Nat.card H = Nat.card F.residueField ^ n := by
    calc
      Nat.card H =
          Nat.card (U.principalUnitSubquotient 1 (n + 1)) := by
        exact
          (Nat.card_congr
            (U.principalUnitSubquotientEquivClassInQuotientOfLe
              hlevel).toEquiv).symm
      _ =
          Nat.card
            (CompleteDVF.higherPrincipalUnitGroup D 1 ⧸
              (CompleteDVF.higherPrincipalUnitGroup D (n + 1)).subgroupOf
                (CompleteDVF.higherPrincipalUnitGroup D 1)) := by
        exact Nat.card_congr
          (U.principalUnitSubquotientConcreteEquiv 1 (n + 1)).toEquiv
      _ = Nat.card F.residueField ^ n := by
        simpa [D] using
          (higherPrincipalUnitGroup.card_principalUnitSubquotient_one_eq_residue_pow_of_uniformizer
            D hπ hlevel)
  change Nat.card Q =
    (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H,
    hquotient, hsubquotient]

/-- The primitive root attached to a finite unit parameter.  A representative
is chosen only to evaluate the primitive action; the theorem below shows that
the value depends only on its quotient class. -/
noncomputable def standardLubinTateUnitParameterRoot
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    SeparableClosure K :=
  standardLubinTatePrimitiveRootAction hπ n
    (standardLubinTateUnitParameterChosenRepresentative F n a)

/-- The parameter root can be evaluated using any representative of its
quotient class. -/
theorem standardLubinTateUnitParameterRoot_eq_action_of_class_eq
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n)
    (u : F.valuationSubringˣ)
    (hu : standardLubinTateUnitParameterClass F n u = a) :
    standardLubinTateUnitParameterRoot F hπ n a =
      standardLubinTatePrimitiveRootAction hπ n u := by
  apply
    standardLubinTatePrimitiveRootAction_eq_of_div_mem_higherPrincipalUnitGroup
      hπ n
  exact
    (standardLubinTateUnitParameterClass_eq_iff_div_mem F n
      (standardLubinTateUnitParameterChosenRepresentative F n a) u).mp
        ((standardLubinTateUnitParameterChosenRepresentative_spec F n a).trans
          hu.symm)

/-- Evaluating at a canonical quotient class recovers the primitive action
of the original valuation-ring unit. -/
@[simp]
theorem standardLubinTateUnitParameterRoot_class
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (u : F.valuationSubringˣ) :
    standardLubinTateUnitParameterRoot F hπ n
        (standardLubinTateUnitParameterClass F n u) =
      standardLubinTatePrimitiveRootAction hπ n u :=
  standardLubinTateUnitParameterRoot_eq_action_of_class_eq
    F hπ n _ u rfl

/-- Every finite unit parameter gives a root of the primitive level
polynomial. -/
theorem standardLubinTateUnitParameterRoot_isRoot
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    ((standardLubinTatePrimitivePolynomialOverField F π n).map
      (algebraMap K (SeparableClosure K))).IsRoot
        (standardLubinTateUnitParameterRoot F hπ n a) := by
  simpa [standardLubinTateUnitParameterRoot] using
    standardLubinTatePrimitiveRootAction_isRoot hπ n
      (standardLubinTateUnitParameterChosenRepresentative F n a)

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.LevelAutomorphisms
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Automorphisms of standard Lubin--Tate level fields

The finite unit parameters at primitive level `n + 1` act on the chosen
primitive division point.  Once the resulting roots are regarded as elements
of the simple level field, the canonical power basis lifts them to algebra
automorphisms.  Faithfulness of the finite action and the parameter-cardinality
formula then show that the automorphism group has cardinality equal to the
field degree, hence that every standard level is Galois.
-/

noncomputable section

open scoped Polynomial PowerSeries

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open ValuationTheory.DiscreteValuationField

variable {K : Type u} [Field K]

 noncomputable local instance (priority := 50)
    standardLubinTateLevelAutomorphismCoefficientUniformSpace
    (F : LocalField.{u, v} K) :
    UniformSpace F.valuationSubring :=
  ⊥

 noncomputable local instance
    standardLubinTateLevelAutomorphismTargetWithIdeal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal

 noncomputable local instance
    standardLubinTateLevelAutomorphismTargetCompleteSpace
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

 noncomputable local instance
    standardLubinTateLevelAutomorphismTargetT2Space
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

/-- A finite parameter root, regarded as an element of its standard level
field through the analytically constructed integral action. -/
noncomputable def standardLubinTateUnitParameterLevelRoot
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    standardLubinTateLevelField hπ n :=
  standardLubinTatePrimitiveLevelAction hπ n
    (standardLubinTateUnitParameterChosenRepresentative F n a)

/-- The level-field realization of a parameter root agrees with its ambient
separable-closure realization. -/
@[simp]
theorem standardLubinTateUnitParameterLevelRoot_coe
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    (standardLubinTateUnitParameterLevelRoot F hπ n a :
      SeparableClosure K) =
        standardLubinTateUnitParameterRoot F hπ n a := by
  simp [standardLubinTateUnitParameterLevelRoot,
    standardLubinTateUnitParameterRoot]

/-- Distinct finite unit parameters give distinct roots inside the standard
level field. -/
theorem standardLubinTateUnitParameterLevelRoot_injective
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    Function.Injective
      (standardLubinTateUnitParameterLevelRoot F hπ n) := by
  intro a b hab
  let u :=
    standardLubinTateUnitParameterChosenRepresentative F n a
  let w :=
    standardLubinTateUnitParameterChosenRepresentative F n b
  have hroot :
      standardLubinTatePrimitiveRootAction hπ n u =
        standardLubinTatePrimitiveRootAction hπ n w := by
    have hcoe := congrArg
      (fun z : standardLubinTateLevelField hπ n =>
        (z : SeparableClosure K)) hab
    simpa [standardLubinTateUnitParameterLevelRoot,
      standardLubinTatePrimitiveLevelAction_coe] using hcoe
  have hdiv :
      u / w ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1) :=
    (standardLubinTatePrimitiveRootAction_eq_iff_div_mem_higherPrincipalUnitGroup
      hπ n u w).mp hroot
  calc
    a = standardLubinTateUnitParameterClass F n u := by
      simp [u]
    _ = standardLubinTateUnitParameterClass F n w :=
      (standardLubinTateUnitParameterClass_eq_iff_div_mem
        F n u w).2 hdiv
    _ = b := by
      simp [w]

/-- The identity parameter gives the chosen power-basis generator. -/
@[simp]
theorem standardLubinTateUnitParameterLevelRoot_one
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateUnitParameterLevelRoot F hπ n 1 =
      (standardLubinTateLevelPowerBasis hπ n).gen := by
  apply Subtype.ext
  rw [standardLubinTateUnitParameterLevelRoot_coe]
  have hroot :
      standardLubinTateUnitParameterRoot F hπ n 1 =
        standardLubinTatePrimitiveRootAction hπ n
          (1 : F.valuationSubringˣ) := by
    simpa only [map_one] using
      standardLubinTateUnitParameterRoot_class F hπ n
        (1 : F.valuationSubringˣ)
  rw [hroot, standardLubinTatePrimitiveRootAction_one]
  simpa only [standardLubinTateLevelGenerator] using
    (standardLubinTateLevelGenerator_coe hπ n).symm

/-- A parameter root annihilates the minimal polynomial of the canonical
level-field generator. -/
theorem standardLubinTateUnitParameterLevelRoot_aeval_minpoly
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    Polynomial.aeval (standardLubinTateUnitParameterLevelRoot F hπ n a)
        (minpoly K (standardLubinTateLevelPowerBasis hπ n).gen) = 0 := by
  rw [standardLubinTateLevelPowerBasis_minpoly]
  let ι : standardLubinTateLevelField hπ n →ₐ[K] SeparableClosure K :=
    (standardLubinTateLevelField hπ n).val
  apply ι.injective
  change ι (Polynomial.aeval
    (standardLubinTateUnitParameterLevelRoot F hπ n a)
    (standardLubinTatePrimitivePolynomialOverField F π n)) = ι 0
  rw [← Polynomial.aeval_algHom_apply (f := ι), map_zero]
  change Polynomial.eval₂
    (algebraMap K (SeparableClosure K))
    (standardLubinTateUnitParameterRoot F hπ n a)
    (standardLubinTatePrimitivePolynomialOverField F π n) = 0
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    standardLubinTateUnitParameterRoot_isRoot F hπ n a

/-- The algebra endomorphism sending the chosen primitive generator to the
root attached to a finite unit parameter. -/
noncomputable def standardLubinTateUnitParameterAlgHom
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    standardLubinTateLevelField hπ n →ₐ[K]
      standardLubinTateLevelField hπ n :=
  (standardLubinTateLevelPowerBasis hπ n).lift
    (standardLubinTateUnitParameterLevelRoot F hπ n a)
    (standardLubinTateUnitParameterLevelRoot_aeval_minpoly F hπ n a)

/-- The parameter endomorphism sends the power-basis generator to the
corresponding parameter root. -/
@[simp]
theorem standardLubinTateUnitParameterAlgHom_apply_gen
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterAlgHom F hπ n a
        (standardLubinTateLevelPowerBasis hπ n).gen =
      standardLubinTateUnitParameterLevelRoot F hπ n a :=
  (standardLubinTateLevelPowerBasis hπ n).lift_gen _ _

/-- The finite-dimensional parameter endomorphism is an automorphism. -/
noncomputable def standardLubinTateUnitParameterAlgEquiv
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    standardLubinTateLevelField hπ n ≃ₐ[K]
      standardLubinTateLevelField hπ n := by
  letI : FiniteDimensional K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  exact AlgEquiv.ofBijective
    (standardLubinTateUnitParameterAlgHom F hπ n a)
    (AlgHom.bijective
      (standardLubinTateUnitParameterAlgHom F hπ n a))

/-- The parameter automorphism sends the power-basis generator to the
corresponding parameter root. -/
@[simp]
theorem standardLubinTateUnitParameterAlgEquiv_apply_gen
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterAlgEquiv F hπ n a
        (standardLubinTateLevelPowerBasis hπ n).gen =
      standardLubinTateUnitParameterLevelRoot F hπ n a := by
  rw [standardLubinTateUnitParameterAlgEquiv,
    AlgEquiv.ofBijective_apply,
    standardLubinTateUnitParameterAlgHom_apply_gen]

 theorem
    standardLubinTateLevelAlgEquiv_mem_valuationSubring_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ)
    (σ : Gal((standardLubinTateLevelField hπ n) / K))
    (x : standardLubinTateLevelField hπ n) :
    x ∈ (standardLubinTateLevelCompleteDVF hπ n).valuation.valuationSubring ↔
      σ x ∈
        (standardLubinTateLevelCompleteDVF hπ n).valuation.valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  let : IsScalarTower F.valuationSubring target.valuationSubring
      (standardLubinTateLevelField hπ n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsIntegralClosure target.valuationSubring F.valuationSubring
      (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelCompleteDVF_isIntegralClosure hπ n
  have hforward
      (τ : Gal((standardLubinTateLevelField hπ n) / K))
      {y : standardLubinTateLevelField hπ n}
      (hy : y ∈ target.valuation.valuationSubring) :
      τ y ∈ target.valuation.valuationSubring := by
    have hyIntegral : IsIntegral F.valuationSubring y :=
      (IsIntegralClosure.isIntegral_iff
        (A := target.valuationSubring)
        (R := F.valuationSubring)
        (B := standardLubinTateLevelField hπ n)).2
          ⟨⟨y, hy⟩, rfl⟩
    have hτIntegral : IsIntegral F.valuationSubring (τ y) :=
      IsIntegral.map τ.toAlgHom hyIntegral
    rcases
        (IsIntegralClosure.isIntegral_iff
          (A := target.valuationSubring)
          (R := F.valuationSubring)
          (B := standardLubinTateLevelField hπ n)).1 hτIntegral
      with ⟨z, hz⟩
    exact hz ▸ z.property
  constructor
  · exact hforward σ
  · intro hσx
    have hback := hforward σ.symm hσx
    simpa using hback

 noncomputable def
    standardLubinTateLevelAutomorphismIntegerRingEquiv
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ)
    (σ : Gal((standardLubinTateLevelField hπ n) / K)) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring ≃+*
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  higherPrincipalUnitGroup.valuationSubringRingEquivOfPreserves
    (standardLubinTateLevelCompleteDVF hπ n)
    σ.toRingEquiv
    (standardLubinTateLevelAlgEquiv_mem_valuationSubring_iff
      hπ n σ)

@[simp]
private theorem
    standardLubinTateLevelAutomorphismIntegerRingEquiv_apply
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ)
    (σ : Gal((standardLubinTateLevelField hπ n) / K))
    (x :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) :
    (standardLubinTateLevelAutomorphismIntegerRingEquiv hπ n σ x).val =
        σ x.val :=
  rfl

private theorem
    standardLubinTateLevelAutomorphismIntegerRingEquiv_continuous
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ)
    (σ : Gal((standardLubinTateLevelField hπ n) / K)) :
    Continuous
      (standardLubinTateLevelAutomorphismIntegerRingEquiv hπ n σ) := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  let r :=
    standardLubinTateLevelAutomorphismIntegerRingEquiv hπ n σ
  apply continuous_of_continuousAt_zero r.toAddMonoidHom
  rw [ContinuousAt, map_zero]
  have hadic : IsAdic target.maximalIdeal := rfl
  apply (hadic.hasBasis_nhds_zero.tendsto_right_iff).2
  intro m _
  apply (hadic.hasBasis_nhds_zero.mem_iff).2
  refine ⟨m, trivial, ?_⟩
  intro x hx
  exact
    (higherPrincipalUnitGroup.valuationSubringRingEquivOfPreserves_mem_maximalIdeal_pow_iff
        target σ.toRingEquiv
        (standardLubinTateLevelAlgEquiv_mem_valuationSubring_iff
          hπ n σ)
        m x).2 hx

private theorem
    standardLubinTateLevelAutomorphismIntegerRingEquiv_comp_coefficientHom
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ)
    (σ : Gal((standardLubinTateLevelField hπ n) / K)) :
    (standardLubinTateLevelAutomorphismIntegerRingEquiv hπ n σ :
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring →+*
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring).comp
        (standardLubinTateLevelCoefficientHom hπ n) =
      standardLubinTateLevelCoefficientHom hπ n := by
  ext a : 1
  apply Subtype.ext
  simp only [RingHom.comp_apply,
    standardLubinTateLevelCoefficientHom_apply]
  exact σ.commutes (a : K)

private theorem
    standardLubinTateLevelAutomorphismIntegerRingEquiv_primitivePoint_hasEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ)
    (σ : Gal((standardLubinTateLevelField hπ n) / K)) :
    PowerSeries.HasEval
      (standardLubinTateLevelAutomorphismIntegerRingEquiv hπ n σ
        (standardLubinTatePrimitivePointInteger hπ n)) := by
  let r :=
    standardLubinTateLevelAutomorphismIntegerRingEquiv hπ n σ
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  have hlambda :
      Filter.Tendsto (fun m : ℕ => lambda ^ m) Filter.atTop
        (nhds (0 :
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)) :=
    standardLubinTatePrimitivePointInteger_hasEval hπ n
  have hr :
      Filter.Tendsto (fun m : ℕ => r (lambda ^ m)) Filter.atTop
        (nhds (r 0)) :=
    Filter.Tendsto.comp
      (standardLubinTateLevelAutomorphismIntegerRingEquiv_continuous
        hπ n σ).continuousAt
      hlambda
  change Filter.Tendsto
    (fun m : ℕ => (r lambda) ^ m) Filter.atTop (nhds 0)
  simpa only [map_pow, map_zero] using hr

private theorem
    standardLubinTateLevelAutomorphismIntegerRingEquiv_endomorphismValue
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ)
    (σ : Gal((standardLubinTateLevelField hπ n) / K))
    (a : F.valuationSubring) :
    standardLubinTateLevelAutomorphismIntegerRingEquiv hπ n σ
        (standardLubinTateEndomorphismValue hπ n a) =
      standardLubinTateEndomorphismEvalAt hπ n
        (standardLubinTateLevelAutomorphismIntegerRingEquiv hπ n σ
          (standardLubinTatePrimitivePointInteger hπ n))
        (standardLubinTateLevelAutomorphismIntegerRingEquiv_primitivePoint_hasEval
          hπ n σ)
        a := by
  let r :=
    standardLubinTateLevelAutomorphismIntegerRingEquiv hπ n σ
  have hcomp :=
    PowerSeries.comp_eval₂
      (φ := standardLubinTateLevelCoefficientHom hπ n)
      continuous_of_discreteTopology
      (standardLubinTatePrimitivePointInteger_hasEval hπ n)
      (ε := (r :
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring →+*
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring))
      (standardLubinTateLevelAutomorphismIntegerRingEquiv_continuous
        hπ n σ)
  have happ := congrArg
    (fun f =>
      f (SameUniformizer.standardLubinTateEndomorphism hπ a))
    hcomp
  rw [
    standardLubinTateLevelAutomorphismIntegerRingEquiv_comp_coefficientHom
      hπ n σ] at happ
  simpa [standardLubinTateEndomorphismValue,
    standardLubinTateEndomorphismEvalAt,
    standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, Function.comp_apply, r] using happ

/-- A parameter automorphism transports every parameter root according to
multiplication of finite unit parameters. -/
theorem standardLubinTateUnitParameterAlgEquiv_apply_levelRoot
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a b : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterAlgEquiv F hπ n a
        (standardLubinTateUnitParameterLevelRoot F hπ n b) =
      standardLubinTateUnitParameterLevelRoot F hπ n (a * b) := by
  let u :=
    standardLubinTateUnitParameterChosenRepresentative F n a
  let w :=
    standardLubinTateUnitParameterChosenRepresentative F n b
  let z :=
    standardLubinTateUnitParameterChosenRepresentative F n (a * b)
  let σ := standardLubinTateUnitParameterAlgEquiv F hπ n a
  let r :=
    standardLubinTateLevelAutomorphismIntegerRingEquiv hπ n σ
  have hrgen :
      r (standardLubinTatePrimitivePointInteger hπ n) =
        standardLubinTatePrimitivePointIntegerAction hπ n u := by
    apply Subtype.ext
    rw [standardLubinTateLevelAutomorphismIntegerRingEquiv_apply,
      standardLubinTatePrimitivePointInteger_coe]
    simp [σ, u, standardLubinTateLevelGenerator,
      standardLubinTateUnitParameterLevelRoot,
      standardLubinTatePrimitiveLevelAction]
  have hrw :
      r (standardLubinTatePrimitivePointIntegerAction hπ n w) =
        standardLubinTatePrimitivePointIntegerAction hπ n (w * u) := by
    calc
      r (standardLubinTatePrimitivePointIntegerAction hπ n w) =
          standardLubinTateEndomorphismEvalAt hπ n
            (r (standardLubinTatePrimitivePointInteger hπ n))
            (standardLubinTateLevelAutomorphismIntegerRingEquiv_primitivePoint_hasEval
              hπ n σ)
            (w : F.valuationSubring) := by
              simpa [standardLubinTatePrimitivePointIntegerAction] using
                standardLubinTateLevelAutomorphismIntegerRingEquiv_endomorphismValue
                  hπ n σ (w : F.valuationSubring)
      _ =
          standardLubinTateEndomorphismEvalAt hπ n
            (standardLubinTatePrimitivePointIntegerAction hπ n u)
            (standardLubinTatePrimitivePointIntegerAction_hasEval hπ n u)
            (w : F.valuationSubring) := by
              simp only [hrgen]
      _ = standardLubinTatePrimitivePointIntegerAction hπ n (w * u) :=
        (standardLubinTatePrimitivePointIntegerAction_mul
          hπ n w u).symm
  have hclass :
      standardLubinTateUnitParameterClass F n (w * u) =
        standardLubinTateUnitParameterClass F n z := by
    calc
      standardLubinTateUnitParameterClass F n (w * u) =
          b * a := by
            rw [map_mul]
            simp [u, w]
      _ = a * b := mul_comm b a
      _ = standardLubinTateUnitParameterClass F n z := by
        simp [z]
  have hdiv :
      w * u / z ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1) :=
    (standardLubinTateUnitParameterClass_eq_iff_div_mem
      F n (w * u) z).mp hclass
  have hwuz :
      standardLubinTatePrimitivePointIntegerAction hπ n (w * u) =
        standardLubinTatePrimitivePointIntegerAction hπ n z :=
    (standardLubinTatePrimitivePointIntegerAction_eq_iff_div_mem_higherPrincipalUnitGroup
      hπ n (w * u) z).2 hdiv
  change
    σ
      (standardLubinTatePrimitivePointIntegerAction hπ n w).val =
      (standardLubinTatePrimitivePointIntegerAction hπ n z).val
  calc
    σ
        (standardLubinTatePrimitivePointIntegerAction hπ n w).val =
        (r (standardLubinTatePrimitivePointIntegerAction hπ n w)).val := by
            rw [
              standardLubinTateLevelAutomorphismIntegerRingEquiv_apply]
    _ =
        (standardLubinTatePrimitivePointIntegerAction hπ n (w * u)).val :=
      congrArg Subtype.val hrw
    _ =
        (standardLubinTatePrimitivePointIntegerAction hπ n z).val :=
      congrArg Subtype.val hwuz

/-- The identity parameter gives the identity level-field automorphism. -/
theorem standardLubinTateUnitParameterAlgEquiv_one
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateUnitParameterAlgEquiv F hπ n 1 = 1 := by
  apply MulSemiringAction.toAlgHom_injective K
    (standardLubinTateLevelField hπ n)
  apply (standardLubinTateLevelPowerBasis hπ n).algHom_ext
  simp only [MulSemiringAction.toAlgHom_apply, one_smul,
    AlgEquiv.smul_def]
  rw [standardLubinTateUnitParameterAlgEquiv_apply_gen,
    standardLubinTateUnitParameterLevelRoot_one]

/-- Multiplication of finite parameters is composition of the associated
level-field automorphisms. -/
theorem standardLubinTateUnitParameterAlgEquiv_mul
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a b : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterAlgEquiv F hπ n (a * b) =
      standardLubinTateUnitParameterAlgEquiv F hπ n a *
        standardLubinTateUnitParameterAlgEquiv F hπ n b := by
  apply MulSemiringAction.toAlgHom_injective K
    (standardLubinTateLevelField hπ n)
  apply (standardLubinTateLevelPowerBasis hπ n).algHom_ext
  simp only [MulSemiringAction.toAlgHom_apply, mul_smul,
    AlgEquiv.smul_def]
  rw [standardLubinTateUnitParameterAlgEquiv_apply_gen,
    standardLubinTateUnitParameterAlgEquiv_apply_gen,
    standardLubinTateUnitParameterAlgEquiv_apply_levelRoot]

/-- The explicit map from finite unit parameters to the finite-level Galois
group. -/
noncomputable def standardLubinTateUnitParameterToGal
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateUnitParameter F n →
      Gal((standardLubinTateLevelField hπ n) / K) :=
  standardLubinTateUnitParameterAlgEquiv F hπ n

/-- Faithfulness of the primitive action makes the parameter-to-automorphism
map injective. -/
theorem standardLubinTateUnitParameterToGal_injective
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    Function.Injective
      (standardLubinTateUnitParameterToGal F hπ n) := by
  intro a b hab
  apply standardLubinTateUnitParameterLevelRoot_injective F hπ n
  have hgen := congrArg
    (fun σ : Gal((standardLubinTateLevelField hπ n) / K) =>
      σ (standardLubinTateLevelPowerBasis hπ n).gen) hab
  simpa [standardLubinTateUnitParameterToGal] using hgen

/-- The explicit parameter map preserves the identity element. -/
theorem standardLubinTateUnitParameterToGal_one
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateUnitParameterToGal F hπ n 1 = 1 := by
  simpa [standardLubinTateUnitParameterToGal] using
    standardLubinTateUnitParameterAlgEquiv_one F hπ n

/-- The explicit parameter map preserves multiplication. -/
theorem standardLubinTateUnitParameterToGal_mul
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a b : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterToGal F hπ n (a * b) =
      standardLubinTateUnitParameterToGal F hπ n a *
        standardLubinTateUnitParameterToGal F hπ n b := by
  simpa [standardLubinTateUnitParameterToGal] using
    standardLubinTateUnitParameterAlgEquiv_mul F hπ n a b

/-- The automorphism group of a standard finite level is finite. -/
noncomputable instance standardLubinTateLevelField_galFinite
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Finite (Gal((standardLubinTateLevelField hπ n) / K)) := by
  let : FiniteDimensional K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : Module.Free K (standardLubinTateLevelField hπ n) :=
    Module.Free.of_divisionRing _ _
  let : Finite
      ((standardLubinTateLevelField hπ n) →ₐ[K]
        (standardLubinTateLevelField hπ n)) :=
    Finite.algHom _ _ _
  exact Finite.algEquiv

/-- The number of base-field automorphisms of a standard level is at most
its field degree. -/
theorem standardLubinTateLevelField_natCard_gal_le_finrank
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Nat.card (Gal((standardLubinTateLevelField hπ n) / K)) ≤
      Module.finrank K (standardLubinTateLevelField hπ n) := by
  let : FiniteDimensional K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  rw [Nat.card_eq_fintype_card]
  exact AlgEquiv.card_le

/-- The automorphism group of a standard finite level has cardinality equal
to the field degree. -/
theorem standardLubinTateLevelField_natCard_gal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Nat.card (Gal((standardLubinTateLevelField hπ n) / K)) =
      Module.finrank K (standardLubinTateLevelField hπ n) := by
  let : FiniteDimensional K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  apply Nat.le_antisymm
  · exact standardLubinTateLevelField_natCard_gal_le_finrank hπ n
  · calc
      Module.finrank K (standardLubinTateLevelField hπ n) =
          Nat.card (standardLubinTateUnitParameter F n) := by
        rw [standardLubinTateLevelField_finrank hπ n,
          standardLubinTateUnitParameter_natCard F n]
      _ ≤ Nat.card (Gal((standardLubinTateLevelField hπ n) / K)) :=
        Nat.card_le_card_of_injective
          (standardLubinTateUnitParameterToGal F hπ n)
          (standardLubinTateUnitParameterToGal_injective F hπ n)

/-- The parameter-to-Galois map is bijective. -/
theorem standardLubinTateUnitParameterToGal_bijective
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    Function.Bijective
      (standardLubinTateUnitParameterToGal F hπ n) := by
  apply (Nat.bijective_iff_injective_and_card
    (standardLubinTateUnitParameterToGal F hπ n)).2
  refine
    ⟨standardLubinTateUnitParameterToGal_injective F hπ n, ?_⟩
  rw [standardLubinTateUnitParameter_natCard F n,
    ← standardLubinTateLevelField_finrank hπ n,
    ← standardLubinTateLevelField_natCard_gal hπ n]

/-- Every finite-level automorphism is obtained from a finite unit
parameter. -/
theorem standardLubinTateUnitParameterToGal_surjective
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    Function.Surjective
      (standardLubinTateUnitParameterToGal F hπ n) :=
  (standardLubinTateUnitParameterToGal_bijective F hπ n).2

/-- Every standard finite Lubin--Tate level field is Galois over its base
field. -/
theorem standardLubinTateLevelField_isGalois
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsGalois K (standardLubinTateLevelField hπ n) := by
  let : FiniteDimensional K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  exact IsGalois.of_card_aut_eq_finrank K
    (standardLubinTateLevelField hπ n)
    (standardLubinTateLevelField_natCard_gal hπ n)

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.FiniteParameterFiltration
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Principal-unit filtration on finite Lubin--Tate parameters

The parameter group at primitive level `n + 1` is
`O_Fˣ / U_F^(n + 1)`.  The image of `U_F^k` gives its natural decreasing
filtration.  For `1 ≤ k ≤ n + 1`, that image has cardinality
`q ^ (n + 1 - k)`.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF

variable {K : Type u} [Field K]

/-- The image of the `k`-th higher principal-unit group in the finite
parameter quotient at primitive level `n + 1`. -/
def standardLubinTateUnitParameterSubgroup
    (F : LocalField.{u, v} K) (n k : ℕ) :
    Subgroup (standardLubinTateUnitParameter F n) :=
  (higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF).principalUnitSubgroupClassInQuotient
    k (n + 1)

/-- A represented finite parameter belongs to the `k`-th parameter subgroup
exactly when its representative lies in `U_F^k`. -/
theorem standardLubinTateUnitParameterClass_mem_subgroup_iff
    (F : LocalField.{u, v} K) (n k : ℕ) (hk : k ≤ n + 1)
    (u : F.valuationSubringˣ) :
    standardLubinTateUnitParameterClass F n u ∈
        standardLubinTateUnitParameterSubgroup F n k ↔
      u ∈ higherPrincipalUnitGroup F.toCompleteDVF k := by
  change
    QuotientGroup.mk'
        (higherPrincipalUnitGroup F.toCompleteDVF (n + 1)) u ∈
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF).principalUnitSubgroupClassInQuotient
        k (n + 1) ↔
      u ∈ higherPrincipalUnitGroup F.toCompleteDVF k
  exact
    AntitoneSubgroupFiltration.quotient_principalUnitSubgroup_mk_mem_classInQuotient_iff
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF)
      hk u

/-- The `k`-th finite parameter subgroup has cardinality
`q ^ (n + 1 - k)` throughout the principal-unit range. -/
theorem standardLubinTateUnitParameterSubgroup_natCard
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    Nat.card (standardLubinTateUnitParameterSubgroup F n k) =
      Nat.card F.residueField ^ (n + 1 - k) := by
  let D := F.toCompleteDVF
  let U := higherPrincipalUnitGroup.toPrincipalUnitFiltration D
  let hfinite (i j : ℕ) : Finite (U.principalUnitSubquotient i j) :=
    higherPrincipalUnitGroup.finite_principalUnitSubquotient_of_finite_residue D i j
  have hnormal : ∀ i : ℕ, (U.principalUnitSubgroup i).Normal := by
    intro i
    change (higherPrincipalUnitGroup D i).Normal
    infer_instance
  have hend : k + (n + 1 - k) = n + 1 :=
    Nat.add_sub_of_le hkn
  calc
    Nat.card (standardLubinTateUnitParameterSubgroup F n k) =
        Nat.card (U.principalUnitSubquotient k (n + 1)) := by
      exact
        (Nat.card_congr
          (U.principalUnitSubquotientEquivClassInQuotientOfLe hkn).toEquiv).symm
    _ = Nat.card
          (U.principalUnitSubquotient k (k + (n + 1 - k))) := by
      rw [hend]
    _ =
        ∏ i ∈ Finset.range (n + 1 - k),
          Nat.card (U.principalUnitGradedPiece (k + i)) := by
      rw [U.card_principalUnitSubquotient_eq_prod_gradedPiece
        hnormal k (n + 1 - k)]
    _ =
        ∏ _i ∈ Finset.range (n + 1 - k),
          Nat.card F.residueField := by
      apply Finset.prod_congr rfl
      intro i _hi
      have hki : 1 ≤ k + i := by omega
      calc
        Nat.card (U.principalUnitGradedPiece (k + i)) =
            Nat.card
              (higherPrincipalUnitGroup.principalUnitSuccQuot
                D (k + i)) :=
          Nat.card_congr
            (higherPrincipalUnitGroup.principalUnitSuccQuotEquivGradedPiece
              D (k + i)).symm.toEquiv
        _ = Nat.card F.residueField :=
          higherPrincipalUnitGroup.card_principalUnitSuccQuot_eq_residue_of_uniformizer
            D hπ (k + i) hki
    _ = Nat.card F.residueField ^ (n + 1 - k) := by
      simp

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.LevelValuation
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Uniqueness of the valuation on standard Lubin--Tate levels

The standard level field is finite and Galois over the local base field.
Consequently the complete discrete valuation selected from its integral
closure is the unique extension of the base valuation.  This is the bridge
needed by the genuine lower- and upper-numbering ramification groups.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} [Field K]

/-- The chosen complete valuation on a standard Lubin--Tate level is the
unique extension of the base valuation. -/
theorem standardLubinTateLevelCompleteDVF_hasUniqueValuationExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    ValuationTheory.DiscreteValuationField.ValuedExtension.HasUniqueValuationExtension.{u, v, u, 0, 0}
      (base := F.toCompleteDVF)
      (target := standardLubinTateLevelCompleteDVF hπ n) := by
  let : FiniteDimensional K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsGalois K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_isGalois hπ n
  intro Gamma' _ v'
  exact
    (hasUniqueValuationExtension_of_finite_separable.{u, v, u, 0, 0}
      F.toCompleteDVF (standardLubinTateLevelCompleteDVF hπ n)) v'

/-- The same uniqueness statement after forgetting completeness, in the form
used by the real ramification-group API. -/
theorem standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, u, 0, 0}
      F.toCompleteDVF.toDVF
      (standardLubinTateLevelCompleteDVF hπ n).toDVF :=
  standardLubinTateLevelCompleteDVF_hasUniqueValuationExtension hπ n

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.LevelAbelian
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Abelian standard Lubin--Tate level fields

The finite unit parameter group

`O_F^* / U_F^(n + 1)`

acts multiplicatively and faithfully on the primitive level-`n + 1`
division point.  The finite-level automorphism calculation identifies this
parameter group bijectively with the full Galois group.  We package that
identification as a multiplicative equivalence and transport commutativity
to the Galois group.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The multiplicative map from finite unit parameters to automorphisms of
the standard Lubin--Tate level field. -/
noncomputable def standardLubinTateUnitParameterToGalHom
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateUnitParameter F n →*
      Gal((standardLubinTateLevelField hπ n) / K) where
  toFun := standardLubinTateUnitParameterToGal F hπ n
  map_one' := standardLubinTateUnitParameterToGal_one F hπ n
  map_mul' := standardLubinTateUnitParameterToGal_mul F hπ n

/-- The homomorphism has the original parameter-to-Galois map as its
underlying function. -/
@[simp]
theorem standardLubinTateUnitParameterToGalHom_apply
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterToGalHom F hπ n a =
      standardLubinTateUnitParameterToGal F hπ n a :=
  rfl

/-- Finite unit parameters are multiplicatively equivalent to the full
Galois group of the standard level field. -/
noncomputable def standardLubinTateUnitParameterEquivGal
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateUnitParameter F n ≃*
      Gal((standardLubinTateLevelField hπ n) / K) :=
  MulEquiv.ofBijective
    (standardLubinTateUnitParameterToGalHom F hπ n)
    (by
      change Function.Bijective
        (standardLubinTateUnitParameterToGal F hπ n)
      exact standardLubinTateUnitParameterToGal_bijective F hπ n)

/-- The multiplicative equivalence evaluates as the original explicit
parameter automorphism. -/
@[simp]
theorem standardLubinTateUnitParameterEquivGal_apply
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterEquivGal F hπ n a =
      standardLubinTateUnitParameterToGal F hπ n a :=
  rfl

/-- The inverse of the explicit unit-parameter automorphism acts on the
chosen primitive generator through the inverse Lubin--Tate unit action.

This is the pointwise `[u⁻¹]` target needed for the later comparison with
the actual local Artin map; it does not identify the two maps merely from
their kernels. -/
@[simp]
theorem standardLubinTateUnitParameterEquivGal_inv_class_apply_gen
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (u : F.valuationSubringˣ) :
    (standardLubinTateUnitParameterEquivGal F hπ n
        (standardLubinTateUnitParameterClass F n u))⁻¹
        (standardLubinTateLevelPowerBasis hπ n).gen =
      standardLubinTatePrimitiveLevelAction hπ n u⁻¹ := by
  have hgal :
      (standardLubinTateUnitParameterEquivGal F hπ n
          (standardLubinTateUnitParameterClass F n u))⁻¹ =
        standardLubinTateUnitParameterEquivGal F hπ n
          (standardLubinTateUnitParameterClass F n u)⁻¹ :=
    ((standardLubinTateUnitParameterEquivGal F hπ n).map_inv _).symm
  rw [hgal]
  have hclass :
      (standardLubinTateUnitParameterClass F n u)⁻¹ =
        standardLubinTateUnitParameterClass F n u⁻¹ :=
    ((standardLubinTateUnitParameterClass F n).map_inv u).symm
  rw [hclass, standardLubinTateUnitParameterEquivGal_apply]
  change
    standardLubinTateUnitParameterAlgEquiv F hπ n
        (standardLubinTateUnitParameterClass F n u⁻¹)
        (standardLubinTateLevelPowerBasis hπ n).gen =
      standardLubinTatePrimitiveLevelAction hπ n u⁻¹
  rw [standardLubinTateUnitParameterAlgEquiv_apply_gen]
  apply Subtype.ext
  rw [standardLubinTateUnitParameterLevelRoot_coe,
    standardLubinTatePrimitiveLevelAction_coe,
    standardLubinTateUnitParameterRoot_class]

/-- The full Galois group of a standard finite Lubin--Tate level is
commutative. -/
theorem standardLubinTateLevelField_gal_comm
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ)
    (σ τ : Gal((standardLubinTateLevelField hπ n) / K)) :
    σ * τ = τ * σ := by
  let e := standardLubinTateUnitParameterEquivGal F hπ n
  apply e.symm.injective
  calc
    e.symm (σ * τ) = e.symm σ * e.symm τ := e.symm.map_mul σ τ
    _ = e.symm τ * e.symm σ := mul_comm _ _
    _ = e.symm (τ * σ) := (e.symm.map_mul τ σ).symm

/-- The Galois group of the standard level field is a commutative group. -/
instance standardLubinTateLevelField_isMulCommutative
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    IsMulCommutative
      (Gal((standardLubinTateLevelField hπ n) / K)) :=
  ⟨⟨standardLubinTateLevelField_gal_comm F hπ n⟩⟩

/-- Every standard finite Lubin--Tate level is abelian Galois over its base
local field. -/
instance standardLubinTateLevelField_isAbelianGalois
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    IsAbelianGalois K (standardLubinTateLevelField hπ n) where
  toIsGalois :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  toIsMulCommutative :=
    standardLubinTateLevelField_isMulCommutative F hπ n

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.GaloisParameterFiltration
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Principal-unit filtration on finite Lubin--Tate Galois groups

The multiplicative equivalence between finite unit parameters and the
Galois group transports the image of `U_F^k` to a subgroup of the Galois
group.  This file records membership both for quotient parameters and for
valuation-ring unit representatives, and preserves the expected cardinality
`q ^ (n + 1 - k)`.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF

variable {K : Type u} [Field K]

/-- The image of the `k`-th finite unit-parameter subgroup in the Galois
group of the standard level-`n + 1` Lubin--Tate extension. -/
noncomputable def standardLubinTateGaloisParameterSubgroup
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) :
    Subgroup (Gal((standardLubinTateLevelField hπ n) / K)) :=
  Subgroup.map (standardLubinTateUnitParameterToGalHom F hπ n)
    (standardLubinTateUnitParameterSubgroup F n k)

/-- The explicit parameter-to-Galois map reflects membership in every
transported parameter subgroup. -/
theorem standardLubinTateUnitParameterToGal_mem_galoisParameterSubgroup_iff
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (a : standardLubinTateUnitParameter F n) :
    standardLubinTateUnitParameterToGal F hπ n a ∈
        standardLubinTateGaloisParameterSubgroup F hπ n k ↔
      a ∈ standardLubinTateUnitParameterSubgroup F n k := by
  change
    standardLubinTateUnitParameterToGalHom F hπ n a ∈
        Subgroup.map (standardLubinTateUnitParameterToGalHom F hπ n)
          (standardLubinTateUnitParameterSubgroup F n k) ↔
      a ∈ standardLubinTateUnitParameterSubgroup F n k
  constructor
  · rintro ⟨b, hb, hba⟩
    have hba' : b = a := by
      apply standardLubinTateUnitParameterToGal_injective F hπ n
      simpa only [standardLubinTateUnitParameterToGalHom_apply] using hba
    change a ∈
      (standardLubinTateUnitParameterSubgroup F n k :
        Set (standardLubinTateUnitParameter F n))
    simpa only [hba'] using hb
  · intro ha
    exact ⟨a, ha, rfl⟩

/-- On a valuation-ring unit representative, membership in the transported
Galois subgroup is exactly membership in `U_F^k`. -/
theorem
    standardLubinTateUnitParameterToGal_class_mem_galoisParameterSubgroup_iff
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hkn : k ≤ n + 1) (u : F.valuationSubringˣ) :
    standardLubinTateUnitParameterToGal F hπ n
          (standardLubinTateUnitParameterClass F n u) ∈
        standardLubinTateGaloisParameterSubgroup F hπ n k ↔
      u ∈ higherPrincipalUnitGroup F.toCompleteDVF k := by
  rw [standardLubinTateUnitParameterToGal_mem_galoisParameterSubgroup_iff,
    standardLubinTateUnitParameterClass_mem_subgroup_iff F n k hkn u]

/-- Restricting the parameter-to-Galois homomorphism gives a multiplicative
equivalence onto the transported subgroup. -/
noncomputable def
    standardLubinTateUnitParameterSubgroupEquivGaloisParameterSubgroup
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) :
    standardLubinTateUnitParameterSubgroup F n k ≃*
      standardLubinTateGaloisParameterSubgroup F hπ n k := by
  let f := standardLubinTateUnitParameterToGalHom F hπ n
  let H := standardLubinTateUnitParameterSubgroup F n k
  refine MulEquiv.ofBijective (f.subgroupMap H) ⟨?_, ?_⟩
  · intro a b hab
    have hval := congrArg Subtype.val hab
    apply Subtype.ext
    apply standardLubinTateUnitParameterToGal_injective F hπ n
    change f (a : standardLubinTateUnitParameter F n) =
      f (b : standardLubinTateUnitParameter F n) at hval
    simpa only [f, standardLubinTateUnitParameterToGalHom_apply] using hval
  · exact f.subgroupMap_surjective H

/-- The transported Galois filtration has the same cardinality as its
finite unit-parameter source. -/
theorem standardLubinTateGaloisParameterSubgroup_natCard
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    Nat.card (standardLubinTateGaloisParameterSubgroup F hπ n k) =
      Nat.card F.residueField ^ (n + 1 - k) := by
  calc
    Nat.card (standardLubinTateGaloisParameterSubgroup F hπ n k) =
        Nat.card (standardLubinTateUnitParameterSubgroup F n k) := by
      exact
        (Nat.card_congr
          (standardLubinTateUnitParameterSubgroupEquivGaloisParameterSubgroup
            F hπ n k).toEquiv).symm
    _ = Nat.card F.residueField ^ (n + 1 - k) :=
      standardLubinTateUnitParameterSubgroup_natCard
        F hπ n k hk hkn

end LubinTate

end

end
