-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0094
public import DZ436.P0088
public import DZ436.P0097
public import DZ436.P0091
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.Padic.ChangedUniformizerIntertwiner.IntertwinerConstruction
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Changed-uniformizer intertwiner construction

This module builds compatible finite-degree approximations, assembles the changed-uniformizer intertwiner, proves its functional equation, and establishes uniqueness.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open SameUniformizer

 structure PadicChangedUniformizerApproximation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) where
  series : PowerSeries (padicCompletedUnramifiedWittRing p)
  constantCoeff_eq_zero :
    PowerSeries.constantCoeff series = 0
  coeff_one_eq :
    PowerSeries.coeff 1 series =
      (padicChangedUniformizerLinearCoefficient p u :
        padicCompletedUnramifiedWittRing p)

 noncomputable def padicChangedUniformizerApproximation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    ℕ → PadicChangedUniformizerApproximation p u
  | 0 =>
      { series :=
          PowerSeries.monomial 1
            (padicChangedUniformizerLinearCoefficient p u :
              padicCompletedUnramifiedWittRing p)
        constantCoeff_eq_zero := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.coeff_monomial]
          simp
        coeff_one_eq := by simp }
  | n + 1 =>
      let A := padicChangedUniformizerApproximation p u n
      let m := n + 2
      let c :=
        padicChangedUniformizerCorrectionCoefficient
          p u A.series A.constantCoeff_eq_zero m (by omega)
      { series := A.series + PowerSeries.monomial m c
        constantCoeff_eq_zero := by
          rw [map_add, A.constantCoeff_eq_zero,
            ← PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.coeff_monomial]
          simp [m]
        coeff_one_eq := by
          rw [map_add, A.coeff_one_eq,
            PowerSeries.coeff_monomial]
          simp [m] }

private theorem padicChangedUniformizerApproximation_succ
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (n : ℕ) :
    (padicChangedUniformizerApproximation p u (n + 1)).series =
      (padicChangedUniformizerApproximation p u n).series +
        PowerSeries.monomial (n + 2)
          (padicChangedUniformizerCorrectionCoefficient p u
            (padicChangedUniformizerApproximation p u n).series
            (padicChangedUniformizerApproximation p u n).constantCoeff_eq_zero
            (n + 2) (by omega)) :=
  rfl

private theorem
    padicChangedUniformizerApproximation_coeff_succ_eq_of_lt
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (n q : ℕ) (hq : q < n + 2) :
    PowerSeries.coeff q
        (padicChangedUniformizerApproximation p u (n + 1)).series =
      PowerSeries.coeff q
        (padicChangedUniformizerApproximation p u n).series := by
  rw [padicChangedUniformizerApproximation_succ, map_add,
    PowerSeries.coeff_monomial, ite_eq_right (Nat.ne_of_lt hq)]
  exact add_zero _

private theorem padicChangedUniformizerApproximation_coeff_eq_of_le
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (q : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hq : q < a + 2) :
    PowerSeries.coeff q
        (padicChangedUniformizerApproximation p u b).series =
      PowerSeries.coeff q
        (padicChangedUniformizerApproximation p u a).series := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
      rw [padicChangedUniformizerApproximation_coeff_succ_eq_of_lt
        p u b q (by omega)]
      exact ih

private theorem
    padicChangedUniformizerApproximation_succ_defect_coeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (n : ℕ) :
    PowerSeries.coeff (n + 2)
        (padicChangedUniformizerDefect p u
          (padicChangedUniformizerApproximation p u (n + 1)).series) =
      0 := by
  rw [padicChangedUniformizerApproximation_succ]
  exact
    padicChangedUniformizerCorrectionCoefficient_kills_defect
      p u
      (padicChangedUniformizerApproximation p u n).series
      (padicChangedUniformizerApproximation p u n).constantCoeff_eq_zero
      (n + 2) (by omega)

/-- The actual semilinear changed-uniformizer series over the completed
unramified Witt ring. -/
noncomputable def padicChangedUniformizerIntertwiner
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.mk fun m =>
    PowerSeries.coeff m
      (padicChangedUniformizerApproximation p u m).series

@[simp]
theorem padicChangedUniformizerIntertwiner_coeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (m : ℕ) :
    PowerSeries.coeff m
        (padicChangedUniformizerIntertwiner p u) =
      PowerSeries.coeff m
        (padicChangedUniformizerApproximation p u m).series := by
  simp [padicChangedUniformizerIntertwiner]

theorem padicChangedUniformizerIntertwiner_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.constantCoeff
        (padicChangedUniformizerIntertwiner p u) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,
    padicChangedUniformizerIntertwiner_coeff]
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    (padicChangedUniformizerApproximation p u 0).constantCoeff_eq_zero

@[simp]
theorem padicChangedUniformizerIntertwiner_coeff_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.coeff 1
        (padicChangedUniformizerIntertwiner p u) =
      (padicChangedUniformizerLinearCoefficient p u :
        padicCompletedUnramifiedWittRing p) := by
  rw [padicChangedUniformizerIntertwiner_coeff]
  exact
    (padicChangedUniformizerApproximation p u 1).coeff_one_eq

theorem padicChangedUniformizerIntertwiner_hasSubst
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.HasSubst
      (padicChangedUniformizerIntertwiner p u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (padicChangedUniformizerIntertwiner_constantCoeff p u)

private theorem padicChangedUniformizerIntertwiner_coeff_eq_approximation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (q a : ℕ) (hq : q < a + 2) :
    PowerSeries.coeff q
        (padicChangedUniformizerIntertwiner p u) =
      PowerSeries.coeff q
        (padicChangedUniformizerApproximation p u a).series := by
  rw [padicChangedUniformizerIntertwiner_coeff]
  by_cases hqa : q ≤ a
  · exact
      (padicChangedUniformizerApproximation_coeff_eq_of_le
        p u q (a := q) (b := a) hqa (by omega)).symm
  · have haq : a + 1 = q := by omega
    subst q
    rw [padicChangedUniformizerApproximation_coeff_succ_eq_of_lt
      p u a (a + 1) (by omega)]

private theorem padicChangedUniformizerDefect_coeff_zero
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.coeff 0
        (padicChangedUniformizerDefect p u
          (padicChangedUniformizerIntertwiner p u)) = 0 := by
  let H := padicChangedUniformizerIntertwiner p u
  have hH := padicChangedUniformizerIntertwiner_constantCoeff p u
  have hM := padicCompletedMultiplicativeSeries_constantCoeff p
  have hE := padicCompletedChangedStandardSeries_constantCoeff p u
  have hΦ :
      PowerSeries.constantCoeff
          (PowerSeries.map WittVector.frobenius H) = 0 :=
    padicChangedUniformizerFrobenius_constantCoeff_eq_zero p H hH
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    padicChangedUniformizerDefect, map_sub]
  change
    MvPowerSeries.constantCoeff
        (PowerSeries.subst
          (padicCompletedMultiplicativeSeries p)
          (PowerSeries.map WittVector.frobenius H)) -
      MvPowerSeries.constantCoeff
        (PowerSeries.subst H
          (padicCompletedChangedStandardSeries p u)) = 0
  rw [PowerSeries.constantCoeff_subst_eq_zero hM
      (PowerSeries.map WittVector.frobenius H) hΦ,
    PowerSeries.constantCoeff_subst_eq_zero hH
      (padicCompletedChangedStandardSeries p u) hE,
    sub_zero]

private theorem padicChangedUniformizerDefect_coeff_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.coeff 1
        (padicChangedUniformizerDefect p u
          (padicChangedUniformizerIntertwiner p u)) = 0 := by
  let ε : padicCompletedUnramifiedWittRing p :=
    (padicChangedUniformizerLinearCoefficient p u :
      padicCompletedUnramifiedWittRing p)
  let V : (padicCompletedUnramifiedWittRing p)ˣ :=
    padicValuationUnitToCompletedUnramifiedWittUnit p u
  let H := padicChangedUniformizerIntertwiner p u
  have hH := padicChangedUniformizerIntertwiner_constantCoeff p u
  have hcoeff :=
    padicChangedUniformizerIntertwiner_coeff_one p u
  have hlinear :=
    padicChangedUniformizerLinearCoefficient_frobenius p u
  have hcongr :
      PowerSeries.coeff 1
          (padicChangedUniformizerDefect p u H) =
        PowerSeries.coeff 1
          (padicChangedUniformizerDefect p u
            (PowerSeries.monomial 1 ε)) := by
    apply padicChangedUniformizerDefect_coeff_eq_of_coeff_eq_le
      p u hH
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_monomial]
      simp
    · intro q hq
      interval_cases q
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hH,
          PowerSeries.coeff_monomial]
        simp
      · simpa [H, ε] using hcoeff
  let P : PowerSeries (padicCompletedUnramifiedWittRing p) :=
    PowerSeries.monomial 1 ε
  have hPconstant : PowerSeries.constantCoeff P = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_monomial]
    simp
  have hPsubst : PowerSeries.HasSubst P :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hPconstant
  have hΦP :
      PowerSeries.map WittVector.frobenius P =
        PowerSeries.monomial 1 (WittVector.frobenius ε) := by
    apply PowerSeries.ext
    intro q
    rw [PowerSeries.coeff_map]
    change
      WittVector.frobenius
          (PowerSeries.coeff q (PowerSeries.monomial 1 ε)) =
        PowerSeries.coeff q
          (PowerSeries.monomial 1 (WittVector.frobenius ε))
    rw [PowerSeries.coeff_monomial, PowerSeries.coeff_monomial]
    by_cases hq : q = 1
    · simp [hq]
    · simp [hq]
  have hright :
      PowerSeries.coeff 1
          (PowerSeries.subst (padicCompletedMultiplicativeSeries p)
            (PowerSeries.map WittVector.frobenius P)) =
        WittVector.frobenius ε * (p : padicCompletedUnramifiedWittRing p) := by
    rw [hΦP, padicChangedUniformizer_subst_monomial,
      PowerSeries.coeff_C_mul,
      padicCompletedMultiplicativeSeries_coeff_pow_self]
    simp
  have hleft :
      PowerSeries.coeff 1
          (PowerSeries.subst P
            (padicCompletedChangedStandardSeries p u)) =
        ((V : padicCompletedUnramifiedWittRing p) * (p : padicCompletedUnramifiedWittRing p)) * ε := by
    rw [padicCompletedChangedStandardSeries_eq,
      PowerSeries.subst_add hPsubst,
      PowerSeries.subst_mul hPsubst,
      PowerSeries.subst_C,
      PowerSeries.subst_X hPsubst,
      PowerSeries.subst_pow hPsubst,
      PowerSeries.subst_X hPsubst,
      map_add]
    change
      PowerSeries.coeff 1
          (PowerSeries.C
              ((V : padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p)) * P) +
        PowerSeries.coeff 1 (P ^ p) =
      (V : padicCompletedUnramifiedWittRing p) * (p : padicCompletedUnramifiedWittRing p) * ε
    rw [PowerSeries.coeff_C_mul]
    have hpOne : 1 ≠ p := (Fact.out : p.Prime).one_lt.ne
    have hpOneMul : 1 ≠ p * 1 := by
      simpa only [mul_one] using hpOne
    rw [show P = PowerSeries.monomial 1 ε from rfl,
      PowerSeries.coeff_monomial, ite_eq_left rfl,
      PowerSeries.monomial_pow, PowerSeries.coeff_monomial,
      ite_eq_right hpOneMul]
    ring
  rw [hcongr, padicChangedUniformizerDefect, map_sub,
    hright, hleft]
  change WittVector.frobenius ε * (p : padicCompletedUnramifiedWittRing p) -
      ((V : padicCompletedUnramifiedWittRing p) * (p : padicCompletedUnramifiedWittRing p)) * ε = 0
  change WittVector.frobenius ε = ε * (V : padicCompletedUnramifiedWittRing p) at hlinear
  rw [hlinear]
  ring

private theorem padicChangedUniformizerDefect_coeff_succ_succ
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (n : ℕ) :
    PowerSeries.coeff (n + 2)
        (padicChangedUniformizerDefect p u
          (padicChangedUniformizerIntertwiner p u)) = 0 := by
  let H := padicChangedUniformizerIntertwiner p u
  let A := padicChangedUniformizerApproximation p u (n + 1)
  calc
    PowerSeries.coeff (n + 2)
        (padicChangedUniformizerDefect p u H) =
        PowerSeries.coeff (n + 2)
          (padicChangedUniformizerDefect p u A.series) := by
      apply padicChangedUniformizerDefect_coeff_eq_of_coeff_eq_le
        p u
        (padicChangedUniformizerIntertwiner_constantCoeff p u)
        A.constantCoeff_eq_zero
      intro q hq
      exact
        padicChangedUniformizerIntertwiner_coeff_eq_approximation
          p u q (n + 1) (by omega)
    _ = 0 :=
      padicChangedUniformizerApproximation_succ_defect_coeff p u n

/-- The completed changed standard series after the actual intertwiner is
the Frobenius transform of the intertwiner after the multiplicative
series. This is the first changed-uniformizer identity. -/
theorem padicChangedUniformizerIntertwiner_functionalEquation
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.subst
        (padicChangedUniformizerIntertwiner p u)
        (PowerSeries.map
          (padicValuationSubringToCompletedUnramifiedWittRing p)
          (standardLubinTateSeries
            (standardLubinTateChangedUniformizer_isUniformizer
              (padicMultiplicativeLubinTateSeries_isUniformizer p) u)).toPowerSeries) =
      PowerSeries.subst
        (PowerSeries.map
          (padicValuationSubringToCompletedUnramifiedWittRing p)
          (padicMultiplicativeLubinTateSeries p).toPowerSeries)
        (PowerSeries.map WittVector.frobenius
          (padicChangedUniformizerIntertwiner p u)) := by
  change
    PowerSeries.subst
        (padicChangedUniformizerIntertwiner p u)
        (padicCompletedChangedStandardSeries p u) =
      PowerSeries.subst
        (padicCompletedMultiplicativeSeries p)
        (PowerSeries.map WittVector.frobenius
          (padicChangedUniformizerIntertwiner p u))
  rw [← sub_eq_zero]
  apply PowerSeries.ext
  intro m
  rw [map_sub, map_zero]
  have hrewrite :
      PowerSeries.coeff m
            (PowerSeries.subst
              (padicChangedUniformizerIntertwiner p u)
              (padicCompletedChangedStandardSeries p u)) -
          PowerSeries.coeff m
            (PowerSeries.subst
              (padicCompletedMultiplicativeSeries p)
              (PowerSeries.map WittVector.frobenius
                (padicChangedUniformizerIntertwiner p u))) =
        -PowerSeries.coeff m
          (padicChangedUniformizerDefect p u
            (padicChangedUniformizerIntertwiner p u)) := by
    unfold padicChangedUniformizerDefect
    rw [map_sub]
    ring
  rw [hrewrite]
  cases m with
  | zero =>
      rw [padicChangedUniformizerDefect_coeff_zero, neg_zero]
  | succ m =>
      cases m with
      | zero =>
          rw [padicChangedUniformizerDefect_coeff_one, neg_zero]
      | succ n =>
          rw [show n + 1 + 1 = n + 2 by omega,
            padicChangedUniformizerDefect_coeff_succ_succ, neg_zero]

/-- A zero-constant-coefficient solution of the changed-uniformizer
functional equation is determined by its linear coefficient. -/
theorem padicChangedUniformizerIntertwiner_unique
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    {H H' : PowerSeries (padicCompletedUnramifiedWittRing p)}
    (hHconstant : PowerSeries.constantCoeff H = 0)
    (hH'constant : PowerSeries.constantCoeff H' = 0)
    (hlinear :
      PowerSeries.coeff 1 H = PowerSeries.coeff 1 H')
    (hH :
      PowerSeries.subst H
          (padicCompletedChangedStandardSeries p u) =
        PowerSeries.subst
          (padicCompletedMultiplicativeSeries p)
          (PowerSeries.map WittVector.frobenius H))
    (hH' :
      PowerSeries.subst H'
          (padicCompletedChangedStandardSeries p u) =
        PowerSeries.subst
          (padicCompletedMultiplicativeSeries p)
          (PowerSeries.map WittVector.frobenius H')) :
    H = H' := by
  have hHdefect :
      padicChangedUniformizerDefect p u H = 0 := by
    rw [padicChangedUniformizerDefect, hH, sub_self]
  have hH'defect :
      padicChangedUniformizerDefect p u H' = 0 := by
    rw [padicChangedUniformizerDefect, hH', sub_self]
  apply PowerSeries.ext
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      by_cases hm0 : m = 0
      · subst m
        simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          hHconstant, hH'constant]
      by_cases hm1 : m = 1
      · subst m
        exact hlinear
      have hm : 2 ≤ m := by omega
      let c : padicCompletedUnramifiedWittRing p :=
        PowerSeries.coeff m H - PowerSeries.coeff m H'
      let A : PowerSeries (padicCompletedUnramifiedWittRing p) :=
        H' + PowerSeries.monomial m c
      have hAconstant : PowerSeries.constantCoeff A = 0 := by
        change PowerSeries.constantCoeff H' +
            PowerSeries.constantCoeff (PowerSeries.monomial m c) = 0
        rw [hH'constant,
          ← PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.coeff_monomial, ite_eq_right (Ne.symm hm0),
          zero_add]
      have hcoeff :
          ∀ q : ℕ, q ≤ m →
            PowerSeries.coeff q H = PowerSeries.coeff q A := by
        intro q hqm
        by_cases hq : q = m
        · subst q
          change PowerSeries.coeff m H =
            PowerSeries.coeff m H' +
              PowerSeries.coeff m (PowerSeries.monomial m c)
          rw [PowerSeries.coeff_monomial, ite_eq_left rfl]
          dsimp only [c]
          ring
        · have hqLt : q < m := lt_of_le_of_ne hqm hq
          change PowerSeries.coeff q H =
            PowerSeries.coeff q H' +
              PowerSeries.coeff q (PowerSeries.monomial m c)
          rw [PowerSeries.coeff_monomial, ite_eq_right hq]
          simp only [add_zero]
          exact ih q hqLt
      have hdefectA :
          PowerSeries.coeff m
              (padicChangedUniformizerDefect p u A) =
            0 := by
        calc
          PowerSeries.coeff m
              (padicChangedUniformizerDefect p u A) =
              PowerSeries.coeff m
                (padicChangedUniformizerDefect p u H) := by
            symm
            exact
              padicChangedUniformizerDefect_coeff_eq_of_coeff_eq_le
                p u hHconstant hAconstant m hcoeff
          _ = 0 := by rw [hHdefect, map_zero]
      have hcHomogeneous :
          (p : padicCompletedUnramifiedWittRing p) ^ m *
                WittVector.frobenius c -
              ((padicValuationUnitToCompletedUnramifiedWittUnit p u) :
                  padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) * c =
            0 := by
        have hformula :=
          padicChangedUniformizerDefect_coeff_add_monomial
            p u H' hH'constant m hm c
        change
          PowerSeries.coeff m
              (padicChangedUniformizerDefect p u A) =
            PowerSeries.coeff m
                (padicChangedUniformizerDefect p u H') +
              (p : padicCompletedUnramifiedWittRing p) ^ m *
                WittVector.frobenius c -
              ((padicValuationUnitToCompletedUnramifiedWittUnit p u) :
                  padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) * c at hformula
        rw [hdefectA, hH'defect, map_zero,
          zero_add] at hformula
        exact hformula.symm
      let V : (padicCompletedUnramifiedWittRing p)ˣ :=
        padicValuationUnitToCompletedUnramifiedWittUnit p u
      have hpne : (p : padicCompletedUnramifiedWittRing p) ≠ 0 :=
        WittVector.p_nonzero p (AlgebraicClosure (ZMod p))
      have hpow :
          (p : padicCompletedUnramifiedWittRing p) ^ m =
            (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
              (p : padicCompletedUnramifiedWittRing p) := by
        calc
          (p : padicCompletedUnramifiedWittRing p) ^ m =
              (p : padicCompletedUnramifiedWittRing p) ^ ((m - 1) + 1) := by
            congr 1
            omega
          _ = (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
              (p : padicCompletedUnramifiedWittRing p) := by
            rw [pow_succ]
      have hpCancel :
          (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius c =
            (V : padicCompletedUnramifiedWittRing p) * c := by
        apply mul_left_cancel₀ hpne
        have heq := sub_eq_zero.mp hcHomogeneous
        change
          (p : padicCompletedUnramifiedWittRing p) *
              ((p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius c) =
            (p : padicCompletedUnramifiedWittRing p) *
              ((V : padicCompletedUnramifiedWittRing p) * c)
        calc
          (p : padicCompletedUnramifiedWittRing p) *
                ((p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                  WittVector.frobenius c) =
              (p : padicCompletedUnramifiedWittRing p) ^ m *
                WittVector.frobenius c := by
            rw [hpow]
            ring
          _ =
              (V : padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) * c :=
            heq
          _ =
              (p : padicCompletedUnramifiedWittRing p) *
                ((V : padicCompletedUnramifiedWittRing p) * c) := by
            ring
      have hcFixed :
          c =
            ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                padicCompletedUnramifiedWittRing p) *
              (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
              WittVector.frobenius c := by
        calc
          c =
              ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                  padicCompletedUnramifiedWittRing p) *
                ((V : padicCompletedUnramifiedWittRing p) * c) := by
            simp
          _ =
              ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                  padicCompletedUnramifiedWittRing p) *
                ((p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                  WittVector.frobenius c) := by
            rw [← hpCancel]
          _ =
              ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                  padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius c := by
            ring
      have hunique :=
        existsUnique_padicChangedUniformizerCoefficient p u m hm 0
      have hcSolution :
          c =
            0 +
              ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                  padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius c := by
        simpa only [zero_add] using hcFixed
      have hzeroSolution :
          (0 : padicCompletedUnramifiedWittRing p) =
            0 +
              ((V⁻¹ : (padicCompletedUnramifiedWittRing p)ˣ) :
                  padicCompletedUnramifiedWittRing p) *
                (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
                WittVector.frobenius 0 := by
        simp
      have hcZero : c = 0 :=
        hunique.unique hcSolution hzeroSolution
      exact sub_eq_zero.mp (by simpa only [c] using hcZero)

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.ChangedUniformizerIntertwiner.ScalarEndomorphisms
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Completed scalar endomorphisms

This module constructs the completed multiplicative and changed-standard scalar endomorphisms and proves their linear terms, composition laws, Frobenius invariance, and substitution commutation.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open SameUniformizer

/-- The multiplicative Lubin--Tate scalar endomorphism with coefficient
`a`, after extending coefficients to the completed unramified Witt ring. -/
noncomputable def padicCompletedMultiplicativeScalarEndomorphism
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.map
    (padicValuationSubringToCompletedUnramifiedWittRing p)
    (recursiveIntertwiner
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a))

private theorem padicMultiplicativeScalarEndomorphism_mul
    (p : ℕ) [Fact p.Prime]
    (a b : (padicLocalField p).valuationSubring) :
    recursiveIntertwiner
        (padicMultiplicativeLubinTateSeries_isUniformizer p)
        (padicMultiplicativeLubinTateSeries p)
        (padicMultiplicativeLubinTateSeries p)
        (fun _ : Unit => a * b) =
      PowerSeries.subst
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => b))
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => a)) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let E := padicMultiplicativeLubinTateSeries p
  let A :=
    recursiveIntertwiner hπ E E (fun _ : Unit => a)
  let B :=
    recursiveIntertwiner hπ E E (fun _ : Unit => b)
  have hAlinear :=
    recursiveIntertwiner_hasLinearTerm hπ E E
      (fun _ : Unit => a)
  have hBlinear :=
    recursiveIntertwiner_hasLinearTerm hπ E E
      (fun _ : Unit => b)
  have hcomp :=
    hAlinear.subst
      (G := fun _ : Unit => B)
      (M := fun _ : Unit => fun _ : Unit => b)
      (fun _ => hBlinear)
  have hcomp' :
      HasLinearTerm (PowerSeries.subst B A)
        (fun _ : Unit => a * b) := by
    simpa only [A, B, PowerSeries.subst_def, Finset.univ_unique,
      Finset.sum_singleton] using hcomp
  have hIntertwines :=
    (recursiveIntertwiner_intertwines hπ E E
      (fun _ : Unit => a)).powerSeries_subst
        hAlinear.hasSubst
        (recursiveIntertwiner_intertwines hπ E E
          (fun _ : Unit => b))
        hBlinear.hasSubst
  exact
    eq_of_hasLinearTerm_of_intertwines hπ E E
      (fun _ : Unit => a * b)
      (recursiveIntertwiner_hasLinearTerm hπ E E
        (fun _ : Unit => a * b))
      (recursiveIntertwiner_intertwines hπ E E
        (fun _ : Unit => a * b))
      hcomp' hIntertwines

/-- The standard scalar endomorphism for the changed uniformizer `u p`,
after extending coefficients to the completed unramified Witt ring. -/
noncomputable def padicCompletedChangedStandardScalarEndomorphism
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.map
    (padicValuationSubringToCompletedUnramifiedWittRing p)
    (standardLubinTateEndomorphism
      (standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
      a)

/-- A one-variable power series with zero constant coefficient and prescribed
coefficient of `X` has the corresponding `HasLinearTerm` predicate. -/
theorem powerSeries_hasLinearTerm_of_constantCoeff_coeff_one
    {R : Type*} [CommRing R]
    (H : PowerSeries R) (a : R)
    (hconstant : PowerSeries.constantCoeff H = 0)
    (hone : PowerSeries.coeff 1 H = a) :
    SameUniformizer.HasLinearTerm H (fun _ : Unit => a) := by
  rw [SameUniformizer.HasLinearTerm]
  apply MvPowerSeries.nat_le_order
  intro d hd
  have hdegree : d.degree = d () :=
    by simp [Finsupp.degree_eq_sum]
  have hd' : d () < 2 := by
    simpa only [hdegree] using hd
  by_cases hd0 : d () = 0
  · have hdeq : d = 0 := by
      apply Finsupp.ext
      intro i
      cases i
      simp [hd0]
    subst d
    simp only [map_sub,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.constantCoeff_eq, hconstant,
      SameUniformizer.constantCoeff_linearForm,
      sub_self]
  · have hd1 : d () = 1 := by omega
    have hdeq : d = Finsupp.single () 1 := by
      apply Finsupp.ext
      intro i
      cases i
      simp [hd1]
    subst d
    change
      PowerSeries.coeff 1 H -
          MvPowerSeries.coeff (Finsupp.single () 1)
            (SameUniformizer.linearForm (fun _ : Unit => a)) =
        0
    rw [hone]
    classical
    simp [SameUniformizer.linearForm]

theorem
    padicCompletedMultiplicativeScalarEndomorphism_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.constantCoeff
        (padicCompletedMultiplicativeScalarEndomorphism p a) = 0 := by
  have hconstant :=
    (recursiveIntertwiner_hasLinearTerm
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a)).constantCoeff_eq_zero
  change
    padicValuationSubringToCompletedUnramifiedWittRing p
        (PowerSeries.constantCoeff
          (recursiveIntertwiner
            (padicMultiplicativeLubinTateSeries_isUniformizer p)
            (padicMultiplicativeLubinTateSeries p)
            (padicMultiplicativeLubinTateSeries p)
            (fun _ : Unit => a))) = 0
  rw [PowerSeries.constantCoeff_eq, hconstant, map_zero]

@[simp]
theorem padicCompletedMultiplicativeScalarEndomorphism_coeff_one
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.coeff 1
        (padicCompletedMultiplicativeScalarEndomorphism p a) =
      padicValuationSubringToCompletedUnramifiedWittRing p a := by
  rw [padicCompletedMultiplicativeScalarEndomorphism,
    PowerSeries.coeff_map]
  congr 1
  exact
    (recursiveIntertwiner_hasLinearTerm
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a)).coeff_single ()

theorem
    padicCompletedChangedStandardScalarEndomorphism_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.constantCoeff
        (padicCompletedChangedStandardScalarEndomorphism p u a) = 0 := by
  have hconstant :=
    (standardLubinTateEndomorphism_hasLinearTerm
      (standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
      a).constantCoeff_eq_zero
  change
    padicValuationSubringToCompletedUnramifiedWittRing p
        (PowerSeries.constantCoeff
          (standardLubinTateEndomorphism
            (standardLubinTateChangedUniformizer_isUniformizer
              (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
            a)) = 0
  rw [PowerSeries.constantCoeff_eq, hconstant, map_zero]

@[simp]
theorem
    padicCompletedChangedStandardScalarEndomorphism_coeff_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.coeff 1
        (padicCompletedChangedStandardScalarEndomorphism p u a) =
      padicValuationSubringToCompletedUnramifiedWittRing p a := by
  rw [padicCompletedChangedStandardScalarEndomorphism,
    PowerSeries.coeff_map,
    standardLubinTateEndomorphism_coeff_one]

private theorem padicMultiplicativeScalarEndomorphism_commutes
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => a))
        (padicMultiplicativeLubinTateSeries p).toPowerSeries =
      PowerSeries.subst
        (padicMultiplicativeLubinTateSeries p).toPowerSeries
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => a)) := by
  have h :=
    recursiveIntertwiner_intertwines
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a)
  calc
    _ =
        MvPowerSeries.subst
          (fun i : Unit =>
            inVariable (padicMultiplicativeLubinTateSeries p) i)
          (recursiveIntertwiner
            (padicMultiplicativeLubinTateSeries_isUniformizer p)
            (padicMultiplicativeLubinTateSeries p)
            (padicMultiplicativeLubinTateSeries p)
            (fun _ : Unit => a)) :=
      h
    _ = _ := by
      rw [PowerSeries.subst_def]
      congr 1
      funext i
      cases i
      exact
        PowerSeries.X_subst
          (padicMultiplicativeLubinTateSeries p).toPowerSeries

private theorem padicChangedStandardScalarEndomorphism_commutes
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (standardLubinTateEndomorphism
          (standardLubinTateChangedUniformizer_isUniformizer
            (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
          a)
        (standardLubinTateSeries
          (standardLubinTateChangedUniformizer_isUniformizer
            (padicMultiplicativeLubinTateSeries_isUniformizer p) u)).toPowerSeries =
      PowerSeries.subst
        (standardLubinTateSeries
          (standardLubinTateChangedUniformizer_isUniformizer
            (padicMultiplicativeLubinTateSeries_isUniformizer p) u)).toPowerSeries
        (standardLubinTateEndomorphism
          (standardLubinTateChangedUniformizer_isUniformizer
            (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
          a) := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  have h :=
    standardLubinTateEndomorphism_intertwines hπ a
  calc
    _ =
        MvPowerSeries.subst
          (fun i : Unit => inVariable (standardLubinTateSeries hπ) i)
          (standardLubinTateEndomorphism hπ a) :=
      h
    _ = _ := by
      rw [PowerSeries.subst_def]
      congr 1
      funext i
      cases i
      exact PowerSeries.X_subst (standardLubinTateSeries hπ).toPowerSeries

/-- A completed multiplicative scalar endomorphism commutes with the
completed multiplicative Lubin--Tate series under substitution. -/
theorem padicCompletedMultiplicativeScalarEndomorphism_commutes
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (padicCompletedMultiplicativeScalarEndomorphism p a)
        (padicCompletedMultiplicativeSeries p) =
      PowerSeries.subst
        (padicCompletedMultiplicativeSeries p)
        (padicCompletedMultiplicativeScalarEndomorphism p a) := by
  have hscalar :
      PowerSeries.HasSubst
        (recursiveIntertwiner
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          (padicMultiplicativeLubinTateSeries p)
          (padicMultiplicativeLubinTateSeries p)
          (fun _ : Unit => a)) :=
    (recursiveIntertwiner_hasLinearTerm
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a)).hasSubst
  have hseries :
      PowerSeries.HasSubst
        (padicMultiplicativeLubinTateSeries p).toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (padicMultiplicativeLubinTateSeries p).constantCoeff_eq_zero
  have h :=
    congrArg
      (PowerSeries.map
        (padicValuationSubringToCompletedUnramifiedWittRing p))
      (padicMultiplicativeScalarEndomorphism_commutes p a)
  change MvPowerSeries.map _ _ = MvPowerSeries.map _ _ at h
  rw [PowerSeries.map_subst hscalar,
    PowerSeries.map_subst hseries] at h
  change
    PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) =
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) at h
  simpa only [padicCompletedMultiplicativeScalarEndomorphism,
    padicCompletedMultiplicativeSeries] using h

/-- A completed changed-standard scalar endomorphism commutes with the
completed changed-standard series under substitution. -/
theorem padicCompletedChangedStandardScalarEndomorphism_commutes
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (padicCompletedChangedStandardScalarEndomorphism p u a)
        (padicCompletedChangedStandardSeries p u) =
      PowerSeries.subst
        (padicCompletedChangedStandardSeries p u)
        (padicCompletedChangedStandardScalarEndomorphism p u a) := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  have hscalar :
      PowerSeries.HasSubst
        (standardLubinTateEndomorphism hπ a) :=
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).hasSubst
  have hseries :
      PowerSeries.HasSubst
        (standardLubinTateSeries hπ).toPowerSeries :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (standardLubinTateSeries hπ).constantCoeff_eq_zero
  have h :=
    congrArg
      (PowerSeries.map
        (padicValuationSubringToCompletedUnramifiedWittRing p))
      (padicChangedStandardScalarEndomorphism_commutes p u a)
  change MvPowerSeries.map _ _ = MvPowerSeries.map _ _ at h
  rw [PowerSeries.map_subst hscalar,
    PowerSeries.map_subst hseries] at h
  change
    PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) =
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) at h
  simpa only [padicCompletedChangedStandardScalarEndomorphism,
    padicCompletedChangedStandardSeries] using h

/-- Completed multiplicative scalar endomorphisms are fixed by coefficientwise
Witt-vector Frobenius. -/
theorem padicCompletedMultiplicativeScalarEndomorphism_frobenius
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.map WittVector.frobenius
        (padicCompletedMultiplicativeScalarEndomorphism p a) =
      padicCompletedMultiplicativeScalarEndomorphism p a := by
  apply PowerSeries.ext
  intro n
  simp [padicCompletedMultiplicativeScalarEndomorphism,
    PowerSeries.coeff_map,
    padicValuationSubringToCompletedUnramifiedWittRing_frobenius]

/-- Completed changed-standard scalar endomorphisms are fixed by
coefficientwise Witt-vector Frobenius. -/
theorem padicCompletedChangedStandardScalarEndomorphism_frobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.map WittVector.frobenius
        (padicCompletedChangedStandardScalarEndomorphism p u a) =
      padicCompletedChangedStandardScalarEndomorphism p u a := by
  apply PowerSeries.ext
  intro n
  simp [padicCompletedChangedStandardScalarEndomorphism,
    PowerSeries.coeff_map,
    padicValuationSubringToCompletedUnramifiedWittRing_frobenius]

/-- The completed multiplicative series is fixed by coefficientwise
Witt-vector Frobenius. -/
theorem padicCompletedMultiplicativeSeries_frobenius
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.map WittVector.frobenius
        (padicCompletedMultiplicativeSeries p) =
      padicCompletedMultiplicativeSeries p := by
  apply PowerSeries.ext
  intro n
  simp [padicCompletedMultiplicativeSeries]

/-- The completed changed-standard series is fixed by coefficientwise
Witt-vector Frobenius. -/
theorem padicCompletedChangedStandardSeries_frobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.map WittVector.frobenius
        (padicCompletedChangedStandardSeries p u) =
      padicCompletedChangedStandardSeries p u := by
  apply PowerSeries.ext
  intro n
  simp [padicCompletedChangedStandardSeries,
    PowerSeries.coeff_map,
    padicValuationSubringToCompletedUnramifiedWittRing_frobenius]

theorem
    padicCompletedMultiplicativeScalarEndomorphism_hasLinearTerm
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    HasLinearTerm
        (padicCompletedMultiplicativeScalarEndomorphism p a)
        (fun _ : Unit =>
          padicValuationSubringToCompletedUnramifiedWittRing p a) :=
  powerSeries_hasLinearTerm_of_constantCoeff_coeff_one
    (padicCompletedMultiplicativeScalarEndomorphism p a)
    (padicValuationSubringToCompletedUnramifiedWittRing p a)
    (padicCompletedMultiplicativeScalarEndomorphism_constantCoeff p a)
    (padicCompletedMultiplicativeScalarEndomorphism_coeff_one p a)

/-- Every completed multiplicative scalar endomorphism admits formal
substitution. -/
theorem padicCompletedMultiplicativeScalarEndomorphism_hasSubst
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.HasSubst
      (padicCompletedMultiplicativeScalarEndomorphism p a) :=
  (padicCompletedMultiplicativeScalarEndomorphism_hasLinearTerm p a).hasSubst

/-- Multiplication of p-adic scalars is composition of their completed
multiplicative Lubin--Tate endomorphisms. -/
theorem padicCompletedMultiplicativeScalarEndomorphism_mul
    (p : ℕ) [Fact p.Prime]
    (a b : (padicLocalField p).valuationSubring) :
    padicCompletedMultiplicativeScalarEndomorphism p (a * b) =
      PowerSeries.subst
        (padicCompletedMultiplicativeScalarEndomorphism p b)
        (padicCompletedMultiplicativeScalarEndomorphism p a) := by
  have h :=
    congrArg
      (PowerSeries.map
        (padicValuationSubringToCompletedUnramifiedWittRing p))
      (padicMultiplicativeScalarEndomorphism_mul p a b)
  change MvPowerSeries.map _ _ = MvPowerSeries.map _ _ at h
  rw [PowerSeries.map_subst
    (recursiveIntertwiner_hasLinearTerm
      (padicMultiplicativeLubinTateSeries_isUniformizer p)
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => b)).hasSubst] at h
  change
    PowerSeries.map _ _ =
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) at h
  simpa only [padicCompletedMultiplicativeScalarEndomorphism] using h

theorem
    padicCompletedChangedStandardScalarEndomorphism_hasLinearTerm
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    HasLinearTerm
        (padicCompletedChangedStandardScalarEndomorphism p u a)
        (fun _ : Unit =>
          padicValuationSubringToCompletedUnramifiedWittRing p a) :=
  powerSeries_hasLinearTerm_of_constantCoeff_coeff_one
    (padicCompletedChangedStandardScalarEndomorphism p u a)
    (padicValuationSubringToCompletedUnramifiedWittRing p a)
    (padicCompletedChangedStandardScalarEndomorphism_constantCoeff p u a)
    (padicCompletedChangedStandardScalarEndomorphism_coeff_one p u a)

/-- Every completed changed-standard scalar endomorphism admits formal
substitution. -/
theorem padicCompletedChangedStandardScalarEndomorphism_hasSubst
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.HasSubst
      (padicCompletedChangedStandardScalarEndomorphism p u a) :=
  (padicCompletedChangedStandardScalarEndomorphism_hasLinearTerm
    p u a).hasSubst

/-- The changed uniformizer itself acts by the defining completed changed
standard Lubin--Tate series. -/
theorem padicCompletedChangedStandardScalarEndomorphism_uniformizer
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedChangedStandardScalarEndomorphism p u
        (standardLubinTateChangedUniformizer
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) u) =
      padicCompletedChangedStandardSeries p u := by
  rw [padicCompletedChangedStandardScalarEndomorphism,
    padicCompletedChangedStandardSeries,
    SameUniformizer.standardLubinTateEndomorphism_uniformizer]

/-- Multiplication of changed-standard scalars is composition after
completed coefficient extension. -/
theorem padicCompletedChangedStandardScalarEndomorphism_mul
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a b : (padicLocalField p).valuationSubring) :
    padicCompletedChangedStandardScalarEndomorphism p u (a * b) =
      PowerSeries.subst
        (padicCompletedChangedStandardScalarEndomorphism p u b)
        (padicCompletedChangedStandardScalarEndomorphism p u a) := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  have h :=
    congrArg
      (PowerSeries.map
        (padicValuationSubringToCompletedUnramifiedWittRing p))
      (standardLubinTateEndomorphism_mul hπ a b)
  change MvPowerSeries.map _ _ = MvPowerSeries.map _ _ at h
  rw [PowerSeries.map_subst
    (standardLubinTateEndomorphism_hasLinearTerm hπ b).hasSubst] at h
  change
    PowerSeries.map _ _ =
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) at h
  simpa only [padicCompletedChangedStandardScalarEndomorphism] using h

/-- The scalar `1` acts by the identity changed-standard series. -/
@[simp]
theorem padicCompletedChangedStandardScalarEndomorphism_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedChangedStandardScalarEndomorphism p u 1 =
      PowerSeries.X := by
  rw [padicCompletedChangedStandardScalarEndomorphism,
    standardLubinTateEndomorphism_one, PowerSeries.map_X]

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.ChangedUniformizerIntertwiner.ScalarCompatibility
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Changed-uniformizer scalar compatibility

This module proves that the changed-uniformizer intertwiner commutes with every scalar endomorphism and identifies its coefficientwise Frobenius twist.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open SameUniformizer

/-- The semilinear changed-uniformizer comparison intertwines every scalar
endomorphism.  This is the formal-series compatibility used in the
cyclotomic action formula for the Lubin--Tate character. -/
theorem padicChangedUniformizerIntertwiner_endomorphism
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (padicCompletedMultiplicativeScalarEndomorphism p a)
        (padicChangedUniformizerIntertwiner p u) =
      PowerSeries.subst
        (padicChangedUniformizerIntertwiner p u)
        (padicCompletedChangedStandardScalarEndomorphism p u a) := by
  let H := padicChangedUniformizerIntertwiner p u
  let M := padicCompletedMultiplicativeScalarEndomorphism p a
  let S := padicCompletedChangedStandardScalarEndomorphism p u a
  let E := padicCompletedMultiplicativeSeries p
  let Ebar := padicCompletedChangedStandardSeries p u
  let Phi := PowerSeries.map WittVector.frobenius H
  let epsilon : padicCompletedUnramifiedWittRing p :=
    (padicChangedUniformizerLinearCoefficient p u :
      padicCompletedUnramifiedWittRing p)
  let alpha : padicCompletedUnramifiedWittRing p :=
    padicValuationSubringToCompletedUnramifiedWittRing p a
  let A := PowerSeries.subst M H
  let B := PowerSeries.subst H S
  have hHconstant : PowerSeries.constantCoeff H = 0 := by
    simpa only [H] using
      padicChangedUniformizerIntertwiner_constantCoeff p u
  have hHlinear :
      HasLinearTerm H (fun _ : Unit => epsilon) := by
    apply powerSeries_hasLinearTerm_of_constantCoeff_coeff_one
      H epsilon hHconstant
    simpa only [H, epsilon] using
      padicChangedUniformizerIntertwiner_coeff_one p u
  have hMlinear :
      HasLinearTerm M (fun _ : Unit => alpha) := by
    simpa only [M, alpha] using
      padicCompletedMultiplicativeScalarEndomorphism_hasLinearTerm p a
  have hSlinear :
      HasLinearTerm S (fun _ : Unit => alpha) := by
    simpa only [S, alpha] using
      padicCompletedChangedStandardScalarEndomorphism_hasLinearTerm p u a
  have hHsubst : PowerSeries.HasSubst H :=
    hHlinear.hasSubst
  have hMsubst : PowerSeries.HasSubst M :=
    hMlinear.hasSubst
  have hSsubst : PowerSeries.HasSubst S :=
    hSlinear.hasSubst
  have hEsubst : PowerSeries.HasSubst E :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      simpa only [E] using
        padicCompletedMultiplicativeSeries_constantCoeff p)
  have hEbarSubst : PowerSeries.HasSubst Ebar :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      simpa only [Ebar] using
        padicCompletedChangedStandardSeries_constantCoeff p u)
  have hPhiSubst : PowerSeries.HasSubst Phi :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      simpa only [Phi] using
        padicChangedUniformizerFrobenius_constantCoeff_eq_zero
          p H hHconstant)
  have hHfunctional :
      PowerSeries.subst H Ebar =
        PowerSeries.subst E Phi := by
    simpa only [H, Ebar, E, Phi,
      padicCompletedChangedStandardSeries,
      padicCompletedMultiplicativeSeries] using
      padicChangedUniformizerIntertwiner_functionalEquation p u
  have hMcommutes :
      PowerSeries.subst M E =
        PowerSeries.subst E M := by
    simpa only [M, E] using
      padicCompletedMultiplicativeScalarEndomorphism_commutes p a
  have hScommutes :
      PowerSeries.subst S Ebar =
        PowerSeries.subst Ebar S := by
    simpa only [S, Ebar] using
      padicCompletedChangedStandardScalarEndomorphism_commutes p u a
  have hmapA :
      PowerSeries.map WittVector.frobenius A =
        PowerSeries.subst M Phi := by
    simp only [A, Phi]
    change MvPowerSeries.map _ _ = _
    rw [PowerSeries.map_subst hMsubst]
    change
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) = _
    rw [padicCompletedMultiplicativeScalarEndomorphism_frobenius]
  have hmapB :
      PowerSeries.map WittVector.frobenius B =
        PowerSeries.subst Phi S := by
    simp only [B, Phi]
    change MvPowerSeries.map _ _ = _
    rw [PowerSeries.map_subst hHsubst]
    change
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) = _
    rw [padicCompletedChangedStandardScalarEndomorphism_frobenius]
  have hAfunctional :
      PowerSeries.subst A Ebar =
        PowerSeries.subst E
          (PowerSeries.map WittVector.frobenius A) := by
    calc
      PowerSeries.subst A Ebar =
          PowerSeries.subst M
            (PowerSeries.subst H Ebar) := by
        simpa only [A] using
          (PowerSeries.subst_comp_subst_apply
            hHsubst hMsubst Ebar).symm
      _ = PowerSeries.subst M
            (PowerSeries.subst E Phi) := by
        rw [hHfunctional]
      _ = PowerSeries.subst
            (PowerSeries.subst M E) Phi :=
        PowerSeries.subst_comp_subst_apply
          hEsubst hMsubst Phi
      _ = PowerSeries.subst
            (PowerSeries.subst E M) Phi := by
        rw [hMcommutes]
      _ = PowerSeries.subst E
            (PowerSeries.subst M Phi) :=
        (PowerSeries.subst_comp_subst_apply
          hMsubst hEsubst Phi).symm
      _ = PowerSeries.subst E
            (PowerSeries.map WittVector.frobenius A) := by
        rw [hmapA]
  have hBfunctional :
      PowerSeries.subst B Ebar =
        PowerSeries.subst E
          (PowerSeries.map WittVector.frobenius B) := by
    calc
      PowerSeries.subst B Ebar =
          PowerSeries.subst H
            (PowerSeries.subst S Ebar) := by
        simpa only [B] using
          (PowerSeries.subst_comp_subst_apply
            hSsubst hHsubst Ebar).symm
      _ = PowerSeries.subst H
            (PowerSeries.subst Ebar S) := by
        rw [hScommutes]
      _ = PowerSeries.subst
            (PowerSeries.subst H Ebar) S :=
        PowerSeries.subst_comp_subst_apply
          hEbarSubst hHsubst S
      _ = PowerSeries.subst
            (PowerSeries.subst E Phi) S := by
        rw [hHfunctional]
      _ = PowerSeries.subst E
            (PowerSeries.subst Phi S) :=
        (PowerSeries.subst_comp_subst_apply
          hPhiSubst hEsubst S).symm
      _ = PowerSeries.subst E
            (PowerSeries.map WittVector.frobenius B) := by
        rw [hmapB]
  have hAlinearRaw :=
    hHlinear.subst
      (G := fun _ : Unit => M)
      (M := fun _ : Unit => fun _ : Unit => alpha)
      (fun _ => hMlinear)
  have hAlinear :
      HasLinearTerm A
        (fun _ : Unit => epsilon * alpha) := by
    simpa [A, PowerSeries.subst_def] using hAlinearRaw
  have hBlinearRaw :=
    hSlinear.subst
      (G := fun _ : Unit => H)
      (M := fun _ : Unit => fun _ : Unit => epsilon)
      (fun _ => hHlinear)
  have hBlinear :
      HasLinearTerm B
        (fun _ : Unit => alpha * epsilon) := by
    simpa [B, PowerSeries.subst_def] using hBlinearRaw
  have hlinear :
      PowerSeries.coeff 1 A =
        PowerSeries.coeff 1 B := by
    calc
      PowerSeries.coeff 1 A =
          epsilon * alpha :=
        hAlinear.coeff_single ()
      _ = alpha * epsilon := mul_comm _ _
      _ = PowerSeries.coeff 1 B :=
        (hBlinear.coeff_single ()).symm
  exact
    padicChangedUniformizerIntertwiner_unique p u
      hAlinear.constantCoeff_eq_zero
      hBlinear.constantCoeff_eq_zero
      hlinear hAfunctional hBfunctional

/-- Witt-vector Frobenius on the coefficients of the changed-uniformizer
intertwiner is substitution by the multiplicative endomorphism attached to
the unit changing the uniformizer. -/
theorem padicChangedUniformizerIntertwiner_frobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.map WittVector.frobenius
        (padicChangedUniformizerIntertwiner p u) =
      PowerSeries.subst
        (padicCompletedMultiplicativeScalarEndomorphism p
          (u : (padicLocalField p).valuationSubring))
        (padicChangedUniformizerIntertwiner p u) := by
  let H := padicChangedUniformizerIntertwiner p u
  let U :=
    padicCompletedMultiplicativeScalarEndomorphism p
      (u : (padicLocalField p).valuationSubring)
  let E := padicCompletedMultiplicativeSeries p
  let Ebar := padicCompletedChangedStandardSeries p u
  let Phi := PowerSeries.map WittVector.frobenius H
  let Phi2 := PowerSeries.map WittVector.frobenius Phi
  let epsilon : padicCompletedUnramifiedWittRing p :=
    (padicChangedUniformizerLinearCoefficient p u :
      padicCompletedUnramifiedWittRing p)
  let alpha : padicCompletedUnramifiedWittRing p :=
    (padicValuationUnitToCompletedUnramifiedWittUnit p u :
      padicCompletedUnramifiedWittRing p)
  let A := PowerSeries.subst U H
  have hHconstant : PowerSeries.constantCoeff H = 0 := by
    simpa only [H] using
      padicChangedUniformizerIntertwiner_constantCoeff p u
  have hHlinear :
      HasLinearTerm H (fun _ : Unit => epsilon) := by
    apply powerSeries_hasLinearTerm_of_constantCoeff_coeff_one
      H epsilon hHconstant
    simpa only [H, epsilon] using
      padicChangedUniformizerIntertwiner_coeff_one p u
  have hUlinear :
      HasLinearTerm U (fun _ : Unit => alpha) := by
    have h :=
      padicCompletedMultiplicativeScalarEndomorphism_hasLinearTerm p
        (u : (padicLocalField p).valuationSubring)
    change HasLinearTerm U
      (fun _ : Unit =>
        padicValuationSubringToCompletedUnramifiedWittRing p
          (u : (padicLocalField p).valuationSubring))
    simpa only [U] using h
  have hHsubst : PowerSeries.HasSubst H :=
    hHlinear.hasSubst
  have hUsubst : PowerSeries.HasSubst U :=
    hUlinear.hasSubst
  have hEsubst : PowerSeries.HasSubst E :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      simpa only [E] using
        padicCompletedMultiplicativeSeries_constantCoeff p)
  have hHfunctional :
      PowerSeries.subst H Ebar =
        PowerSeries.subst E Phi := by
    simpa only [H, Ebar, E, Phi,
      padicCompletedChangedStandardSeries,
      padicCompletedMultiplicativeSeries] using
      padicChangedUniformizerIntertwiner_functionalEquation p u
  have hUcommutes :
      PowerSeries.subst U E =
        PowerSeries.subst E U := by
    simpa only [U, E] using
      padicCompletedMultiplicativeScalarEndomorphism_commutes p
        (u : (padicLocalField p).valuationSubring)
  have hmapA :
      PowerSeries.map WittVector.frobenius A =
        PowerSeries.subst U Phi := by
    simp only [A, Phi]
    change MvPowerSeries.map _ _ = _
    rw [PowerSeries.map_subst hUsubst]
    change
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) = _
    rw [padicCompletedMultiplicativeScalarEndomorphism_frobenius]
  have hPhiFunctional :
      PowerSeries.subst Phi Ebar =
        PowerSeries.subst E Phi2 := by
    have h :=
      congrArg (PowerSeries.map WittVector.frobenius) hHfunctional
    change MvPowerSeries.map _ _ = MvPowerSeries.map _ _ at h
    rw [PowerSeries.map_subst hHsubst,
      PowerSeries.map_subst hEsubst] at h
    change
      PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) =
        PowerSeries.subst (PowerSeries.map _ _) (PowerSeries.map _ _) at h
    rw [
      padicCompletedChangedStandardSeries_frobenius,
      padicCompletedMultiplicativeSeries_frobenius] at h
    simpa only [Phi, Phi2] using h
  have hAfunctional :
      PowerSeries.subst A Ebar =
        PowerSeries.subst E
          (PowerSeries.map WittVector.frobenius A) := by
    calc
      PowerSeries.subst A Ebar =
          PowerSeries.subst U
            (PowerSeries.subst H Ebar) := by
        simpa only [A] using
          (PowerSeries.subst_comp_subst_apply
            hHsubst hUsubst Ebar).symm
      _ = PowerSeries.subst U
            (PowerSeries.subst E Phi) := by
        rw [hHfunctional]
      _ = PowerSeries.subst
            (PowerSeries.subst U E) Phi :=
        PowerSeries.subst_comp_subst_apply
          hEsubst hUsubst Phi
      _ = PowerSeries.subst
            (PowerSeries.subst E U) Phi := by
        rw [hUcommutes]
      _ = PowerSeries.subst E
            (PowerSeries.subst U Phi) :=
        (PowerSeries.subst_comp_subst_apply
          hUsubst hEsubst Phi).symm
      _ = PowerSeries.subst E
            (PowerSeries.map WittVector.frobenius A) := by
        rw [hmapA]
  have hAlinearRaw :=
    hHlinear.subst
      (G := fun _ : Unit => U)
      (M := fun _ : Unit => fun _ : Unit => alpha)
      (fun _ => hUlinear)
  have hAlinear :
      HasLinearTerm A
        (fun _ : Unit => epsilon * alpha) := by
    simpa [A, PowerSeries.subst_def] using hAlinearRaw
  have hPhiConstant : PowerSeries.constantCoeff Phi = 0 := by
    simpa only [Phi] using
      padicChangedUniformizerFrobenius_constantCoeff_eq_zero
        p H hHconstant
  have hPhiLinear :
      PowerSeries.coeff 1 Phi = epsilon * alpha := by
    change
      WittVector.frobenius
          (PowerSeries.coeff 1 H) =
        epsilon * alpha
    rw [show PowerSeries.coeff 1 H = epsilon by
      simpa only [H, epsilon] using
        padicChangedUniformizerIntertwiner_coeff_one p u]
    simpa only [epsilon, alpha] using
      padicChangedUniformizerLinearCoefficient_frobenius p u
  have hPhiFunctional' :
      PowerSeries.subst Phi Ebar =
        PowerSeries.subst E
          (PowerSeries.map WittVector.frobenius Phi) := by
    simpa only [Phi2] using hPhiFunctional
  have hAfunctional' :
      PowerSeries.subst A Ebar =
        PowerSeries.subst E
          (PowerSeries.map WittVector.frobenius A) :=
    hAfunctional
  exact
    padicChangedUniformizerIntertwiner_unique p u
      hPhiConstant
      hAlinear.constantCoeff_eq_zero
      (hPhiLinear.trans (hAlinear.coeff_single ()).symm)
      hPhiFunctional' hAfunctional'

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.ChangedUniformizerIntertwiner.All
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The p-adic changed-uniformizer intertwiner

This aggregate exposes the completed series, defect correction, intertwiner
construction, scalar endomorphisms, and final semilinear compatibilities.
-/

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveDisplacement
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Displacements of primitive Lubin--Tate points

For the primitive point at level `n + 1`, a unit whose first nontrivial
principal-unit layer is `k` displaces that point by an element of normalized
additive valuation `q ^ k`.

The analytic input is proved here rather than assumed.  A unit scalar
endomorphism is `X` times an invertible power series.  Likewise
`F(X, Y) - X` for the standard formal group is `Y` times an invertible
two-variable power series.  Consequently neither operation changes the
valuation of the topologically nilpotent input that it multiplies.
-/

noncomputable section

open scoped Polynomial PowerSeries

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

section FormalFactors

private theorem coeff_subst_X_zero
    {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ)
    (hd : d 1 = 0) :
    PowerSeries.coeff (d 0)
        (MvPowerSeries.subst
          ![(PowerSeries.X : PowerSeries R), 0] f) =
      MvPowerSeries.coeff d f := by
  rw [PowerSeries.coeff, MvPowerSeries.coeff_subst,
    finsum_eq_single _ d]
  · simp [hd, PowerSeries.coeff_X_pow]
  · intro e hed
    by_cases he : e 1 = 0
    · have he0 : e 0 ≠ d 0 := by
        intro he0
        apply hed
        ext i
        fin_cases i
        · exact he0
        · exact he.trans hd.symm
      simp [he, PowerSeries.coeff_X_pow, he0.symm]
    · simp [he]
  · exact MvPowerSeries.HasSubst.X_zero

/-- The standard formal-group difference `F(X,Y) - X` is divisible by
`Y`. -/
 theorem standardLubinTateFormalGroup_rightDisplacement_dvd
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    (MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) F.valuationSubring) ∣
      SameUniformizer.standardFormalGroupPowerSeries hπ -
        MvPowerSeries.X (0 : Fin 2) := by
  rw [MvPowerSeries.X_dvd_iff]
  intro d hd
  let D :=
    SameUniformizer.standardFormalGroupPowerSeries hπ -
      MvPowerSeries.X (0 : Fin 2)
  have hhas :
      MvPowerSeries.HasSubst
        (![(PowerSeries.X : PowerSeries F.valuationSubring), 0] :
          Fin 2 → PowerSeries F.valuationSubring) := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    fin_cases i
    · simpa only [Fin.zero_eta, Matrix.cons_val_zero,
        PowerSeries.X_apply] using
        (MvPowerSeries.constantCoeff_X
          (R := F.valuationSubring) ())
    · simp
  have hsubst :
      MvPowerSeries.subst
          ![(PowerSeries.X : PowerSeries F.valuationSubring), 0] D =
        0 := by
    dsimp only [D]
    rw [MvPowerSeries.subst_sub hhas]
    have hformal :
        MvPowerSeries.subst
            ![(PowerSeries.X : PowerSeries F.valuationSubring), 0]
            (SameUniformizer.standardFormalGroupPowerSeries hπ) =
          PowerSeries.X := by
      simpa only [PowerSeries.X_apply] using
        SameUniformizer.standardFormalGroupPowerSeries_subst_X_zero hπ
    rw [hformal, MvPowerSeries.subst_X hhas]
    exact sub_self _
  have hcoeff :=
    congrArg (PowerSeries.coeff (d 0)) hsubst
  rw [coeff_subst_X_zero D d hd] at hcoeff
  simpa [D] using hcoeff

/-- The quotient of `F(X,Y) - X` by `Y`. -/
 noncomputable def standardLubinTateFormalGroupRightDisplacementFactor
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    MvPowerSeries (Fin 2) F.valuationSubring :=
  Classical.choose
    (standardLubinTateFormalGroup_rightDisplacement_dvd hπ)

/-- Factorization of the ordinary displacement in the standard formal
group. -/
private theorem standardLubinTateFormalGroup_rightDisplacement_factor
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    SameUniformizer.standardFormalGroupPowerSeries hπ -
        MvPowerSeries.X (0 : Fin 2) =
      MvPowerSeries.X (1 : Fin 2) *
        standardLubinTateFormalGroupRightDisplacementFactor hπ :=
  Classical.choose_spec
    (standardLubinTateFormalGroup_rightDisplacement_dvd hπ)

/-- The formal-group displacement factor has constant coefficient one. -/
private theorem
    standardLubinTateFormalGroupRightDisplacementFactor_constantCoeff
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    MvPowerSeries.constantCoeff
        (standardLubinTateFormalGroupRightDisplacementFactor hπ) = 1 := by
  let H := standardLubinTateFormalGroupRightDisplacementFactor hπ
  have hfactor :=
    congrArg
      (MvPowerSeries.coeff
        (Finsupp.single (1 : Fin 2) 1))
      (standardLubinTateFormalGroup_rightDisplacement_factor hπ)
  have hleft :
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)
          (SameUniformizer.standardFormalGroupPowerSeries hπ -
            MvPowerSeries.X (0 : Fin 2)) = 1 := by
    rw [map_sub,
      (SameUniformizer.standardFormalGroupPowerSeries_hasLinearTerm
        hπ).coeff_single]
    simp [MvPowerSeries.coeff_index_single_X]
  have hright :
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)
          (MvPowerSeries.X (1 : Fin 2) * H) =
        MvPowerSeries.constantCoeff H := by
    rw [MvPowerSeries.X_def]
    simpa only [add_zero, one_mul,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (MvPowerSeries.coeff_add_monomial_mul
        (m := Finsupp.single (1 : Fin 2) 1)
        (n := 0) H 1)
  rw [hleft, hright] at hfactor
  exact hfactor.symm

/-- The formal-group displacement factor is invertible. -/
private theorem standardLubinTateFormalGroupRightDisplacementFactor_isUnit
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    IsUnit (standardLubinTateFormalGroupRightDisplacementFactor hπ) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff,
    standardLubinTateFormalGroupRightDisplacementFactor_constantCoeff]
  exact isUnit_one

/-- The factor left after removing `X` from the scalar endomorphism
`[a](X)`. -/
 noncomputable def standardLubinTateEndomorphismLinearFactor
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubring) :
    PowerSeries F.valuationSubring :=
  PowerSeries.mk fun m =>
    PowerSeries.coeff (m + 1)
      (SameUniformizer.standardLubinTateEndomorphism hπ a)

/-- A standard scalar endomorphism is `X` times its linear factor. -/
private theorem standardLubinTateEndomorphism_eq_X_mul_linearFactor
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubring) :
    SameUniformizer.standardLubinTateEndomorphism hπ a =
      PowerSeries.X *
        standardLubinTateEndomorphismLinearFactor hπ a := by
  have hsplit :=
    PowerSeries.eq_X_mul_shift_add_const
      (SameUniformizer.standardLubinTateEndomorphism hπ a)
  have hconstant :
      PowerSeries.constantCoeff
          (SameUniformizer.standardLubinTateEndomorphism hπ a) = 0 :=
    (SameUniformizer.standardLubinTateEndomorphism_hasLinearTerm
      hπ a).constantCoeff_eq_zero
  calc
    SameUniformizer.standardLubinTateEndomorphism hπ a =
        PowerSeries.X *
            standardLubinTateEndomorphismLinearFactor hπ a +
          PowerSeries.C
            (PowerSeries.constantCoeff
              (SameUniformizer.standardLubinTateEndomorphism hπ a)) := hsplit
    _ = PowerSeries.X *
          standardLubinTateEndomorphismLinearFactor hπ a := by
      rw [hconstant, map_zero, add_zero]

/-- The constant coefficient of the linear factor is the scalar. -/
private theorem standardLubinTateEndomorphismLinearFactor_constantCoeff
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubring) :
    PowerSeries.constantCoeff
        (standardLubinTateEndomorphismLinearFactor hπ a) = a := by
  change
    PowerSeries.coeff 1
      (SameUniformizer.standardLubinTateEndomorphism hπ a) = a
  exact SameUniformizer.standardLubinTateEndomorphism_coeff_one hπ a

/-- The linear factor of a unit scalar endomorphism is invertible. -/
private theorem standardLubinTateEndomorphismLinearFactor_isUnit
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubringˣ) :
    IsUnit
      (standardLubinTateEndomorphismLinearFactor hπ
        (a : F.valuationSubring)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,
    standardLubinTateEndomorphismLinearFactor_constantCoeff]
  exact a.isUnit

end FormalFactors

section AnalyticValuation

 noncomputable local instance
    standardLubinTatePrimitiveDisplacementCoefficientUniformSpace :
    UniformSpace F.valuationSubring :=
  ⊥

 noncomputable local instance
    standardLubinTatePrimitiveDisplacementTargetWithIdeal
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal

 noncomputable local instance
    standardLubinTatePrimitiveDisplacementTargetCompleteSpace
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

 noncomputable local instance
    standardLubinTatePrimitiveDisplacementTargetT2Space
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

 noncomputable local instance
    standardLubinTatePrimitiveDisplacementAlgebra
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Algebra F.valuationSubring
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  (standardLubinTateLevelCoefficientHom hπ n).toAlgebra

private theorem hasEval_fin_two
    {R : Type*} [CommRing R] [TopologicalSpace R]
    {x y : R} (hx : PowerSeries.HasEval x)
    (hy : PowerSeries.HasEval y) :
    MvPowerSeries.HasEval (![x, y] : Fin 2 → R) := by
  constructor
  · intro i
    fin_cases i
    · exact hx
    · exact hy
  · simp [Filter.cofinite_eq_bot]

private theorem
    standardLubinTateEndomorphismEvalAt_congr_point_forPrimitiveDisplacement
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x y : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) (a : F.valuationSubring) :
    standardLubinTateEndomorphismEvalAt hπ n x hx a =
      standardLubinTateEndomorphismEvalAt hπ n y hy a := by
  subst y
  rfl

/-- Ordinary subtraction after standard formal-group addition has the same
additive valuation as the added topologically nilpotent point. -/
theorem standardLubinTateFormalAdd_sub_left_addVal
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x z :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (hz : PowerSeries.HasEval z) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateFormalAdd hπ n x z - x) =
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring z := by
  let hvec : MvPowerSeries.HasEval (![x, z] : Fin 2 →
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) :=
    hasEval_fin_two hx hz
  let ev :
      MvPowerSeries (Fin 2) F.valuationSubring →+*
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
    MvPowerSeries.eval₂Hom
      (φ := standardLubinTateLevelCoefficientHom hπ n)
      continuous_of_discreteTopology hvec
  let e :=
    ev (standardLubinTateFormalGroupRightDisplacementFactor hπ)
  have he : IsUnit e :=
    (standardLubinTateFormalGroupRightDisplacementFactor_isUnit hπ).map ev
  have hfactor := congrArg ev
    (standardLubinTateFormalGroup_rightDisplacement_factor hπ)
  have hdisplacement :
      standardLubinTateFormalAdd hπ n x z - x = z * e := by
    calc
      standardLubinTateFormalAdd hπ n x z - x =
          ev (SameUniformizer.standardFormalGroupPowerSeries hπ) -
            ev (MvPowerSeries.X (0 : Fin 2)) := by
        simp [standardLubinTateFormalAdd, ev,
          MvPowerSeries.coe_eval₂Hom]
      _ =
          ev
            (SameUniformizer.standardFormalGroupPowerSeries hπ -
              MvPowerSeries.X (0 : Fin 2)) :=
        (map_sub ev _ _).symm
      _ =
          ev
            (MvPowerSeries.X (1 : Fin 2) *
              standardLubinTateFormalGroupRightDisplacementFactor hπ) :=
        hfactor
      _ =
          ev (MvPowerSeries.X (1 : Fin 2)) *
            ev (standardLubinTateFormalGroupRightDisplacementFactor hπ) :=
        map_mul ev _ _
      _ = z * e := by
        simp [ev, e, MvPowerSeries.coe_eval₂Hom]
  rw [hdisplacement, IsDiscreteValuationRing.addVal_mul,
    (IsDiscreteValuationRing.addVal_eq_zero_iff).2 he, add_zero]

/-- A unit scalar endomorphism preserves normalized additive valuation on
every topologically nilpotent point of a finite level. -/
theorem standardLubinTateEndomorphismEvalAt_unit_addVal
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a : F.valuationSubringˣ) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateEndomorphismEvalAt hπ n x hx
          (a : F.valuationSubring)) =
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring x := by
  let ev :=
    standardLubinTateLevelPowerSeriesEval hπ n x hx
  let e :=
    ev (standardLubinTateEndomorphismLinearFactor hπ
      (a : F.valuationSubring))
  have he : IsUnit e :=
    (standardLubinTateEndomorphismLinearFactor_isUnit hπ a).map ev
  have hfactor := congrArg ev
    (standardLubinTateEndomorphism_eq_X_mul_linearFactor
      hπ (a : F.valuationSubring))
  have heval :
      standardLubinTateEndomorphismEvalAt hπ n x hx
          (a : F.valuationSubring) =
        x * e := by
    simpa [standardLubinTateEndomorphismEvalAt, ev, e] using hfactor
  rw [heval, IsDiscreteValuationRing.addVal_mul,
    (IsDiscreteValuationRing.addVal_eq_zero_iff).2 he, add_zero]

/-- The analytic value of `[π^k]` is the evaluated standard polynomial
iterate. -/
theorem standardLubinTateEndomorphismValue_uniformizer_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) :
    standardLubinTateEndomorphismValue hπ n (π ^ k) =
      standardLubinTatePrimitivePointIterateInteger hπ n k := by
  exact
    standardLubinTateEndomorphismEvalAt_uniformizer_pow hπ n
      (standardLubinTatePrimitivePointInteger hπ n)
      (standardLubinTatePrimitivePointInteger_hasEval hπ n) k

/-- Every evaluated standard iterate before the annihilating level is
topologically nilpotent. -/
theorem standardLubinTatePrimitivePointIterateInteger_hasEval
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n k : ℕ) :
    PowerSeries.HasEval
      (standardLubinTatePrimitivePointIterateInteger hπ n k) := by
  rw [← standardLubinTateEndomorphismValue_uniformizer_pow hπ n k]
  exact standardLubinTateEndomorphismValue_hasEval hπ n (π ^ k)

/-- An element in the exact `k`th principal-unit layer is a unit times
`π^k`. -/
private theorem exists_unit_mul_uniformizer_pow_of_exactDepth
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubringˣ) (k : ℕ)
    (ha :
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k)
    (hnot :
      a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (k + 1)) :
    ∃ c : F.valuationSubringˣ,
      (a : F.valuationSubring) - 1 =
        (c : F.valuationSubring) * π ^ k := by
  have hamem :
      (a : F.valuationSubring) - 1 ∈
        F.toCompleteDVF.maximalIdeal ^ k :=
    (CompleteDVF.higherPrincipalUnitGroup.mem_iff
      F.toCompleteDVF k a).mp ha
  have hanot :
      (a : F.valuationSubring) - 1 ∉
        F.toCompleteDVF.maximalIdeal ^ (k + 1) := by
    intro h
    exact hnot
      ((CompleteDVF.higherPrincipalUnitGroup.mem_iff
        F.toCompleteDVF (k + 1) a).mpr h)
  have hdiv :
      π ^ k ∣ (a : F.valuationSubring) - 1 :=
    (F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
      hπ k).mp hamem
  rcases hdiv with ⟨c, hc⟩
  have hcnot : c ∉ F.toCompleteDVF.maximalIdeal := by
    intro hcmem
    have hdeep :
        c * π ^ k ∈ F.toCompleteDVF.maximalIdeal ^ (k + 1) :=
      (F.toCompleteDVF.toDVF
        |>.mul_uniformizer_pow_mem_maximalIdeal_pow_succ_iff
          hπ k c).mpr hcmem
    apply hanot
    rw [hc, mul_comm]
    exact hdeep
  have hcunit : IsUnit c :=
    (IsLocalRing.notMem_maximalIdeal).mp hcnot
  rcases hcunit with ⟨cunit, rfl⟩
  refine ⟨cunit, ?_⟩
  simpa [mul_comm] using hc

/-- Exact principal-unit depth controls the valuation of `[a - 1]` at the
primitive point. -/
theorem standardLubinTateEndomorphismValue_sub_one_addVal_of_exactDepth
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubringˣ) (k : ℕ)
    (ha :
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k)
    (hnot :
      a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (k + 1))
    (hk : k ≤ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateEndomorphismValue hπ n
          ((a : F.valuationSubring) - 1)) =
      (Nat.card F.residueField ^ k : ℕ) := by
  obtain ⟨c, hc⟩ :=
    exists_unit_mul_uniformizer_pow_of_exactDepth hπ a k ha hnot
  calc
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateEndomorphismValue hπ n
          ((a : F.valuationSubring) - 1)) =
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateEndomorphismEvalAt hπ n
          (standardLubinTatePrimitivePointIterateInteger hπ n k)
          (standardLubinTatePrimitivePointIterateInteger_hasEval hπ n k)
          (c : F.valuationSubring)) := by
            rw [hc, standardLubinTateEndomorphismValue_mul]
            apply congrArg
              (IsDiscreteValuationRing.addVal
                (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
            exact
              standardLubinTateEndomorphismEvalAt_congr_point_forPrimitiveDisplacement
                hπ n
                (standardLubinTateEndomorphismValue hπ n (π ^ k))
                (standardLubinTatePrimitivePointIterateInteger hπ n k)
                (standardLubinTateEndomorphismValue_hasEval hπ n (π ^ k))
                (standardLubinTatePrimitivePointIterateInteger_hasEval hπ n k)
                (standardLubinTateEndomorphismValue_uniformizer_pow hπ n k)
                (c : F.valuationSubring)
    _ =
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTatePrimitivePointIterateInteger hπ n k) :=
      standardLubinTateEndomorphismEvalAt_unit_addVal hπ n
        (standardLubinTatePrimitivePointIterateInteger hπ n k)
        (standardLubinTatePrimitivePointIterateInteger_hasEval hπ n k) c
    _ = (Nat.card F.residueField ^ k : ℕ) :=
      standardLubinTatePrimitivePointIterateInteger_addVal hπ n k hk

/-- If a unit first differs from `1` in principal-unit depth `k`, its
ordinary displacement of the primitive point has valuation exactly
`q^k`. -/
theorem
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_of_exactDepth
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubringˣ) (k : ℕ)
    (ha :
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k)
    (hnot :
      a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (k + 1))
    (hk : k ≤ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTatePrimitivePointIntegerAction hπ n a -
          standardLubinTatePrimitivePointInteger hπ n) =
      (Nat.card F.residueField ^ k : ℕ) := by
  let lambda := standardLubinTatePrimitivePointInteger hπ n
  let z :=
    standardLubinTateEndomorphismValue hπ n
      ((a : F.valuationSubring) - 1)
  have haction :
      standardLubinTatePrimitivePointIntegerAction hπ n a =
        standardLubinTateFormalAdd hπ n lambda z := by
    change
      standardLubinTateEndomorphismValue hπ n
          (a : F.valuationSubring) =
        standardLubinTateFormalAdd hπ n lambda z
    calc
      standardLubinTateEndomorphismValue hπ n
          (a : F.valuationSubring) =
        standardLubinTateEndomorphismValue hπ n
          (1 + ((a : F.valuationSubring) - 1)) := by
            congr 1
            ring
      _ =
        standardLubinTateFormalAdd hπ n
          (standardLubinTateEndomorphismValue hπ n 1)
          (standardLubinTateEndomorphismValue hπ n
            ((a : F.valuationSubring) - 1)) :=
        standardLubinTateEndomorphismValue_add hπ n 1
          ((a : F.valuationSubring) - 1)
      _ = standardLubinTateFormalAdd hπ n lambda z := by
        rw [standardLubinTateEndomorphismValue_one]
  rw [haction]
  calc
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTateFormalAdd hπ n lambda z - lambda) =
      IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring z :=
      standardLubinTateFormalAdd_sub_left_addVal hπ n lambda z
        (standardLubinTatePrimitivePointInteger_hasEval hπ n)
        (standardLubinTateEndomorphismValue_hasEval hπ n
          ((a : F.valuationSubring) - 1))
    _ = (Nat.card F.residueField ^ k : ℕ) :=
      standardLubinTateEndomorphismValue_sub_one_addVal_of_exactDepth
        hπ n a k ha hnot hk

/-- Principal-unit membership is antitone in the depth index. -/
private theorem higherPrincipalUnitGroup_mem_of_le
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.valuationSubringˣ) {k r : ℕ} (hkr : k ≤ r)
    (ha :
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF r) :
    a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k := by
  rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff] at ha ⊢
  rw [F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
    hπ r] at ha
  rw [F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
    hπ k]
  exact (pow_dvd_pow π hkr).trans ha

/-- If `a - 1` is a unit times `π^r`, then membership in `U^k` is
equivalent to `k ≤ r`. -/
private theorem
    mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a c : F.valuationSubringˣ) (r k : ℕ)
    (hsub :
      (a : F.valuationSubring) - 1 =
        (c : F.valuationSubring) * π ^ r) :
    a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k ↔
      k ≤ r := by
  rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff,
    F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd hπ k]
  constructor
  · intro hdiv
    by_contra hkr
    have hrk : r + 1 ≤ k := by omega
    have hdeepDiv :
        π ^ (r + 1) ∣ (a : F.valuationSubring) - 1 :=
      (pow_dvd_pow π hrk).trans hdiv
    have hdeep :
        (a : F.valuationSubring) - 1 ∈
          F.toCompleteDVF.maximalIdeal ^ (r + 1) :=
      (F.toCompleteDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
        hπ (r + 1)).mpr hdeepDiv
    have hcmem : (c : F.valuationSubring) ∈
        F.toCompleteDVF.maximalIdeal := by
      exact
        (F.toCompleteDVF.toDVF
          |>.mul_uniformizer_pow_mem_maximalIdeal_pow_succ_iff
            hπ r (c : F.valuationSubring)).mp (by
          simpa [hsub] using hdeep)
    exact
      ((IsLocalRing.notMem_maximalIdeal).mpr c.isUnit) hcmem
  · intro hkr
    rcases pow_dvd_pow π hkr with ⟨b, hb⟩
    refine ⟨(c : F.valuationSubring) * b, ?_⟩
    rw [hsub, hb]
    ring

/-- At a standard finite level, the valuation threshold `q^k` detects
exactly the `k`th principal-unit subgroup.  The statement includes the
identity action, whose displacement has infinite additive valuation. -/
theorem
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubringˣ) (k : ℕ)
    (hk : k ≤ n + 1) :
    ((Nat.card F.residueField ^ k : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (standardLubinTatePrimitivePointIntegerAction hπ n a -
            standardLubinTatePrimitivePointInteger hπ n) ↔
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k := by
  by_cases hdeep :
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1)
  · have hfix :=
      (standardLubinTatePrimitivePointIntegerAction_eq_self_iff_mem_higherPrincipalUnitGroup
        hπ n a).2 hdeep
    have hmem :=
      higherPrincipalUnitGroup_mem_of_le hπ a hk hdeep
    constructor
    · intro
      exact hmem
    · intro
      rw [hfix, sub_self]
      simp
  · have hsubne :
        (a : F.valuationSubring) - 1 ≠ 0 := by
      intro hzero
      apply hdeep
      rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff]
      simp [hzero]
    have hπirr : Irreducible π :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
        (F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ)
    obtain ⟨r, c, hsub⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        hsubne hπirr
    have hr : r ≤ n := by
      by_contra hrn
      apply hdeep
      exact
        (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
          hπ a c r (n + 1) hsub).2 (by omega)
    have hrmem :
        a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF r :=
      (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
        hπ a c r r hsub).2 le_rfl
    have hrnot :
        a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (r + 1) := by
      rw [
        mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
          hπ a c r (r + 1) hsub]
      omega
    have hval :=
      standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_of_exactDepth
        hπ n a r hrmem hrnot hr
    rw [hval,
      mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
        hπ a c r k hsub]
    have hqone : 1 < Nat.card F.residueField :=
      Finite.one_lt_card
    constructor
    · intro hpow
      by_contra hkr
      have hrk : r < k := Nat.lt_of_not_ge hkr
      have hltNat :
          Nat.card F.residueField ^ r <
            Nat.card F.residueField ^ k :=
        Nat.pow_lt_pow_right hqone hrk
      have hlt :
          (Nat.card F.residueField ^ r : ℕ∞) <
            (Nat.card F.residueField ^ k : ℕ) := by
        exact_mod_cast hltNat
      exact (not_lt_of_ge hpow) hlt
    · intro hkr
      have hpowNat :
          Nat.card F.residueField ^ k ≤
            Nat.card F.residueField ^ r :=
        Nat.pow_le_pow_right (Nat.zero_lt_one.trans hqone) hkr
      exact_mod_cast hpowNat

/-- On the interval
`q^(k-1) - 1 ≤ r ≤ q^k - 1`, the lower displacement bound `r + 1`
detects the `k`th principal-unit subgroup. -/
theorem
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem_of_pow_interval
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubringˣ) (k r : ℕ)
    (hkpos : 1 ≤ k) (hk : k ≤ n + 1)
    (hlower : Nat.card F.residueField ^ (k - 1) ≤ r)
    (hupper : r < Nat.card F.residueField ^ k) :
    (((r + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (standardLubinTatePrimitivePointIntegerAction hπ n a -
            standardLubinTatePrimitivePointInteger hπ n)) ↔
      a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k := by
  constructor
  · intro hdisplacement
    by_contra hnot
    have hnotDeep :
        a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF
          (n + 1) := by
      intro hdeep
      exact hnot
        (higherPrincipalUnitGroup_mem_of_le hπ a hk hdeep)
    have hsubne :
        (a : F.valuationSubring) - 1 ≠ 0 := by
      intro hzero
      apply hnotDeep
      rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff]
      simp [hzero]
    have hπirr : Irreducible π :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
        (F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ)
    obtain ⟨j, c, hsub⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        hsubne hπirr
    have hj : j ≤ n := by
      by_contra hjn
      apply hnotDeep
      exact
        (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
          hπ a c j (n + 1) hsub).2 (by omega)
    have hjmem :
        a ∈ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF j :=
      (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
        hπ a c j j hsub).2 le_rfl
    have hjnot :
        a ∉ CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (j + 1) := by
      rw [
        mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
          hπ a c j (j + 1) hsub]
      omega
    have hjk : j < k := by
      by_contra hjk
      apply hnot
      exact
        (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
          hπ a c j k hsub).2 (by omega)
    have hval :=
      standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_of_exactDepth
        hπ n a j hjmem hjnot hj
    rw [hval] at hdisplacement
    have hdisplacementNat :
        r + 1 ≤ Nat.card F.residueField ^ j := by
      exact_mod_cast hdisplacement
    have hqpos : 0 < Nat.card F.residueField :=
      Nat.zero_lt_one.trans Finite.one_lt_card
    have hjpred : j ≤ k - 1 := by omega
    have hjpow :
        Nat.card F.residueField ^ j ≤
          Nat.card F.residueField ^ (k - 1) :=
      Nat.pow_le_pow_right hqpos hjpred
    omega
  · intro hmem
    have hthreshold :=
      (standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem
        hπ n a k hk).2 hmem
    have hrqNat :
        r + 1 ≤ Nat.card F.residueField ^ k :=
      Nat.succ_le_of_lt hupper
    have hrq :
        ((r + 1 : ℕ) : ℕ∞) ≤
          (Nat.card F.residueField ^ k : ℕ) := by
      exact_mod_cast hrqNat
    exact hrq.trans hthreshold

section ParameterDisplacement

 noncomputable local instance
    standardLubinTateLevelField_finiteDimensional_forPrimitiveDisplacement
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    FiniteDimensional K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_finiteDimensional hπ n

 noncomputable local instance
    standardLubinTateLevelField_isGalois_forPrimitiveDisplacement
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsGalois K (standardLubinTateLevelField hπ n) :=
  standardLubinTateLevelField_isGalois hπ n

/-- The valuation-ring action of the automorphism attached to a finite unit
parameter agrees with the analytic action of its chosen representative on
the primitive point. -/
theorem standardLubinTateUnitParameterToGal_apply_primitivePointInteger
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) :
    valuationSubringAutOfUniqueExtension
        (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
          hπ n)
        (standardLubinTateUnitParameterToGal F hπ n a)
        (standardLubinTatePrimitivePointInteger hπ n) =
      standardLubinTatePrimitivePointIntegerAction hπ n
        (standardLubinTateUnitParameterChosenRepresentative F n a) := by
  apply Subtype.ext
  change
    standardLubinTateUnitParameterToGal F hπ n a
        (standardLubinTateLevelGenerator hπ n) =
      (standardLubinTatePrimitivePointIntegerAction hπ n
          (standardLubinTateUnitParameterChosenRepresentative F n a)).val
  change
    standardLubinTateUnitParameterAlgEquiv F hπ n a
        (standardLubinTateLevelPowerBasis hπ n).gen =
      standardLubinTateUnitParameterLevelRoot F hπ n a
  exact standardLubinTateUnitParameterAlgEquiv_apply_gen F hπ n a

/-- Exact depth of a chosen finite-parameter representative computes the
displacement of the corresponding Galois automorphism. -/
theorem
    standardLubinTateUnitParameterToGal_displacement_addVal_of_chosenRepresentative_exactDepth
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) (k : ℕ)
    (ha :
      standardLubinTateUnitParameterChosenRepresentative F n a ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k)
    (hnot :
      standardLubinTateUnitParameterChosenRepresentative F n a ∉
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (k + 1))
    (hk : k ≤ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (valuationSubringAutOfUniqueExtension
            (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
              hπ n)
            (standardLubinTateUnitParameterToGal F hπ n a)
            (standardLubinTatePrimitivePointInteger hπ n) -
          standardLubinTatePrimitivePointInteger hπ n) =
      (Nat.card F.residueField ^ k : ℕ) := by
  rw [standardLubinTateUnitParameterToGal_apply_primitivePointInteger]
  exact
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_of_exactDepth
      hπ n
      (standardLubinTateUnitParameterChosenRepresentative F n a)
      k ha hnot hk

/-- The `q^k` displacement threshold for a finite-parameter automorphism is
equivalent to its chosen representative belonging to `U^k`. -/
theorem
    standardLubinTateUnitParameterToGal_displacement_addVal_ge_iff_chosenRepresentative_mem
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) (k : ℕ)
    (hk : k ≤ n + 1) :
    ((Nat.card F.residueField ^ k : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (valuationSubringAutOfUniqueExtension
              (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
                hπ n)
              (standardLubinTateUnitParameterToGal F hπ n a)
              (standardLubinTatePrimitivePointInteger hπ n) -
            standardLubinTatePrimitivePointInteger hπ n) ↔
      standardLubinTateUnitParameterChosenRepresentative F n a ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k := by
  rw [standardLubinTateUnitParameterToGal_apply_primitivePointInteger]
  exact
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem
      hπ n
      (standardLubinTateUnitParameterChosenRepresentative F n a) k hk

/-- The power-interval form of the finite-parameter displacement criterion,
stated using its chosen representative. -/
theorem
    standardLubinTateUnitParameterToGal_displacement_addVal_ge_iff_chosenRepresentative_mem_of_pow_interval
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : standardLubinTateUnitParameter F n) (k r : ℕ)
    (hkpos : 1 ≤ k) (hk : k ≤ n + 1)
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
      standardLubinTateUnitParameterChosenRepresentative F n a ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k := by
  rw [standardLubinTateUnitParameterToGal_apply_primitivePointInteger]
  exact
    standardLubinTatePrimitivePointIntegerAction_sub_self_addVal_ge_iff_mem_of_pow_interval
      hπ n
      (standardLubinTateUnitParameterChosenRepresentative F n a)
      k r hkpos hk hlower hupper

/-- Every nontrivial displacement of the primitive point by a level Galois
automorphism has additive valuation at most `q ^ n`.

Surjectivity of the finite unit-parameter action supplies a representative.
If that representative fixed the point, it would lie in `U^(n+1)`.
Otherwise its first nontrivial depth is some `k ≤ n`, where the exact
displacement formula is `q^k`. -/
theorem standardLubinTateGal_displacement_addVal_le_of_ne
    (F : LocalField.{u, v} K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (σ : Gal(standardLubinTateLevelField hπ n / K))
    (hne :
      valuationSubringAutOfUniqueExtension
          (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
            hπ n)
          σ (standardLubinTatePrimitivePointInteger hπ n) ≠
        standardLubinTatePrimitivePointInteger hπ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (valuationSubringAutOfUniqueExtension
            (standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
              hπ n)
            σ (standardLubinTatePrimitivePointInteger hπ n) -
          standardLubinTatePrimitivePointInteger hπ n) ≤
      ((Nat.card F.residueField ^ n : ℕ) : ℕ∞) := by
  obtain ⟨a, rfl⟩ :=
    standardLubinTateUnitParameterToGal_surjective F hπ n σ
  let representative :=
    standardLubinTateUnitParameterChosenRepresentative F n a
  have hnotDeep :
      representative ∉
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (n + 1) := by
    intro hdeep
    apply hne
    rw [standardLubinTateUnitParameterToGal_apply_primitivePointInteger]
    exact
      (standardLubinTatePrimitivePointIntegerAction_eq_self_iff_mem_higherPrincipalUnitGroup
        hπ n representative).2 hdeep
  have hsubne :
      (representative : F.valuationSubring) - 1 ≠ 0 := by
    intro hzero
    apply hnotDeep
    rw [CompleteDVF.higherPrincipalUnitGroup.mem_iff]
    simp [hzero]
  have hπirr : Irreducible π :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
      (F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ)
  obtain ⟨k, c, hsub⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      hsubne hπirr
  have hk : k ≤ n := by
    by_contra hkn
    apply hnotDeep
    exact
      (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
        hπ representative c k (n + 1) hsub).2 (by omega)
  have hkmem :
      representative ∈
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF k :=
    (mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
      hπ representative c k k hsub).2 le_rfl
  have hknot :
      representative ∉
        CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF (k + 1) := by
    rw [
      mem_higherPrincipalUnitGroup_iff_le_of_sub_eq_unit_mul_uniformizer_pow
        hπ representative c k (k + 1) hsub]
    omega
  have hval :=
    standardLubinTateUnitParameterToGal_displacement_addVal_of_chosenRepresentative_exactDepth
      F hπ n a k hkmem hknot hk
  rw [hval]
  exact_mod_cast
    Nat.pow_le_pow_right
      (Nat.zero_lt_one.trans Finite.one_lt_card) hk

end ParameterDisplacement

end AnalyticValuation

end LubinTate

end

end
