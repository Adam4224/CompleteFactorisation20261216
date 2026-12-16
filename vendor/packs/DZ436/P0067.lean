-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0043
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import DZ436.P0034
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCoreBase.ChoiceCountSystem
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Coordinate equations for basic-factor choices

This module derives the three coordinate and total-count equations satisfied by
a choice of the basic factors in `X + Y + XY`.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

/-- Basic-factor sequences with the three label counts forced by `q` and the
target exponent vector `e`. -/
noncomputable def formalLogOnePlusProductArgumentBasicFactorLabelCountChoices
    (q : ℕ) (e : Fin 2 →₀ ℕ) :
    Finset (ℕ →₀ (Fin 2 →₀ ℕ)) :=
  (formalLogOnePlusProductArgumentBasicFactorProductChoices q).filter
    (fun l =>
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 =
          q - e (1 : Fin 2) ∧
        formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 =
          q - e (0 : Fin 2) ∧
          formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 =
            e (0 : Fin 2) + e (1 : Fin 2) - q)

/--
Characterizes `l ∈ formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e` by the
equivalent condition `l ∈ formalLogOnePlusProductArgumentBasicFactorProductChoices q ∧
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 = q - e (1 : Fin 2) ∧
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 = q - e (0 : Fin 2) ∧
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 = e (0 : Fin 2) + e (1 : Fin 2) - q`.
-/
theorem mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)} :
    l ∈ formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e ↔
      l ∈ formalLogOnePlusProductArgumentBasicFactorProductChoices q ∧
        formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 =
            q - e (1 : Fin 2) ∧
          formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 =
            q - e (0 : Fin 2) ∧
            formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 =
              e (0 : Fin 2) + e (1 : Fin 2) - q := by
  classical
  simp [formalLogOnePlusProductArgumentBasicFactorLabelCountChoices]

/--
Establishes the identity `m (0 : Fin 2) = (if m = Finsupp.single (0 : Fin 2) 1 then 1 else 0) +
(if m = Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 then 1 else 0)`.
-/
theorem formalLogOnePlusProductArgumentBasicFactor_left_coord
    {m : Fin 2 →₀ ℕ}
    (hm : formalLogOnePlusProductArgumentBasicFactor m) :
    m (0 : Fin 2) =
      (if m = Finsupp.single (0 : Fin 2) 1 then 1 else 0) +
        (if m =
            Finsupp.single (0 : Fin 2) 1 +
              Finsupp.single (1 : Fin 2) 1
          then 1 else 0) := by
  rcases hm with hleft | hright | hmixed
  · simp [hleft]
  · have hrightLeft :
        Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (0 : Fin 2) 1 :=
      finsupp_fin_two_single_left_ne_single_right.symm
    simp [hright, hrightLeft]
  · have hmixedLeft :
        Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (0 : Fin 2) 1 :=
      finsupp_fin_two_single_left_ne_mixed.symm
    simp [hmixed, hmixedLeft]

/--
Establishes the identity `m (1 : Fin 2) = (if m = Finsupp.single (1 : Fin 2) 1 then 1 else 0) +
(if m = Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 then 1 else 0)`.
-/
theorem formalLogOnePlusProductArgumentBasicFactor_right_coord
    {m : Fin 2 →₀ ℕ}
    (hm : formalLogOnePlusProductArgumentBasicFactor m) :
    m (1 : Fin 2) =
      (if m = Finsupp.single (1 : Fin 2) 1 then 1 else 0) +
        (if m =
            Finsupp.single (0 : Fin 2) 1 +
              Finsupp.single (1 : Fin 2) 1
          then 1 else 0) := by
  rcases hm with hleft | hright | hmixed
  · simp [hleft, finsupp_fin_two_single_left_ne_single_right]
  · simp [hright]
  · have hmixedRight :
        Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (1 : Fin 2) 1 :=
      finsupp_fin_two_single_right_ne_mixed.symm
    simp [hmixed, hmixedRight]

/--
Establishes the identity `(if m = Finsupp.single (0 : Fin 2) 1 then 1 else 0) + (if m =
Finsupp.single (1 : Fin 2) 1 then 1 else 0) + (if m = Finsupp.single (0 : Fin 2) 1 +
Finsupp.single (1 : Fin 2) 1 then 1 else 0) = 1`.
-/
theorem formalLogOnePlusProductArgumentBasicFactor_total_indicator
    {m : Fin 2 →₀ ℕ}
    (hm : formalLogOnePlusProductArgumentBasicFactor m) :
    (if m = Finsupp.single (0 : Fin 2) 1 then 1 else 0) +
          (if m = Finsupp.single (1 : Fin 2) 1 then 1 else 0) +
        (if m =
            Finsupp.single (0 : Fin 2) 1 +
              Finsupp.single (1 : Fin 2) 1
          then 1 else 0) =
      1 := by
  rcases hm with hleft | hright | hmixed
  · simp [hleft, finsupp_fin_two_single_left_ne_single_right]
  · have hrightLeft :
        Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (0 : Fin 2) 1 :=
      finsupp_fin_two_single_left_ne_single_right.symm
    simp [hright, hrightLeft]
  · have hmixedLeft :
        Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (0 : Fin 2) 1 :=
      finsupp_fin_two_single_left_ne_mixed.symm
    have hmixedRight :
        Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (1 : Fin 2) 1 :=
      finsupp_fin_two_single_right_ne_mixed.symm
    simp [hmixed, hmixedLeft, hmixedRight]

/--
Establishes the identity `(∑ i ∈ Finset.range q, l i (0 : Fin 2)) =
formalLogOnePlusProductArgumentLeftChoiceCount q l +
formalLogOnePlusProductArgumentMixedChoiceCount q l`.
-/
theorem formalLogOnePlusProductArgument_leftCoord_sum_eq_choiceCounts
    {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    (∑ i ∈ Finset.range q, l i (0 : Fin 2)) =
      formalLogOnePlusProductArgumentLeftChoiceCount q l +
        formalLogOnePlusProductArgumentMixedChoiceCount q l := by
  rw [formalLogOnePlusProductArgumentLeftChoiceCount,
    formalLogOnePlusProductArgumentMixedChoiceCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact formalLogOnePlusProductArgumentBasicFactor_left_coord (hbasic i hi)

/--
Establishes the identity `(∑ i ∈ Finset.range q, l i (1 : Fin 2)) =
formalLogOnePlusProductArgumentRightChoiceCount q l +
formalLogOnePlusProductArgumentMixedChoiceCount q l`.
-/
theorem formalLogOnePlusProductArgument_rightCoord_sum_eq_choiceCounts
    {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    (∑ i ∈ Finset.range q, l i (1 : Fin 2)) =
      formalLogOnePlusProductArgumentRightChoiceCount q l +
        formalLogOnePlusProductArgumentMixedChoiceCount q l := by
  rw [formalLogOnePlusProductArgumentRightChoiceCount,
    formalLogOnePlusProductArgumentMixedChoiceCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact formalLogOnePlusProductArgumentBasicFactor_right_coord (hbasic i hi)

/--
Establishes the identity `formalLogOnePlusProductArgumentLeftChoiceCount q l +
formalLogOnePlusProductArgumentRightChoiceCount q l +
formalLogOnePlusProductArgumentMixedChoiceCount q l = q`.
-/
theorem formalLogOnePlusProductArgument_totalChoiceCount_eq
    {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l +
        formalLogOnePlusProductArgumentRightChoiceCount q l +
      formalLogOnePlusProductArgumentMixedChoiceCount q l =
    q := by
  rw [formalLogOnePlusProductArgumentLeftChoiceCount,
    formalLogOnePlusProductArgumentRightChoiceCount,
    formalLogOnePlusProductArgumentMixedChoiceCount,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    (∑ i ∈ Finset.range q,
        (((if l i = Finsupp.single (0 : Fin 2) 1 then 1 else 0) +
            (if l i = Finsupp.single (1 : Fin 2) 1 then 1 else 0)) +
          (if l i =
              Finsupp.single (0 : Fin 2) 1 +
                Finsupp.single (1 : Fin 2) 1
          then 1 else 0))) =
        (∑ i ∈ Finset.range q, (1 : ℕ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact formalLogOnePlusProductArgumentBasicFactor_total_indicator
        (hbasic i hi)
    _ = q := by simp

/--
Establishes the identity `formalLogOnePlusProductArgumentLeftChoiceCount q l +
formalLogOnePlusProductArgumentMixedChoiceCount q l = e (0 : Fin 2)`.
-/
theorem formalLogOnePlusProductArgument_choiceCounts_left_add_mixed_eq
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l +
      formalLogOnePlusProductArgumentMixedChoiceCount q l =
        e (0 : Fin 2) := by
  rw [← formalLogOnePlusProductArgument_leftCoord_sum_eq_choiceCounts hbasic]
  have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
  simpa [Finsupp.finsetSum_apply] using
    congrArg (fun m : Fin 2 →₀ ℕ => m (0 : Fin 2)) hsum

/--
Establishes the identity `formalLogOnePlusProductArgumentRightChoiceCount q l +
formalLogOnePlusProductArgumentMixedChoiceCount q l = e (1 : Fin 2)`.
-/
theorem formalLogOnePlusProductArgument_choiceCounts_right_add_mixed_eq
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentRightChoiceCount q l +
      formalLogOnePlusProductArgumentMixedChoiceCount q l =
        e (1 : Fin 2) := by
  rw [← formalLogOnePlusProductArgument_rightCoord_sum_eq_choiceCounts hbasic]
  have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
  simpa [Finsupp.finsetSum_apply] using
    congrArg (fun m : Fin 2 →₀ ℕ => m (1 : Fin 2)) hsum

/--
Establishes the identity `formalLogOnePlusProductArgumentLeftChoiceCount q l +
formalLogOnePlusProductArgumentMixedChoiceCount q l = e (0 : Fin 2) ∧
formalLogOnePlusProductArgumentRightChoiceCount q l +
formalLogOnePlusProductArgumentMixedChoiceCount q l = e (1 : Fin 2) ∧
formalLogOnePlusProductArgumentLeftChoiceCount q l +
formalLogOnePlusProductArgumentRightChoiceCount q l +
formalLogOnePlusProductArgumentMixedChoiceCount q l = q`.
-/
theorem formalLogOnePlusProductArgument_choiceCounts_system
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l =
        e (0 : Fin 2) ∧
      formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l =
        e (1 : Fin 2) ∧
      formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l =
        q := by
  exact
    ⟨formalLogOnePlusProductArgument_choiceCounts_left_add_mixed_eq
        hl hbasic,
      formalLogOnePlusProductArgument_choiceCounts_right_add_mixed_eq
        hl hbasic,
      formalLogOnePlusProductArgument_totalChoiceCount_eq hbasic⟩


end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCoreBase.ExplicitChoiceCounts
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Explicit counts for basic-factor choices

This module solves the coordinate-count system and relates its solution to the
label-count and multinomial choice spaces.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

/--
Establishes the identity `q + formalLogOnePlusProductArgumentMixedChoiceCount q l = e (0 : Fin 2)
+ e (1 : Fin 2)`.
-/
theorem formalLogOnePlusProductArgument_choiceCounts_total_add_mixed_eq_coord_sum
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    q + formalLogOnePlusProductArgumentMixedChoiceCount q l =
      e (0 : Fin 2) + e (1 : Fin 2) := by
  rcases formalLogOnePlusProductArgument_choiceCounts_system
      hl hbasic with ⟨hleft, hright, htotal⟩
  calc
    q + formalLogOnePlusProductArgumentMixedChoiceCount q l =
        (formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
            formalLogOnePlusProductArgumentMixedChoiceCount q l := by
      exact (congrArg
        (fun t : ℕ => t + formalLogOnePlusProductArgumentMixedChoiceCount q l)
        htotal).symm
    _ =
        (formalLogOnePlusProductArgumentLeftChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
        (formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) := by
      simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    _ = e (0 : Fin 2) + e (1 : Fin 2) := by
      rw [hleft, hright]

/-- Proves the bound `q ≤ e (0 : Fin 2) + e (1 : Fin 2)`. -/
theorem formalLogOnePlusProductArgument_choiceCounts_q_le_coord_sum
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    q ≤ e (0 : Fin 2) + e (1 : Fin 2) := by
  have hsum :=
    formalLogOnePlusProductArgument_choiceCounts_total_add_mixed_eq_coord_sum
      hl hbasic
  exact Nat.le.intro hsum

/--
Establishes the identity `formalLogOnePlusProductArgumentMixedChoiceCount q l = e (0 : Fin 2) + e
(1 : Fin 2) - q`.
-/
theorem formalLogOnePlusProductArgument_mixedChoiceCount_eq_coord_sum_sub_q
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentMixedChoiceCount q l =
      e (0 : Fin 2) + e (1 : Fin 2) - q := by
  have hsum :=
    formalLogOnePlusProductArgument_choiceCounts_total_add_mixed_eq_coord_sum
      hl hbasic
  calc
    formalLogOnePlusProductArgumentMixedChoiceCount q l =
        q + formalLogOnePlusProductArgumentMixedChoiceCount q l - q := by
      rw [Nat.add_sub_cancel_left]
    _ = e (0 : Fin 2) + e (1 : Fin 2) - q := by
      rw [hsum]

/--
Establishes the identity `formalLogOnePlusProductArgumentLeftChoiceCount q l = q - e (1 : Fin 2)`.
-/
theorem formalLogOnePlusProductArgument_leftChoiceCount_eq_q_sub_right_coord
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l =
      q - e (1 : Fin 2) := by
  rcases formalLogOnePlusProductArgument_choiceCounts_system
      hl hbasic with ⟨_hleft, hright, htotal⟩
  have hq :
      e (1 : Fin 2) +
          formalLogOnePlusProductArgumentLeftChoiceCount q l =
        q := by
    calc
      e (1 : Fin 2) +
          formalLogOnePlusProductArgumentLeftChoiceCount q l =
        (formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
            formalLogOnePlusProductArgumentLeftChoiceCount q l := by
        rw [hright]
      _ =
        formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l := by
        simp only [Nat.add_left_comm, Nat.add_comm]
      _ = q := htotal
  calc
    formalLogOnePlusProductArgumentLeftChoiceCount q l =
        e (1 : Fin 2) +
            formalLogOnePlusProductArgumentLeftChoiceCount q l -
          e (1 : Fin 2) := by
      rw [Nat.add_sub_cancel_left]
    _ = q - e (1 : Fin 2) := by
      rw [hq]

/--
Establishes the identity `formalLogOnePlusProductArgumentRightChoiceCount q l = q - e (0 : Fin
2)`.
-/
theorem formalLogOnePlusProductArgument_rightChoiceCount_eq_q_sub_left_coord
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentRightChoiceCount q l =
      q - e (0 : Fin 2) := by
  rcases formalLogOnePlusProductArgument_choiceCounts_system
      hl hbasic with ⟨hleft, _hright, htotal⟩
  have hq :
      e (0 : Fin 2) +
          formalLogOnePlusProductArgumentRightChoiceCount q l =
        q := by
    calc
      e (0 : Fin 2) +
          formalLogOnePlusProductArgumentRightChoiceCount q l =
        (formalLogOnePlusProductArgumentLeftChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
            formalLogOnePlusProductArgumentRightChoiceCount q l := by
        rw [hleft]
      _ =
        formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l := by
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ = q := htotal
  calc
    formalLogOnePlusProductArgumentRightChoiceCount q l =
        e (0 : Fin 2) +
            formalLogOnePlusProductArgumentRightChoiceCount q l -
          e (0 : Fin 2) := by
      rw [Nat.add_sub_cancel_left]
    _ = q - e (0 : Fin 2) := by
      rw [hq]

/--
Establishes the identity `formalLogOnePlusProductArgumentLeftChoiceCount q l = q - e (1 : Fin 2) ∧
formalLogOnePlusProductArgumentRightChoiceCount q l = q - e (0 : Fin 2) ∧
formalLogOnePlusProductArgumentMixedChoiceCount q l = e (0 : Fin 2) + e (1 : Fin 2) - q`.
-/
theorem formalLogOnePlusProductArgument_choiceCounts_explicit
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l =
          q - e (1 : Fin 2) ∧
      formalLogOnePlusProductArgumentRightChoiceCount q l =
          q - e (0 : Fin 2) ∧
        formalLogOnePlusProductArgumentMixedChoiceCount q l =
          e (0 : Fin 2) + e (1 : Fin 2) - q := by
  exact
    ⟨formalLogOnePlusProductArgument_leftChoiceCount_eq_q_sub_right_coord
        hl hbasic,
      formalLogOnePlusProductArgument_rightChoiceCount_eq_q_sub_left_coord
        hl hbasic,
      formalLogOnePlusProductArgument_mixedChoiceCount_eq_coord_sum_sub_q
        hl hbasic⟩

/--
Establishes the identity `formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 = q - e (1 :
Fin 2) ∧ formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 = q - e (0 : Fin 2) ∧
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 = e (0 : Fin 2) + e (1 : Fin 2) - q`.
-/
theorem formalLogOnePlusProductArgument_labelCounts_explicit
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 =
          q - e (1 : Fin 2) ∧
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 =
          q - e (0 : Fin 2) ∧
        formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 =
          e (0 : Fin 2) + e (1 : Fin 2) - q := by
  rcases formalLogOnePlusProductArgument_choiceCounts_explicit
      hl hbasic with ⟨hleft, hright, hmixed⟩
  exact
    ⟨by
      rw [← formalLogOnePlusProductArgument_leftChoiceCount_eq_labelCount_zero]
      exact hleft,
    by
      rw [← formalLogOnePlusProductArgument_rightChoiceCount_eq_labelCount_one]
      exact hright,
    by
      rw [←
        formalLogOnePlusProductArgument_mixedChoiceCount_eq_labelCount_two
          hbasic]
      exact hmixed⟩

/--
Establishes the identity `formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 = q - e (1 :
Fin 2) ∧ formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 = q - e (0 : Fin 2) ∧
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 = e (0 : Fin 2) + e (1 : Fin 2) - q`.
-/
theorem formalLogOnePlusProductArgumentBasicFactorChoices_labelCounts_explicit
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ formalLogOnePlusProductArgumentBasicFactorChoices q e) :
    formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 =
          q - e (1 : Fin 2) ∧
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 =
          q - e (0 : Fin 2) ∧
        formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 =
          e (0 : Fin 2) + e (1 : Fin 2) - q := by
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  exact formalLogOnePlusProductArgument_labelCounts_explicit hl.1 hl.2

/-- Every basic-factor choice satisfies the corresponding three label-count constraints. -/
theorem formalLogOnePlusProductArgumentBasicFactorChoices_subset_labelCountChoices
    (q : ℕ) (e : Fin 2 →₀ ℕ) :
    formalLogOnePlusProductArgumentBasicFactorChoices q e ⊆
      formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e := by
  intro l hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices]
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  have hprod :
      l ∈ formalLogOnePlusProductArgumentBasicFactorProductChoices q := by
    rw [mem_formalLogOnePlusProductArgumentBasicFactorProductChoices]
    exact ⟨(Finset.mem_finsuppAntidiag.mp hl.1).2, hl.2⟩
  exact
    ⟨hprod,
      formalLogOnePlusProductArgument_labelCounts_explicit hl.1 hl.2⟩

/--
Proves the bound `(formalLogOnePlusProductArgumentBasicFactorChoices q e).card ≤
(formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e).card`.
-/
theorem formalLogOnePlusProductArgumentBasicFactorChoices_card_le_labelCountChoices
    (q : ℕ) (e : Fin 2 →₀ ℕ) :
    (formalLogOnePlusProductArgumentBasicFactorChoices q e).card ≤
      (formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e).card :=
  Finset.card_le_card
    (formalLogOnePlusProductArgumentBasicFactorChoices_subset_labelCountChoices
      q e)


end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCoreBase.ChoicePositions
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Realizing formal-product choices by position sets

This module constructs a basic-factor choice from its mixed and left position
sets and proves the resulting position-count formulas.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

/-- The left basic exponent vector. -/
noncomputable def formalLogOnePlusProductArgumentBasicFactorLeft :
    Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) 1

/-- The right basic exponent vector. -/
noncomputable def formalLogOnePlusProductArgumentBasicFactorRight :
    Fin 2 →₀ ℕ :=
  Finsupp.single (1 : Fin 2) 1

/-- The mixed basic exponent vector. -/
noncomputable def formalLogOnePlusProductArgumentBasicFactorMixed :
    Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1

/--
Characterizes `formalLogOnePlusProductArgumentBasicFactorLabel m = (2 : Fin 3)` by the equivalent
condition `m = formalLogOnePlusProductArgumentBasicFactorMixed`.
-/
theorem formalLogOnePlusProductArgumentBasicFactorLabel_eq_two_iff_of_basic
    {m : Fin 2 →₀ ℕ}
    (hm : formalLogOnePlusProductArgumentBasicFactor m) :
    formalLogOnePlusProductArgumentBasicFactorLabel m = (2 : Fin 3) ↔
      m = formalLogOnePlusProductArgumentBasicFactorMixed := by
  constructor
  · intro h
    rcases hm with hleft | hright | hmixed
    · simp [hleft] at h
    · simp [hright] at h
    · simpa [formalLogOnePlusProductArgumentBasicFactorMixed] using hmixed
  · intro h
    simp [h, formalLogOnePlusProductArgumentBasicFactorMixed]

/-- The basic-factor sequence with mixed positions `M`, left positions `L`,
and right factors in every remaining position below `q`. -/
noncomputable def formalLogOnePlusProductArgumentChoiceFromMixedLeft
    (q : ℕ) (M L : Finset ℕ) : ℕ →₀ (Fin 2 →₀ ℕ) :=
  Finsupp.onFinset (Finset.range q)
    (fun i =>
      if i ∈ Finset.range q then
        if i ∈ M then formalLogOnePlusProductArgumentBasicFactorMixed
        else if i ∈ L then formalLogOnePlusProductArgumentBasicFactorLeft
        else formalLogOnePlusProductArgumentBasicFactorRight
      else 0)
    (by
      intro i hi
      by_cases hq : i ∈ Finset.range q
      · exact hq
      · simp [hq] at hi)

/--
Establishes the identity `formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i = if i ∈ M
then formalLogOnePlusProductArgumentBasicFactorMixed else if i ∈ L then
formalLogOnePlusProductArgumentBasicFactorLeft else
formalLogOnePlusProductArgumentBasicFactorRight`.
-/
@[simp] theorem formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem
    {q : ℕ} {M L : Finset ℕ} {i : ℕ} (hi : i ∈ Finset.range q) :
    formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i =
      if i ∈ M then formalLogOnePlusProductArgumentBasicFactorMixed
      else if i ∈ L then formalLogOnePlusProductArgumentBasicFactorLeft
      else formalLogOnePlusProductArgumentBasicFactorRight := by
  have hlt : i < q := Finset.mem_range.mp hi
  simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft, hlt]

/-- Establishes the identity `formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i = 0`. -/
@[simp] theorem formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_not_mem
    {q : ℕ} {M L : Finset ℕ} {i : ℕ} (hi : i ∉ Finset.range q) :
    formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i = 0 := by
  have hle : q ≤ i := by simpa [Finset.mem_range] using hi
  simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft, hle]

/-- Positions below `q` at which `l` has the mixed-factor label. -/
noncomputable def formalLogOnePlusProductArgumentMixedPositions
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : Finset ℕ :=
  (Finset.range q).filter fun i =>
    formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (2 : Fin 3)

/-- Positions below `q` at which `l` has the left-factor label. -/
noncomputable def formalLogOnePlusProductArgumentLeftPositions
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : Finset ℕ :=
  (Finset.range q).filter fun i =>
    formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (0 : Fin 3)

/-- Positions below `q` at which `l` has the right-factor label. -/
noncomputable def formalLogOnePlusProductArgumentRightPositions
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : Finset ℕ :=
  (Finset.range q).filter fun i =>
    formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (1 : Fin 3)

/--
Establishes the identity `(formalLogOnePlusProductArgumentMixedPositions q l).card =
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2`.
-/
theorem formalLogOnePlusProductArgumentMixedPositions_card
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    (formalLogOnePlusProductArgumentMixedPositions q l).card =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 := by
  simp [formalLogOnePlusProductArgumentMixedPositions,
    formalLogOnePlusProductArgumentBasicFactorLabelCount, Finset.sum_boole]

/--
Establishes the identity `(formalLogOnePlusProductArgumentLeftPositions q l).card =
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0`.
-/
theorem formalLogOnePlusProductArgumentLeftPositions_card
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    (formalLogOnePlusProductArgumentLeftPositions q l).card =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 := by
  simp [formalLogOnePlusProductArgumentLeftPositions,
    formalLogOnePlusProductArgumentBasicFactorLabelCount, Finset.sum_boole]

/--
Establishes the identity `(formalLogOnePlusProductArgumentRightPositions q l).card =
formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1`.
-/
theorem formalLogOnePlusProductArgumentRightPositions_card
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    (formalLogOnePlusProductArgumentRightPositions q l).card =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 := by
  simp [formalLogOnePlusProductArgumentRightPositions,
    formalLogOnePlusProductArgumentBasicFactorLabelCount, Finset.sum_boole]

/--
Establishes the identity `formalLogOnePlusProductArgumentMixedPositions q
(formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = M`.
-/
theorem formalLogOnePlusProductArgumentMixedPositions_choiceFromMixedLeft
    {q : ℕ} {M L : Finset ℕ} (hM : M ⊆ Finset.range q) :
    formalLogOnePlusProductArgumentMixedPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = M := by
  ext i
  constructor
  · intro hi
    have hq : i ∈ Finset.range q := (Finset.mem_filter.mp hi).1
    have hlabel :
        formalLogOnePlusProductArgumentBasicFactorLabel
            (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i) =
          (2 : Fin 3) :=
      (Finset.mem_filter.mp hi).2
    by_cases hMi : i ∈ M
    · exact hMi
    · by_cases hLi : i ∈ L
      · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
          hMi, hLi, formalLogOnePlusProductArgumentBasicFactorLeft] at hlabel
      · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
          hMi, hLi, formalLogOnePlusProductArgumentBasicFactorRight] at hlabel
  · intro hMi
    have hq : i ∈ Finset.range q := hM hMi
    simp [formalLogOnePlusProductArgumentMixedPositions, hq, hMi,
      formalLogOnePlusProductArgumentBasicFactorMixed]

/--
Establishes the identity `formalLogOnePlusProductArgumentLeftPositions q
(formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = L`.
-/
theorem formalLogOnePlusProductArgumentLeftPositions_choiceFromMixedLeft
    {q : ℕ} {M L : Finset ℕ} (hL : L ⊆ Finset.range q \ M) :
    formalLogOnePlusProductArgumentLeftPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = L := by
  ext i
  constructor
  · intro hi
    have hq : i ∈ Finset.range q := (Finset.mem_filter.mp hi).1
    have hlabel :
        formalLogOnePlusProductArgumentBasicFactorLabel
            (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i) =
          (0 : Fin 3) :=
      (Finset.mem_filter.mp hi).2
    by_cases hMi : i ∈ M
    · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
        hMi, formalLogOnePlusProductArgumentBasicFactorMixed] at hlabel
    · by_cases hLi : i ∈ L
      · exact hLi
      · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
          hMi, hLi, formalLogOnePlusProductArgumentBasicFactorRight] at hlabel
  · intro hLi
    have hq : i ∈ Finset.range q := (Finset.mem_sdiff.mp (hL hLi)).1
    have hMi : i ∉ M := (Finset.mem_sdiff.mp (hL hLi)).2
    simp [formalLogOnePlusProductArgumentLeftPositions, hq, hMi, hLi,
      formalLogOnePlusProductArgumentBasicFactorLeft]

/--
Establishes the identity `formalLogOnePlusProductArgumentRightPositions q
(formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = Finset.range q \ (M ∪ L)`.
-/
theorem formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft
    {q : ℕ} {M L : Finset ℕ} (hL : L ⊆ Finset.range q \ M) :
    formalLogOnePlusProductArgumentRightPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) =
      Finset.range q \ (M ∪ L) := by
  ext i
  constructor
  · intro hi
    rw [Finset.mem_sdiff]
    have hq : i ∈ Finset.range q := (Finset.mem_filter.mp hi).1
    have hlabel :
        formalLogOnePlusProductArgumentBasicFactorLabel
            (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i) =
          (1 : Fin 3) :=
      (Finset.mem_filter.mp hi).2
    refine ⟨hq, ?_⟩
    rw [Finset.mem_union]
    intro hML
    rcases hML with hMi | hLi
    · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
        hMi, formalLogOnePlusProductArgumentBasicFactorMixed] at hlabel
    · have hMi : i ∉ M := (Finset.mem_sdiff.mp (hL hLi)).2
      simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
        hMi, hLi, formalLogOnePlusProductArgumentBasicFactorLeft] at hlabel
  · intro hi
    rw [Finset.mem_sdiff] at hi
    rcases hi with ⟨hq, hnot⟩
    have hMi : i ∉ M := by
      intro h
      exact hnot (Finset.mem_union_left L h)
    have hLi : i ∉ L := by
      intro h
      exact hnot (Finset.mem_union_right M h)
    simp [formalLogOnePlusProductArgumentRightPositions, hq, hMi, hLi,
      formalLogOnePlusProductArgumentBasicFactorRight]

/--
Establishes the identity `(formalLogOnePlusProductArgumentRightPositions q
(formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L)).card = q - a`.
-/
theorem formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft_card
    {q a b : ℕ} {M L : Finset ℕ}
    (hMsub : M ⊆ Finset.range q) (hMcard : M.card = a + b - q)
    (hLsub : L ⊆ Finset.range q \ M) (hLcard : L.card = q - b)
    (hleft : a ≤ q) (hright : b ≤ q) (hsum : q ≤ a + b) :
    (formalLogOnePlusProductArgumentRightPositions q
      (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L)).card =
        q - a := by
  rw [formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft hLsub]
  have hLrange : L ⊆ Finset.range q := fun i hi =>
    (Finset.mem_sdiff.mp (hLsub hi)).1
  have hdisj : Disjoint M L := by
    rw [Finset.disjoint_left]
    intro i hMi hLi
    exact (Finset.mem_sdiff.mp (hLsub hLi)).2 hMi
  have hunionSub : M ∪ L ⊆ Finset.range q := by
    intro i hi
    rcases Finset.mem_union.mp hi with hMi | hLi
    · exact hMsub hMi
    · exact hLrange hLi
  rw [Finset.card_sdiff_of_subset hunionSub, Finset.card_range]
  rw [Finset.card_union_of_disjoint hdisj, hMcard, hLcard]
  omega


end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCore
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology

/-!
# Choice-count combinatorics for the formal logarithm product

This module completes the formal logarithm core by identifying the basic-factor
choices with pairs of finite position sets and evaluating their cardinality.
The formal-series identities and the underlying position calculus live in
`FormalCoreBase`.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

universe u

open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

/-- Defines `formalLogOnePlusProductArgumentMixedLeftChoices`. -/
noncomputable def formalLogOnePlusProductArgumentMixedLeftChoices
    (q a b : ℕ) : Finset (Σ _ : Finset ℕ, Finset ℕ) :=
  ((Finset.range q).powersetCard (a + b - q)).sigma fun M =>
    ((Finset.range q \ M).powersetCard (q - b))

/--
Establishes the identity `(formalLogOnePlusProductArgumentMixedLeftChoices q a b).card =
Nat.choose q (a + b - q) * Nat.choose (q - (a + b - q)) (q - b)`.
-/
theorem formalLogOnePlusProductArgumentMixedLeftChoices_card
    (q a b : ℕ) :
    (formalLogOnePlusProductArgumentMixedLeftChoices q a b).card =
      Nat.choose q (a + b - q) *
        Nat.choose (q - (a + b - q)) (q - b) := by
  classical
  rw [formalLogOnePlusProductArgumentMixedLeftChoices, Finset.card_sigma]
  calc
    (∑ M ∈ (Finset.range q).powersetCard (a + b - q),
        ((Finset.range q \ M).powersetCard (q - b)).card)
        = ∑ M ∈ (Finset.range q).powersetCard (a + b - q),
            Nat.choose (q - (a + b - q)) (q - b) := by
          apply Finset.sum_congr rfl
          intro M hM
          rw [Finset.card_powersetCard]
          have hsub : M ⊆ Finset.range q :=
            (Finset.mem_powersetCard.mp hM).1
          have hcard : M.card = a + b - q :=
            (Finset.mem_powersetCard.mp hM).2
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
    _ = Nat.choose q (a + b - q) *
          Nat.choose (q - (a + b - q)) (q - b) := by
          rw [Finset.sum_const]
          simp [Finset.card_powersetCard]

/--
Establishes the membership statement `(⟨formalLogOnePlusProductArgumentMixedPositions q l,
formalLogOnePlusProductArgumentLeftPositions q l⟩ : Σ _ : Finset ℕ, Finset ℕ) ∈
formalLogOnePlusProductArgumentMixedLeftChoices q (e (0 : Fin 2)) (e (1 : Fin 2))`.
-/
theorem formalLogOnePlusProductArgument_toMixedLeft_mem
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl :
      l ∈ formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e) :
    (⟨formalLogOnePlusProductArgumentMixedPositions q l,
        formalLogOnePlusProductArgumentLeftPositions q l⟩ :
      Σ _ : Finset ℕ, Finset ℕ) ∈
      formalLogOnePlusProductArgumentMixedLeftChoices q
        (e (0 : Fin 2)) (e (1 : Fin 2)) := by
  rw [mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices] at hl
  rcases hl with ⟨_hprod, hlabel0, _hlabel1, hlabel2⟩
  rw [formalLogOnePlusProductArgumentMixedLeftChoices, Finset.mem_sigma]
  constructor
  · rw [Finset.mem_powersetCard]
    exact
      ⟨fun i hi => (Finset.mem_filter.mp hi).1,
        by
          rw [formalLogOnePlusProductArgumentMixedPositions_card, hlabel2]⟩
  · rw [Finset.mem_powersetCard]
    constructor
    · intro i hi
      rw [Finset.mem_sdiff]
      constructor
      · exact (Finset.mem_filter.mp hi).1
      · intro hmix
        have h0 :
            formalLogOnePlusProductArgumentBasicFactorLabel (l i) =
              (0 : Fin 3) :=
          (Finset.mem_filter.mp hi).2
        have h2 :
            formalLogOnePlusProductArgumentBasicFactorLabel (l i) =
              (2 : Fin 3) :=
          (Finset.mem_filter.mp hmix).2
        omega
    · rw [formalLogOnePlusProductArgumentLeftPositions_card, hlabel0]

/--
Establishes the membership statement `formalLogOnePlusProductArgumentChoiceFromMixedLeft q P.1 P.2
∈ formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e`.
-/
theorem formalLogOnePlusProductArgument_fromMixedLeft_mem
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    {P : Σ _ : Finset ℕ, Finset ℕ}
    (hleft : e (0 : Fin 2) ≤ q) (hright : e (1 : Fin 2) ≤ q)
    (hsum : q ≤ e (0 : Fin 2) + e (1 : Fin 2))
    (hP :
      P ∈ formalLogOnePlusProductArgumentMixedLeftChoices q
        (e (0 : Fin 2)) (e (1 : Fin 2))) :
    formalLogOnePlusProductArgumentChoiceFromMixedLeft q P.1 P.2 ∈
      formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e := by
  rw [formalLogOnePlusProductArgumentMixedLeftChoices, Finset.mem_sigma] at hP
  rcases hP with ⟨hMmem, hLmem⟩
  rw [Finset.mem_powersetCard] at hMmem hLmem
  rcases hMmem with ⟨hMsub, hMcard⟩
  rcases hLmem with ⟨hLsub, hLcard⟩
  rw [mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_formalLogOnePlusProductArgumentBasicFactorProductChoices]
    refine ⟨?_, ?_⟩
    · exact Finsupp.support_onFinset_subset
    · intro i hi
      by_cases hMi : i ∈ P.1
      · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
          hMi, formalLogOnePlusProductArgumentBasicFactorMixed,
          formalLogOnePlusProductArgumentBasicFactor]
      · by_cases hLi : i ∈ P.2
        · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
            hMi, hLi, formalLogOnePlusProductArgumentBasicFactorLeft,
            formalLogOnePlusProductArgumentBasicFactor]
        · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
            hMi, hLi, formalLogOnePlusProductArgumentBasicFactorRight,
            formalLogOnePlusProductArgumentBasicFactor]
  · rw [← formalLogOnePlusProductArgumentLeftPositions_card,
      formalLogOnePlusProductArgumentLeftPositions_choiceFromMixedLeft hLsub,
      hLcard]
  · rw [← formalLogOnePlusProductArgumentRightPositions_card]
    exact
      formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft_card
        hMsub hMcard hLsub hLcard hleft hright hsum
  · rw [← formalLogOnePlusProductArgumentMixedPositions_card,
      formalLogOnePlusProductArgumentMixedPositions_choiceFromMixedLeft hMsub,
      hMcard]

/--
Establishes the identity `formalLogOnePlusProductArgumentChoiceFromMixedLeft q
(formalLogOnePlusProductArgumentMixedPositions q l) (formalLogOnePlusProductArgumentLeftPositions
q l) = l`.
-/
theorem formalLogOnePlusProductArgument_from_to_choice
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl :
      l ∈ formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e) :
    formalLogOnePlusProductArgumentChoiceFromMixedLeft q
      (formalLogOnePlusProductArgumentMixedPositions q l)
      (formalLogOnePlusProductArgumentLeftPositions q l) = l := by
  rw [mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices] at hl
  rcases hl with ⟨hprod, _h0, _h1, _h2⟩
  rw [mem_formalLogOnePlusProductArgumentBasicFactorProductChoices] at hprod
  rcases hprod with ⟨hsupp, hbasic⟩
  ext i a
  by_cases hi : i ∈ Finset.range q
  · have hb := hbasic i hi
    by_cases h2 :
        formalLogOnePlusProductArgumentBasicFactorLabel (l i) =
          (2 : Fin 3)
    · have hmixed :
          l i = formalLogOnePlusProductArgumentBasicFactorMixed :=
        (formalLogOnePlusProductArgumentBasicFactorLabel_eq_two_iff_of_basic
          hb).1 h2
      simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
        formalLogOnePlusProductArgumentMixedPositions,
        formalLogOnePlusProductArgumentLeftPositions, hi, hmixed,
        formalLogOnePlusProductArgumentBasicFactorMixed]
    · by_cases h0 :
        formalLogOnePlusProductArgumentBasicFactorLabel (l i) =
          (0 : Fin 3)
      · have hleft :
            l i = formalLogOnePlusProductArgumentBasicFactorLeft := by
          simpa [formalLogOnePlusProductArgumentBasicFactorLeft] using
            (formalLogOnePlusProductArgumentBasicFactorLabel_eq_zero.1 h0)
        simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
          formalLogOnePlusProductArgumentMixedPositions,
          formalLogOnePlusProductArgumentLeftPositions, hi, hleft,
          formalLogOnePlusProductArgumentBasicFactorLeft]
      · have h1 :
          formalLogOnePlusProductArgumentBasicFactorLabel (l i) =
            (1 : Fin 3) := by
          generalize hlabel :
            formalLogOnePlusProductArgumentBasicFactorLabel (l i) = j
          fin_cases j
          · exact False.elim (h0 hlabel)
          · rfl
          · exact False.elim (h2 hlabel)
        have hright :
            l i = formalLogOnePlusProductArgumentBasicFactorRight := by
          simpa [formalLogOnePlusProductArgumentBasicFactorRight] using
            (formalLogOnePlusProductArgumentBasicFactorLabel_eq_one.1 h1)
        simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
          formalLogOnePlusProductArgumentMixedPositions,
          formalLogOnePlusProductArgumentLeftPositions, hi, hright,
          formalLogOnePlusProductArgumentBasicFactorRight]
  · have hli : l i = 0 := by
      exact Finsupp.notMem_support_iff.mp (fun hsup => hi (hsupp hsup))
    simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_not_mem hi,
      hli]

/--
Establishes the identity `(⟨formalLogOnePlusProductArgumentMixedPositions q
(formalLogOnePlusProductArgumentChoiceFromMixedLeft q P.1 P.2),
formalLogOnePlusProductArgumentLeftPositions q (formalLogOnePlusProductArgumentChoiceFromMixedLeft
q P.1 P.2)⟩ : Σ _ : Finset ℕ, Finset ℕ) = P`.
-/
theorem formalLogOnePlusProductArgument_to_from_pair
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    {P : Σ _ : Finset ℕ, Finset ℕ}
    (hP :
      P ∈ formalLogOnePlusProductArgumentMixedLeftChoices q
        (e (0 : Fin 2)) (e (1 : Fin 2))) :
    (⟨formalLogOnePlusProductArgumentMixedPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q P.1 P.2),
      formalLogOnePlusProductArgumentLeftPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q P.1 P.2)⟩ :
      Σ _ : Finset ℕ, Finset ℕ) = P := by
  rw [formalLogOnePlusProductArgumentMixedLeftChoices, Finset.mem_sigma] at hP
  rcases P with ⟨M, L⟩
  rcases hP with ⟨hMmem, hLmem⟩
  rw [Finset.mem_powersetCard] at hMmem hLmem
  rcases hMmem with ⟨hMsub, _hMcard⟩
  rcases hLmem with ⟨hLsub, _hLcard⟩
  simp [formalLogOnePlusProductArgumentMixedPositions_choiceFromMixedLeft hMsub,
    formalLogOnePlusProductArgumentLeftPositions_choiceFromMixedLeft hLsub]

/--
Establishes the identity `(formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e).card =
(formalLogOnePlusProductArgumentMixedLeftChoices q (e (0 : Fin 2)) (e (1 : Fin 2))).card`.
-/
theorem formalLogOnePlusProductArgumentBasicFactorLabelCountChoices_card_eq_mixedLeftChoices_card
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hleft : e (0 : Fin 2) ≤ q) (hright : e (1 : Fin 2) ≤ q)
    (hsum : q ≤ e (0 : Fin 2) + e (1 : Fin 2)) :
    (formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e).card =
      (formalLogOnePlusProductArgumentMixedLeftChoices q
        (e (0 : Fin 2)) (e (1 : Fin 2))).card := by
  refine Finset.card_bij'
    (fun l _ =>
      (⟨formalLogOnePlusProductArgumentMixedPositions q l,
        formalLogOnePlusProductArgumentLeftPositions q l⟩ :
        Σ _ : Finset ℕ, Finset ℕ))
    (fun P _ => formalLogOnePlusProductArgumentChoiceFromMixedLeft q P.1 P.2)
    ?_ ?_ ?_ ?_
  · intro l hl
    exact formalLogOnePlusProductArgument_toMixedLeft_mem hl
  · intro P hP
    exact formalLogOnePlusProductArgument_fromMixedLeft_mem
      hleft hright hsum hP
  · intro l hl
    exact formalLogOnePlusProductArgument_from_to_choice hl
  · intro P hP
    exact formalLogOnePlusProductArgument_to_from_pair hP

/-- Under the coordinate bounds, every label-count choice is a valid basic-factor choice. -/
theorem formalLogOnePlusProductArgumentBasicFactorLabelCountChoices_subset_choices
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hleft : e (0 : Fin 2) ≤ q) (hright : e (1 : Fin 2) ≤ q)
    (hsum : q ≤ e (0 : Fin 2) + e (1 : Fin 2)) :
    formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e ⊆
      formalLogOnePlusProductArgumentBasicFactorChoices q e := by
  intro l hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices] at hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices]
  rcases hl with ⟨hprod, hlabel0, hlabel1, hlabel2⟩
  rw [mem_formalLogOnePlusProductArgumentBasicFactorProductChoices] at hprod
  rcases hprod with ⟨hsupp, hbasic⟩
  refine ⟨?_, hbasic⟩
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, hsupp⟩
  ext j
  fin_cases j
  · rw [Finsupp.finsetSum_apply]
    have hcoord :=
      formalLogOnePlusProductArgument_leftCoord_sum_eq_choiceCounts
        (q := q) (l := l) hbasic
    have hleftCount :
        formalLogOnePlusProductArgumentLeftChoiceCount q l =
          q - e (1 : Fin 2) := by
      rw [formalLogOnePlusProductArgument_leftChoiceCount_eq_labelCount_zero]
      exact hlabel0
    have hmixedCount :
        formalLogOnePlusProductArgumentMixedChoiceCount q l =
          e (0 : Fin 2) + e (1 : Fin 2) - q := by
      rw [formalLogOnePlusProductArgument_mixedChoiceCount_eq_labelCount_two
        hbasic]
      exact hlabel2
    have htarget :
        (∑ i ∈ Finset.range q, (l i) (0 : Fin 2)) =
          e (0 : Fin 2) := by
      rw [hcoord, hleftCount, hmixedCount]
      omega
    simpa using htarget
  · rw [Finsupp.finsetSum_apply]
    have hcoord :=
      formalLogOnePlusProductArgument_rightCoord_sum_eq_choiceCounts
        (q := q) (l := l) hbasic
    have hrightCount :
        formalLogOnePlusProductArgumentRightChoiceCount q l =
          q - e (0 : Fin 2) := by
      rw [formalLogOnePlusProductArgument_rightChoiceCount_eq_labelCount_one]
      exact hlabel1
    have hmixedCount :
        formalLogOnePlusProductArgumentMixedChoiceCount q l =
          e (0 : Fin 2) + e (1 : Fin 2) - q := by
      rw [formalLogOnePlusProductArgument_mixedChoiceCount_eq_labelCount_two
        hbasic]
      exact hlabel2
    have htarget :
        (∑ i ∈ Finset.range q, (l i) (1 : Fin 2)) =
          e (1 : Fin 2) := by
      rw [hcoord, hrightCount, hmixedCount]
      omega
    simpa using htarget

/--
Establishes the identity `(formalLogOnePlusProductArgumentBasicFactorChoices q e).card =
Nat.choose q (e (0 : Fin 2) + e (1 : Fin 2) - q) * Nat.choose (q - (e (0 : Fin 2) + e (1 : Fin 2)
- q)) (q - e (1 : Fin 2))`.
-/
theorem formalLogOnePlusProductArgumentBasicFactorChoices_card_eq_choose_mul_choose
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hleft : e (0 : Fin 2) ≤ q) (hright : e (1 : Fin 2) ≤ q)
    (hsum : q ≤ e (0 : Fin 2) + e (1 : Fin 2)) :
    (formalLogOnePlusProductArgumentBasicFactorChoices q e).card =
      Nat.choose q (e (0 : Fin 2) + e (1 : Fin 2) - q) *
        Nat.choose
          (q - (e (0 : Fin 2) + e (1 : Fin 2) - q))
          (q - e (1 : Fin 2)) := by
  have hEq :
      formalLogOnePlusProductArgumentBasicFactorChoices q e =
        formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e := by
    apply Finset.Subset.antisymm
    · exact
        formalLogOnePlusProductArgumentBasicFactorChoices_subset_labelCountChoices
          q e
    · exact
        formalLogOnePlusProductArgumentBasicFactorLabelCountChoices_subset_choices
          hleft hright hsum
  rw [hEq]
  rw [formalLogOnePlusProductArgumentBasicFactorLabelCountChoices_card_eq_mixedLeftChoices_card
    hleft hright hsum]
  rw [formalLogOnePlusProductArgumentMixedLeftChoices_card]

/-- Proves the bound `e (0 : Fin 2) ≤ q`. -/
theorem formalLogOnePlusProductArgument_choiceCounts_left_coord_le_q
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    e (0 : Fin 2) ≤ q := by
  rcases formalLogOnePlusProductArgument_choiceCounts_system
      hl hbasic with ⟨hleft, _hright, htotal⟩
  have hq :
      q =
        e (0 : Fin 2) +
          formalLogOnePlusProductArgumentRightChoiceCount q l := by
    calc
      q =
        formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l := htotal.symm
      _ =
        (formalLogOnePlusProductArgumentLeftChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
            formalLogOnePlusProductArgumentRightChoiceCount q l := by
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ =
        e (0 : Fin 2) +
          formalLogOnePlusProductArgumentRightChoiceCount q l := by
        rw [hleft]
  exact Nat.le.intro hq.symm

/-- Proves the bound `e (1 : Fin 2) ≤ q`. -/
theorem formalLogOnePlusProductArgument_choiceCounts_right_coord_le_q
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    e (1 : Fin 2) ≤ q := by
  rcases formalLogOnePlusProductArgument_choiceCounts_system
      hl hbasic with ⟨_hleft, hright, htotal⟩
  have hq :
      q =
        e (1 : Fin 2) +
          formalLogOnePlusProductArgumentLeftChoiceCount q l := by
    calc
      q =
        formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l := htotal.symm
      _ =
        (formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
            formalLogOnePlusProductArgumentLeftChoiceCount q l := by
        simp only [Nat.add_left_comm, Nat.add_comm]
      _ =
        e (1 : Fin 2) +
          formalLogOnePlusProductArgumentLeftChoiceCount q l := by
        rw [hright]
  exact Nat.le.intro hq.symm

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueGalois
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false
/-!
# Galois actions on residue fields

Restricts field automorphisms to residue-field automorphisms and identifies
the resulting kernels and stabilizers with inertia subgroups.
-/

namespace LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel
open _root_.LocalFieldTheory.IsNonarchimedeanLocalField

/-- Actual integral-closure version of the residue-field automorphism induced by
a real Galois automorphism.

the local class-field calculation reduces the product of conjugates modulo the maximal ideal;
  this is the source map for that reduction, built from the already constructed
  integral-closure action on `𝒪[L]`. -/
def galoisGroupResidueFieldEquivOfIsIntegralClosure (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) :
    𝓀[L] ≃+* 𝓀[L] :=
  IsLocalRing.ResidueField.mapEquiv
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ)

/-- The residue-field action of a Galois automorphism sends a reduced integer to the reduction of
its conjugate. -/
@[simp]
theorem galoisGroupResidueFieldEquivOfIsIntegralClosure_residue (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) (x : 𝒪[L]) :
    galoisGroupResidueFieldEquivOfIsIntegralClosure K L σ
        (IsLocalRing.residue 𝒪[L] x) =
      IsLocalRing.residue 𝒪[L]
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x) := by
  rfl

/-- The Galois action on residue units agrees with reducing the conjugate of an integer unit. -/
theorem galoisGroupResidueFieldEquivOfIsIntegralClosure_integerUnitsToResidueUnits
    (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) (u : 𝒪[L]ˣ) :
    Units.mapEquiv (galoisGroupResidueFieldEquivOfIsIntegralClosure K L σ).toMulEquiv
        (integerUnitsToResidueUnits L u) =
      integerUnitsToResidueUnits L
        (Units.mapEquiv
          (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv u) := by
  ext
  rfl

/-- The induced residue-field automorphism fixes the image of the base residue field. -/
theorem galoisGroupResidueFieldEquivOfIsIntegralClosure_algebraMap (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) (x : 𝓀[K]) :
    galoisGroupResidueFieldEquivOfIsIntegralClosure K L σ (algebraMap 𝓀[K] 𝓀[L] x) =
      algebraMap 𝓀[K] 𝓀[L] x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change galoisGroupResidueFieldEquivOfIsIntegralClosure K L σ
      (algebraMap 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[K] a)) =
    algebraMap 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[K] a)
  rw [residueField_algebraMap_residue K L a]
  rw [galoisGroupResidueFieldEquivOfIsIntegralClosure_residue]
  exact congrArg (fun z : 𝒪[L] => IsLocalRing.residue 𝒪[L] z)
    (galoisGroupIntegerRingEquivOfIsIntegralClosure_integerRingMap K L σ a)

/-- Actual integral-closure residue action as a `𝓀[K]`-algebra automorphism. -/
@[implicit_reducible]
def galoisGroupResidueAlgEquivOfIsIntegralClosure (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) :
    𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L] where
  __ := galoisGroupResidueFieldEquivOfIsIntegralClosure K L σ
  commutes' := galoisGroupResidueFieldEquivOfIsIntegralClosure_algebraMap K L σ

/-- Actual integral-closure residue action as a group homomorphism. -/
def galoisGroupResidueAlgEquivHomOfIsIntegralClosure (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Gal(L / K) →* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) where
  toFun := galoisGroupResidueAlgEquivOfIsIntegralClosure K L
  map_one' := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_mul' := by
    intro σ τ
    apply AlgEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- The residue representation of the Galois group evaluates to the induced residue-field algebra
automorphism. -/
@[simp]
theorem galoisGroupResidueAlgEquivHomOfIsIntegralClosure_apply (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) :
    galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L σ =
      galoisGroupResidueAlgEquivOfIsIntegralClosure K L σ :=
  rfl

/-- Reducing the sum of the actual integral-closure Galois conjugates gives the
sum of the induced residue-field conjugates. -/
theorem galoisGroup_sum_residue_eq_residueAlgEquiv_sum_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (a : 𝒪[L]) :
    IsLocalRing.residue 𝒪[L]
        (Finset.univ.sum fun σ : Gal(L / K) =>
          galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ a) =
      Finset.univ.sum fun σ : Gal(L / K) =>
        galoisGroupResidueAlgEquivOfIsIntegralClosure K L σ
          (IsLocalRing.residue 𝒪[L] a) := by
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  simp [galoisGroupResidueAlgEquivOfIsIntegralClosure]

/-- The mathlib stabilizer action on the residue field, specialized to the
actual integral-closure action of `Gal(L / K)` on `𝒪[L]`. -/
def galoisGroupResidueStabilizerHomOfIsIntegralClosure (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    @MulAction.stabilizer Gal(L / K) (Ideal 𝒪[L]) _
        (galoisGroupIntegerRingIdealMulActionOfIsIntegralClosure K L)
        (𝓂[L] : Ideal 𝒪[L]) →*
      (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) := by
  letI := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
  letI := galoisGroupIntegerRingSMulCommClassOfIsIntegralClosure K L
  letI := galoisGroupIntegerRingIdealDistribMulActionOfIsIntegralClosure K L
  exact Ideal.Quotient.stabilizerHom (𝓂[L] : Ideal 𝒪[L])
    (𝓂[K] : Ideal 𝒪[K]) Gal(L / K)

/-- The inertia subgroup for the actual integral-closure action on `𝒪[L]`. -/
def galoisGroupMaximalIdealInertiaOfIsIntegralClosure (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Subgroup Gal(L / K) := by
  letI := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
  exact (𝓂[L] : Ideal 𝒪[L]).toAddSubgroup.inertia Gal(L / K)

/-- The actual residue action obtained through the maximal-ideal stabilizer. -/
def galoisGroupResidueStabilizerHomFromGaloisGroupOfIsIntegralClosure (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Gal(L / K) →* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) :=
  (galoisGroupResidueStabilizerHomOfIsIntegralClosure K L).comp
    (galoisGroupMaximalIdealStabilizerHomOfIsIntegralClosure K L)

/-- The stabilizer representation obtained from the Galois group agrees with the canonical residue
stabilizer map. -/
theorem galoisGroupResidueStabilizerHomFromGaloisGroupOfIsIntegralClosure_eq
    (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    galoisGroupResidueStabilizerHomFromGaloisGroupOfIsIntegralClosure K L =
      galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L := by
  ext σ x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- A Galois automorphism acts trivially on the residue field exactly when its stabilizer image is
trivial. -/
theorem galoisGroupResidueAlgEquivHomOfIsIntegralClosure_mem_ker_iff_stabilizerHom
    (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) :
    σ ∈ (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).ker ↔
      galoisGroupMaximalIdealStabilizerHomOfIsIntegralClosure K L σ ∈
        (galoisGroupResidueStabilizerHomOfIsIntegralClosure K L).ker := by
  rw [← galoisGroupResidueStabilizerHomFromGaloisGroupOfIsIntegralClosure_eq K L]
  rfl

/-- The kernel of the residue stabilizer action is the maximal-ideal inertia subgroup. -/
theorem galoisGroupResidueStabilizerHomOfIsIntegralClosure_ker_eq_maximalIdealInertia
    (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    (galoisGroupResidueStabilizerHomOfIsIntegralClosure K L).ker =
      (galoisGroupMaximalIdealInertiaOfIsIntegralClosure K L).subgroupOf
        (@MulAction.stabilizer Gal(L / K) (Ideal 𝒪[L]) _
          (galoisGroupIntegerRingIdealMulActionOfIsIntegralClosure K L)
          (𝓂[L] : Ideal 𝒪[L])) := by
  let := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
  let := galoisGroupIntegerRingSMulCommClassOfIsIntegralClosure K L
  let := galoisGroupIntegerRingIdealDistribMulActionOfIsIntegralClosure K L
  exact Ideal.Quotient.ker_stabilizerHom (𝓂[L] : Ideal 𝒪[L])
    (𝓂[K] : Ideal 𝒪[K]) Gal(L / K)

/-- A Galois automorphism acts trivially on the residue field exactly when it belongs to
maximal-ideal inertia. -/
theorem galoisGroupResidueAlgEquivHomOfIsIntegralClosure_mem_ker_iff_mem_maximalIdealInertia
    (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) :
    σ ∈ (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).ker ↔
      σ ∈ galoisGroupMaximalIdealInertiaOfIsIntegralClosure K L := by
  rw [galoisGroupResidueAlgEquivHomOfIsIntegralClosure_mem_ker_iff_stabilizerHom]
  rw [galoisGroupResidueStabilizerHomOfIsIntegralClosure_ker_eq_maximalIdealInertia K L]
  rfl

/-- The kernel of the residue-field Galois representation is the maximal-ideal inertia subgroup. -/
theorem galoisGroupResidueAlgEquivHomOfIsIntegralClosure_ker_eq_maximalIdealInertia
    (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).ker =
      galoisGroupMaximalIdealInertiaOfIsIntegralClosure K L := by
  ext σ
  exact galoisGroupResidueAlgEquivHomOfIsIntegralClosure_mem_ker_iff_mem_maximalIdealInertia
    K L σ

/-- A Galois automorphism lies in the residue kernel exactly when every integer has the same residue
as its conjugate. -/
theorem galoisGroupResidueAlgEquivHomOfIsIntegralClosure_mem_ker_iff_residue_eq
    (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) :
    σ ∈ (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).ker ↔
      ∀ x : 𝒪[L],
        IsLocalRing.residue 𝒪[L]
            (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x) =
          IsLocalRing.residue 𝒪[L] x := by
  constructor
  · intro h x
    have hfun := congrArg (fun e : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L] =>
      e (IsLocalRing.residue 𝒪[L] x)) h
    simpa [galoisGroupResidueAlgEquivHomOfIsIntegralClosure_apply,
      galoisGroupResidueAlgEquivOfIsIntegralClosure,
      galoisGroupResidueFieldEquivOfIsIntegralClosure_residue] using hfun
  · intro h
    apply AlgEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change IsLocalRing.residue 𝒪[L]
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x) =
      IsLocalRing.residue 𝒪[L] x
    exact h x

/-- A Galois automorphism lies in residue inertia exactly when each conjugate difference belongs to
the maximal ideal. -/
theorem galoisGroupResidueAlgEquivHomOfIsIntegralClosure_mem_ker_iff_sub_mem_maximalIdeal
    (K L : Type u)
    [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) :
    σ ∈ (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).ker ↔
      ∀ x : 𝒪[L],
        galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x - x ∈
          (𝓂[L] : Ideal 𝒪[L]) := by
  rw [galoisGroupResidueAlgEquivHomOfIsIntegralClosure_mem_ker_iff_residue_eq K L σ]
  constructor
  · intro h x
    have hx0 : IsLocalRing.residue 𝒪[L]
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x - x) = 0 := by
      simpa using congrArg (fun z => z - IsLocalRing.residue 𝒪[L] x) (h x)
    exact (IsLocalRing.residue_eq_zero_iff
      (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x - x)).1 hx0
  · intro h x
    have hx0 : IsLocalRing.residue 𝒪[L]
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x - x) = 0 :=
      (IsLocalRing.residue_eq_zero_iff
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x - x)).2 (h x)
    have : IsLocalRing.residue 𝒪[L]
          (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x) -
        IsLocalRing.residue 𝒪[L] x = 0 := by
      simpa using hx0
    exact sub_eq_zero.mp this

/-- The actual integral-closure inertia subgroup has cardinality equal to the
mathlib ramification index over the base maximal ideal. -/
theorem galoisGroupMaximalIdealInertiaOfIsIntegralClosure_card_eq_ramificationIdxIn
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Nat.card (galoisGroupMaximalIdealInertiaOfIsIntegralClosure K L) =
      (𝓂[K] : Ideal 𝒪[K]).ramificationIdxIn 𝒪[L] := by
  let := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
  let := galoisGroupIntegerRing_isGaloisGroup_of_isIntegralClosure K L
  let : Module.Finite 𝒪[K] 𝒪[L] :=
    integerRing_moduleFinite_of_isIntegralClosure K L
  let : Algebra.IsSeparable (𝒪[K] ⧸ (𝓂[K] : Ideal 𝒪[K]))
      (𝒪[L] ⧸ (𝓂[L] : Ideal 𝒪[L])) :=
    residueFieldAlgebra_isSeparable_of_valuationExtension K L
  let : Finite (𝒪[K] ⧸ (𝓂[K] : Ideal 𝒪[K])) := by
    change Finite 𝓀[K]
    infer_instance
  simpa [galoisGroupMaximalIdealInertiaOfIsIntegralClosure] using
    (Ideal.card_inertia_eq_ramificationIdxIn
      (R := 𝒪[K]) (S := 𝒪[L]) (G := Gal(L / K))
      (𝓂[K] : Ideal 𝒪[K]) (𝓂[L] : Ideal 𝒪[L]))

/-- The actual integral-closure inertia cardinality, rewritten with the
concrete ramification index of the valuation-integer-ring extension. -/
theorem galoisGroupMaximalIdealInertiaOfIsIntegralClosure_card_eq_ramificationIdx
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Nat.card (galoisGroupMaximalIdealInertiaOfIsIntegralClosure K L) =
      (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] := by
  let := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
  let := galoisGroupIntegerRing_isGaloisGroup_of_isIntegralClosure K L
  rw [galoisGroupMaximalIdealInertiaOfIsIntegralClosure_card_eq_ramificationIdxIn K L]
  exact Ideal.ramificationIdxIn_eq_ramificationIdx
    (𝓂[K] : Ideal 𝒪[K]) (𝓂[L] : Ideal 𝒪[L]) Gal(L / K)

/-- If the valuation-integer-ring extension has ramification index one, then
the actual integral-closure inertia subgroup has cardinality one. -/
theorem galoisGroupMaximalIdealInertiaOfIsIntegralClosure_card_eq_one_of_ramificationIdx_eq_one
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (h :
      (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] = 1) :
    Nat.card (galoisGroupMaximalIdealInertiaOfIsIntegralClosure K L) = 1 := by
  rw [galoisGroupMaximalIdealInertiaOfIsIntegralClosure_card_eq_ramificationIdx K L, h]

/-- The kernel cardinality of the actual integral-closure residue action is the
ramification index over the base maximal ideal. -/
theorem galoisGroupResidueAlgEquivHomOfIsIntegralClosure_ker_card_eq_ramificationIdxIn
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Nat.card (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).ker =
      (𝓂[K] : Ideal 𝒪[K]).ramificationIdxIn 𝒪[L] := by
  rw [galoisGroupResidueAlgEquivHomOfIsIntegralClosure_ker_eq_maximalIdealInertia K L]
  exact galoisGroupMaximalIdealInertiaOfIsIntegralClosure_card_eq_ramificationIdxIn K L

/-- The kernel cardinality of the actual integral-closure residue action,
rewritten using the concrete ramification index. -/
theorem galoisGroupResidueAlgEquivHomOfIsIntegralClosure_ker_card_eq_ramificationIdx
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Nat.card (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).ker =
      (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] := by
  rw [galoisGroupResidueAlgEquivHomOfIsIntegralClosure_ker_eq_maximalIdealInertia K L]
  exact galoisGroupMaximalIdealInertiaOfIsIntegralClosure_card_eq_ramificationIdx K L

/-- If the valuation-integer-ring extension has ramification index one, then
the actual integral-closure residue action has kernel of cardinality one. -/
theorem galoisGroupResidueAlgEquivHomOfIsIntegralClosure_ker_card_eq_one_of_ramificationIdx_eq_one
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (h :
      (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] = 1) :
    Nat.card (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).ker = 1 := by
  rw [galoisGroupResidueAlgEquivHomOfIsIntegralClosure_ker_card_eq_ramificationIdx K L, h]


end
end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.Analytic.Arithmetic
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Arithmetic lemmas for local-field index calculations

This file contains the pure natural-number cancellation steps used after local-field
norm and value-group arguments have produced an lcm divisibility.

It also contains the elementary `p`-adic valuation estimates used in the local-field structure development,
the logarithm and exponential estimates for the convergence and valuation behavior of the
logarithm and exponential series.
-/

namespace LocalFieldTheory.DiscreteValuationField

open Filter

section PadicLogArithmetic

variable {p n : ℕ}

/-- Arithmetic estimate for the field-unit logarithm:
`p^(v_p n) <= n` for nonzero `n`.

This is the arithmetic input for the logarithm-series convergence estimate
`v_p(n) <= log_p n`. -/
theorem pow_padicValNat_le_self
    [Fact p.Prime] (hn : n ≠ 0) :
    p ^ padicValNat p n ≤ n := by
  rw [Nat.padicValNat_def]
  exact Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr hn) (pow_multiplicity_dvd p n)

/-- Arithmetic estimate for the field-unit logarithm in real logarithmic
form: `v_p(n) <= log_p(n)`. -/
theorem padicValNat_le_real_logb
    [Fact p.Prime] (n : ℕ) :
    (padicValNat p n : ℝ) ≤ Real.logb p n := by
  rw [Nat.padicValNat_def]
  exact
    (Nat.cast_le.mpr (multiplicity_le_nat_log (p := p) n)).trans
      (Real.natLog_le_logb n p)

/-- Asymptotic estimate for the field-unit logarithm:
for every positive slope `c`, the linear term `n * c` eventually dominates
the logarithmic denominator contribution `log_p(n)`. -/
theorem tendsto_nat_mul_const_sub_logb_atTop
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * c - Real.logb p n) atTop atTop := by
  have hhalf : 0 < c / 2 := by positivity
  have hsmall :
      (fun n : ℕ => Real.logb (p : ℝ) (n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ)) := by
    simpa [Function.comp_def] using
      (Real.isLittleO_logb_id_atTop (b := (p : ℝ))).comp_tendsto
        tendsto_natCast_atTop_atTop
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        ‖Real.logb (p : ℝ) (n : ℝ)‖ ≤
          (c / 2) * ‖(n : ℝ)‖ :=
    hsmall.def hhalf
  have hle :
      (fun n : ℕ => (c / 2) * (n : ℝ)) ≤ᶠ[atTop]
        (fun n : ℕ => (n : ℝ) * c - Real.logb (p : ℝ) (n : ℝ)) := by
    filter_upwards [hbound] with n hn
    have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog_le :
        Real.logb (p : ℝ) (n : ℝ) ≤ (c / 2) * (n : ℝ) := by
      calc
        Real.logb (p : ℝ) (n : ℝ) ≤
            ‖Real.logb (p : ℝ) (n : ℝ)‖ :=
          le_abs_self _
        _ ≤ (c / 2) * ‖(n : ℝ)‖ := hn
        _ = (c / 2) * (n : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hnnonneg]
    calc
      (c / 2) * (n : ℝ) =
          (n : ℝ) * c - (c / 2) * (n : ℝ) := by
        ring
      _ ≤ (n : ℝ) * c - Real.logb (p : ℝ) (n : ℝ) :=
        sub_le_sub_left hlog_le ((n : ℝ) * c)
  have hlin :
      Tendsto (fun n : ℕ => (c / 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hhalf tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' atTop hle hlin

/-- The same logarithmic domination estimate with the natural series indexing
`n + 1`, avoiding the zero denominator in the logarithm series. -/
theorem tendsto_nat_succ_mul_const_sub_logb_atTop
    {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * c - Real.logb p (n + 1))
      atTop atTop := by
  simpa [Function.comp_def] using
    (tendsto_nat_mul_const_sub_logb_atTop (p := p) hc).comp
      (tendsto_add_atTop_nat 1)

/-- Variant of the logarithmic domination estimate with a fixed real multiple
of the logarithmic term.  This is the form needed after inserting the
ramification index into the valuation of integer denominators. -/
theorem tendsto_nat_succ_mul_const_sub_const_mul_logb_atTop
    {c C : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ =>
        ((n + 1 : ℕ) : ℝ) * c -
          C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ))
      atTop atTop := by
  have hhalf : 0 < c / 2 := by positivity
  have htend :
      Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hsmall :
      (fun n : ℕ => C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)) =o[atTop]
        (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) := by
    have hlog :
        (fun n : ℕ => Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)) =o[atTop]
          (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) := by
      simpa [Function.comp_def] using
        (Real.isLittleO_logb_id_atTop (b := (p : ℝ))).comp_tendsto
          htend
    simpa using hlog.const_mul_left C
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        ‖C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)‖ ≤
          (c / 2) * ‖((n + 1 : ℕ) : ℝ)‖ :=
    hsmall.def hhalf
  have hle :
      (fun n : ℕ => (c / 2) * ((n + 1 : ℕ) : ℝ)) ≤ᶠ[atTop]
        (fun n : ℕ =>
          ((n + 1 : ℕ) : ℝ) * c -
            C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    filter_upwards [hbound] with n hn
    have hnnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlog_le :
        C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ) ≤
          (c / 2) * ((n + 1 : ℕ) : ℝ) := by
      calc
        C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ) ≤
            ‖C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)‖ :=
          le_abs_self _
        _ ≤ (c / 2) * ‖((n + 1 : ℕ) : ℝ)‖ := hn
        _ = (c / 2) * ((n + 1 : ℕ) : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hnnonneg]
    calc
      (c / 2) * ((n + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * c -
            (c / 2) * ((n + 1 : ℕ) : ℝ) := by
        ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * c -
          C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ) :=
        sub_le_sub_left hlog_le (((n + 1 : ℕ) : ℝ) * c)
  have hlin :
      Tendsto (fun n : ℕ => (c / 2) * ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hhalf htend
  exact tendsto_atTop_mono' atTop hle hlin

/-- Exponential-series estimate for the field-unit logarithm:
for every slope `c > 1`, the linear term `n * c` dominates the factorial
denominator contribution `v_p(n!)`.  The proof uses mathlib's Legendre-bound
`padicValNat_factorial_le`; no factorial valuation formula is reproved here. -/
theorem tendsto_nat_mul_const_sub_padicValNat_factorial_atTop
    [Fact p.Prime] {c : ℝ} (hc : 1 < c) :
    Tendsto
      (fun n : ℕ => (n : ℝ) * c - (padicValNat p n.factorial : ℝ))
      atTop atTop := by
  have hpos : 0 < c - 1 := sub_pos.mpr hc
  have hsource :
      Tendsto (fun n : ℕ => (n : ℝ) * (c - 1)) atTop atTop := by
    simpa [mul_comm] using
      Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop
  have hle :
      (fun n : ℕ => (n : ℝ) * (c - 1)) ≤ᶠ[atTop]
        (fun n : ℕ =>
          (n : ℝ) * c - (padicValNat p n.factorial : ℝ)) := by
    exact Eventually.of_forall fun n => by
      have hdenNat : padicValNat p n.factorial ≤ n := by
        simpa only [Nat.padicValNat_def] using (multiplicity_factorial_le p n)
      have hden : (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr hdenNat
      nlinarith
  exact tendsto_atTop_mono' atTop hle hsource

/-- Legendre's factorial-valuation formula, Legendre's formula in digit form:
if `n = a_0 + a_1 p + ... + a_r p^r`, then multiplying the displayed digit formula by `p - 1` gives
`(p - 1) v_p(n!) = (a_0 p^0 + ... + a_r p^r) - (a_0 + ... + a_r)`. -/
theorem padicValNat_factorial_digits
    [Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p n.factorial =
      Nat.ofDigits p (p.digits n) - (p.digits n).sum := by
  simpa only [Nat.ofDigits_digits, Nat.padicValNat_def] using
    (Fact.out : Nat.Prime p).sub_one_mul_multiplicity_factorial (n := n)

/-- Legendre's factorial-valuation formula with the digit expansion written out as an
indexed sum. -/
theorem padicValNat_factorial_digits_sum
    [Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p n.factorial =
      ((p.digits n).mapIdx fun i a => a * p ^ i).sum -
        (p.digits n).sum := by
  simpa [Nat.ofDigits_eq_sum_mapIdx] using
    padicValNat_factorial_digits (p := p) n

/-- A nonzero natural number has positive sum of base-`p` digits. -/
theorem digits_sum_pos_of_ne_zero (hn : n ≠ 0) :
    0 < (p.digits n).sum := by
  by_contra hnot
  have hsum0 : (p.digits n).sum = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hnot)
  have hall : ∀ a ∈ p.digits n, a = 0 :=
    List.sum_eq_zero_iff.mp hsum0
  have hmapZero :
      (List.mapIdx (fun i a => a * p ^ i) (p.digits n)).sum = 0 := by
    apply List.sum_eq_zero
    intro b hb
    rw [List.mem_mapIdx] at hb
    rcases hb with ⟨i, hi, rfl⟩
    have hdigit : (p.digits n)[i] = 0 :=
      hall _ (List.getElem_mem hi)
    simp [hdigit]
  have hof : Nat.ofDigits p (p.digits n) = 0 := by
    simpa [Nat.ofDigits_eq_sum_mapIdx] using hmapZero
  have hn0 : n = 0 := by
    simpa [Nat.ofDigits_digits] using hof
  exact hn hn0

/-- Legendre's formula gives the sharp bound
`(p - 1) * v_p(n!) <= n - 1` for nonzero `n`. -/
theorem sub_one_mul_padicValNat_factorial_le_sub_one
    [Fact p.Prime] (hn : n ≠ 0) :
    (p - 1) * padicValNat p n.factorial ≤ n - 1 := by
  rw [padicValNat_factorial_digits, Nat.ofDigits_digits]
  have hsumpos : 1 ≤ (p.digits n).sum :=
    Nat.succ_le_of_lt (digits_sum_pos_of_ne_zero (p := p) hn)
  omega

/-- Factorial-denominator analogue of the factorial quotient estimate:
`v_p(n!) / (n-1) <= 1/(p-1)`. -/
theorem padicValNat_factorial_div_sub_one_le_inv_sub_one
    [Fact p.Prime] (hn : 1 < n) :
    (padicValNat p n.factorial : ℚ) / ((n : ℚ) - 1) ≤
      1 / ((p : ℚ) - 1) := by
  have hpNat : Nat.Prime p := Fact.out
  have hp : (1 : ℚ) < p := by
    exact_mod_cast hpNat.one_lt
  have hpden : 0 < (p : ℚ) - 1 := by
    linarith
  have hnden : 0 < (n : ℚ) - 1 := by
    have hnq : (1 : ℚ) < n := by
      exact_mod_cast hn
    linarith
  have hNat :
      (p - 1) * padicValNat p n.factorial ≤ n - 1 :=
    sub_one_mul_padicValNat_factorial_le_sub_one
      (p := p) (n := n) (by omega)
  have hmul :
      ((p : ℚ) - 1) * (padicValNat p n.factorial : ℚ) ≤
        (n : ℚ) - 1 := by
    have hcast :
        (((p - 1) * padicValNat p n.factorial : ℕ) : ℚ) ≤
          ((n - 1 : ℕ) : ℚ) := by
      exact_mod_cast hNat
    have hpone : 1 ≤ p := hpNat.one_lt.le
    have hnone : 1 ≤ n := by omega
    simpa [Nat.cast_mul, Nat.cast_sub hpone, Nat.cast_sub hnone] using hcast
  field_simp [hnden.ne', hpden.ne']
  nlinarith

/-- Real factorial-denominator bound used for the sharp convergence radius of
the exponential series. -/
theorem padicValNat_factorial_le_sub_one_div_sub_one_real
    [Fact p.Prime] (hn : n ≠ 0) :
    (padicValNat p n.factorial : ℝ) ≤
      ((n : ℝ) - 1) / ((p : ℝ) - 1) := by
  have hpNat : Nat.Prime p := Fact.out
  have hp : (1 : ℝ) < p := by
    exact_mod_cast hpNat.one_lt
  have hpden : 0 < (p : ℝ) - 1 := by
    linarith
  have hNat :
      (p - 1) * padicValNat p n.factorial ≤ n - 1 :=
    sub_one_mul_padicValNat_factorial_le_sub_one
      (p := p) (n := n) hn
  have hmul :
      ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) ≤
        (n : ℝ) - 1 := by
    have hcast :
        (((p - 1) * padicValNat p n.factorial : ℕ) : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hNat
    have hpone : 1 ≤ p := hpNat.one_lt.le
    have hnone : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    simpa [Nat.cast_mul, Nat.cast_sub hpone, Nat.cast_sub hnone] using hcast
  exact (le_div_iff₀ hpden).2 (by simpa [mul_comm] using hmul)

/-- Sharp asymptotic estimate for the exponential series denominator:
any real slope strictly above `C/(p-1)` dominates
`C * v_p(n!)`. -/
theorem tendsto_nat_mul_const_sub_const_mul_padicValNat_factorial_atTop
    [Fact p.Prime] {c C : ℝ} (hC : 0 ≤ C)
    (hc : C / ((p : ℝ) - 1) < c) :
    Tendsto
      (fun n : ℕ =>
        (n : ℝ) * c - C * (padicValNat p n.factorial : ℝ))
      atTop atTop := by
  have hpNat : Nat.Prime p := Fact.out
  have hp : (1 : ℝ) < p := by
    exact_mod_cast hpNat.one_lt
  have hpden : 0 < (p : ℝ) - 1 := by
    linarith
  have hdelta : 0 < c - C / ((p : ℝ) - 1) := sub_pos.mpr hc
  have hsource :
      Tendsto
        (fun n : ℕ => (n : ℝ) * (c - C / ((p : ℝ) - 1)))
        atTop atTop := by
    simpa [mul_comm] using
      Tendsto.const_mul_atTop hdelta tendsto_natCast_atTop_atTop
  have hle :
      (fun n : ℕ => (n : ℝ) * (c - C / ((p : ℝ) - 1))) ≤ᶠ[atTop]
        (fun n : ℕ =>
          (n : ℝ) * c - C * (padicValNat p n.factorial : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hfac :=
      padicValNat_factorial_le_sub_one_div_sub_one_real
        (p := p) (n := n) hn0
    have hCfac :
        C * (padicValNat p n.factorial : ℝ) ≤
          C * (((n : ℝ) - 1) / ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hfac hC
    have hCp_nonneg : 0 ≤ C / ((p : ℝ) - 1) :=
      div_nonneg hC hpden.le
    have hden_bound :
        C * (((n : ℝ) - 1) / ((p : ℝ) - 1)) ≤
          (n : ℝ) * (C / ((p : ℝ) - 1)) := by
      calc
        C * (((n : ℝ) - 1) / ((p : ℝ) - 1)) =
            ((n : ℝ) - 1) * (C / ((p : ℝ) - 1)) := by
          ring
        _ ≤ (n : ℝ) * (C / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hCp_nonneg
    calc
      (n : ℝ) * (c - C / ((p : ℝ) - 1)) =
          (n : ℝ) * c - (n : ℝ) * (C / ((p : ℝ) - 1)) := by
        ring
      _ ≤ (n : ℝ) * c - C * (padicValNat p n.factorial : ℝ) := by
        linarith [hCfac.trans hden_bound]
  exact tendsto_atTop_mono' atTop hle hsource

/-- Higher exponential terms have strictly larger integer valuation than the
linear term when the input has integer valuation at least two.  This is the
termwise arithmetic input for `exp(x) - 1` having the same valuation as `x`
on the normalized convergence ball. -/
theorem exp_higher_term_integer_valuation_gt
    [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) {m : ℤ} (hm : 2 ≤ m) :
    m < (n : ℤ) * m - (padicValNat p n.factorial : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  have hdenNat :
      padicValNat p n.factorial + 1 ≤ n := by
    rw [Nat.padicValNat_def]
    exact Nat.succ_le_of_lt (multiplicity_factorial_lt_of_ne_zero p hn0)
  have hden : (padicValNat p n.factorial : ℤ) ≤ (n : ℤ) - 1 := by
    omega
  have hnsub : (1 : ℤ) ≤ (n : ℤ) - 1 := by
    omega
  have hmsub : (1 : ℤ) ≤ m - 1 := by
    omega
  have hpos : (0 : ℤ) < ((n : ℤ) - 1) * (m - 1) := by
    nlinarith
  nlinarith

/-- Ramified sharp-threshold version of
`exp_higher_term_integer_valuation_gt`: if the factorial denominator
contributes `e * v_p(n!)`, then every higher exponential term has larger
integer valuation than the linear term above `e/(p-1)`. -/
theorem exp_higher_term_integer_valuation_gt_scaled
    [Fact p.Prime] {n e : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : (e : ℚ) / ((p : ℚ) - 1) < (m : ℚ)) :
    m < (n : ℤ) * m - (e : ℤ) * (padicValNat p n.factorial : ℤ) := by
  have hquot :=
    padicValNat_factorial_div_sub_one_le_inv_sub_one
      (p := p) (n := n) (by omega)
  have hnden : 0 < (n : ℚ) - 1 := by
    have hnq : (1 : ℚ) < n := by
      exact_mod_cast (by omega : 1 < n)
    linarith
  have he_nonneg : 0 ≤ (e : ℚ) := by
    positivity
  have hscaled_div :
      ((e : ℚ) * (padicValNat p n.factorial : ℚ)) /
          ((n : ℚ) - 1) ≤
        (e : ℚ) / ((p : ℚ) - 1) := by
    calc
      ((e : ℚ) * (padicValNat p n.factorial : ℚ)) /
          ((n : ℚ) - 1) =
          (e : ℚ) *
            ((padicValNat p n.factorial : ℚ) / ((n : ℚ) - 1)) := by
        ring
      _ ≤ (e : ℚ) * (1 / ((p : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left hquot he_nonneg
      _ = (e : ℚ) / ((p : ℚ) - 1) := by
        ring
  have hstrict :
      ((e : ℚ) * (padicValNat p n.factorial : ℚ)) /
          ((n : ℚ) - 1) < (m : ℚ) :=
    lt_of_le_of_lt hscaled_div hm
  have hdenlt :
      (e : ℚ) * (padicValNat p n.factorial : ℚ) <
        ((n : ℚ) - 1) * (m : ℚ) := by
    calc
      (e : ℚ) * (padicValNat p n.factorial : ℚ) =
          (((e : ℚ) * (padicValNat p n.factorial : ℚ)) /
              ((n : ℚ) - 1)) *
            ((n : ℚ) - 1) := by
        field_simp [hnden.ne']
      _ < (m : ℚ) * ((n : ℚ) - 1) :=
        mul_lt_mul_of_pos_right hstrict hnden
      _ = ((n : ℚ) - 1) * (m : ℚ) := by
        ring
  have hgoal :
      (m : ℚ) <
        (n : ℚ) * (m : ℚ) -
          (e : ℚ) * (padicValNat p n.factorial : ℚ) := by
    nlinarith
  have hgoal' :
      (m : ℚ) <
        (((n : ℤ) * m -
          (e : ℤ) * (padicValNat p n.factorial : ℤ) : ℤ) : ℚ) := by
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hgoal
  exact_mod_cast hgoal'

/-- Arithmetic estimate at the deep exponential–logarithm threshold:
for `n > 1`, the quotient `v_p(n)/(n-1)` is at most `1/(p-1)`.

This is the exact numerical inequality used later to show that, above the
threshold `1/(p-1)`, the linear term of the logarithm or exponential series
has strictly smaller valuation than every higher term. -/
theorem padicValNat_div_sub_one_le_inv_sub_one
    [Fact p.Prime] (hn : 1 < n) :
    (padicValNat p n : ℚ) / ((n : ℚ) - 1) ≤
      1 / ((p : ℚ) - 1) := by
  let a := padicValNat p n
  have hpNat : Nat.Prime p := Fact.out
  have hp : (1 : ℚ) < p := by
    exact_mod_cast hpNat.one_lt
  have hpden : 0 < (p : ℚ) - 1 := by
    linarith
  have hnden : 0 < (n : ℚ) - 1 := by
    have hnq : (1 : ℚ) < n := by
      exact_mod_cast hn
    linarith
  have hpowNat : p ^ a ≤ n :=
    pow_padicValNat_le_self (Nat.ne_zero_of_lt (Nat.zero_lt_one.trans hn))
  have hpow : (p : ℚ) ^ a ≤ (n : ℚ) := by
    exact_mod_cast hpowNat
  have hbern :
      (a : ℚ) ≤ (((p : ℚ) ^ a - 1) / ((p : ℚ) - 1)) :=
    Nat.cast_le_pow_sub_div_sub (α := ℚ) (a := (p : ℚ)) hp a
  have hsub :
      ((p : ℚ) ^ a - 1) / ((p : ℚ) - 1) ≤
        ((n : ℚ) - 1) / ((p : ℚ) - 1) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) hpden.le
  have hbound :
      (a : ℚ) ≤ ((n : ℚ) - 1) / ((p : ℚ) - 1) :=
    hbern.trans hsub
  calc
    (padicValNat p n : ℚ) / ((n : ℚ) - 1) =
        (a : ℚ) / ((n : ℚ) - 1) := rfl
    _ ≤ (((n : ℚ) - 1) / ((p : ℚ) - 1)) /
        ((n : ℚ) - 1) :=
      div_le_div_of_nonneg_right hbound hnden.le
    _ = 1 / ((p : ℚ) - 1) := by
      field_simp [hnden.ne', hpden.ne']

/-- Strict form of the preceding estimate: any slope strictly bigger than
`1/(p-1)` eventually dominates `v_p(n)` already termwise for every `n > 1`. -/
theorem padicValNat_lt_sub_one_mul_of_inv_sub_one_lt
    [Fact p.Prime] (hn : 1 < n) {c : ℚ}
    (hc : 1 / ((p : ℚ) - 1) < c) :
    (padicValNat p n : ℚ) < ((n : ℚ) - 1) * c := by
  have hnden : 0 < (n : ℚ) - 1 := by
    have hnq : (1 : ℚ) < n := by
      exact_mod_cast hn
    linarith
  have hquot :=
    padicValNat_div_sub_one_le_inv_sub_one (p := p) (n := n) hn
  have hstrict :
      (padicValNat p n : ℚ) / ((n : ℚ) - 1) < c :=
    lt_of_le_of_lt hquot hc
  calc
    (padicValNat p n : ℚ) =
        ((padicValNat p n : ℚ) / ((n : ℚ) - 1)) *
          ((n : ℚ) - 1) := by
      field_simp [hnden.ne']
    _ < c * ((n : ℚ) - 1) :=
      mul_lt_mul_of_pos_right hstrict hnden
    _ = ((n : ℚ) - 1) * c := by
      ring

/-- Positivity form used in the valuation computation
`v_p(x^n / n) = n v_p(x) - v_p(n)`. -/
theorem sub_padicValNat_pos_of_inv_sub_one_lt
    [Fact p.Prime] (hn : 1 < n) {c : ℚ}
    (hc : 1 / ((p : ℚ) - 1) < c) :
    0 < (n : ℚ) * c - (padicValNat p n : ℚ) := by
  have hpNat : Nat.Prime p := Fact.out
  have hpden : 0 < (p : ℚ) - 1 := by
    have hp : (1 : ℚ) < p := by
      exact_mod_cast hpNat.one_lt
    linarith
  have hcpos : 0 < c :=
    (one_div_pos.mpr hpden).trans hc
  have hlt :=
    padicValNat_lt_sub_one_mul_of_inv_sub_one_lt
      (p := p) (n := n) hn hc
  have hstep : ((n : ℚ) - 1) * c < (n : ℚ) * c := by
    nlinarith
  exact sub_pos.mpr (hlt.trans hstep)

/-- Higher logarithm terms have strictly larger integer valuation than the
linear term above the usual `1/(p-1)` threshold. -/
theorem log_higher_term_integer_valuation_gt
    [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : 1 / ((p : ℚ) - 1) < (m : ℚ)) :
    m < (n : ℤ) * m - (padicValNat p n : ℤ) := by
  have hlt :=
    padicValNat_lt_sub_one_mul_of_inv_sub_one_lt
      (p := p) (n := n) (by omega) (c := (m : ℚ)) hm
  have hgoal :
      (m : ℚ) < (n : ℚ) * (m : ℚ) - (padicValNat p n : ℚ) := by
    nlinarith
  have hgoal' :
      (m : ℚ) <
        (((n : ℤ) * m - (padicValNat p n : ℤ) : ℤ) : ℚ) := by
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hgoal
  exact_mod_cast hgoal'

/-- Ramified-denominator version of
`log_higher_term_integer_valuation_gt`: if the denominator contributes
`e * v_p(n)`, then the sharp comparison threshold is `e/(p-1)`. -/
theorem log_higher_term_integer_valuation_gt_scaled
    [Fact p.Prime] {n e : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : (e : ℚ) / ((p : ℚ) - 1) < (m : ℚ)) :
    m < (n : ℤ) * m - (e : ℤ) * (padicValNat p n : ℤ) := by
  have hquot :=
    padicValNat_div_sub_one_le_inv_sub_one
      (p := p) (n := n) (by omega)
  have hnden : 0 < (n : ℚ) - 1 := by
    have hnq : (1 : ℚ) < n := by
      exact_mod_cast (by omega : 1 < n)
    linarith
  have he_nonneg : 0 ≤ (e : ℚ) := by
    positivity
  have hscaled_div :
      ((e : ℚ) * (padicValNat p n : ℚ)) / ((n : ℚ) - 1) ≤
        (e : ℚ) / ((p : ℚ) - 1) := by
    calc
      ((e : ℚ) * (padicValNat p n : ℚ)) / ((n : ℚ) - 1) =
          (e : ℚ) * ((padicValNat p n : ℚ) / ((n : ℚ) - 1)) := by
        ring
      _ ≤ (e : ℚ) * (1 / ((p : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left hquot he_nonneg
      _ = (e : ℚ) / ((p : ℚ) - 1) := by
        ring
  have hstrict :
      ((e : ℚ) * (padicValNat p n : ℚ)) / ((n : ℚ) - 1) < (m : ℚ) :=
    lt_of_le_of_lt hscaled_div hm
  have hdenlt :
      (e : ℚ) * (padicValNat p n : ℚ) <
        ((n : ℚ) - 1) * (m : ℚ) := by
    calc
      (e : ℚ) * (padicValNat p n : ℚ) =
          (((e : ℚ) * (padicValNat p n : ℚ)) / ((n : ℚ) - 1)) *
            ((n : ℚ) - 1) := by
        field_simp [hnden.ne']
      _ < (m : ℚ) * ((n : ℚ) - 1) :=
        mul_lt_mul_of_pos_right hstrict hnden
      _ = ((n : ℚ) - 1) * (m : ℚ) := by
        ring
  have hgoal :
      (m : ℚ) <
        (n : ℚ) * (m : ℚ) -
          (e : ℚ) * (padicValNat p n : ℚ) := by
    nlinarith
  have hgoal' :
      (m : ℚ) <
        (((n : ℤ) * m -
          (e : ℤ) * (padicValNat p n : ℤ) : ℤ) : ℚ) := by
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hgoal
  exact_mod_cast hgoal'

end PadicLogArithmetic

/-- If `e` divides the base-change index, the primitive quotient
`e / gcd e e'` is one. -/
theorem nat_div_gcd_eq_one_of_dvd {e e' : ℕ}
    (he : 0 < e) (hdiv : e ∣ e') :
    e / Nat.gcd e e' = 1 := by
  rw [Nat.gcd_eq_left hdiv, Nat.div_self he]

/-- Dividing the lcm by the right input removes exactly the common gcd from
the left input. -/
theorem nat_lcm_div_right_eq_div_gcd {a b : ℕ} (hb : 0 < b) :
    Nat.lcm a b / b = a / Nat.gcd a b := by
  calc
    Nat.lcm a b / b = (a * b / Nat.gcd a b) / b := by
      rfl
    _ = (a * (b / Nat.gcd a b)) / b := by
      rw [Nat.mul_div_assoc a (Nat.gcd_dvd_right a b)]
    _ = ((b / Nat.gcd a b) * a) /
          ((b / Nat.gcd a b) * Nat.gcd a b) := by
      rw [Nat.mul_comm a (b / Nat.gcd a b),
        Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
    _ = a / Nat.gcd a b := by
      rw [Nat.mul_div_mul_left]
      exact Nat.div_pos
        (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b))
        (Nat.gcd_pos_of_pos_right a hb)

/-- Dividing the lcm by the left input removes exactly the common gcd from
the right input. -/
theorem nat_lcm_div_left_eq_div_gcd {a b : ℕ} (ha : 0 < a) :
    Nat.lcm a b / a = b / Nat.gcd a b := by
  simpa [Nat.lcm_comm, Nat.gcd_comm] using
    (nat_lcm_div_right_eq_div_gcd (a := b) (b := a) ha)

/-- If the lcm of two value steps divides `a * c`, the primitive part of
the second step after removing the common gcd with `a` divides `c`. -/
theorem nat_div_gcd_dvd_of_lcm_dvd_mul_left {a b c : ℕ}
    (ha : 0 < a) (hdiv : Nat.lcm a b ∣ a * c) :
    b / Nat.gcd a b ∣ c := by
  have hquot : Nat.lcm a b / a ∣ c := by
    rcases hdiv with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left ha
    have hlcm : a * (Nat.lcm a b / a) = Nat.lcm a b := by
      rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_lcm_left a b)]
    calc
      a * c = Nat.lcm a b * q := hq
      _ = (a * (Nat.lcm a b / a)) * q := by
        rw [hlcm]
      _ = a * ((Nat.lcm a b / a) * q) := by
        rw [mul_assoc]
  simpa [nat_lcm_div_left_eq_div_gcd (a := a) (b := b) ha] using hquot

/-- Symmetric cancellation form: if the lcm divides `c * b`, then the
primitive part of `a` after removing the common gcd with `b` divides `c`. -/
theorem nat_div_gcd_dvd_of_lcm_dvd_mul_right {a b c : ℕ}
    (hb : 0 < b) (hdiv : Nat.lcm a b ∣ c * b) :
    a / Nat.gcd b a ∣ c := by
  have hdiv' : Nat.lcm b a ∣ b * c := by
    simpa [Nat.lcm_comm, mul_comm] using hdiv
  exact nat_div_gcd_dvd_of_lcm_dvd_mul_left
    (a := b) (b := a) (c := c) hb hdiv'

/-- If multiplying by the right branch gives the lcm exactly, the remaining
factor is the primitive left branch after removing the common gcd. -/
theorem nat_eq_div_gcd_of_right_mul_eq_lcm {a b c : ℕ}
    (hb : 0 < b) (h : b * c = Nat.lcm a b) :
    c = a / Nat.gcd a b := by
  calc
    c = Nat.lcm a b / b := by
      exact Nat.eq_div_of_mul_eq_right (ne_of_gt hb) h
    _ = a / Nat.gcd a b :=
      nat_lcm_div_right_eq_div_gcd (a := a) (b := b) hb

/-- Left-handed exact lcm cancellation. -/
theorem nat_eq_div_gcd_of_left_mul_eq_lcm {a b c : ℕ}
    (ha : 0 < a) (h : a * c = Nat.lcm a b) :
    c = b / Nat.gcd a b := by
  calc
    c = Nat.lcm a b / a := by
      exact Nat.eq_div_of_mul_eq_right (ne_of_gt ha) h
    _ = b / Nat.gcd a b :=
      nat_lcm_div_left_eq_div_gcd (a := a) (b := b) ha

/-- If a right-branch multiple divides the lcm, the remaining factor divides
the primitive left branch after removing the common gcd. -/
theorem nat_dvd_div_gcd_of_right_mul_dvd_lcm {a b c : ℕ}
    (hb : 0 < b) (h : b * c ∣ Nat.lcm a b) :
    c ∣ a / Nat.gcd a b := by
  rcases h with ⟨q, hq⟩
  have hmul : b * (c * q) = Nat.lcm a b := by
    simpa [mul_assoc] using hq.symm
  have hquot : c * q = Nat.lcm a b / b :=
    Nat.eq_div_of_mul_eq_right (ne_of_gt hb) hmul
  exact ⟨q, by
    rw [← nat_lcm_div_right_eq_div_gcd (a := a) (b := b) hb]
    exact hquot.symm⟩

/-- Left-handed divisibility form of lcm cancellation. -/
theorem nat_dvd_div_gcd_of_left_mul_dvd_lcm {a b c : ℕ}
    (ha : 0 < a) (h : a * c ∣ Nat.lcm a b) :
    c ∣ b / Nat.gcd a b := by
  rcases h with ⟨q, hq⟩
  have hmul : a * (c * q) = Nat.lcm a b := by
    simpa [mul_assoc] using hq.symm
  have hquot : c * q = Nat.lcm a b / a :=
    Nat.eq_div_of_mul_eq_right (ne_of_gt ha) hmul
  exact ⟨q, by
    rw [← nat_lcm_div_left_eq_div_gcd (a := a) (b := b) ha]
    exact hquot.symm⟩

/-- Arithmetic endpoint for the tame Abhyankar formula: once the actual
common-top calculation supplies `e' * e_top = lcm e e'`, the top ramification
index is the primitive quotient of `e`. -/
theorem nat_abhyankar_quotient_eq_of_right_mul_eq_lcm {e e' eTop : ℕ}
    (he' : 0 < e') (h : e' * eTop = Nat.lcm e e') :
    eTop = e / Nat.gcd e e' :=
  nat_eq_div_gcd_of_right_mul_eq_lcm (a := e) (b := e') (c := eTop) he' h

/-- Divisibility form used before the actual common-top equality is sharpened
to an equality. -/
theorem nat_abhyankar_quotient_dvd_of_right_mul_dvd_lcm {e e' eTop : ℕ}
    (he' : 0 < e') (h : e' * eTop ∣ Nat.lcm e e') :
    eTop ∣ e / Nat.gcd e e' :=
  nat_dvd_div_gcd_of_right_mul_dvd_lcm
    (a := e) (b := e') (c := eTop) he' h

/-- If the lower ramification index already divides the base-change index,
the tame Abhyankar quotient is one. -/
theorem nat_abhyankar_quotient_eq_one_of_dvd {e e' : ℕ}
    (he : 0 < e) (hdiv : e ∣ e') :
    e / Nat.gcd e e' = 1 :=
  nat_div_gcd_eq_one_of_dvd he hdiv

/-- Exact index-one corollary from the common-top lcm equality. -/
theorem nat_abhyankar_index_eq_one_of_right_mul_eq_lcm_of_dvd
    {e e' eTop : ℕ} (he : 0 < e) (he' : 0 < e')
    (hdiv : e ∣ e') (h : e' * eTop = Nat.lcm e e') :
    eTop = 1 := by
  rw [nat_abhyankar_quotient_eq_of_right_mul_eq_lcm he' h,
    nat_abhyankar_quotient_eq_one_of_dvd he hdiv]

end LocalFieldTheory.DiscreteValuationField

end
