-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0067
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import DZ436.P0026
public import Mathlib.RingTheory.RootsOfUnity.Basic

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalProduct
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false
/-!
Proves the formal combinatorial identities behind additivity of the logarithm on products of
principal units.
-/

open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology
noncomputable section

attribute [local instance] Classical.propDecidable

universe u

open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

/-- Proves the bound `e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q ∧ q ≤ e (0 : Fin 2) + e (1 : Fin 2)`. -/
theorem formalLogOnePlusProductArgument_choiceCounts_q_range
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q ∧
      q ≤ e (0 : Fin 2) + e (1 : Fin 2) := by
  exact
    ⟨formalLogOnePlusProductArgument_choiceCounts_left_coord_le_q
        hl hbasic,
      formalLogOnePlusProductArgument_choiceCounts_right_coord_le_q
        hl hbasic,
      formalLogOnePlusProductArgument_choiceCounts_q_le_coord_sum
        hl hbasic⟩

/-- Proves the bound `e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q ∧ q ≤ e (0 : Fin 2) + e (1 : Fin 2)`. -/
theorem formalLogOnePlusProductArgumentBasicFactorChoices_nonempty_q_range
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (h :
      (formalLogOnePlusProductArgumentBasicFactorChoices q e).Nonempty) :
    e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q ∧
      q ≤ e (0 : Fin 2) + e (1 : Fin 2) := by
  rcases h with ⟨l, hl⟩
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  exact formalLogOnePlusProductArgument_choiceCounts_q_range hl.1 hl.2

/-- Establishes the identity `formalLogOnePlusProductArgumentBasicFactorChoices q e = ∅`. -/
theorem formalLogOnePlusProductArgumentBasicFactorChoices_eq_empty_of_q_lt_left_coord
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hleft : q < e (0 : Fin 2)) :
    formalLogOnePlusProductArgumentBasicFactorChoices q e = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.2
  intro l hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  exact
    (not_le_of_gt hleft)
      (formalLogOnePlusProductArgument_choiceCounts_q_range hl.1 hl.2).1

/-- Establishes the identity `formalLogOnePlusProductArgumentBasicFactorChoices q e = ∅`. -/
theorem formalLogOnePlusProductArgumentBasicFactorChoices_eq_empty_of_q_lt_right_coord
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hright : q < e (1 : Fin 2)) :
    formalLogOnePlusProductArgumentBasicFactorChoices q e = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.2
  intro l hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  exact
    (not_le_of_gt hright)
      (formalLogOnePlusProductArgument_choiceCounts_q_range hl.1 hl.2).2.1

/-- Establishes the identity `formalLogOnePlusProductArgumentBasicFactorChoices q e = ∅`. -/
theorem formalLogOnePlusProductArgumentBasicFactorChoices_eq_empty_of_coord_sum_lt_q
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hsum : e (0 : Fin 2) + e (1 : Fin 2) < q) :
    formalLogOnePlusProductArgumentBasicFactorChoices q e = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.2
  intro l hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  exact
    (not_le_of_gt hsum)
      (formalLogOnePlusProductArgument_choiceCounts_q_range hl.1 hl.2).2.2

/--
Establishes the identity `(∏ i ∈ Finset.range q, MvPowerSeries.coeff (l i)
(formalLogOnePlusProductArgument A)) = 1`.
-/
theorem formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_factors_basic
    (A : Type*) [CommRing A] {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      l i = Finsupp.single (0 : Fin 2) 1 ∨
        l i = Finsupp.single (1 : Fin 2) 1 ∨
          l i =
            Finsupp.single (0 : Fin 2) 1 +
              Finsupp.single (1 : Fin 2) 1) :
    (∏ i ∈ Finset.range q,
      MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  rcases hbasic i hi with hleft | hrightOrMixed
  · simp [hleft]
  · rcases hrightOrMixed with hright | hmixed
    · simp [hright]
    · simp [hmixed]

/--
Establishes the identity `(∏ i ∈ Finset.range q, MvPowerSeries.coeff (l i)
(formalLogOnePlusProductArgument A)) = 1`.
-/
theorem formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_basicFactor
    (A : Type*) [CommRing A] {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    (∏ i ∈ Finset.range q,
      MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) = 1 :=
  formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_factors_basic
    A (fun i hi => by
      simpa [formalLogOnePlusProductArgumentBasicFactor] using hbasic i hi)

/--
Establishes the identity `(∏ i ∈ Finset.range q, MvPowerSeries.coeff (l i)
(formalLogOnePlusProductArgument A)) = 1`.
-/
theorem formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_ne_zero
    (A : Type*) [CommRing A] {q : ℕ}
    {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hprod :
      (∏ i ∈ Finset.range q,
        MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) ≠ 0) :
    (∏ i ∈ Finset.range q,
      MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) = 1 := by
  exact
    formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_factors_basic
      A (fun i hi =>
        formalLogOnePlusProductArgument_pow_term_factor_eq_basic_of_prod_ne_zero
          A hprod hi)

/--
Establishes the identity `MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = ∑ l ∈
Finset.finsuppAntidiag (Finset.range q) e, if ∀ i ∈ Finset.range q,
formalLogOnePlusProductArgumentBasicFactor (l i) then (1 : A) else 0`.
-/
theorem formalLogOnePlusProductArgument_pow_coeff_eq_sum_basicFactor
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
      ∑ l ∈ Finset.finsuppAntidiag (Finset.range q) e,
        if ∀ i ∈ Finset.range q,
            formalLogOnePlusProductArgumentBasicFactor (l i)
        then (1 : A) else 0 := by
  classical
  rw [MvPowerSeries.coeff_pow]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hbasic :
      ∀ i ∈ Finset.range q,
        formalLogOnePlusProductArgumentBasicFactor (l i)
  · rw [formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_basicFactor
      A hbasic]
    rw [ite_eq_left hbasic]
  · have hprodZero :
        (∏ i ∈ Finset.range q,
          MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) = 0 := by
      by_contra hprodNe
      apply hbasic
      intro i hi
      exact
        formalLogOnePlusProductArgument_coeff_ne_zero_eq_basic A (l i) (by
          intro hzero
          exact hprodNe (Finset.prod_eq_zero hi hzero))
    rw [hprodZero]
    rw [ite_eq_right hbasic]

/--
Establishes the identity `(∑ l ∈ Finset.finsuppAntidiag (Finset.range q) e, if ∀ i ∈ Finset.range
q, formalLogOnePlusProductArgumentBasicFactor (l i) then (1 : A) else 0) =
((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A)`.
-/
theorem formalLogOnePlusProductArgument_basicFactor_sum_eq_card_choices
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ) :
    (∑ l ∈ Finset.finsuppAntidiag (Finset.range q) e,
      if ∀ i ∈ Finset.range q,
          formalLogOnePlusProductArgumentBasicFactor (l i)
      then (1 : A) else 0) =
      ((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A) := by
  classical
  simp [formalLogOnePlusProductArgumentBasicFactorChoices]

/--
Establishes the identity `MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A)`.
-/
theorem formalLogOnePlusProductArgument_pow_coeff_eq_card_choices
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
      ((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A) := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_sum_basicFactor,
    formalLogOnePlusProductArgument_basicFactor_sum_eq_card_choices]

/--
Establishes the identity `MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0`.
-/
theorem formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_coord_sum_lt
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hsum : e (0 : Fin 2) + e (1 : Fin 2) < q) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0 := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_card_choices,
    formalLogOnePlusProductArgumentBasicFactorChoices_eq_empty_of_coord_sum_lt_q
      hsum]
  simp

/--
Establishes the identity `MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0`.
-/
theorem formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_left_coord_lt
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hleft : q < e (0 : Fin 2)) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0 := by
  classical
  rw [MvPowerSeries.coeff_pow]
  apply Finset.sum_eq_zero
  intro l hl
  rw [Finset.mem_finsuppAntidiag] at hl
  by_cases hprod :
      ∏ i ∈ Finset.range q,
        MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A) = 0
  · exact hprod
  · exfalso
    have hfactor :
        ∀ i ∈ Finset.range q,
          MvPowerSeries.coeff (l i)
            (formalLogOnePlusProductArgument A) ≠ 0 := by
      intro i hi hzero
      exact hprod (Finset.prod_eq_zero hi hzero)
    have hcoord :
        (∑ i ∈ Finset.range q, l i (0 : Fin 2)) = e (0 : Fin 2) := by
      simpa [Finsupp.finsetSum_apply] using
        congrArg (fun m : Fin 2 →₀ ℕ => m (0 : Fin 2)) hl.1
    have hsum_le :
        (∑ i ∈ Finset.range q, l i (0 : Fin 2)) ≤
          ∑ _i ∈ Finset.range q, 1 := by
      exact Finset.sum_le_sum fun i hi =>
        formalLogOnePlusProductArgument_coeff_ne_zero_left_coord_le_one
          A (l i) (hfactor i hi)
    have hcoord_le : e (0 : Fin 2) ≤ q := by
      simpa [hcoord] using hsum_le
    exact (not_lt_of_ge hcoord_le) hleft

/--
Establishes the identity `MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0`.
-/
theorem formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_right_coord_lt
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hright : q < e (1 : Fin 2)) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0 := by
  classical
  rw [MvPowerSeries.coeff_pow]
  apply Finset.sum_eq_zero
  intro l hl
  rw [Finset.mem_finsuppAntidiag] at hl
  by_cases hprod :
      ∏ i ∈ Finset.range q,
        MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A) = 0
  · exact hprod
  · exfalso
    have hfactor :
        ∀ i ∈ Finset.range q,
          MvPowerSeries.coeff (l i)
            (formalLogOnePlusProductArgument A) ≠ 0 := by
      intro i hi hzero
      exact hprod (Finset.prod_eq_zero hi hzero)
    have hcoord :
        (∑ i ∈ Finset.range q, l i (1 : Fin 2)) = e (1 : Fin 2) := by
      simpa [Finsupp.finsetSum_apply] using
        congrArg (fun m : Fin 2 →₀ ℕ => m (1 : Fin 2)) hl.1
    have hsum_le :
        (∑ i ∈ Finset.range q, l i (1 : Fin 2)) ≤
          ∑ _i ∈ Finset.range q, 1 := by
      exact Finset.sum_le_sum fun i hi =>
        formalLogOnePlusProductArgument_coeff_ne_zero_right_coord_le_one
          A (l i) (hfactor i hi)
    have hcoord_le : e (1 : Fin 2) ≤ q := by
      simpa [hcoord] using hsum_le
    exact (not_lt_of_ge hcoord_le) hright

/--
Establishes the identity `MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0`.
-/
theorem formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_degree_lt
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hdegree : Finsupp.degree e < q) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0 := by
  have hnil :
      MvPowerSeries.constantCoeff (formalLogOnePlusProductArgument A) ^ 1 =
        0 := by
    simp [formalLogOnePlusProductArgument_constantCoeff A]
  exact
    MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent
      (f := formalLogOnePlusProductArgument A) (m := 1) hnil
      (d := e) (n := q) (by
        have hs : Finsupp.degree e + 1 ≤ q :=
          Nat.succ_le_of_lt hdegree
        simpa [Nat.add_comm] using hs)

/--
Establishes the identity `PowerSeries.coeff q (PowerSeries.log A) •
MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0`.
-/
theorem formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_degree_lt
    (A : Type*) [CommRing A] [Algebra ℚ A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hdegree : Finsupp.degree e < q) :
    PowerSeries.coeff q (PowerSeries.log A) •
        MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
      0 := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_degree_lt
    A q e hdegree]
  simp

/--
Establishes the identity `PowerSeries.coeff q (PowerSeries.log A) •
MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0`.
-/
theorem formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_left_coord_lt
    (A : Type*) [CommRing A] [Algebra ℚ A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hleft : q < e (0 : Fin 2)) :
    PowerSeries.coeff q (PowerSeries.log A) •
        MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
      0 := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_left_coord_lt
    A q e hleft]
  simp

/--
Establishes the identity `PowerSeries.coeff q (PowerSeries.log A) •
MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0`.
-/
theorem formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_right_coord_lt
    (A : Type*) [CommRing A] [Algebra ℚ A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hright : q < e (1 : Fin 2)) :
    PowerSeries.coeff q (PowerSeries.log A) •
        MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
      0 := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_right_coord_lt
    A q e hright]
  simp

/-- Expands a coefficient of the logarithm substituted at the product
argument as a finite sum bounded by the total degree of the exponent. -/
theorem formalLogOnePlusProductArgument_logSubst_coeff_eq_sum_range_degree_succ
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      ∑ q ∈ Finset.range (Finsupp.degree e + 1),
        PowerSeries.coeff q (PowerSeries.log A) •
          MvPowerSeries.coeff e
            ((formalLogOnePlusProductArgument A) ^ q) := by
  rw [PowerSeries.coeff_subst
    (formalLogOnePlusProductArgument_hasSubst A) (PowerSeries.log A) e]
  apply finsum_eq_sum_of_support_subset
  intro q hq
  by_contra hmem
  rw [Finset.mem_coe, Finset.mem_range] at hmem
  have hdegree : Finsupp.degree e < q := Nat.lt_of_succ_le
    (Nat.le_of_not_gt hmem)
  exact hq
    (formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_degree_lt
      A q e hdegree)

/-- Refines the coefficient expansion to powers at least as large as both
coordinates of the exponent. -/
theorem formalLogOnePlusProductArgument_logSubst_coeff_eq_sum_range_degree_succ_filter_coord_le
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      ∑ q ∈
        (Finset.range (Finsupp.degree e + 1)).filter
          (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
        PowerSeries.coeff q (PowerSeries.log A) •
          MvPowerSeries.coeff e
            ((formalLogOnePlusProductArgument A) ^ q) := by
  rw [formalLogOnePlusProductArgument_logSubst_coeff_eq_sum_range_degree_succ]
  exact
    (Finset.sum_subset (Finset.filter_subset _ _) (fun q hq hnot => by
      by_cases hleft : e (0 : Fin 2) ≤ q
      · by_cases hright : e (1 : Fin 2) ≤ q
        · exfalso
          exact hnot (by simpa [hleft, hright] using hq)
        · exact
            formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_right_coord_lt
              A q e (Nat.lt_of_not_ge hright)
      · exact
          formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_left_coord_lt
            A q e (Nat.lt_of_not_ge hleft))).symm

/--
Establishes the divisibility statement `(MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
formalLogOnePlusProductArgument A - MvPowerSeries.X (0 : Fin 2)`.
-/
theorem formalLogOnePlusProductArgument_sub_leftVariable_dvd_rightVariable
    (A : Type*) [CommRing A] :
    (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
      formalLogOnePlusProductArgument A -
        MvPowerSeries.X (0 : Fin 2) := by
  let X0 : MvPowerSeries (Fin 2) A := MvPowerSeries.X (0 : Fin 2)
  let X1 : MvPowerSeries (Fin 2) A := MvPowerSeries.X (1 : Fin 2)
  refine ⟨1 + X0, ?_⟩
  change formalLogOnePlusProductArgument A - X0 = X1 * (1 + X0)
  simp [formalLogOnePlusProductArgument]
  ring

/--
Establishes the divisibility statement `(MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
formalLogOnePlusProductArgument A - MvPowerSeries.X (1 : Fin 2)`.
-/
theorem formalLogOnePlusProductArgument_sub_rightVariable_dvd_leftVariable
    (A : Type*) [CommRing A] :
    (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
      formalLogOnePlusProductArgument A -
        MvPowerSeries.X (1 : Fin 2) := by
  let X0 : MvPowerSeries (Fin 2) A := MvPowerSeries.X (0 : Fin 2)
  let X1 : MvPowerSeries (Fin 2) A := MvPowerSeries.X (1 : Fin 2)
  refine ⟨1 + X1, ?_⟩
  change formalLogOnePlusProductArgument A - X1 = X0 * (1 + X1)
  simp [formalLogOnePlusProductArgument]
  ring

/--
Establishes the divisibility statement `(MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
(formalLogOnePlusProductArgument A) ^ d - (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A)
^ d`.
-/
theorem formalLogOnePlusProductArgument_pow_sub_leftVariable_pow_dvd_rightVariable
    (A : Type*) [CommRing A] (d : ℕ) :
    (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
      (formalLogOnePlusProductArgument A) ^ d -
        (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d := by
  exact
    (formalLogOnePlusProductArgument_sub_leftVariable_dvd_rightVariable A).trans
      (sub_dvd_pow_sub_pow
        (formalLogOnePlusProductArgument A)
        (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) d)

/--
Establishes the divisibility statement `(MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
(formalLogOnePlusProductArgument A) ^ d - (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A)
^ d`.
-/
theorem formalLogOnePlusProductArgument_pow_sub_rightVariable_pow_dvd_leftVariable
    (A : Type*) [CommRing A] (d : ℕ) :
    (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
      (formalLogOnePlusProductArgument A) ^ d -
        (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d := by
  exact
    (formalLogOnePlusProductArgument_sub_rightVariable_dvd_leftVariable A).trans
      (sub_dvd_pow_sub_pow
        (formalLogOnePlusProductArgument A)
        (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) d)

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
((formalLogOnePlusProductArgument A) ^ d) = MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d)`.
-/
theorem formalLogOnePlusProductArgument_pow_coeff_single_left
    (A : Type*) [CommRing A] (d n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        ((formalLogOnePlusProductArgument A) ^ d) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d) := by
  have hdiv :=
    formalLogOnePlusProductArgument_pow_sub_leftVariable_pow_dvd_rightVariable
      A d
  have hcoeffSub :
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        ((formalLogOnePlusProductArgument A) ^ d -
          (MvPowerSeries.X (0 : Fin 2) :
            MvPowerSeries (Fin 2) A) ^ d) = 0 := by
    have hvanish :=
      (MvPowerSeries.X_pow_dvd_iff
        (s := (1 : Fin 2)) (n := 1)
        (φ := (formalLogOnePlusProductArgument A) ^ d -
          (MvPowerSeries.X (0 : Fin 2) :
            MvPowerSeries (Fin 2) A) ^ d)).1
        (by simpa using hdiv)
    exact hvanish (Finsupp.single (0 : Fin 2) n) (by
      have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
      simp [Finsupp.single_eq_of_ne h10])
  rw [map_sub] at hcoeffSub
  exact sub_eq_zero.mp hcoeffSub

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
((formalLogOnePlusProductArgument A) ^ d) = MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d)`.
-/
theorem formalLogOnePlusProductArgument_pow_coeff_single_right
    (A : Type*) [CommRing A] (d n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        ((formalLogOnePlusProductArgument A) ^ d) =
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d) := by
  have hdiv :=
    formalLogOnePlusProductArgument_pow_sub_rightVariable_pow_dvd_leftVariable
      A d
  have hcoeffSub :
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        ((formalLogOnePlusProductArgument A) ^ d -
          (MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) A) ^ d) = 0 := by
    have hvanish :=
      (MvPowerSeries.X_pow_dvd_iff
        (s := (0 : Fin 2)) (n := 1)
        (φ := (formalLogOnePlusProductArgument A) ^ d -
          (MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) A) ^ d)).1
        (by simpa using hdiv)
    exact hvanish (Finsupp.single (1 : Fin 2) n) (by
      have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
      simp [Finsupp.single_eq_of_ne h01])
  rw [map_sub] at hcoeffSub
  exact sub_eq_zero.mp hcoeffSub

/--
Establishes the identity `MvPowerSeries.coeff e ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin
2) A) ^ d) = if e = Finsupp.single (0 : Fin 2) d then 1 else 0`.
-/
theorem formalLogOnePlusLeftVariable_pow_coeff
    (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ) (d : ℕ) :
    MvPowerSeries.coeff e
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d) =
      if e = Finsupp.single (0 : Fin 2) d then 1 else 0 := by
  simpa using
    MvPowerSeries.coeff_X_pow (R := A) e (0 : Fin 2) d

/--
Establishes the identity `MvPowerSeries.coeff e ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin
2) A) ^ d) = if e = Finsupp.single (1 : Fin 2) d then 1 else 0`.
-/
theorem formalLogOnePlusRightVariable_pow_coeff
    (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ) (d : ℕ) :
    MvPowerSeries.coeff e
        ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d) =
      if e = Finsupp.single (1 : Fin 2) d then 1 else 0 := by
  simpa using
    MvPowerSeries.coeff_X_pow (R := A) e (1 : Fin 2) d

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
(PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) = PowerSeries.coeff n
(PowerSeries.log A)`.
-/
theorem formalLogOnePlusProductArgument_logSubst_coeff_single_left
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  rw [PowerSeries.coeff_subst
    (formalLogOnePlusProductArgument_hasSubst A) (PowerSeries.log A)
    (Finsupp.single (0 : Fin 2) n)]
  rw [finsum_eq_single _ n]
  · rw [formalLogOnePlusProductArgument_pow_coeff_single_left]
    simp [formalLogOnePlusLeftVariable_pow_coeff]
  · intro d hd
    rw [formalLogOnePlusProductArgument_pow_coeff_single_left]
    rw [formalLogOnePlusLeftVariable_pow_coeff]
    have hsingle :
        Finsupp.single (0 : Fin 2) n ≠ Finsupp.single (0 : Fin 2) d := by
      intro h
      apply hd
      have hcoord := congrArg (fun e : Fin 2 →₀ ℕ => e (0 : Fin 2)) h
      simpa using hcoord.symm
    simp [hsingle]

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
(PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) = PowerSeries.coeff n
(PowerSeries.log A)`.
-/
theorem formalLogOnePlusProductArgument_logSubst_coeff_single_right
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  rw [PowerSeries.coeff_subst
    (formalLogOnePlusProductArgument_hasSubst A) (PowerSeries.log A)
    (Finsupp.single (1 : Fin 2) n)]
  rw [finsum_eq_single _ n]
  · rw [formalLogOnePlusProductArgument_pow_coeff_single_right]
    simp [formalLogOnePlusRightVariable_pow_coeff]
  · intro d hd
    rw [formalLogOnePlusProductArgument_pow_coeff_single_right]
    rw [formalLogOnePlusRightVariable_pow_coeff]
    have hsingle :
        Finsupp.single (1 : Fin 2) n ≠ Finsupp.single (1 : Fin 2) d := by
      intro h
      apply hd
      have hcoord := congrArg (fun e : Fin 2 →₀ ℕ => e (1 : Fin 2)) h
      simpa using hcoord.symm
    simp [hsingle]

/-- The formal logarithm `log(1 + X)`, viewed as a two-variable series in the
left variable. -/
noncomputable def formalLogOnePlusLeftVariableLogSubst
    (A : Type*) [CommRing A] [Algebra ℚ A] : MvPowerSeries (Fin 2) A :=
  PowerSeries.subst
    (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A)
    (PowerSeries.log A)

/-- The formal logarithm `log(1 + Y)`, viewed as a two-variable series in the
right variable. -/
noncomputable def formalLogOnePlusRightVariableLogSubst
    (A : Type*) [CommRing A] [Algebra ℚ A] : MvPowerSeries (Fin 2) A :=
  PowerSeries.subst
    (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A)
    (PowerSeries.log A)

/-- The formal right-hand side `log(1 + X) + log(1 + Y)` of the logarithm
product formula. -/
noncomputable def formalLogOnePlusProductRightSide
    (A : Type*) [CommRing A] [Algebra ℚ A] : MvPowerSeries (Fin 2) A :=
  formalLogOnePlusLeftVariableLogSubst A +
    formalLogOnePlusRightVariableLogSubst A

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
(formalLogOnePlusLeftVariableLogSubst A) = PowerSeries.coeff n (PowerSeries.log A)`.
-/
theorem formalLogOnePlusLeftVariableLogSubst_coeff_single
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (formalLogOnePlusLeftVariableLogSubst A) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  simp [formalLogOnePlusLeftVariableLogSubst, PowerSeries.coeff_subst_single]

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
(formalLogOnePlusRightVariableLogSubst A) = PowerSeries.coeff n (PowerSeries.log A)`.
-/
theorem formalLogOnePlusRightVariableLogSubst_coeff_single
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        (formalLogOnePlusRightVariableLogSubst A) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  simp [formalLogOnePlusRightVariableLogSubst, PowerSeries.coeff_subst_single]

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusLeftVariableLogSubst A) = 0`.
-/
theorem formalLogOnePlusLeftVariableLogSubst_coeff_of_ne_axis
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : ∀ d : ℕ, e ≠ Finsupp.single (0 : Fin 2) d) :
    MvPowerSeries.coeff e (formalLogOnePlusLeftVariableLogSubst A) = 0 := by
  simp [formalLogOnePlusLeftVariableLogSubst, PowerSeries.coeff_subst_single, he]

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusRightVariableLogSubst A) = 0`.
-/
theorem formalLogOnePlusRightVariableLogSubst_coeff_of_ne_axis
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : ∀ d : ℕ, e ≠ Finsupp.single (1 : Fin 2) d) :
    MvPowerSeries.coeff e (formalLogOnePlusRightVariableLogSubst A) = 0 := by
  simp [formalLogOnePlusRightVariableLogSubst, PowerSeries.coeff_subst_single, he]

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) =
MvPowerSeries.coeff e (formalLogOnePlusLeftVariableLogSubst A) + MvPowerSeries.coeff e
(formalLogOnePlusRightVariableLogSubst A)`.
-/
theorem formalLogOnePlusProductRightSide_coeff
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) =
      MvPowerSeries.coeff e (formalLogOnePlusLeftVariableLogSubst A) +
        MvPowerSeries.coeff e (formalLogOnePlusRightVariableLogSubst A) := by
  simp [formalLogOnePlusProductRightSide]

/-- The logarithm substituted at the product argument has zero constant
coefficient. -/
theorem formalLogOnePlusProductArgument_logSubst_constantCoeff
    (A : Type*) [CommRing A] [Algebra ℚ A] :
    MvPowerSeries.constantCoeff
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero
    (formalLogOnePlusProductArgument_constantCoeff A)
    (PowerSeries.log A) PowerSeries.constantCoeff_log

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
(formalLogOnePlusProductRightSide A) = PowerSeries.coeff n (PowerSeries.log A)`.
-/
theorem formalLogOnePlusProductRightSide_coeff_single_left
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (formalLogOnePlusProductRightSide A) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  rw [formalLogOnePlusProductRightSide_coeff,
    formalLogOnePlusLeftVariableLogSubst_coeff_single]
  have hright :
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
          (formalLogOnePlusRightVariableLogSubst A) = 0 := by
    by_cases hn : n = 0
    · subst n
      simpa [Finsupp.single_zero] using
        formalLogOnePlusRightVariableLogSubst_coeff_single A 0
    · exact
        formalLogOnePlusRightVariableLogSubst_coeff_of_ne_axis A
          (Finsupp.single (0 : Fin 2) n)
          (fun d h => by
            apply hn
            have hcoord :=
              congrArg (fun e : Fin 2 →₀ ℕ => e (0 : Fin 2)) h
            simpa using hcoord)
  simp [hright]

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
(formalLogOnePlusProductRightSide A) = PowerSeries.coeff n (PowerSeries.log A)`.
-/
theorem formalLogOnePlusProductRightSide_coeff_single_right
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        (formalLogOnePlusProductRightSide A) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  rw [formalLogOnePlusProductRightSide_coeff,
    formalLogOnePlusRightVariableLogSubst_coeff_single]
  have hleft :
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
          (formalLogOnePlusLeftVariableLogSubst A) = 0 := by
    by_cases hn : n = 0
    · subst n
      simpa [Finsupp.single_zero] using
        formalLogOnePlusLeftVariableLogSubst_coeff_single A 0
    · exact
        formalLogOnePlusLeftVariableLogSubst_coeff_of_ne_axis A
          (Finsupp.single (1 : Fin 2) n)
          (fun d h => by
            apply hn
            have hcoord :=
              congrArg (fun e : Fin 2 →₀ ℕ => e (1 : Fin 2)) h
            simpa using hcoord)
  abel_nf
  simp [hleft]

/-- Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) = 0`. -/
theorem formalLogOnePlusProductRightSide_coeff_of_ne_axes
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (heLeft : ∀ d : ℕ, e ≠ Finsupp.single (0 : Fin 2) d)
    (heRight : ∀ d : ℕ, e ≠ Finsupp.single (1 : Fin 2) d) :
    MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) = 0 := by
  rw [formalLogOnePlusProductRightSide_coeff]
  simp [formalLogOnePlusLeftVariableLogSubst_coeff_of_ne_axis A e heLeft,
    formalLogOnePlusRightVariableLogSubst_coeff_of_ne_axis A e heRight]

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
(PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) = MvPowerSeries.coeff
(Finsupp.single (0 : Fin 2) n) (formalLogOnePlusProductRightSide A)`.
-/
theorem formalLogOnePlusProductFormula_coeff_single_left
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (formalLogOnePlusProductRightSide A) := by
  rw [formalLogOnePlusProductArgument_logSubst_coeff_single_left,
    formalLogOnePlusProductRightSide_coeff_single_left]

/--
Establishes the identity `MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
(PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) = MvPowerSeries.coeff
(Finsupp.single (1 : Fin 2) n) (formalLogOnePlusProductRightSide A)`.
-/
theorem formalLogOnePlusProductFormula_coeff_single_right
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        (formalLogOnePlusProductRightSide A) := by
  rw [formalLogOnePlusProductArgument_logSubst_coeff_single_right,
    formalLogOnePlusProductRightSide_coeff_single_right]

/-- Establishes the identity `e = Finsupp.single (0 : Fin 2) (e (0 : Fin 2))`. -/
theorem finsupp_fin_two_eq_single_left_of_right_eq_zero
    (e : Fin 2 →₀ ℕ) (he : e (1 : Fin 2) = 0) :
    e = Finsupp.single (0 : Fin 2) (e (0 : Fin 2)) := by
  ext i
  fin_cases i <;> simp [he]

/-- Establishes the identity `e = Finsupp.single (1 : Fin 2) (e (1 : Fin 2))`. -/
theorem finsupp_fin_two_eq_single_right_of_left_eq_zero
    (e : Fin 2 →₀ ℕ) (he : e (0 : Fin 2) = 0) :
    e = Finsupp.single (1 : Fin 2) (e (1 : Fin 2)) := by
  ext i
  fin_cases i <;> simp [he]

/-- Establishes the strict bound `0 < e (0 : Fin 2)`. -/
theorem finsupp_fin_two_left_pos_of_not_right_axis
    (e : Fin 2 →₀ ℕ)
    (he : ∀ d : ℕ, e ≠ Finsupp.single (1 : Fin 2) d) :
    0 < e (0 : Fin 2) := by
  apply Nat.pos_of_ne_zero
  intro hzero
  exact he (e (1 : Fin 2))
    (finsupp_fin_two_eq_single_right_of_left_eq_zero e hzero)

/-- Establishes the strict bound `0 < e (1 : Fin 2)`. -/
theorem finsupp_fin_two_right_pos_of_not_left_axis
    (e : Fin 2 →₀ ℕ)
    (he : ∀ d : ℕ, e ≠ Finsupp.single (0 : Fin 2) d) :
    0 < e (1 : Fin 2) := by
  apply Nat.pos_of_ne_zero
  intro hzero
  exact he (e (0 : Fin 2))
    (finsupp_fin_two_eq_single_left_of_right_eq_zero e hzero)

/-- Establishes the identity `Finsupp.degree e = e (0 : Fin 2) + e (1 : Fin 2)`. -/
theorem finsupp_fin_two_degree_eq (e : Fin 2 →₀ ℕ) :
    Finsupp.degree e = e (0 : Fin 2) + e (1 : Fin 2) := by
  classical
  have huniv :
      (Finset.univ : Finset (Fin 2)) =
        {0, 1} := by
    ext i
    fin_cases i <;> simp
  rw [Finsupp.degree_eq_sum, huniv]
  simp

/-- Establishes the inequality `e ≠ Finsupp.single (0 : Fin 2) d`. -/
theorem finsupp_fin_two_ne_single_left_of_right_pos
    (e : Fin 2 →₀ ℕ) (hpos : 0 < e (1 : Fin 2)) (d : ℕ) :
    e ≠ Finsupp.single (0 : Fin 2) d := by
  intro h
  have hcoord : e (1 : Fin 2) = 0 := by
    simp [h]
  exact (Nat.ne_of_gt hpos) hcoord

/-- Establishes the inequality `e ≠ Finsupp.single (1 : Fin 2) d`. -/
theorem finsupp_fin_two_ne_single_right_of_left_pos
    (e : Fin 2 →₀ ℕ) (hpos : 0 < e (0 : Fin 2)) (d : ℕ) :
    e ≠ Finsupp.single (1 : Fin 2) d := by
  intro h
  have hcoord : e (0 : Fin 2) = 0 := by
    simp [h]
  exact (Nat.ne_of_gt hpos) hcoord

/-- Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) = 0`. -/
theorem formalLogOnePlusProductRightSide_coeff_of_pos_coords
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) = 0 :=
  formalLogOnePlusProductRightSide_coeff_of_ne_axes A e
    (finsupp_fin_two_ne_single_left_of_right_pos e hright)
    (finsupp_fin_two_ne_single_right_of_left_pos e hleft)

/-- On the left coordinate axis, the substituted logarithm and the proposed
right-hand side have the same coefficient. -/
theorem formalLogOnePlusProductFormula_coeff_of_right_coord_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : e (1 : Fin 2) = 0) :
    MvPowerSeries.coeff e
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) := by
  rw [finsupp_fin_two_eq_single_left_of_right_eq_zero e he]
  exact formalLogOnePlusProductFormula_coeff_single_left A (e (0 : Fin 2))

/-- On the right coordinate axis, the substituted logarithm and the proposed
right-hand side have the same coefficient. -/
theorem formalLogOnePlusProductFormula_coeff_of_left_coord_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : e (0 : Fin 2) = 0) :
    MvPowerSeries.coeff e
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) := by
  rw [finsupp_fin_two_eq_single_right_of_left_eq_zero e he]
  exact formalLogOnePlusProductFormula_coeff_single_right A (e (1 : Fin 2))

/-- Difference between the two formal sides of the logarithm product formula.
The remaining proof of the formal identity is exactly the vanishing of this
series on mixed monomials. -/
noncomputable def formalLogOnePlusProductFormulaDefect
    (A : Type*) [CommRing A] [Algebra ℚ A] : MvPowerSeries (Fin 2) A :=
  PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A) -
      formalLogOnePlusProductRightSide A

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductFormulaDefect A) = 0`.
-/
theorem formalLogOnePlusProductFormulaDefect_coeff_of_right_coord_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : e (1 : Fin 2) = 0) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) = 0 := by
  simp [formalLogOnePlusProductFormulaDefect,
    formalLogOnePlusProductFormula_coeff_of_right_coord_zero A e he]

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductFormulaDefect A) = 0`.
-/
theorem formalLogOnePlusProductFormulaDefect_coeff_of_left_coord_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : e (0 : Fin 2) = 0) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) = 0 := by
  simp [formalLogOnePlusProductFormulaDefect,
    formalLogOnePlusProductFormula_coeff_of_left_coord_zero A e he]

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductFormulaDefect A) = ∑ q ∈
(Finset.range (Finsupp.degree e + 1)).filter (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
PowerSeries.coeff q (PowerSeries.log A) • MvPowerSeries.coeff e
((formalLogOnePlusProductArgument A) ^ q)`.
-/
theorem formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_range_degree_succ_filter_coord_le
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) =
      ∑ q ∈
        (Finset.range (Finsupp.degree e + 1)).filter
          (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
        PowerSeries.coeff q (PowerSeries.log A) •
          MvPowerSeries.coeff e
            ((formalLogOnePlusProductArgument A) ^ q) := by
  simp [formalLogOnePlusProductFormulaDefect,
    formalLogOnePlusProductRightSide_coeff_of_pos_coords A e hleft hright,
    formalLogOnePlusProductArgument_logSubst_coeff_eq_sum_range_degree_succ_filter_coord_le]

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductFormulaDefect A) = ∑ q ∈
(Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 :
Fin 2) ≤ q), PowerSeries.coeff q (PowerSeries.log A) • MvPowerSeries.coeff e
((formalLogOnePlusProductArgument A) ^ q)`.
-/
theorem formalProductDefect_coeff_pos_eq_filtered_sum
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) =
      ∑ q ∈
        (Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter
          (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
        PowerSeries.coeff q (PowerSeries.log A) •
          MvPowerSeries.coeff e
            ((formalLogOnePlusProductArgument A) ^ q) := by
  rw [formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_range_degree_succ_filter_coord_le
    A e hleft hright]
  rw [finsupp_fin_two_degree_eq]

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductFormulaDefect A) = ∑ q ∈
(Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 :
Fin 2) ≤ q), PowerSeries.coeff q (PowerSeries.log A) • (∑ l ∈ Finset.finsuppAntidiag
(Finset.range q) e, if ∀ i ∈ Finset.range q, formalLogOnePlusProductArgumentBasicFactor (l i) then
(1 : A) else 0)`.
-/
theorem formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_basicFactor
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) =
      ∑ q ∈
        (Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter
          (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
        PowerSeries.coeff q (PowerSeries.log A) •
          (∑ l ∈ Finset.finsuppAntidiag (Finset.range q) e,
            if ∀ i ∈ Finset.range q,
                formalLogOnePlusProductArgumentBasicFactor (l i)
            then (1 : A) else 0) := by
  rw [formalProductDefect_coeff_pos_eq_filtered_sum
    A e hleft hright]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_sum_basicFactor]

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductFormulaDefect A) = ∑ q ∈
(Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 :
Fin 2) ≤ q), PowerSeries.coeff q (PowerSeries.log A) •
((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A)`.
-/
theorem formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_card_choices
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) =
      ∑ q ∈
        (Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter
          (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
        PowerSeries.coeff q (PowerSeries.log A) •
          ((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A) := by
  rw [formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_basicFactor
    A e hleft hright]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [formalLogOnePlusProductArgument_basicFactor_sum_eq_card_choices]

/--
Establishes the identity `(∑ q ∈ (Finset.range (a + b + 1)).filter (fun q => a ≤ q ∧ b ≤ q), F q)
= ∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b), F (a + b - m)`.
-/
theorem sum_range_add_filter_coord_le_reindex
    {R : Type*} [AddCommMonoid R] (a b : ℕ) (F : ℕ → R) :
    (∑ q ∈ (Finset.range (a + b + 1)).filter (fun q => a ≤ q ∧ b ≤ q),
      F q) =
      ∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
        F (a + b - m) := by
  refine Finset.sum_bij'
    (fun q _ => a + b - q)
    (fun m _ => a + b - m)
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    constructor
    · rw [Finset.mem_range]
      omega
    · omega
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    have hmle_a : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have hmle_b : m ≤ b := hm.2
    have hleftRewrite : a + b - m = a + (b - m) := by
      exact Nat.add_sub_assoc hmle_b a
    have hrightRewrite : a + b - m = b + (a - m) := by
      rw [Nat.add_comm a b]
      exact Nat.add_sub_assoc hmle_a b
    constructor
    · rw [Finset.mem_range]
      omega
    · constructor
      · rw [hleftRewrite]
        omega
      · rw [hrightRewrite]
        omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    have hqle : q ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq.1)
    exact Nat.sub_sub_self hqle
  · intro m hm
    rw [Finset.mem_filter] at hm
    have hmle_a : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have hmle : m ≤ a + b := by omega
    exact Nat.sub_sub_self hmle
  · intro q hq
    rw [Finset.mem_filter] at hq
    have hqle : q ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq.1)
    simp [Nat.sub_sub_self hqle]

/--
Establishes the identity `(∑ m ∈ Finset.range (a + 1), ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
(Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) = 0`.
-/
theorem formalLogOnePlusProduct_alternating_sum_choose_eq_zero
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∑ m ∈ Finset.range (a + 1),
      ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
        (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) = 0 := by
  let P : ℚ[X] := X + 1
  have hcoeff :
      (∑ m ∈ Finset.range (a + 1),
        ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) =
        (∑ m ∈ Finset.range (a + 1),
            C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
              P ^ (a + b - 1 - m)).coeff (a - 1) := by
    have hsumcoeff :
        (∑ m ∈ Finset.range (a + 1),
            C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
              P ^ (a + b - 1 - m)).coeff (a - 1) =
          ∑ m ∈ Finset.range (a + 1),
            (C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
                P ^ (a + b - 1 - m)).coeff (a - 1) := by
      simp
    rw [hsumcoeff]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hpowcoeff :
        (P ^ (a + b - 1 - m)).coeff (a - 1) =
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ) := by
      dsimp [P]
      rw [Polynomial.coeff_X_add_one_pow]
    rw [hpowcoeff]
  rw [hcoeff]
  have hpoly :
      (∑ m ∈ Finset.range (a + 1),
        C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
          P ^ (a + b - 1 - m)) =
        X ^ a * P ^ (b - 1) := by
    calc
      (∑ m ∈ Finset.range (a + 1),
        C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
          P ^ (a + b - 1 - m))
          =
        ∑ k ∈ Finset.range (a + 1),
          C (((-1 : ℚ) ^ (a - k)) * (Nat.choose a (a - k) : ℚ)) *
            P ^ (a + b - 1 - (a - k)) := by
            simpa using
              (Finset.sum_range_reflect
                (fun m =>
                  C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
                    P ^ (a + b - 1 - m)) (a + 1)).symm
      _ =
        ∑ k ∈ Finset.range (a + 1),
          C (((-1 : ℚ) ^ (k + a)) * (Nat.choose a k : ℚ)) *
            P ^ (k + (b - 1)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hk_le : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hchoose : Nat.choose a (a - k) = Nat.choose a k :=
              Nat.choose_symm hk_le
            have hpow : ((-1 : ℚ) ^ (a - k)) = (-1 : ℚ) ^ (k + a) := by
              have hadd : k + a = a - k + 2 * k := by omega
              rw [hadd, pow_add, pow_mul]
              simp [pow_two]
            have hexp : a + b - 1 - (a - k) = k + (b - 1) := by omega
            rw [hchoose, hpow, hexp]
      _ =
        (∑ k ∈ Finset.range (a + 1),
          C (((-1 : ℚ) ^ (k + a)) * (Nat.choose a k : ℚ)) *
            P ^ k) * P ^ (b - 1) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k hk
            rw [pow_add]
            ring
      _ = (P - 1) ^ a * P ^ (b - 1) := by
            rw [sub_pow]
            simp [P, mul_assoc, mul_comm]
      _ = X ^ a * P ^ (b - 1) := by
            simp [P]
  rw [hpoly]
  have hdiv : X ^ a ∣ (X ^ a * P ^ (b - 1) : ℚ[X]) := ⟨P ^ (b - 1), rfl⟩
  exact
    (Polynomial.X_pow_dvd_iff.mp hdiv (a - 1)
      (Nat.sub_lt ha Nat.one_pos))

/--
Establishes the identity `(∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b), ((-1 : ℚ) ^ m) *
(Nat.choose a m : ℚ) * (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) = 0`.
-/
theorem formalLogOnePlusProduct_alternating_sum_choose_filter_eq_zero
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
      ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
        (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) = 0 := by
  rw [← formalLogOnePlusProduct_alternating_sum_choose_eq_zero a b ha hb]
  exact
    (Finset.sum_subset (Finset.filter_subset _ _) (fun m hm hnot => by
      have hle_a : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hlt_b : b < m := Nat.lt_of_not_ge (by
        intro hmb
        exact hnot (Finset.mem_filter.mpr ⟨hm, hmb⟩))
      have hchooseZero :
          Nat.choose (a + b - 1 - m) (a - 1) = 0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      change
        ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ) = 0
      rw [hchooseZero]
      simp))

/--
After the substitution `q = a + b - m`, the mixed logarithmic coefficient rewrites as the
corresponding alternating binomial term.
-/
theorem formalLogOnePlusProduct_rational_mixed_reindexed_term
    (a b m : ℕ) (ha : 0 < a) (hmle_a : m ≤ a) (hmle_b : m ≤ b) :
    let q := a + b - m
    (a : ℚ) *
        (((-1 : ℚ) ^ (q - 1) / (q : ℚ)) *
          ((Nat.choose q m * Nat.choose (q - m) (q - b) : ℕ) : ℚ)) =
      ((-1 : ℚ) ^ (a + b - 1)) *
        (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) := by
  intro q
  subst q
  have hqpos : 0 < a + b - m := by omega
  have hq_ne : ((a + b - m : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hqpos)
  have hq_sub_b : a + b - m - b = a - m := by omega
  have hq_pred : a + b - m - 1 = a + b - 1 - m := by omega
  have hprodNat :
      Nat.choose (a + b - m) m *
          Nat.choose (a + b - m - m) (a + b - m - b) =
        Nat.choose (a + b - m) a * Nat.choose a m := by
    rw [hq_sub_b]
    exact
      (Nat.choose_mul (n := a + b - m) (k := a) (s := m) hmle_a).symm
  have hsuccNat :
      (a + b - m) * Nat.choose (a + b - m - 1) (a - 1) =
        Nat.choose (a + b - m) a * a := by
    calc
      (a + b - m) * Nat.choose (a + b - m - 1) (a - 1)
          =
        ((a + b - m - 1) + 1) *
          Nat.choose (a + b - m - 1) (a - 1) := by
            rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hqpos)]
      _ =
        Nat.choose ((a + b - m - 1) + 1) ((a - 1) + 1) *
          ((a - 1) + 1) := by
            exact Nat.add_one_mul_choose_eq (a + b - m - 1) (a - 1)
      _ = Nat.choose (a + b - m) a * a := by
            rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hqpos),
              Nat.sub_add_cancel (Nat.succ_le_of_lt ha)]
  have hsuccQ :
      ((a + b - m : ℕ) : ℚ) *
          (Nat.choose (a + b - m - 1) (a - 1) : ℚ) =
        (Nat.choose (a + b - m) a : ℚ) * (a : ℚ) := by
    exact_mod_cast hsuccNat
  have hsuccQ' :
      ((a + b - m : ℕ) : ℚ) *
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ) =
        (Nat.choose (a + b - m) a : ℚ) * (a : ℚ) := by
    simpa [hq_pred] using hsuccQ
  have hsign :
      (-1 : ℚ) ^ (a + b - m - 1) =
        (-1 : ℚ) ^ (a + b - 1) * (-1 : ℚ) ^ m := by
    calc
      (-1 : ℚ) ^ (a + b - m - 1)
          = (-1 : ℚ) ^ ((a + b - 1) + m) := by
            have hadd : (a + b - 1) + m = a + b - m - 1 + 2 * m := by
              omega
            rw [hadd, pow_add, pow_mul]
            simp [pow_two]
      _ = (-1 : ℚ) ^ (a + b - 1) * (-1 : ℚ) ^ m := by
            rw [pow_add]
  rw [hprodNat, hsign]
  field_simp [hq_ne]
  rw [Nat.cast_mul]
  calc
    (a : ℚ) *
        ((Nat.choose (a + b - m) a : ℚ) * (Nat.choose a m : ℚ))
        =
      ((Nat.choose (a + b - m) a : ℚ) * (a : ℚ)) *
        (Nat.choose a m : ℚ) := by
          ring
    _ =
      (((a + b - m : ℕ) : ℚ) *
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) *
        (Nat.choose a m : ℚ) := by
          rw [← hsuccQ']
    _ =
      ((a + b - m : ℕ) : ℚ) * (Nat.choose a m : ℚ) *
        (Nat.choose (a + b - 1 - m) (a - 1) : ℚ) := by
          ring

/--
Establishes the identity `(∑ q ∈ (Finset.range (a + b + 1)).filter (fun q : ℕ => a ≤ q ∧ b ≤ q),
(((-1 : ℚ) ^ (q - 1) / (q : ℚ)) * ((Nat.choose q (a + b - q) * Nat.choose (q - (a + b - q)) (q -
b) : ℕ) : ℚ))) = 0`.
-/
theorem formalLogOnePlusProduct_rational_mixed_sum_eq_zero
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∑ q ∈
      (Finset.range (a + b + 1)).filter (fun q : ℕ => a ≤ q ∧ b ≤ q),
      (((-1 : ℚ) ^ (q - 1) / (q : ℚ)) *
        ((Nat.choose q (a + b - q) *
          Nat.choose (q - (a + b - q)) (q - b) : ℕ) : ℚ))) = 0 := by
  let F : ℕ → ℚ := fun q =>
    (((-1 : ℚ) ^ (q - 1) / (q : ℚ)) *
      ((Nat.choose q (a + b - q) *
        Nat.choose (q - (a + b - q)) (q - b) : ℕ) : ℚ))
  change
    (∑ q ∈
      (Finset.range (a + b + 1)).filter (fun q : ℕ => a ≤ q ∧ b ≤ q),
      F q) = 0
  rw [sum_range_add_filter_coord_le_reindex a b F]
  have haQ : (a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ha)
  apply (mul_eq_zero.mp ?_).resolve_left haQ
  calc
    (a : ℚ) *
        (∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
          F (a + b - m))
        =
      ∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
        (a : ℚ) * F (a + b - m) := by
          rw [Finset.mul_sum]
    _ =
      ∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
        ((-1 : ℚ) ^ (a + b - 1)) *
          (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
            (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.mem_filter] at hm
          have hmle_a : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
          have hmle_b : m ≤ b := hm.2
          have hmle_sum : m ≤ a + b := by omega
          have hsub : a + b - (a + b - m) = m := Nat.sub_sub_self hmle_sum
          change
            (a : ℚ) *
                (((-1 : ℚ) ^ (a + b - m - 1) /
                    ((a + b - m : ℕ) : ℚ)) *
                  ((Nat.choose (a + b - m) (a + b - (a + b - m)) *
                    Nat.choose
                      (a + b - m - (a + b - (a + b - m)))
                      (a + b - m - b) : ℕ) : ℚ)) =
              ((-1 : ℚ) ^ (a + b - 1)) *
                (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
                  (Nat.choose (a + b - 1 - m) (a - 1) : ℚ))
          rw [hsub]
          exact formalLogOnePlusProduct_rational_mixed_reindexed_term
            a b m ha hmle_a hmle_b
    _ =
      ((-1 : ℚ) ^ (a + b - 1)) *
        (∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
          ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
            (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) := by
          rw [Finset.mul_sum]
    _ = 0 := by
          rw [formalLogOnePlusProduct_alternating_sum_choose_filter_eq_zero
            a b ha hb]
          simp

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductFormulaDefect A) = 0`.
-/
theorem formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) = 0 := by
  rw [formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_card_choices
    A e hleft hright]
  let S :=
    (Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter
      (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q)
  let T : ℕ → ℚ := fun q =>
    (((-1 : ℚ) ^ (q - 1) / (q : ℚ)) *
      ((Nat.choose q (e (0 : Fin 2) + e (1 : Fin 2) - q) *
        Nat.choose
          (q - (e (0 : Fin 2) + e (1 : Fin 2) - q))
          (q - e (1 : Fin 2)) : ℕ) : ℚ))
  change
    (∑ q ∈ S,
      PowerSeries.coeff q (PowerSeries.log A) •
        ((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A)) = 0
  calc
    (∑ q ∈ S,
      PowerSeries.coeff q (PowerSeries.log A) •
        ((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A))
        = ∑ q ∈ S, algebraMap ℚ A (T q) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hqmem := (Finset.mem_filter.mp hq)
          have hqleft : e (0 : Fin 2) ≤ q := hqmem.2.1
          have hqright : e (1 : Fin 2) ≤ q := hqmem.2.2
          have hqsum : q ≤ e (0 : Fin 2) + e (1 : Fin 2) :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hqmem.1)
          rw [formalLogOnePlusProductArgumentBasicFactorChoices_card_eq_choose_mul_choose
            hqleft hqright hqsum]
          have hqpos : 0 < q := lt_of_lt_of_le hleft hqleft
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
            (Nat.ne_of_gt hqpos)
          simp [T, smul_eq_mul, pow_succ]
    _ = algebraMap ℚ A (∑ q ∈ S, T q) := by
          rw [map_sum]
    _ = 0 := by
          rw [formalLogOnePlusProduct_rational_mixed_sum_eq_zero
            (e (0 : Fin 2)) (e (1 : Fin 2)) hleft hright]
          simp

/--
Establishes the identity `MvPowerSeries.coeff e (formalLogOnePlusProductFormulaDefect A) = 0`.
-/
theorem formalLogOnePlusProductFormulaDefect_coeff_eq_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) = 0 := by
  by_cases h0 : e (0 : Fin 2) = 0
  · exact formalLogOnePlusProductFormulaDefect_coeff_of_left_coord_zero
      A e h0
  · by_cases h1 : e (1 : Fin 2) = 0
    · exact formalLogOnePlusProductFormulaDefect_coeff_of_right_coord_zero
        A e h1
    · exact formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_zero
        A e (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h1)

/-- The formal logarithm product formula
`log ((1 + X) * (1 + Y)) = log (1 + X) + log (1 + Y)`. -/
theorem formalLogOnePlusProductFormula
    (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A) =
      formalLogOnePlusProductRightSide A := by
  ext e
  have h := formalLogOnePlusProductFormulaDefect_coeff_eq_zero A e
  have hsub :
      MvPowerSeries.coeff e
          (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) -
        MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) = 0 := by
    simpa [formalLogOnePlusProductFormulaDefect] using h
  exact sub_eq_zero.mp hsub

/-- For finitely many variables, a family is a valid `MvPowerSeries`
evaluation point as soon as every coordinate is topologically nilpotent. -/
theorem mvPowerSeries_hasEval_of_finite_topologicallyNilpotent
    {σ : Type*} {S : Type*} [CommRing S] [TopologicalSpace S] [Finite σ]
    {a : σ → S} (hpow : ∀ s, IsTopologicallyNilpotent (a s)) :
    MvPowerSeries.HasEval a := by
  refine ⟨hpow, ?_⟩
  rw [Filter.cofinite_eq_bot]
  exact Filter.tendsto_bot

/-- Two topologically nilpotent elements give a valid evaluation point for
the two-variable product formula. -/
theorem mvPowerSeries_hasEval_fin_two
    {S : Type*} [CommRing S] [TopologicalSpace S] {x y : S}
    (hx : IsTopologicallyNilpotent x) (hy : IsTopologicallyNilpotent y) :
    MvPowerSeries.HasEval (fun i : Fin 2 => if i = 0 then x else y) := by
  apply mvPowerSeries_hasEval_of_finite_topologicallyNilpotent
  intro i
  fin_cases i <;> simp [hx, hy]

/-- Evaluating the formal logarithm product identity at any convergent
two-variable point preserves the identity.  This is the formal-to-analytic
entry point for the field-unit logarithm theorem. -/
theorem formalLogOnePlusProductFormula_aeval
    (A : Type*) [CommRing A] [Algebra ℚ A]
    [UniformSpace A] [IsUniformAddGroup A]
    [CompleteSpace A] [T2Space A] [IsTopologicalRing A]
    [IsLinearTopology A A]
    {a : Fin 2 → A} (ha : MvPowerSeries.HasEval a) :
    MvPowerSeries.aeval ha
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      MvPowerSeries.aeval ha (formalLogOnePlusProductRightSide A) := by
  exact congrArg (fun f => MvPowerSeries.aeval ha f)
    (formalLogOnePlusProductFormula A)

/-- The value of the monomial indexed by a finitely supported exponent at a
chosen evaluation point. -/
noncomputable def mvPowerSeriesMonomialValue
    {σ : Type*} {A : Type*} [CommMonoid A]
    (a : σ → A) (d : σ →₀ ℕ) : A :=
  d.prod fun s e => a s ^ e

/-- For each fixed degree `q`, the polynomial product argument has the expected
finite monomial evaluation at `(x,y)`.  This is the finite-stage bridge used
before turning the substituted formal logarithm into the field-valued product
logarithm. -/
theorem formalLogOnePlusProductArgument_pow_monomialValue_sum_eq
    (A : Type*) [CommRing A] (x y : A) (q : ℕ) :
    (∑ d ∈ (formalLogOnePlusProductArgumentPolynomial A ^ q).support,
      MvPowerSeries.coeff d ((formalLogOnePlusProductArgument A) ^ q) *
        mvPowerSeriesMonomialValue
          (fun i : Fin 2 => if i = 0 then x else y) d) =
      (x + y + x * y) ^ q := by
  classical
  let P : MvPolynomial (Fin 2) A :=
    formalLogOnePlusProductArgumentPolynomial A
  let a : Fin 2 → A := fun i => if i = 0 then x else y
  have hpow :
      ((P ^ q : MvPolynomial (Fin 2) A) : MvPowerSeries (Fin 2) A) =
        (formalLogOnePlusProductArgument A) ^ q := by
    simp [P, formalLogOnePlusProductArgument_eq_coe_polynomial]
  calc
    (∑ d ∈ (formalLogOnePlusProductArgumentPolynomial A ^ q).support,
      MvPowerSeries.coeff d ((formalLogOnePlusProductArgument A) ^ q) *
        mvPowerSeriesMonomialValue
          (fun i : Fin 2 => if i = 0 then x else y) d)
        =
      ∑ d ∈ (P ^ q).support,
        (P ^ q).coeff d * d.prod (fun i e => a i ^ e) := by
          subst P
          subst a
          apply Finset.sum_congr rfl
          intro d hd
          rw [← hpow, MvPolynomial.coeff_coe]
          simp [mvPowerSeriesMonomialValue]
    _ = MvPolynomial.eval a (P ^ q) := by
          rw [MvPolynomial.eval_eq]
          simp [Finsupp.prod]
    _ = (MvPolynomial.eval a P) ^ q := by
          simp
    _ = (x + y + x * y) ^ q := by
          simp [P, a]

/-- For each fixed degree `q`, the monomial family coming from the `q`-th
power of the product argument is finitely supported and sums to
`(x + y + xy)^q`. -/
theorem hasSum_formalLogOnePlusProductArgument_pow_monomialValue_pair
    (A : Type*) [CommRing A] [TopologicalSpace A] (x y : A) (q : ℕ) :
    HasSum
      (fun d : Fin 2 →₀ ℕ =>
        MvPowerSeries.coeff d ((formalLogOnePlusProductArgument A) ^ q) *
          mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) d)
      ((x + y + x * y) ^ q) := by
  classical
  let P : MvPolynomial (Fin 2) A :=
    formalLogOnePlusProductArgumentPolynomial A
  let term : (Fin 2 →₀ ℕ) → A := fun d =>
    MvPowerSeries.coeff d ((formalLogOnePlusProductArgument A) ^ q) *
      mvPowerSeriesMonomialValue
        (fun i : Fin 2 => if i = 0 then x else y) d
  have hpow :
      ((P ^ q : MvPolynomial (Fin 2) A) : MvPowerSeries (Fin 2) A) =
        (formalLogOnePlusProductArgument A) ^ q := by
    simp [P, formalLogOnePlusProductArgument_eq_coe_polynomial]
  have hzero :
      ∀ d ∉ (formalLogOnePlusProductArgumentPolynomial A ^ q).support,
        term d = 0 := by
    intro d hd
    have hcoeff_poly :
        (formalLogOnePlusProductArgumentPolynomial A ^ q).coeff d = 0 :=
      by
        by_contra hne
        exact hd (MvPolynomial.mem_support_iff.mpr hne)
    have hcoeff_poly_P : (P ^ q).coeff d = 0 := by
      simpa [P] using hcoeff_poly
    have hcoeff :
        MvPowerSeries.coeff d
            ((formalLogOnePlusProductArgument A) ^ q) = 0 := by
      rw [← hpow]
      rw [MvPolynomial.coeff_coe]
      exact hcoeff_poly_P
    simp [term, hcoeff]
  have hfinite : HasSum term
      (∑ d ∈ (formalLogOnePlusProductArgumentPolynomial A ^ q).support,
        term d) :=
    hasSum_sum_of_ne_finset_zero hzero
  have hsum :
      (∑ d ∈ (formalLogOnePlusProductArgumentPolynomial A ^ q).support,
        term d) =
        (x + y + x * y) ^ q := by
    simpa [term] using
      formalLogOnePlusProductArgument_pow_monomialValue_sum_eq A x y q
  simpa [hsum, term] using hfinite

/-- Fixed-degree product-argument monomial evaluation after multiplying by an
outer logarithm coefficient. -/
theorem hasSum_formalLogOnePlusProductArgument_pow_monomialValue_pair_mul_left
    (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalSemiring A]
    (c x y : A) (q : ℕ) :
    HasSum
      (fun d : Fin 2 →₀ ℕ =>
        c * MvPowerSeries.coeff d ((formalLogOnePlusProductArgument A) ^ q) *
          mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) d)
      (c * (x + y + x * y) ^ q) := by
  refine
    ((hasSum_formalLogOnePlusProductArgument_pow_monomialValue_pair
      A x y q).mul_left c).congr_fun ?_
  intro d
  ring

/-- Field- or ring-valued monomial-sum form of the formal logarithm product
identity.  Unlike `formalLogOnePlusProductFormula_aeval`, this statement only
uses equality of the coefficient functions and `HasSum` uniqueness, so it does
not require the target ring to carry a linear topology. -/
theorem formalLogOnePlusProductFormula_hasSum_monomialValue_eq
    (A : Type*) [CommRing A] [Algebra ℚ A] [TopologicalSpace A] [T2Space A]
    {a : Fin 2 → A} {L R : A}
    (hleft :
      HasSum
        (fun d : Fin 2 →₀ ℕ =>
          MvPowerSeries.coeff d
              (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) *
            mvPowerSeriesMonomialValue a d) L)
    (hright :
      HasSum
        (fun d : Fin 2 →₀ ℕ =>
          MvPowerSeries.coeff d (formalLogOnePlusProductRightSide A) *
            mvPowerSeriesMonomialValue a d) R) :
    L = R := by
  rw [formalLogOnePlusProductFormula A] at hleft
  exact hleft.unique hright

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.GroupTheory.PowerIndex
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Power indices in commutative groups

Reusable kernel, quotient, product, and additive-transport formulas for
`n`-th powers in commutative groups.  The basic power map and its image and
kernel are mathlib's `powMonoidHom`, `MonoidHom.range`, and `MonoidHom.ker`.
-/

noncomputable section

namespace LocalFieldTheory

open LocalFieldTheory.DiscreteValuationField
open scoped Int

section NthPowers

universe uG uH uU

variable (G : Type uG) (H : Type uH) (U : Type uU)
variable [CommGroup G] [CommGroup H] [CommGroup U]


/-- The identity element is an `n`-th power and hence lies in the range of the power endomorphism.
The identity element is an `n`-th power and hence lies in the range of the power endomorphism. -/
@[simp]
theorem powMonoidHom_range_one_mem (n : ℕ) :
    (1 : G) ∈ (powMonoidHom n : G →* G).range := by
  rw [MonoidHom.mem_range]
  exact ⟨1, one_pow n⟩

/-- A subgroup of a commutative group contains the powers indexed by its
index. -/
theorem powMonoidHom_range_index_le (H : Subgroup G) :
    (powMonoidHom H.index : G →* G).range ≤ H := by
  intro x hx
  obtain ⟨y, rfl⟩ := (MonoidHom.mem_range (G := G)).1 hx
  exact H.pow_index_mem y

/-- In a finite commutative group, the `n`-th-power quotient has the same
cardinality as the subgroup of `n`-torsion elements.  This is the finite
kernel/cokernel equality for the power endomorphism. -/
theorem card_nthPowerQuotient_eq_nthPowerKernel
    [Finite G] (n : ℕ) :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      Nat.card ((powMonoidHom n : G →* G).ker) := by
  change ((powMonoidHom n : G →* G)).range.index = Nat.card ((powMonoidHom n : G →* G)).ker
  rw [Subgroup.index_range]

/-- A multiplicative equivalence transports `n`-torsion kernels. -/
def nthPowerKernelEquivOfMulEquiv (n : ℕ) (e : G ≃* H) :
    (powMonoidHom n : G →* G).ker ≃* (powMonoidHom n : H →* H).ker where
  toFun x :=
    ⟨e (x : G), by
      have hx : (x : G) ^ n = 1 :=
        (MonoidHom.mem_ker (G := G)).1 x.property
      change (e (x : G)) ^ n = 1
      simpa [map_pow] using congrArg e hx⟩
  invFun y :=
    ⟨e.symm (y : H), by
      have hy : (y : H) ^ n = 1 :=
        (MonoidHom.mem_ker (G := H)).1 y.property
      change (e.symm (y : H)) ^ n = 1
      simpa [map_pow] using congrArg e.symm hy⟩
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp
  map_mul' x y := by
    ext
    simp

/-- A multiplicative equivalence carries the range of the `n`-th power map onto the corresponding
range. -/
theorem powMonoidHom_range_map (n : ℕ) (e : G ≃* H) :
    ((powMonoidHom n : G →* G).range).map e.toMonoidHom = (powMonoidHom n : H →* H).range := by
  exact e.map_range_powMonoidHom n

/-- A multiplicative equivalence transports `n`-torsion kernels. -/
theorem powMonoidHom_ker_map (n : ℕ) (e : G ≃* H) :
    ((powMonoidHom n : G →* G).ker).map e.toMonoidHom =
      (powMonoidHom n : H →* H).ker := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (MonoidHom.mem_ker (G := H)).2 (by
      have hxpow : x ^ n = 1 :=
        (MonoidHom.mem_ker (G := G)).1 hx
      change (e.toMonoidHom x) ^ n = 1
      simpa [map_pow] using congrArg e hxpow)
  · intro hy
    refine ⟨e.symm y, ?_, ?_⟩
    · exact (MonoidHom.mem_ker (G := G)).2 (by
      have hypow : y ^ n = 1 :=
        (MonoidHom.mem_ker (G := H)).1 hy
      change (e.symm y) ^ n = 1
      simpa [map_pow] using congrArg e.symm hypow)
    · simp

/-- An injective multiplicative homomorphism transports finiteness of the
ambient power kernel to the source power kernel. -/
theorem finite_nthPowerKernel_of_injective
    (n : ℕ) (f : G →* H) (hf : Function.Injective f)
    [Finite ((powMonoidHom n : H →* H).ker)] :
    Finite ((powMonoidHom n : G →* G).ker) := by
  let mapKernel : (powMonoidHom n : G →* G).ker →
      (powMonoidHom n : H →* H).ker := fun x =>
    ⟨f x, (MonoidHom.mem_ker (G := H)).2 (by
      have hx : (x : G) ^ n = 1 := by
        simpa only [powMonoidHom_apply] using
          (MonoidHom.mem_ker (G := G)).1 x.property
      rw [powMonoidHom_apply, ← map_pow, hx, map_one])⟩
  exact Finite.of_injective mapKernel fun x y hxy => by
    apply Subtype.ext
    exact hf (congrArg Subtype.val hxy)

/-- The power kernel in the unit group of a commutative ring is Mathlib's
group of roots of unity. -/
theorem powMonoidHom_ker_units_eq_rootsOfUnity
    (R : Type*) [CommRing R] (n : ℕ) :
    (powMonoidHom n : Rˣ →* Rˣ).ker = rootsOfUnity n R := by
  ext x
  exact MonoidHom.mem_ker

/-- For nonzero exponent over a domain, the unit-group power kernel is
finite because it is the finite set of roots of `X ^ n - 1`. -/
noncomputable instance finite_powMonoidHom_ker_units
    (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) [NeZero n] :
    Finite ((powMonoidHom n : Rˣ →* Rˣ).ker) := by
  rw [powMonoidHom_ker_units_eq_rootsOfUnity]
  infer_instance

/-- A multiplicative equivalence transports quotients by `n`-th powers. -/
def nthPowerQuotientEquivOfMulEquiv (n : ℕ) (e : G ≃* H) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr ((powMonoidHom n : G →* G).range) ((powMonoidHom n : H →* H).range) e
    (powMonoidHom_range_map G H n e)

/-- The quotient equivalence induced by a multiplicative equivalence maps each power-class
representative to its image. -/
@[simp]
theorem nthPowerQuotientEquivOfMulEquiv_mk (n : ℕ) (e : G ≃* H) (x : G) :
    nthPowerQuotientEquivOfMulEquiv G H n e
        (QuotientGroup.mk' ((powMonoidHom n : G →* G).range) x) =
      QuotientGroup.mk' ((powMonoidHom n : H →* H).range) (e x) :=
  rfl

/-- Finiteness of a power quotient transports backwards along a
multiplicative equivalence. -/
theorem finite_nthPowerQuotient_of_mulEquiv
    (n : ℕ) (e : G ≃* H)
    [Finite (H ⧸ (powMonoidHom n : H →* H).range)] :
    Finite (G ⧸ (powMonoidHom n : G →* G).range) :=
  Finite.of_equiv
    (H ⧸ (powMonoidHom n : H →* H).range)
    (nthPowerQuotientEquivOfMulEquiv G H n e).symm.toEquiv

/-- The `n`-torsion kernel of a product is the product of the two
`n`-torsion kernels. -/
def nthPowerKernelProductEquiv (n : ℕ) :
    (powMonoidHom n : (G × H) →* (G × H)).ker ≃*
      (powMonoidHom n : G →* G).ker × (powMonoidHom n : H →* H).ker where
  toFun x :=
    (⟨(x : G × H).1, by
        have hx : (x : G × H) ^ n = 1 :=
          (MonoidHom.mem_ker (G := G × H)).1 x.property
        have hfst := congrArg Prod.fst hx
        simpa using hfst⟩,
      ⟨(x : G × H).2, by
        have hx : (x : G × H) ^ n = 1 :=
          (MonoidHom.mem_ker (G := G × H)).1 x.property
        have hsnd := congrArg Prod.snd hx
        simpa using hsnd⟩)
  invFun x :=
    ⟨((x.1 : G), (x.2 : H)), by
      have hx₁ : (x.1 : G) ^ n = 1 :=
        (MonoidHom.mem_ker (G := G)).1 x.1.property
      have hx₂ : (x.2 : H) ^ n = 1 :=
        (MonoidHom.mem_ker (G := H)).1 x.2.property
      change (((x.1 : G), (x.2 : H)) : G × H) ^ n = 1
      ext <;> simp [hx₁, hx₂]⟩
  left_inv x := by
    ext <;> rfl
  right_inv x := by
    ext <;> rfl
  map_mul' x y := by
    ext <;> rfl

/-- Finiteness of the two factor kernels transports across the canonical
product-kernel equivalence. -/
noncomputable instance finite_powMonoidHom_ker_prod (n : ℕ)
    [Finite ((powMonoidHom n : G →* G).ker)]
    [Finite ((powMonoidHom n : H →* H).ker)] :
    Finite ((powMonoidHom n : (G × H) →* (G × H)).ker) :=
  Finite.of_equiv
    ((powMonoidHom n : G →* G).ker × (powMonoidHom n : H →* H).ker)
    (nthPowerKernelProductEquiv G H n).symm.toEquiv

/-- General cardinal form of the product-kernel decomposition.  This is the
source of truth before any finiteness specialization. -/
theorem cardinal_mk_nthPowerKernelProduct (n : ℕ) :
    Cardinal.mk ((powMonoidHom n : (G × H) →* (G × H)).ker) =
      Cardinal.mk
        ((powMonoidHom n : G →* G).ker × (powMonoidHom n : H →* H).ker) :=
  Cardinal.mk_congr (nthPowerKernelProductEquiv G H n).toEquiv

/-- Cardinality form of `nthPowerKernelProductEquiv`. -/
theorem card_nthPowerKernelProduct (n : ℕ)
    [Finite ((powMonoidHom n : G →* G).ker)]
    [Finite ((powMonoidHom n : H →* H).ker)] :
    Nat.card ((powMonoidHom n : (G × H) →* (G × H)).ker) =
      Nat.card ((powMonoidHom n : G →* G).ker) *
        Nat.card ((powMonoidHom n : H →* H).ker) := by
  rw [Nat.card_congr (nthPowerKernelProductEquiv G H n).toEquiv,
    Nat.card_prod]

/-- A product decomposition of a commutative group splits the cardinality of
the `n`-torsion kernel as the product of the two factor kernels. -/
theorem card_nthPowerKernel_eq_mul_of_mulEquiv_prod
    (n : ℕ) (e : G ≃* H × U)
    [Finite ((powMonoidHom n : G →* G).ker)]
    [Finite ((powMonoidHom n : H →* H).ker)]
    [Finite ((powMonoidHom n : U →* U).ker)] :
    Nat.card ((powMonoidHom n : G →* G).ker) =
      Nat.card ((powMonoidHom n : H →* H).ker) *
        Nat.card ((powMonoidHom n : U →* U).ker) := by
  calc
    Nat.card ((powMonoidHom n : G →* G).ker) =
        Nat.card ((powMonoidHom n : (H × U) →* (H × U)).ker) := by
      rw [Nat.card_congr
        (nthPowerKernelEquivOfMulEquiv G (H × U) n e).toEquiv]
    _ =
        Nat.card ((powMonoidHom n : H →* H).ker) *
          Nat.card ((powMonoidHom n : U →* U).ker) :=
      card_nthPowerKernelProduct H U n

/-- General cardinal form of the kernel decomposition transported by a
multiplicative product equivalence. -/
theorem cardinal_mk_nthPowerKernel_eq_of_mulEquiv_prod
    (n : ℕ) (e : G ≃* H × U) :
    Cardinal.lift.{max uH uU, uG}
        (Cardinal.mk ((powMonoidHom n : G →* G).ker)) =
      Cardinal.lift.{uG, max uH uU} (Cardinal.mk
        ((powMonoidHom n : H →* H).ker × (powMonoidHom n : U →* U).ker)) :=
  Cardinal.mk_congr_lift
    ((nthPowerKernelEquivOfMulEquiv G (H × U) n e).trans
      (nthPowerKernelProductEquiv H U n)).toEquiv

/-- The product map from a product group to the product of its `n`-th-power
quotients. -/
def nthPowerProductQuotientHom (n : ℕ) :
    G × H →* (G ⧸ (powMonoidHom n : G →* G).range) × (H ⧸ (powMonoidHom n : H →* H).range) where
  toFun x :=
    (QuotientGroup.mk' ((powMonoidHom n : G →* G).range) x.1,
      QuotientGroup.mk' ((powMonoidHom n : H →* H).range) x.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Every pair of power classes is represented by a power class in the product group. -/
theorem nthPowerProductQuotientHom_surjective (n : ℕ) :
    Function.Surjective (nthPowerProductQuotientHom G H n) := by
  intro q
  rcases q with ⟨qG, qH⟩
  refine Quotient.inductionOn' qG ?_
  intro g
  refine Quotient.inductionOn' qH ?_
  intro h
  exact ⟨(g, h), rfl⟩

/-- The product power-class homomorphism has trivial kernel. -/
theorem nthPowerProductQuotientHom_ker (n : ℕ) :
    (nthPowerProductQuotientHom G H n).ker =
      (powMonoidHom n : (G × H) →* (G × H)).range := by
  ext x
  constructor
  · intro hx
    rw [MonoidHom.mem_ker] at hx
    change
      (QuotientGroup.mk' ((powMonoidHom n : G →* G).range) x.1,
        QuotientGroup.mk' ((powMonoidHom n : H →* H).range) x.2) = 1 at hx
    have hxG :
        QuotientGroup.mk' ((powMonoidHom n : G →* G).range) x.1 = 1 :=
      congrArg Prod.fst hx
    have hxH :
        QuotientGroup.mk' ((powMonoidHom n : H →* H).range) x.2 = 1 :=
      congrArg Prod.snd hx
    have hxGmem : x.1 ∈ (powMonoidHom n : G →* G).range :=
      (QuotientGroup.eq_one_iff x.1).1 hxG
    have hxHmem : x.2 ∈ (powMonoidHom n : H →* H).range :=
      (QuotientGroup.eq_one_iff x.2).1 hxH
    rw [MonoidHom.mem_range] at hxGmem hxHmem ⊢
    rcases hxGmem with ⟨g, hg⟩
    rcases hxHmem with ⟨h, hh⟩
    refine ⟨(g, h), ?_⟩
    ext
    · change g ^ n = x.1
      simpa only [powMonoidHom_apply] using hg
    · change h ^ n = x.2
      simpa only [powMonoidHom_apply] using hh
  · intro hx
    rw [MonoidHom.mem_ker]
    rw [MonoidHom.mem_range] at hx
    rcases hx with ⟨y, rfl⟩
    apply Prod.ext
    · exact (QuotientGroup.eq_one_iff ((y.1) ^ n)).2
        ((MonoidHom.mem_range (G := G)).2 ⟨y.1, rfl⟩)
    · exact (QuotientGroup.eq_one_iff ((y.2) ^ n)).2
        ((MonoidHom.mem_range (G := H)).2 ⟨y.2, rfl⟩)

/-- Quotienting a product by `n`-th powers is the product of the two
`n`-th-power quotients. -/
def nthPowerProductQuotientEquiv (n : ℕ) :
    (G × H) ⧸ (powMonoidHom n : (G × H) →* (G × H)).range ≃*
      (G ⧸ (powMonoidHom n : G →* G).range) × (H ⧸ (powMonoidHom n : H →* H).range) :=
  (QuotientGroup.quotientMulEquivOfEq
      (nthPowerProductQuotientHom_ker G H n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (nthPowerProductQuotientHom G H n)
      (nthPowerProductQuotientHom_surjective G H n))

/-- Finiteness of the factor power quotients transports across the canonical
product-quotient equivalence. -/
noncomputable instance finite_powMonoidHom_rangeQuotient_prod (n : ℕ)
    [Finite (G ⧸ (powMonoidHom n : G →* G).range)]
    [Finite (H ⧸ (powMonoidHom n : H →* H).range)] :
    Finite ((G × H) ⧸ (powMonoidHom n : (G × H) →* (G × H)).range) :=
  Finite.of_equiv
    ((G ⧸ (powMonoidHom n : G →* G).range) × (H ⧸ (powMonoidHom n : H →* H).range))
    (nthPowerProductQuotientEquiv G H n).symm.toEquiv

/-- General cardinal form of the product-quotient decomposition. -/
theorem cardinal_mk_nthPowerProductQuotient (n : ℕ) :
    Cardinal.mk ((G × H) ⧸ (powMonoidHom n : (G × H) →* (G × H)).range) =
      Cardinal.mk
        ((G ⧸ (powMonoidHom n : G →* G).range) × (H ⧸ (powMonoidHom n : H →* H).range)) :=
  Cardinal.mk_congr (nthPowerProductQuotientEquiv G H n).toEquiv

/-- The number of `n`-th power classes in a product is the product of the two factor class numbers.
The number of `n`-th power classes in a product is the product of the two factor class numbers. -/
theorem card_nthPowerProductQuotient (n : ℕ)
    [Finite (G ⧸ (powMonoidHom n : G →* G).range)]
    [Finite (H ⧸ (powMonoidHom n : H →* H).range)] :
    Nat.card ((G × H) ⧸ (powMonoidHom n : (G × H) →* (G × H)).range) =
      Nat.card (G ⧸ (powMonoidHom n : G →* G).range) *
        Nat.card (H ⧸ (powMonoidHom n : H →* H).range) := by
  rw [Nat.card_congr (nthPowerProductQuotientEquiv G H n).toEquiv,
    Nat.card_prod]

/-- A product decomposition of a commutative group splits the `n`-th-power
quotient index as the product of the two factor indices. -/
theorem card_nthPowerQuotient_eq_mul_of_mulEquiv_prod
    (n : ℕ) (e : G ≃* H × U)
    [Finite (G ⧸ (powMonoidHom n : G →* G).range)]
    [Finite (H ⧸ (powMonoidHom n : H →* H).range)]
    [Finite (U ⧸ (powMonoidHom n : U →* U).range)] :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      Nat.card (H ⧸ (powMonoidHom n : H →* H).range) *
        Nat.card (U ⧸ (powMonoidHom n : U →* U).range) := by
  calc
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
        Nat.card ((H × U) ⧸ (powMonoidHom n : (H × U) →* (H × U)).range) := by
      rw [Nat.card_congr
        (nthPowerQuotientEquivOfMulEquiv G (H × U) n e).toEquiv]
    _ =
        Nat.card (H ⧸ (powMonoidHom n : H →* H).range) *
          Nat.card (U ⧸ (powMonoidHom n : U →* U).range) :=
      card_nthPowerProductQuotient H U n

/-- General cardinal form of the quotient decomposition transported by a
multiplicative product equivalence. -/
theorem cardinal_mk_nthPowerQuotient_eq_of_mulEquiv_prod
    (n : ℕ) (e : G ≃* H × U) :
    Cardinal.lift.{max uH uU, uG}
        (Cardinal.mk (G ⧸ (powMonoidHom n : G →* G).range)) =
      Cardinal.lift.{uG, max uH uU} (Cardinal.mk
        ((H ⧸ (powMonoidHom n : H →* H).range) × (U ⧸ (powMonoidHom n : U →* U).range))) :=
  Cardinal.mk_congr_lift
    ((nthPowerQuotientEquivOfMulEquiv G (H × U) n e).trans
      (nthPowerProductQuotientEquiv H U n)).toEquiv

/-- For multiplicative integers, the range of the `n`-th power map is the subgroup of additive
multiples of `n`. -/
theorem powMonoidHom_range_multiplicativeInt_eq_integerMultipleSubgroup
    (n : ℕ) :
    (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range =
      integerMultipleSubgroup (n : ℤ) := by
  ext x
  constructor
  · intro hx
    rw [MonoidHom.mem_range] at hx
    rcases hx with ⟨y, rfl⟩
    rw [mem_integerMultipleSubgroup_iff, powMonoidHom_apply, Int.toAdd_pow]
    exact ⟨y.toAdd, by ring⟩
  · intro hx
    rw [mem_integerMultipleSubgroup_iff] at hx
    rcases hx with ⟨k, hk⟩
    rw [MonoidHom.mem_range]
    refine ⟨Multiplicative.ofAdd k, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [powMonoidHom_apply, Int.toAdd_pow, toAdd_ofAdd, hk]
    ring

/-- For nonzero `n`, multiplicative integers modulo `n`-th powers form a finite quotient. -/
theorem finite_multiplicativeInt_nthPowerQuotient
    {n : ℕ} (hn : n ≠ 0) :
    Finite (Multiplicative ℤ ⧸ (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range) := by
  rw [powMonoidHom_range_multiplicativeInt_eq_integerMultipleSubgroup]
  have hnabs : (n : ℤ).natAbs ≠ 0 := by simpa using hn
  let : NeZero (n : ℤ).natAbs := ⟨hnabs⟩
  exact Finite.of_equiv
    (Multiplicative (ZMod (n : ℤ).natAbs))
    (valueModIntegerMultipleSubgroupEquivZMod (n : ℤ)).symm.toEquiv

/-- An explicit `G ≃ U × ℤ` decomposition transports finiteness of the
unit-factor power quotient to the full group.  This is deliberately a
constructor rather than a global instance: callers must expose the
decomposition and the exact finite boundary. -/
theorem finite_nthPowerQuotient_of_mulEquiv_units_prod_int
    {n : ℕ} [NeZero n] (e : G ≃* U × Multiplicative ℤ)
    [Finite (U ⧸ (powMonoidHom n : U →* U).range)] :
    Finite (G ⧸ (powMonoidHom n : G →* G).range) := by
  let : Finite
      (Multiplicative ℤ ⧸
        (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range) :=
    finite_multiplicativeInt_nthPowerQuotient (NeZero.ne n)
  exact finite_nthPowerQuotient_of_mulEquiv
    G (U × Multiplicative ℤ) n e

/-- General cardinal identification of the integer-direction power quotient.
For `n = 0` the right side is infinite; the natural-cardinality specialization
below is therefore intentionally restricted to `n ≠ 0`. -/
theorem cardinal_mk_multiplicativeInt_nthPowerQuotient (n : ℕ) :
    Cardinal.mk
        (Multiplicative ℤ ⧸ (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range) =
      Cardinal.mk (Multiplicative (ZMod (n : ℤ).natAbs)) :=
  Cardinal.mk_congr
    ((QuotientGroup.quotientMulEquivOfEq
      (powMonoidHom_range_multiplicativeInt_eq_integerMultipleSubgroup n)).trans
        (valueModIntegerMultipleSubgroupEquivZMod (n : ℤ))).toEquiv

/-- For nonzero `n`, the multiplicative-integer power quotient has cardinality `n`. -/
theorem card_multiplicativeInt_nthPowerQuotient
    {n : ℕ} (hn : n ≠ 0)
    [Finite (Multiplicative ℤ ⧸ (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range)] :
    Nat.card
        (Multiplicative ℤ ⧸ (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range) = n := by
  rw [Nat.card_congr
    ((QuotientGroup.quotientMulEquivOfEq
      (powMonoidHom_range_multiplicativeInt_eq_integerMultipleSubgroup n)).trans
        (valueModIntegerMultipleSubgroupEquivZMod (n : ℤ))).toEquiv]
  rw [Nat.card_congr
    (Multiplicative.toAdd :
      Multiplicative (ZMod ((n : ℤ).natAbs)) ≃ ZMod ((n : ℤ).natAbs))]
  have hnabs : (n : ℤ).natAbs ≠ 0 := by simpa using hn
  let : NeZero (n : ℤ).natAbs := ⟨hnabs⟩
  have hcard : Nat.card (ZMod ((n : ℤ).natAbs)) = (n : ℤ).natAbs :=
    Nat.card_zmod ((n : ℤ).natAbs)
  simp at hcard ⊢

/-- For nonzero `n`, the `n`-th power map on multiplicative integers has trivial kernel. -/
theorem powMonoidHom_ker_multiplicativeInt_eq_bot
    {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).ker = ⊥ := by
  ext x
  constructor
  · intro hx
    rw [MonoidHom.mem_ker] at hx
    rw [Subgroup.mem_bot]
    apply Multiplicative.toAdd.injective
    have hmul : (n : ℤ) * Multiplicative.toAdd x = 0 := by
      have h := congrArg Multiplicative.toAdd hx
      simpa [Int.toAdd_pow] using h
    have hnZ : (n : ℤ) ≠ 0 := by
      exact_mod_cast hn
    exact (mul_eq_zero.mp hmul).resolve_left hnZ
  · intro hx
    rw [Subgroup.mem_bot] at hx
    rw [MonoidHom.mem_ker, hx, powMonoidHom_apply, one_pow]

/-- The kernel of a nonzero power map on multiplicative integers is finite. -/
theorem finite_multiplicativeInt_nthPowerKernel
    {n : ℕ} (hn : n ≠ 0) :
    Finite ((powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).ker) := by
  rw [powMonoidHom_ker_multiplicativeInt_eq_bot (n := n) hn]
  infer_instance

/-- The kernel of a nonzero power map on multiplicative integers has one element. -/
theorem card_multiplicativeInt_nthPowerKernel
    {n : ℕ} (hn : n ≠ 0)
    [Finite ((powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).ker)] :
    Nat.card ((powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).ker) = 1 := by
  rw [powMonoidHom_ker_multiplicativeInt_eq_bot (n := n) hn]
  simp

/-- If a commutative group splits as `U × Multiplicative ℤ`, its `n`-th-power
quotient index is `n` times the corresponding quotient index for `U`. -/
theorem card_nthPowerQuotient_eq_mul_of_mulEquiv_units_prod_int
    {n : ℕ} (hn : n ≠ 0) (e : G ≃* U × Multiplicative ℤ)
    [Finite (G ⧸ (powMonoidHom n : G →* G).range)]
    [Finite (U ⧸ (powMonoidHom n : U →* U).range)] :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      n * Nat.card (U ⧸ (powMonoidHom n : U →* U).range) := by
  let := finite_multiplicativeInt_nthPowerQuotient hn
  calc
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
        Nat.card ((U × Multiplicative ℤ) ⧸
          (powMonoidHom n : (U × Multiplicative ℤ) →* (U × Multiplicative ℤ)).range) := by
      rw [Nat.card_congr
        (nthPowerQuotientEquivOfMulEquiv G (U × Multiplicative ℤ) n e).toEquiv]
    _ =
        Nat.card (U ⧸ (powMonoidHom n : U →* U).range) *
          Nat.card (Multiplicative ℤ ⧸
            (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range) :=
      card_nthPowerProductQuotient U (Multiplicative ℤ) n
    _ = Nat.card (U ⧸ (powMonoidHom n : U →* U).range) * n := by
      rw [card_multiplicativeInt_nthPowerQuotient hn]
    _ = n * Nat.card (U ⧸ (powMonoidHom n : U →* U).range) := by
      rw [Nat.mul_comm]

/-- General cardinal form of the `U × Multiplicative ℤ` quotient
decomposition, valid without a nonzero or finiteness hypothesis. -/
theorem cardinal_mk_nthPowerQuotient_eq_of_mulEquiv_units_prod_int
    (n : ℕ) (e : G ≃* U × Multiplicative ℤ) :
    Cardinal.lift.{uU, uG} (Cardinal.mk (G ⧸ (powMonoidHom n : G →* G).range)) =
      Cardinal.lift.{uG, uU} (Cardinal.mk
        ((U ⧸ (powMonoidHom n : U →* U).range) ×
          (Multiplicative ℤ ⧸ (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).range))) :=
  Cardinal.mk_congr_lift
    ((nthPowerQuotientEquivOfMulEquiv G (U × Multiplicative ℤ) n e).trans
      (nthPowerProductQuotientEquiv U (Multiplicative ℤ) n)).toEquiv

/-- For nonzero `n`, a decomposition `G ≃ U × ℤ` identifies the `n`-torsion
kernel of `G` with the `n`-torsion kernel of the unit factor. -/
theorem card_nthPowerKernel_eq_of_mulEquiv_units_prod_int
    {n : ℕ} (hn : n ≠ 0) (e : G ≃* U × Multiplicative ℤ)
    [Finite ((powMonoidHom n : G →* G).ker)]
    [Finite ((powMonoidHom n : U →* U).ker)] :
    Nat.card ((powMonoidHom n : G →* G).ker) =
      Nat.card ((powMonoidHom n : U →* U).ker) := by
  let := finite_multiplicativeInt_nthPowerKernel hn
  rw [card_nthPowerKernel_eq_mul_of_mulEquiv_prod
    G U (Multiplicative ℤ) n e]
  rw [card_multiplicativeInt_nthPowerKernel hn, Nat.mul_one]

/-- General cardinal form of the `U × Multiplicative ℤ` kernel decomposition. -/
theorem cardinal_mk_nthPowerKernel_eq_of_mulEquiv_units_prod_int
    (n : ℕ) (e : G ≃* U × Multiplicative ℤ) :
    Cardinal.lift.{uU, uG}
        (Cardinal.mk ((powMonoidHom n : G →* G).ker)) =
      Cardinal.lift.{uG, uU} (Cardinal.mk
        ((powMonoidHom n : U →* U).ker ×
          (powMonoidHom n : (Multiplicative ℤ) →* (Multiplicative ℤ)).ker)) :=
  Cardinal.mk_congr_lift
    ((nthPowerKernelEquivOfMulEquiv G (U × Multiplicative ℤ) n e).trans
      (nthPowerKernelProductEquiv U (Multiplicative ℤ) n)).toEquiv

end NthPowers

section AdditivePowers

universe uA uB uG

variable (A : Type uA) [AddCommGroup A]

/-- The additive homomorphism `x ↦ n • x`. -/
abbrev nsmulAddHom (n : ℕ) : A →+ A :=
  nsmulAddMonoidHom n

/-- The additive subgroup of `n`-fold multiples. -/
abbrev nsmulAddSubgroup (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom n).range

/-- The additive subgroup killed by `x ↦ n • x`. -/
abbrev nsmulAddKernel (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom n).ker

/-- Membership in the image of multiplication by `n` is equivalent to being an `n`-fold additive
multiple. -/
@[simp]
theorem mem_nsmulAddSubgroup_iff {n : ℕ} {x : A} :
    x ∈ nsmulAddSubgroup A n ↔ ∃ y : A, n • y = x := by
  simp [nsmulAddSubgroup, AddMonoidHom.mem_range]

/-- Membership in the kernel of multiplication by `n` is equivalent to being annihilated by `n`. -/
@[simp]
theorem mem_nsmulAddKernel_iff {n : ℕ} {x : A} :
    x ∈ nsmulAddKernel A n ↔ n • x = 0 := by
  simp [nsmulAddKernel, AddMonoidHom.mem_ker]

/-- Under the `Multiplicative` wrapper, `n`-th powers are exactly additive
`n`-fold multiples. -/
theorem powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup
    (n : ℕ) :
    (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range =
      AddSubgroup.toSubgroup (nsmulAddSubgroup A n) := by
  ext x
  constructor
  · intro hx
    rw [MonoidHom.mem_range] at hx
    rcases hx with ⟨y, rfl⟩
    simp
  · intro hx
    rw [MonoidHom.mem_range]
    have hxadd : Multiplicative.toAdd x ∈ nsmulAddSubgroup A n := by
      simpa using hx
    rw [mem_nsmulAddSubgroup_iff] at hxadd
    rcases hxadd with ⟨y, hy⟩
    refine ⟨Multiplicative.ofAdd y, ?_⟩
    apply Multiplicative.toAdd.injective
    simp [hy]

/-- General cardinal form of the multiplicative/additive quotient
translation. -/
theorem cardinal_mk_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient
    (n : ℕ) :
    Cardinal.mk
        (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) =
      Cardinal.mk (A ⧸ nsmulAddSubgroup A n) := by
  rw [powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup]
  rfl

/-- The underlying quotient types in multiplicative and additive notation
are canonically equivalent. -/
def multiplicativeNthPowerQuotientEquivAdditive (n : ℕ) :
    (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) ≃
      (A ⧸ nsmulAddSubgroup A n) := by
  rw [powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup]
  exact Equiv.refl _

/-- Finiteness of the additive quotient transports to its multiplicative
presentation without any choice of representatives. -/
noncomputable instance finite_multiplicative_nthPowerQuotient
    (n : ℕ) [Finite (A ⧸ nsmulAddSubgroup A n)] :
    Finite
      (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) :=
  Finite.of_equiv (A ⧸ nsmulAddSubgroup A n)
    (multiplicativeNthPowerQuotientEquivAdditive A n).symm

/-- Cardinality/index form of
`powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup`. -/
theorem card_multiplicative_nthPowerQuotient_eq_nsmulAddSubgroup_index
    (n : ℕ)
    [Finite (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range)] :
    Nat.card (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) =
      (nsmulAddSubgroup A n).index := by
  rw [← Subgroup.index_eq_card
    (H := (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range)]
  rw [powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup]
  simp

/-- Under logarithmic/additive notation, the `n`-th-power quotient is the
additive quotient by `n`-fold multiples. -/
theorem card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient
    (n : ℕ)
    [Finite (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range)]
    [Finite (A ⧸ nsmulAddSubgroup A n)] :
    Nat.card (Multiplicative A ⧸ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) =
      Nat.card (A ⧸ nsmulAddSubgroup A n) := by
  rw [card_multiplicative_nthPowerQuotient_eq_nsmulAddSubgroup_index]
  rw [AddSubgroup.index_eq_card]

/-- Under the `Multiplicative` wrapper, `n`-torsion is exactly the additive
kernel of `x ↦ n • x`. -/
theorem powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup
    (n : ℕ) :
    (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker =
      AddSubgroup.toSubgroup (nsmulAddKernel A n) := by
  ext x
  constructor
  · intro hx
    rw [MonoidHom.mem_ker] at hx
    change Multiplicative.toAdd x ∈ nsmulAddKernel A n
    rw [mem_nsmulAddKernel_iff]
    have h := congrArg Multiplicative.toAdd hx
    simpa using h
  · intro hx
    have hxadd : Multiplicative.toAdd x ∈ nsmulAddKernel A n := by
      simpa using hx
    rw [mem_nsmulAddKernel_iff] at hxadd
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    simpa using hxadd

/-- General cardinal form of the multiplicative/additive kernel
translation. -/
theorem cardinal_mk_multiplicative_nthPowerKernel_eq_nsmulAddKernel
    (n : ℕ) :
    Cardinal.mk ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker) =
      Cardinal.mk (nsmulAddKernel A n) := by
  rw [powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup]
  rfl

/-- The multiplicative power kernel and additive scalar kernel have the same
underlying type. -/
def multiplicativeNthPowerKernelEquivAdditive (n : ℕ) :
    (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker ≃ nsmulAddKernel A n := by
  rw [powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup]
  exact Equiv.refl _

/-- Finiteness of the additive scalar kernel transports to multiplicative
notation without introducing a noncanonical enumeration. -/
noncomputable instance finite_multiplicative_nthPowerKernel
    (n : ℕ) [Finite (nsmulAddKernel A n)] :
    Finite ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker) :=
  Finite.of_equiv (nsmulAddKernel A n)
    (multiplicativeNthPowerKernelEquivAdditive A n).symm

section AdditiveProducts

variable (B : Type uB) [AddCommGroup B]

/-- Finiteness of additive scalar quotients is stable under binary products. -/
noncomputable instance finite_nsmulAddQuotient_prod (n : ℕ)
    [Finite (A ⧸ nsmulAddSubgroup A n)]
    [Finite (B ⧸ nsmulAddSubgroup B n)] :
    Finite ((A × B) ⧸ nsmulAddSubgroup (A × B) n) := by
  let e := MulEquiv.prodMultiplicative A B
  let : Finite
      (Multiplicative (A × B) ⧸
        (powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).range) :=
    finite_nthPowerQuotient_of_mulEquiv
      (Multiplicative (A × B))
      (Multiplicative A × Multiplicative B) n e
  exact Finite.of_equiv
    (Multiplicative (A × B) ⧸
      (powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).range)
    (multiplicativeNthPowerQuotientEquivAdditive (A × B) n)

/-- Finiteness of additive scalar kernels is stable under binary products. -/
noncomputable instance finite_nsmulAddKernel_prod (n : ℕ)
    [Finite (nsmulAddKernel A n)]
    [Finite (nsmulAddKernel B n)] :
    Finite (nsmulAddKernel (A × B) n) := by
  let e := MulEquiv.prodMultiplicative A B
  let : Finite
      ((powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).ker) :=
    Finite.of_equiv
      ((powMonoidHom n : (Multiplicative A × Multiplicative B) →* (Multiplicative A × Multiplicative B)).ker)
      (nthPowerKernelEquivOfMulEquiv
        (Multiplicative (A × B))
        (Multiplicative A × Multiplicative B) n e).symm.toEquiv
  exact Finite.of_equiv
    ((powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).ker)
    (multiplicativeNthPowerKernelEquivAdditive (A × B) n)

end AdditiveProducts

/-- Cardinality form of the multiplicative/additive kernel translation. -/
theorem card_multiplicative_nthPowerKernel_eq_nsmulAddKernel
    (n : ℕ)
    [Finite ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker)]
    [Finite (nsmulAddKernel A n)] :
    Nat.card ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker) =
      Nat.card (nsmulAddKernel A n) := by
  rw [powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup]
  rfl

/-- Finite additive kernel/cokernel equality for the map `x ↦ n • x`, proved
through the multiplicative `n`-th-power translation. -/
theorem card_additive_nsmulQuotient_eq_nsmulKernel
    [Finite A] (n : ℕ) :
    Nat.card (A ⧸ nsmulAddSubgroup A n) =
      Nat.card (nsmulAddKernel A n) := by
  rw [← card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient A n]
  rw [card_nthPowerQuotient_eq_nthPowerKernel
    (Multiplicative A) n]
  exact card_multiplicative_nthPowerKernel_eq_nsmulAddKernel A n

variable (G : Type uG) [CommGroup G]

/-- General cardinal form of a logarithmic quotient transport. -/
theorem cardinal_mk_nthPowerQuotient_eq_additive_nsmulQuotient_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A) :
    Cardinal.lift.{uA, uG} (Cardinal.mk (G ⧸ (powMonoidHom n : G →* G).range)) =
      Cardinal.lift.{uG, uA} (Cardinal.mk (A ⧸ nsmulAddSubgroup A n)) := by
  calc
    Cardinal.lift.{uA, uG} (Cardinal.mk (G ⧸ (powMonoidHom n : G →* G).range)) =
        Cardinal.lift.{uG, uA}
          (Cardinal.mk (Multiplicative A ⧸
            (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range)) :=
      Cardinal.mk_congr_lift
        (nthPowerQuotientEquivOfMulEquiv G (Multiplicative A) n e).toEquiv
    _ = Cardinal.lift.{uG, uA}
        (Cardinal.mk (A ⧸ nsmulAddSubgroup A n)) :=
      congrArg Cardinal.lift
        (cardinal_mk_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient A n)

/-- A logarithmic multiplicative equivalence transports an `n`-th-power quotient
to the additive quotient by `n`-fold multiples. -/
theorem card_nthPowerQuotient_eq_additive_nsmulQuotient_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A)
    [Finite (G ⧸ (powMonoidHom n : G →* G).range)]
    [Finite (A ⧸ nsmulAddSubgroup A n)] :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      Nat.card (A ⧸ nsmulAddSubgroup A n) := by
  rw [Nat.card_congr
    (nthPowerQuotientEquivOfMulEquiv G (Multiplicative A) n e).toEquiv]
  exact card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient A n

/-- A logarithmic multiplicative equivalence transports the `n`-torsion kernel
to the additive kernel of `x ↦ n • x`. -/
theorem card_nthPowerKernel_eq_additive_nsmulKernel_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A)
    [Finite ((powMonoidHom n : G →* G).ker)]
    [Finite (nsmulAddKernel A n)] :
    Nat.card ((powMonoidHom n : G →* G).ker) =
      Nat.card (nsmulAddKernel A n) := by
  rw [Nat.card_congr
    (nthPowerKernelEquivOfMulEquiv G (Multiplicative A) n e).toEquiv]
  exact card_multiplicative_nthPowerKernel_eq_nsmulAddKernel A n

/-- General cardinal form of a logarithmic kernel transport. -/
theorem cardinal_mk_nthPowerKernel_eq_additive_nsmulKernel_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A) :
    Cardinal.lift.{uA, uG}
        (Cardinal.mk ((powMonoidHom n : G →* G).ker)) =
      Cardinal.lift.{uG, uA} (Cardinal.mk (nsmulAddKernel A n)) := by
  calc
    Cardinal.lift.{uA, uG}
        (Cardinal.mk ((powMonoidHom n : G →* G).ker)) =
      Cardinal.lift.{uG, uA}
        (Cardinal.mk ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker)) :=
      Cardinal.mk_congr_lift
        (nthPowerKernelEquivOfMulEquiv G (Multiplicative A) n e).toEquiv
    _ = Cardinal.lift.{uG, uA} (Cardinal.mk (nsmulAddKernel A n)) :=
      congrArg Cardinal.lift
        (cardinal_mk_multiplicative_nthPowerKernel_eq_nsmulAddKernel A n)

/-- Under a logarithmic multiplicative equivalence, the `n`-th-power subgroup
is the inverse image of the additive `n`-fold-multiple subgroup. -/
theorem powMonoidHom_range_eq_comap_nsmulAddSubgroup_toSubgroup_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A) :
    (powMonoidHom n : G →* G).range =
      (AddSubgroup.toSubgroup (nsmulAddSubgroup A n)).comap e.toMonoidHom := by
  ext x
  constructor
  · intro hx
    change e x ∈ AddSubgroup.toSubgroup (nsmulAddSubgroup A n)
    have hxpow : e x ∈ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range := by
      rw [MonoidHom.mem_range] at hx ⊢
      rcases hx with ⟨y, hy⟩
      refine ⟨e y, ?_⟩
      rw [← hy]
      simp only [powMonoidHom_apply, map_pow]
    simpa [powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup
      (A := A) n] using hxpow
  · intro hx
    change e x ∈ AddSubgroup.toSubgroup (nsmulAddSubgroup A n) at hx
    have hxpow : e x ∈ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range := by
      simpa [powMonoidHom_range_multiplicative_eq_nsmulAddSubgroup_toSubgroup
        (A := A) n] using hx
    rw [MonoidHom.mem_range] at hxpow
    rcases hxpow with ⟨y, hy⟩
    rw [MonoidHom.mem_range]
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    rw [powMonoidHom_apply] at hy
    rw [powMonoidHom_apply, map_pow, MulEquiv.apply_symm_apply, hy]

/-- Kernel version of
`powMonoidHom_range_eq_comap_nsmulAddSubgroup_toSubgroup_of_mulEquiv`. -/
theorem powMonoidHom_ker_eq_comap_nsmulAddKernel_toSubgroup_of_mulEquiv
    (n : ℕ) (e : G ≃* Multiplicative A) :
    (powMonoidHom n : G →* G).ker =
      (AddSubgroup.toSubgroup (nsmulAddKernel A n)).comap e.toMonoidHom := by
  ext x
  constructor
  · intro hx
    change e x ∈ AddSubgroup.toSubgroup (nsmulAddKernel A n)
    have hxker : e x ∈ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker := by
      exact (MonoidHom.mem_ker
        (G := Multiplicative A)).2 (by
        have hxpow : x ^ n = 1 :=
          (MonoidHom.mem_ker (G := G)).1 hx
        change (e x) ^ n = 1
        simpa [map_pow] using congrArg e hxpow)
    simpa [powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup
      (A := A) n] using hxker
  · intro hx
    change e x ∈ AddSubgroup.toSubgroup (nsmulAddKernel A n) at hx
    have hxker : e x ∈ (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker := by
      simpa [powMonoidHom_ker_multiplicative_eq_nsmulAddKernel_toSubgroup
        (A := A) n] using hx
    rw [MonoidHom.mem_ker] at hxker ⊢
    apply e.injective
    simpa [map_pow] using hxker

/-- If the additive `n`-fold multiples have already been identified with a
specific additive subgroup, a logarithmic equivalence transports that equality
back to the original multiplicative group. -/
theorem powMonoidHom_range_eq_comap_toSubgroup_of_nsmulAddSubgroup_eq
    (n : ℕ) (e : G ≃* Multiplicative A) (B : AddSubgroup A)
    (hB : nsmulAddSubgroup A n = B) :
    (powMonoidHom n : G →* G).range =
      (AddSubgroup.toSubgroup B).comap e.toMonoidHom := by
  rw [← hB]
  exact powMonoidHom_range_eq_comap_nsmulAddSubgroup_toSubgroup_of_mulEquiv
    (A := A) (G := G) n e

/-- Kernel analogue of
`powMonoidHom_range_eq_comap_toSubgroup_of_nsmulAddSubgroup_eq`. -/
theorem powMonoidHom_ker_eq_comap_toSubgroup_of_nsmulAddKernel_eq
    (n : ℕ) (e : G ≃* Multiplicative A) (B : AddSubgroup A)
    (hB : nsmulAddKernel A n = B) :
    (powMonoidHom n : G →* G).ker =
      (AddSubgroup.toSubgroup B).comap e.toMonoidHom := by
  rw [← hB]
  exact powMonoidHom_ker_eq_comap_nsmulAddKernel_toSubgroup_of_mulEquiv
    (A := A) (G := G) n e

end AdditivePowers

end LocalFieldTheory

end

end
