-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0077
public import DZ436.P0088
public import Mathlib.RingTheory.FormalGroup.Basic
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.RecursiveIntertwiner
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite-degree approximations to Lubin--Tate intertwiners

For a fixed total degree there are only finitely many monomials.  This file
orders those monomials, applies the coefficient correction from
`RecursiveCorrection` one at a time, and then iterates the resulting
degreewise correction.

The construction is genuinely recursive: stage `n + 1` corrects every
monomial of total degree `n + 2`.  Corrections in that degree leave all lower
coefficients unchanged.  The stabilized coefficient series and its
intertwining equation are established below after the finite-degree
construction.
-/

noncomputable section

universe u v w

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {pi : F.valuationSubring}
variable {sigma : Type w} [Fintype sigma]

/-- The prescribed linear form itself has the prescribed linear term. -/
theorem linearForm_hasLinearTerm
    (L : sigma → F.valuationSubring) :
    HasLinearTerm (linearForm L) L := by
  simp [HasLinearTerm]

 abbrev Approximation
    (L : sigma → F.valuationSubring) :=
  {H : MvPowerSeries sigma F.valuationSubring // HasLinearTerm H L}

/-- The finite list of all monomials of a fixed total degree. -/
 noncomputable def degreeIndexList (m : ℕ) :
    List {d : sigma →₀ ℕ // d.degree = m} :=
  letI : Fintype {d : sigma →₀ ℕ // d.degree = m} :=
    (Finsupp.finite_of_degree_eq m).fintype
  Finset.univ.toList

private theorem degreeIndexList_nodup (m : ℕ) :
    (degreeIndexList (sigma := sigma) m).Nodup := by
  classical
  simp [degreeIndexList, Finset.nodup_toList]

private theorem mem_degreeIndexList
    (m : ℕ) (d : {d : sigma →₀ ℕ // d.degree = m}) :
    d ∈ degreeIndexList (sigma := sigma) m := by
  classical
  simp [degreeIndexList]

/-- One step in a fixed-degree correction list, bundled with preservation of
the prescribed linear term. -/
 noncomputable def correctionStep
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (H : Approximation (F := F) L)
    (d : {d : sigma →₀ ℕ // d.degree = m}) :
    Approximation (F := F) L := by
  have hd : 2 ≤ d.1.degree := by
    simpa only [d.2] using hm
  exact
    ⟨correctedIntertwiner hpi e ebar H.2 d.1 hd,
      correctedIntertwiner_hasLinearTerm hpi e ebar H.2 d.1 hd⟩

/-- Apply a list of fixed-degree monomial corrections from left to right. -/
 noncomputable def correctList
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L) :
    Approximation (F := F) L :=
  ds.foldl (correctionStep hpi e ebar hm) H

private theorem coeff_correctionStep_eq_of_degree_lt
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (H : Approximation (F := F) L)
    (d : {d : sigma →₀ ℕ // d.degree = m})
    (q : sigma →₀ ℕ) (hq : q.degree < m) :
    MvPowerSeries.coeff q (correctionStep hpi e ebar hm H d).1 =
      MvPowerSeries.coeff q H.1 := by
  have hqd : q ≠ d.1 := by
    intro h
    have hdegree : q.degree = d.1.degree :=
      congrArg (fun x : sigma →₀ ℕ => x.degree) h
    rw [d.2] at hdegree
    omega
  simp only [correctionStep, correctedIntertwiner,
    monomialCorrection, map_add,
    MvPowerSeries.coeff_monomial_ne hqd, add_zero]

private theorem coeff_correctList_eq_of_degree_lt
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (q : sigma →₀ ℕ) (hq : q.degree < m) :
    MvPowerSeries.coeff q (correctList hpi e ebar hm ds H).1 =
      MvPowerSeries.coeff q H.1 := by
  induction ds generalizing H with
  | nil => rfl
  | cons d ds ih =>
      calc
        MvPowerSeries.coeff q
              (correctList hpi e ebar hm (d :: ds) H).1 =
            MvPowerSeries.coeff q
              (correctList hpi e ebar hm ds
                (correctionStep hpi e ebar hm H d)).1 := by
              rfl
        _ = MvPowerSeries.coeff q
              (correctionStep hpi e ebar hm H d).1 :=
          ih (correctionStep hpi e ebar hm H d)
        _ = MvPowerSeries.coeff q H.1 :=
          coeff_correctionStep_eq_of_degree_lt
            hpi e ebar hm H d q hq

private theorem coeff_defect_correctionStep_eq_of_ne
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (H : Approximation (F := F) L)
    (q d : {d : sigma →₀ ℕ // d.degree = m})
    (hqd : q ≠ d) :
    MvPowerSeries.coeff q.1
        (defect e ebar (correctionStep hpi e ebar hm H d).1) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1) := by
  have hval : q.1 ≠ d.1 := by
    intro h
    exact hqd (Subtype.ext h)
  change
    MvPowerSeries.coeff q.1
        (defect e ebar
          (H.1 + MvPowerSeries.monomial d.1 _)) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1)
  rw [coeff_defect_add_monomial_eq_of_degree_le
    e ebar H.2 q.1 d.1 (by omega) (by omega)]
  simp [hval]

private theorem coeff_defect_correctList_eq_of_not_mem
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∉ ds) :
    MvPowerSeries.coeff q.1
        (defect e ebar (correctList hpi e ebar hm ds H).1) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1) := by
  induction ds generalizing H with
  | nil => rfl
  | cons d ds ih =>
      have hqd : q ≠ d := by
        intro h
        apply hq
        simp [h]
      have hqds : q ∉ ds := by
        intro h
        exact hq (List.mem_cons_of_mem d h)
      calc
        MvPowerSeries.coeff q.1
              (defect e ebar
                (correctList hpi e ebar hm (d :: ds) H).1) =
            MvPowerSeries.coeff q.1
              (defect e ebar
                (correctList hpi e ebar hm ds
                  (correctionStep hpi e ebar hm H d)).1) := by
              rfl
        _ = MvPowerSeries.coeff q.1
              (defect e ebar
                (correctionStep hpi e ebar hm H d).1) :=
          ih (correctionStep hpi e ebar hm H d) hqds
        _ = MvPowerSeries.coeff q.1 (defect e ebar H.1) :=
          coeff_defect_correctionStep_eq_of_ne
            hpi e ebar hm H q d hqd

private theorem coeff_defect_correctList_eq_zero_of_mem
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (hds : ds.Nodup)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∈ ds) :
    MvPowerSeries.coeff q.1
        (defect e ebar (correctList hpi e ebar hm ds H).1) = 0 := by
  induction ds generalizing H with
  | nil => simp at hq
  | cons d ds ih =>
      have hdnot : d ∉ ds := (List.nodup_cons.mp hds).1
      have hds' : ds.Nodup := (List.nodup_cons.mp hds).2
      by_cases hqd : q = d
      · subst q
        calc
          MvPowerSeries.coeff d.1
                (defect e ebar
                  (correctList hpi e ebar hm (d :: ds) H).1) =
              MvPowerSeries.coeff d.1
                (defect e ebar
                  (correctList hpi e ebar hm ds
                    (correctionStep hpi e ebar hm H d)).1) := by
                rfl
          _ = MvPowerSeries.coeff d.1
                (defect e ebar
                  (correctionStep hpi e ebar hm H d).1) :=
            coeff_defect_correctList_eq_of_not_mem
              hpi e ebar hm ds
                (correctionStep hpi e ebar hm H d) d hdnot
          _ = 0 := by
            change
              MvPowerSeries.coeff d.1
                (defect e ebar
                  (correctedIntertwiner hpi e ebar H.2 d.1 _)) = 0
            exact
              coeff_defect_correctedIntertwiner_eq_zero
                hpi e ebar H.2 d.1 (by omega)
      · have hqds : q ∈ ds := by
          exact (List.mem_cons.mp hq).resolve_left hqd
        change
          MvPowerSeries.coeff q.1
              (defect e ebar
                (correctList hpi e ebar hm ds
                  (correctionStep hpi e ebar hm H d)).1) = 0
        exact
          ih (correctionStep hpi e ebar hm H d) hds' hqds

/-- Correct every monomial in one fixed total degree. -/
 noncomputable def correctDegree
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m) :
    Approximation (F := F) L :=
  correctList hpi e ebar hm (degreeIndexList (sigma := sigma) m) H

private theorem coeff_correctDegree_eq_of_degree_lt
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m)
    (q : sigma →₀ ℕ) (hq : q.degree < m) :
    MvPowerSeries.coeff q (correctDegree hpi e ebar H m hm).1 =
      MvPowerSeries.coeff q H.1 :=
  coeff_correctList_eq_of_degree_lt
    hpi e ebar hm (degreeIndexList (sigma := sigma) m) H q hq

private theorem coeff_defect_correctDegree_eq_zero
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m)
    (q : sigma →₀ ℕ) (hq : q.degree = m) :
    MvPowerSeries.coeff q
        (defect e ebar (correctDegree hpi e ebar H m hm).1) = 0 := by
  let q' : {d : sigma →₀ ℕ // d.degree = m} := ⟨q, hq⟩
  change
    MvPowerSeries.coeff q'.1
        (defect e ebar
          (correctList hpi e ebar hm
            (degreeIndexList (sigma := sigma) m) H).1) = 0
  exact
    coeff_defect_correctList_eq_zero_of_mem
      hpi e ebar hm (degreeIndexList (sigma := sigma) m) H
        (degreeIndexList_nodup (sigma := sigma) m) q'
        (mem_degreeIndexList (sigma := sigma) m q')

/-- The bundled finite-degree approximations.  Stage zero is the prescribed
linear form, and stage `n + 1` corrects total degree `n + 2`. -/
 noncomputable def approximation
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    ℕ → Approximation (F := F) L
  | 0 => ⟨linearForm L, linearForm_hasLinearTerm L⟩
  | n + 1 =>
      correctDegree hpi e ebar
        (approximation hpi e ebar L n) (n + 2) (by omega)

/-- The stage-`n` finite-degree approximation to the intertwiner with linear
term `L`. -/
noncomputable def intertwinerApproximation
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) (n : ℕ) :
    MvPowerSeries sigma F.valuationSubring :=
  (approximation hpi e ebar L n).1

/-- Every finite-degree approximation retains the prescribed linear term. -/
theorem intertwinerApproximation_hasLinearTerm
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) (n : ℕ) :
    HasLinearTerm (intertwinerApproximation hpi e ebar L n) L :=
  (approximation hpi e ebar L n).2

/-- Stage zero is exactly the prescribed linear form. -/
@[simp]
theorem intertwinerApproximation_zero
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    intertwinerApproximation hpi e ebar L 0 = linearForm L :=
  rfl

/-- Passing from stage `n` to stage `n + 1` leaves every coefficient below
total degree `n + 2` unchanged. -/
theorem coeff_intertwinerApproximation_succ_eq_of_degree_lt
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    (n : ℕ) (q : sigma →₀ ℕ) (hq : q.degree < n + 2) :
    MvPowerSeries.coeff q
        (intertwinerApproximation hpi e ebar L (n + 1)) =
      MvPowerSeries.coeff q
        (intertwinerApproximation hpi e ebar L n) := by
  exact
    coeff_correctDegree_eq_of_degree_lt
      hpi e ebar (approximation hpi e ebar L n)
        (n + 2) (by omega) q hq

/-- Stage `n + 1` has zero defect in every coordinate of total degree
`n + 2`. -/
theorem coeff_defect_intertwinerApproximation_succ_eq_zero
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    (n : ℕ) (q : sigma →₀ ℕ) (hq : q.degree = n + 2) :
    MvPowerSeries.coeff q
        (defect e ebar
          (intertwinerApproximation hpi e ebar L (n + 1))) = 0 := by
  exact
    coeff_defect_correctDegree_eq_zero
      hpi e ebar (approximation hpi e ebar L n)
        (n + 2) (by omega) q hq

/-- Once a coefficient lies below the next correction degree, it remains
unchanged at every later finite stage. -/
theorem coeff_intertwinerApproximation_eq_of_le
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    (q : sigma →₀ ℕ) {m n : ℕ} (hmn : m ≤ n)
    (hq : q.degree < m + 2) :
    MvPowerSeries.coeff q
        (intertwinerApproximation hpi e ebar L n) =
      MvPowerSeries.coeff q
        (intertwinerApproximation hpi e ebar L m) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [
        coeff_intertwinerApproximation_succ_eq_of_degree_lt
          hpi e ebar L n q (by omega)]
      exact ih

/-- The full recursive series takes the coefficient of a monomial of degree
`m` from the first stage which has already corrected degree `m`. -/
noncomputable def recursiveIntertwiner
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    MvPowerSeries sigma F.valuationSubring :=
  fun d =>
    MvPowerSeries.coeff d
      (intertwinerApproximation hpi e ebar L (d.degree - 1))

/-- The defining stabilized-coefficient formula. -/
@[simp]
theorem coeff_recursiveIntertwiner
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) (d : sigma →₀ ℕ) :
    MvPowerSeries.coeff d (recursiveIntertwiner hpi e ebar L) =
      MvPowerSeries.coeff d
        (intertwinerApproximation hpi e ebar L (d.degree - 1)) :=
  rfl

/-- Through degree `n + 1`, the stabilized series agrees with the stage-`n`
finite approximation. -/
theorem coeff_recursiveIntertwiner_eq_intertwinerApproximation
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    (n : ℕ) (d : sigma →₀ ℕ) (hd : d.degree ≤ n + 1) :
    MvPowerSeries.coeff d (recursiveIntertwiner hpi e ebar L) =
      MvPowerSeries.coeff d
        (intertwinerApproximation hpi e ebar L n) := by
  rw [coeff_recursiveIntertwiner]
  symm
  exact
    coeff_intertwinerApproximation_eq_of_le
      hpi e ebar L d (by omega) (by omega)

/-- The stabilized recursive series retains the prescribed linear term. -/
theorem recursiveIntertwiner_hasLinearTerm
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    HasLinearTerm (recursiveIntertwiner hpi e ebar L) L := by
  rw [HasLinearTerm]
  apply MvPowerSeries.nat_le_order
  intro d hd
  have hdNat : d.degree < 2 := by
    exact_mod_cast hd
  rw [map_sub,
    coeff_recursiveIntertwiner_eq_intertwinerApproximation
      hpi e ebar L 0 d (by omega),
    intertwinerApproximation_zero,
    sub_self]

/-- Every coefficient of the defect of the stabilized recursive series
vanishes. -/
theorem coeff_defect_recursiveIntertwiner_eq_zero
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    (d : sigma →₀ ℕ) :
    MvPowerSeries.coeff d
        (defect e ebar (recursiveIntertwiner hpi e ebar L)) = 0 := by
  by_cases hd : d.degree < 2
  · have hlt :
        (d.degree : ℕ∞) <
          (defect e ebar (recursiveIntertwiner hpi e ebar L)).order := by
      have hd' : (d.degree : ℕ∞) < (2 : ℕ∞) := by
        exact_mod_cast hd
      exact
        hd'.trans_le
          (two_le_order_defect e ebar
            (recursiveIntertwiner_hasLinearTerm hpi e ebar L))
    exact MvPowerSeries.coeff_of_lt_order hlt
  · let n := d.degree - 2
    have hdegree : d.degree = n + 2 := by
      dsimp only [n]
      omega
    have hcoeff :
        ∀ q : sigma →₀ ℕ, q.degree ≤ d.degree →
          MvPowerSeries.coeff q
              (recursiveIntertwiner hpi e ebar L) =
            MvPowerSeries.coeff q
              (intertwinerApproximation hpi e ebar L (n + 1)) := by
      intro q hq
      apply
        coeff_recursiveIntertwiner_eq_intertwinerApproximation
          hpi e ebar L (n + 1) q
      omega
    have hstable :=
      coeff_defect_eq_of_coeff_eq_degree_le
        e ebar
        (recursiveIntertwiner_hasLinearTerm
          hpi e ebar L).constantCoeff_eq_zero
        (intertwinerApproximation_hasLinearTerm
          hpi e ebar L (n + 1)).constantCoeff_eq_zero
        (m := d.degree) hcoeff (d := d) (by rfl)
    rw [hstable]
    exact
      coeff_defect_intertwinerApproximation_succ_eq_zero
        hpi e ebar L n d hdegree

/-- The stabilized recursive series solves the same-uniformizer
Lubin--Tate intertwining equation. -/
theorem recursiveIntertwiner_intertwines
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    Intertwines e ebar (recursiveIntertwiner hpi e ebar L) := by
  rw [intertwines_iff_defect_eq_zero]
  apply MvPowerSeries.ext
  intro d
  exact coeff_defect_recursiveIntertwiner_eq_zero hpi e ebar L d

 theorem hasLinearTerm_add_monomial
    {H : MvPowerSeries sigma F.valuationSubring}
    {L : sigma → F.valuationSubring}
    (hH : HasLinearTerm H L)
    (d : sigma →₀ ℕ) (hd : 2 ≤ d.degree)
    (c : F.valuationSubring) :
    HasLinearTerm (H + MvPowerSeries.monomial d c) L := by
  rw [HasLinearTerm]
  have hmonomial :
      (2 : ℕ∞) ≤ (MvPowerSeries.monomial d c).order := by
    apply MvPowerSeries.nat_le_order
    intro q hq
    have hqNat : q.degree < 2 := by
      exact_mod_cast hq
    have hqd : q ≠ d := by
      intro h
      have hdegree :=
        congrArg (fun x : sigma →₀ ℕ => x.degree) h
      omega
    rw [MvPowerSeries.coeff_monomial_ne hqd]
  rw [show
    H + MvPowerSeries.monomial d c - linearForm L =
      (H - linearForm L) + MvPowerSeries.monomial d c by ring]
  exact
    (le_min hH hmonomial).trans
      MvPowerSeries.min_order_le_add

/-- Replace one coefficient in a fixed total degree by the corresponding
coefficient of a target series. -/
 noncomputable def replacementStep
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (d : {d : sigma →₀ ℕ // d.degree = m}) :
    Approximation (F := F) L :=
  ⟨H.1 + MvPowerSeries.monomial d.1
      (MvPowerSeries.coeff d.1 target -
        MvPowerSeries.coeff d.1 H.1),
    hasLinearTerm_add_monomial H.2 d.1 (by omega)
      (MvPowerSeries.coeff d.1 target -
        MvPowerSeries.coeff d.1 H.1)⟩

/-- Replace the coefficients indexed by a list in a fixed total degree. -/
 noncomputable def replaceList
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L) :
    Approximation (F := F) L :=
  ds.foldl (replacementStep hm target) H

private theorem coeff_replacementStep_self
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (d : {d : sigma →₀ ℕ // d.degree = m}) :
    MvPowerSeries.coeff d.1 (replacementStep hm target H d).1 =
      MvPowerSeries.coeff d.1 target := by
  simp [replacementStep, MvPowerSeries.coeff_monomial_same]

private theorem coeff_replacementStep_eq_of_ne
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (q d : {d : sigma →₀ ℕ // d.degree = m})
    (hqd : q ≠ d) :
    MvPowerSeries.coeff q.1 (replacementStep hm target H d).1 =
      MvPowerSeries.coeff q.1 H.1 := by
  have hval : q.1 ≠ d.1 := by
    intro h
    exact hqd (Subtype.ext h)
  simp [replacementStep, MvPowerSeries.coeff_monomial_ne hval]

private theorem coeff_replaceList_eq_of_degree_lt
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (q : sigma →₀ ℕ) (hq : q.degree < m) :
    MvPowerSeries.coeff q (replaceList hm target ds H).1 =
      MvPowerSeries.coeff q H.1 := by
  induction ds generalizing H with
  | nil => rfl
  | cons d ds ih =>
      have hqd : q ≠ d.1 := by
        intro h
        have hdegree :=
          congrArg (fun x : sigma →₀ ℕ => x.degree) h
        omega
      calc
        MvPowerSeries.coeff q
              (replaceList hm target (d :: ds) H).1 =
            MvPowerSeries.coeff q
              (replaceList hm target ds
                (replacementStep hm target H d)).1 := by
              rfl
        _ = MvPowerSeries.coeff q
              (replacementStep hm target H d).1 :=
          ih (replacementStep hm target H d)
        _ = MvPowerSeries.coeff q H.1 := by
          simp [replacementStep,
            MvPowerSeries.coeff_monomial_ne hqd]

private theorem coeff_replaceList_eq_of_not_mem
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∉ ds) :
    MvPowerSeries.coeff q.1 (replaceList hm target ds H).1 =
      MvPowerSeries.coeff q.1 H.1 := by
  induction ds generalizing H with
  | nil => rfl
  | cons d ds ih =>
      have hqd : q ≠ d := by
        intro h
        apply hq
        simp [h]
      have hqds : q ∉ ds := by
        intro h
        exact hq (List.mem_cons_of_mem d h)
      calc
        MvPowerSeries.coeff q.1
              (replaceList hm target (d :: ds) H).1 =
            MvPowerSeries.coeff q.1
              (replaceList hm target ds
                (replacementStep hm target H d)).1 := by
              rfl
        _ = MvPowerSeries.coeff q.1
              (replacementStep hm target H d).1 :=
          ih (replacementStep hm target H d) hqds
        _ = MvPowerSeries.coeff q.1 H.1 :=
          coeff_replacementStep_eq_of_ne
            hm target H q d hqd

private theorem coeff_replaceList_eq_target_of_mem
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (hds : ds.Nodup)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∈ ds) :
    MvPowerSeries.coeff q.1 (replaceList hm target ds H).1 =
      MvPowerSeries.coeff q.1 target := by
  induction ds generalizing H with
  | nil => simp at hq
  | cons d ds ih =>
      have hdnot : d ∉ ds := (List.nodup_cons.mp hds).1
      have hds' : ds.Nodup := (List.nodup_cons.mp hds).2
      by_cases hqd : q = d
      · subst q
        calc
          MvPowerSeries.coeff d.1
                (replaceList hm target (d :: ds) H).1 =
              MvPowerSeries.coeff d.1
                (replaceList hm target ds
                  (replacementStep hm target H d)).1 := by
                rfl
          _ = MvPowerSeries.coeff d.1
                (replacementStep hm target H d).1 :=
            coeff_replaceList_eq_of_not_mem
              hm target ds (replacementStep hm target H d) d hdnot
          _ = MvPowerSeries.coeff d.1 target :=
            coeff_replacementStep_self hm target H d
      · have hqds : q ∈ ds :=
          (List.mem_cons.mp hq).resolve_left hqd
        change
          MvPowerSeries.coeff q.1
              (replaceList hm target ds
                (replacementStep hm target H d)).1 =
            MvPowerSeries.coeff q.1 target
        exact
          ih (replacementStep hm target H d) hds' hqds

private theorem coeff_defect_replacementStep_eq_of_ne
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (q d : {d : sigma →₀ ℕ // d.degree = m})
    (hqd : q ≠ d) :
    MvPowerSeries.coeff q.1
        (defect e ebar (replacementStep hm target H d).1) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1) := by
  have hval : q.1 ≠ d.1 := by
    intro h
    exact hqd (Subtype.ext h)
  change
    MvPowerSeries.coeff q.1
        (defect e ebar
          (H.1 + MvPowerSeries.monomial d.1 _)) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1)
  rw [coeff_defect_add_monomial_eq_of_degree_le
    e ebar H.2 q.1 d.1 (by omega) (by omega)]
  simp [hval]

private theorem coeff_defect_replaceList_eq_of_not_mem
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∉ ds) :
    MvPowerSeries.coeff q.1
        (defect e ebar (replaceList hm target ds H).1) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1) := by
  induction ds generalizing H with
  | nil => rfl
  | cons d ds ih =>
      have hqd : q ≠ d := by
        intro h
        apply hq
        simp [h]
      have hqds : q ∉ ds := by
        intro h
        exact hq (List.mem_cons_of_mem d h)
      calc
        MvPowerSeries.coeff q.1
              (defect e ebar
                (replaceList hm target (d :: ds) H).1) =
            MvPowerSeries.coeff q.1
              (defect e ebar
                (replaceList hm target ds
                  (replacementStep hm target H d)).1) := by
              rfl
        _ = MvPowerSeries.coeff q.1
              (defect e ebar
                (replacementStep hm target H d).1) :=
          ih (replacementStep hm target H d) hqds
        _ = MvPowerSeries.coeff q.1
              (defect e ebar H.1) :=
          coeff_defect_replacementStep_eq_of_ne
            e ebar hm target H q d hqd

private theorem coeff_defect_replaceList_of_mem
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (hds : ds.Nodup)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∈ ds) :
    MvPowerSeries.coeff q.1
        (defect e ebar (replaceList hm target ds H).1) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1) +
        pi * ((1 - pi ^ (m - 1)) *
          (MvPowerSeries.coeff q.1 target -
            MvPowerSeries.coeff q.1 H.1)) := by
  induction ds generalizing H with
  | nil => simp at hq
  | cons d ds ih =>
      have hdnot : d ∉ ds := (List.nodup_cons.mp hds).1
      have hds' : ds.Nodup := (List.nodup_cons.mp hds).2
      by_cases hqd : q = d
      · subst q
        have htail :
            MvPowerSeries.coeff d.1
                (defect e ebar
                  (replaceList hm target ds
                    (replacementStep hm target H d)).1) =
              MvPowerSeries.coeff d.1
                (defect e ebar
                  (replacementStep hm target H d).1) := by
          exact
            coeff_defect_replaceList_eq_of_not_mem
              e ebar hm target ds
                (replacementStep hm target H d) d hdnot
        calc
          MvPowerSeries.coeff d.1
                (defect e ebar
                  (replaceList hm target (d :: ds) H).1) =
              MvPowerSeries.coeff d.1
                (defect e ebar
                  (replacementStep hm target H d).1) := by
                rw [show
                  replaceList hm target (d :: ds) H =
                    replaceList hm target ds
                      (replacementStep hm target H d) by rfl]
                exact htail
          _ = MvPowerSeries.coeff d.1 (defect e ebar H.1) +
                pi * ((1 - pi ^ (m - 1)) *
                  (MvPowerSeries.coeff d.1 target -
                    MvPowerSeries.coeff d.1 H.1)) := by
            change
              MvPowerSeries.coeff d.1
                  (defect e ebar
                    (H.1 + MvPowerSeries.monomial d.1 _)) =
                _
            rw [coeff_defect_add_monomial_eq_of_degree_le
              e ebar H.2 d.1 d.1 (by rfl) (by omega)]
            simp [d.2]
      · have hqds : q ∈ ds :=
          (List.mem_cons.mp hq).resolve_left hqd
        calc
          MvPowerSeries.coeff q.1
                (defect e ebar
                  (replaceList hm target (d :: ds) H).1) =
              MvPowerSeries.coeff q.1
                (defect e ebar
                  (replaceList hm target ds
                    (replacementStep hm target H d)).1) := by
                rfl
          _ = MvPowerSeries.coeff q.1
                (defect e ebar
                  (replacementStep hm target H d).1) +
              pi * ((1 - pi ^ (m - 1)) *
                (MvPowerSeries.coeff q.1 target -
                  MvPowerSeries.coeff q.1
                    (replacementStep hm target H d).1)) :=
            ih (replacementStep hm target H d) hds' hqds
          _ = MvPowerSeries.coeff q.1 (defect e ebar H.1) +
              pi * ((1 - pi ^ (m - 1)) *
                (MvPowerSeries.coeff q.1 target -
                  MvPowerSeries.coeff q.1 H.1)) := by
            rw [
              coeff_defect_replacementStep_eq_of_ne
                e ebar hm target H q d hqd,
              coeff_replacementStep_eq_of_ne
                hm target H q d hqd]

/-- Replace every coefficient of one total degree by the corresponding
coefficient of a target series. -/
 noncomputable def replaceDegree
    {L : sigma → F.valuationSubring}
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m) :
    Approximation (F := F) L :=
  replaceList hm target (degreeIndexList (sigma := sigma) m) H

private theorem coeff_replaceDegree_eq_target_of_degree_le
    {L : sigma → F.valuationSubring}
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m)
    (hlower : ∀ q : sigma →₀ ℕ, q.degree < m →
      MvPowerSeries.coeff q H.1 =
        MvPowerSeries.coeff q target)
    (q : sigma →₀ ℕ) (hq : q.degree ≤ m) :
    MvPowerSeries.coeff q (replaceDegree target H m hm).1 =
      MvPowerSeries.coeff q target := by
  by_cases hlt : q.degree < m
  · calc
      MvPowerSeries.coeff q (replaceDegree target H m hm).1 =
          MvPowerSeries.coeff q H.1 :=
        coeff_replaceList_eq_of_degree_lt
          hm target (degreeIndexList (sigma := sigma) m) H q hlt
      _ = MvPowerSeries.coeff q target := hlower q hlt
  · have heq : q.degree = m := by omega
    let q' : {d : sigma →₀ ℕ // d.degree = m} := ⟨q, heq⟩
    exact
      coeff_replaceList_eq_target_of_mem
        hm target (degreeIndexList (sigma := sigma) m) H
          (degreeIndexList_nodup m) q'
          (mem_degreeIndexList m q')

private theorem coeff_defect_replaceDegree
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m)
    (q : sigma →₀ ℕ) (hq : q.degree = m) :
    MvPowerSeries.coeff q
        (defect e ebar (replaceDegree target H m hm).1) =
      MvPowerSeries.coeff q (defect e ebar H.1) +
        pi * ((1 - pi ^ (m - 1)) *
          (MvPowerSeries.coeff q target -
            MvPowerSeries.coeff q H.1)) := by
  let q' : {d : sigma →₀ ℕ // d.degree = m} := ⟨q, hq⟩
  exact
    coeff_defect_replaceList_of_mem
      e ebar hm target (degreeIndexList (sigma := sigma) m) H
        (degreeIndexList_nodup m) q'
        (mem_degreeIndexList m q')

private theorem coeff_eq_linearForm_of_hasLinearTerm
    {H : MvPowerSeries sigma F.valuationSubring}
    {L : sigma → F.valuationSubring}
    (hH : HasLinearTerm H L)
    (d : sigma →₀ ℕ) (hd : d.degree < 2) :
    MvPowerSeries.coeff d H =
      MvPowerSeries.coeff d (linearForm L) := by
  have hd' : (d.degree : ℕ∞) < (2 : ℕ∞) := by
    exact_mod_cast hd
  have hzero :=
    MvPowerSeries.coeff_of_lt_order (hd'.trans_le hH)
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

/-- Any intertwiner with a prescribed linear term is the recursively
constructed intertwiner. -/
theorem eq_recursiveIntertwiner_of_hasLinearTerm_of_intertwines
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    {H : MvPowerSeries sigma F.valuationSubring}
    (hH : HasLinearTerm H L)
    (hI : Intertwines e ebar H) :
    H = recursiveIntertwiner hpi e ebar L := by
  let R := recursiveIntertwiner hpi e ebar L
  have hRlin : HasLinearTerm R L :=
    recursiveIntertwiner_hasLinearTerm hpi e ebar L
  have hHdef : defect e ebar H = 0 :=
    (intertwines_iff_defect_eq_zero e ebar H).mp hI
  have hRdef : defect e ebar R = 0 :=
    (intertwines_iff_defect_eq_zero e ebar R).mp
      (recursiveIntertwiner_intertwines hpi e ebar L)
  apply MvPowerSeries.ext
  intro d
  have hall :
      ∀ m : ℕ, ∀ q : sigma →₀ ℕ, q.degree = m →
        MvPowerSeries.coeff q H =
          MvPowerSeries.coeff q R := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro q hq
        by_cases hm : m < 2
        · have hq2 : q.degree < 2 := by omega
          calc
            MvPowerSeries.coeff q H =
                MvPowerSeries.coeff q (linearForm L) :=
              coeff_eq_linearForm_of_hasLinearTerm hH q hq2
            _ = MvPowerSeries.coeff q R :=
              (coeff_eq_linearForm_of_hasLinearTerm
                hRlin q hq2).symm
        · have hm2 : 2 ≤ m := by omega
          let HA : Approximation (F := F) L := ⟨H, hH⟩
          let J := replaceDegree R HA m hm2
          have hlower :
              ∀ r : sigma →₀ ℕ, r.degree < m →
                MvPowerSeries.coeff r H =
                  MvPowerSeries.coeff r R := by
            intro r hr
            exact ih r.degree hr r rfl
          have hthrough :
              ∀ r : sigma →₀ ℕ, r.degree ≤ m →
                MvPowerSeries.coeff r J.1 =
                  MvPowerSeries.coeff r R := by
            intro r hr
            exact
              coeff_replaceDegree_eq_target_of_degree_le
                R HA m hm2 hlower r hr
          have hdefeq :
              MvPowerSeries.coeff q (defect e ebar J.1) =
                MvPowerSeries.coeff q (defect e ebar R) :=
            coeff_defect_eq_of_coeff_eq_degree_le
              e ebar J.2.constantCoeff_eq_zero
                hRlin.constantCoeff_eq_zero
                (m := m) hthrough (d := q) (by omega)
          have hJzero :
              MvPowerSeries.coeff q (defect e ebar J.1) = 0 := by
            rw [hdefeq, hRdef, MvPowerSeries.coeff_zero]
          have hformula :=
            coeff_defect_replaceDegree
              e ebar R HA m hm2 q hq
          have hproduct :
              pi * ((1 - pi ^ (m - 1)) *
                (MvPowerSeries.coeff q R -
                  MvPowerSeries.coeff q H)) = 0 := by
            rw [show J = replaceDegree R HA m hm2 by rfl] at hJzero
            rw [hJzero, hHdef, MvPowerSeries.coeff_zero,
              zero_add] at hformula
            exact hformula.symm
          have hpine : pi ≠ (0 : F.valuationSubring) := by
            intro hp
            apply hpi.ne_zero
            simpa using congrArg
              (fun x : F.valuationSubring => (x : K)) hp
          have hunit :
              IsUnit (1 - pi ^ (m - 1)) :=
            isUnit_one_sub_uniformizer_pow hpi (by omega)
          have hrest :
              (1 - pi ^ (m - 1)) *
                (MvPowerSeries.coeff q R -
                  MvPowerSeries.coeff q H) = 0 :=
            (mul_eq_zero.mp hproduct).resolve_left hpine
          have hdiff :
              MvPowerSeries.coeff q R -
                MvPowerSeries.coeff q H = 0 :=
            (mul_eq_zero.mp hrest).resolve_left hunit.ne_zero
          exact (sub_eq_zero.mp hdiff).symm
  exact hall d.degree d rfl

/-- Two same-uniformizer intertwiners with the same prescribed linear term
are equal. -/
theorem eq_of_hasLinearTerm_of_intertwines
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    {H H' : MvPowerSeries sigma F.valuationSubring}
    (hH : HasLinearTerm H L) (hI : Intertwines e ebar H)
    (hH' : HasLinearTerm H' L) (hI' : Intertwines e ebar H') :
    H = H' :=
  (eq_recursiveIntertwiner_of_hasLinearTerm_of_intertwines
      hpi e ebar L hH hI).trans
    (eq_recursiveIntertwiner_of_hasLinearTerm_of_intertwines
      hpi e ebar L hH' hI').symm

/-- There is a unique same-uniformizer intertwiner with any prescribed
linear term. -/
theorem existsUnique_intertwiner
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    ∃! H : MvPowerSeries sigma F.valuationSubring,
      HasLinearTerm H L ∧ Intertwines e ebar H := by
  refine
    ⟨recursiveIntertwiner hpi e ebar L,
      ⟨recursiveIntertwiner_hasLinearTerm hpi e ebar L,
        recursiveIntertwiner_intertwines hpi e ebar L⟩, ?_⟩
  intro H hH
  exact
    eq_recursiveIntertwiner_of_hasLinearTerm_of_intertwines
      hpi e ebar L hH.1 hH.2

end SameUniformizer
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.StandardFormalGroup
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The standard Lubin--Tate formal group

The recursive same-uniformizer intertwiner applied to the standard
Lubin--Tate series produces the formal group law and all of its scalar
endomorphisms.  The structural identities are proved from the uniqueness of
an intertwiner with prescribed linear term.

This file also records the substitution closure properties of
`SameUniformizer.Intertwines`.  They are useful independently of the
standard series: intertwiners remain intertwiners after a change of
variables, after substituting an intertwining family, and after
one-variable power-series composition.
-/

noncomputable section

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w w'

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

section LinearTerms

variable {R : Type*} [CommRing R]
variable {σ : Type w} [Fintype σ]
variable {τ : Type w'} [Fintype τ]

namespace HasLinearTerm

/-- In total degree less than two, a series with prescribed linear term
agrees coefficientwise with that linear form. -/
theorem coeff_eq_linearForm
    {H : MvPowerSeries σ R} {L : σ → R}
    (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : d.degree < 2) :
    MvPowerSeries.coeff d H =
      MvPowerSeries.coeff d (linearForm L) := by
  have hd' : (d.degree : ℕ∞) < (2 : ℕ∞) := by
    exact_mod_cast hd
  have hzero :=
    MvPowerSeries.coeff_of_lt_order (hd'.trans_le hH)
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

/-- The coefficient of `X_i` is the prescribed coefficient `L_i`. -/
theorem coeff_single
    {H : MvPowerSeries σ R} {L : σ → R}
    (hH : HasLinearTerm H L) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) H = L i := by
  rw [hH.coeff_eq_linearForm (Finsupp.single i 1) (by simp)]
  classical
  simp [linearForm, MvPowerSeries.coeff_index_single_X]

private theorem linearForm_weighted_sum
    (L : σ → R) (M : σ → τ → R) :
    (∑ i, MvPowerSeries.C (L i) * linearForm (M i)) =
      linearForm (fun j => ∑ i, L i * M i j) := by
  classical
  apply MvPowerSeries.ext
  intro d
  simp only [linearForm, map_sum, MvPowerSeries.coeff_C_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Substituting series with prescribed linear terms composes their linear
coefficient matrices. -/
theorem subst
    {H : MvPowerSeries σ R} {L : σ → R}
    (hH : HasLinearTerm H L)
    {G : σ → MvPowerSeries τ R} {M : σ → τ → R}
    (hG : ∀ i, HasLinearTerm (G i) (M i)) :
    HasLinearTerm (MvPowerSeries.subst G H)
      (fun j => ∑ i, L i * M i j) := by
  have hGsubst : MvPowerSeries.HasSubst G :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero
      (fun i => (hG i).constantCoeff_eq_zero)
  have hGorder : ∀ i, (1 : ℕ∞) ≤ (G i).order :=
    fun i =>
      MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
        (hG i).constantCoeff_eq_zero
  have hinf : (1 : ℕ∞) ≤ ⨅ i, (G i).order :=
    le_iInf hGorder
  have houter :
      (2 : ℕ∞) ≤
        (MvPowerSeries.subst G (H - linearForm L)).order := by
    refine
      (show
        (2 : ℕ∞) ≤
          (⨅ i, (G i).order) * (H - linearForm L).order by
        calc
          (2 : ℕ∞) = 1 * 2 := by norm_num
          _ ≤ (⨅ i, (G i).order) *
              (H - linearForm L).order :=
            mul_le_mul hinf hH (by simp) (by simp)).trans
        (MvPowerSeries.le_order_subst hGsubst
          (H - linearForm L))
  have hsubstLinear :
      MvPowerSeries.subst G (linearForm L) =
        ∑ i, MvPowerSeries.C (L i) * G i := by
    classical
    rw [linearForm,
      ← MvPowerSeries.substAlgHom_apply hGsubst, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, MvPowerSeries.substAlgHom_X]
    simp
  have hlinearIdentity :
      MvPowerSeries.subst G (linearForm L) -
          linearForm (fun j => ∑ i, L i * M i j) =
        ∑ i, MvPowerSeries.C (L i) *
          (G i - linearForm (M i)) := by
    rw [hsubstLinear, ← linearForm_weighted_sum L M,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hlinear :
      (2 : ℕ∞) ≤
        (MvPowerSeries.subst G (linearForm L) -
          linearForm (fun j => ∑ i, L i * M i j)).order := by
    rw [hlinearIdentity]
    apply MvPowerSeries.nat_le_order
    intro d hd
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [MvPowerSeries.coeff_C_mul]
    have hd' : (d.degree : ℕ∞) < (2 : ℕ∞) := by
      exact_mod_cast hd
    rw [MvPowerSeries.coeff_of_lt_order
      (hd'.trans_le (hG i)), mul_zero]
  rw [HasLinearTerm]
  have hdecompose :
      MvPowerSeries.subst G H -
          linearForm (fun j => ∑ i, L i * M i j) =
        MvPowerSeries.subst G (H - linearForm L) +
          (MvPowerSeries.subst G (linearForm L) -
            linearForm (fun j => ∑ i, L i * M i j)) := by
    rw [MvPowerSeries.subst_sub hGsubst]
    ring
  rw [hdecompose]
  exact
    (le_min houter hlinear).trans
      MvPowerSeries.min_order_le_add

end HasLinearTerm

private theorem linearForm_basis (i : σ) :
    linearForm (R := R)
        (fun j : σ => if j = i then (1 : R) else 0) =
      (MvPowerSeries.X i : MvPowerSeries σ R) := by
  classical
  simp [linearForm]

/-- A variable has the corresponding standard-basis linear term. -/
theorem hasLinearTerm_X (i : σ) :
    HasLinearTerm (MvPowerSeries.X i : MvPowerSeries σ R)
      (fun j => if j = i then (1 : R) else 0) := by
  rw [HasLinearTerm, linearForm_basis i, sub_self]
  simp

/-- Zero has zero linear term. -/
theorem hasLinearTerm_zero :
    HasLinearTerm (0 : MvPowerSeries σ R) (fun _ => 0) := by
  simp [HasLinearTerm, linearForm]

end LinearTerms

section SubstitutionClosure

variable {σ : Type w}
variable {τ : Type w'}

/-- Multivariable substitution commutes with substituting a multivariable
series into a one-variable power series. -/
theorem subst_powerSeries_subst
    {H : MvPowerSeries σ F.valuationSubring}
    (hH : PowerSeries.HasSubst H)
    {G : σ → MvPowerSeries τ F.valuationSubring}
    (hG : MvPowerSeries.HasSubst G)
    (f : PowerSeries F.valuationSubring) :
    MvPowerSeries.subst G (PowerSeries.subst H f) =
      PowerSeries.subst (MvPowerSeries.subst G H) f := by
  change
    MvPowerSeries.subst G
        (MvPowerSeries.subst (fun _ : Unit => H) f) =
      MvPowerSeries.subst
        (fun _ : Unit => MvPowerSeries.subst G H) f
  exact MvPowerSeries.subst_comp_subst_apply hH.const hG f

/-- Substituting a family into `e(X_i)` gives `e` evaluated at the
corresponding member of that family. -/
theorem subst_inVariable
    (e : LubinTateSeries F π)
    {G : σ → MvPowerSeries τ F.valuationSubring}
    (hG : MvPowerSeries.HasSubst G) (i : σ) :
    MvPowerSeries.subst G (inVariable e i) =
      PowerSeries.subst (G i) e.toPowerSeries := by
  rw [inVariable]
  rw [subst_powerSeries_subst (PowerSeries.HasSubst.X i) hG]
  simp [MvPowerSeries.subst_X hG]

namespace Intertwines

/-- An intertwiner remains an intertwiner after substituting a family of
intertwiners. -/
theorem subst
    [Fintype σ] [Fintype τ]
    {e ebar ehat : LubinTateSeries F π}
    {H : MvPowerSeries σ F.valuationSubring}
    (hH : Intertwines e ebar H)
    (hHsubst : PowerSeries.HasSubst H)
    {G : σ → MvPowerSeries τ F.valuationSubring}
    (hGsubst : MvPowerSeries.HasSubst G)
    (hG : ∀ i, Intertwines ebar ehat (G i)) :
    Intertwines e ehat (MvPowerSeries.subst G H) := by
  rw [Intertwines] at hH ⊢
  calc
    PowerSeries.subst (MvPowerSeries.subst G H) e.toPowerSeries =
        MvPowerSeries.subst G
          (PowerSeries.subst H e.toPowerSeries) :=
      (subst_powerSeries_subst hHsubst hGsubst
        e.toPowerSeries).symm
    _ = MvPowerSeries.subst G
          (MvPowerSeries.subst
            (fun i : σ => inVariable ebar i) H) := by
      rw [hH]
    _ = MvPowerSeries.subst
          (fun i : σ =>
            MvPowerSeries.subst G (inVariable ebar i)) H :=
      MvPowerSeries.subst_comp_subst_apply
        (inVariable_hasSubst ebar) hGsubst H
    _ = MvPowerSeries.subst
          (fun i : σ =>
            PowerSeries.subst (G i) ebar.toPowerSeries) H := by
      congr 1
      funext i
      exact subst_inVariable ebar hGsubst i
    _ = MvPowerSeries.subst
          (fun i : σ =>
            MvPowerSeries.subst
              (fun j : τ => inVariable ehat j) (G i)) H := by
      congr 1
      funext i
      exact hG i
    _ = MvPowerSeries.subst
          (fun j : τ => inVariable ehat j)
          (MvPowerSeries.subst G H) :=
      (MvPowerSeries.subst_comp_subst_apply
        hGsubst (inVariable_hasSubst ehat) H).symm

/-- Reindexing variables preserves the intertwining equation. -/
theorem reindex
    [Fintype σ] [Fintype τ]
    {e ebar : LubinTateSeries F π}
    {H : MvPowerSeries σ F.valuationSubring}
    (hH : Intertwines e ebar H)
    (hHsubst : PowerSeries.HasSubst H)
    (f : σ → τ) :
    Intertwines e ebar
      (MvPowerSeries.subst
        (fun i => MvPowerSeries.X (f i)) H) := by
  apply hH.subst hHsubst
    (MvPowerSeries.hasSubst_of_constantCoeff_zero
      (fun _ => by simp))
  intro i
  exact intertwines_X ebar (f i)

/-- One-variable power-series composition is a special case of
substitution by an intertwining family. -/
theorem powerSeries_subst
    [Fintype τ]
    {e ebar ehat : LubinTateSeries F π}
    {H : PowerSeries F.valuationSubring}
    (hH : Intertwines e ebar H)
    (hHsubst : PowerSeries.HasSubst H)
    {G : MvPowerSeries τ F.valuationSubring}
    (hG : Intertwines ebar ehat G)
    (hGsubst : PowerSeries.HasSubst G) :
    Intertwines e ehat (PowerSeries.subst G H) := by
  exact hH.subst hHsubst hGsubst.const (fun _ => hG)

end Intertwines

/-- Zero intertwines any two series with zero constant coefficient. -/
theorem intertwines_zero
    [Fintype σ]
    (e ebar : LubinTateSeries F π) :
    Intertwines e ebar
      (0 : MvPowerSeries σ F.valuationSubring) := by
  rw [Intertwines]
  change
    MvPowerSeries.subst
        (0 : Unit →
          MvPowerSeries σ F.valuationSubring)
        e.toPowerSeries =
      MvPowerSeries.subst
        (fun i : σ => inVariable ebar i) 0
  rw [MvPowerSeries.subst_zero_of_constantCoeff_zero
    e.constantCoeff_eq_zero]
  rw [← MvPowerSeries.substAlgHom_apply
    (inVariable_hasSubst ebar), map_zero]

end SubstitutionClosure

section StandardFormalGroup

variable (hπ :
  F.toCompleteDVF.valuation.IsUniformizer (π : K))

 abbrev standardSeries :
    LubinTateSeries F π :=
  standardLubinTateSeries hπ

/-- The unique two-variable series with linear term `X + Y` commuting with
the standard Lubin--Tate series. -/
noncomputable def standardFormalGroupPowerSeries :
    MvPowerSeries (Fin 2) F.valuationSubring :=
  recursiveIntertwiner hπ (standardSeries hπ)
    (standardSeries hπ) (fun _ => 1)

/-- The standard formal-group series has linear term `X + Y`. -/
theorem standardFormalGroupPowerSeries_hasLinearTerm :
    HasLinearTerm (standardFormalGroupPowerSeries hπ)
      (fun _ : Fin 2 => 1) :=
  recursiveIntertwiner_hasLinearTerm hπ
    (standardSeries hπ) (standardSeries hπ) (fun _ => 1)

/-- The standard formal-group series commutes with the standard
Lubin--Tate series. -/
theorem standardFormalGroupPowerSeries_intertwines :
    Intertwines (standardSeries hπ) (standardSeries hπ)
      (standardFormalGroupPowerSeries hπ) :=
  recursiveIntertwiner_intertwines hπ
    (standardSeries hπ) (standardSeries hπ) (fun _ => 1)

/-- The standard formal-group series is the unique two-variable
intertwiner with linear term `X + Y`. -/
theorem existsUnique_standardFormalGroupPowerSeries :
    ∃! H : MvPowerSeries (Fin 2) F.valuationSubring,
      HasLinearTerm H (fun _ : Fin 2 => 1) ∧
        Intertwines (standardSeries hπ) (standardSeries hπ) H :=
  existsUnique_intertwiner hπ
    (standardSeries hπ) (standardSeries hπ) (fun _ => 1)

private theorem standardFormalGroupPowerSeries_subst_hasLinearTerm
    {τ : Type w} [Fintype τ]
    {G₀ G₁ : MvPowerSeries τ F.valuationSubring}
    {M₀ M₁ : τ → F.valuationSubring}
    (hG₀ : HasLinearTerm G₀ M₀)
    (hG₁ : HasLinearTerm G₁ M₁) :
    HasLinearTerm
      (MvPowerSeries.subst ![G₀, G₁]
        (standardFormalGroupPowerSeries hπ))
      (fun j => M₀ j + M₁ j) := by
  have h :=
    (standardFormalGroupPowerSeries_hasLinearTerm hπ).subst
      (G := ![G₀, G₁]) (M := ![M₀, M₁])
      (by
        intro i
        fin_cases i
        · exact hG₀
        · exact hG₁)
  simpa [Fin.sum_univ_two] using h

private theorem standardFormalGroupPowerSeries_subst_intertwines
    {τ : Type w} [Fintype τ]
    {G₀ G₁ : MvPowerSeries τ F.valuationSubring}
    {M₀ M₁ : τ → F.valuationSubring}
    (hG₀ : HasLinearTerm G₀ M₀)
    (hG₁ : HasLinearTerm G₁ M₁)
    (hI₀ : Intertwines (standardSeries hπ)
      (standardSeries hπ) G₀)
    (hI₁ : Intertwines (standardSeries hπ)
      (standardSeries hπ) G₁) :
    Intertwines (standardSeries hπ) (standardSeries hπ)
      (MvPowerSeries.subst ![G₀, G₁]
        (standardFormalGroupPowerSeries hπ)) := by
  apply
    (standardFormalGroupPowerSeries_intertwines hπ).subst
      (standardFormalGroupPowerSeries_hasLinearTerm hπ).hasSubst
      (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun i => by
          fin_cases i
          · exact hG₀.constantCoeff_eq_zero
          · exact hG₁.constantCoeff_eq_zero))
  intro i
  fin_cases i
  · exact hI₀
  · exact hI₁

/-- The left identity law, proved by uniqueness of the linear-term-one
intertwiner. -/
theorem standardFormalGroupPowerSeries_subst_X_zero :
    MvPowerSeries.subst
        ![(MvPowerSeries.X () :
            PowerSeries F.valuationSubring), 0]
        (standardFormalGroupPowerSeries hπ) =
      (MvPowerSeries.X () :
        PowerSeries F.valuationSubring) := by
  have hX :
      HasLinearTerm
        (MvPowerSeries.X () :
          PowerSeries F.valuationSubring)
        (fun _ : Unit => 1) := by
    simpa using
      (hasLinearTerm_X (R := F.valuationSubring) ())
  have hzero :
      HasLinearTerm
        (0 : PowerSeries F.valuationSubring)
        (fun _ : Unit => 0) :=
    hasLinearTerm_zero
  have hleft :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ hX hzero
  have hleft' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![(MvPowerSeries.X () :
              PowerSeries F.valuationSubring), 0]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Unit => 1) := by
    simpa using hleft
  have hIleft :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ hX hzero
        (intertwines_X (standardSeries hπ) ())
        (intertwines_zero
          (standardSeries hπ) (standardSeries hπ))
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries hπ) (standardSeries hπ)
      (fun _ : Unit => 1)
      hleft' hIleft hX
      (intertwines_X (standardSeries hπ) ())

/-- The right identity law, proved by uniqueness. -/
theorem standardFormalGroupPowerSeries_subst_zero_X :
    MvPowerSeries.subst
        ![0, (MvPowerSeries.X () :
            PowerSeries F.valuationSubring)]
        (standardFormalGroupPowerSeries hπ) =
      (MvPowerSeries.X () :
        PowerSeries F.valuationSubring) := by
  have hX :
      HasLinearTerm
        (MvPowerSeries.X () :
          PowerSeries F.valuationSubring)
        (fun _ : Unit => 1) := by
    simpa using
      (hasLinearTerm_X (R := F.valuationSubring) ())
  have hzero :
      HasLinearTerm
        (0 : PowerSeries F.valuationSubring)
        (fun _ : Unit => 0) :=
    hasLinearTerm_zero
  have hright :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ hzero hX
  have hright' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![0, (MvPowerSeries.X () :
              PowerSeries F.valuationSubring)]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Unit => 1) := by
    simpa using hright
  have hIright :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ hzero hX
        (intertwines_zero
          (standardSeries hπ) (standardSeries hπ))
        (intertwines_X (standardSeries hπ) ())
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries hπ) (standardSeries hπ)
      (fun _ : Unit => 1)
      hright' hIright hX
      (intertwines_X (standardSeries hπ) ())

/-- Associativity of the standard formal-group series, proved by comparing
the two three-variable intertwiners with linear term `X + Y + Z`. -/
theorem standardFormalGroupPowerSeries_assoc :
    MvPowerSeries.subst
        ![
          MvPowerSeries.subst
            ![
              (MvPowerSeries.X 0 :
                MvPowerSeries (Fin 3) F.valuationSubring),
              MvPowerSeries.X 1]
            (standardFormalGroupPowerSeries hπ),
          MvPowerSeries.X 2]
        (standardFormalGroupPowerSeries hπ) =
      MvPowerSeries.subst
        ![
          (MvPowerSeries.X 0 :
            MvPowerSeries (Fin 3) F.valuationSubring),
          MvPowerSeries.subst
            ![MvPowerSeries.X 1, MvPowerSeries.X 2]
            (standardFormalGroupPowerSeries hπ)]
        (standardFormalGroupPowerSeries hπ) := by
  let B : Fin 3 → Fin 3 → F.valuationSubring :=
    fun i j =>
      @ite F.valuationSubring (j = i)
        (Classical.propDecidable (j = i)) 1 0
  have hX (i : Fin 3) :
      HasLinearTerm
        (MvPowerSeries.X i :
          MvPowerSeries (Fin 3) F.valuationSubring)
        (B i) := by
    simpa [B] using
      (hasLinearTerm_X (R := F.valuationSubring) i)
  have hIX (i : Fin 3) :
      Intertwines (standardSeries hπ) (standardSeries hπ)
        (MvPowerSeries.X i :
          MvPowerSeries (Fin 3) F.valuationSubring) :=
    intertwines_X (standardSeries hπ) i
  have hF₀₁ :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 0 :
              MvPowerSeries (Fin 3) F.valuationSubring),
            MvPowerSeries.X 1]
          (standardFormalGroupPowerSeries hπ))
        (fun j => B 0 j + B 1 j) :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ (hX 0) (hX 1)
  have hIF₀₁ :
      Intertwines (standardSeries hπ) (standardSeries hπ)
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 0 :
              MvPowerSeries (Fin 3) F.valuationSubring),
            MvPowerSeries.X 1]
          (standardFormalGroupPowerSeries hπ)) :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ (hX 0) (hX 1) (hIX 0) (hIX 1)
  have hF₁₂ :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 1 :
              MvPowerSeries (Fin 3) F.valuationSubring),
            MvPowerSeries.X 2]
          (standardFormalGroupPowerSeries hπ))
        (fun j => B 1 j + B 2 j) :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ (hX 1) (hX 2)
  have hIF₁₂ :
      Intertwines (standardSeries hπ) (standardSeries hπ)
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 1 :
              MvPowerSeries (Fin 3) F.valuationSubring),
            MvPowerSeries.X 2]
          (standardFormalGroupPowerSeries hπ)) :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ (hX 1) (hX 2) (hIX 1) (hIX 2)
  have hleft :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ hF₀₁ (hX 2)
  have hright :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ (hX 0) hF₁₂
  have hleft' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            MvPowerSeries.subst
              ![
                (MvPowerSeries.X 0 :
                  MvPowerSeries (Fin 3)
                    F.valuationSubring),
                MvPowerSeries.X 1]
              (standardFormalGroupPowerSeries hπ),
            MvPowerSeries.X 2]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Fin 3 => 1) := by
    convert hleft using 1
    funext j
    fin_cases j <;> simp [B]
  have hright' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 0 :
              MvPowerSeries (Fin 3) F.valuationSubring),
            MvPowerSeries.subst
              ![MvPowerSeries.X 1, MvPowerSeries.X 2]
              (standardFormalGroupPowerSeries hπ)]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Fin 3 => 1) := by
    convert hright using 1
    funext j
    fin_cases j <;> simp [B]
  have hIleft :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ hF₀₁ (hX 2) hIF₀₁ (hIX 2)
  have hIright :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ (hX 0) hF₁₂ (hIX 0) hIF₁₂
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries hπ) (standardSeries hπ)
      (fun _ : Fin 3 => 1)
      hleft' hIleft hright' hIright

/-- Commutativity of the standard formal-group series, proved by
uniqueness. -/
theorem standardFormalGroupPowerSeries_comm :
    standardFormalGroupPowerSeries hπ =
      MvPowerSeries.subst
        ![
          (MvPowerSeries.X 1 :
            MvPowerSeries (Fin 2) F.valuationSubring),
          MvPowerSeries.X 0]
        (standardFormalGroupPowerSeries hπ) := by
  let B : Fin 2 → Fin 2 → F.valuationSubring :=
    fun i j =>
      @ite F.valuationSubring (j = i)
        (Classical.propDecidable (j = i)) 1 0
  have hX (i : Fin 2) :
      HasLinearTerm
        (MvPowerSeries.X i :
          MvPowerSeries (Fin 2) F.valuationSubring)
        (B i) := by
    simpa [B] using
      (hasLinearTerm_X (R := F.valuationSubring) i)
  have hswap :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ (hX 1) (hX 0)
  have hswap' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 1 :
              MvPowerSeries (Fin 2) F.valuationSubring),
            MvPowerSeries.X 0]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Fin 2 => 1) := by
    convert hswap using 1
    funext j
    fin_cases j <;> simp [B]
  have hIswap :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ (hX 1) (hX 0)
        (intertwines_X (standardSeries hπ) 1)
        (intertwines_X (standardSeries hπ) 0)
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries hπ) (standardSeries hπ)
      (fun _ : Fin 2 => 1)
      (standardFormalGroupPowerSeries_hasLinearTerm hπ)
      (standardFormalGroupPowerSeries_intertwines hπ)
      hswap' hIswap

/-- The formal group law attached to the standard Lubin--Tate series. -/
noncomputable def standardFormalGroup :
    FormalGroup F.valuationSubring where
  toPowerSeries := standardFormalGroupPowerSeries hπ
  zero_constantCoeff :=
    (standardFormalGroupPowerSeries_hasLinearTerm
      hπ).constantCoeff_eq_zero
  lin_coeff_X :=
    (standardFormalGroupPowerSeries_hasLinearTerm
      hπ).coeff_single 0
  lin_coeff_Y :=
    (standardFormalGroupPowerSeries_hasLinearTerm
      hπ).coeff_single 1
  assoc := standardFormalGroupPowerSeries_assoc hπ

/-- The standard Lubin--Tate formal group is commutative. -/
noncomputable instance standardFormalGroup_isComm :
    (standardFormalGroup hπ).IsComm where
  comm := standardFormalGroupPowerSeries_comm hπ

end StandardFormalGroup

section StandardEndomorphisms

variable (hπ :
  F.toCompleteDVF.valuation.IsUniformizer (π : K))

 abbrev standardSeries' :
    LubinTateSeries F π :=
  standardLubinTateSeries hπ

/-- The one-variable standard Lubin--Tate endomorphism with linear
coefficient `a`. -/
noncomputable def standardLubinTateEndomorphism
    (a : F.valuationSubring) :
    PowerSeries F.valuationSubring :=
  recursiveIntertwiner hπ (standardSeries' hπ)
    (standardSeries' hπ) (fun _ : Unit => a)

/-- The endomorphism `[a]` has linear coefficient `a`. -/
theorem standardLubinTateEndomorphism_hasLinearTerm
    (a : F.valuationSubring) :
    HasLinearTerm (standardLubinTateEndomorphism hπ a)
      (fun _ : Unit => a) :=
  recursiveIntertwiner_hasLinearTerm hπ
    (standardSeries' hπ) (standardSeries' hπ)
    (fun _ : Unit => a)

/-- The endomorphism `[a]` commutes with the standard Lubin--Tate
series. -/
theorem standardLubinTateEndomorphism_intertwines
    (a : F.valuationSubring) :
    Intertwines (standardSeries' hπ) (standardSeries' hπ)
      (standardLubinTateEndomorphism hπ a) :=
  recursiveIntertwiner_intertwines hπ
    (standardSeries' hπ) (standardSeries' hπ)
    (fun _ : Unit => a)

/-- `[a]` is the unique one-variable intertwiner with linear coefficient
`a`. -/
theorem existsUnique_standardLubinTateEndomorphism
    (a : F.valuationSubring) :
    ∃! f : PowerSeries F.valuationSubring,
      HasLinearTerm f (fun _ : Unit => a) ∧
        Intertwines (standardSeries' hπ) (standardSeries' hπ) f :=
  existsUnique_intertwiner hπ
    (standardSeries' hπ) (standardSeries' hπ)
    (fun _ : Unit => a)

/-- The coefficient of `X` in `[a]` is `a`. -/
@[simp]
theorem standardLubinTateEndomorphism_coeff_one
    (a : F.valuationSubring) :
    PowerSeries.coeff 1
      (standardLubinTateEndomorphism hπ a) = a := by
  exact
    (standardLubinTateEndomorphism_hasLinearTerm
      hπ a).coeff_single ()

/-- The scalar `1` acts by the identity series. -/
theorem standardLubinTateEndomorphism_one :
    standardLubinTateEndomorphism hπ 1 =
      PowerSeries.X := by
  have hX :
      HasLinearTerm
        (PowerSeries.X :
          PowerSeries F.valuationSubring)
        (fun _ : Unit => 1) := by
    simpa [PowerSeries.X] using
      (hasLinearTerm_X (R := F.valuationSubring) ())
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries' hπ) (standardSeries' hπ)
      (fun _ : Unit => 1)
      (standardLubinTateEndomorphism_hasLinearTerm hπ 1)
      (standardLubinTateEndomorphism_intertwines hπ 1)
      hX (intertwines_X (standardSeries' hπ) ())

/-- The scalar `0` acts by the zero series. -/
theorem standardLubinTateEndomorphism_zero :
    standardLubinTateEndomorphism hπ 0 = 0 := by
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries' hπ) (standardSeries' hπ)
      (fun _ : Unit => 0)
      (standardLubinTateEndomorphism_hasLinearTerm hπ 0)
      (standardLubinTateEndomorphism_intertwines hπ 0)
      hasLinearTerm_zero
      (intertwines_zero
        (standardSeries' hπ) (standardSeries' hπ))

/-- Addition of scalars is addition in the standard formal group. -/
theorem standardLubinTateEndomorphism_add
    (a b : F.valuationSubring) :
    standardLubinTateEndomorphism hπ (a + b) =
      MvPowerSeries.subst
        ![
          standardLubinTateEndomorphism hπ a,
          standardLubinTateEndomorphism hπ b]
        (standardFormalGroupPowerSeries hπ) := by
  have hright :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ
      (standardLubinTateEndomorphism_hasLinearTerm hπ a)
      (standardLubinTateEndomorphism_hasLinearTerm hπ b)
  have hright' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            standardLubinTateEndomorphism hπ a,
            standardLubinTateEndomorphism hπ b]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Unit => a + b) := by
    simpa using hright
  have hIright :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ
      (standardLubinTateEndomorphism_hasLinearTerm hπ a)
      (standardLubinTateEndomorphism_hasLinearTerm hπ b)
      (standardLubinTateEndomorphism_intertwines hπ a)
      (standardLubinTateEndomorphism_intertwines hπ b)
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries' hπ) (standardSeries' hπ)
      (fun _ : Unit => a + b)
      (standardLubinTateEndomorphism_hasLinearTerm hπ (a + b))
      (standardLubinTateEndomorphism_intertwines hπ (a + b))
      hright' hIright

/-- Multiplication of scalars is composition of endomorphisms:
`[ab](X) = [a]([b](X))`. -/
theorem standardLubinTateEndomorphism_mul
    (a b : F.valuationSubring) :
    standardLubinTateEndomorphism hπ (a * b) =
      PowerSeries.subst
        (standardLubinTateEndomorphism hπ b)
        (standardLubinTateEndomorphism hπ a) := by
  have hcomp :=
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).subst
      (G := fun _ : Unit =>
        standardLubinTateEndomorphism hπ b)
      (M := fun _ : Unit => fun _ : Unit => b)
      (fun _ =>
        standardLubinTateEndomorphism_hasLinearTerm hπ b)
  have hcomp' :
      HasLinearTerm
        (PowerSeries.subst
          (standardLubinTateEndomorphism hπ b)
          (standardLubinTateEndomorphism hπ a))
        (fun _ : Unit => a * b) := by
    simpa [PowerSeries.subst_def] using hcomp
  have hIcomp :=
    (standardLubinTateEndomorphism_intertwines
      hπ a).powerSeries_subst
        (standardLubinTateEndomorphism_hasLinearTerm
          hπ a).hasSubst
        (standardLubinTateEndomorphism_intertwines hπ b)
        (standardLubinTateEndomorphism_hasLinearTerm
          hπ b).hasSubst
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries' hπ) (standardSeries' hπ)
      (fun _ : Unit => a * b)
      (standardLubinTateEndomorphism_hasLinearTerm hπ (a * b))
      (standardLubinTateEndomorphism_intertwines hπ (a * b))
      hcomp' hIcomp

/-- The series `[a](X_i)` in a chosen variable. -/
noncomputable def standardLubinTateEndomorphismInVariable
    {σ : Type w} (a : F.valuationSubring) (i : σ) :
    MvPowerSeries σ F.valuationSubring :=
  PowerSeries.subst (MvPowerSeries.X i)
    (standardLubinTateEndomorphism hπ a)

/-- The linear term of `[a](X_i)` is `a X_i`. -/
theorem standardLubinTateEndomorphismInVariable_hasLinearTerm
    {σ : Type w} [Fintype σ]
    (a : F.valuationSubring) (i : σ) :
    HasLinearTerm
      (standardLubinTateEndomorphismInVariable hπ a i)
      (fun j => if j = i then a else 0) := by
  have h :=
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).subst
      (G := fun _ : Unit =>
        (MvPowerSeries.X i :
          MvPowerSeries σ F.valuationSubring))
      (M := fun _ : Unit =>
        fun j : σ => if j = i then 1 else 0)
      (fun _ =>
        hasLinearTerm_X (R := F.valuationSubring) i)
  simpa [standardLubinTateEndomorphismInVariable,
    PowerSeries.subst_def] using h

/-- The reindexed series `[a](X_i)` remains an intertwiner. -/
theorem standardLubinTateEndomorphismInVariable_intertwines
    {σ : Type w} [Fintype σ]
    (a : F.valuationSubring) (i : σ) :
    Intertwines (standardSeries' hπ) (standardSeries' hπ)
      (standardLubinTateEndomorphismInVariable hπ a i) := by
  simpa [standardLubinTateEndomorphismInVariable,
    PowerSeries.subst_def] using
    (standardLubinTateEndomorphism_intertwines
      hπ a).reindex
        (standardLubinTateEndomorphism_hasLinearTerm
          hπ a).hasSubst
        (fun _ : Unit => i)

/-- The full scalar endomorphism identity
`[a](F(X,Y)) = F([a](X),[a](Y))`. -/
theorem standardLubinTateEndomorphism_map_formalGroup
    (a : F.valuationSubring) :
    PowerSeries.subst
        (standardFormalGroupPowerSeries hπ)
        (standardLubinTateEndomorphism hπ a) =
      MvPowerSeries.subst
        ![
          standardLubinTateEndomorphismInVariable hπ a
            (0 : Fin 2),
          standardLubinTateEndomorphismInVariable hπ a
            (1 : Fin 2)]
        (standardFormalGroupPowerSeries hπ) := by
  have hleft :=
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).subst
      (G := fun _ : Unit =>
        standardFormalGroupPowerSeries hπ)
      (M := fun _ : Unit =>
        fun _ : Fin 2 => 1)
      (fun _ =>
        standardFormalGroupPowerSeries_hasLinearTerm hπ)
  have hleft' :
      HasLinearTerm
        (PowerSeries.subst
          (standardFormalGroupPowerSeries hπ)
          (standardLubinTateEndomorphism hπ a))
        (fun _ : Fin 2 => a) := by
    simpa [PowerSeries.subst_def] using hleft
  have hIleft :=
    (standardLubinTateEndomorphism_intertwines
      hπ a).powerSeries_subst
        (standardLubinTateEndomorphism_hasLinearTerm
          hπ a).hasSubst
        (standardFormalGroupPowerSeries_intertwines hπ)
        (standardFormalGroupPowerSeries_hasLinearTerm
          hπ).hasSubst
  have hright :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ
      (standardLubinTateEndomorphismInVariable_hasLinearTerm
        hπ a (0 : Fin 2))
      (standardLubinTateEndomorphismInVariable_hasLinearTerm
        hπ a (1 : Fin 2))
  have hright' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            standardLubinTateEndomorphismInVariable hπ a
              (0 : Fin 2),
            standardLubinTateEndomorphismInVariable hπ a
              (1 : Fin 2)]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Fin 2 => a) := by
    convert hright using 1
    funext j
    fin_cases j <;> simp
  have hIright :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ
      (standardLubinTateEndomorphismInVariable_hasLinearTerm
        hπ a (0 : Fin 2))
      (standardLubinTateEndomorphismInVariable_hasLinearTerm
        hπ a (1 : Fin 2))
      (standardLubinTateEndomorphismInVariable_intertwines
        hπ a (0 : Fin 2))
      (standardLubinTateEndomorphismInVariable_intertwines
        hπ a (1 : Fin 2))
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries' hπ) (standardSeries' hπ)
      (fun _ : Fin 2 => a)
      hleft' hIleft hright' hIright

end StandardEndomorphisms

end SameUniformizer
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.All
section
















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/













set_option autoImplicit false

/-!
# Lubin--Tate formal modules

Public aggregate for the formal-series constructions used by Lubin--Tate
theory: composition, linear terms, intertwiners, coefficient equations,
reduction, the standard Lubin--Tate series, and the coefficientwise recursive
existence-and-uniqueness construction, including the resulting standard
commutative formal group and its coefficient-ring endomorphisms.
-/

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.CompletedEvaluation
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Analytic evaluation in standard Lubin--Tate level fields

The scalar endomorphisms of a Lubin--Tate formal module are genuine infinite
power series.  This file evaluates them in the complete valuation ring of a
standard finite level.

The coefficient map is the canonical map of valuation rings attached to the
valued extension.  The target carries its maximal-ideal adic topology.  The
chosen primitive division point is a uniformizer, hence is topologically
nilpotent and is therefore a valid evaluation point.
-/

noncomputable section

open Filter
open scoped PowerSeries
open scoped PowerSeries.WithPiTopology

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open SameUniformizer

variable {K : Type u} [Field K]

 noncomputable local instance (priority := 50)
    standardLubinTateLevelCoefficientUniformSpace
    (F : LocalField.{u, v} K) :
    UniformSpace F.valuationSubring :=
  ⊥

 noncomputable local instance
    standardLubinTateLevelTargetWithIdeal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    WithIdeal
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring where
  i := (standardLubinTateLevelCompleteDVF hπ n).maximalIdeal

 noncomputable local instance
    standardLubinTateLevelTargetCompleteSpace
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    CompleteSpace
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

 noncomputable local instance
    standardLubinTateLevelTargetT2Space
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    T2Space
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring := by
  let target := standardLubinTateLevelCompleteDVF hπ n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

/-- The canonical coefficient map from the base valuation ring to the
valuation ring of a standard Lubin--Tate level. -/
noncomputable def standardLubinTateLevelCoefficientHom
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    F.valuationSubring →+*
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  integerMap F.toCompleteDVF.toDVF
    (standardLubinTateLevelCompleteDVF hπ n).toDVF

/-- The level coefficient map is the ambient field algebra map after
coercion from the two valuation rings. -/
@[simp]
theorem standardLubinTateLevelCoefficientHom_apply
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubring) :
    (standardLubinTateLevelCoefficientHom hπ n a).1 =
        algebraMap K (standardLubinTateLevelField hπ n) (a : K) := by
  exact integerMap_apply F.toCompleteDVF.toDVF
    (standardLubinTateLevelCompleteDVF hπ n).toDVF a

/-- The primitive point is topologically nilpotent for the maximal-ideal
adic topology of the level valuation ring. -/
theorem standardLubinTatePrimitivePointInteger_hasEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    PowerSeries.HasEval
      (standardLubinTatePrimitivePointInteger hπ n) := by
  apply WithIdeal.isTopologicallyNilpotent_of_mem
  exact
    (standardLubinTateLevelCompleteDVF hπ n).uniformizer_mem_maximalIdeal
      (standardLubinTatePrimitivePoint_isUniformizer hπ n)

/-- Analytic evaluation of power series at a topologically nilpotent
integer of a standard Lubin--Tate level. -/
noncomputable def standardLubinTateLevelPowerSeriesEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    F.valuationSubring⟦X⟧ →+*
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  PowerSeries.eval₂Hom
    (φ := standardLubinTateLevelCoefficientHom hπ n)
    continuous_of_discreteTopology hx

/-- Evaluation sends the power-series variable to the chosen point. -/
@[simp]
theorem standardLubinTateLevelPowerSeriesEval_X
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    standardLubinTateLevelPowerSeriesEval hπ n x hx PowerSeries.X = x := by
  rw [standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

/-- Evaluation sends a constant power series through the canonical
coefficient map. -/
@[simp]
theorem standardLubinTateLevelPowerSeriesEval_C
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a : F.valuationSubring) :
    standardLubinTateLevelPowerSeriesEval hπ n x hx
        (PowerSeries.C a) =
      standardLubinTateLevelCoefficientHom hπ n a := by
  rw [standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

/-- On polynomial power series, analytic evaluation agrees with ordinary
polynomial evaluation. -/
@[simp]
theorem standardLubinTateLevelPowerSeriesEval_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (P : Polynomial F.valuationSubring) :
    standardLubinTateLevelPowerSeriesEval hπ n x hx
        (P : PowerSeries F.valuationSubring) =
      Polynomial.eval₂
        (standardLubinTateLevelCoefficientHom hπ n) x P := by
  rw [standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_coe]

/-- Evaluation at a topologically nilpotent level integer is continuous. -/
theorem standardLubinTateLevelPowerSeriesEval_continuous
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    Continuous
      (standardLubinTateLevelPowerSeriesEval hπ n x hx) := by
  rw [standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom]
  exact PowerSeries.continuous_eval₂
    (φ := standardLubinTateLevelCoefficientHom hπ n)
    continuous_of_discreteTopology hx

/-- Evaluating a series with zero constant coefficient produces another
topologically nilpotent level integer. -/
theorem standardLubinTateLevelPowerSeriesEval_hasEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (f : PowerSeries F.valuationSubring)
    (hf : PowerSeries.HasSubst f) :
    PowerSeries.HasEval
      (standardLubinTateLevelPowerSeriesEval hπ n x hx f) := by
  exact hf.hasEval.map
    (standardLubinTateLevelPowerSeriesEval_continuous hπ n x hx)

/-- Analytic evaluation commutes with one-variable formal substitution. -/
theorem standardLubinTateLevelPowerSeriesEval_subst
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a f : PowerSeries F.valuationSubring)
    (ha : PowerSeries.HasSubst a)
    (haEval : PowerSeries.HasEval
      (standardLubinTateLevelPowerSeriesEval hπ n x hx a)) :
    standardLubinTateLevelPowerSeriesEval hπ n x hx
        (PowerSeries.subst a f) =
      standardLubinTateLevelPowerSeriesEval hπ n
        (standardLubinTateLevelPowerSeriesEval hπ n x hx a)
        haEval f := by
  let R := F.valuationSubring
  let S :=
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
  simp only [standardLubinTateLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom]
  change PowerSeries.eval₂ (algebraMap R S) x
      (PowerSeries.subst a f) =
    PowerSeries.eval₂ (algebraMap R S)
      (PowerSeries.eval₂ (algebraMap R S) x a) f
  simpa only [PowerSeries.eval₂, PowerSeries.subst,
    Function.const_apply] using
      (MvPowerSeries.eval₂_subst
        (R := R) (S := R) (T := S)
        (a := fun _ : Unit ↦ a) ha.const
        (PowerSeries.hasEval hx) f)

/-- The canonical evaluation homomorphism at the primitive point. -/
noncomputable def standardLubinTatePrimitivePointEvaluation
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    F.valuationSubring⟦X⟧ →+*
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  standardLubinTateLevelPowerSeriesEval hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n)

/-- The value of the standard scalar endomorphism `[a]` at an arbitrary
topologically nilpotent integer of a finite level. -/
noncomputable def standardLubinTateEndomorphismEvalAt
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a : F.valuationSubring) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  standardLubinTateLevelPowerSeriesEval hπ n x hx
    (standardLubinTateEndomorphism hπ a)

/-- Every evaluated scalar endomorphism remains topologically nilpotent. -/
theorem standardLubinTateEndomorphismEvalAt_hasEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a : F.valuationSubring) :
    PowerSeries.HasEval
      (standardLubinTateEndomorphismEvalAt hπ n x hx a) := by
  exact standardLubinTateLevelPowerSeriesEval_hasEval hπ n x hx
    (standardLubinTateEndomorphism hπ a)
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).hasSubst

/-- The value `[a](lambda_(n+1))` at the chosen primitive division point. -/
noncomputable def standardLubinTateEndomorphismValue
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubring) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  standardLubinTateEndomorphismEvalAt hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n) a

/-- Every scalar value at the primitive point is again topologically
nilpotent. -/
theorem standardLubinTateEndomorphismValue_hasEval
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a : F.valuationSubring) :
    PowerSeries.HasEval
      (standardLubinTateEndomorphismValue hπ n a) :=
  standardLubinTateEndomorphismEvalAt_hasEval hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n) a

/-- The value of `[1]` is the evaluation point. -/
@[simp]
theorem standardLubinTateEndomorphismEvalAt_one
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    standardLubinTateEndomorphismEvalAt hπ n x hx 1 = x := by
  rw [standardLubinTateEndomorphismEvalAt,
    standardLubinTateEndomorphism_one,
    standardLubinTateLevelPowerSeriesEval_X]

/-- The value of `[0]` is zero. -/
@[simp]
theorem standardLubinTateEndomorphismEvalAt_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    standardLubinTateEndomorphismEvalAt hπ n x hx 0 = 0 := by
  rw [standardLubinTateEndomorphismEvalAt,
    standardLubinTateEndomorphism_zero, map_zero]

/-- Multiplication of scalars becomes composition after analytic
evaluation. -/
theorem standardLubinTateEndomorphismEvalAt_mul
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ)
    (x : (standardLubinTateLevelCompleteDVF hπ n).valuationSubring)
    (hx : PowerSeries.HasEval x) (a b : F.valuationSubring) :
    standardLubinTateEndomorphismEvalAt hπ n x hx (a * b) =
      standardLubinTateEndomorphismEvalAt hπ n
        (standardLubinTateEndomorphismEvalAt hπ n x hx b)
        (standardLubinTateEndomorphismEvalAt_hasEval hπ n x hx b) a := by
  rw [standardLubinTateEndomorphismEvalAt,
    standardLubinTateEndomorphism_mul]
  exact standardLubinTateLevelPowerSeriesEval_subst hπ n x hx
    (standardLubinTateEndomorphism hπ b)
    (standardLubinTateEndomorphism hπ a)
    (standardLubinTateEndomorphism_hasLinearTerm hπ b).hasSubst
    (standardLubinTateEndomorphismEvalAt_hasEval hπ n x hx b)

/-- At the primitive point, multiplication of scalars is analytic
composition of their values. -/
theorem standardLubinTateEndomorphismValue_mul
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) (a b : F.valuationSubring) :
    standardLubinTateEndomorphismValue hπ n (a * b) =
      standardLubinTateEndomorphismEvalAt hπ n
        (standardLubinTateEndomorphismValue hπ n b)
        (standardLubinTateEndomorphismValue_hasEval hπ n b) a :=
  standardLubinTateEndomorphismEvalAt_mul hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n) a b

/-- The primitive-point value of `[1]` is the primitive point itself. -/
@[simp]
theorem standardLubinTateEndomorphismValue_one
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTateEndomorphismValue hπ n 1 =
      standardLubinTatePrimitivePointInteger hπ n :=
  standardLubinTateEndomorphismEvalAt_one hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n)

/-- The primitive-point value of `[0]` is zero. -/
@[simp]
theorem standardLubinTateEndomorphismValue_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTateEndomorphismValue hπ n 0 = 0 :=
  standardLubinTateEndomorphismEvalAt_zero hπ n
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePrimitivePointInteger_hasEval hπ n)

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.CompletedIterates
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Valuations of standard Lubin--Tate iterates at a primitive point

At primitive level `n + 1`, the `i`-fold standard Lubin--Tate iterate has
normalized additive valuation `q ^ i` for `i ≤ n`.  The proof uses the
two-term formula

`f(y) = y ^ q + π y`.

The first summand has valuation `q ^ (i + 1)`.  The second has strictly
larger valuation because the image of the base uniformizer has valuation
equal to the totally ramified level degree `(q - 1) q ^ n`.
-/

noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The `i`-fold standard polynomial iterate, evaluated at the primitive
point in the complete level valuation ring. -/
noncomputable def standardLubinTatePrimitivePointIterateInteger
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n i : ℕ) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring :=
  Polynomial.eval₂
    (standardLubinTateLevelCoefficientHom hπ n)
    (standardLubinTatePrimitivePointInteger hπ n)
    (standardLubinTatePolynomialIterate F π i)

/-- The zeroth iterate is the primitive point itself. -/
@[simp]
theorem standardLubinTatePrimitivePointIterateInteger_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTatePrimitivePointIterateInteger hπ n 0 =
      standardLubinTatePrimitivePointInteger hπ n := by
  simp [standardLubinTatePrimitivePointIterateInteger]

/-- One more iterate is evaluation of `y ↦ y ^ q + π y`. -/
theorem standardLubinTatePrimitivePointIterateInteger_succ
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n i : ℕ) :
    standardLubinTatePrimitivePointIterateInteger hπ n (i + 1) =
      standardLubinTatePrimitivePointIterateInteger hπ n i ^
          Nat.card F.residueField +
        standardLubinTateLevelCoefficientHom hπ n π *
          standardLubinTatePrimitivePointIterateInteger hπ n i := by
  rw [standardLubinTatePrimitivePointIterateInteger,
    standardLubinTatePolynomialIterate_succ,
    Polynomial.eval₂_comp,
    standardLubinTatePolynomial_formula,
    Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_mul,
    Polynomial.eval₂_C]
  simp only [Polynomial.eval₂_X, standardLubinTatePrimitivePointIterateInteger]

/-- Before the annihilating level, the evaluated iterates have exact
normalized additive valuations `1, q, ..., q ^ n`. -/
theorem standardLubinTatePrimitivePointIterateInteger_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n i : ℕ) (hi : i ≤ n) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
        (standardLubinTatePrimitivePointIterateInteger hπ n i) =
      (Nat.card F.residueField ^ i : ℕ) := by
  induction i with
  | zero =>
      simpa using
        standardLubinTatePrimitivePointInteger_addVal hπ n
  | succ i ih =>
      let target := standardLubinTateLevelCompleteDVF hπ n
      let q := Nat.card F.residueField
      let d := (q - 1) * q ^ n
      let y := standardLubinTatePrimitivePointIterateInteger hπ n i
      have hi' : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
      have hiy :
          IsDiscreteValuationRing.addVal target.valuationSubring y =
            (q ^ i : ℕ) := by
        exact ih hi'
      have hπval :
          IsDiscreteValuationRing.addVal target.valuationSubring
              (standardLubinTateLevelCoefficientHom hπ n π) =
            (d : ℕ) := by
        simpa [target, q, d, standardLubinTateLevelCoefficientHom] using
          standardLubinTateBaseUniformizerInteger_map_addVal hπ n
      have hpow :
          IsDiscreteValuationRing.addVal target.valuationSubring
              (y ^ q) =
            (q ^ (i + 1) : ℕ) := by
        rw [IsDiscreteValuationRing.addVal_pow, hiy]
        simp [nsmul_eq_mul, pow_succ, Nat.mul_comm]
      have hmul :
          IsDiscreteValuationRing.addVal target.valuationSubring
              (standardLubinTateLevelCoefficientHom hπ n π * y) =
            (d + q ^ i : ℕ) := by
        rw [IsDiscreteValuationRing.addVal_mul, hπval, hiy]
        rfl
      have hqone : 1 < q := by
        exact Finite.one_lt_card
      have hqpos : 0 < q := Nat.zero_lt_one.trans hqone
      have hpowle : q ^ (i + 1) ≤ q ^ n :=
        Nat.pow_le_pow_right hqpos hi
      have hqsub : 1 ≤ q - 1 := by
        omega
      have hdegreele : q ^ n ≤ d := by
        calc
          q ^ n = 1 * q ^ n := by simp
          _ ≤ (q - 1) * q ^ n :=
            Nat.mul_le_mul_right (q ^ n) hqsub
      have htailpos : 0 < q ^ i := Nat.pow_pos hqpos
      have hnatlt : q ^ (i + 1) < d + q ^ i :=
        hpowle.trans_lt
          (hdegreele.trans_lt (Nat.lt_add_of_pos_right htailpos))
      have henatlt :
          (q ^ (i + 1) : ℕ∞) < (d + q ^ i : ℕ) := by
        exact_mod_cast hnatlt
      have hdistinct :
          IsDiscreteValuationRing.addVal target.valuationSubring
                (y ^ q) ≠
            IsDiscreteValuationRing.addVal target.valuationSubring
              (standardLubinTateLevelCoefficientHom hπ n π * y) := by
        rw [hpow, hmul]
        exact ne_of_lt henatlt
      rw [standardLubinTatePrimitivePointIterateInteger_succ]
      rw [AddValuation.map_add_of_distinct_val
        (IsDiscreteValuationRing.addVal target.valuationSubring) hdistinct,
        hpow, hmul]
      rw [min_eq_left]
      exact henatlt.le

end LubinTate

end

end
