-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import DZ436.P0006
public import DZ436.P0014
public import DZ436.P0017
public import DZ436.P0015
public import DZ436.P0018
public import DZ436.P0009
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.Henselian.Factorization.CoefficientMinimum
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# the finite minimum coefficient

The coefficientwise proof of Hensel's lemma chooses, among the finitely many
coefficients of `f - g₀h₀` and `ag₀ + bh₀ - 1`, one coefficient of minimum
valuation and calls it `π`.  In a valuation ring this is the same algebraic
input as choosing one coefficient that divides all coefficients in the finite
set.
-/

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

/-- finite divisibility minimum in a valuation ring: every
nonempty finite set has an element that divides all elements of the set. -/
theorem henselFactorization_exists_mem_finset_dvd_all
    {R : Type*} [Monoid R] [PreValuationRing R] {s : Finset R}
    (hs : s.Nonempty) :
    ∃ π ∈ s, ∀ x ∈ s, π ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rcases hs with ⟨x, hx⟩
      simp at hx
  | @insert a s ha ih =>
      by_cases hs' : s.Nonempty
      · rcases ih hs' with ⟨π, hπs, hπall⟩
        rcases ValuationRing.dvd_total π a with hπa | haπ
        · refine ⟨π, Finset.mem_insert_of_mem hπs, ?_⟩
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxs
          · exact hπa
          · exact hπall x hxs
        · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxs
          · exact dvd_refl _
          · exact dvd_trans haπ (hπall x hxs)
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · exact dvd_refl _
        · exact False.elim (hs' ⟨x, hxs⟩)

/-- the finite set of coefficients of two polynomials from
which the construction chooses the minimum-value coefficient. -/
def henselFactorization_twoPolynomialCoeffFinset
    {R : Type*} [Semiring R] (P Q : R[X]) : Finset R := by
  classical
  exact P.support.image (fun n => P.coeff n) ∪
    Q.support.image (fun n => Q.coeff n)

/-- A coefficient supported in the left polynomial belongs to the two-polynomial
coefficient set. -/
theorem henselFactorization_mem_twoPolynomialCoeffFinset_left
    {R : Type*} [Semiring R] {P Q : R[X]} {n : ℕ}
    (hn : n ∈ P.support) :
    P.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q := by
  classical
  unfold henselFactorization_twoPolynomialCoeffFinset
  exact Finset.mem_union.mpr
    (Or.inl (Finset.mem_image.mpr ⟨n, hn, rfl⟩))

/-- A coefficient supported in the right polynomial belongs to the
two-polynomial coefficient set. -/
theorem henselFactorization_mem_twoPolynomialCoeffFinset_right
    {R : Type*} [Semiring R] {P Q : R[X]} {n : ℕ}
    (hn : n ∈ Q.support) :
    Q.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q := by
  classical
  unfold henselFactorization_twoPolynomialCoeffFinset
  exact Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨n, hn, rfl⟩))

/-- every element of the finite coefficient set is a
nonzero coefficient. -/
theorem henselFactorization_ne_zero_of_mem_twoPolynomialCoeffFinset
    {R : Type*} [Semiring R] {P Q : R[X]} {x : R}
    (hx : x ∈ henselFactorization_twoPolynomialCoeffFinset P Q) :
    x ≠ 0 := by
  classical
  unfold henselFactorization_twoPolynomialCoeffFinset at hx
  rw [Finset.mem_union] at hx
  rcases hx with hx | hx
  · rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    simpa [Polynomial.mem_support_iff] using hn
  · rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    simpa [Polynomial.mem_support_iff] using hn

/-- if the two-polynomial coefficient set is nonempty, one of
its coefficients divides every coefficient of both polynomials. -/
theorem henselFactorization_exists_coeff_dvd_all_two_polynomials
    {R : Type*} [CommRing R] [PreValuationRing R] {P Q : R[X]}
    (hs : (henselFactorization_twoPolynomialCoeffFinset P Q).Nonempty) :
    ∃ π ∈ henselFactorization_twoPolynomialCoeffFinset P Q,
      (∀ n : ℕ, π ∣ P.coeff n) ∧
        (∀ n : ℕ, π ∣ Q.coeff n) := by
  classical
  rcases henselFactorization_exists_mem_finset_dvd_all
      (R := R) (s := henselFactorization_twoPolynomialCoeffFinset P Q) hs with
    ⟨π, hπ, hπall⟩
  refine ⟨π, hπ, ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ P.support
    · exact hπall (P.coeff n)
        (henselFactorization_mem_twoPolynomialCoeffFinset_left
          (P := P) (Q := Q) hn)
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact dvd_zero π
  · intro n
    by_cases hn : n ∈ Q.support
    · exact hπall (Q.coeff n)
        (henselFactorization_mem_twoPolynomialCoeffFinset_right
          (P := P) (Q := Q) hn)
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact dvd_zero π

/-- if the two polynomials have coefficients in an ideal, the
chosen finite-minimum coefficient lies in the same ideal. -/
theorem henselFactorization_exists_coeff_mem_ideal_dvd_all_two_polynomials
    {R : Type*} [CommRing R] [PreValuationRing R] {I : Ideal R}
    {P Q : R[X]}
    (hP : ∀ n : ℕ, P.coeff n ∈ I)
    (hQ : ∀ n : ℕ, Q.coeff n ∈ I)
    (hs : (henselFactorization_twoPolynomialCoeffFinset P Q).Nonempty) :
    ∃ π ∈ I,
      π ∈ henselFactorization_twoPolynomialCoeffFinset P Q ∧
        (∀ n : ℕ, π ∣ P.coeff n) ∧
          (∀ n : ℕ, π ∣ Q.coeff n) := by
  classical
  rcases henselFactorization_exists_coeff_dvd_all_two_polynomials
      (R := R) (P := P) (Q := Q) hs with
    ⟨π, hπcoeff, hπP, hπQ⟩
  have hπI : π ∈ I := by
    unfold henselFactorization_twoPolynomialCoeffFinset at hπcoeff
    rw [Finset.mem_union] at hπcoeff
    rcases hπcoeff with hπleft | hπright
    · rcases Finset.mem_image.mp hπleft with ⟨n, _hn, hnπ⟩
      rw [← hnπ]
      exact hP n
    · rcases Finset.mem_image.mp hπright with ⟨n, _hn, hnπ⟩
      rw [← hnπ]
      exact hQ n
  exact ⟨π, hπI, hπcoeff, hπP, hπQ⟩

/-- nonempty finite-minimum branch with the ideal
membership retained: if both source polynomials have coefficients in `I`, the
chosen coefficient `π` lies in `I` and simultaneously factors both
polynomials. -/
theorem henselFactorization_exists_coeff_mem_ideal_minimum_factor_two_polynomials
    {R : Type*} [CommRing R] [PreValuationRing R] {I : Ideal R}
    {P Q : R[X]}
    (hP : ∀ n : ℕ, P.coeff n ∈ I)
    (hQ : ∀ n : ℕ, Q.coeff n ∈ I)
    (hs : (henselFactorization_twoPolynomialCoeffFinset P Q).Nonempty) :
    ∃ π ∈ I,
      π ∈ henselFactorization_twoPolynomialCoeffFinset P Q ∧
        (∃ P' : R[X], P = Polynomial.C π * P') ∧
          (∃ Q' : R[X], Q = Polynomial.C π * Q') := by
  classical
  rcases henselFactorization_exists_coeff_mem_ideal_dvd_all_two_polynomials
      (R := R) (I := I) (P := P) (Q := Q) hP hQ hs with
    ⟨π, hπI, hπcoeff, hπP, hπQ⟩
  refine ⟨π, hπI, hπcoeff, ?_, ?_⟩
  · exact henselFactorization_exists_factor_of_coeff_mem_span_singleton
      (a := π) (P := P) (by
        intro n
        rw [Ideal.mem_span_singleton]
        exact hπP n)
  · exact henselFactorization_exists_factor_of_coeff_mem_span_singleton
      (a := π) (P := Q) (by
        intro n
        rw [Ideal.mem_span_singleton]
        exact hπQ n)

/-- the first choice of `π` in the nonempty branch:
from the two initial source polynomials
`f - g0*h0` and `a*g0 + b*h0 - 1`, choose a coefficient `π` lying in the
maximal ideal that factors both source polynomials. -/
theorem henselFactorization_exists_pi_factor_initial_errors_of_nonempty
    {R : Type*} [CommRing R] [IsLocalRing R] [PreValuationRing R]
    {f g0 h0 a b : R[X]}
    (herr : ∀ n : ℕ, (f - g0 * h0).coeff n ∈
      IsLocalRing.maximalIdeal R)
    (hbezerr : ∀ n : ℕ, (a * g0 + b * h0 - 1).coeff n ∈
      IsLocalRing.maximalIdeal R)
    (hs :
      (henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1)).Nonempty) :
    ∃ π ∈ IsLocalRing.maximalIdeal R,
      π ∈ henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1) ∧
        (∃ f1 : R[X], f - g0 * h0 = Polynomial.C π * f1) ∧
          (∃ e1 : R[X],
            a * g0 + b * h0 - 1 = Polynomial.C π * e1) := by
  exact henselFactorization_exists_coeff_mem_ideal_minimum_factor_two_polynomials
    (R := R) (I := IsLocalRing.maximalIdeal R)
    (P := f - g0 * h0) (Q := a * g0 + b * h0 - 1)
    herr hbezerr hs

/-- residue-factorization form of the first `π`
choice in the nonempty branch.  The two coefficient-in-the-maximal-ideal
inputs are produced from the residue factorization and lifted Bezout
congruence. -/
theorem henselFactorization_exists_pi_factor_initial_errors_of_residue_lifts_of_nonempty
    {R : Type*} [CommRing R] [IsLocalRing R] [PreValuationRing R]
    {f g0 h0 a b : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0 : g0.map (IsLocalRing.residue R) = gbar)
    (hh0 : h0.map (IsLocalRing.residue R) = hbar)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hs :
      (henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1)).Nonempty) :
    ∃ π ∈ IsLocalRing.maximalIdeal R,
      π ∈ henselFactorization_twoPolynomialCoeffFinset
        (f - g0 * h0) (a * g0 + b * h0 - 1) ∧
        (∃ f1 : R[X], f - g0 * h0 = Polynomial.C π * f1) ∧
          (∃ e1 : R[X],
            a * g0 + b * h0 - 1 = Polynomial.C π * e1) := by
  exact henselFactorization_exists_pi_factor_initial_errors_of_nonempty
    (R := R) (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b)
    (henselFactorization_coeff_mem_maximalIdeal_sub_mul_of_residue_lifts
      hfbar hg0 hh0)
    (henselFactorization_coeff_mem_maximalIdeal_sub_one_of_bezout_lift hbez)
    hs

/-- if the finite coefficient set is empty, the first
polynomial is zero. -/
theorem henselFactorization_left_eq_zero_of_twoPolynomialCoeffFinset_empty
    {R : Type*} [Semiring R] {P Q : R[X]}
    (h : henselFactorization_twoPolynomialCoeffFinset P Q = ∅) :
    P = 0 := by
  ext n
  by_cases hn : n ∈ P.support
  · have hmem :
        P.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q :=
      henselFactorization_mem_twoPolynomialCoeffFinset_left
        (P := P) (Q := Q) hn
    rw [h] at hmem
    simp at hmem
  · exact Polynomial.notMem_support_iff.mp hn

/-- if the finite coefficient set is empty, the second
polynomial is zero. -/
theorem henselFactorization_right_eq_zero_of_twoPolynomialCoeffFinset_empty
    {R : Type*} [Semiring R] {P Q : R[X]}
    (h : henselFactorization_twoPolynomialCoeffFinset P Q = ∅) :
    Q = 0 := by
  ext n
  by_cases hn : n ∈ Q.support
  · have hmem :
        Q.coeff n ∈ henselFactorization_twoPolynomialCoeffFinset P Q :=
      henselFactorization_mem_twoPolynomialCoeffFinset_right
        (P := P) (Q := Q) hn
    rw [h] at hmem
    simp at hmem
  · exact Polynomial.notMem_support_iff.mp hn

/-- the empty finite coefficient set is exactly the branch
where both source polynomials are zero. -/
theorem henselFactorization_twoPolynomialCoeffFinset_empty_iff
    {R : Type*} [Semiring R] {P Q : R[X]} :
    henselFactorization_twoPolynomialCoeffFinset P Q = ∅ ↔ P = 0 ∧ Q = 0 := by
  classical
  constructor
  · intro h
    exact ⟨
      henselFactorization_left_eq_zero_of_twoPolynomialCoeffFinset_empty
        (P := P) (Q := Q) h,
      henselFactorization_right_eq_zero_of_twoPolynomialCoeffFinset_empty
        (P := P) (Q := Q) h⟩
  · rintro ⟨rfl, rfl⟩
    unfold henselFactorization_twoPolynomialCoeffFinset
    simp

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.Factorization.Assembly
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# explicit valuation-ring Hensel statement

This file connects the chosen finite-minimum coefficient to
the displayed-factor complete-limit theorem.
-/

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

/-- complete-limit factorization from coprime residual factors
and chosen lifts over a valuation ring.  The element `π` is chosen from the
finite set of coefficients of the two initial error polynomials, as in the
proof. -/
theorem henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {f g0 h0 : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hh0map : h0.map (IsLocalRing.residue R) = hbar)
    (hcop : IsCoprime gbar hbar)
    (hf : f.natDegree ≤ d)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hmd : m ≤ d) :
    ∃ G H : R[X],
      G.natDegree ≤ m ∧ H.natDegree ≤ d - m ∧ f = G * H ∧
        G.map (IsLocalRing.residue R) = gbar ∧
        H.map (IsLocalRing.residue R) = hbar := by
  classical
  rcases henselFactorization_exists_bezout_lifts
      (IsLocalRing.residue R) IsLocalRing.residue_surjective
      hcop hg0map hh0map with
    ⟨a, b, hbez⟩
  let S := henselFactorization_twoPolynomialCoeffFinset
    (f - g0 * h0) (a * g0 + b * h0 - 1)
  by_cases hs : S.Nonempty
  · rcases henselFactorization_exists_pi_factor_initial_errors_of_residue_lifts_of_nonempty
      (R := R) (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b)
      (gbar := gbar) (hbar := hbar)
      hfbar hg0map hh0map hbez (by simpa [S] using hs) with
      ⟨π, hπmem, hπcoeff, ⟨f1, hfactor0⟩, ⟨e, hbezFactor⟩⟩
    have hπne : π ≠ 0 :=
      henselFactorization_ne_zero_of_mem_twoPolynomialCoeffFinset hπcoeff
    exact henselFactorization_exists_limit_factorization_of_mem_span
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (hbar := hbar) (m := m) (d := d)
      hf hg0map hh0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd
  · have hSempty :
        henselFactorization_twoPolynomialCoeffFinset
          (f - g0 * h0) (a * g0 + b * h0 - 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hs ⟨x, by simpa [S] using hx⟩
    have hzeros :=
      henselFactorization_twoPolynomialCoeffFinset_empty_iff.mp hSempty
    rcases hzeros with ⟨hfactor0, _hbez0⟩
    refine ⟨g0, h0, ?_, hh0deg, ?_, hg0map, hh0map⟩
    · simp [hg0nat]
    · exact sub_eq_zero.mp hfactor0

/-- complete-limit factorization from coprime residual factors
and chosen lifts over a valuation ring, using the principal filtration
generated by the finite-minimum element `π`. -/
theorem henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing_principal
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    (hpre : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsPrecomplete (Ideal.span ({π} : Set R)) R)
    (hhaus : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsHausdorff (Ideal.span ({π} : Set R)) R)
    {f g0 h0 : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hh0map : h0.map (IsLocalRing.residue R) = hbar)
    (hcop : IsCoprime gbar hbar)
    (hf : f.natDegree ≤ d)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0deg : h0.natDegree ≤ d - m)
    (hmd : m ≤ d) :
    ∃ G H : R[X],
      G.natDegree ≤ m ∧ H.natDegree ≤ d - m ∧ f = G * H ∧
        G.map (IsLocalRing.residue R) = gbar ∧
        H.map (IsLocalRing.residue R) = hbar := by
  classical
  rcases henselFactorization_exists_bezout_lifts
      (IsLocalRing.residue R) IsLocalRing.residue_surjective
      hcop hg0map hh0map with
    ⟨a, b, hbez⟩
  let S := henselFactorization_twoPolynomialCoeffFinset
    (f - g0 * h0) (a * g0 + b * h0 - 1)
  by_cases hs : S.Nonempty
  · rcases henselFactorization_exists_pi_factor_initial_errors_of_residue_lifts_of_nonempty
      (R := R) (f := f) (g0 := g0) (h0 := h0) (a := a) (b := b)
      (gbar := gbar) (hbar := hbar)
      hfbar hg0map hh0map hbez (by simpa [S] using hs) with
      ⟨π, hπmem, hπcoeff, ⟨f1, hfactor0⟩, ⟨e, hbezFactor⟩⟩
    have hπne : π ≠ 0 :=
      henselFactorization_ne_zero_of_mem_twoPolynomialCoeffFinset hπcoeff
    let : IsPrecomplete (Ideal.span ({π} : Set R)) R :=
      hpre π hπne hπmem
    let : IsHausdorff (Ideal.span ({π} : Set R)) R :=
      hhaus π hπne hπmem
    exact henselFactorization_exists_limit_factorization_of_mem_span_principal
      (π := π) hπne hπmem
      (f := f) (g0 := g0) (h0 := h0)
      (a := a) (b := b) (f1 := f1) (e := e)
      (gbar := gbar) (hbar := hbar) (m := m) (d := d)
      hf hg0map hh0map hg0nat hgbar_nat hglead hh0deg
      hfactor0 hbezFactor hmd
  · have hSempty :
        henselFactorization_twoPolynomialCoeffFinset
          (f - g0 * h0) (a * g0 + b * h0 - 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hs ⟨x, by simpa [S] using hx⟩
    have hzeros :=
      henselFactorization_twoPolynomialCoeffFinset_empty_iff.mp hSempty
    rcases hzeros with ⟨hfactor0, _hbez0⟩
    refine ⟨g0, h0, ?_, hh0deg, ?_, hg0map, hh0map⟩
    · simp [hg0nat]
    · exact sub_eq_zero.mp hfactor0

/-- Degree-controlled polynomial lifts of a nonzero residual
factorization.  This is the algebraic preparation shared by the maximal-ideal
and principal-adic forms of Hensel's lemma. -/
theorem henselFactorization_exists_degreeControlledLifts_of_residual_factorization
    {R : Type*} [CommRing R] [IsLocalRing R]
    {f : R[X]} {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hprim : f.map (IsLocalRing.residue R) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar) :
    ∃ g0 h0 : R[X],
      g0.map (IsLocalRing.residue R) = gbar ∧
        h0.map (IsLocalRing.residue R) = hbar ∧
          g0.natDegree = gbar.natDegree ∧
            h0.natDegree ≤ f.natDegree - gbar.natDegree ∧
              gbar.natDegree ≤ f.natDegree ∧
                gbar.leadingCoeff ≠ 0 := by
  have hfmap :
      (f.map (IsLocalRing.residue R)).natDegree ≤ f.natDegree :=
    henselFactorization_map_natDegree_le_of_natDegree_le
      (IsLocalRing.residue R) le_rfl
  have hgbar_ne : gbar ≠ 0 := by
    intro hgbar
    apply hprim
    rw [hfbar, hgbar, zero_mul]
  have hhbar_ne : hbar ≠ 0 := by
    intro hhbar
    apply hprim
    rw [hfbar, hhbar, mul_zero]
  have hglead : gbar.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hgbar_ne
  have hprod_degree :
      (gbar * hbar).natDegree ≤ f.natDegree := by
    simpa [hfbar] using hfmap
  have hsum :
      gbar.natDegree + hbar.natDegree ≤ f.natDegree := by
    simpa [Polynomial.natDegree_mul hgbar_ne hhbar_ne] using hprod_degree
  have hmd : gbar.natDegree ≤ f.natDegree :=
    (Nat.le_add_right gbar.natDegree hbar.natDegree).trans hsum
  have hhbar_deg :
      hbar.natDegree ≤ f.natDegree - gbar.natDegree :=
    henselFactorization_residual_right_natDegree_le
      (fbar := f.map (IsLocalRing.residue R))
      (gbar := gbar) (hbar := hbar)
      (m := gbar.natDegree) (d := f.natDegree)
      hfbar hfmap rfl hglead
  rcases henselFactorization_exists_polynomial_lift_natDegree_eq
      (IsLocalRing.residue R) IsLocalRing.residue_surjective gbar with
    ⟨g0, hg0map, hg0nat⟩
  rcases henselFactorization_exists_polynomial_lift_natDegree_eq
      (IsLocalRing.residue R) IsLocalRing.residue_surjective hbar with
    ⟨h0, hh0map, hh0nat⟩
  refine ⟨g0, h0, hg0map, hh0map, hg0nat, ?_, hmd, hglead⟩
  simpa [hh0nat] using hhbar_deg

/-- explicit residual-factor form of Hensel's lemma for a
complete separated valuation ring. -/
theorem henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R]
    [IsHausdorff (IsLocalRing.maximalIdeal R) R]
    {f : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hprim : f.map (IsLocalRing.residue R) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ G H : R[X],
      G.natDegree = gbar.natDegree ∧
        H.natDegree ≤ f.natDegree - gbar.natDegree ∧
          f = G * H ∧
            G.map (IsLocalRing.residue R) = gbar ∧
              H.map (IsLocalRing.residue R) = hbar := by
  rcases henselFactorization_exists_degreeControlledLifts_of_residual_factorization
      hprim hfbar with
    ⟨g0, h0, hg0map, hh0map, hg0nat, hh0deg, hmd, hglead⟩
  rcases henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing
      (f := f) (g0 := g0) (h0 := h0)
      (gbar := gbar) (hbar := hbar)
      (m := gbar.natDegree) (d := f.natDegree)
      hfbar hg0map hh0map hcop le_rfl hg0nat rfl hglead hh0deg hmd with
    ⟨G, H, hGle, hHle, hfactor, hGmap, hHmap⟩
  have hGdegree : G.natDegree = gbar.natDegree :=
    henselFactorization_natDegree_eq_of_residue_eq_of_le
      (R := R) (P := G) (gbar := gbar) (m := gbar.natDegree)
      hGle hGmap rfl hglead
  exact ⟨G, H, hGdegree, hHle, hfactor, hGmap, hHmap⟩

/-- explicit residual-factor form using the principal
filtration generated by the finite-minimum element chosen in the proof. -/
theorem henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing_principal
    {R : Type*} [CommRing R] [Nontrivial R] [PreValuationRing R]
    [NoZeroDivisors R]
    (hpre : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsPrecomplete (Ideal.span ({π} : Set R)) R)
    (hhaus : ∀ π : R, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal R →
      IsHausdorff (Ideal.span ({π} : Set R)) R)
    {f : R[X]}
    {gbar hbar : (IsLocalRing.ResidueField R)[X]}
    (hprim : f.map (IsLocalRing.residue R) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue R) = gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ G H : R[X],
      G.natDegree = gbar.natDegree ∧
        H.natDegree ≤ f.natDegree - gbar.natDegree ∧
          f = G * H ∧
            G.map (IsLocalRing.residue R) = gbar ∧
              H.map (IsLocalRing.residue R) = hbar := by
  rcases henselFactorization_exists_degreeControlledLifts_of_residual_factorization
      hprim hfbar with
    ⟨g0, h0, hg0map, hh0map, hg0nat, hh0deg, hmd, hglead⟩
  rcases
      henselFactorization_exists_limit_factorization_of_coprime_lifts_valuationRing_principal
        (R := R) hpre hhaus
        (f := f) (g0 := g0) (h0 := h0)
        (gbar := gbar) (hbar := hbar)
        (m := gbar.natDegree) (d := f.natDegree)
        hfbar hg0map hh0map hcop le_rfl hg0nat rfl hglead hh0deg hmd with
    ⟨G, H, hGle, hHle, hfactor, hGmap, hHmap⟩
  have hGdegree : G.natDegree = gbar.natDegree :=
    henselFactorization_natDegree_eq_of_residue_eq_of_le
      (R := R) (P := G) (gbar := gbar) (m := gbar.natDegree)
      hGle hGmap rfl hglead
  exact ⟨G, H, hGdegree, hHle, hfactor, hGmap, hHmap⟩

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.Factorization.Complete
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Hensel's lemma over a complete valued field

This file supplies the explicit endpoint from completeness and
nonarchimedeanness, using the principal element selected from the finitely many
initial error coefficients in the proof core.
-/

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

/-- Hensel's lemma in the complete
nonarchimedean-valued-field setting.  A primitive polynomial over the
valuation ring whose reduction is a product of coprime factors lifts to a
factorization with the prescribed reductions and with the degree of the left
factor unchanged. -/
theorem henselFactorization_complete_exists_factorization
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {f : (absoluteValueValuationSubring v hnonarch)[X]}
    {gbar hbar : (IsLocalRing.ResidueField
      (absoluteValueValuationSubring v hnonarch))[X]}
    (hprim : f.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch)) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch)) =
        gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ G H :
        (absoluteValueValuationSubring v hnonarch)[X],
      f = G * H ∧
        G.natDegree = gbar.natDegree ∧
          G.map (IsLocalRing.residue
            (absoluteValueValuationSubring v hnonarch)) =
              gbar ∧
            H.map (IsLocalRing.residue
              (absoluteValueValuationSubring v hnonarch)) =
                hbar := by
  let V := absoluteValueValuationSubring v hnonarch
  let hpre :
      ∀ π : V, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal V →
        IsPrecomplete (Ideal.span ({π} : Set V)) V := by
    intro π hπne hπmem
    exact principalPrecomplete_of_complete
      v hcomplete hnonarch hπne hπmem
  let hhaus :
      ∀ π : V, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal V →
        IsHausdorff (Ideal.span ({π} : Set V)) V := by
    intro π hπne hπmem
    exact principalHausdorff_of_nonzero_mem_maximalIdeal
      v hnonarch hπne hπmem
  rcases
      henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing_principal
        (R := V) hpre hhaus
        (f := f) (gbar := gbar) (hbar := hbar)
        hprim hfbar hcop with
    ⟨G, H, hGdegree, _hHle, hfactor, hGmap, hHmap⟩
  exact ⟨G, H, hfactor, hGdegree, hGmap, hHmap⟩

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.IrreduciblePolynomialLifting
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Hensel obstruction to irreducibility

This file applies the explicit Hensel lemma from the coefficientwise Hensel construction to the
normalized residue input constructed by the coefficient-bound lemmas.  The result here is the
core contradiction for irreducible-polynomial lifting: a nontrivial factorization of
the reduction gives a nontrivial factorization over the complete valuation
ring, hence the mapped field polynomial is not irreducible.
-/

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

/-- algebraic obstruction: a field polynomial with a factor of
positive degree strictly smaller than its own degree is not irreducible. -/
theorem irreduciblePolynomial_not_irreducible_of_field_factor_natDegree_lt
    {K : Type*} [Field K] {f g h : K[X]}
    (hfactor : f = g * h)
    (hgpos : 0 < g.natDegree)
    (hglt : g.natDegree < f.natDegree) :
    ¬ Irreducible f := by
  intro hirr
  have hg_notunit : ¬ IsUnit g := by
    intro hgunit
    exact (Nat.ne_of_gt hgpos) (Polynomial.natDegree_eq_zero_of_isUnit hgunit)
  rcases hirr.isUnit_or_isUnit hfactor with hgunit | hhunit
  · exact hg_notunit hgunit
  · have hg_ne : g ≠ 0 := by
      intro hgzero
      simp [hgzero] at hgpos
    have hh_ne : h ≠ 0 := hhunit.ne_zero
    have hdeg : f.natDegree = g.natDegree := by
      simpa [hfactor, Polynomial.natDegree_eq_zero_of_isUnit hhunit] using
        (Polynomial.natDegree_mul hg_ne hh_ne)
    exact (Nat.ne_of_lt hglt) hdeg.symm

/-- transport obstruction: a nontrivial factorization over the
closed-unit-ball valuation ring maps to a nontrivial field factorization. -/
theorem irreduciblePolynomial_not_irreducible_of_valuation_factorization
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {F G H : (absoluteValueValuationSubring v hnonarch)[X]}
    {f : K[X]} {r : ℕ}
    (hFmap : F.map (algebraMap
        (absoluteValueValuationSubring v hnonarch) K) = f)
    (hFdegree : F.natDegree = f.natDegree)
    (hfactor : F = G * H)
    (hGdegree : G.natDegree = r)
    (hrpos : 0 < r)
    (hrlt : r < F.natDegree) :
    ¬ Irreducible f := by
  let V := absoluteValueValuationSubring v hnonarch
  let φ : V →+* K := algebraMap V K
  have hφinj : Function.Injective φ := by
    intro x y hxy
    exact Subtype.ext (by simpa [φ] using hxy)
  let Gk : K[X] := G.map φ
  let Hk : K[X] := H.map φ
  have hfacK : f = Gk * Hk := by
    calc
      f = F.map φ := hFmap.symm
      _ = (G * H).map φ := by rw [hfactor]
      _ = G.map φ * H.map φ := by simp [Polynomial.map_mul]
      _ = Gk * Hk := rfl
  have hGkDegree : Gk.natDegree = r := by
    calc
      Gk.natDegree = G.natDegree := by
        simpa [Gk] using Polynomial.natDegree_map_eq_of_injective hφinj G
      _ = r := hGdegree
  have hGkpos : 0 < Gk.natDegree := by
    simpa [hGkDegree] using hrpos
  have hGklt : Gk.natDegree < f.natDegree := by
    simpa [hGkDegree, hFdegree] using hrlt
  exact irreduciblePolynomial_not_irreducible_of_field_factor_natDegree_lt
    hfacK hGkpos hGklt

/-- The common nonvanishing step in the three irreducible-polynomial lifting Hensel routes:
if a polynomial is `X ^ r` times a polynomial with nonzero constant
coefficient, then it is nonzero. -/
theorem irreduciblePolynomial_polynomial_ne_zero_of_eq_X_pow_mul_of_coeff_zero_ne_zero
    {k : Type*} [Field k] {P Q : k[X]} {r : ℕ}
    (hfactor : P = Polynomial.X ^ r * Q)
    (hQ0 : Q.coeff 0 ≠ 0) :
    P ≠ 0 := by
  have hQne : Q ≠ 0 := by
    intro hQzero
    exact hQ0 (by simp [hQzero])
  rw [hfactor]
  exact mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hQne

/-- Hensel obstruction: the normalized `X^r` residue factor
input from the residue-polynomial coefficient bounds, together with the adic completeness and separatedness
needed by the coefficientwise Hensel construction, contradicts irreducibility of the mapped field
polynomial. -/
theorem irreduciblePolynomial_hensel_reduction_factor_input_not_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hrpos : 0 < r) (hrlt : r < F.natDegree)
    (hfactor :
      F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch)) =
        Polynomial.X ^ r *
          (F.map (IsLocalRing.residue
            (absoluteValueValuationSubring v hnonarch)) /ₘ
              Polynomial.X ^ r))
    (hnatDegree : (Polynomial.X ^ r :
        (IsLocalRing.ResidueField
          (absoluteValueValuationSubring v hnonarch))[X]).natDegree =
        r)
    (hcoprime : IsCoprime (Polynomial.X ^ r)
      (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r))
    (hQ0 : ((F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r).coeff 0) ≠ 0)
    {f : K[X]}
    (hFmap : F.map (algebraMap
        (absoluteValueValuationSubring v hnonarch) K) = f)
    (hFdegree : F.natDegree = f.natDegree) :
    ¬ Irreducible f := by
  let V := absoluteValueValuationSubring v hnonarch
  let k := IsLocalRing.ResidueField V
  let fbar : k[X] := F.map (IsLocalRing.residue V)
  let qbar : k[X] := fbar /ₘ Polynomial.X ^ r
  have hprim : F.map (IsLocalRing.residue V) ≠ 0 := by
    exact
      irreduciblePolynomial_polynomial_ne_zero_of_eq_X_pow_mul_of_coeff_zero_ne_zero
        hfactor hQ0
  rcases henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing
      (R := V) (f := F) (gbar := (Polynomial.X ^ r : k[X])) (hbar := qbar)
      hprim (by simpa [V, k, fbar, qbar] using hfactor) hcoprime with
    ⟨G, H, hGdegree_res, _hHle, hGH, _hGmap, _hHmap⟩
  have hGdegree : G.natDegree = r := hGdegree_res.trans hnatDegree
  exact irreduciblePolynomial_not_irreducible_of_valuation_factorization
    v hnonarch hFmap hFdegree hGH hGdegree hrpos hrlt

/-- coefficient form: if a field polynomial already has all
coefficients in the closed unit ball, with both endpoints in the open unit
ball and some coefficient on the unit sphere, then Hensel's lemma contradicts
irreducibility. -/
theorem irreduciblePolynomial_field_coeffs_hensel_input_not_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    (f : K[X])
    (hfcoeff : ∀ i : ℕ, v (f.coeff i) ≤ 1)
    (hconst : v (f.coeff 0) < 1)
    (hlead : v f.leadingCoeff < 1)
    {n : ℕ} (hn : v (f.coeff n) = 1) :
    ¬ Irreducible f := by
  rcases irreduciblePolynomial_exists_hensel_reduction_factor_input_of_field_coeffs
      v hnonarch f hfcoeff hconst hlead hn with
    ⟨F, r, hFmap, hFdegree, hrpos, hrlt, hfactor, hnatDegree, hcoprime, hQ0⟩
  exact irreduciblePolynomial_hensel_reduction_factor_input_not_irreducible
    v hnonarch F hrpos hrlt hfactor hnatDegree hcoprime hQ0
    hFmap hFdegree

/-- normalized-scale obstruction: after dividing by a
coefficient whose absolute value is the positive coefficient maximum, strict
endpoint inequalities force the scaled polynomial to be reducible. -/
theorem irreduciblePolynomial_normalized_scale_hensel_input_not_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m)
    (hconst : v (f.coeff 0) < m)
    (hlead : v f.leadingCoeff < m) :
    let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
    ¬ Irreducible g := by
  let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
  rcases irreduciblePolynomial_normalized_scale_hensel_reduction_factor_input
      v hnonarch hmpos hnmax hbound hconst hlead with
    ⟨F, r, hFmap, hFdegree, hrpos, hrlt, hfactor, hnatDegree, hcoprime, hQ0⟩
  exact irreduciblePolynomial_hensel_reduction_factor_input_not_irreducible
    v hnonarch F hrpos hrlt hfactor hnatDegree hcoprime hQ0
    hFmap hFdegree

/-- scalar normalization preserves irreducibility: multiplying
by the inverse of a nonzero coefficient is multiplication by a unit. -/
theorem irreduciblePolynomial_irreducible_normalized_scale_of_irreducible
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hirr : Irreducible f) :
    Irreducible (Polynomial.C (f.coeff n)⁻¹ * f) := by
  have hmne : m ≠ 0 := ne_of_gt hmpos
  have hn_ne : f.coeff n ≠ 0 := by
    intro hzero
    have h0m : (0 : ℝ) = m := by
      simpa [hzero] using hnmax
    exact hmne h0m.symm
  have hunit :
      IsUnit (Polynomial.C (f.coeff n)⁻¹ : K[X]) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hn_ne))
  exact (irreducible_isUnit_mul hunit).2 hirr

/-- endpoint contradiction: for an irreducible polynomial,
the positive maximum of the coefficient absolute values cannot be strictly
larger than both endpoint absolute values. -/
theorem irreduciblePolynomial_not_both_endpoint_abs_lt_coeff_max_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hirr : Irreducible f)
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m) :
    ¬ (v (f.coeff 0) < m ∧ v f.leadingCoeff < m) := by
  intro hend
  have hscaled_irreducible :
      Irreducible (Polynomial.C (f.coeff n)⁻¹ * f) :=
    irreduciblePolynomial_irreducible_normalized_scale_of_irreducible
      v hmpos hnmax hirr
  have hscaled_not_irreducible :
      ¬ Irreducible (Polynomial.C (f.coeff n)⁻¹ * f) :=
    irreduciblePolynomial_normalized_scale_hensel_input_not_irreducible
      v hnonarch hmpos hnmax hbound hend.1 hend.2
  exact hscaled_not_irreducible hscaled_irreducible

/-- coefficient maximum estimate for a chosen positive
coefficient maximum. -/
theorem irreduciblePolynomial_coeff_max_le_endpoint_max_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hirr : Irreducible f)
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m) :
    m ≤ max (v (f.coeff 0)) (v f.leadingCoeff) := by
  by_contra hnot
  have hmaxlt : max (v (f.coeff 0)) (v f.leadingCoeff) < m :=
    lt_of_not_ge hnot
  have hconst : v (f.coeff 0) < m :=
    (le_max_left (v (f.coeff 0)) (v f.leadingCoeff)).trans_lt hmaxlt
  have hlead : v f.leadingCoeff < m :=
    (le_max_right (v (f.coeff 0)) (v f.leadingCoeff)).trans_lt hmaxlt
  exact irreduciblePolynomial_not_both_endpoint_abs_lt_coeff_max_of_irreducible
    v hnonarch hirr hmpos hnmax hbound ⟨hconst, hlead⟩

/-- coefficient estimate: every coefficient of an irreducible
polynomial is bounded by the larger of the degree-zero and leading
coefficients. -/
theorem irreduciblePolynomial_coeff_abs_le_endpoint_max_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} (hirr : Irreducible f) :
    ∀ i : ℕ, v (f.coeff i) ≤ max (v (f.coeff 0)) (v f.leadingCoeff) := by
  rcases irreduciblePolynomial_exists_coeff_abs_max_of_ne_zero
      v hirr.ne_zero with
    ⟨m, n, hmpos, _hnle, hnmax, hbound⟩
  have hmle : m ≤ max (v (f.coeff 0)) (v f.leadingCoeff) :=
    irreduciblePolynomial_coeff_max_le_endpoint_max_of_irreducible
      v hnonarch hirr hmpos hnmax hbound
  intro i
  exact (hbound i).trans hmle

/-- monic consequence: if an irreducible monic polynomial has
degree-zero coefficient in the closed unit ball, then every coefficient lies in
the closed unit ball. -/
theorem irreduciblePolynomial_monic_coeff_abs_le_one_of_const_abs_le_one_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} (hirr : Irreducible f)
    (hmonic : f.Monic)
    (hconst : v (f.coeff 0) ≤ 1) :
    ∀ i : ℕ, v (f.coeff i) ≤ 1 := by
  have hlead : v f.leadingCoeff = 1 := by
    rw [hmonic.leadingCoeff]
    simp
  have hendpoint :
      max (v (f.coeff 0)) (v f.leadingCoeff) ≤ 1 := by
    rw [hlead]
    exact max_le hconst le_rfl
  intro i
  exact
    (irreduciblePolynomial_coeff_abs_le_endpoint_max_of_irreducible
      v hnonarch hirr i).trans hendpoint

/-- monic lift consequence: the preceding coefficient bound
gives a degree-preserving lift to the closed-unit-ball valuation ring. -/
theorem irreduciblePolynomial_exists_valuation_lift_of_monic_const_abs_le_one_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} (hirr : Irreducible f)
    (hmonic : f.Monic)
    (hconst : v (f.coeff 0) ≤ 1) :
    ∃ F : (absoluteValueValuationSubring v hnonarch)[X],
      F.map (algebraMap
          (absoluteValueValuationSubring v hnonarch) K) = f ∧
        F.natDegree = f.natDegree := by
  rcases
      exists_polynomial_over_absoluteValueUnitBallSubringAsValuationSubring_of_coeff_abs_le_one
        v hnonarch f
        (irreduciblePolynomial_monic_coeff_abs_le_one_of_const_abs_le_one_of_irreducible
          v hnonarch hirr hmonic hconst) with
    ⟨F, hmap, hdegree, _hcoeff⟩
  exact ⟨F, hmap, hdegree⟩

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteExtension.Degree
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

namespace ValuationTheory

/-!
# Finite valued extension consequences

This file collects theorem-level consequences around finite valued extensions:
canonical local-Dedekind degree formulas, uniqueness criteria for extended
valuations, and the algebra equivalence identifying an actual integral-closure
valuation ring with mathlib's `integralClosure`.
-/

noncomputable section

universe u v w x y

namespace DiscreteValuationField
namespace ValuedExtension

open ValuationTheory.DiscreteValuationField.Valuation

/-- If an element maps into the maximal ideal of a local target ring, then the
original element is in the maximal ideal of the local source ring.  This is the
automatic half of the center/maximal-ideal condition used in the Henselian
finite-extension frontier. -/
theorem mem_maximalIdeal_of_map_mem_maximalIdeal
    {R : Type u} {S : Type w} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) {x : R}
    (hx : f x ∈ IsLocalRing.maximalIdeal S) :
    x ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
  intro hxunit
  exact hx (hxunit.map f)

/-- Integral valuation overrings have maximal center.

For a valuation overring `R ≤ S`, if the inclusion is integral, then the center
of `S` on `R` is the maximal ideal of `R`.  This is the usable form needed in
the Henselian finite-extension frontier, where the remaining mathematical work
is to prove integrality of the relevant extension valuation-ring inclusions. -/
theorem idealOfLE_eq_maximalIdeal_of_isIntegral
    {M : Type u} [Field M] (R S : ValuationSubring M) (hRS : R ≤ S)
    (hIntegral : (R.inclusion S hRS).IsIntegral) :
    ValuationSubring.idealOfLE R S hRS = IsLocalRing.maximalIdeal R := by
  exact ((IsLocalRing.local_hom_TFAE (R.inclusion S hRS)).out 1 5).mp
    (hIntegral.isLocalHom (by
      intro x y hxy
      apply Subtype.ext
      calc
        (x : M) = ((R.inclusion S hRS x : S) : M) := rfl
        _ = ((R.inclusion S hRS y : S) : M) := congrArg Subtype.val hxy
        _ = (y : M) := rfl))

/-- Finite valuation overrings have maximal center. -/
theorem idealOfLE_eq_maximalIdeal_of_finite
    {M : Type u} [Field M] (R S : ValuationSubring M) (hRS : R ≤ S)
    (hFinite : (R.inclusion S hRS).Finite) :
    ValuationSubring.idealOfLE R S hRS = IsLocalRing.maximalIdeal R :=
  idealOfLE_eq_maximalIdeal_of_isIntegral R S hRS hFinite.to_isIntegral

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

/-- The canonical integer map from the base valuation ring to the valuation
subring constructed from the actual integral closure.  Its definition uses the
exact pullback theorem for the constructed integral-closure valuation subring,
so no auxiliary alias of the base or target valuation ring is introduced. -/
def integralClosureValuationSubringIntegerMapOfMemOrInv
    (base : CompleteDVF.{u, v} K)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring) :
    base.valuationSubring →+*
      integralClosureValuationSubringOfMemOrInv
        (L := L) base.valuation hval where
  toFun a :=
    ⟨algebraMap K L (a : K),
      (integralClosureValuationSubringOfMemOrInv_pullback
        (L := L) base.valuation hval (a : K)).2 a.2⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' := by intro a b; ext; simp
  map_mul' := by intro a b; ext; simp

omit [FiniteDimensional K L] in
/-- The finite-extension integer map into the integral closure is the ambient algebra map. -/
@[simp] theorem integralClosureValuationSubringIntegerMapOfMemOrInv_apply
    (base : CompleteDVF.{u, v} K)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (a : base.valuationSubring) :
    ((integralClosureValuationSubringIntegerMapOfMemOrInv
      (K := K) (L := L) base hval a :
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval) : L) =
      algebraMap K L (a : K) :=
  rfl

omit [FiniteDimensional K L] in
/-- The canonical integer map into the valuation subring built from the actual
integral closure is injective.  This is the ring-theoretic input needed to
turn a prime over the base maximal ideal into a nonzero prime of the constructed
integral-closure valuation ring. -/
theorem integralClosureValuationSubringIntegerMapOfMemOrInv_injective
    (base : CompleteDVF.{u, v} K)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring) :
    Function.Injective
      (integralClosureValuationSubringIntegerMapOfMemOrInv
        (K := K) (L := L) base hval) := by
  intro a b hab
  apply Subtype.ext
  apply FaithfulSMul.algebraMap_injective K L
  have hvalEq := congrArg
    (fun x :
      integralClosureValuationSubringOfMemOrInv
        (L := L) base.valuation hval => (x : L)) hab
  change algebraMap K L (a : K) = algebraMap K L (b : K) at hvalEq
  exact hvalEq

/- Numerical defect is a derived quotient; defectlessness itself is the
canonical equality `degree = e * f` defined in `Extensions`.  Positivity
and the fundamental identity are established below only under the hypotheses
needed by the local-Dedekind theorem. -/
omit [FiniteDimensional K L] in
/-- The target maximal ideal lies over the base maximal ideal for any actual
extension of the chosen valuations.  This is the record-free form of the local
map property used by finite-extension invariants. -/
theorem maximalIdeal_liesOver_of_hasExtension
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation] :
    target.maximalIdeal.LiesOver base.maximalIdeal :=
  target_maximalIdeal_liesOver_base_maximal_of_hasExtension base target

omit [FiniteDimensional K L] in
/-- The center of an extension valuation ring on the constructed actual
integral-closure valuation subring contracts to the base maximal ideal.

This is the nontrivial half of locating the center: the center is represented
as `ValuationSubring.idealOfLE`, and its contraction along the canonical map
from the base valuation ring is computed using the `HasExtension` valuation
inequality.  A later Henselian local-integral-closure theorem can combine this
with uniqueness of primes above the base maximal ideal to identify the center
with the maximal ideal of the constructed integral closure. -/
theorem idealOfLE_comap_integralClosureValuationSubringIntegerMap_eq_maximalIdeal
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (base : CompleteDVF.{u, v} K) (vL : _root_.Valuation L ΓL)
    [base.valuation.HasExtension vL]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring) :
    let B :=
      integralClosureValuationSubringOfMemOrInv
        (L := L) base.valuation hval
    let hvL_le : B ≤ vL.valuationSubring :=
      integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
        (L := L) base.valuation vL hval
    (ValuationSubring.idealOfLE B vL.valuationSubring hvL_le).comap
        (integralClosureValuationSubringIntegerMapOfMemOrInv
          (K := K) (L := L) base hval) =
      base.maximalIdeal := by
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  let hvL_le : B ≤ vL.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) base.valuation vL hval
  let i : base.valuationSubring →+* B :=
    integralClosureValuationSubringIntegerMapOfMemOrInv
      (K := K) (L := L) base hval
  apply Ideal.ext
  intro a
  rw [Ideal.mem_comap]
  change B.inclusion vL.valuationSubring hvL_le (i a) ∈
      IsLocalRing.maximalIdeal vL.valuationSubring ↔
    a ∈ IsLocalRing.maximalIdeal base.valuation.valuationSubring
  rw [Valuation.mem_maximalIdeal_iff (v := vL)]
  rw [Valuation.mem_maximalIdeal_iff (v := base.valuation)]
  change vL
      ((B.inclusion vL.valuationSubring hvL_le (i a) :
        vL.valuationSubring) : L) < 1 ↔
    base.valuation (a : K) < 1
  have hcoe :
      ((B.inclusion vL.valuationSubring hvL_le (i a) :
        vL.valuationSubring) : L) =
        algebraMap K L (a : K) := by
    rfl
  rw [hcoe]
  exact Valuation.HasExtension.val_map_lt_one_iff base.valuation vL (a : K)

/-- In a finite separable extension, once the actual integral closure has the
valuation-ring dichotomy, the constructed integral-closure valuation ring has a
unique prime over the base maximal ideal.

The proof uses real structure, not a certificate: the constructed valuation
ring is the actual integral closure, hence Dedekind over the base DVR; a prime
whose contraction is the base maximal ideal is nonzero by injectivity of the
canonical integer map, hence maximal by the dimension-one property, and then
equal to the unique maximal ideal because the constructed ring is local. -/
theorem prime_eq_maximalIdeal_of_comap_integralClosureValuationSubringIntegerMap_eq_maximalIdeal
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (P :
      Ideal
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval))
    (hP : P.IsPrime)
    (hcomap :
      P.comap
          (integralClosureValuationSubringIntegerMapOfMemOrInv
            (K := K) (L := L) base hval) =
        base.maximalIdeal) :
    P =
      IsLocalRing.maximalIdeal
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval) := by
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  let i : base.valuationSubring →+* B :=
    integralClosureValuationSubringIntegerMapOfMemOrInv
      (K := K) (L := L) base hval
  let : base.valuation.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) base.valuation hval
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsDiscreteValuationRing base.valuationSubring :=
    base.valuationSubring_isDiscreteValuationRing
  let : IsDedekindDomain base.valuationSubring := inferInstance
  let : Algebra base.valuationSubring B := RingHom.toAlgebra i
  let : IsScalarTower base.valuationSubring B L :=
    IsScalarTower.of_algebraMap_eq (by
      intro a
      rfl)
  let : IsIntegralClosure B base.valuationSubring L :=
    integralClosureValuationSubringOfMemOrInv_isIntegralClosure
      (L := L) base.valuation hval
  let : IsDedekindDomain B :=
    IsIntegralClosure.isDedekindDomain base.valuationSubring K L B
  have hi : Function.Injective i :=
    integralClosureValuationSubringIntegerMapOfMemOrInv_injective
      (K := K) (L := L) base hval
  have hP_ne_bot : P ≠ ⊥ := by
    have hnot_le_bot : ¬ base.maximalIdeal ≤ ⊥ := by
      intro hle
      exact base.maximalIdeal_ne_bot (le_antisymm hle bot_le)
    obtain ⟨a, ha_max, ha_not_bot⟩ := Set.not_subset.mp hnot_le_bot
    have ha_ne_zero : a ≠ 0 := by
      intro ha
      exact ha_not_bot (by simp [ha])
    intro hPbot
    have ha_comap : a ∈ P.comap i := by
      simpa [B, i, hcomap] using ha_max
    have hai_mem : i a ∈ P := by
      simpa [Ideal.mem_comap] using ha_comap
    have hai_zero : i a = 0 := by
      simpa [hPbot] using hai_mem
    exact ha_ne_zero (hi (by simpa using hai_zero))
  exact IsLocalRing.eq_maximalIdeal (hP.isMaximal hP_ne_bot)

omit [FiniteDimensional K L] in
/-- The local-Dedekind fundamental identity in record-free form: for the actual
valuation rings attached to a finite valued field extension, mathlib's
ramification index times mathlib's inertia degree is the field degree. -/
theorem ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_hasExtension
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  exact (isDefectless_of_moduleFinite base.toDVF target.toDVF).symm

/-- If the target valuation ring is the integral closure of the base valuation
ring in a finite separable field extension, then the local-Dedekind
ramification identity holds without separately assuming module-finiteness. -/
theorem ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L] :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_isIntegralClosure
      (K := K) (L := L) base target
  exact ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_hasExtension
    (K := K) (L := L) base target

omit [FiniteDimensional K L] in
/-- Local-inclusion form of the integral-closure frontier for the chosen
target valuation ring.  Once the actual integral closure has the
valuation-ring dichotomy, a local inclusion from the constructed
integral-closure valuation subring into the target valuation ring identifies
the target valuation ring with the actual integral closure. -/
theorem target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_local_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetLocal :
      IsLocalHom
        ((integralClosureValuationSubringOfMemOrInv
            (L := L) base.valuation hval).inclusion
          target.valuation.valuationSubring
          (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
            (L := L) base.valuation target.valuation hval))) :
    IsIntegralClosure target.valuationSubring base.valuationSubring L := by
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  have htarget_le : B ≤ target.valuation.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) base.valuation target.valuation hval
  have htarget_eq : target.valuation.valuationSubring = B := by
    let : IsLocalHom (B.inclusion target.valuation.valuationSubring htarget_le) :=
      htargetLocal
    exact
      valuationSubring_eq_of_le_of_inclusion_isLocalHom
        B target.valuation.valuationSubring htarget_le
  let : base.valuation.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) base.valuation hval
  have hBIntegralClosure :
      IsIntegralClosure B base.valuationSubring L :=
    integralClosureValuationSubringOfMemOrInv_isIntegralClosure
      (L := L) base.valuation hval
  change IsIntegralClosure target.valuation.valuationSubring
    base.valuationSubring L
  rw [htarget_eq]
  exact hBIntegralClosure

omit [FiniteDimensional K L] in
/-- Center-prime form of the same integral-closure bridge.  This is the form
expected after the Henselian finite-extension argument proves that the center
of the target valuation ring on the constructed integral-closure valuation
ring is the maximal ideal. -/
theorem
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenter :
      ValuationSubring.idealOfLE
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval)
        target.valuation.valuationSubring
        (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval) =
          IsLocalRing.maximalIdeal
            (integralClosureValuationSubringOfMemOrInv
              (L := L) base.valuation hval)) :
    IsIntegralClosure target.valuationSubring base.valuationSubring L := by
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  have htarget_le : B ≤ target.valuation.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) base.valuation target.valuation hval
  have htarget_eq : target.valuation.valuationSubring = B :=
    valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal
      B target.valuation.valuationSubring htarget_le htargetCenter
  let : base.valuation.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) base.valuation hval
  have hBIntegralClosure :
      IsIntegralClosure B base.valuationSubring L :=
    integralClosureValuationSubringOfMemOrInv_isIntegralClosure
      (L := L) base.valuation hval
  change IsIntegralClosure target.valuation.valuationSubring
    base.valuationSubring L
  rw [htarget_eq]
  exact hBIntegralClosure

omit [FiniteDimensional K L] in
/-- Integral-inclusion form of the target integral-closure bridge.  Once the
actual integral closure has the valuation-ring dichotomy, integrality of the
inclusion from that constructed valuation ring into the target valuation ring
forces the target to be the actual integral closure. -/
theorem
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_integral_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetIntegral :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      (B.inclusion target.valuation.valuationSubring htarget_le).IsIntegral) :
    IsIntegralClosure target.valuationSubring base.valuationSubring L := by
  refine (
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (K := K) (L := L) base target hval ?_)
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  let htarget_le : B ≤ target.valuation.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) base.valuation target.valuation hval
  exact idealOfLE_eq_maximalIdeal_of_isIntegral B target.valuation.valuationSubring
    htarget_le (by simpa [B, htarget_le] using htargetIntegral)

omit [FiniteDimensional K L] in
/-- Elementwise center form of the target integral-closure bridge. -/
theorem target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_mem_iff
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenterMem :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      ∀ x : B,
        B.inclusion target.valuation.valuationSubring htarget_le x ∈
            IsLocalRing.maximalIdeal target.valuation.valuationSubring ↔
          x ∈ IsLocalRing.maximalIdeal B) :
    IsIntegralClosure target.valuationSubring base.valuationSubring L := by
  refine (
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (K := K) (L := L) base target hval ?_)
  let B :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) base.valuation hval
  let htarget_le : B ≤ target.valuation.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) base.valuation target.valuation hval
  exact
    idealOfLE_eq_maximalIdeal_of_mem_maximalIdeal_iff
      B target.valuation.valuationSubring htarget_le
      (by simpa [B, htarget_le] using htargetCenterMem)

/-- Module-finiteness of the target valuation ring from the Henselian
frontier-shaped hypotheses: valuative dichotomy for the actual integral
closure plus local inclusion into the target. -/
theorem moduleFinite_target_valuationSubring_of_integralClosure_mem_or_inv_of_local_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetLocal :
      IsLocalHom
        ((integralClosureValuationSubringOfMemOrInv
            (L := L) base.valuation hval).inclusion
          target.valuation.valuationSubring
          (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
            (L := L) base.valuation target.valuation hval))) :
    Module.Finite base.valuationSubring target.valuationSubring := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_local_inclusion
      (K := K) (L := L) base target hval htargetLocal
  exact moduleFinite_target_valuationSubring_of_isIntegralClosure
    (K := K) (L := L) base target

/-- Center-prime form of module-finiteness for the target valuation ring. -/
theorem moduleFinite_target_valuationSubring_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenter :
      ValuationSubring.idealOfLE
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval)
        target.valuation.valuationSubring
        (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval) =
          IsLocalRing.maximalIdeal
            (integralClosureValuationSubringOfMemOrInv
              (L := L) base.valuation hval)) :
    Module.Finite base.valuationSubring target.valuationSubring := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L := (
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (K := K) (L := L) base target hval htargetCenter)
  exact moduleFinite_target_valuationSubring_of_isIntegralClosure
    (K := K) (L := L) base target

/-- Integral-inclusion form of module-finiteness for the target valuation
ring. -/
theorem moduleFinite_target_valuationSubring_of_integralClosure_mem_or_inv_of_integral_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetIntegral :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      (B.inclusion target.valuation.valuationSubring htarget_le).IsIntegral) :
    Module.Finite base.valuationSubring target.valuationSubring := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_integral_inclusion
      (K := K) (L := L) base target hval htargetIntegral
  exact moduleFinite_target_valuationSubring_of_isIntegralClosure
    (K := K) (L := L) base target

/-- Elementwise center form of module-finiteness for the target valuation
ring. -/
theorem moduleFinite_target_valuationSubring_of_integralClosure_mem_or_inv_of_center_mem_iff
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenterMem :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      ∀ x : B,
        B.inclusion target.valuation.valuationSubring htarget_le x ∈
            IsLocalRing.maximalIdeal target.valuation.valuationSubring ↔
          x ∈ IsLocalRing.maximalIdeal B) :
    Module.Finite base.valuationSubring target.valuationSubring := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_mem_iff
      (K := K) (L := L) base target hval htargetCenterMem
  exact moduleFinite_target_valuationSubring_of_isIntegralClosure
    (K := K) (L := L) base target

/-- Local-inclusion form of the local-Dedekind fundamental identity.  This is
the degree bridge used after the Henselian proof supplies the valuative
dichotomy and target local-overring condition. -/
theorem
ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_local_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetLocal :
      IsLocalHom
        ((integralClosureValuationSubringOfMemOrInv
            (L := L) base.valuation hval).inclusion
          target.valuation.valuationSubring
          (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
            (L := L) base.valuation target.valuation hval))) :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_local_inclusion
      (K := K) (L := L) base target hval htargetLocal
  exact ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (K := K) (L := L) base target

/-- Center-prime form of the local-Dedekind fundamental identity. -/
theorem IntegralClosureMemOrInv.ideal_degree_eq_finrank_of_center_eq_maximalIdeal
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenter :
      ValuationSubring.idealOfLE
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval)
        target.valuation.valuationSubring
        (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval) =
          IsLocalRing.maximalIdeal
            (integralClosureValuationSubringOfMemOrInv
              (L := L) base.valuation hval)) :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L := (
target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_eq_maximalIdeal
    (K := K) (L := L) base target hval htargetCenter)
  exact ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (K := K) (L := L) base target

/-- Integral-inclusion form of the local-Dedekind fundamental identity. -/
theorem
ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_integral_inclusion
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetIntegral :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      (B.inclusion target.valuation.valuationSubring htarget_le).IsIntegral) :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_integral_inclusion
      (K := K) (L := L) base target hval htargetIntegral
  exact ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (K := K) (L := L) base target

/-- Elementwise center form of the local-Dedekind fundamental identity. -/
theorem
ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_center_mem_iff
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenterMem :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      ∀ x : B,
        B.inclusion target.valuation.valuationSubring htarget_le x ∈
            IsLocalRing.maximalIdeal target.valuation.valuationSubring ↔
          x ∈ IsLocalRing.maximalIdeal B) :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_integralClosure_mem_or_inv_of_center_mem_iff
      (K := K) (L := L) base target hval htargetCenterMem
  exact ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (K := K) (L := L) base target

/-- A valued extension whose target is the integral closure is defectless. -/
theorem isDefectless_of_isIntegralClosure
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L] :
    ValuedExtension.IsDefectless base.toDVF target.toDVF := by
  change Module.finrank K L =
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring
  exact (ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
    (K := K) (L := L) base target).symm

omit [FiniteDimensional K L] in
/-- The target maximal ideal lies over the base maximal ideal for a valued
extension. -/
theorem maximalIdeal_liesOver :
    target.maximalIdeal.LiesOver base.maximalIdeal :=
  maximalIdeal_liesOver_of_hasExtension (K := K) (L := L) base target

omit [FiniteDimensional K L] in
/-- Residue degree is the linear rank of the target residue field over the source residue field. -/
theorem residueDegree_eq_finrank_quotient
     :
    letI : target.maximalIdeal.LiesOver base.maximalIdeal :=
      (maximalIdeal_liesOver base target)
    (ValuedExtension.residueDegree base.toDVF target.toDVF) =
      Module.finrank
        (base.valuationSubring ⧸ base.maximalIdeal)
        (target.valuationSubring ⧸ target.maximalIdeal) := by
  exact Ideal.inertiaDeg_eq_of_isMaximal base.maximalIdeal target.maximalIdeal

omit [FiniteDimensional K L] in
/-- The residue degree of a finite extension is strictly positive. -/
theorem residueDegree_pos
    [Module.Finite base.valuationSubring target.valuationSubring] :
    0 < (ValuedExtension.residueDegree base.toDVF target.toDVF) := by
  let : target.maximalIdeal.LiesOver base.maximalIdeal :=
    (maximalIdeal_liesOver base target)
  simpa [residueDegree, residueDegree] using
    (target.maximalIdeal.inertiaDeg_pos base.valuationSubring)

omit [FiniteDimensional K L] in
/-- A finite extension of valuation rings induces a finite-dimensional residue
field extension.  This is the source behind using a primitive element for the
residue extension: mathlib's inertia degree is the residue-field `finrank`. -/
theorem residueField_finiteDimensional_of_moduleFinite
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring] :
    FiniteDimensional base.residueField target.residueField := by
  have h := residueDegree_pos base target
  rw [residueDegree_eq_finrank_quotient base target] at h
  exact FiniteDimensional.of_finrank_pos h

omit [FiniteDimensional K L] in
/-- The residue degree of a finite extension is nonzero. -/
theorem residueDegree_ne_zero
    [Module.Finite base.valuationSubring target.valuationSubring] :
    (ValuedExtension.residueDegree base.toDVF target.toDVF) ≠ 0 :=
  Nat.ne_of_gt (residueDegree_pos base target)

omit [FiniteDimensional K L] in
/-- The ramification index of a finite extension is nonzero. -/
theorem ramificationIndex_ne_zero
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring] :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) ≠ 0 := by
  let : target.maximalIdeal.LiesOver base.maximalIdeal :=
    (maximalIdeal_liesOver base target)
  simpa [ramificationIndex] using
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
      target.maximalIdeal base.maximalIdeal_ne_bot)

omit [FiniteDimensional K L] in
/-- The actual local-Dedekind fundamental identity for the chosen valuation
rings: in the local case, the mathlib ramification index times the mathlib
inertia degree is the field degree. -/
theorem ramificationIndex_mul_residueDegree_eq_degree
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using
    (ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_hasExtension
      (K := K) (L := L) base target)

/-- Integral-closure form of the local-Dedekind degree identity for a valued
finite separable extension. -/
theorem ramificationIndex_mul_residueDegree_eq_degree_of_isIntegralClosure
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L] :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using
    (ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_isIntegralClosure
      (K := K) (L := L) base target)

/-- Local-inclusion form of the canonical Dedekind degree identity.  The
remaining Henselian input is exactly the valuative dichotomy for the integral
closure and the local-overring condition; this theorem performs the algebraic
degree/e/f bridge. -/
theorem
ramificationIndex_mul_residueDegree_eq_degree_of_integralClosure_mem_or_inv_of_local_inclusion
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetLocal :
      IsLocalHom
        ((integralClosureValuationSubringOfMemOrInv
            (L := L) base.valuation hval).inclusion
          target.valuation.valuationSubring
          (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
            (L := L) base.valuation target.valuation hval))) :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using (
ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_local_inclusion
    (K := K) (L := L) base target hval htargetLocal)

/-- Center-prime form of the canonical Dedekind degree identity. -/
theorem IntegralClosureMemOrInv.degree_eq_of_center_eq_maximalIdeal
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenter :
      ValuationSubring.idealOfLE
        (integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval)
        target.valuation.valuationSubring
        (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval) =
          IsLocalRing.maximalIdeal
            (integralClosureValuationSubringOfMemOrInv
              (L := L) base.valuation hval)) :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using
    (IntegralClosureMemOrInv.ideal_degree_eq_finrank_of_center_eq_maximalIdeal
      (K := K) (L := L) base target hval htargetCenter)

/-- Integral-inclusion form of the canonical Dedekind degree identity. -/
theorem
ramificationIndex_mul_residueDegree_eq_degree_of_integralClosure_mem_or_inv_of_integral_inclusion
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetIntegral :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      (B.inclusion target.valuation.valuationSubring htarget_le).IsIntegral) :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using (
ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_integral_inclusion
    (K := K) (L := L) base target hval htargetIntegral)

/-- Elementwise center form of the canonical Dedekind degree identity. -/
theorem
ramificationIndex_mul_residueDegree_eq_degree_of_integralClosure_mem_or_inv_of_center_mem_iff
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (hval :
      ∀ z : L,
        z ∈ (integralClosure base.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring)
    (htargetCenterMem :
      let B :=
        integralClosureValuationSubringOfMemOrInv
          (L := L) base.valuation hval
      let htarget_le : B ≤ target.valuation.valuationSubring :=
        integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
          (L := L) base.valuation target.valuation hval
      ∀ x : B,
        B.inclusion target.valuation.valuationSubring htarget_le x ∈
            IsLocalRing.maximalIdeal target.valuation.valuationSubring ↔
          x ∈ IsLocalRing.maximalIdeal B) :
    (ValuedExtension.ramificationIndex base.toDVF target.toDVF) *
        ValuedExtension.residueDegree base.toDVF target.toDVF =
      ValuedExtension.degree base.toDVF target.toDVF := by
  simpa [ramificationIndex, residueDegree,
    ramificationIndex, residueDegree, degree] using
    (ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_integralClosure_mem_or_inv_of_center_mem_iff
      (K := K) (L := L) base target hval htargetCenterMem)

omit [FiniteDimensional K L] in
/-- The local-Dedekind formula in raw mathlib notation. -/
theorem ideal_ramificationIdx_mul_inertiaDeg_eq_finrank
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal *
      target.maximalIdeal.inertiaDeg base.valuationSubring = Module.finrank K L :=
  ideal_ramificationIdx_mul_inertiaDeg_eq_finrank_of_hasExtension
    (K := K) (L := L) base target
end ValuedExtension
end DiscreteValuationField

end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.UniqueExtensionReduction
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# reduction of irreducible factors

This file develops the Galois/residue input in the converse direction.  A
monic polynomial over the base valuation ring whose roots lie in a splitting
field in fact splits over every extension valuation ring: its roots are
integral over the base and hence belong to that ring.
-/

noncomputable section

open Polynomial
open UniqueFactorizationMonoid

namespace AlgebraicNumberTheory
namespace Valuations

open ValuationTheory.Valuations

universe u


/-- A monic polynomial over the base valuation ring that splits in the
extension field already splits over any extension valuation ring. -/
theorem monic_splits_in_extension_valuationSubring
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (F : Polynomial V) (hFmonic : F.Monic)
    (hsplit : (F.map ((algebraMap K L).comp V.subtype)).Splits) :
    (F.map (valuationSubringMapOfHasExtension V W hW)).Splits := by
  let ιVW : V →+* W := valuationSubringMapOfHasExtension V W hW
  let FW : Polynomial W := F.map ιVW
  have hmap : FW.map W.subtype =
      F.map ((algebraMap K L).comp V.subtype) := by
    ext i
    simp only [FW, Polynomial.coeff_map, Function.comp_apply,
      RingHom.coe_comp, ιVW]
    rfl
  have hsplit_map : (FW.map W.subtype).Splits := by
    rw [hmap]
    exact hsplit
  apply Polynomial.Splits.of_splits_map_of_injective W.subtype_injective hsplit_map
  intro α hα
  have hαroot : (F.map ((algebraMap K L).comp V.subtype)).eval α = 0 := by
    rw [← hmap]
    exact (Polynomial.mem_roots
      ((Polynomial.map_ne_zero_iff W.subtype_injective).2
        (hFmonic.map ιVW).ne_zero)).1 hα
  have hαint : IsIntegral V α := by
    refine ⟨F, hFmonic, ?_⟩
    have hVL : (algebraMap V L) =
        (algebraMap K L).comp V.subtype := by
      ext x
      rfl
    rw [hVL]
    rw [Polynomial.eval_map] at hαroot
    exact hαroot
  have hαmem : α ∈ W := by
    have hαint' : IsIntegral V.valuation.valuationSubring α := by
      rw [ValuationSubring.valuationSubring_valuation]
      exact hαint
    have hz : α ∈ W.valuation.valuationSubring :=
      ValuationTheory.DiscreteValuationField.Valuation.integralClosure_mem_valuationSubring_of_hasExtension
        (L := L) V.valuation W.valuation ⟨α, hαint'⟩
    simpa [ValuationSubring.valuationSubring_valuation] using hz
  exact ⟨⟨α, hαmem⟩, rfl⟩

/-- A monic polynomial over a valuation ring is a product of monic factors
whose images in the fraction field are irreducible.  Integrally closedness of
the valuation ring is what brings the normalized fraction-field factors back
to the valuation ring. -/
theorem monic_eq_prod_monic_irreducible_map_factors
    {K : Type*} [Field K] (V : ValuationSubring K)
    (f : Polynomial V) (hf : f.Monic) :
    ∃ factors : Multiset (Polynomial V),
      (∀ Q ∈ factors, Q.Monic ∧ Irreducible (Q.map V.subtype)) ∧
        factors.prod = f := by
  classical
  let fk : Polynomial K := f.map V.subtype
  let S : Multiset (Polynomial K) := normalizedFactors fk
  have hfk : fk.Monic := hf.map V.subtype
  have hlift : ∀ q : Polynomial K, q ∈ S →
      ∃ Q : Polynomial V, Q.Monic ∧ Q.map V.subtype = q := by
    intro q hq
    have hqdata := (Polynomial.mem_normalizedFactors_iff hfk.ne_zero).1 hq
    obtain ⟨Q, hQ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd
      (K := K) hf hqdata.2.2
    have hAlgebraMap : algebraMap V K = V.subtype := by
      ext x
      exact V.algebraMap_apply x
    have hQmap : Q.map V.subtype = q := by
      simpa [hAlgebraMap, hqdata.2.1] using hQ
    have hQmonic : Q.Monic := by
      apply (V.subtype_injective.monic_map_iff).2
      rw [hQmap]
      exact hqdata.2.1
    exact ⟨Q, hQmonic, hQmap⟩
  choose lift hlift_monic hlift_map using hlift
  let factors : Multiset (Polynomial V) :=
    S.attach.map (fun q => lift q.1 q.2)
  have hfactors : ∀ Q ∈ factors,
      Q.Monic ∧ Irreducible (Q.map V.subtype) := by
    intro Q hQ
    rcases Multiset.mem_map.mp hQ with ⟨q, hq, rfl⟩
    have hqmem : q.1 ∈ S := q.2
    refine ⟨hlift_monic q.1 hqmem, ?_⟩
    rw [hlift_map q.1 hqmem]
    exact (Polynomial.mem_normalizedFactors_iff hfk.ne_zero).1 hqmem |>.1
  have hmapFactors : factors.map (Polynomial.map V.subtype) = S := by
    simp [factors, hlift_map]
  have hSprod : S.prod = fk := by
    have hprod := Polynomial.leadingCoeff_mul_prod_normalizedFactors fk
    simpa [S, hfk.leadingCoeff] using hprod
  refine ⟨factors, hfactors, ?_⟩
  apply Polynomial.map_injective V.subtype V.subtype_injective
  rw [Polynomial.map_multiset_prod, hmapFactors, hSprod]

/-- The canonical residue-field map sends the residue of a base-ring element
to the residue of its image in the extension valuation ring. -/
theorem residueFieldMapOfHasExtension_residue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) (x : V) :
    residueFieldMapOfHasExtension V W hW (IsLocalRing.residue V x) =
      IsLocalRing.residue W (valuationSubringMapOfHasExtension V W hW x) := by
  let : IsLocalHom (valuationSubringMapOfHasExtension V W hW) :=
    valuationSubringMapOfHasExtension_isLocalHom V W hW
  exact IsLocalRing.ResidueField.map_residue
    (valuationSubringMapOfHasExtension V W hW) x

/-- Reducing a monic split polynomial along an extension valuation ring gives
a split polynomial over the extension residue field. -/
theorem monic_reduction_splits_in_extension_residueField
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (F : Polynomial V) (hFmonic : F.Monic)
    (hsplit : (F.map ((algebraMap K L).comp V.subtype)).Splits) :
    ((F.map (IsLocalRing.residue V)).map
      (residueFieldMapOfHasExtension V W hW)).Splits := by
  have hsplitW :
      (F.map (valuationSubringMapOfHasExtension V W hW)).Splits :=
    monic_splits_in_extension_valuationSubring V W F hFmonic hsplit
  have hsplitResidue := hsplitW.map (IsLocalRing.residue W)
  have hpoly :
      (F.map (IsLocalRing.residue V)).map
          (residueFieldMapOfHasExtension V W hW) =
        (F.map (valuationSubringMapOfHasExtension V W hW)).map
          (IsLocalRing.residue W) := by
    ext i
    simp only [Polynomial.coeff_map]
    exact residueFieldMapOfHasExtension_residue V W hW (F.coeff i)
  rw [hpoly]
  exact hsplitResidue

/-- In a normal extension with a unique extension valuation ring, reductions
of two roots of one irreducible ground-field polynomial are conjugate under
the induced residue-field automorphism. -/
theorem residues_of_irreducible_roots_are_conjugate
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (F : Polynomial V)
    (hirr : Irreducible (F.map V.subtype))
    {a b : W}
    (ha : (F.map (valuationSubringMapOfHasExtension V W hW)).eval a = 0)
    (hb : (F.map (valuationSubringMapOfHasExtension V W hW)).eval b = 0) :
    ∃ σ : L ≃ₐ[K] L,
      residueFieldEquivOfUniqueExtension V W hW huniq σ
          (IsLocalRing.residue W b) =
        IsLocalRing.residue W a := by
  let p : Polynomial K := F.map V.subtype
  let ιVW : V →+* W := valuationSubringMapOfHasExtension V W hW
  have hmap :
      (F.map ιVW).map W.subtype =
        p.map (algebraMap K L) := by
    ext i
    simp only [Polynomial.coeff_map, p, ιVW]
    rfl
  have haL : (p.map (algebraMap K L)).eval (a : L) = 0 := by
    rw [← hmap]
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ W.subtype (W.subtype a) (F.map ιVW) = 0
    rw [Polynomial.eval₂_hom]
    exact congrArg W.subtype ha
  have hbL : (p.map (algebraMap K L)).eval (b : L) = 0 := by
    rw [← hmap]
    rw [Polynomial.eval_map]
    change Polynomial.eval₂ W.subtype (W.subtype b) (F.map ιVW) = 0
    rw [Polynomial.eval₂_hom]
    exact congrArg W.subtype hb
  have haeval : (aeval (a : L)) p = 0 := by
    simpa [aeval_def, Polynomial.eval_map] using haL
  have hbeval : (aeval (b : L)) p = 0 := by
    simpa [aeval_def, Polynomial.eval_map] using hbL
  have hmin : minpoly K (a : L) = minpoly K (b : L) := by
    rw [← minpoly.eq_of_irreducible hirr haeval,
      ← minpoly.eq_of_irreducible hirr hbeval]
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hmin
  refine ⟨σ, ?_⟩
  rw [residueFieldEquivOfUniqueExtension_residue]
  congr 1
  ext
  exact hσ

/-- A monic irreducible factor over the ground field cannot acquire two
coprime positive-degree factors after reduction when the extension valuation
ring on its splitting field is unique.  This is the precise primary-reduction
input used in the proof of the unique-extension criterion. -/
theorem irreducible_monic_reduction_coprime_factor_degree_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (F : Polynomial V) (hFmonic : F.Monic)
    (hirr : Irreducible (F.map V.subtype))
    [IsSplittingField K L (F.map V.subtype)]
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hfactor : F.map (IsLocalRing.residue V) = gbar * hbar)
    (hcoprime : IsCoprime gbar hbar) :
    gbar.natDegree = 0 ∨ hbar.natDegree = 0 := by
  let : Normal K L := Normal.of_isSplittingField (F.map V.subtype)
  by_contra hdegrees
  push Not at hdegrees
  have hgpos : 0 < gbar.natDegree := Nat.pos_of_ne_zero hdegrees.1
  have hhpos : 0 < hbar.natDegree := Nat.pos_of_ne_zero hdegrees.2
  let k := IsLocalRing.ResidueField V
  let l := IsLocalRing.ResidueField W
  let φ : k →+* l := residueFieldMapOfHasExtension V W hW
  let Fbar : Polynomial k := F.map (IsLocalRing.residue V)
  let FW : Polynomial W := F.map (valuationSubringMapOfHasExtension V W hW)
  have hsplitL :
      (F.map ((algebraMap K L).comp V.subtype)).Splits := by
    have hs := IsSplittingField.splits L (F.map V.subtype)
    simpa [Polynomial.map_map] using hs
  have hsplitW : FW.Splits := by
    exact monic_splits_in_extension_valuationSubring V W F hFmonic hsplitL
  have hpolyResidue :
      Fbar.map φ = FW.map (IsLocalRing.residue W) := by
    ext i
    simp only [Fbar, FW, Polynomial.coeff_map, φ]
    exact residueFieldMapOfHasExtension_residue V W hW (F.coeff i)
  have hsplitBar : (Fbar.map φ).Splits := by
    rw [hpolyResidue]
    exact hsplitW.map (IsLocalRing.residue W)
  have hFbar0 : Fbar.map φ ≠ 0 :=
    (hFmonic.map (IsLocalRing.residue V)).map φ |>.ne_zero
  have hfactorMap : Fbar.map φ = gbar.map φ * hbar.map φ := by
    rw [← Polynomial.map_mul, ← hfactor]
  have hgSplit : (gbar.map φ).Splits :=
    hsplitBar.of_dvd hFbar0 (by
      rw [hfactorMap]
      exact dvd_mul_right _ _)
  have hhSplit : (hbar.map φ).Splits :=
    hsplitBar.of_dvd hFbar0 (by
      rw [hfactorMap]
      exact dvd_mul_left _ _)
  have hgRootsNe : (gbar.map φ).roots ≠ 0 := by
    intro hz
    have hc := hgSplit.natDegree_eq_card_roots
    rw [hz] at hc
    have : gbar.natDegree = 0 := by
      simpa [Polynomial.natDegree_map] using hc
    exact hdegrees.1 this
  have hhRootsNe : (hbar.map φ).roots ≠ 0 := by
    intro hz
    have hc := hhSplit.natDegree_eq_card_roots
    rw [hz] at hc
    have : hbar.natDegree = 0 := by
      simpa [Polynomial.natDegree_map] using hc
    exact hdegrees.2 this
  obtain ⟨γ, hγg⟩ := Multiset.exists_mem_of_ne_zero hgRootsNe
  obtain ⟨δ, hδh⟩ := Multiset.exists_mem_of_ne_zero hhRootsNe
  have hprod0 : gbar.map φ * hbar.map φ ≠ 0 := by
    rw [← hfactorMap]
    exact hFbar0
  have hg0 : gbar.map φ ≠ 0 := left_ne_zero_of_mul hprod0
  have hh0 : hbar.map φ ≠ 0 := right_ne_zero_of_mul hprod0
  have hγF : γ ∈ (Fbar.map φ).roots := by
    rw [hfactorMap, Polynomial.roots_mul hprod0]
    simp [hγg]
  have hδF : δ ∈ (Fbar.map φ).roots := by
    rw [hfactorMap, Polynomial.roots_mul hprod0]
    simp [hδh]
  have hγFW : γ ∈ (FW.map (IsLocalRing.residue W)).roots := by
    rwa [← hpolyResidue]
  have hδFW : δ ∈ (FW.map (IsLocalRing.residue W)).roots := by
    rwa [← hpolyResidue]
  have hrootsMap :
      FW.roots.map (IsLocalRing.residue W) =
        (FW.map (IsLocalRing.residue W)).roots :=
    (hFmonic.map (valuationSubringMapOfHasExtension V W hW)).roots_map_of_card_eq_natDegree
      (IsLocalRing.residue W) hsplitW.natDegree_eq_card_roots.symm
  rw [← hrootsMap] at hγFW hδFW
  obtain ⟨a, haRoot, haResidue⟩ := Multiset.mem_map.mp hγFW
  obtain ⟨b, hbRoot, hbResidue⟩ := Multiset.mem_map.mp hδFW
  have haEval : FW.eval a = 0 :=
    (Polynomial.mem_roots (hFmonic.map
      (valuationSubringMapOfHasExtension V W hW)).ne_zero).1 haRoot
  have hbEval : FW.eval b = 0 :=
    (Polynomial.mem_roots (hFmonic.map
      (valuationSubringMapOfHasExtension V W hW)).ne_zero).1 hbRoot
  obtain ⟨σ, hσres⟩ :=
    residues_of_irreducible_roots_are_conjugate V W hW huniq F hirr hbEval haEval
  let τ : l ≃+* l := residueFieldEquivOfUniqueExtension V W hW huniq σ
  have hτγδ : τ γ = δ := by
    dsimp [τ]
    rw [← haResidue, ← hbResidue]
    exact hσres
  have hτcoeff : (gbar.map φ).map τ.toRingHom = gbar.map φ := by
    ext i
    simp only [Polynomial.coeff_map, φ, τ]
    exact residueFieldEquivOfUniqueExtension_algebraMap
      V W huniq σ (gbar.coeff i)
  have hγeval : (gbar.map φ).eval γ = 0 :=
    (Polynomial.mem_roots hg0).1 hγg
  have hδg : (gbar.map φ).eval δ = 0 := by
    calc
      (gbar.map φ).eval δ = (gbar.map φ).eval (τ γ) := by rw [hτγδ]
      _ = ((gbar.map φ).map τ.toRingHom).eval (τ γ) := by rw [hτcoeff]
      _ = τ ((gbar.map φ).eval γ) := by
        change ((gbar.map φ).map τ.toRingHom).eval (τ.toRingHom γ) = _
        exact Polynomial.eval_map_apply (p := gbar.map φ) (f := τ.toRingHom) γ
      _ = 0 := by rw [hγeval, map_zero]
  have hδeval : (hbar.map φ).eval δ = 0 :=
    (Polynomial.mem_roots hh0).1 hδh
  have hcoprimeMap : IsCoprime (gbar.map φ) (hbar.map φ) := by
    simpa using hcoprime.map (Polynomial.mapRingHom φ)
  rcases hcoprimeMap with ⟨A, B, hbez⟩
  have hbezEval := congrArg (Polynomial.eval δ) hbez
  simp [hδg, hδeval] at hbezEval

/-- A reduced monic irreducible factor divides exactly one side of any
coprime residual product that it divides. -/
theorem irreducible_monic_reduction_dvd_left_or_right_of_coprime
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (Q : Polynomial V) (hQmonic : Q.Monic)
    (hQirr : Irreducible (Q.map V.subtype))
    [IsSplittingField K L (Q.map V.subtype)]
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hcoprime : IsCoprime gbar hbar)
    (hQdvd : Q.map (IsLocalRing.residue V) ∣ gbar * hbar) :
    Q.map (IsLocalRing.residue V) ∣ gbar ∨
      Q.map (IsLocalRing.residue V) ∣ hbar := by
  obtain ⟨q₁, q₂, hq₁g, hq₂h, hQfactor⟩ :=
    exists_dvd_and_dvd_of_dvd_mul hQdvd
  have hqcoprime : IsCoprime q₁ q₂ := by
    rcases hcoprime with ⟨A, B, hbez⟩
    obtain ⟨g', hg'⟩ := hq₁g
    obtain ⟨h', hh'⟩ := hq₂h
    refine ⟨A * g', B * h', ?_⟩
    calc
      (A * g') * q₁ + (B * h') * q₂ =
          A * (q₁ * g') + B * (q₂ * h') := by ring
      _ = A * gbar + B * hbar := by rw [← hg', ← hh']
      _ = 1 := hbez
  have hdegrees :=
    irreducible_monic_reduction_coprime_factor_degree_zero
      V W huniq Q hQmonic hQirr q₁ q₂ hQfactor hqcoprime
  have hQbar0 : Q.map (IsLocalRing.residue V) ≠ 0 :=
    (hQmonic.map (IsLocalRing.residue V)).ne_zero
  have hqprod0 : q₁ * q₂ ≠ 0 := by
    rw [← hQfactor]
    exact hQbar0
  have hq₁0 : q₁ ≠ 0 := left_ne_zero_of_mul hqprod0
  have hq₂0 : q₂ ≠ 0 := right_ne_zero_of_mul hqprod0
  rcases hdegrees with hq₁deg | hq₂deg
  · right
    have hq₁unit : IsUnit q₁ := by
      rw [Polynomial.isUnit_iff_degree_eq_zero,
        Polynomial.degree_eq_natDegree hq₁0, hq₁deg]
      rfl
    have hassoc : Associated (q₁ * q₂) q₂ := by
      exact associated_unit_mul_left q₂ q₁ hq₁unit
    rw [hQfactor]
    exact hassoc.dvd_iff_dvd_left.mpr hq₂h
  · left
    have hq₂unit : IsUnit q₂ := by
      rw [Polynomial.isUnit_iff_degree_eq_zero,
        Polynomial.degree_eq_natDegree hq₂0, hq₂deg]
      rfl
    have hassoc : Associated (q₁ * q₂) q₁ := by
      exact associated_mul_unit_left q₁ q₂ hq₂unit
    rw [hQfactor]
    exact hassoc.dvd_iff_dvd_left.mpr hq₁g

/-- Partition a multiset of monic irreducible ground-field factors according
to a coprime factorization of the product of their reductions.  Unique
extendability supplies the all-or-nothing divisibility of each individual
reduced factor. -/
theorem partition_monic_irreducible_factors_along_coprime_reduction
    {K : Type u} [Field K] (V : ValuationSubring K)
    (hunique : ∀ (E : Type u) [Field E] [Algebra K E]
      [Algebra.IsAlgebraic K E],
        ∃! W : ValuationSubring E,
          V.valuation.HasExtension W.valuation)
    (factors : Multiset (Polynomial V))
    (hfactors : ∀ Q ∈ factors,
      Q.Monic ∧ Irreducible (Q.map V.subtype))
    (gbar hbar : Polynomial (IsLocalRing.ResidueField V))
    (hgmonic : gbar.Monic) (hhmonic : hbar.Monic)
    (hproduct :
      (factors.map (fun Q => Q.map (IsLocalRing.residue V))).prod =
        gbar * hbar)
    (hcoprime : IsCoprime gbar hbar) :
    ∃ G H : Polynomial V,
      G.Monic ∧ H.Monic ∧ factors.prod = G * H ∧
        G.map (IsLocalRing.residue V) = gbar ∧
          H.map (IsLocalRing.residue V) = hbar := by
  classical
  induction factors using Multiset.induction_on generalizing gbar hbar with
  | empty =>
      have hgh : gbar * hbar = 1 := by simpa using hproduct.symm
      have hgunit : IsUnit gbar :=
        isUnit_iff_exists_inv'.2 ⟨hbar, by simpa [mul_comm] using hgh⟩
      have hhunit : IsUnit hbar :=
        isUnit_iff_exists_inv'.2 ⟨gbar, hgh⟩
      have hg : gbar = 1 := hgmonic.isUnit_iff.1 hgunit
      have hh : hbar = 1 := hhmonic.isUnit_iff.1 hhunit
      subst gbar
      subst hbar
      exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by simp, by simp, by simp⟩
  | cons Q factors ih =>
      have hQdata : Q.Monic ∧ Irreducible (Q.map V.subtype) :=
        hfactors Q (by simp)
      have htail : ∀ R ∈ factors,
          R.Monic ∧ Irreducible (R.map V.subtype) := by
        intro R hR
        exact hfactors R (by simp [hR])
      let qbar : Polynomial (IsLocalRing.ResidueField V) :=
        Q.map (IsLocalRing.residue V)
      have hQbarMonic : qbar.Monic := hQdata.1.map (IsLocalRing.residue V)
      have hproduct' :
          qbar * (factors.map
            (fun R => R.map (IsLocalRing.residue V))).prod = gbar * hbar := by
        simpa [qbar] using hproduct
      have hQdvd : qbar ∣ gbar * hbar := by
        rw [← hproduct']
        exact dvd_mul_right _ _
      let E : Type u := (Q.map V.subtype).SplittingField
      obtain ⟨W, hW, hWuniq⟩ := hunique E
      let : V.valuation.HasExtension W.valuation := hW
      have hside : qbar ∣ gbar ∨ qbar ∣ hbar :=
        irreducible_monic_reduction_dvd_left_or_right_of_coprime
          V W hWuniq Q hQdata.1 hQdata.2 gbar hbar hcoprime hQdvd
      rcases hside with hQg | hQh
      · obtain ⟨g', hg'⟩ := hQg
        have hg'monic : g'.Monic := by
          apply hQbarMonic.of_mul_monic_left
          rw [← hg']
          exact hgmonic
        have hg'coprime : IsCoprime g' hbar := by
          rcases hcoprime with ⟨A, B, hbez⟩
          refine ⟨A * qbar, B, ?_⟩
          calc
            (A * qbar) * g' + B * hbar =
                A * (qbar * g') + B * hbar := by ring
            _ = A * gbar + B * hbar := by rw [← hg']
            _ = 1 := hbez
        have hrest :
            (factors.map
              (fun R => R.map (IsLocalRing.residue V))).prod =
              g' * hbar := by
          apply mul_left_cancel₀ hQbarMonic.ne_zero
          calc
            qbar * (factors.map
                (fun R => R.map (IsLocalRing.residue V))).prod =
                gbar * hbar := hproduct'
            _ = (qbar * g') * hbar := by rw [← hg']
            _ = qbar * (g' * hbar) := by ring
        obtain ⟨G, H, hGmonic, hHmonic, hfactorGH, hGbar, hHbar⟩ :=
          ih htail g' hbar hg'monic hhmonic hrest hg'coprime
        refine ⟨Q * G, H, hQdata.1.mul hGmonic, hHmonic, ?_, ?_, hHbar⟩
        · simp only [Multiset.prod_cons, hfactorGH]
          ring
        · rw [Polynomial.map_mul, hGbar]
          exact hg'.symm
      · obtain ⟨h', hh'⟩ := hQh
        have hh'monic : h'.Monic := by
          apply hQbarMonic.of_mul_monic_left
          rw [← hh']
          exact hhmonic
        have hh'coprime : IsCoprime gbar h' := by
          rcases hcoprime with ⟨A, B, hbez⟩
          refine ⟨A, B * qbar, ?_⟩
          calc
            A * gbar + (B * qbar) * h' =
                A * gbar + B * (qbar * h') := by ring
            _ = A * gbar + B * hbar := by rw [← hh']
            _ = 1 := hbez
        have hrest :
            (factors.map
              (fun R => R.map (IsLocalRing.residue V))).prod =
              gbar * h' := by
          apply mul_left_cancel₀ hQbarMonic.ne_zero
          calc
            qbar * (factors.map
                (fun R => R.map (IsLocalRing.residue V))).prod =
                gbar * hbar := hproduct'
            _ = gbar * (qbar * h') := by rw [← hh']
            _ = qbar * (gbar * h') := by ring
        obtain ⟨G, H, hGmonic, hHmonic, hfactorGH, hGbar, hHbar⟩ :=
          ih htail gbar h' hgmonic hh'monic hrest hh'coprime
        refine ⟨G, Q * H, hGmonic, hQdata.1.mul hHmonic, ?_, hGbar, ?_⟩
        · simp only [Multiset.prod_cons, hfactorGH]
          ring
        · rw [Polynomial.map_mul, hHbar]
          exact hh'.symm

end Valuations
end AlgebraicNumberTheory

end

end
