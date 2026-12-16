-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Topology.UniformSpace.AbsoluteValue
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.Theory.AbsoluteValues
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Absolute values and exponential valuations

This module collects the valuation-theory material used by local class field
theory. General results on equivalence of absolute values, Ostrowski theory,
approximation, and rational-function examples are imported from Mathlib where
needed.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LubinTate
namespace Valuations

/-- The distance attached by the absolute-value construction to an absolute value. -/
def absoluteValueDist {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) : ℝ :=
  v (x - y)

/-- The absolute-value distance is nonnegative. -/
theorem absoluteValueDist_nonneg
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) :
    0 ≤ absoluteValueDist v x y := by
  exact v.nonneg (x - y)

/-- The absolute-value distance separates points. -/
theorem absoluteValueDist_eq_zero_iff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) :
    absoluteValueDist v x y = 0 ↔ x = y := by
  change v (x - y) = 0 ↔ x = y
  exact AbsoluteValue.map_sub_eq_zero_iff (abv := v) x y

/-- The absolute-value distance from a point to itself is zero. -/
@[simp]
theorem absoluteValueDist_self
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x : K) :
    absoluteValueDist v x x = 0 := by
  simpa using (absoluteValueDist_eq_zero_iff v x x).mpr rfl

/-- The absolute-value distance is symmetric. -/
theorem absoluteValueDist_comm
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K) :
    absoluteValueDist v x y = absoluteValueDist v y x := by
  simpa [absoluteValueDist] using (AbsoluteValue.map_sub v x y)

/-- The absolute-value distance satisfies the triangle inequality. -/
theorem absoluteValueDist_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y z : K) :
    absoluteValueDist v x z ≤
      absoluteValueDist v x y + absoluteValueDist v y z := by
  simpa [absoluteValueDist] using v.sub_le x y z

/-- The uniformity induced by the absolute-value construction distance is mathlib's uniformity attached
to the same absolute value. -/
theorem absoluteValueUniformity_basis
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    (@uniformity K v.uniformSpace).HasBasis ((0 : ℝ) < ·)
      (fun ε => {p : K × K | absoluteValueDist v p.2 p.1 < ε}) := by
  simpa [absoluteValueDist] using
    (AbsoluteValue.hasBasis_uniformity (abv := v))

/-- The excluded trivial absolute value: all nonzero elements have value `1`. -/
def TrivialAbsoluteValue {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  ∀ x : K, x ≠ 0 → v x = 1

/-- Being nontrivial is exactly having some nonzero element whose value is not
`1`. -/
theorem not_trivialAbsoluteValue_iff_exists_ne_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    ¬ TrivialAbsoluteValue v ↔ ∃ x : K, x ≠ 0 ∧ v x ≠ 1 := by
  classical
  constructor
  · intro h
    by_contra hnone
    apply h
    intro x hx
    by_contra hvx
    exact hnone ⟨x, hx, hvx⟩
  · rintro ⟨x, hx, hvx⟩ htriv
    exact hvx (htriv x hx)

/-- excluding the trivial absolute value is mathlib's nontriviality
condition for absolute values. -/
theorem not_trivialAbsoluteValue_iff_isNontrivial
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    ¬ TrivialAbsoluteValue v ↔ v.IsNontrivial := by
  exact not_trivialAbsoluteValue_iff_exists_ne_one v

/-- Definition of valuation, unpacked from mathlib's bundled `AbsoluteValue`. -/
theorem absoluteValue_axioms
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    (∀ x : K, 0 ≤ v x ∧ (v x = 0 ↔ x = 0)) ∧
      (∀ x y : K, v (x * y) = v x * v y) ∧
        ∀ x y : K, v (x + y) ≤ v x + v y := by
  exact ⟨fun x => ⟨v.nonneg x, v.eq_zero⟩, v.map_mul, v.add_le⟩

/-- Finite triangle inequality for a absolute values. -/
theorem absoluteValue_finset_sum_le
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → K) :
    v (s.sum f) ≤ s.sum (fun i => v (f i)) := by
  classical
  refine Finset.induction_on s ?empty ?insert
  · simp
  · intro i s his ih
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact (v.add_le (f i) (s.sum f)).trans
      (by
        simpa [add_comm, add_left_comm, add_assoc] using
          add_le_add_left ih (v (f i)))

/-- The equivalence relation on absolute values: two absolute values are equivalent if they induce the
same topology. -/
def EquivalentAbsoluteValues {K : Type*} [Field K]
    (v w : AbsoluteValue K ℝ) : Prop :=
  IsHomeomorph (WithAbs.congr v w (.refl K))

/-- absolute-value equivalence is the same as mathlib's equivalence relation on real
absolute values. -/
theorem equivalentAbsoluteValues_iff_isEquiv
    {K : Type*} [Field K] (v w : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v w ↔ v.IsEquiv w :=
  (AbsoluteValue.isEquiv_iff_isHomeomorph v w).symm

/-- Mathlib-equivalent absolute values are equivalent under the defining equivalence relation. -/
theorem equivalentAbsoluteValues_of_isEquiv
    {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}
    (h : v.IsEquiv w) :
    EquivalentAbsoluteValues v w :=
  (equivalentAbsoluteValues_iff_isEquiv v w).mpr h

/-- equivalent absolute values are mathlib-equivalent. -/
theorem isEquiv_of_equivalentAbsoluteValues
    {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}
    (h : EquivalentAbsoluteValues v w) :
    v.IsEquiv w :=
  (equivalentAbsoluteValues_iff_isEquiv v w).mp h

/-- absolute-value equivalence is reflexive. -/
theorem equivalentAbsoluteValues_refl
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v v :=
  equivalentAbsoluteValues_of_isEquiv (AbsoluteValue.IsEquiv.rfl (v := v))

/-- absolute-value equivalence is symmetric. -/
theorem equivalentAbsoluteValues_symm
    {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}
    (h : EquivalentAbsoluteValues v w) :
    EquivalentAbsoluteValues w v :=
  equivalentAbsoluteValues_of_isEquiv
    (isEquiv_of_equivalentAbsoluteValues h).symm

/-- absolute-value equivalence is transitive. -/
theorem equivalentAbsoluteValues_trans
    {K : Type*} [Field K] {v₁ v₂ v₃ : AbsoluteValue K ℝ}
    (h₁₂ : EquivalentAbsoluteValues v₁ v₂)
    (h₂₃ : EquivalentAbsoluteValues v₂ v₃) :
    EquivalentAbsoluteValues v₁ v₃ :=
  equivalentAbsoluteValues_of_isEquiv
    ((isEquiv_of_equivalentAbsoluteValues h₁₂).trans
      (isEquiv_of_equivalentAbsoluteValues h₂₃))

/-- The power characterization of equivalent absolute values: two real absolute values are equivalent exactly when
one is a positive real power of the other. -/
theorem equivalentAbsoluteValues_iff_exists_rpow_eq
    {K : Type*} [Field K] (v w : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v w ↔ ∃ s : ℝ, 0 < s ∧ (v · ^ s) = w := by
  exact
    (equivalentAbsoluteValues_iff_isEquiv v w).trans
      (AbsoluteValue.isEquiv_iff_exists_rpow_eq (v := v) (w := w))

/-- The criterion used in the proof of the power characterization of equivalent absolute values: equivalence is the
same as preserving the strict unit ball. -/
theorem equivalentAbsoluteValues_iff_lt_one
    {K : Type*} [Field K] (v w : AbsoluteValue K ℝ) :
    EquivalentAbsoluteValues v w ↔ ∀ x : K, v x < 1 ↔ w x < 1 := by
  exact
    (equivalentAbsoluteValues_iff_isEquiv v w).trans
      (AbsoluteValue.isEquiv_iff_lt_one_iff (v := v) (w := w))

/-- The first construction in the proof of the weak approximation theorem:
for any one valuation in a finite pairwise-inequivalent family, there is an
element large for it and small for all the others. -/
theorem absoluteValueApproximation_exists_separating_element
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ)
    (hnontrivial : ∀ i, ¬ TrivialAbsoluteValue (v i))
    (hinequiv : Pairwise fun i j => ¬ EquivalentAbsoluteValues (v i) (v j)) :
    ∀ i, ∃ z : K, 1 < v i z ∧ ∀ j, j ≠ i → v j z < 1 := by
  apply AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
  · intro i
    exact (not_trivialAbsoluteValue_iff_isNontrivial (v i)).mp (hnontrivial i)
  · intro i j hij hIsEquiv
    exact
      (hinequiv hij)
        ((equivalentAbsoluteValues_iff_isEquiv (v i) (v j)).mpr hIsEquiv)

/-- The bump-function construction in the proof of the weak approximation theorem: from an element large at `i` and small at the other valuations, produce
an element close to `1` at `i` and close to `0` at the others. -/
theorem absoluteValueApproximation_exists_bump_element
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ) {i : ι} {z : K}
    (hlarge : 1 < v i z)
    (hsmall : ∀ j, j ≠ i → v j z < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : K, v i (e - 1) < ε ∧ ∀ j, j ≠ i → v j e < ε := by
  classical
  let a : K := z⁻¹
  have hz_ne_zero : z ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hlarge
    norm_num at hlarge
  have hi_a_lt_one : v i a < 1 := by
    dsimp [a]
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hlarge
  have hi_tendsto_element :
      Tendsto
        (fun n : ℕ => ((WithAbs.equiv (v i)).symm (1 / (1 + a ^ n)) :
          WithAbs (v i)))
        atTop (𝓝 1) :=
    WithAbs.tendsto_one_div_one_add_pow_nhds_one (v := v i) hi_a_lt_one
  have hi_tendsto :
      Tendsto (fun n : ℕ => v i (1 / (1 + a ^ n) - 1)) atTop (𝓝 0) := by
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hi_tendsto_element
    simpa [WithAbs.norm_eq_apply_ofAbs] using hnorm
  have hi_eventually :
      ∀ᶠ n : ℕ in atTop, v i (1 / (1 + a ^ n) - 1) < ε :=
    hi_tendsto.eventually (Iio_mem_nhds hε)
  have hothers_eventually :
      ∀ᶠ n : ℕ in atTop, ∀ j, j ≠ i → v j (1 / (1 + a ^ n)) < ε := by
    rw [Filter.eventually_all]
    intro j
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ hj => (hj hji).elim
    · have hj_a_gt_one : 1 < v j a := by
        dsimp [a]
        rw [map_inv₀]
        exact (one_lt_inv₀ ((v j).pos hz_ne_zero)).mpr (hsmall j hji)
      exact
        ((AbsoluteValue.tendsto_div_one_add_pow_nhds_zero
          (v := v j) hj_a_gt_one).eventually (Iio_mem_nhds hε)).mono
          fun _ hlt _ => hlt
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 (hi_eventually.and hothers_eventually)
  refine ⟨1 / (1 + a ^ N), ?_, ?_⟩
  · exact (hN N le_rfl).1
  · intro j hji
    exact (hN N le_rfl).2 j hji

/-- Finite bump family used in the proof of the weak approximation theorem. -/
theorem absoluteValueApproximation_exists_bump_family
    {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ)
    (hnontrivial : ∀ i, ¬ TrivialAbsoluteValue (v i))
    (hinequiv : Pairwise fun i j => ¬ EquivalentAbsoluteValues (v i) (v j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ι → K,
      ∀ i, v i (e i - 1) < ε ∧ ∀ j, j ≠ i → v j (e i) < ε := by
  classical
  have hsep :=
    absoluteValueApproximation_exists_separating_element
      (v := v) hnontrivial hinequiv
  choose z hz using hsep
  have hbump :
      ∀ i, ∃ e : K,
        v i (e - 1) < ε ∧ ∀ j, j ≠ i → v j e < ε := by
    intro i
    exact absoluteValueApproximation_exists_bump_element
      (v := v) (i := i) (z := z i) (hz i).1 (hz i).2 hε
  choose e he using hbump
  exact ⟨e, he⟩

/-- Algebraic decomposition of the final approximation sum in the weak approximation theorem. -/
theorem absoluteValueApproximation_sum_sub
    {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a e : ι → K) (i : ι) :
    (∑ j, a j * e j) - a i =
      ∑ j, if j = i then a j * (e j - 1) else a j * e j := by
  classical
  have hsingle : (∑ j : ι, if j = i then a j else 0) = a i := by
    simp
  calc
    (∑ j, a j * e j) - a i
        = (∑ j, a j * e j) - ∑ j, (if j = i then a j else 0) := by
            rw [hsingle]
    _ = ∑ j, (a j * e j - if j = i then a j else 0) := by
            rw [Finset.sum_sub_distrib]
    _ = ∑ j, if j = i then a j * (e j - 1) else a j * e j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            by_cases hji : j = i
            · simp [hji, mul_sub]
            · simp [hji]

/-- The finite-sum estimate in the weak approximation theorem, after the bump
functions have been chosen with errors already weighted by the coefficients. -/
theorem absoluteValueApproximation_from_weighted_bump_family
    {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : ι → AbsoluteValue K ℝ) (a e : ι → K) {ε δ : ℝ}
    (hεδ : (Fintype.card ι : ℝ) * δ < ε)
    (hdiag : ∀ i, v i (a i) * v i (e i - 1) < δ)
    (hoff : ∀ i j, j ≠ i → v i (a j) * v i (e j) < δ) :
    ∃ x : K, ∀ i, v i (x - a i) < ε := by
  classical
  let x : K := ∑ j, a j * e j
  refine ⟨x, ?_⟩
  intro i
  have hsum_le :
      v i (∑ j, if j = i then a j * (e j - 1) else a j * e j) ≤
        ∑ j, v i (if j = i then a j * (e j - 1) else a j * e j) := by
    simpa using
      absoluteValue_finset_sum_le (v i) Finset.univ
        (fun j => if j = i then a j * (e j - 1) else a j * e j)
  have hterms_le :
      (∑ j, v i (if j = i then a j * (e j - 1) else a j * e j)) ≤
        ∑ _j : ι, δ := by
    refine Finset.sum_le_sum ?_
    intro j _
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, (v i).map_mul]
      exact le_of_lt (hdiag i)
    · rw [ite_eq_right hji, (v i).map_mul]
      exact le_of_lt (hoff i j hji)
  have hsum_bound :
      (∑ j, v i (if j = i then a j * (e j - 1) else a j * e j)) < ε := by
    calc
      (∑ j, v i (if j = i then a j * (e j - 1) else a j * e j))
          ≤ ∑ _j : ι, δ := hterms_le
      _ = (Fintype.card ι : ℝ) * δ := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ < ε := hεδ
  calc
    v i (x - a i)
        = v i ((∑ j, a j * e j) - a i) := by rfl
    _ = v i (∑ j, if j = i then a j * (e j - 1) else a j * e j) := by
            rw [absoluteValueApproximation_sum_sub a e i]
    _ ≤ ∑ j, v i (if j = i then a j * (e j - 1) else a j * e j) := hsum_le
    _ < ε := hsum_bound

/-- A single positive precision small enough after multiplication by all finitely
many coefficients appearing in the weak approximation theorem. -/
theorem absoluteValueApproximation_exists_coefficient_precision
    {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : ι → AbsoluteValue K ℝ) (a : ι → K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, v i (a j) * η < δ := by
  classical
  let C : ℝ := ∑ i : ι, ∑ j : ι, v i (a j)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => (v i).nonneg (a j)
  let η : ℝ := δ / (C + 1)
  have hC_add_pos : 0 < C + 1 := by linarith
  have hη_pos : 0 < η := by
    dsimp [η]
    exact div_pos hδ hC_add_pos
  have hC_mul_eta_lt : C * η < δ := by
    have hC_div_lt_one : C / (C + 1) < 1 := by
      exact (div_lt_one hC_add_pos).mpr (by linarith)
    calc
      C * η = δ * (C / (C + 1)) := by
        dsimp [η]
        ring
      _ < δ * 1 := mul_lt_mul_of_pos_left hC_div_lt_one hδ
      _ = δ := by ring
  refine ⟨η, hη_pos, ?_⟩
  intro i j
  have hcoeff_le_inner : v i (a j) ≤ ∑ k : ι, v i (a k) :=
    Finset.single_le_sum
      (fun k _ => (v i).nonneg (a k)) (Finset.mem_univ j)
  have hinner_nonneg :
      ∀ k : ι, 0 ≤ ∑ l : ι, v k (a l) := by
    intro k
    exact Finset.sum_nonneg fun l _ => (v k).nonneg (a l)
  have hinner_le_C : (∑ l : ι, v i (a l)) ≤ C := by
    dsimp [C]
    exact Finset.single_le_sum
      (fun k _ => hinner_nonneg k) (Finset.mem_univ i)
  have hcoeff_le_C : v i (a j) ≤ C :=
    hcoeff_le_inner.trans hinner_le_C
  exact
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hcoeff_le_C (le_of_lt hη_pos))
      hC_mul_eta_lt

/-- The weak approximation theorem, Approximation Theorem for a finite family of pairwise
inequivalent nontrivial absolute values. -/
theorem absoluteValueApproximation
    {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (v : ι → AbsoluteValue K ℝ)
    (hnontrivial : ∀ i, ¬ TrivialAbsoluteValue (v i))
    (hinequiv : Pairwise fun i j => ¬ EquivalentAbsoluteValues (v i) (v j))
    (a : ι → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, ∀ i, v i (x - a i) < ε := by
  classical
  let δ : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
  have hcard_add_pos : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact div_pos hε hcard_add_pos
  have hεδ : (Fintype.card ι : ℝ) * δ < ε := by
    have hcard_div_lt_one :
        (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) < 1 := by
      exact (div_lt_one hcard_add_pos).mpr (by linarith)
    calc
      (Fintype.card ι : ℝ) * δ =
          ε * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by
        dsimp [δ]
        ring
      _ < ε * 1 := mul_lt_mul_of_pos_left hcard_div_lt_one hε
      _ = ε := by ring
  obtain ⟨η, hη_pos, hη⟩ :=
    absoluteValueApproximation_exists_coefficient_precision (v := v) (a := a) hδ_pos
  obtain ⟨e, he⟩ :=
    absoluteValueApproximation_exists_bump_family
      (v := v) hnontrivial hinequiv (ε := η) hη_pos
  exact
    absoluteValueApproximation_from_weighted_bump_family
      (v := v) (a := a) (e := e) hεδ
      (fun i => by
        have hmul_le :
            v i (a i) * v i (e i - 1) ≤ v i (a i) * η :=
          mul_le_mul_of_nonneg_left (le_of_lt (he i).1) ((v i).nonneg (a i))
        exact lt_of_le_of_lt hmul_le (hη i i))
      (fun i j hji => by
        have hsmall : v i (e j) < η := (he j).2 i (Ne.symm hji)
        have hmul_le :
            v i (a j) * v i (e j) ≤ v i (a j) * η :=
          mul_le_mul_of_nonneg_left (le_of_lt hsmall) ((v i).nonneg (a j))
        exact lt_of_le_of_lt hmul_le (hη i j))

/-- The archimedean/nonarchimedean dichotomy: a valuation is nonarchimedean when its values on the
natural numbers are bounded. -/
def NonarchimedeanAbsoluteValue {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, v (n : K) ≤ C

/-- The archimedean/nonarchimedean dichotomy: archimedean valuations are those which are not
nonarchimedean in the boundedness-on-integers sense. -/
def ArchimedeanAbsoluteValue {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) : Prop :=
  ¬ NonarchimedeanAbsoluteValue v

/-- The strong triangle inequality appearing in the boundedness characterization of nonarchimedean absolute values. -/
def StrongTriangle {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  ∀ x y : K, v (x + y) ≤ max (v x) (v y)

/-- The archimedean/nonarchimedean dichotomy, unfolded. -/
theorem nonarchimedean_iff_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    NonarchimedeanAbsoluteValue v ↔ ∃ C : ℝ, ∀ n : ℕ, v (n : K) ≤ C :=
  Iff.rfl

/-- The archimedean/nonarchimedean dichotomy, archimedean case unfolded. -/
theorem archimedean_iff_not_nonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    ArchimedeanAbsoluteValue v ↔ ¬ NonarchimedeanAbsoluteValue v :=
  Iff.rfl

/-- The boundedness characterization of nonarchimedean absolute values, strong triangle inequality as mathlib's
`IsNonarchimedean` predicate. -/
theorem strong_triangle_iff_isNonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    StrongTriangle v ↔ IsNonarchimedean (v : K → ℝ) :=
  Iff.rfl

/-- The easy direction of the boundedness characterization of nonarchimedean absolute values: the strong triangle inequality
bounds the values of the natural numbers by `1`. -/
theorem nat_le_one_of_strong_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hstrong : StrongTriangle v) (n : ℕ) :
    v (n : K) ≤ 1 := by
  exact ((strong_triangle_iff_isNonarchimedean v).mp hstrong).apply_natCast_le_one
    (by simp) (by simp)

/-- The easy direction of the boundedness characterization of nonarchimedean absolute values: a valuation satisfying the strong
triangle inequality is nonarchimedean in the boundedness-on-integers sense. -/
theorem nonarchimedean_of_strong_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hstrong : StrongTriangle v) :
    NonarchimedeanAbsoluteValue v :=
  ⟨1, nat_le_one_of_strong_triangle v hstrong⟩

/-- In the boundedness characterization of nonarchimedean absolute values, any bound for the values of the natural numbers is at
least `1`. -/
theorem nat_bound_ge_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) :
    1 ≤ C := by
  simpa using hC 1

/-- The binomial-estimate step in the proof of the boundedness characterization of nonarchimedean absolute values: boundedness
of the values of natural numbers gives a polynomial factor in the estimate for
`(x + y)^n`. -/
theorem add_pow_le_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) (x y : K) (n : ℕ) :
    v ((x + y) ^ n) ≤
      ((n + 1 : ℕ) : ℝ) * C * (max (v x) (v y)) ^ n := by
  classical
  let M : ℝ := max (v x) (v y)
  have hC_nonneg : 0 ≤ C :=
    (zero_le_one : (0 : ℝ) ≤ 1).trans
      (nat_bound_ge_one v hC)
  have hM_nonneg : 0 ≤ M :=
    (v.nonneg x).trans (le_max_left (v x) (v y))
  have hsum_le :
      v ((Finset.range (n + 1)).sum
          (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))) ≤
        (Finset.range (n + 1)).sum
          (fun m => v (x ^ m * y ^ (n - m) * (n.choose m : K))) :=
    absoluteValue_finset_sum_le v (Finset.range (n + 1))
      (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))
  have hterm :
      ∀ m ∈ Finset.range (n + 1),
        v (x ^ m * y ^ (n - m) * (n.choose m : K)) ≤ C * M ^ n := by
    intro m hm
    have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hxpow : v (x ^ m) ≤ M ^ m := by
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg x) (le_max_left (v x) (v y)) m
    have hypow : v (y ^ (n - m)) ≤ M ^ (n - m) := by
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg y) (le_max_right (v x) (v y)) (n - m)
    have hxy :
        v (x ^ m) * v (y ^ (n - m)) ≤ M ^ m * M ^ (n - m) :=
      mul_le_mul hxpow hypow (v.nonneg (y ^ (n - m))) (pow_nonneg hM_nonneg m)
    have hchoose : v ((n.choose m : ℕ) : K) ≤ C := hC (n.choose m)
    calc
      v (x ^ m * y ^ (n - m) * (n.choose m : K))
          = v (x ^ m) * v (y ^ (n - m)) * v ((n.choose m : ℕ) : K) := by
              rw [map_mul, map_mul]
      _ ≤ (M ^ m * M ^ (n - m)) * C := by
              exact mul_le_mul hxy hchoose
                (v.nonneg ((n.choose m : ℕ) : K))
                (mul_nonneg (pow_nonneg hM_nonneg m)
                  (pow_nonneg hM_nonneg (n - m)))
      _ = C * M ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hmle]
              ring
  calc
    v ((x + y) ^ n)
        = v ((Finset.range (n + 1)).sum
            (fun m => x ^ m * y ^ (n - m) * (n.choose m : K))) := by
            rw [add_pow]
    _ ≤ (Finset.range (n + 1)).sum
          (fun m => v (x ^ m * y ^ (n - m) * (n.choose m : K))) := hsum_le
    _ ≤ (Finset.range (n + 1)).sum (fun _m => C * M ^ n) :=
          Finset.sum_le_sum hterm
    _ = ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- The real-variable limit used at the end of the boundedness characterization of nonarchimedean absolute values: after taking
`n`-th roots, the polynomial factor `(n+1)C` disappears. -/
theorem tendsto_linear_bound_rpow_inv
    {C : ℝ} (hC : 0 < C) :
    Tendsto
      (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)))
      atTop (𝓝 1) := by
  have hCroot :
      Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ => C ^ t) 0 :=
      Real.continuousAt_const_rpow hC.ne'
    have hzero : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    change Tendsto
      ((fun t : ℝ => C ^ t) ∘ fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 1)
    simpa only [Real.rpow_zero] using hcont.tendsto.comp hzero
  have hshiftReal :
      Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / (1 * x + (-1)))) atTop (𝓝 1) :=
    tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one
  have hshiftNat :
      Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ ((n : ℝ)⁻¹)))
        atTop (𝓝 1) := by
    have hnatshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    refine (hshiftReal.comp hnatshift).congr' ?_
    exact Eventually.of_forall fun n => by
      simp [Nat.cast_add, Nat.cast_one, one_div, add_assoc]
  have htarget :
      Tendsto
        (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)))
        atTop (𝓝 (1 * 1)) := by
    refine (hshiftNat.mul hCroot).congr' ?_
    exact Eventually.of_forall fun n => by
      have hn_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul :=
        (Real.mul_rpow (z := ((n : ℝ)⁻¹)) hn_nonneg (le_of_lt hC)).symm
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  simpa using htarget

/-- The root form of the binomial estimate in the boundedness characterization of nonarchimedean absolute values. -/
theorem add_le_root_bound_of_bounded_nat
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {C : ℝ}
    (hC : ∀ n : ℕ, v (n : K) ≤ C) (x y : K)
    {n : ℕ} (hn : n ≠ 0) :
    v (x + y) ≤
      ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) *
        max (v x) (v y) := by
  classical
  let M : ℝ := max (v x) (v y)
  have hC_pos : 0 < C :=
    zero_lt_one.trans_le (nat_bound_ge_one v hC)
  have hM_nonneg : 0 ≤ M :=
    (v.nonneg x).trans (le_max_left (v x) (v y))
  by_cases hMzero : M = 0
  · have hx_le_zero : v x ≤ 0 := by
      simpa [M, hMzero] using (le_max_left (v x) (v y))
    have hy_le_zero : v y ≤ 0 := by
      simpa [M, hMzero] using (le_max_right (v x) (v y))
    have hxzero : x = 0 := (v.eq_zero).mp (le_antisymm hx_le_zero (v.nonneg x))
    have hyzero : y = 0 := (v.eq_zero).mp (le_antisymm hy_le_zero (v.nonneg y))
    simp [hxzero, hyzero]
  · have hpow :
        (v (x + y)) ^ n ≤ ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
      simpa [map_pow, M] using
        add_pow_le_of_bounded_nat v hC x y n
    have hright_nonneg :
        0 ≤ ((n + 1 : ℕ) : ℝ) * C * M ^ n := by
      exact mul_nonneg
        (mul_nonneg (by positivity) (le_of_lt hC_pos))
        (pow_nonneg hM_nonneg n)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hroot :
        v (x + y) ≤
          (((n + 1 : ℕ) : ℝ) * C * M ^ n) ^ ((n : ℝ)⁻¹) := by
      rw [Real.le_rpow_inv_iff_of_pos (v.nonneg (x + y)) hright_nonneg hn_pos]
      simpa [Real.rpow_natCast] using hpow
    calc
      v (x + y)
          ≤ (((n + 1 : ℕ) : ℝ) * C * M ^ n) ^ ((n : ℝ)⁻¹) := hroot
      _ = ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M := by
            have hcoef_nonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * C :=
              mul_nonneg (by positivity) (le_of_lt hC_pos)
            rw [Real.mul_rpow hcoef_nonneg (pow_nonneg hM_nonneg n)]
            rw [Real.pow_rpow_inv_natCast hM_nonneg hn]
      _ = ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) *
            max (v x) (v y) := by
            rfl

/-- The converse direction of the boundedness characterization of nonarchimedean absolute values: a bounded-on-integers
valuation satisfies the strong triangle inequality. -/
theorem strong_triangle_of_nonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : NonarchimedeanAbsoluteValue v) :
    StrongTriangle v := by
  rcases hnonarch with ⟨C, hC⟩
  have hC_pos : 0 < C :=
    zero_lt_one.trans_le (nat_bound_ge_one v hC)
  intro x y
  let M : ℝ := max (v x) (v y)
  have hlim :
      Tendsto
        (fun n : ℕ =>
          ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M)
        atTop (𝓝 M) := by
    simpa using
      (tendsto_linear_bound_rpow_inv hC_pos).mul
        (tendsto_const_nhds (x := M))
  have heventually :
      ∀ᶠ n : ℕ in atTop,
        v (x + y) ≤
          ((((n + 1 : ℕ) : ℝ) * C) ^ ((n : ℝ)⁻¹)) * M := by
    refine eventually_atTop.2 ⟨1, ?_⟩
    intro n hn
    exact add_le_root_bound_of_bounded_nat
      (v := v) hC x y (n := n) (by omega)
  have hle :
      v (x + y) ≤ M :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim heventually
  simpa [M, StrongTriangle] using hle

/-- The boundedness characterization of nonarchimedean absolute values: the boundedness definition of nonarchimedean is
equivalent to the strong triangle inequality. -/
theorem nonarchimedean_iff_strong_triangle
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    NonarchimedeanAbsoluteValue v ↔ StrongTriangle v :=
  ⟨strong_triangle_of_nonarchimedean v,
    nonarchimedean_of_strong_triangle v⟩

/-- A consequence of the boundedness characterization: unequal values force equality in the strong triangle inequality. -/
theorem strong_triangle_eq_max_of_ne
    {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hstrong : StrongTriangle v)
    {x y : K} (hxy : v x ≠ v y) :
    v (x + y) = max (v x) (v y) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hy_le : v y ≤ v (x + y) := by
      have hbase : v y ≤ max (v (x + y)) (v x) := by
        calc
          v y = v ((x + y) + -x) := by ring_nf
          _ ≤ max (v (x + y)) (v (-x)) := hstrong (x + y) (-x)
          _ = max (v (x + y)) (v x) := by rw [AbsoluteValue.map_neg]
      by_contra hnot
      exact (not_lt_of_ge hbase) (max_lt (lt_of_not_ge hnot) hlt)
    apply le_antisymm
    · simpa [max_eq_right (le_of_lt hlt)] using hstrong x y
    · simpa [max_eq_right (le_of_lt hlt)] using hy_le
  · have hx_le : v x ≤ v (x + y) := by
      have hbase : v x ≤ max (v (x + y)) (v y) := by
        calc
          v x = v ((x + y) + -y) := by ring_nf
          _ ≤ max (v (x + y)) (v (-y)) := hstrong (x + y) (-y)
          _ = max (v (x + y)) (v y) := by rw [AbsoluteValue.map_neg]
      by_contra hnot
      exact (not_lt_of_ge hbase) (max_lt (lt_of_not_ge hnot) hgt)
    apply le_antisymm
    · simpa [max_eq_left (le_of_lt hgt)] using hstrong x y
    · simpa [max_eq_left (le_of_lt hgt)] using hx_le

/-- Ostrowski's classification of absolute values on `ℚ`, stated with the canonical
equivalence relation and with the trivial absolute value excluded.
The classification itself is mathlib's `Rat.AbsoluteValue.equiv_real_or_padic`;
this theorem only translates the equivalence predicate. -/
theorem rat_equivalent_real_or_padic
    (v : AbsoluteValue ℚ ℝ) (hnontrivial : ¬ TrivialAbsoluteValue v) :
    EquivalentAbsoluteValues v Rat.AbsoluteValue.real ∨
      ∃! p : ℕ, ∃ (_ : Fact p.Prime),
        EquivalentAbsoluteValues v (Rat.AbsoluteValue.padic p) := by
  have hv : v.IsNontrivial :=
    (not_trivialAbsoluteValue_iff_isNontrivial v).mp hnontrivial
  rcases Rat.AbsoluteValue.equiv_real_or_padic v hv with hreal | hpadic
  · exact .inl (equivalentAbsoluteValues_of_isEquiv hreal)
  · refine .inr ?_
    rcases hpadic with ⟨p, hp, hpuniq⟩
    refine ⟨p, ?_, ?_⟩
    · rcases hp with ⟨hpPrime, hpEquiv⟩
      exact
        ⟨hpPrime,
          equivalentAbsoluteValues_of_isEquiv hpEquiv⟩
    · intro q hq
      rcases hq with ⟨hqPrime, hqEquiv⟩
      exact
        hpuniq q
          ⟨hqPrime,
            isEquiv_of_equivalentAbsoluteValues hqEquiv⟩

end Valuations
end LubinTate

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.Theory.ExponentialValuations
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-! Provides the public declarations in the `ValuationTheory.AbsoluteValue.Theory.ExponentialValuations` Lean module. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LubinTate
namespace Valuations

/-- The additive exponential valuation with value `∞` at zero. -/
structure ExponentialValuation (K : Type*) [Field K] where
  /-- The value map into `ℝ ∪ {∞}`. -/
  toFun : K → WithTop ℝ
  /-- Exactly zero has value `∞`. -/
  eq_top_iff : ∀ x, toFun x = ⊤ ↔ x = 0
  /-- Multiplication becomes addition of values. -/
  map_mul : ∀ x y, toFun (x * y) = toFun x + toFun y
  /-- The nonarchimedean inequality in additive form. -/
  add_le_min : ∀ x y, min (toFun x) (toFun y) ≤ toFun (x + y)

/-- Coerce an exponential valuation to its function. -/
instance exponentialValuationCoeFun {K : Type*} [Field K] :
    CoeFun (ExponentialValuation K) (fun _ => K → WithTop ℝ) where
  coe v := v.toFun

/-- The trivial exponential valuation: every nonzero element has value `0`. -/
def TrivialExponentialValuation {K : Type*} [Field K]
    (v : ExponentialValuation K) : Prop :=
  ∀ x : K, x ≠ 0 → v x = 0

/-- Equivalence of exponential valuations by multiplication by a positive real scalar. -/
def EquivalentExponentialValuations {K : Type*} [Field K]
    (v w : ExponentialValuation K) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ x : K, x ≠ 0 → ∃ r : ℝ,
    w x = (r : WithTop ℝ) ∧ v x = ((s * r : ℝ) : WithTop ℝ)

/-- A multiplicative absolute value associated to an exponential valuation by `|x| = q^{-v(x)}`. -/
def AssociatedAbsoluteValue {K : Type*} [Field K]
    (v : ExponentialValuation K) (q : ℝ) (abv : AbsoluteValue K ℝ) : Prop :=
  1 < q ∧ ∀ x : K, x ≠ 0 → ∃ r : ℝ,
    v x = (r : WithTop ℝ) ∧ abv x = Real.rpow q (-r)

/-- The valuation ring `{x | v(x) ≥ 0}` attached to an exponential valuation. -/
def exponentialValuationRing {K : Type*} [Field K]
    (v : ExponentialValuation K) : Set K :=
  {x | (0 : WithTop ℝ) ≤ v x}

/-- Nonzero elements have finite value for a exponential valuation. -/
theorem exponentialValuation_ne_top_of_ne_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : x ≠ 0) :
    v x ≠ ⊤ := by
  intro htop
  exact hx ((v.eq_top_iff x).mp htop)

/-- A nonzero element has a real-valued exponential valuation. -/
theorem exponentialValuation_exists_real_of_ne_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : x ≠ 0) :
    ∃ r : ℝ, v x = (r : WithTop ℝ) := by
  rcases WithTop.ne_top_iff_exists.mp
      (exponentialValuation_ne_top_of_ne_zero v hx) with ⟨r, hr⟩
  exact ⟨r, hr.symm⟩

/-- The value of `1` is `0` for a exponential valuation. -/
@[simp]
theorem exponentialValuation_one {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    v (1 : K) = 0 := by
  obtain ⟨r, hr⟩ :=
    exponentialValuation_exists_real_of_ne_zero v (one_ne_zero : (1 : K) ≠ 0)
  have hmul := v.map_mul (1 : K) (1 : K)
  rw [one_mul, hr] at hmul
  have hmul_real : r = r + r :=
    WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hmul)
  have hr0 : r = 0 := by linarith
  simp [hr, hr0]

/-- The value of `-1` is `0` for a exponential valuation. -/
@[simp]
theorem exponentialValuation_neg_one {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    v (-1 : K) = 0 := by
  obtain ⟨r, hr⟩ :=
    exponentialValuation_exists_real_of_ne_zero v
      (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))
  have hmul := v.map_mul (-1 : K) (-1 : K)
  have hsq : (-1 : K) * (-1 : K) = 1 := by ring
  rw [hsq, exponentialValuation_one v, hr] at hmul
  have hmul_real : (0 : ℝ) = r + r :=
    WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hmul)
  have hr0 : r = 0 := by linarith
  simp [hr, hr0]

/-- Negation does not change a exponential valuation. -/
@[simp]
theorem exponentialValuation_neg {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    v (-x) = v x := by
  rw [← neg_one_mul, v.map_mul, exponentialValuation_neg_one, zero_add]

/-- An element of value zero is nonzero. -/
theorem exponentialValuation_ne_zero_of_value_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : v x = 0) :
    x ≠ 0 := by
  intro hzero
  have htop : v x = ⊤ := (v.eq_top_iff x).mpr hzero
  rw [hx] at htop
  simp at htop

/-- The inverse of a value-zero element again has value zero. -/
theorem exponentialValuation_inv_of_value_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : v x = 0) :
    v x⁻¹ = 0 := by
  have hx0 : x ≠ 0 := exponentialValuation_ne_zero_of_value_eq_zero v hx
  have hmul := v.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx0, exponentialValuation_one v, hx] at hmul
  simpa using hmul.symm

/-- Finite inverse-value formula for a exponential valuation. -/
theorem exponentialValuation_inv_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : K} (hx : x ≠ 0) {r : ℝ}
    (hval : v x = (r : WithTop ℝ)) :
    v x⁻¹ = ((-r : ℝ) : WithTop ℝ) := by
  obtain ⟨s, hs⟩ :=
    exponentialValuation_exists_real_of_ne_zero v (inv_ne_zero hx)
  have hmul := v.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, exponentialValuation_one v, hval, hs] at hmul
  have hmul_real : (0 : ℝ) = r + s :=
    WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hmul)
  have hs_eq : s = -r := by
    linarith
  simp [hs, hs_eq]

/-- The set `{x | 0 ≤ v x}` is a subring. -/
def exponentialValuationSubring {K : Type*} [Field K]
    (v : ExponentialValuation K) : Subring K where
  carrier := exponentialValuationRing v
  zero_mem' := by
    change (0 : WithTop ℝ) ≤ v (0 : K)
    rw [(v.eq_top_iff 0).mpr rfl]
    simp
  one_mem' := by
    change (0 : WithTop ℝ) ≤ v (1 : K)
    simp
  add_mem' := by
    intro x y hx hy
    change (0 : WithTop ℝ) ≤ v (x + y)
    exact (le_min hx hy).trans (v.add_le_min x y)
  neg_mem' := by
    intro x hx
    change (0 : WithTop ℝ) ≤ v x at hx
    change (0 : WithTop ℝ) ≤ v (-x)
    simpa using hx
  mul_mem' := by
    intro x y hx hy
    change (0 : WithTop ℝ) ≤ v (x * y)
    rw [v.map_mul]
    exact add_nonneg hx hy

/-- Membership in the exponential-valuation subring is exactly the defining
condition `0 ≤ v x`. -/
theorem mem_exponentialValuationSubring_iff {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationSubring v ↔ (0 : WithTop ℝ) ≤ v x :=
  Iff.rfl

/-- Every element of the field or its inverse lies in the exponential-valuation ring. -/
theorem exponentialValuationRing_mem_or_inv_mem {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationRing v ∨ x⁻¹ ∈ exponentialValuationRing v := by
  by_cases hx : x = 0
  · left
    subst x
    change (0 : WithTop ℝ) ≤ v (0 : K)
    rw [(v.eq_top_iff 0).mpr rfl]
    simp
  · obtain ⟨r, hr⟩ := exponentialValuation_exists_real_of_ne_zero v hx
    by_cases hr_nonneg : 0 ≤ r
    · left
      change (0 : WithTop ℝ) ≤ v x
      rw [hr]
      exact WithTop.coe_le_coe.mpr hr_nonneg
    · right
      have hneg_nonneg : 0 ≤ -r := by
        linarith
      change (0 : WithTop ℝ) ≤ v x⁻¹
      rw [exponentialValuation_inv_value v hx hr]
      exact WithTop.coe_le_coe.mpr hneg_nonneg

/-- The absolute values subring satisfies mathlib's valuation-subring
membership alternative. -/
theorem exponentialValuationSubring_mem_or_inv_mem {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationSubring v ∨
      x⁻¹ ∈ exponentialValuationSubring v := by
  simpa [exponentialValuationSubring] using
    exponentialValuationRing_mem_or_inv_mem v x

/-- The exponential-valuation ring, bundled as mathlib's `ValuationSubring`. -/
def exponentialValuationSubringAsValuationSubring
    {K : Type*} [Field K] (v : ExponentialValuation K) :
    ValuationSubring K :=
  ValuationSubring.ofSubring (exponentialValuationSubring v)
    (exponentialValuationSubring_mem_or_inv_mem v)

/-- Membership in the bundled mathlib valuation subring is the defining condition
`0 ≤ v x`. -/
theorem mem_exponentialValuationSubringAsValuationSubring_iff
    {K : Type*} [Field K] (v : ExponentialValuation K) (x : K) :
    x ∈ exponentialValuationSubringAsValuationSubring v ↔
      (0 : WithTop ℝ) ≤ v x :=
  Iff.rfl

/-- The unit set `{x | v(x) = 0}` attached to an exponential valuation. -/
def exponentialUnitSet {K : Type*} [Field K]
    (v : ExponentialValuation K) : Set K :=
  {x | v x = 0}

/-- The maximal ideal `{x | v(x) > 0}` attached to an exponential valuation. -/
def exponentialMaxIdealSet {K : Type*} [Field K]
    (v : ExponentialValuation K) : Set K :=
  {x | (0 : WithTop ℝ) < v x}

/-- Equivalent exponential valuations have the same nonnegative elements. -/
theorem equivalentExponentialValuations_value_nonneg_iff
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) (x : K) :
    (0 : WithTop ℝ) ≤ v x ↔ (0 : WithTop ℝ) ≤ w x := by
  rcases hequiv with ⟨s, hs_pos, hscale⟩
  by_cases hx : x = 0
  · subst x
    simp [(v.eq_top_iff 0).mpr rfl, (w.eq_top_iff 0).mpr rfl]
  · rcases hscale x hx with ⟨r, hw, hv⟩
    constructor
    · intro hv_nonneg
      have hsr_nonneg : 0 ≤ s * r := by
        have hwt :
            ((0 : ℝ) : WithTop ℝ) ≤ ((s * r : ℝ) : WithTop ℝ) := by
          simpa [hv] using hv_nonneg
        exact WithTop.coe_le_coe.mp hwt
      have hr_nonneg : 0 ≤ r :=
        nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hsr_nonneg) hs_pos
      have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr hr_nonneg
      simpa [hw] using hwt
    · intro hw_nonneg
      have hr_nonneg : 0 ≤ r := by
        have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) := by
          simpa [hw] using hw_nonneg
        exact WithTop.coe_le_coe.mp hwt
      have hsr_nonneg : 0 ≤ s * r :=
        mul_nonneg (le_of_lt hs_pos) hr_nonneg
      have hwt :
          ((0 : ℝ) : WithTop ℝ) ≤ ((s * r : ℝ) : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr hsr_nonneg
      simpa [hv] using hwt

/-- Equivalent exponential valuations have the same value-zero elements. -/
theorem equivalentExponentialValuations_value_eq_zero_iff
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) (x : K) :
    v x = 0 ↔ w x = 0 := by
  rcases hequiv with ⟨s, hs_pos, hscale⟩
  by_cases hx : x = 0
  · subst x
    simp [(v.eq_top_iff 0).mpr rfl, (w.eq_top_iff 0).mpr rfl]
  · rcases hscale x hx with ⟨r, hw, hv⟩
    constructor
    · intro hv_zero
      have hsr_zero : s * r = 0 := by
        exact WithTop.coe_eq_coe.mp (by simpa [hv] using hv_zero)
      have hr_zero : r = 0 :=
        (mul_eq_zero.mp hsr_zero).resolve_left hs_pos.ne'
      simp [hw, hr_zero]
    · intro hw_zero
      have hr_zero : r = 0 := by
        exact WithTop.coe_eq_coe.mp (by simpa [hw] using hw_zero)
      simp [hv, hr_zero]

/-- Equivalent exponential valuations have the same positive-value elements. -/
theorem equivalentExponentialValuations_value_pos_iff
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) (x : K) :
    (0 : WithTop ℝ) < v x ↔ (0 : WithTop ℝ) < w x := by
  constructor
  · intro hv_pos
    have hw_nonneg :
        (0 : WithTop ℝ) ≤ w x :=
      (equivalentExponentialValuations_value_nonneg_iff hequiv x).mp
        (le_of_lt hv_pos)
    have hw_ne_zero : w x ≠ 0 := by
      intro hw_zero
      have hv_zero :
          v x = 0 :=
        (equivalentExponentialValuations_value_eq_zero_iff hequiv x).mpr
          hw_zero
      exact (ne_of_gt hv_pos) hv_zero
    exact lt_of_le_of_ne hw_nonneg (Ne.symm hw_ne_zero)
  · intro hw_pos
    have hv_nonneg :
        (0 : WithTop ℝ) ≤ v x :=
      (equivalentExponentialValuations_value_nonneg_iff hequiv x).mpr
        (le_of_lt hw_pos)
    have hv_ne_zero : v x ≠ 0 := by
      intro hv_zero
      have hw_zero :
          w x = 0 :=
        (equivalentExponentialValuations_value_eq_zero_iff hequiv x).mp
          hv_zero
      exact (ne_of_gt hw_pos) hw_zero
    exact lt_of_le_of_ne hv_nonneg (Ne.symm hv_ne_zero)

/-- Equivalent exponential valuations have the same exponential-valuation ring. -/
theorem equivalentExponentialValuations_ring_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialValuationRing v = exponentialValuationRing w := by
  ext x
  exact equivalentExponentialValuations_value_nonneg_iff hequiv x

/-- Equivalent exponential valuations have the same bundled valuation subring. -/
theorem equivalentExponentialValuations_subring_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialValuationSubring v = exponentialValuationSubring w := by
  ext x
  exact equivalentExponentialValuations_value_nonneg_iff hequiv x

/-- Equivalent exponential valuations define the same mathlib valuation
subring. -/
theorem equivalentExponentialValuations_valuationSubring_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialValuationSubringAsValuationSubring v =
      exponentialValuationSubringAsValuationSubring w := by
  ext x
  exact equivalentExponentialValuations_value_nonneg_iff hequiv x

/-- Equivalent exponential valuations have the same unit set. -/
theorem equivalentExponentialValuations_unitSet_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialUnitSet v = exponentialUnitSet w := by
  ext x
  exact equivalentExponentialValuations_value_eq_zero_iff hequiv x

/-- Equivalent exponential valuations have the same positive-value ideal set. -/
theorem equivalentExponentialValuations_maxIdealSet_eq
    {K : Type*} [Field K] {v w : ExponentialValuation K}
    (hequiv : EquivalentExponentialValuations v w) :
    exponentialMaxIdealSet v = exponentialMaxIdealSet w := by
  ext x
  exact equivalentExponentialValuations_value_pos_iff hequiv x

/-- For an associated multiplicative absolute value, `|x| ≤ 1` is the same as
the exponential value being nonnegative. -/
theorem associatedAbsoluteValue_le_one_iff
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) {x : K} (hx : x ≠ 0) :
    abv x ≤ 1 ↔ (0 : WithTop ℝ) ≤ v x := by
  rcases hassoc.2 x hx with ⟨r, hval, habv⟩
  have hq : 1 < q := hassoc.1
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_not_le_one : ¬ q ≤ 1 := not_le.mpr hq
  constructor
  · intro habv_le
    have hpow : q ^ (-r) ≤ 1 := by
      simpa [habv] using habv_le
    have hneg_nonpos : -r ≤ 0 := by
      rcases (Real.rpow_le_one_iff_of_pos hq_pos).mp hpow with hcase | hcase
      · exact hcase.2
      · exact (hq_not_le_one hcase.1).elim
    have hr_nonneg : 0 ≤ r := by linarith
    have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) :=
      WithTop.coe_le_coe.mpr hr_nonneg
    simpa [hval] using hwt
  · intro hval_nonneg
    have hr_nonneg : 0 ≤ r := by
      have hwt : ((0 : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) := by
        simpa [hval] using hval_nonneg
      exact WithTop.coe_le_coe.mp hwt
    have hneg_nonpos : -r ≤ 0 := by linarith
    have hpow : q ^ (-r) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hq) hneg_nonpos
    simpa [habv] using hpow

/-- For an associated multiplicative absolute value, `|x| < 1` is the same as
the exponential value being positive. -/
theorem associatedAbsoluteValue_lt_one_iff
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) {x : K} (hx : x ≠ 0) :
    abv x < 1 ↔ (0 : WithTop ℝ) < v x := by
  rcases hassoc.2 x hx with ⟨r, hval, habv⟩
  have hq : 1 < q := hassoc.1
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq_not_lt_one : ¬ q < 1 := not_lt.mpr (le_of_lt hq)
  constructor
  · intro habv_lt
    have hpow : q ^ (-r) < 1 := by
      simpa [habv] using habv_lt
    have hneg_neg : -r < 0 := by
      rcases (Real.rpow_lt_one_iff_of_pos hq_pos).mp hpow with hcase | hcase
      · exact hcase.2
      · exact (hq_not_lt_one hcase.1).elim
    have hr_pos : 0 < r := by linarith
    have hwt : ((0 : ℝ) : WithTop ℝ) < (r : WithTop ℝ) :=
      WithTop.coe_lt_coe.mpr hr_pos
    simpa [hval] using hwt
  · intro hval_pos
    have hr_pos : 0 < r := by
      have hwt : ((0 : ℝ) : WithTop ℝ) < (r : WithTop ℝ) := by
        simpa [hval] using hval_pos
      exact WithTop.coe_lt_coe.mp hwt
    have hneg_neg : -r < 0 := by linarith
    have hpow : q ^ (-r) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq hneg_neg
    simpa [habv] using hpow

/-- For an associated multiplicative absolute value, `|x| = 1` is the same as
the exponential value being zero. -/
theorem associatedAbsoluteValue_eq_one_iff
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) {x : K} (hx : x ≠ 0) :
    abv x = 1 ↔ v x = 0 := by
  constructor
  · intro habv_one
    have hle : (0 : WithTop ℝ) ≤ v x :=
      (associatedAbsoluteValue_le_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).mp
        (le_of_eq habv_one)
    have hnlt : ¬ (0 : WithTop ℝ) < v x := by
      intro hvpos
      have habv_lt :
          abv x < 1 :=
        (associatedAbsoluteValue_lt_one_iff
          (v := v) (q := q) (abv := abv) hassoc hx).mpr hvpos
      exact (not_lt_of_ge (le_of_eq habv_one.symm)) habv_lt
    exact le_antisymm (le_of_not_gt hnlt) hle
  · intro hvzero
    have hle : abv x ≤ 1 :=
      (associatedAbsoluteValue_le_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).mpr
        (by simp [hvzero])
    have hnlt : ¬ abv x < 1 := by
      intro habv_lt
      have hvpos :
          (0 : WithTop ℝ) < v x :=
        (associatedAbsoluteValue_lt_one_iff
          (v := v) (q := q) (abv := abv) hassoc hx).mp habv_lt
      simp [hvzero] at hvpos
    exact le_antisymm hle (le_of_not_gt hnlt)

/-- The valuation ring of an exponential valuation is the closed unit ball for
any associated multiplicative absolute value. -/
theorem associatedAbsoluteValue_ring_eq_closed_unit_ball
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) :
    exponentialValuationRing v = {x : K | abv x ≤ 1} := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [exponentialValuationRing, (v.eq_top_iff 0).mpr rfl]
  · simpa [exponentialValuationRing] using
      (associatedAbsoluteValue_le_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).symm

/-- The zero-value unit set `{x | v x = 0}` is the unit sphere for any associated
multiplicative absolute value. -/
theorem associatedAbsoluteValue_unitSet_eq_unit_sphere
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) :
    exponentialUnitSet v = {x : K | abv x = 1} := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [exponentialUnitSet, (v.eq_top_iff 0).mpr rfl]
  · simpa [exponentialUnitSet] using
      (associatedAbsoluteValue_eq_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).symm

/-- The positive-value ideal of an exponential valuation is the open unit ball
for any associated multiplicative absolute value. -/
theorem associatedAbsoluteValue_maxIdealSet_eq_open_unit_ball
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv) :
    exponentialMaxIdealSet v = {x : K | abv x < 1} := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [exponentialMaxIdealSet, (v.eq_top_iff 0).mpr rfl]
  · simpa [exponentialMaxIdealSet] using
      (associatedAbsoluteValue_lt_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx).symm

/-- Elements of value zero lie in the valuation subring. -/
theorem exponentialUnitSet_subset_ring {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    exponentialUnitSet v ⊆ exponentialValuationRing v := by
  intro x hx
  change (0 : WithTop ℝ) ≤ v x
  rw [hx]

/-- Elements of positive value lie in the valuation subring. -/
theorem exponentialMaxIdealSet_subset_ring {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    exponentialMaxIdealSet v ⊆ exponentialValuationRing v := by
  intro x hx
  change (0 : WithTop ℝ) < v x at hx
  change (0 : WithTop ℝ) ≤ v x
  exact le_of_lt hx

/-- The positive-value elements form an ideal of the exponential-valuation ring. -/
def exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) : Ideal (exponentialValuationSubring v) where
  carrier := {x | (0 : WithTop ℝ) < v (x : K)}
  zero_mem' := by
    change (0 : WithTop ℝ) < v (0 : K)
    rw [(v.eq_top_iff 0).mpr rfl]
    simp
  add_mem' := by
    intro x y hx hy
    change (0 : WithTop ℝ) < v ((x + y : exponentialValuationSubring v) : K)
    have hmin : (0 : WithTop ℝ) < min (v (x : K)) (v (y : K)) :=
      lt_min hx hy
    exact lt_of_lt_of_le hmin (by simpa using v.add_le_min (x : K) (y : K))
  smul_mem' := by
    intro a x hx
    change (0 : WithTop ℝ) < v ((a : K) * (x : K))
    have ha : (0 : WithTop ℝ) ≤ v (a : K) := a.property
    rw [v.map_mul]
    have hx_le : v (x : K) ≤ v (a : K) + v (x : K) := by
      simpa [zero_add] using
        (add_le_add ha (le_rfl : v (x : K) ≤ v (x : K)))
    exact lt_of_lt_of_le hx hx_le

/-- Membership in the bundled positive-value ideal is the defining condition `0 < v x`. -/
theorem mem_exponentialMaxIdeal_iff {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : exponentialValuationSubring v) :
    x ∈ exponentialMaxIdeal v ↔ (0 : WithTop ℝ) < v (x : K) :=
  Iff.rfl

/-- The unit element is not in the positive-value ideal. -/
theorem one_not_mem_exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    (1 : exponentialValuationSubring v) ∉ exponentialMaxIdeal v := by
  change ¬ (0 : WithTop ℝ) < v (1 : K)
  simp

/-- Inside the valuation ring, not lying in the positive-value ideal is the same
as having value zero. -/
theorem not_mem_exponentialMaxIdeal_iff_value_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : exponentialValuationSubring v) :
    x ∉ exponentialMaxIdeal v ↔ v (x : K) = 0 := by
  constructor
  · intro hx
    change ¬ (0 : WithTop ℝ) < v (x : K) at hx
    exact le_antisymm (le_of_not_gt hx) x.property
  · intro hx
    change ¬ (0 : WithTop ℝ) < v (x : K)
    simp [hx]

/-- Value-zero elements of the valuation ring are units of that ring. -/
theorem isUnit_of_exponentialValuation_eq_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : v (x : K) = 0) :
    IsUnit x := by
  rw [Submonoid.isUnit_iff_and (S := exponentialValuationSubring v) (a := x)]
  constructor
  · exact exponentialValuation_ne_zero_of_value_eq_zero v hx
  · change (0 : WithTop ℝ) ≤ v ((x : K)⁻¹)
    simp [exponentialValuation_inv_of_value_eq_zero v hx]

/-- Units of the valuation ring have value zero. -/
theorem exponentialValuation_eq_zero_of_isUnit {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : IsUnit x) :
    v (x : K) = 0 := by
  have hx_inv :=
    (Submonoid.isUnit_iff_and (S := exponentialValuationSubring v) (a := x)).mp hx
  have hx_nonneg : (0 : WithTop ℝ) ≤ v (x : K) := x.property
  have hinv_nonneg : (0 : WithTop ℝ) ≤ v ((x : K)⁻¹) := hx_inv.2
  have hmul := v.map_mul (x : K) ((x : K)⁻¹)
  rw [mul_inv_cancel₀ hx_inv.1, exponentialValuation_one v] at hmul
  have hx_le_zero : v (x : K) ≤ 0 := by
    calc
      v (x : K) ≤ v (x : K) + v ((x : K)⁻¹) :=
        le_add_of_nonneg_right hinv_nonneg
      _ = 0 := hmul.symm
  exact le_antisymm hx_le_zero hx_nonneg

/-- A valuation-ring element outside the positive-value ideal is a unit. -/
theorem isUnit_of_not_mem_exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : x ∉ exponentialMaxIdeal v) :
    IsUnit x :=
  isUnit_of_exponentialValuation_eq_zero v
    ((not_mem_exponentialMaxIdeal_iff_value_eq_zero v x).mp hx)

/-- Units of the valuation ring do not lie in the positive-value ideal. -/
theorem not_mem_exponentialMaxIdeal_of_isUnit {K : Type*} [Field K]
    (v : ExponentialValuation K) {x : exponentialValuationSubring v}
    (hx : IsUnit x) :
    x ∉ exponentialMaxIdeal v := by
  have hzero : v (x : K) = 0 :=
    exponentialValuation_eq_zero_of_isUnit v hx
  change ¬ (0 : WithTop ℝ) < v (x : K)
  simp [hzero]

/-- In the valuation ring, the units are exactly the complement of the
positive-value ideal. -/
theorem isUnit_iff_not_mem_exponentialMaxIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) (x : exponentialValuationSubring v) :
    IsUnit x ↔ x ∉ exponentialMaxIdeal v := by
  constructor
  · exact not_mem_exponentialMaxIdeal_of_isUnit v
  · exact isUnit_of_not_mem_exponentialMaxIdeal v

/-- For an associated absolute value, the units of the valuation ring are
exactly the elements of absolute value `1`. -/
theorem associatedAbsoluteValue_isUnit_iff_eq_one
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {q : ℝ} {abv : AbsoluteValue K ℝ}
    (hassoc : AssociatedAbsoluteValue v q abv)
    (x : exponentialValuationSubring v) :
    IsUnit x ↔ abv (x : K) = 1 := by
  constructor
  · intro hx
    have hvzero : v (x : K) = 0 :=
      exponentialValuation_eq_zero_of_isUnit v hx
    have hx0 : (x : K) ≠ 0 :=
      exponentialValuation_ne_zero_of_value_eq_zero v hvzero
    exact
      (associatedAbsoluteValue_eq_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx0).mpr hvzero
  · intro habv_one
    have hx0 : (x : K) ≠ 0 := by
      intro hx_zero
      have hzero : abv (x : K) = 0 := by
        simp [hx_zero]
      rw [hzero] at habv_one
      norm_num at habv_one
    have hvzero : v (x : K) = 0 :=
      (associatedAbsoluteValue_eq_one_iff
        (v := v) (q := q) (abv := abv) hassoc hx0).mp habv_one
    exact isUnit_of_exponentialValuation_eq_zero v hvzero

/-- The positive-value ideal is maximal in the exponential-valuation ring. -/
theorem exponentialMaxIdeal_isMaximal {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    (exponentialMaxIdeal v).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · exact one_not_mem_exponentialMaxIdeal v
  · intro J x hIJ hx_not_mem hxJ
    exact (Ideal.eq_top_iff_one J).mp
      (J.eq_top_of_isUnit_mem hxJ
        ((isUnit_iff_not_mem_exponentialMaxIdeal v x).mpr hx_not_mem))

/-- The exponential-valuation ring is local. -/
instance exponentialValuationSubringIsLocalRing {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    IsLocalRing (exponentialValuationSubring v) :=
  IsLocalRing.of_nonunits_add fun x y hx hy => by
    have hx_mem : x ∈ exponentialMaxIdeal v := by
      by_contra hx_not_mem
      exact hx ((isUnit_iff_not_mem_exponentialMaxIdeal v x).mpr hx_not_mem)
    have hy_mem : y ∈ exponentialMaxIdeal v := by
      by_contra hy_not_mem
      exact hy ((isUnit_iff_not_mem_exponentialMaxIdeal v y).mpr hy_not_mem)
    have hxy_mem : x + y ∈ exponentialMaxIdeal v :=
      (exponentialMaxIdeal v).add_mem hx_mem hy_mem
    exact fun hxy_unit =>
      (not_mem_exponentialMaxIdeal_of_isUnit v hxy_unit) hxy_mem

/-- The positive-value ideal agrees with mathlib's maximal ideal of the
valuation ring. -/
theorem exponentialMaxIdeal_eq_maximalIdeal {K : Type*} [Field K]
    (v : ExponentialValuation K) :
    exponentialMaxIdeal v =
      IsLocalRing.maximalIdeal (exponentialValuationSubring v) :=
  IsLocalRing.eq_maximalIdeal (exponentialMaxIdeal_isMaximal v)

/-- A discrete exponential valuation has a positive generator for its value group. -/
def DiscreteExponentialValuation {K : Type*} [Field K]
    (v : ExponentialValuation K) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ x : K, x ≠ 0 → ∃ m : ℤ, v x = (((m : ℝ) * s : ℝ) : WithTop ℝ)) ∧
      ∃ π : K, v π = (s : WithTop ℝ)

/-- A normalized discrete exponential valuation has value group `ℤ`
and a prime element of value `1`.
-/
def NormalizedExponentialValuation {K : Type*} [Field K]
    (v : ExponentialValuation K) : Prop :=
  DiscreteExponentialValuation v ∧
    (∀ x : K, x ≠ 0 → ∃ m : ℤ, v x = ((m : ℝ) : WithTop ℝ)) ∧
      ∃ π : K, v π = (1 : WithTop ℝ)

/-- A prime element for a normalized exponential valuation. -/
def PrimeElementFor {K : Type*} [Field K]
    (v : ExponentialValuation K) (π : K) : Prop :=
  π ≠ 0 ∧ v π = (1 : WithTop ℝ)

/-- Value `1` gives a prime element for a normalized exponential valuation. -/
theorem primeElementFor_of_value_eq_one {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : v π = (1 : WithTop ℝ)) :
    PrimeElementFor v π := by
  constructor
  · intro hzero
    have htop : v π = ⊤ := (v.eq_top_iff π).mpr hzero
    rw [hπ] at htop
    simp at htop
  · exact hπ

/-- A normalized exponential valuation has a normalized prime element. -/
theorem normalizedExponentialValuation_exists_primeElement
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) :
    ∃ π : K, PrimeElementFor v π := by
  rcases hv.2.2 with ⟨π, hπ⟩
  exact ⟨π, primeElementFor_of_value_eq_one v hπ⟩

/-- A normalized prime element, regarded as an element of the valuation ring. -/
def primeElementInValuationSubring {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    exponentialValuationSubring v :=
  ⟨π, by
    change (0 : WithTop ℝ) ≤ v π
    rw [hπ.2]
    change ((0 : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ)
    exact WithTop.coe_le_coe.mpr zero_le_one⟩

/-- A normalized prime element lies in the positive-value maximal ideal. -/
theorem primeElement_mem_exponentialMaxIdeal
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    primeElementInValuationSubring v hπ ∈ exponentialMaxIdeal v := by
  change (0 : WithTop ℝ) < v π
  rw [hπ.2]
  change ((0 : ℝ) : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ)
  exact WithTop.coe_lt_coe.mpr zero_lt_one

/-- A normalized prime element lies in mathlib's maximal ideal of the valuation ring. -/
theorem primeElement_mem_maximalIdeal
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    primeElementInValuationSubring v hπ ∈
      IsLocalRing.maximalIdeal (exponentialValuationSubring v) := by
  rw [← exponentialMaxIdeal_eq_maximalIdeal v]
  exact primeElement_mem_exponentialMaxIdeal v hπ

/-- A normalized prime element is nonzero as an element of the valuation ring. -/
theorem primeElementInValuationSubring_ne_zero
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    primeElementInValuationSubring v hπ ≠ 0 := by
  intro hzero
  exact hπ.1 (by
    simpa [primeElementInValuationSubring] using
      congrArg (fun x : exponentialValuationSubring v => (x : K)) hzero)

/-- A normalized prime element is not a unit of the valuation ring. -/
theorem primeElementInValuationSubring_not_isUnit
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    ¬ IsUnit (primeElementInValuationSubring v hπ) := by
  intro hunit
  exact
    (not_mem_exponentialMaxIdeal_of_isUnit v hunit)
      (primeElement_mem_exponentialMaxIdeal v hπ)

/-- The inverse of a normalized prime element has value `-1`. -/
theorem primeElementFor_inv_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) :
    v π⁻¹ = ((-1 : ℝ) : WithTop ℝ) := by
  obtain ⟨s, hs⟩ :=
    exponentialValuation_exists_real_of_ne_zero v (inv_ne_zero hπ.1)
  have hmul := v.map_mul π π⁻¹
  rw [mul_inv_cancel₀ hπ.1, exponentialValuation_one v, hπ.2, hs] at hmul
  have hmul_real : (0 : ℝ) = 1 + s :=
    WithTop.coe_eq_coe.mp (by simpa [WithTop.coe_add] using hmul)
  have hs_eq : s = -1 := by
    linarith
  simp [hs, hs_eq]

/-- Powers of a normalized prime element have the expected normalized value. -/
theorem primeElementFor_pow_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    v (π ^ n) = ((n : ℝ) : WithTop ℝ) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, v.map_mul, ih, hπ.2]
      norm_num [Nat.cast_succ, WithTop.coe_add]

/-- Powers of a normalized prime element are nonzero in the ambient field. -/
theorem primeElementFor_pow_ne_zero {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    π ^ n ≠ 0 :=
  pow_ne_zero n hπ.1

/-- Integer powers of a normalized prime element have the expected normalized value. -/
theorem primeElementFor_zpow_value {K : Type*} [Field K]
    (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (m : ℤ) :
    v (π ^ m) = ((m : ℝ) : WithTop ℝ) := by
  cases m with
  | ofNat n =>
      simpa [zpow_natCast] using primeElementFor_pow_value v hπ n
  | negSucc n =>
      have hpow_ne : π ^ (n + 1) ≠ 0 :=
        pow_ne_zero (n + 1) hπ.1
      have hpow_val :
          v (π ^ (n + 1)) = (((n + 1 : ℕ) : ℝ) : WithTop ℝ) :=
        primeElementFor_pow_value v hπ (n + 1)
      have hinv :
          v ((π ^ (n + 1))⁻¹) =
            ((-(((n + 1 : ℕ) : ℝ)) : ℝ) : WithTop ℝ) :=
        exponentialValuation_inv_value v hpow_ne hpow_val
      simpa [zpow_negSucc, Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using hinv

/-- A unit times an integer power of a normalized prime element has value equal to the
exponent. -/
theorem primeElementFor_unit_mul_zpow_value
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π)
    (u : exponentialValuationSubring v) (hu : IsUnit u) (m : ℤ) :
    v ((u : K) * π ^ m) = ((m : ℝ) : WithTop ℝ) := by
  have hu_val : v (u : K) = 0 :=
    exponentialValuation_eq_zero_of_isUnit v hu
  rw [v.map_mul, hu_val, primeElementFor_zpow_value v hπ m]
  simp

/-- For a normalized exponential valuation and a normalized prime element, every
nonzero field element is a unit times an integer power of the prime element. -/
theorem normalizedExponentialValuation_exists_unit_mul_zpow
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π x : K}
    (hπ : PrimeElementFor v π) (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ u : exponentialValuationSubring v,
      IsUnit u ∧ x = (u : K) * π ^ m := by
  rcases hv.2.1 x hx with ⟨m, hm⟩
  have hπm_ne : π ^ m ≠ 0 :=
    zpow_ne_zero m hπ.1
  have hπm_val : v (π ^ m) = ((m : ℝ) : WithTop ℝ) :=
    primeElementFor_zpow_value v hπ m
  have hπm_inv_val :
      v ((π ^ m)⁻¹) = ((-(m : ℝ) : ℝ) : WithTop ℝ) :=
    exponentialValuation_inv_value v hπm_ne hπm_val
  let uK : K := x * (π ^ m)⁻¹
  have hu_val : v uK = 0 := by
    dsimp [uK]
    rw [v.map_mul, hm, hπm_inv_val]
    norm_num [WithTop.coe_add]
  have hu_mem : uK ∈ exponentialValuationSubring v := by
    change (0 : WithTop ℝ) ≤ v uK
    rw [hu_val]
  let u : exponentialValuationSubring v := ⟨uK, hu_mem⟩
  have hu_val_sub : v (u : K) = 0 := by
    simpa [u, uK] using hu_val
  refine ⟨m, u, isUnit_of_exponentialValuation_eq_zero v hu_val_sub, ?_⟩
  change x = (x * (π ^ m)⁻¹) * π ^ m
  rw [mul_assoc, inv_mul_cancel₀ hπm_ne, mul_one]

/-- For a fixed integer exponent, the unit in a representation `u * π^m` is
unique. -/
theorem primeElementFor_unit_mul_zpow_unit_unique
    {K : Type*} [Field K] {v : ExponentialValuation K} {π : K}
    (hπ : PrimeElementFor v π) {m : ℤ}
    {u t : exponentialValuationSubring v}
    (h : (u : K) * π ^ m = (t : K) * π ^ m) :
    u = t := by
  apply Subtype.ext
  exact mul_right_cancel₀ (zpow_ne_zero m hπ.1) h

/-- The exponent in a representation `u * π^m` by a unit and a normalized prime
element is unique. -/
theorem primeElementFor_unit_mul_zpow_exponent_unique
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π)
    {m n : ℤ} {u t : exponentialValuationSubring v}
    (hu : IsUnit u) (ht : IsUnit t)
    (h : (u : K) * π ^ m = (t : K) * π ^ n) :
    m = n := by
  have hmval := primeElementFor_unit_mul_zpow_value v hπ u hu m
  have hnval := primeElementFor_unit_mul_zpow_value v hπ t ht n
  have hcoe : ((m : ℝ) : WithTop ℝ) = ((n : ℝ) : WithTop ℝ) := by
    rw [← hmval, h, hnval]
  have hreal : (m : ℝ) = (n : ℝ) :=
    WithTop.coe_eq_coe.mp hcoe
  exact Int.cast_inj.mp hreal

/-- The canonical representation `x = u * π^m` is unique: both the exponent and
the unit are determined by the represented element. -/
theorem primeElementFor_unit_mul_zpow_unique
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π)
    {m n : ℤ} {u t : exponentialValuationSubring v}
    (hu : IsUnit u) (ht : IsUnit t)
    (h : (u : K) * π ^ m = (t : K) * π ^ n) :
    m = n ∧ u = t := by
  have hmn : m = n :=
    primeElementFor_unit_mul_zpow_exponent_unique v hπ hu ht h
  have hunit : u = t := by
    apply primeElementFor_unit_mul_zpow_unit_unique hπ
    simpa [hmn] using h
  exact ⟨hmn, hunit⟩

/-- In a normalized exponential valuation, every nonzero element has a unique
normalized representation as a unit times an integer power of a prime element. -/
theorem normalizedExponentialValuation_exists_unique_unit_mul_zpow
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π x : K}
    (hπ : PrimeElementFor v π) (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ u : exponentialValuationSubring v,
      IsUnit u ∧ x = (u : K) * π ^ m ∧
        ∀ n : ℤ, ∀ t : exponentialValuationSubring v,
          IsUnit t → x = (t : K) * π ^ n → n = m ∧ t = u := by
  rcases normalizedExponentialValuation_exists_unit_mul_zpow hv hπ hx with
    ⟨m, u, hu, hrep⟩
  refine ⟨m, u, hu, hrep, ?_⟩
  intro n t ht ht_rep
  have htu : (t : K) * π ^ n = (u : K) * π ^ m := by
    rw [← ht_rep, hrep]
  have huniq :=
    primeElementFor_unit_mul_zpow_unique v hπ ht hu htu
  exact huniq

/-- The same power-value formula for the prime element viewed inside the
valuation ring. -/
theorem primeElementInValuationSubring_pow_value
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    v ((primeElementInValuationSubring v hπ : exponentialValuationSubring v) ^ n : K) =
      ((n : ℝ) : WithTop ℝ) := by
  change v (π ^ n) = ((n : ℝ) : WithTop ℝ)
  exact primeElementFor_pow_value v hπ n

/-- In a normalized exponential valuation, a normalized prime element generates the
positive-value maximal ideal. -/
theorem exponentialMaxIdeal_eq_span_primeElement_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    exponentialMaxIdeal v =
      Ideal.span
        ({primeElementInValuationSubring v hπ} :
          Set (exponentialValuationSubring v)) := by
  apply le_antisymm
  · intro x hx
    change (0 : WithTop ℝ) < v (x : K) at hx
    by_cases hx0 : (x : K) = 0
    · have hx_eq : x = 0 := Subtype.ext hx0
      rw [hx_eq]
      exact
        Ideal.zero_mem
          (Ideal.span
            ({primeElementInValuationSubring v hπ} :
              Set (exponentialValuationSubring v)))
    · rcases hv.2.1 (x : K) hx0 with ⟨m, hm⟩
      have hxpos_real : (0 : ℝ) < (m : ℝ) := by
        have hxpos_wt :
            ((0 : ℝ) : WithTop ℝ) < ((m : ℝ) : WithTop ℝ) := by
          simpa [hm] using hx
        exact WithTop.coe_lt_coe.mp hxpos_wt
      have hm_pos : (0 : ℤ) < m := by
        exact Int.cast_pos.mp hxpos_real
      have hm_ge_one : (1 : ℤ) ≤ m := by
        omega
      have hm_sub_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have hm_real : (1 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hm_ge_one
        linarith
      have hπinv : v π⁻¹ = ((-1 : ℝ) : WithTop ℝ) :=
        primeElementFor_inv_value v hπ
      have hy_val :
          v ((x : K) * π⁻¹) = (((m : ℝ) - 1 : ℝ) : WithTop ℝ) := by
        rw [v.map_mul, hm, hπinv]
        simp [sub_eq_add_neg, add_comm]
      have hy_mem : (x : K) * π⁻¹ ∈ exponentialValuationSubring v := by
        change (0 : WithTop ℝ) ≤ v ((x : K) * π⁻¹)
        rw [hy_val]
        change ((0 : ℝ) : WithTop ℝ) ≤ (((m : ℝ) - 1 : ℝ) : WithTop ℝ)
        exact WithTop.coe_le_coe.mpr hm_sub_nonneg
      let y : exponentialValuationSubring v := ⟨(x : K) * π⁻¹, hy_mem⟩
      refine Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩
      apply Subtype.ext
      change ((x : K) * π⁻¹) * π = (x : K)
      rw [mul_assoc, inv_mul_cancel₀ hπ.1, mul_one]
  · exact
      (Ideal.span_singleton_le_iff_mem
        (I := exponentialMaxIdeal v)
        (x := primeElementInValuationSubring v hπ)).mpr
        (primeElement_mem_exponentialMaxIdeal v hπ)

/-- A normalized prime element generates mathlib's maximal ideal of the valuation
ring for a normalized exponential valuation. -/
theorem maximalIdeal_eq_span_primeElement_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    IsLocalRing.maximalIdeal (exponentialValuationSubring v) =
      Ideal.span
        ({primeElementInValuationSubring v hπ} :
          Set (exponentialValuationSubring v)) := by
  rw [← exponentialMaxIdeal_eq_maximalIdeal v]
  exact exponentialMaxIdeal_eq_span_primeElement_of_normalized hv hπ

/-- The principal ideal generated by a normalized prime element is maximal. -/
theorem span_primeElement_isMaximal_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    (Ideal.span
      ({primeElementInValuationSubring v hπ} :
        Set (exponentialValuationSubring v))).IsMaximal := by
  rw [← maximalIdeal_eq_span_primeElement_of_normalized hv hπ]
  exact IsLocalRing.maximalIdeal.isMaximal (exponentialValuationSubring v)

/-- The principal ideal generated by a normalized prime element is prime. -/
theorem span_primeElement_isPrime_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    (Ideal.span
      ({primeElementInValuationSubring v hπ} :
        Set (exponentialValuationSubring v))).IsPrime :=
  Ideal.IsMaximal.isPrime
    (span_primeElement_isMaximal_of_normalized hv hπ)

/-- A normalized prime element is prime as an element of the valuation ring. -/
theorem primeElementInValuationSubring_prime_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    Prime (primeElementInValuationSubring v hπ) :=
  (Ideal.span_singleton_prime
    (primeElementInValuationSubring_ne_zero v hπ)).mp
    (span_primeElement_isPrime_of_normalized hv hπ)

/-- A normalized prime element is irreducible as an element of the valuation ring. -/
theorem primeElementInValuationSubring_irreducible_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    Irreducible (primeElementInValuationSubring v hπ) :=
  (primeElementInValuationSubring_prime_of_normalized hv hπ).irreducible

/-- In a normalized exponential valuation, powers of the positive-value
maximal ideal are generated by powers of a normalized prime element. -/
theorem exponentialMaxIdeal_pow_eq_span_primeElement_pow_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (exponentialMaxIdeal v) ^ n =
      Ideal.span
        ({(primeElementInValuationSubring v hπ) ^ n} :
          Set (exponentialValuationSubring v)) := by
  rw [exponentialMaxIdeal_eq_span_primeElement_of_normalized hv hπ]
  exact Ideal.span_singleton_pow (primeElementInValuationSubring v hπ) n

/-- The DVR ideal `π^n𝒪`. -/
def uniformizerPowerIdeal {O : Type*} [CommRing O] (π : O) (n : ℕ) : Ideal O :=
  Ideal.span ({π ^ n} : Set O)

/-- Value description of a principal power ideal from the value of powers of
its generator.  This is the common calculation behind both the normalized
and the scaled discrete forms of the ideal structure theorem for discrete valuation rings. -/
theorem uniformizerPowerIdeal_mem_iff_value_ge_of_pow_value
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} (πR : exponentialValuationSubring v)
    (hπR : (πR : K) = π) {s : ℝ} (hπ0 : π ≠ 0)
    (hpow : ∀ n : ℕ, v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ))
    (n : ℕ) (x : exponentialValuationSubring v) :
    x ∈ uniformizerPowerIdeal πR n ↔
      (((n : ℝ) * s : ℝ) : WithTop ℝ) ≤ v (x : K) := by
  constructor
  · intro hx
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton'] at hx
    rcases hx with ⟨a, ha⟩
    have hcast : (x : K) = (a : K) * π ^ n := by
      have hcast0 :=
        congrArg (fun y : exponentialValuationSubring v => (y : K)) ha.symm
      simpa [hπR] using hcast0
    have ha_nonneg : (0 : WithTop ℝ) ≤ v (a : K) := a.property
    have hpow_val :
        v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) :=
      hpow n
    have hx_val :
        v (x : K) = v (a : K) + (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
      rw [hcast, v.map_mul, hpow_val]
    calc
      (((n : ℝ) * s : ℝ) : WithTop ℝ) =
          0 + (((n : ℝ) * s : ℝ) : WithTop ℝ) := by simp
      _ ≤ v (a : K) + (((n : ℝ) * s : ℝ) : WithTop ℝ) :=
        add_le_add ha_nonneg le_rfl
      _ = v (x : K) := hx_val.symm
  · intro hx
    by_cases hx0 : (x : K) = 0
    · have hx_eq : x = 0 := Subtype.ext hx0
      rw [hx_eq]
      exact Ideal.zero_mem (uniformizerPowerIdeal πR n)
    · obtain ⟨r, hr⟩ := exponentialValuation_exists_real_of_ne_zero v hx0
      have hn_le_r : (n : ℝ) * s ≤ r := by
        have hle :
            ((((n : ℝ) * s : ℝ) : WithTop ℝ) ≤ ((r : ℝ) : WithTop ℝ)) := by
          simpa [hr] using hx
        exact WithTop.coe_le_coe.mp hle
      have hpow_ne : π ^ n ≠ 0 := pow_ne_zero n hπ0
      have hpow_val :
          v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) :=
        hpow n
      have hinv_val :
          v ((π ^ n)⁻¹) = ((-((n : ℝ) * s) : ℝ) : WithTop ℝ) :=
        exponentialValuation_inv_value v hpow_ne hpow_val
      let aK : K := (x : K) * (π ^ n)⁻¹
      have ha_val :
          v aK = (((r - (n : ℝ) * s) : ℝ) : WithTop ℝ) := by
        dsimp [aK]
        rw [v.map_mul, hr, hinv_val]
        simp [sub_eq_add_neg, add_comm]
      have ha_mem : aK ∈ exponentialValuationSubring v := by
        change (0 : WithTop ℝ) ≤ v aK
        rw [ha_val]
        exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr hn_le_r)
      let a : exponentialValuationSubring v := ⟨aK, ha_mem⟩
      rw [uniformizerPowerIdeal, Ideal.mem_span_singleton']
      refine ⟨a, ?_⟩
      apply Subtype.ext
      change ((x : K) * (π ^ n)⁻¹) * (πR : K) ^ n = (x : K)
      rw [hπR, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one]

/-- If an ideal contains an element whose value is exactly the value of
`π^n`, then it contains the principal ideal generated by `π^n`. -/
theorem uniformizerPowerIdeal_le_ideal_of_mem_value_eq_of_pow_value
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {π : K} (πR : exponentialValuationSubring v)
    (hπR : (πR : K) = π) {s : ℝ} (hπ0 : π ≠ 0)
    (hpow : ∀ n : ℕ, v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ))
    {I : Ideal (exponentialValuationSubring v)} {n : ℕ}
    {x : exponentialValuationSubring v}
    (hxI : x ∈ I)
    (hxval : v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ)) :
    uniformizerPowerIdeal πR n ≤ I := by
  have hpow_ne : π ^ n ≠ 0 := pow_ne_zero n hπ0
  have hpow_val :
      v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) :=
    hpow n
  have hinv_val :
      v ((π ^ n)⁻¹) = ((-((n : ℝ) * s) : ℝ) : WithTop ℝ) :=
    exponentialValuation_inv_value v hpow_ne hpow_val
  let uK : K := (x : K) * (π ^ n)⁻¹
  have hu_val : v uK = 0 := by
    dsimp [uK]
    rw [v.map_mul, hxval, hinv_val]
    change ((((n : ℝ) * s + -((n : ℝ) * s) : ℝ) : WithTop ℝ) = 0)
    simp
  have hu_mem : uK ∈ exponentialValuationSubring v := by
    change (0 : WithTop ℝ) ≤ v uK
    rw [hu_val]
  let u : exponentialValuationSubring v := ⟨uK, hu_mem⟩
  have hu_subval : v (u : K) = 0 := by
    simpa [u, uK] using hu_val
  have hu_unit : IsUnit u :=
    isUnit_of_exponentialValuation_eq_zero v hu_subval
  have hx_repr : x = u * πR ^ n := by
    apply Subtype.ext
    change (x : K) = ((x : K) * (π ^ n)⁻¹) * (πR : K) ^ n
    rw [hπR, mul_assoc, inv_mul_cancel₀ hpow_ne, mul_one]
  rw [uniformizerPowerIdeal, Ideal.span_singleton_le_iff_mem]
  rcases hu_unit with ⟨uUnit, huUnit⟩
  have hxI' : u * πR ^ n ∈ I := by
    simpa [hx_repr] using hxI
  have hmem :
      ((uUnit⁻¹ : (exponentialValuationSubring v)ˣ) :
          exponentialValuationSubring v) *
        (u * πR ^ n) ∈ I :=
    I.mul_mem_left _ hxI'
  simpa [← huUnit, mul_assoc] using hmem

/-- A nonzero ideal has an element of least indexed value whenever every
nonzero element has a value in a monotone sequence.  This isolates the
well-ordering argument shared by the normalized and scaled forms of
the ideal structure theorem for discrete valuation rings. -/
theorem ideal_exists_min_value_of_nat_indexed_values
    {O α : Type*} [CommRing O] [Preorder α]
    (value : O → α) (weight : ℕ → α) (hweight : Monotone weight)
    (hvalue : ∀ x : O, x ≠ 0 → ∃ n : ℕ, value x = weight n)
    (I : Ideal O) (hI : I ≠ ⊥) :
    ∃ n : ℕ, ∃ x : O,
      x ∈ I ∧ x ≠ 0 ∧ value x = weight n ∧
        ∀ y : O, y ∈ I → y ≠ 0 → weight n ≤ value y := by
  classical
  have hnonzero : ∃ x : O, x ∈ I ∧ x ≠ 0 := by
    by_contra h
    push Not at h
    apply hI
    apply le_antisymm
    · intro x hx
      simp [h x hx]
    · exact bot_le
  let P : ℕ → Prop := fun n => ∃ x : O, x ∈ I ∧ x ≠ 0 ∧ value x = weight n
  have hP : ∃ n : ℕ, P n := by
    rcases hnonzero with ⟨x, hxI, hx0⟩
    rcases hvalue x hx0 with ⟨n, hn⟩
    exact ⟨n, x, hxI, hx0, hn⟩
  let n : ℕ := Nat.find hP
  rcases Nat.find_spec hP with ⟨x, hxI, hx0, hxval⟩
  refine ⟨n, x, hxI, hx0, hxval, ?_⟩
  intro y hyI hy0
  rcases hvalue y hy0 with ⟨m, hm⟩
  have hnm : n ≤ m := Nat.find_min' hP ⟨y, hyI, hy0, hm⟩
  exact (hweight hnm).trans_eq hm.symm

/-- The ideal structure theorem for discrete valuation rings, value description of the ideals `π^n𝒪`: for a normalized
prime element, membership in the principal power ideal is exactly the lower
bound `v(x) ≥ n`. -/
theorem uniformizerPowerIdeal_mem_iff_value_ge
    {K : Type*} [Field K] (v : ExponentialValuation K) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ)
    (x : exponentialValuationSubring v) :
    x ∈ uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n ↔
      ((n : ℝ) : WithTop ℝ) ≤ v (x : K) := by
  simpa [mul_one] using
    uniformizerPowerIdeal_mem_iff_value_ge_of_pow_value
      (v := v) (π := π) (πR := primeElementInValuationSubring v hπ)
      rfl (s := 1) hπ.1
      (fun n => by
        simpa [mul_one] using primeElementFor_pow_value v hπ n)
      n x

/-- A nonnegative member of a positive real lattice has a natural-number
index.  This is the order-theoretic step common to normalized and scaled
discrete valuations. -/
theorem exists_nat_index_of_nonneg_int_multiple
    {a : WithTop ℝ} {s : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (h : ∃ m : ℤ, a = (((m : ℝ) * s : ℝ) : WithTop ℝ)) :
    ∃ n : ℕ, a = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
  rcases h with ⟨m, rfl⟩
  cases m with
  | ofNat n => exact ⟨n, by simp⟩
  | negSucc n =>
      have hmneg : ((Int.negSucc n : ℤ) : ℝ) < 0 := by
        have hcast :
            ((Int.negSucc n : ℤ) : ℝ) = -((n : ℝ) + 1) := by
          norm_num [Int.cast_negSucc]
        rw [hcast]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      exact False.elim <| (not_lt_of_ge (WithTop.coe_le_coe.mp ha))
        (mul_neg_of_neg_of_pos hmneg hs)

/-- In a normalized exponential valuation, a nonzero element of the valuation
ring has a natural-number value. -/
theorem normalizedExponentialValuation_subring_exists_nat_value
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v)
    {x : exponentialValuationSubring v} (hx : (x : K) ≠ 0) :
    ∃ n : ℕ, v (x : K) = ((n : ℝ) : WithTop ℝ) := by
  have hindexed :
      ∃ m : ℤ, v (x : K) = (((m : ℝ) * 1 : ℝ) : WithTop ℝ) := by
    rcases hv.2.1 (x : K) hx with ⟨m, hm⟩
    exact ⟨m, by simpa using hm⟩
  rcases exists_nat_index_of_nonneg_int_multiple x.property zero_lt_one hindexed with
    ⟨n, hn⟩
  exact ⟨n, by simpa using hn⟩

/-- If an ideal contains an element of value exactly `n`, then it contains
`π^n𝒪`. -/
theorem uniformizerPowerIdeal_le_ideal_of_mem_value_eq
    {K : Type*} [Field K] {v : ExponentialValuation K} {π : K}
    (hπ : PrimeElementFor v π)
    {I : Ideal (exponentialValuationSubring v)} {n : ℕ}
    {x : exponentialValuationSubring v}
    (hxI : x ∈ I)
    (hxval : v (x : K) = ((n : ℝ) : WithTop ℝ)) :
    uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n ≤ I := by
  exact
    uniformizerPowerIdeal_le_ideal_of_mem_value_eq_of_pow_value
      (v := v) (π := π) (πR := primeElementInValuationSubring v hπ)
      rfl (s := 1) hπ.1
      (fun n => by
        simpa [mul_one] using primeElementFor_pow_value v hπ n)
      hxI (by simpa [mul_one] using hxval)

/-- The ideal structure theorem for discrete valuation rings, ideal classification part: every nonzero ideal of a
normalized exponential-valuation ring is one of the ideals `π^n𝒪`. -/
theorem nonzero_ideal_eq_uniformizerPowerIdeal
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π)
    (I : Ideal (exponentialValuationSubring v)) (hI : I ≠ ⊥) :
    ∃ n : ℕ,
      I = uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n := by
  have hvalue :
      ∀ x : exponentialValuationSubring v, x ≠ 0 →
        ∃ n : ℕ, v (x : K) = ((n : ℝ) : WithTop ℝ) := by
    intro x hx
    apply normalizedExponentialValuation_subring_exists_nat_value hv
    intro hxK
    exact hx (Subtype.ext hxK)
  rcases ideal_exists_min_value_of_nat_indexed_values
      (value := fun x : exponentialValuationSubring v => v (x : K))
      (weight := fun n : ℕ => ((n : ℝ) : WithTop ℝ))
      (fun _ _ hnm => WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hnm))
      hvalue I hI with
    ⟨n, x, hxI, _hx0, hxval, hmin⟩
  refine ⟨n, le_antisymm ?_ ?_⟩
  · intro y hyI
    rw [uniformizerPowerIdeal_mem_iff_value_ge v hπ n y]
    by_cases hyK0 : (y : K) = 0
    · have hyval_top : v (y : K) = ⊤ := (v.eq_top_iff (y : K)).mpr hyK0
      rw [hyval_top]
      simp
    · have hy0 : y ≠ 0 := by
        intro hy0
        exact hyK0 (by
          simpa using
            congrArg (fun z : exponentialValuationSubring v => (z : K)) hy0)
      exact hmin y hyI hy0
  · exact uniformizerPowerIdeal_le_ideal_of_mem_value_eq hπ hxI hxval

/-- The ideal structure theorem for discrete valuation rings, PID part: the valuation ring of a normalized
exponential valuation is a principal ideal ring. -/
theorem normalizedExponentialValuationSubring_isPrincipalIdealRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    IsPrincipalIdealRing (exponentialValuationSubring v) := by
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    exact ⟨0, by simp⟩
  · rcases nonzero_ideal_eq_uniformizerPowerIdeal hv hπ I hI with
      ⟨n, hIn⟩
    refine ⟨(primeElementInValuationSubring v hπ) ^ n, ?_⟩
    rw [hIn, uniformizerPowerIdeal]

/-- The ideal structure theorem for discrete valuation rings, DVR part: the valuation ring of a normalized
exponential valuation is a discrete valuation ring. -/
theorem normalizedExponentialValuationSubring_isDiscreteValuationRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) :
    IsDiscreteValuationRing (exponentialValuationSubring v) := by
  have : IsPrincipalIdealRing (exponentialValuationSubring v) :=
    normalizedExponentialValuationSubring_isPrincipalIdealRing hv hπ
  refine { not_a_field' := ?_ }
  intro hmax
  have hπ_mem :
      primeElementInValuationSubring v hπ ∈
        IsLocalRing.maximalIdeal (exponentialValuationSubring v) :=
    primeElement_mem_maximalIdeal v hπ
  have hπ_bot :
      primeElementInValuationSubring v hπ ∈
        (⊥ : Ideal (exponentialValuationSubring v)) := by
    simpa [hmax] using hπ_mem
  have hπ_zero : primeElementInValuationSubring v hπ = 0 := by
    simpa using hπ_bot
  exact primeElementInValuationSubring_ne_zero v hπ hπ_zero

/-- A field element of positive discrete value, viewed inside the valuation ring. -/
def discretePrimeElementInValuationSubring
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hs : 0 ≤ s) (hπ : v π = (s : WithTop ℝ)) :
    exponentialValuationSubring v :=
  ⟨π, by
    change (0 : WithTop ℝ) ≤ v π
    rw [hπ]
    exact WithTop.coe_le_coe.mpr hs⟩

/-- A finite positive value forces the chosen discrete prime element to be nonzero. -/
theorem discretePrimeElement_ne_zero_of_value
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hπ : v π = (s : WithTop ℝ)) :
    π ≠ 0 := by
  intro hzero
  have htop : v π = ⊤ := (v.eq_top_iff π).mpr hzero
  rw [hπ] at htop
  simp at htop

/-- Powers of a discrete prime element have the expected scaled value. -/
theorem discretePrimeElement_pow_value
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hπ : v π = (s : WithTop ℝ)) (n : ℕ) :
    v (π ^ n) = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, v.map_mul, ih, hπ]
      change ((((n : ℝ) * s + s : ℝ) : WithTop ℝ) =
        ((((n + 1 : ℕ) : ℝ) * s : ℝ) : WithTop ℝ))
      congr 1
      norm_num [Nat.cast_succ]
      ring

/-- A nonzero element of the valuation ring of a discrete valuation has a
nonnegative integer multiple of the least positive value. -/
theorem discreteExponentialValuation_subring_exists_nat_value
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {s : ℝ} (hs : 0 < s)
    (hvalues : ∀ x : K, x ≠ 0 → ∃ m : ℤ,
      v x = (((m : ℝ) * s : ℝ) : WithTop ℝ))
    {x : exponentialValuationSubring v} (hx : (x : K) ≠ 0) :
    ∃ n : ℕ, v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
  exact exists_nat_index_of_nonneg_int_multiple x.property hs (hvalues (x : K) hx)

/-- The ideal structure theorem for discrete valuation rings, scaled value description for a non-normalized discrete
prime element: membership in `π^n𝒪` is the lower bound `n * s ≤ v(x)`. -/
theorem discrete_uniformizerPowerIdeal_mem_iff_value_ge
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {π : K} {s : ℝ} (hs : 0 < s) (hπ : v π = (s : WithTop ℝ))
    (n : ℕ) (x : exponentialValuationSubring v) :
    x ∈ uniformizerPowerIdeal
        (discretePrimeElementInValuationSubring v (le_of_lt hs) hπ) n ↔
      (((n : ℝ) * s : ℝ) : WithTop ℝ) ≤ v (x : K) := by
  have hπ0 : π ≠ 0 := discretePrimeElement_ne_zero_of_value v hπ
  exact
    uniformizerPowerIdeal_mem_iff_value_ge_of_pow_value
      (v := v) (π := π)
      (πR := discretePrimeElementInValuationSubring v (le_of_lt hs) hπ)
      rfl (s := s) hπ0 (discretePrimeElement_pow_value v hπ) n x

/-- If an ideal contains an element of scaled value `n * s`, then it contains
the principal ideal `π^n𝒪`. -/
theorem discreteUniformizerPowerIdeal_le_ideal_of_mem_value_eq
    {K : Type*} [Field K] {v : ExponentialValuation K}
    {π : K} {s : ℝ} (hs : 0 < s) (hπ : v π = (s : WithTop ℝ))
    {I : Ideal (exponentialValuationSubring v)} {n : ℕ}
    {x : exponentialValuationSubring v}
    (hxI : x ∈ I)
    (hxval : v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ)) :
    uniformizerPowerIdeal
      (discretePrimeElementInValuationSubring v (le_of_lt hs) hπ) n ≤ I := by
  have hπ0 : π ≠ 0 := discretePrimeElement_ne_zero_of_value v hπ
  exact
    uniformizerPowerIdeal_le_ideal_of_mem_value_eq_of_pow_value
      (v := v) (π := π)
      (πR := discretePrimeElementInValuationSubring v (le_of_lt hs) hπ)
      rfl (s := s) hπ0 (discretePrimeElement_pow_value v hπ) hxI hxval

/-- The ideal structure theorem for discrete valuation rings, canonical PID part for an arbitrary discrete
exponential valuation, before choosing the normalized representative. -/
theorem discreteExponentialValuationSubring_isPrincipalIdealRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : DiscreteExponentialValuation v) :
    IsPrincipalIdealRing (exponentialValuationSubring v) := by
  rcases hv with ⟨s, hs, hvalues, π, hπ⟩
  let πR : exponentialValuationSubring v :=
    discretePrimeElementInValuationSubring v (le_of_lt hs) hπ
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    exact ⟨0, by simp⟩
  · have hvalue :
        ∀ x : exponentialValuationSubring v, x ≠ 0 →
          ∃ n : ℕ, v (x : K) = (((n : ℝ) * s : ℝ) : WithTop ℝ) := by
      intro x hx
      apply discreteExponentialValuation_subring_exists_nat_value hs hvalues
      intro hxK
      exact hx (Subtype.ext hxK)
    rcases ideal_exists_min_value_of_nat_indexed_values
        (value := fun x : exponentialValuationSubring v => v (x : K))
        (weight := fun n : ℕ => (((n : ℝ) * s : ℝ) : WithTop ℝ))
        (fun _ _ hnm => WithTop.coe_le_coe.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) (le_of_lt hs)))
        hvalue I hI with ⟨n, x, hxI, _hx0, hxval, hmin⟩
    refine ⟨πR ^ n, le_antisymm ?_ ?_⟩
    · intro y hyI
      change y ∈ uniformizerPowerIdeal πR n
      rw [discrete_uniformizerPowerIdeal_mem_iff_value_ge v hs hπ n y]
      by_cases hyK0 : (y : K) = 0
      · have hyval_top : v (y : K) = ⊤ := (v.eq_top_iff (y : K)).mpr hyK0
        rw [hyval_top]
        simp
      · have hy0 : y ≠ 0 := by
          intro hy0
          exact hyK0 (by
            simpa using
              congrArg (fun z : exponentialValuationSubring v => (z : K)) hy0)
        exact hmin y hyI hy0
    · change uniformizerPowerIdeal πR n ≤ I
      exact discreteUniformizerPowerIdeal_le_ideal_of_mem_value_eq hs hπ hxI hxval

/-- The ideal structure theorem for discrete valuation rings, canonical DVR part for an arbitrary discrete
exponential valuation. -/
theorem discreteExponentialValuationSubring_isDiscreteValuationRing
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : DiscreteExponentialValuation v) :
    IsDiscreteValuationRing (exponentialValuationSubring v) := by
  rcases hv with ⟨s, hs, hvalues, π, hπ⟩
  have hv' : DiscreteExponentialValuation v :=
    ⟨s, hs, hvalues, π, hπ⟩
  have : IsPrincipalIdealRing (exponentialValuationSubring v) :=
    discreteExponentialValuationSubring_isPrincipalIdealRing hv'
  refine { not_a_field' := ?_ }
  intro hmax
  let πR : exponentialValuationSubring v :=
    discretePrimeElementInValuationSubring v (le_of_lt hs) hπ
  have hπ_mem :
      πR ∈ IsLocalRing.maximalIdeal (exponentialValuationSubring v) := by
    rw [← exponentialMaxIdeal_eq_maximalIdeal v]
    change (0 : WithTop ℝ) < v π
    rw [hπ]
    exact WithTop.coe_lt_coe.mpr hs
  have hπ_bot : πR ∈ (⊥ : Ideal (exponentialValuationSubring v)) := by
    simpa [hmax] using hπ_mem
  have hπ_zero : πR = 0 := by
    simpa using hπ_bot
  have hπ_ne : π ≠ 0 := discretePrimeElement_ne_zero_of_value v hπ
  exact hπ_ne (by
    simpa [πR, discretePrimeElementInValuationSubring] using
      congrArg (fun x : exponentialValuationSubring v => (x : K)) hπ_zero)
end Valuations
end LubinTate

end

end
