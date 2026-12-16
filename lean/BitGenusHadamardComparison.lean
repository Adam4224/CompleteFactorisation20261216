module

public import BitGenusAnalyticStarkScalars
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-! Astra 6.2. Sum the zero comparisons in LPP II, Proposition 4.2,
counting multiplicities and retaining the exceptional-zero term. -/
noncomputable section
namespace BitGenusHadamardComparison
open Set
def kernel (s : ℝ) (ρ : ℂ) : ℝ :=
  (s-ρ.re)/((s-ρ.re)^2+ρ.im^2)

private theorem nonneg {s : ℝ} {ρ : ℂ} (h : ρ.re < 1) (hs : 1 ≤ s) :
    0 ≤ kernel s ρ :=
  div_nonneg (sub_nonneg.mpr (h.le.trans hs)) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The relative zeros occur with multiplicity among the full-field zeros. -/
theorem sample_le {ι κ : Type*} (φ : ι → κ) (inj : Function.Injective φ)
    {s : ℝ} (hs : 1 ≤ s) (full : κ → ℂ) (relative : ι → ℂ)
    (same : ∀ i, relative i = full (φ i)) (strip : ∀ j, (full j).re < 1)
    (summ : Summable (fun j => kernel s (full j))) :
    (∑' i, kernel s (relative i)) ≤ ∑' j, kernel s (full j) := by
  simp_rw [same]
  exact Summable.tsum_le_tsum_of_inj φ inj (fun j _ => nonneg (strip j) hs)
    (fun _ => le_rfl) (summ.comp_injective inj) summ

theorem slope_cases {ι : Type*} (ρ : ι → ℂ) {d H : ℝ} (dpos : 0 < d)
    (strip : ∀ i, (ρ i).re < 1)
    (sumAt : ∀ s ∈ Icc 1 (1+d), Summable (fun i => kernel s (ρ i)))
    (sample : (∑' i, kernel (1+d) (ρ i)) ≤ H)
    (rectangle : (∀ i, (ρ i).re ≤ 1-d ∨ d ≤ |(ρ i).im|) ∨
      ∃ j, (ρ j).im=0 ∧ 1-d ≤ (ρ j).re ∧ (ρ j).re ≤ 1-d/4 ∧
        ∀ i, i ≠ j → (ρ i).re ≤ 1-d ∨ d ≤ |(ρ i).im|) :
    (∀ s ∈ Icc 1 (1+d), (∑' i, kernel s (ρ i)) ≤ 2*H) ∨
    ∃ β, 1-d ≤ β ∧ β ≤ 1-d/4 ∧ ∀ s ∈ Icc 1 (1+d),
      (∑' i, kernel s (ρ i)) ≤ 2*H + 1/(s-β) - 2/(1+d-β) := by
  classical
  have endSum := (sumAt (1+d) ⟨by linarith,le_rfl⟩).mul_left 2
  have outer (i : ι) (s : ℝ) (hs : s ∈ Icc 1 (1+d))
      (h : (ρ i).re ≤ 1-d ∨ d ≤ |(ρ i).im|) :
      kernel s (ρ i) ≤ 2*kernel (1+d) (ρ i) := by
    simpa only [kernel, mul_div_assoc] using
      BitGenusAnalyticStarkScalars.nonexceptional (strip i) hs.1 hs.2 h
  rcases rectangle with none | ⟨j, real, lo, hi, rest⟩
  · left
    intro s hs
    have h := Summable.tsum_le_tsum (fun i => outer i s hs (none i)) (sumAt s hs) endSum
    rw [tsum_mul_left] at h
    linarith
  · refine Or.inr ⟨(ρ j).re,lo,hi,?_⟩
    intro s hs
    let c := kernel s (ρ j)-2*kernel (1+d) (ρ j)
    have single := hasSum_ite_eq j c
    have b := endSum.hasSum.add single
    have h := hasSum_le (g := fun i => 2*kernel (1+d) (ρ i) + if i=j then c else 0)
      (fun i => by
        by_cases e : i=j
        · subst i
          simp [c]
        · simpa only [if_neg e,add_zero] using outer i s hs (rest i e))
      (sumAt s hs).hasSum b
    have ker (x : ℝ) (one : 1 ≤ x) : kernel x (ρ j) = 1/(x-(ρ j).re) := by
      have n := sub_ne_zero.mpr ((strip j).trans_le one).ne'
      rw [kernel,real]
      field_simp [n]
      ring
    dsimp only [c] at h
    rw [tsum_mul_left,ker s hs.1,ker (1+d) (by linarith)] at h
    refine h.trans ?_
    rw [mul_one_div]
    linarith only [sample]
end BitGenusHadamardComparison
set_option linter.hashCommand false in
#print axioms BitGenusHadamardComparison.slope_cases
