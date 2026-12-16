module

public import BitGenusAbsoluteZetaReduction

@[expose] public section

/-! Astra 6.2. At the test point 1+3d, two zeros in the exceptional rectangle
give more than the total logarithmic-slope budget. -/
noncomputable section
namespace BitGenusRectangleUniqueness

open BitGenusAbsoluteZetaReduction BitGenusHadamardComparison
open scoped BigOperators ComplexConjugate

private theorem lower_kernel {d : ℝ} (hd : 0<d) {ρ : ℂ}
    (hi : ρ.re<1) (lo : 1-d<ρ.re) (im : |ρ.im|<d) :
    4/(17*d)≤kernel (1+3*d) ρ := by
  let a := 1+3*d-ρ.re
  have amin : 3*d≤a := by dsimp [a]; linarith
  have amax : a≤4*d := by dsimp [a]; linarith
  have ap : 0<a := by linarith
  have ysq : ρ.im^2≤d^2 := by
    rw [←sq_abs ρ.im]
    exact pow_le_pow_left₀ (abs_nonneg _) im.le _
  have prod := mul_nonneg (sub_nonneg.mpr amax) (show 0≤4*a-d by linarith)
  have den : 0<a^2+ρ.im^2 := add_pos_of_pos_of_nonneg (pow_pos ap _) (sq_nonneg _)
  change 4/(17*d)≤a/(a^2+ρ.im^2)
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hd) den).mpr
  nlinarith only [prod,ysq]

theorem rectangle {ι : Type*} (ρ : ι→ℂ) {d : ℝ} (hd : 0<d)
    (strip : ∀ i, (ρ i).re<1)
    (closed : ∀ i, ∃ j, ρ j=conj (ρ i))
    (summable : Summable (fun i => kernel (1+3*d) (ρ i)))
    (budget : (∑' i, kernel (1+3*d) (ρ i))≤11/(24*d))
    (realGap : ∀ i, (ρ i).im=0 → (ρ i).re≤1-d/4) :
    Rectangle ρ d := by
  classical
  let inside (i : ι) := 1-d<(ρ i).re ∧ |(ρ i).im|<d
  have unique {i j : ι} (hi : inside i) (hj : inside j) : i=j := by
    by_contra ne
    have hi' := lower_kernel hd (strip i) hi.1 hi.2
    have hj' := lower_kernel hd (strip j) hj.1 hj.2
    have finite := Summable.sum_le_tsum ({i,j}:Finset ι)
      (fun k _ => div_nonneg
        (sub_nonneg.mpr (show (ρ k).re≤1+3*d by linarith only [strip k,hd]))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))) summable
    rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using ne),
      Finset.sum_singleton] at finite
    have conflict : 11/(24*d)<4/(17*d)+4/(17*d) := by
      rw [show 11/(24*d)=(11/24:ℝ)/d by ring,show 4/(17*d)=(4/17:ℝ)/d by ring,
        ←add_div]
      exact div_lt_div_of_pos_right (by norm_num) hd
    have pairBound : kernel (1+3*d) (ρ i)+kernel (1+3*d) (ρ j)≤
        ∑' k,kernel (1+3*d) (ρ k) := finite
    exact (not_lt_of_ge ((add_le_add hi' hj').trans (pairBound.trans budget))) conflict
  have outside (i : ι) (h : ¬inside i) : (ρ i).re≤1-d ∨ d≤|(ρ i).im| := by
    by_cases hRe : (ρ i).re≤1-d
    · exact Or.inl hRe
    · exact Or.inr (le_of_not_gt (fun hIm => h ⟨lt_of_not_ge hRe,hIm⟩))
  by_cases hex : ∃ i, inside i
  · right
    obtain ⟨i,hi⟩ := hex
    obtain ⟨j,hj⟩ := closed i
    have hj' : inside j := by
      change 1-d<(ρ j).re ∧ |(ρ j).im|<d
      rwa [hj,Complex.conj_re,Complex.conj_im,abs_neg]
    have real : (ρ i).im=0 := by
      have h := congrArg Complex.im ((congrArg ρ (unique hi hj')).trans hj)
      rw [Complex.conj_im] at h
      linarith only [h]
    exact ⟨i,real,hi.1.le,realGap i real,
      fun k ne => outside k (fun hk => ne (unique hk hi))⟩
  · exact Or.inl (fun i => outside i (fun hi => hex ⟨i,hi⟩))

/-- The same criterion stated on an absolute paired Hadamard expansion. -/
theorem of_expansion {ι : Type*} {F : ℝ→ℝ} (e : Expansion F ι)
    {d : ℝ} (hd : 0<d)
    (closed : ∀ i, ∃ j, e.zero j=conj (e.zero i))
    (budget : deriv F (1+3*d)/F (1+3*d)≤11/(24*d))
    (realGap : ∀ i, (e.zero i).im=0 → (e.zero i).re≤1-d/4) :
    Rectangle e.zero d := by
  let s := 1+3*d
  have hs : 1<s := by dsimp [s]; linarith
  have summ := e.summable s hs.le
  have sumReal := Complex.reCLM.summable summ
  have eq := Complex.reCLM.map_tsum summ
  change Summable (fun i => (BitGenusTraceMonotone.paired s (e.zero i)).re) at sumReal
  change (∑' i, BitGenusTraceMonotone.paired s (e.zero i)).re =
    ∑' i, (BitGenusTraceMonotone.paired s (e.zero i)).re at eq
  rw [←e.identity s hs] at eq
  simp only [BitGenusTraceMonotone.paired_re] at sumReal eq
  have budget' : deriv F s/F s≤11/(24*d) := budget
  rw [eq] at budget'
  exact rectangle e.zero hd (fun i => (e.strip i).2) closed sumReal budget' realGap

end BitGenusRectangleUniqueness

set_option linter.hashCommand false in
#print axioms BitGenusRectangleUniqueness.of_expansion
