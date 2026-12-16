module

public import HasseOffsetSpectrum

@[expose] public section

/-! Astra 6.2. Quantitative inverse-square loss for the oscillatory
part of the model at a translated Hasse centre. -/
noncomputable section
namespace HasseFrequencyTail
open Finset CyclicPrimeWindow PrimeIntervalSupply PrimeFrequencyWeights PrimeWindowTail RoundedPrimePhases
open scoped Classical BigOperators

theorem cost {M : ℕ+} (J : Finset (G M)) {L : ℝ} (lp : 0<L) {t : ℕ} (tp : 0<t)
    (cut : 2*Real.pi*(t:ℝ)≤L) :
    let f := fun j : G M => frequency (rep j) L
    (∑j∈J.filter (fun j => 1 < |f j|),(1/(_root_.abs (f j)))^2)≤
      (L/(2*Real.pi))^2*(2/(t:ℝ)) := by
  intro f
  let S := J.filter (fun j => 1 < |f j|)
  let V := univ.filter (fun j : G M => t<distance j)
  have sub : S⊆V := by
    intro j hj
    have inc := (mem_filter.mp hj).2
    change 1 < |frequency (rep j) L| at inc
    rw [frequencyMag j lp,lt_div_iff₀ lp,one_mul] at inc
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    exact_mod_cast (mul_lt_mul_iff_right₀ (by positivity : 0<2*Real.pi)).mp (cut.trans_lt inc)
  have tot := sum_le_sum_of_subset_of_nonneg sub (f:=fun j : G M => sqTerm (distance j))
    (fun j _ _ => by dsimp [sqTerm];positivity)
  have split (j : G M) : (1/(_root_.abs (f j)))^2=(L/(2*Real.pi))^2*sqTerm (distance j) := by
    dsimp only [f,sqTerm];rw [frequencyMag j lp];ring_nf;simp only [inv_inv];ring
  calc
    _ = (L/(2*Real.pi))^2*(∑j∈S,sqTerm (distance j)) := by simp only [split,mul_sum,S]
    _ ≤ _ := mul_le_mul_of_nonneg_left (tot.trans (distanceTail t tp)) (sq_nonneg _)

end HasseFrequencyTail
#print axioms HasseFrequencyTail.cost
