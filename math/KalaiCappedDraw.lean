module

public import KalaiFiniteDraw

@[expose] public section

/-! Astra 6.2. Exact output masses with the product cap in the transition,
and normalization of the retained output law. -/

noncomputable section
namespace KalaiCappedDraw
open Finset Filter KalaiProductLaw KalaiFiniteDraw
open scoped Classical BigOperators Topology

/-- `attempt t M a m b` is the mass of completing in at most `t` choices
with remaining prime product `b`. The next draw is uniform on `[1,m]`,
and the prime product already appended is `a`. -/
def attempt : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _, _ => 0
  | t + 1, M, a, m, b =>
      (if a ≤ M then
        (if b = 1 then (1 : ℝ) else 0) +
          ∑ j ∈ Icc 2 m, if j.Prime then
            if j ∣ b ∧ a * j ≤ M then attempt t M (a * j) j (b / j) else 0
          else attempt t M a j b
      else 0) / m

theorem attempt_eq_run (t M a m b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcap : a * b ≤ M) : attempt t M a m b = run t m b := by
  induction t generalizing a m b with
  | zero => rfl
  | succ t ih =>
    have haM : a ≤ M :=
      (Nat.le_mul_of_pos_right a hb).trans hcap
    rw [attempt, run, if_pos haM]
    congr 2
    refine sum_congr rfl (fun j _ => ?_)
    unfold branchWith
    by_cases hp : j.Prime
    · rw [if_pos hp, if_pos hp]
      by_cases hd : j ∣ b
      · have hjb : j ≤ b := Nat.le_of_dvd hb hd
        have hja : a * j ≤ M := (Nat.mul_le_mul_left a hjb).trans hcap
        have heq : a * j * (b / j) = a * b := by
          rw [Nat.mul_assoc, Nat.mul_comm j (b / j), Nat.div_mul_cancel hd]
        rw [if_pos ⟨hd, hja⟩, if_pos hd]
        exact ih _ _ _ (Nat.mul_pos ha hp.pos) (Nat.div_pos hjb hp.pos)
          (heq ▸ hcap)
      · simp [hd]
    · rw [if_neg hp, if_neg hp]
      exact ih a j b ha hb hcap

def retained (t M b : ℕ) : ℝ :=
  if b ∈ Icc 1 M then attempt t M 1 M b * ((b : ℝ) / M) else 0

theorem retained_converges (M b : ℕ) (hb : b ∈ Icc 1 M) :
    Tendsto (fun t => retained t M b) atTop (𝓝 (constant M / M)) := by
  obtain ⟨hbpos, hbM⟩ := mem_Icc.mp hb
  have hc : 1 * b ≤ M := by simpa using hbM
  simpa only [retained, if_pos hb,
    attempt_eq_run _ M 1 M b (by decide) hbpos hc] using
    thinned M b hbpos hbM

def acceptance (t M : ℕ) : ℝ := ∑ b ∈ Icc 1 M, retained t M b

theorem acceptance_converges (M : ℕ) (hM : 0 < M) :
    Tendsto (fun t => acceptance t M) atTop (𝓝 (constant M)) := by
  have H := tendsto_finsetSum (Icc 1 M) (fun b hb => retained_converges M b hb)
  classical
  have hcard : (Icc 1 M).card = M := by simp [Nat.card_Icc]
  rw [sum_const, hcard, nsmul_eq_mul,
    mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')] at H
  exact H

theorem normalized_output_converges (M b : ℕ) (hb : b ∈ Icc 1 M) :
    Tendsto (fun t => retained t M b / acceptance t M) atTop
      (𝓝 (1 / (M : ℝ))) := by
  have hM : 0 < M := (mem_Icc.mp hb).1.trans (mem_Icc.mp hb).2
  have hC := (constantBounds M).1.ne'
  have H := (retained_converges M b hb).div (acceptance_converges M hM) hC
  have eq : constant M / (M : ℝ) / constant M = 1 / (M : ℝ) := by
    field_simp [hC, Nat.cast_ne_zero.mpr hM.ne']
  rwa [eq] at H

/-- The mass on independent retries, indexed by the number of earlier
rejected trials, sums to the uniform output probability. -/
theorem eventual_output (M b : ℕ) (hb : b ∈ Icc 1 M) :
    HasSum (fun k : ℕ => (1 - constant M) ^ k * (constant M / (M : ℝ)))
      (1 / (M : ℝ)) := by
  have hM : (0 : ℝ) < M :=
    Nat.cast_pos.mpr ((mem_Icc.mp hb).1.trans (mem_Icc.mp hb).2)
  obtain ⟨hC, hC1⟩ := constantBounds M
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hC1)
    (sub_lt_self 1 hC)).mul_right (constant M / (M : ℝ))
  have he : (1 - (1 - constant M))⁻¹ * (constant M / (M : ℝ)) = 1 / (M : ℝ) := by
    rw [sub_sub_cancel]
    field_simp [hC.ne', hM.ne']
  rwa [he] at h

end KalaiCappedDraw

#print axioms KalaiCappedDraw.attempt_eq_run
#print axioms KalaiCappedDraw.retained_converges
#print axioms KalaiCappedDraw.acceptance_converges
#print axioms KalaiCappedDraw.normalized_output_converges
#print axioms KalaiCappedDraw.eventual_output
