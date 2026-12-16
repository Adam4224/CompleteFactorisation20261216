module

public import KalaiWork

@[expose] public section

/-! Astra 6.2. Survival probabilities and the expected number of choices
of the decreasing chain, including self-transitions and the terminal draw. -/

noncomputable section
namespace KalaiVisitMean
open Finset Filter KalaiWork KalaiProductLaw
open scoped BigOperators Classical Topology

/-- Probability that the uncapped trial has not terminated after `t` draws. -/
def survival : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, m => (∑ j ∈ Icc 2 m, survival t j) / m

/-- Probability that the trial with product cap `M` has neither stopped
at one nor aborted, starting from a (viable) accumulated product `a`. -/
def cappedSurvival : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 1
  | t + 1, M, a, m =>
      (∑ j ∈ Icc 2 m, if j.Prime then
        if a * j ≤ M then cappedSurvival t M (a * j) j else 0
      else cappedSurvival t M a j) / m

theorem survival_nonneg (t m : ℕ) : 0 ≤ survival t m := by
  induction t generalizing m with
  | zero => simp [survival]
  | succ t ih => exact div_nonneg (sum_nonneg (fun j _ => ih j)) (Nat.cast_nonneg m)

theorem capped_bound (t M a m : ℕ) :
    0 ≤ cappedSurvival t M a m ∧ cappedSurvival t M a m ≤ survival t m := by
  induction t generalizing a m with
  | zero => simp [survival, cappedSurvival]
  | succ t ih =>
    rw [cappedSurvival, survival]
    have h (j : ℕ) : 0 ≤ (if j.Prime then
        if a * j ≤ M then cappedSurvival t M (a * j) j else 0
        else cappedSurvival t M a j) ∧
        (if j.Prime then if a * j ≤ M then cappedSurvival t M (a * j) j else 0
        else cappedSurvival t M a j) ≤ survival t j := by
      split_ifs
      · exact ih (a * j) j
      · exact ⟨le_rfl, survival_nonneg t j⟩
      · exact ih a j
    exact ⟨div_nonneg (sum_nonneg (fun j _ => (h j).1)) (Nat.cast_nonneg m),
      div_le_div_of_nonneg_right (sum_le_sum (fun j _ => (h j).2)) (Nat.cast_nonneg m)⟩

theorem steps_eq_sum (t m : ℕ) :
    steps t m = ∑ i ∈ range t, survival i m := by
  induction t generalizing m with
  | zero => simp [steps]
  | succ t ih =>
    rw [steps, sum_range_succ', survival]
    simp_rw [ih, survival]
    rw [sum_comm, sum_div]
    ring

private theorem continuation_bound (M m : ℕ) (hm : 0 < m) (hmM : m ≤ M)
    (q : ℝ) (hq : 0 ≤ q) :
    (∑ _j ∈ Icc 2 m, q) / (m : ℝ) ≤ q * (1 - 1 / (M : ℝ)) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcard : ((Icc 2 m).card : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.card_Icc, show m + 1 - 2 = m - 1 by omega,
      Nat.cast_sub hm, Nat.cast_one]
  rw [sum_const, nsmul_eq_mul, hcard,
    show ((m : ℝ) - 1) * q / m = q * (1 - 1 / m) by field_simp [hmR.ne']]
  have h := one_div_le_one_div_of_le hmR (Nat.cast_le.mpr hmM)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hq

theorem survival_geometric (M t m : ℕ) (hm : 0 < m) (hmM : m ≤ M) :
    survival t m ≤ (1 - 1 / (M : ℝ)) ^ t := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (hm.trans_le hmM)
  have hq : 0 ≤ 1 - 1 / (M : ℝ) :=
    sub_nonneg.mpr ((div_le_one hM).mpr (by exact_mod_cast hm.trans_le hmM))
  induction t generalizing m with
  | zero => simp [survival]
  | succ t ih =>
    rw [survival, pow_succ]
    apply le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m))
      (continuation_bound M m hm hmM _ (pow_nonneg hq t))
    exact sum_le_sum fun j hj =>
      ih j ((show 0 < 2 by decide).trans_le (mem_Icc.mp hj).1)
        ((mem_Icc.mp hj).2.trans hmM)

theorem mean_monotone : Monotone mean := by
  apply monotone_nat_of_le_succ
  intro m
  by_cases hm : m = 0
  · simp [hm, mean]
  rw [increment m (Nat.pos_of_ne_zero hm)]
  exact le_add_of_nonneg_right (by positivity)

theorem mean_error (M t m : ℕ) (hm : 0 < m) (hmM : m ≤ M) :
    mean m - steps t m ≤ mean M * (1 - 1 / (M : ℝ)) ^ t := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (hm.trans_le hmM)
  have hq : 0 ≤ 1 - 1 / (M : ℝ) :=
    sub_nonneg.mpr ((div_le_one hM).mpr (by exact_mod_cast hm.trans_le hmM))
  induction t generalizing m with
  | zero => simpa [steps] using mean_monotone hmM
  | succ t ih =>
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hmean : mean m = 1 + (∑ j ∈ Icc 2 m, mean j) / (m : ℝ) := by
      field_simp [hmR.ne']
      nlinarith only [first m hm]
    have he :
        mean m - steps (t + 1) m = (∑ j ∈ Icc 2 m, (mean j - steps t j)) / (m : ℝ) := by
      rw [sum_sub_distrib, sub_div, steps, hmean]
      ring
    rw [he, pow_succ, ← mul_assoc]
    apply le_trans (div_le_div_of_nonneg_right ?_ hmR.le)
      (continuation_bound M m hm hmM _ (mul_nonneg (pos M) (pow_nonneg hq t)))
    exact sum_le_sum fun j hj =>
      ih j ((show 0 < 2 by decide).trans_le (mem_Icc.mp hj).1)
        ((mem_Icc.mp hj).2.trans hmM)

private theorem geometric_limit (M : ℕ) (hM : 0 < M) :
    Tendsto (fun t : ℕ => (1 - 1 / (M : ℝ)) ^ t) atTop (𝓝 0) := by
  have hmR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr ((div_le_one hmR).mpr (by exact_mod_cast hM)))
    (sub_lt_self _ (one_div_pos.mpr hmR))

theorem terminates (M : ℕ) (hM : 0 < M) :
    Tendsto (fun t => survival t M) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (geometric_limit M hM)
  · exact fun t => survival_nonneg t M
  · exact fun t => survival_geometric M t M hM le_rfl

theorem capped_terminates (M : ℕ) (hM : 0 < M) :
    Tendsto (fun t => cappedSurvival t M 1 M) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (terminates M hM)
    (fun t => (capped_bound t M 1 M).1) (fun t => (capped_bound t M 1 M).2)

theorem expected_draws (M : ℕ) (hM : 0 < M) :
    HasSum (fun t => survival t M) (1 + (_root_.harmonic (M - 1) : ℝ)) := by
  change HasSum (fun t => survival t M) (mean M)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun t => survival_nonneg t M) _).mpr
  simp_rw [← steps_eq_sum]
  have hu : Tendsto (fun t => mean M * (1 - 1 / (M : ℝ)) ^ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (geometric_limit M hM).const_mul (mean M)
  have he : Tendsto (fun t => mean M - steps t M) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun t => sub_nonneg.mpr (truncated t M hM)) (fun t => mean_error M t M hM le_rfl)
  simpa only [sub_zero, sub_sub_cancel] using he.const_sub (mean M)

theorem capped_expected_draws (M : ℕ) (hM : 0 < M) :
    Summable (fun t => cappedSurvival t M 1 M) ∧
      (∑' t, cappedSurvival t M 1 M) ≤ 1 + (_root_.harmonic (M - 1) : ℝ) := by
  have h := expected_draws M hM
  have hc : Summable (fun t => cappedSurvival t M 1 M) :=
    Summable.of_nonneg_of_le (fun t => (capped_bound t M 1 M).1)
      (fun t => (capped_bound t M 1 M).2) h.summable
  exact ⟨hc, h.tsum_eq ▸ hc.tsum_le_tsum (fun t => (capped_bound t M 1 M).2) h.summable⟩

/-- A retry incurs its unconditional cost whenever all earlier trials
rejected, so the geometric sum uses the mean cost of one capped trial. -/
theorem expected_retry_draws (M : ℕ) (hM : 0 < M) :
    (HasSum (fun k : ℕ => (1 - constant M) ^ k * (∑' t, cappedSurvival t M 1 M))
      ((∑' t, cappedSurvival t M 1 M) / constant M)) ∧
      (∑' t, cappedSurvival t M 1 M) / constant M ≤
        (1 + (_root_.harmonic (M - 1) : ℝ)) / constant M := by
  obtain ⟨hc, hc1⟩ := constantBounds M
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hc1)
    (sub_lt_self 1 hc)).mul_right (∑' t, cappedSurvival t M 1 M)
  rw [sub_sub_cancel, mul_comm] at h
  exact ⟨by simpa only [div_eq_mul_inv] using h,
    div_le_div_of_nonneg_right (capped_expected_draws M hM).2 hc.le⟩

end KalaiVisitMean

#print axioms KalaiVisitMean.survival_geometric
#print axioms KalaiVisitMean.terminates
#print axioms KalaiVisitMean.capped_terminates
#print axioms KalaiVisitMean.expected_draws
#print axioms KalaiVisitMean.capped_expected_draws
#print axioms KalaiVisitMean.expected_retry_draws
