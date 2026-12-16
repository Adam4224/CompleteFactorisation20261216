module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Keep the first two positive terms of the real zeta series
and estimate the remaining tail by the integral from 2. -/

noncomputable section
namespace BitGenusZetaTail

open Filter MeasureTheory Set
open scoped BigOperators Topology

theorem zeta_le {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, (n : ℝ) ^ (-s)) ≤ 1 + (2 : ℝ) ^ (-s) + (2 : ℝ) ^ (1 - s) / (s - 1) := by
  let f (n : ℕ) : ℝ := (n : ℝ) ^ (-s)
  have sm : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have sm_tail : Summable (fun n : ℕ => f (n + 3)) := (summable_nat_add_iff 3).2 sm
  have hpow : -s < -1 := by linarith
  have tail : (∑' n : ℕ, f (n + 3)) ≤ (2 : ℝ) ^ (1 - s) / (s - 1) := by
    apply le_of_tendsto' sm_tail.hasSum.tendsto_sum_nat
    intro N
    have hb : 2 ≤ 2 + N := by omega
    have hb' : (2 : ℝ) ≤ ((2 + N : ℕ) : ℝ) := by exact_mod_cast hb
    have anti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Icc ((2 : ℕ) : ℝ) ((2 + N : ℕ) : ℝ)) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow_of_nonpos ((by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ)).trans_le hx.1)
        hxy (by linarith)
    calc
      (∑ n ∈ Finset.range N, f (n + 3)) = ∑ j ∈ Finset.Ico 2 (2 + N), f (j + 1) := by
        rw [Finset.sum_Ico_eq_sum_range, show 2 + N - 2 = N by omega]
        apply Finset.sum_congr rfl
        intro n _
        rw [show n + 3 = 2 + n + 1 by omega]
      _ ≤ ∫ x in (2 : ℝ)..((2 + N : ℕ) : ℝ), x ^ (-s) := by
        simpa [f] using anti.sum_le_integral_Ico hb
      _ ≤ ∫ x in Ioi (2 : ℝ), x ^ (-s) := by
        rw [intervalIntegral.integral_of_le hb']
        refine setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt hpow (by norm_num)) ?_ ?_
        · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2 : ℝ)))] with x hx
          change (2 : ℝ) < x at hx
          exact Real.rpow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) hx.le) _
        · exact Filter.Eventually.of_forall fun _ hx => hx.1
      _ = (2 : ℝ) ^ (1 - s) / (s - 1) := by
        rw [integral_Ioi_rpow_of_lt hpow (by norm_num), show -s + 1 = -(s - 1) by ring,
          neg_div_neg_eq, show -(s - 1) = 1 - s by ring]
  have initialTerms : (∑ n ∈ Finset.range 3, f n) = 1 + (2 : ℝ) ^ (-s) := by
    norm_num [Finset.sum_range_succ, f, Real.zero_rpow (by linarith : -s ≠ 0)]
  change (∑' n : ℕ, f n) ≤ _
  rw [← sm.sum_add_tsum_nat_add 3, initialTerms]
  exact add_le_add_right tail _

end BitGenusZetaTail

set_option linter.hashCommand false in
#print axioms BitGenusZetaTail.zeta_le
