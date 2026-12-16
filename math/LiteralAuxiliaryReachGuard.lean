module

public import LateAuxiliarySchedule

@[expose] public section

/-! Astra 6.2. The minimum Euclidean-rank height is reached at every
fixed admissible limiting schedule. -/
namespace LiteralAuxiliaryReachGuard
open Filter Real LateAuxiliarySchedule
open FifthOwnRationalPopulation (workScale workTop)
open scoped Topology
set_option maxHeartbeats 2100000

theorem height {k : ℕ} (late : 12≤k) : ∀ᶠ N : ℕ in atTop,16≤fieldHeight k N := by
  have a : 0<base k := (by norm_num : (0:ℝ)<95/100).trans_le (baseRange late).1
  have dp : 0<du k := div_pos (mul_pos (by norm_num) a) (by norm_num)
  let x : ℝ := 1/du k
  have xp : 0<x := one_div_pos.mpr dp
  let c := x/2
  have cp : 0<c := half_pos xp
  have lc : Tendsto (fun _ : ℕ=>c) atTop (𝓝 c) := tendsto_const_nhds
  have lower := lc.eventually_lt (physicalFamily late).2.1 (half_lt_self xp)
  filter_upwards [lower,workTop.eventually_gt_atTop 0,
    workTop.eventually_ge_atTop (log 16/c)] with N ratio Wp large
  have rate : c*workScale N<log (fieldHeight k N:ℝ) := (lt_div_iff₀ Wp).mp ratio
  have comp : log (16:ℝ)≤c*workScale N := by
    simpa only [mul_comm] using (div_le_iff₀ cp).mp large
  have pos : 0<(fieldHeight k N:ℝ) := by
    by_contra notPositive
    have zero : (fieldHeight k N:ℝ)=0 := le_antisymm (le_of_not_gt notPositive) (Nat.cast_nonneg _)
    rw [zero,log_zero] at rate
    exact (not_lt_of_ge (mul_nonneg cp.le Wp.le)) rate
  exact Nat.cast_le.mp ((log_le_log_iff (by norm_num) pos).mp (comp.trans rate.le))

end LiteralAuxiliaryReachGuard
set_option linter.hashCommand false in
#print axioms LiteralAuxiliaryReachGuard.height
