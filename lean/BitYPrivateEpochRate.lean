module

public import BitYPrivateJoinedReserve
public import BitYPrivateScreenRate

@[expose] public section

/-! The initial deterministic reserve for screening and source launches
uses the two independent caps on the initialized table. -/
noncomputable section
namespace BitYPrivate

open Filter Real IntegerInputScales
open MainPrivateScreenScan (zeroCounts)
open BitReachedDescentCharge (perLaunchBudget)

theorem initial_joined_reserve_eventually {k : ℕ} (late : 15≤k) (d : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ columns : ℕ, let caps := BitPrivateInitializedSlot.caps k N columns
      (joinedReserve caps (gateFee d k N) (perLaunchBudget N) zeroCounts:ℝ)≤
        exp ((PrintedScheduleCoefficient.pivot k-1/2000)*H N)+exp ((19221/10000:ℝ)*H N) := by
  filter_upwards [initial_gate_reserve_eventually late d,BitReachedDescentCharge.total_budget late,
    eventually_gt_atTop (0:ℕ)] with N screens launches pos
  intro columns
  simp only [joinedReserve,zeroCounts,Nat.sub_zero,Nat.cast_add]
  refine add_le_add (screens columns) ?_
  rw [BitPrivateInitializedSlot.caps_eq pos]
  exact launches columns

end BitYPrivate
