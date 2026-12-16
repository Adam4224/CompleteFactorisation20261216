module

public import LateInternalProfile

@[expose] public section

/-! Astra 6.2. Every scheduled positive main depth lies in the checked interval. Fixed tail constants are admissible at the printed threshold. -/
noncomputable section
namespace LateInternalDepths
open Filter Real IntegerInputScales FifthWindowCase
open NativeLateMainSchedule LateInternalGeometry LateInternalProfile
open scoped Topology

theorem all {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀j : ℕ,eligible k N (levelBits k N (j+1)):=by
  filter_upwards [reserveReady late] with N h
  intro j
  induction j with
  | zero => exact ⟨h.2.2.2.1.le,le_rfl⟩
  | succ j ih =>
    have step:=stepDrop late h.1 ih.1 h.2.1
    exact ⟨step.1,step.2.1.trans ih.2⟩

theorem price (C : ℝ) : ∀ᶠ N : ℕ in atTop,C*(D N)^(-7*B N)≤(D N)^(-3*B N):=by
  filter_upwards [Dtop.eventually_ge_atTop C,geometry,IntegerInputScales.schedule 2] with N cap g par
  have pos:=zero_lt_one.trans_le g.1
  calc
    _ ≤ D N*(D N)^(-7*B N):=mul_le_mul_of_nonneg_right cap (rpow_nonneg pos.le _)
    _ = (D N)^(1+-7*B N):=by
      conv_lhs => arg 1;rw [←rpow_one (D N)]
      exact (rpow_add pos _ _).symm
    _ ≤ _:=rpow_le_rpow_of_exponent_le g.1 (by linarith only [par.2.2.2.2.1])
end LateInternalDepths
#print axioms LateInternalDepths.all
#print axioms LateInternalDepths.price
