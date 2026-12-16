module

public import BitYJoin
public import BitYBatchFits
public import BitEpochCostPreliminary

@[expose] public section

/-! Convert a finite preliminary visit estimate to the allowance used
by the joined phase, with the same stage and packet factors. -/
noncomputable section
namespace BitYPre

open BitXCode BitXHeap Filter Real IntegerInputScales
open PrintedSmallFactorPreliminary (stageUnits wordBits)
open PrintedScheduleCoefficient (pivot)
open LateAuxiliarySchedule (epsilon)

theorem preliminary_scale {k : ℕ} (late : 15 ≤ k) :
    ∀ᶠ N : ℕ in atTop, 1+stageUnits N+wordBits N ≤ BitYRate.h k N := by
  have square : sqrt (500/1077:ℝ) ≤ (7/10:ℝ) := by
    apply (sqrt_le_iff).mpr
    norm_num
  have gap : BitEpochCostPreliminary.stageRate < (3/2:ℝ) := by
    unfold BitEpochCostPreliminary.stageRate
    linarith only [square]
  have edge : (3/2:ℝ) < pivot k + epsilon k / 8 :=
    by linarith only [BitYBatchFits.pivot_lower late,BitYCutoff.e_pos k]
  filter_upwards [BitEpochCostPreliminary.repriced 1 (3/2) (by norm_num) gap 0,
    BitYCutoff.lower (BitYRate.h_pos k) (BitYRate.h_limit late) edge] with N base target
  have cap := base.trans target
  exact_mod_cast (show (1:ℝ)+(stageUnits N:ℝ)+(wordBits N:ℝ) ≤ BitYRate.h k N by
    simpa only [pow_zero,mul_one,one_mul] using cap)

theorem initial_of_finite {p : T} {k A m : ℕ} (late : 15 ≤ k)
    (checked : ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false → ∀ w : Word,
      BitYPhase.time p N k w ≤ A*(1+N.size)^m*(1+stageUnits N+wordBits N)) :
    BitYPhase.InitialCost p k := by
  refine ⟨A,m,?_⟩
  filter_upwards [checked,preliminary_scale late] with N work scale
  intro test w
  exact (work test w).trans (Nat.mul_le_mul_left _ (scale.trans (Nat.le_add_left _ _)))

end BitYPre
