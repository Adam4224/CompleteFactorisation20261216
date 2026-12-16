module

public import BitZPrice
import all BitEpochCostExpansion
import all BitInstructionEpoch

@[expose] public section

/-! Use one scheduler tick per admitted heap instruction. Charging the
physical implementation separately only needs a polynomial factor per
tick, uniformly over the round. The earlier charged epoch already
dominates the unit epoch in the composite price inequality. -/
noncomputable section
namespace BitZUnit
open BitXCode BitXInterface BitInstructionEpoch BitEpochCostExpansion
open FairRestartDeadline PrintedDovetailRound BitFactoringProgram
open LateAuxiliarySchedule (epsilon)
open PrintedScheduleCoefficient (pivot)
open Filter
open private units_stats from BitInstructionEpoch
open private finish_stats from BitEpochCostExpansion
set_option maxHeartbeats 2000000

def simple {N : ℕ} (a : Invocation N) :=
  compile a.next a.limit a.limit a.entry

theorem price_le {N : ℕ} (a : Invocation N) :
    (simple a).fail = a.epoch.fail ∧ (simple a).ticks ≤ a.epoch.ticks := by
  unfold Invocation.epoch chargedEpoch
  simp only [(units_stats _ _).1,(units_stats _ _).2,(finish_stats _ _).1,
    (finish_stats _ _).2,scale_ticks,scale_fail,Nat.cast_add,Nat.cast_one]
  change _ ∧ (simple a).ticks ≤ (a.mount:ℝ) +
    (((a.extra:ℝ)+1)*(simple a).ticks + (a.extra+1:ℝ))
  refine ⟨rfl,?_⟩
  have h := (Epoch.nonneg (simple a)).1
  nlinarith [mul_nonneg (Nat.cast_nonneg a.extra : (0:ℝ) ≤ a.extra) h]

def epoch (p : T) : Attempts := fun N k => simple (BitZPrice.run p N k)

theorem transfer {p : T} {k : ℕ} {c : ℝ}
    (h : BitScheduleLimsup.CompositePrice (BitZPrice.epoch p) k c) :
    BitScheduleLimsup.CompositePrice (epoch p) k c := by
  filter_upwards [h] with N hn
  intro test
  obtain ⟨q,pos,lo,hi⟩ := hn test
  have cmp : (epoch p N k).fail = (BitZPrice.epoch p N k).fail ∧
      (epoch p N k).ticks ≤ (BitZPrice.epoch p N k).ticks := price_le (BitZPrice.run p N k)
  exact ⟨q,pos,by rw [cmp.1]; exact lo,
    (div_le_div_of_nonneg_right (add_le_add_left cmp.2 _) pos.le).trans hi⟩

theorem composite {p : T} {k : ℕ} (late : 15 ≤ k)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) (budget : BitYWork.Budget p k rh grh) :
    BitScheduleLimsup.CompositePrice (epoch p) k (pivot k + 3 * epsilon k) :=
  transfer (BitZPrice.composite late rh grh region budget)

end BitZUnit

set_option linter.hashCommand false in
#print axioms BitZUnit.composite
