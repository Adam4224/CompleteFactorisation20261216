module

public import BitEpochCostClock
public import BitInstructionEpoch
public import Batteries.Tactic.OpenPrivate
import all BitInstructionEpoch

@[expose] public section

/-! The supervisor adds its work to the same compiled fair body. -/
namespace BitEpochCostExpansion
open FairStoppedSuffix FairStoppedSuffix.Reader FairRestartDeadline PrintedDovetailRound
open BitEpochCostCutoff BitEpochCostBudget BitEpochCostClock BitInstructionEpoch
open private units_stats from BitInstructionEpoch
set_option maxHeartbeats 1900000

/-- Reprice work and place a fair bit after the charged prefix of its
instruction. No new fair branches are introduced by the supervisor. -/
def scale {α : Type*} (extra : ℕ) : Epoch α→Epoch α
  | .finish a => .finish a
  | .work t => units (extra+1) (scale extra t)
  | .flip l r => units extra (.flip (scale extra l) (scale extra r))

theorem scale_ticks {α : Type*} (extra : ℕ) (e : Epoch α) :
    (scale extra e).ticks=((extra:ℝ)+1)*e.ticks := by
  induction e with
  | finish _a => simp only [scale,Epoch.ticks,mul_zero]
  | work _t ih => simp only [scale,(units_stats _ _).1,ih,Epoch.ticks,Nat.cast_add,Nat.cast_one]; ring
  | flip _l _r ihL ihR => simp only [scale,(units_stats _ _).1,Epoch.ticks,ihL,ihR]; ring

theorem scale_fail {α : Type*} (extra : ℕ) (e : Epoch α) : (scale extra e).fail=e.fail := by
  induction e with
  | finish _a => rfl
  | work _t ih => simp only [scale,(units_stats _ _).2,Epoch.fail,ih]
  | flip _l _r ihL ihR => simp only [scale,(units_stats _ _).2,Epoch.fail,ihL,ihR]

def finishWork {α : Type*} (cleanup : ℕ) : Epoch α→Epoch α
  | .finish a => units cleanup (.finish a)
  | .work t => .work (finishWork cleanup t)
  | .flip l r => .flip (finishWork cleanup l) (finishWork cleanup r)

private theorem finish_stats {α : Type*} (cleanup : ℕ) (e : Epoch α) :
    (finishWork cleanup e).ticks=e.ticks+cleanup ∧ (finishWork cleanup e).fail=e.fail := by
  induction e with
  | finish a =>
    constructor
    · simpa only [finishWork,Epoch.ticks,add_zero,zero_add] using (units_stats cleanup (.finish a)).1
    · exact (units_stats cleanup (.finish a)).2
  | work _t ih =>
    constructor
    · simp only [finishWork,Epoch.ticks,ih.1,add_assoc]
    · exact ih.2
  | flip _l _r ihL ihR =>
    constructor
    · simp only [finishWork,Epoch.ticks,ihL.1,ihR.1]
      ring
    · simp only [finishWork,Epoch.fail,ihL.2,ihR.2]

def chargedEpoch {σ α : Type*} (next : σ→BitEpochCostCutoff.Instruction σ α) (fuel budget mount extra : ℕ) (s : σ) : Epoch α :=
  units mount (finishWork (extra+1) (scale extra (compile next fuel budget s)))

theorem charge_law {σ α : Type*} (next : σ→BitEpochCostCutoff.Instruction σ α) (fuel budget mount extra wordLength : ℕ)
    (s : σ) (enough : fuel≤wordLength) :
    (chargedEpoch next fuel budget mount extra s).ticks =
      (mount:ℝ)+(extra+1:ℝ)*(expectedWork next s fuel wordLength budget+1) ∧
    1-(chargedEpoch next fuel budget mount extra s).fail = success next s fuel wordLength budget := by
  have h := same_run next fuel budget wordLength s enough
  constructor
  · simp only [chargedEpoch,(units_stats _ _).1,(finish_stats _ _).1,scale_ticks,h.1,Nat.cast_add,Nat.cast_one,expectedWork]
    ring
  · simp only [chargedEpoch,(units_stats _ _).2,(finish_stats _ _).2,scale_fail,h.2]
    have pay (w : List Bool) : miss (BitEpochCostCutoff.run next fuel budget s w).result =
        1+(-1:ℝ)*event (fun tape=>(BitEpochCostCutoff.run next fuel budget s tape).result.isSome) w := by
      cases e : (BitEpochCostCutoff.run next fuel budget s w).result <;> norm_num [miss,event,e]
    simp_rw [pay]
    rw [uniform_linear]
    unfold success
    ring

end BitEpochCostExpansion

set_option linter.hashCommand false in
#print axioms BitEpochCostExpansion.charge_law
