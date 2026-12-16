module

public import BitMixedSplitWatchdog

@[expose] public section

/-! Reserve the primitive allowance before evaluating its arithmetic or
fair continuation. -/
namespace BitLazyPrivateClock

open BitEpochCostCutoff (Instruction Bill)
set_option maxHeartbeats 1100000

inductive Pending (σ α : Type*) where
  | halt (result : Option α)
  | work (extra : ℕ) (continueWith : Unit → σ)
  | fair (extra : ℕ) (continueWith : Bool → σ)

def strict {σ α : Type*} : Pending σ α → Instruction σ α
  | .halt a => .halt a
  | .work x next => .work x (next ())
  | .fair x next => .fair x (next false) (next true)

def run {σ α : Type*} (step : σ → Pending σ α) : ℕ → ℕ → σ → List Bool → Bill α
  | 0, _, state, _ => match step state with
    | .halt a => ⟨0,0,a⟩
    | _ => ⟨0,0,none⟩
  | fuel+1, budget, state, bits => match step state with
    | .halt a => ⟨0,0,a⟩
    | .work x go =>
      if x+1 ≤ budget then
        let rest := run step fuel (budget-(x+1)) (go ()) bits
        ⟨x+1+rest.paid,rest.draws,rest.result⟩
      else ⟨0,0,none⟩
    | .fair x go =>
      if x+1 ≤ budget then
        match bits with
        | [] => ⟨0,0,none⟩
        | b :: tail =>
          let rest := run step fuel (budget-(x+1)) (go b) tail
          ⟨x+1+rest.paid,rest.draws+1,rest.result⟩
      else ⟨0,0,none⟩

theorem run_eq {σ α : Type*} (step : σ → Pending σ α)
    (fuel budget : ℕ) (state : σ) (bits : List Bool) :
    run step fuel budget state bits = BitEpochCostCutoff.run (fun s => strict (step s)) fuel budget state bits := by
  induction fuel generalizing budget state bits with
  | zero => cases hit : step state <;> simp only [run,BitEpochCostCutoff.run,hit,strict]
  | succ fuel ih =>
    cases hit : step state with
    | halt a => simp only [run,BitEpochCostCutoff.run,hit,strict]
    | work x go => simp only [run,BitEpochCostCutoff.run,hit,strict,ih]
    | fair x go =>
      cases bits with
      | nil => simp only [run,BitEpochCostCutoff.run,hit,strict]
      | cons b tail =>
        cases b <;> simp only [run,BitEpochCostCutoff.run,hit,strict,ih,if_true,if_false,
          Bool.false_eq_true,Nat.add_comm]

theorem finite_budget {σ α : Type*} (step : σ → Pending σ α) (fuel budget : ℕ) (state : σ)
    (bits : List Bool) : (run step fuel budget state bits).paid ≤ budget := by
  rw [run_eq,BitEpochCostCutoff.run_trace]
  exact (BitEpochCostCutoff.within _ _).2

theorem blocked_work {σ α : Type*} (step : σ → Pending σ α) (fuel budget : ℕ) (state : σ)
    (bits : List Bool) (extra : ℕ) (after : Unit → σ) (action : step state = .work extra after)
    (outside : budget < extra+1) : run step (fuel+1) budget state bits = ⟨0,0,none⟩ := by
  simp only [run,action,if_neg (Nat.not_le.mpr outside)]

end BitLazyPrivateClock

set_option linter.hashCommand false in
#print axioms BitLazyPrivateClock.run_eq
