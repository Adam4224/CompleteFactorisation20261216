module

public import BitEpochCostBudget
public import FairRestartDeadline

@[expose] public section

/-! Astra 6.2. Compile a finite program with positive bit prices into the
unit-step fair epoch used by the recursive factoring schedule. The two
expected values refer to precisely the same budget and coin distribution. -/
namespace BitInstructionEpoch
open FairRestartDeadline PrintedDovetailRound FairStoppedSuffix.Reader BitEpochCostBudget

variable {σ α : Type*}

def units : ℕ → Epoch α → Epoch α
  | 0, e => e
  | n+1, e => .work (units n e)

private theorem units_stats (n : ℕ) (e : Epoch α) :
    (units n e).ticks=(n:ℝ)+e.ticks ∧ (units n e).fail=e.fail := by
  induction n with
  | zero => simp [units]
  | succ n ih =>
    simp only [units,Epoch.ticks,Epoch.fail,ih.1,ih.2,Nat.cast_succ,and_true]
    ring

def compile (step : σ→BitEpochCostCutoff.Instruction σ α) : ℕ→ℕ→σ→Epoch α
  | 0,_,s => match step s with
    | .halt a => .finish a
    | _ => .finish none
  | n+1,b,s => match step s with
    | .halt a => .finish a
    | .work x t => if x+1≤b then units (x+1) (compile step n (b-(x+1)) t) else .finish none
    | .fair x l r => if x+1≤b then units x (.flip (compile step n (b-(x+1)) l)
        (compile step n (b-(x+1)) r)) else .finish none

private theorem shifted (m : ℕ) (a : ℝ) (f : List Bool→ℝ) :
    uniform m (fun w=>a+f w)=a+uniform m f := by
  simpa only [one_mul] using uniform_linear m a 1 f

theorem same_run (step : σ→BitEpochCostCutoff.Instruction σ α) (fuel budget words : ℕ) (s : σ) (enough : fuel≤words) :
    (compile step fuel budget s).ticks =
      uniform words (fun w=>((BitEpochCostCutoff.run step fuel budget s w).paid:ℝ)) ∧
    (compile step fuel budget s).fail =
      uniform words (fun w=>miss (BitEpochCostCutoff.run step fuel budget s w).result) := by
  induction fuel generalizing budget words s with
  | zero =>
    cases h : step s <;> simp only [compile,h,BitEpochCostCutoff.run,Epoch.ticks,Epoch.fail,
      Nat.cast_zero,uniform_const,and_self]
  | succ n ih =>
    cases h : step s with
    | halt a =>
      simp only [compile,h,BitEpochCostCutoff.run,Epoch.ticks,Epoch.fail,Nat.cast_zero,uniform_const,and_self]
    | work x t =>
      by_cases fits : x+1≤budget
      · obtain ⟨time,fail⟩:=ih (budget-(x+1)) words t (by omega)
        simp only [compile,h,if_pos fits,BitEpochCostCutoff.run,(units_stats _ _).1,
          (units_stats _ _).2,Nat.cast_add,shifted,time,fail,and_self]
      · simp only [compile,h,if_neg fits,BitEpochCostCutoff.run,Epoch.ticks,Epoch.fail,
          Nat.cast_zero,uniform_const,and_self]
    | fair x l r =>
      cases words with
      | zero => omega
      | succ m =>
        by_cases fits : x+1≤budget
        · obtain ⟨ltime,lfail⟩:=ih (budget-(x+1)) m l (by omega)
          obtain ⟨rtime,rfail⟩:=ih (budget-(x+1)) m r (by omega)
          simp only [compile,h,if_pos fits,BitEpochCostCutoff.run,(units_stats _ _).1,
            (units_stats _ _).2,Epoch.ticks,Epoch.fail,uniform,Bool.false_eq_true,if_false,if_true,
            Nat.cast_add,Nat.cast_one,shifted,ltime,rtime,lfail,rfail,and_true]
          ring
        · simp only [compile,h,if_neg fits,BitEpochCostCutoff.run,Epoch.ticks,Epoch.fail,
            Nat.cast_zero,uniform_const,and_self]

end BitInstructionEpoch
set_option linter.hashCommand false in
#print axioms BitInstructionEpoch.same_run
