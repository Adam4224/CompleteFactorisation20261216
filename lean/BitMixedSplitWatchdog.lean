module

public import BitMixedSplitEpoch
public import Batteries.Tactic.OpenPrivate
import all BitEpochCostCutoff

@[expose] public section

/-! Astra 6.2. The executable watchdog uses its own finite allowance.
The longer analysis run is used only to bound the lost successful paths. -/
namespace BitMixedSplitWatchdog
open FairRestartDeadline FairStoppedSuffix.Reader BitEpochCostBudget BitEpochCostClock
open BitEpochCostCutoff
open private uniform_difference from BitEpochCostCutoff

variable {σ α : Type*}

/-- Fuel at least the allowance cannot change a priced instruction run.
Every instruction which can continue pays at least one unit. -/
theorem run_fuel (step : σ→BitEpochCostCutoff.Instruction σ α) (budget fuel : ℕ) (s : σ)
    (bits : List Bool) (enough : budget≤fuel) :
    run step fuel budget s bits=run step budget budget s bits := by
  induction budget using Nat.strong_induction_on generalizing fuel s bits with
  | ind budget ih =>
    cases budget with
    | zero =>
      cases fuel with
      | zero => rfl
      | succ n => cases tag : step s <;> simp [run,tag]
    | succ b =>
      cases fuel with
      | zero => omega
      | succ n =>
        cases tag : step s with
        | halt a => simp only [run,tag]
        | work x t =>
          by_cases fits : x+1≤b+1
          · have lhs := ih (b+1-(x+1)) (by omega) n t bits (by omega)
            have rhs := ih (b+1-(x+1)) (by omega) b t bits (by omega)
            simp only [run,tag,if_pos fits,lhs,rhs]
          · simp only [run,tag,if_neg fits]
        | fair x l r =>
          by_cases fits : x+1≤b+1
          · cases bits with
            | nil => simp only [run,tag,if_pos fits]
            | cons bit rest =>
              have lhs := ih (b+1-(x+1)) (by omega) n (if bit then r else l) rest (by omega)
              have rhs := ih (b+1-(x+1)) (by omega) b (if bit then r else l) rest (by omega)
              simp only [run,tag,if_pos fits,lhs,rhs]
          · simp only [run,tag,if_neg fits]

/-- Work on successful long runs alone suffices to pay for lost successes. -/
noncomputable def successfulWork (step : σ→BitEpochCostCutoff.Instruction σ α) (s : σ)
    (fuel words budget : ℕ) : ℝ :=
  uniform words (fun bits => ((run step fuel budget s bits).paid:ℝ)*
    event (fun tape => (run step fuel budget s tape).result.isSome) bits)

theorem success_loss (step : σ→BitEpochCostCutoff.Instruction σ α) (s : σ) (fuel words small large : ℕ)
    (room : small≤large) :
    ((small:ℝ)+1)*(success step s fuel words large-success step s fuel words small)≤
      successfulWork step s fuel words large := by
  unfold BitEpochCostClock.success successfulWork
  rw [←uniform_difference]
  apply BitEpochCostBudget.uniform_mono
  intro bits
  simp only [run_trace]
  let t := trace step fuel s bits
  have out := (same_prefix t room).2
  by_cases fits : (observe t large).paid≤small
  · rw [if_pos fits] at out
    change ((small:ℝ)+1)*(_-_)≤_
    simp only [event,show (observe (trace step fuel s bits) small).result =
      (observe (trace step fuel s bits) large).result from out,sub_self,mul_zero]
    apply mul_nonneg (Nat.cast_nonneg _)
    split <;> norm_num
  · rw [if_neg fits] at out
    have debit : (small:ℝ)+1≤(observe t large).paid := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge fits)
    change ((small:ℝ)+1)*(_-_)≤_
    have none : (observe (trace step fuel s bits) small).result=none := out
    cases found : (observe (trace step fuel s bits) large).result with
    | none => simp [event,none,found]
    | some a => simpa [event,none,found,t] using debit

def epoch (step : σ→BitEpochCostCutoff.Instruction σ α) (limit mount extra : ℕ) (s : σ) : Epoch α :=
  BitEpochCostExpansion.chargedEpoch step limit limit mount extra s

theorem ticks (step : σ→BitEpochCostCutoff.Instruction σ α) (s : σ) (limit mount extra : ℕ) :
    (epoch step limit mount extra s).ticks≤(charge mount extra limit:ℝ) := by
  have law := BitEpochCostExpansion.charge_law step limit limit mount extra limit s le_rfl
  have cost : expectedWork step s limit limit limit≤(limit:ℝ) := by
    rw [expectedWork,←uniform_const limit (limit:ℝ)]
    apply BitEpochCostBudget.uniform_mono
    intro w
    rw [run_trace]
    exact_mod_cast (within (trace step limit s w) limit).2
  change (BitEpochCostExpansion.chargedEpoch step limit limit mount extra s).ticks≤_
  rw [law.1]
  unfold charge
  push_cast
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left cost 1) (by positivity)) _

theorem epoch_success (step : σ→BitEpochCostCutoff.Instruction σ α) (s : σ) (small mount extra fuel words : ℕ)
    (enoughFuel : small≤fuel) (enoughWords : fuel≤words) :
    1-(epoch step small mount extra s).fail=success step s fuel words small := by
  have law := BitEpochCostExpansion.charge_law step small small mount extra words s
    (enoughFuel.trans enoughWords)
  change 1-(BitEpochCostExpansion.chargedEpoch step small small mount extra s).fail=_
  rw [law.2]
  unfold BitEpochCostClock.success
  congr 1
  funext w
  unfold event
  exact congrArg (fun z : Bill α => if z.result.isSome then (1:ℝ) else 0)
    (run_fuel step small fuel s w enoughFuel).symm

theorem epoch_debit (step : σ→BitEpochCostCutoff.Instruction σ α) (s : σ)
    (small large mount extra fuel words : ℕ) (room : small≤large)
    (enoughFuel : small≤fuel) (enoughWords : fuel≤words) :
    success step s fuel words large-successfulWork step s fuel words large/((small:ℝ)+1)≤
      1-(epoch step small mount extra s).fail := by
  rw [epoch_success step s small mount extra fuel words enoughFuel enoughWords]
  have debit := success_loss step s fuel words small large room
  have loss := (le_div_iff₀ (show 0<(small:ℝ)+1 by positivity)).2
    (by simpa only [mul_comm] using debit)
  linarith only [loss]

end BitMixedSplitWatchdog

set_option linter.hashCommand false in
#print axioms BitMixedSplitWatchdog.epoch_debit
