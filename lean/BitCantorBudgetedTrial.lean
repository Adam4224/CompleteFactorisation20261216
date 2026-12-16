module

public import BitCantorDenseTrial
public import BitCantorStageCursor
public import BitLazyPrivateClock

@[expose] public section

/-! Before a reached packet check, dense guarded setup, scalar candidate,
or proper-divisor check, the clock reserves a width-dependent debit. No
continuation is evaluated when its debit would cross the deadline. -/
namespace BitCantorBudgetedTrial

open GuardedCantorArithmetic GenusTwoCompositeDraw
open BitCantorDenseStep (Pair)
open BitCantorDenseTrial (reported)
open BitCantorStageCursor (advance scan Coeffs)
open BitLazyPrivateClock (Pending)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

abbrev Reply (n : ℕ) := Option (SmallFactorBranch.Divisor n)

def extra (n z : ℕ) : ℕ :=
  let b := n.size + z.size + 4
  let c := NativeLiteralPrimeTest.constant
  (2^50)*b^12 + 128*(c+1)*(8+c.size)^2*(b+1)^8

def price (n z : ℕ) : ℕ := extra n z+1

def allowance (n z : ℕ) : ℕ := (z+4)*price n z

local instance rangeDec {n : ℕ} (b : Bits n) : Decidable (inRange b) :=
  inferInstanceAs (Decidable (∀ i : Fin 8,(b i).val<n))

inductive State (n : ℕ) where
  | packet (b : Bits n)
  | prelude (b : Bits n)
  | stages (left l : ℕ) (f : Coeffs n) (a : Pair n)
  | factor (d : ℕ)
  | answer (out : Reply n)
  | done

variable {n : ℕ} [NeZero n] [Fact (1<n)]

def step (z : ℕ) : State n → Pending (State n) (Reply n)
  | .packet b => .work (extra n z) fun _ => if inRange b then .prelude b else .done
  | .prelude b => .work (extra n z) fun _ =>
      match BitCantorDenseSetup.setup (fromBits b) with
      | .factor d => .factor d
      | .invalid => .done
      | .ok a => .stages (z+1) 0 a.f ⟨a.u,a.v⟩
  | .stages 0 _ _ _ => .halt (some none)
  | .stages (left+1) l f a => .work (extra n z) fun _ =>
      match advance f l a with
      | .factor d => .factor d
      | .invalid => .done
      | .ok v => .stages left (l+1) f v
  | .factor d => .work (extra n z) fun _ => .answer (reported n (Result.factor d : Result Unit))
  | .answer out => .halt (some out)
  | .done => .halt (some none)

private theorem strip {c b : ℕ} (k : ℕ) (h : (k+1)*c ≤ b) : k*c ≤ b-c := by
  rw [Nat.succ_mul] at h
  omega

private theorem covers (n z k b : ℕ) (h : (k+1)*price n z ≤ b) : price n z ≤ b := by
  rw [Nat.succ_mul] at h
  exact (Nat.le_add_left (price n z) (k*price n z)).trans h

private theorem done (z fuel budget : ℕ) :
    (BitLazyPrivateClock.run (step (n:=n) z) fuel budget .done []).result = some none := by
  cases fuel <;> rfl

private theorem finish (z d fuel budget : ℕ) (fits : price n z ≤ budget) :
    (BitLazyPrivateClock.run (step (n:=n) z) (fuel+1) budget (.factor d) []).result =
      some (reported n (Result.factor d : Result Unit)) := by
  rw [BitLazyPrivateClock.run]
  simp only [step,show extra n z+1 ≤ budget from fits,if_true]
  cases fuel <;> rfl

private theorem stages_finish (z left l fuel budget : ℕ) (f : Coeffs n) (a : Pair n)
    (fuelFits : left+1 ≤ fuel) (budgetFits : (left+1)*price n z ≤ budget) :
    (BitLazyPrivateClock.run (step z) fuel budget (.stages left l f a) []).result =
      some (reported n (scan f left l a)) := by
  induction left generalizing l fuel budget a with
  | zero => cases fuel <;> rfl
  | succ left ih =>
    obtain ⟨fuel,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have chosen : price n z ≤ budget := covers n z (left+1) budget budgetFits
    have rem : (left+1)*price n z ≤ budget-price n z := strip (left+1) budgetFits
    have nextFuel : left+1 ≤ fuel := by omega
    rw [BitLazyPrivateClock.run, scan]
    simp only [step,show extra n z+1 ≤ budget from chosen,if_true]
    cases advance f l a with
    | ok v =>
      simpa only [Result.bind,price] using ih (l+1) fuel (budget-price n z) v nextFuel rem
    | factor d =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      exact finish z d j _ (covers n z left _ rem)
    | invalid => exact done z fuel _

def tick (z budget : ℕ) (b : Bits n) : BitEpochCostCutoff.Bill (Reply n) :=
  BitLazyPrivateClock.run (step z) (z+4) budget (.packet b) []

theorem tick_bound (z budget : ℕ) (b : Bits n) : (tick z budget b).paid ≤ budget :=
  BitLazyPrivateClock.finite_budget _ _ _ _ _

private theorem work_value {σ α : Type*} (move : σ → Pending σ α) (s : σ) (go : Unit → σ)
    (debit fuel budget : ℕ) (act : move s = .work debit go) (fits : debit+1 ≤ budget) :
    (BitLazyPrivateClock.run move (fuel+1) budget s []).result =
      (BitLazyPrivateClock.run move fuel (budget-(debit+1)) (go ()) []).result := by
  simp only [BitLazyPrivateClock.run,act,if_pos fits]

private theorem packet_next (z fuel budget : ℕ) (b : Bits n) (fits : price n z ≤ budget) :
    (BitLazyPrivateClock.run (step z) (fuel+1) budget (.packet b) []).result =
      (BitLazyPrivateClock.run (step z) fuel (budget-price n z)
        (if inRange b then .prelude b else .done) []).result := by
  let go : Unit → State n := fun _ => if inRange b then State.prelude b else State.done
  have act : step z (.packet b) = .work (extra n z) go := rfl
  simpa only [price,go] using @work_value (State n) (Reply n) (step z) (.packet b) go (extra n z) fuel budget act fits

private theorem prelude_next (z fuel budget : ℕ) (b : Bits n) (fits : price n z ≤ budget) :
    (BitLazyPrivateClock.run (step z) (fuel+1) budget (.prelude b) []).result =
      (BitLazyPrivateClock.run (step z) fuel (budget-price n z)
        (match BitCantorDenseSetup.setup (fromBits b) with
         | .factor d => .factor d
         | .invalid => .done
         | .ok a => .stages (z+1) 0 a.f ⟨a.u,a.v⟩) []).result := by
  let go : Unit → State n := fun _ => match BitCantorDenseSetup.setup (fromBits b) with
    | .factor d => State.factor d
    | .invalid => State.done
    | .ok a => State.stages (z+1) 0 a.f ⟨a.u,a.v⟩
  have act : step z (.prelude b) = .work (extra n z) go := rfl
  simpa only [price,go] using @work_value (State n) (Reply n) (step z) (.prelude b) go (extra n z) fuel budget act fits

private theorem prelude_result (z budget : ℕ) (b : Bits n) (enough : (z+3)*price n z ≤ budget) :
    (BitLazyPrivateClock.run (step z) (z+3) budget (.prelude b) []).result =
      some (reported n (BitCantorDenseTrial.run z (fromBits b))) := by
  have rem : (z+2)*price n z ≤ budget-price n z := strip (z+2) enough
  rw [prelude_next z (z+2) budget b (covers n z (z+2) _ enough), BitCantorDenseTrial.run]
  cases BitCantorDenseSetup.setup (fromBits b) with
  | ok a =>
    change (BitLazyPrivateClock.run (step z) (z+2) (budget-price n z)
      (.stages (z+1) 0 a.f ⟨a.u,a.v⟩) []).result =
      some (reported n (BitCantorDenseScalar.stages a.f (SmallFactorLiteralStages.stages n z) ⟨a.u,a.v⟩))
    rw [← BitCantorStageCursor.scan_from_zero a.f z ⟨a.u,a.v⟩]
    exact stages_finish z (z+1) 0 (z+2) _ a.f ⟨a.u,a.v⟩ (Nat.le_refl _) rem
  | factor d => exact finish z d (z+1) _ (covers n z (z+1) _ rem)
  | invalid => exact done z (z+2) _

theorem tick_eq (z budget : ℕ) (b : Bits n) (enough : allowance n z ≤ budget) :
    (tick z budget b).result = some (BitCantorDenseTrial.trial z b) := by
  have prep : (z+3)*price n z ≤ budget-price n z := strip (z+3) enough
  rw [tick,packet_next z (z+3) budget b (covers n z (z+3) budget enough),BitCantorDenseTrial.trial]
  by_cases fit : inRange b
  · simpa only [if_pos fit] using prelude_result z _ b prep
  · simpa only [if_neg fit] using done (n:=n) z (z+3) (budget-price n z)

def execute : BitScreenArithmeticGenusPrefix.Trial := fun n z pos big bits =>
  letI : NeZero n := ⟨pos.ne'⟩
  letI : Fact (1<n) := ⟨big⟩
  ((tick z (allowance n z) bits).result).getD none

theorem exact_trial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    BitScreenArithmeticGenusPrefix.ExactTrial execute := by
  intro n z pos big b
  letI : NeZero n := ⟨pos.ne'⟩
  letI : Fact (1<n) := ⟨big⟩
  change ((tick z (allowance n z) b).result).getD none = _
  rw [tick_eq z _ b (Nat.le_refl _)]
  exact BitCantorDenseTrial.trial_eq rh grh z b

end BitCantorBudgetedTrial

set_option linter.hashCommand false in
#print axioms BitCantorBudgetedTrial.tick_eq
set_option linter.hashCommand false in
#print axioms BitCantorBudgetedTrial.exact_trial
