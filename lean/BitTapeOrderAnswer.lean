module

public import BitTapeOrderAnswerPlan

@[expose] public section

namespace BitTape.Order.Answer
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord)
open BitPublicOrderClock BitPublicLiftClock BitPublicModularClock
open MainInternalChildLoop (Outcome)
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term bank Port)
open BitTape.Order.Lift (Slot Mem put call store tick lit literal tick_run cp cp_run mv mv_run erase)
open BitTape.Order.Height (nat)
open BitTape.Order.Evaluate (enc)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {N : ℕ} [NeZero N]

def keep (i : Slot) := decide (i.val≤5)

def block := program.seq (Sweep.program keep)

def price (N d r : ℕ) := 2*fee N d r+0+2

theorem exec (A : ℕ) (l p v : Word) (m : ZMod N) (big : 1<N)
    (pos : 0<l.length) (hp : p.length=l.length) :
    block.Exec (input l p v m)
      (put (input l p v m) 5 (result (answerRun A l p v m).1))
      (price N l.length (answerRun A l p v m).2) := by
  obtain ⟨s,a,_,b,c⟩ := program_exec A l p v m big pos hp
  apply a.sweep (b:=0) keep
  · intro i h;fin_cases i <;> first | exact absurd h (by decide) | exact le_rfl
  · funext i
    fin_cases i
    · exact c 0 (by decide)
    · exact c 1 (by decide)
    · exact c 2 (by decide)
    · exact c 3 (by decide)
    · exact c 4 (by decide)
    · exact b
    all_goals rfl

theorem paid (A : ℕ) (l p v : Word) (m : ZMod N) (big : 1<N)
    (pos : 0<l.length) (hp : p.length=l.length) :
    block.Paid (input l p v m)
      (put (input l p v m) 5 (result (LiteralPublicFieldRoot.answer l p v m)))
      (2*price N l.length (answerRun A l p v m).2) := by
  rw [←answer_value A (NeZero.pos N)]
  exact (exec A l p v m big pos hp).paid

end BitTape.Order.Answer
#print axioms BitTape.Order.Answer.paid
