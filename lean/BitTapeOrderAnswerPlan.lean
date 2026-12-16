module

public import BitTapeOrderAnswerDerive

@[expose] public section

/-! Physical answer on reached products. The ordered check, derivative,
unit guards and recovery all leave the input words and root untouched. -/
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
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
variable {N : ℕ} [NeZero N]


def body := prepare.seq both

def debit (A : ℕ) (l p v : Word) (m : ZMod N) : Run (Outcome N (ZMod N)) :=
  let x := evaluateRun A m (derivativeWord l)
  let y := evaluateRun A m v
  let z := nested A l p m x.1 y.1
  (z.1,x.2+y.2+z.2+allowance A l)

theorem body_exec (A : ℕ) (l p v : Word) (m : ZMod N) (big : 1<N)
    (pos : 0<l.length) (hp : p.length=l.length) :
    Done body (tested l p v m 0) (result (debit A l p v m).1)
      (weight l.length*(debit A l p v m).2+extra N+3) := by
  have a := prepare_exec A l p v m
  have b := both_exec A l p v m (evaluateRun A m (derivativeWord l)).1
    (evaluateRun A m v).1 big pos hp
  apply (Done.seq a b (by intro i hi;rcases low i hi with rfl|rfl|rfl|rfl|rfl <;> rfl)).mono
  simp only [debit,weight,Nat.mul_add (10010000+28*l.length),Nat.add_mul 10010000]
  omega

def program := test.seq (branch zero body)

def fee (N d r : ℕ) := weight d*r+extra N+11

theorem program_exec (A : ℕ) (l p v : Word) (m : ZMod N) (big : 1<N)
    (pos : 0<l.length) (hp : p.length=l.length) :
    Done program (input l p v m) (result (answerRun A l p v m).1)
      (fee N l.length (answerRun A l p v m).2) := by
  have a := test_exec A l p v m
  have ret (z : ZMod N) (i : Slot) (hi : i.val<5) : tested l p v m z i=input l p v m i := by
    rcases low i hi with rfl|rfl|rfl|rfl|rfl <;> rfl
  by_cases t : (evaluateRun A m (l++[1])).1=0
  · rw [t] at a
    have good : zero (peek (tested l p v m 0))=true := by
      change (!(Rect.nat (0:ZMod N).val).head?.isSome)=true
      rw [ZMod.val_zero];rfl
    have b := Done.yes zero good (body_exec A l p v m big pos hp) rfl
    have e : answerRun A l p v m =
        ((debit A l p v m).1,(evaluateRun A m (l++[1])).2+(debit A l p v m).2+
          (l.length+1)*(A+1)+unitTicks A N) := by
      unfold answerRun; dsimp only; rw [ite_eq_left t]; rfl
    rw [e]
    apply (Done.seq a b (ret _)).mono
    simp only [fee,weight,Nat.mul_add (10010000+28*l.length),Nat.add_mul 10010000]
    omega
  · have b := Done.no zero (test_false l p v m _ t) body rfl rfl
    have e : answerRun A l p v m = (.failed,(evaluateRun A m (l++[1])).2+0+(l.length+1)*(A+1)+unitTicks A N) := by
      unfold answerRun; dsimp only; rw [ite_eq_right t]
    rw [e]
    apply (Done.seq a b (ret _)).mono
    simp only [fee,weight,Nat.mul_add (10010000+28*l.length),Nat.add_mul 10010000]
    omega


end BitTape.Order.Answer
#print axioms BitTape.Order.Answer.program_exec
