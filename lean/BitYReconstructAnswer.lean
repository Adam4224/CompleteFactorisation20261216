module

public import BitYReconstructAnswerSteps

@[expose] public section

/-! A closed deterministic answer callback. The width B is common
to the root recovery degree and the final debit. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitYFeasible (Small)
open BitPublicModularClock (unitTicks)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 4000000
open BitPublicModularClock (answerRun guardRun evaluateRun)
open BitPublicLiftClock (recoverRun)
open BitYScalar (optionTree)
open LiteralPublicOrder (Word)
open LiteralPublicSquare (derivativeWord)
open BitPublicOrderClock (Run)
open MainInternalChildLoop (Outcome)
open NativePrimeInstructionClock (gcdMeter)
variable {A n B H i j k l u v : ℕ} {m δ d : ZMod n}
  {low p q : Word} {recov : T → T → T → T} {budget : ℕ → ℕ}
  {M N P L V X ρ f : T}

open Answer

def answerWork (w c : ℕ) :=
  c+applyRootWork w+2*((w+2)^BitYSeed.exp ModInput.guard_fast)+100000*(w+10)^2

theorem answerWork_mono {a b c d : ℕ} (h : a≤b) (h' : c≤d) :
    answerWork a c ≤ answerWork b d := by
  unfold answerWork
  have := applyRootWork_mono h
  gcongr

theorem answerWork_small : Small id (fun w=>answerWork w w) := by
  have w : Small id (fun n : ℕ=>n) := Small.scale
  exact ((w.add applyRootWork_small).add
    ((Small.const 2).mul ((w.add (.const 2)).pow _))).add
      ((Small.const 100000).mul ((w.add (.const 10)).pow 2))

namespace Answer
def decideBody (recov : T → T → T → T) := balance.lam.app (branch recov)

theorem cover (A n B C D E G : ℕ) (e : E≤D) (g : G≤D) :
    280+B*(15*B+33)+7*feeBook B+76*n.size+hornerWork B*E+verifyWork A n B C*(G+1)
      ≤ answerWork (A.size+n.size+B) C*(D+1) := by
  have bound : 280+B*(15*B+33)+7*feeBook B+76*n.size+hornerWork B+verifyWork A n B C
      ≤ answerWork (A.size+n.size+B) C := by
    have p := Nat.pow_le_pow_left (by omega :
      A.size+n.size+2 ≤ A.size+n.size+B+2) (BitYSeed.exp ModInput.guard_fast)
    unfold answerWork verifyWork extra guardLocal guardHeadWork hornerWork hornerLocal feeBook
    ring_nf at p ⊢
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right (D+1) bound)
  have a := Nat.mul_le_mul_left (hornerWork B) e
  have b := Nat.mul_le_mul_left (verifyWork A n B C) g
  ring_nf at a b ⊢
  omega

end Answer

def answerBody (recov : T → T → T → T) : T :=
  let input := T.arg
  let poly := monic.lam.app input.snd.snd.fst
  (decideBody recov).lam.app
    (hornerCode input.snd.fst input.fst input.snd.snd.snd.snd.snd poly)

theorem answer_counted (ok : Recovers recov budget) (big : 1<n) (len : p.length≤low.length)
    (width : low.length+1≤B) (fit : (answerRun A low p q m).2.size≤B) (ρ : T) :
    Call (.pair (answerBody recov) ρ) (Field.input A n low p q m)
      (runTree (outcomeTree (residue n)) (answerRun A low p q m))
      (answerWork (A.size+n.size+B) (budget B)*((answerRun A low p q m).2+1)) := by
  rw [← total_eq] at fit ⊢
  have le : (test A low m).2≤(total A low p q m).2 := by unfold total; dsimp only; omega
  have lr : (inspect A low p q m).2≤(total A low p q m).2 := by unfold total; dsimp only; omega
  let f := T.pair (answerBody recov) ρ
  have arg := Within.arg (x:=Field.input A n low p q m) (f:=f)
  have mon := Within.app .lam arg.right.right.left
    (monic_run low (.pair (Field.input A n low p q m) f))
  have eq := horner_counted (Nat.zero_lt_of_lt big) arg.right.left arg.left
    arg.right.right.right.right.right mon ((Nat.size_le_size le).trans fit)
  have r := inspect_run ok big len width ((Nat.size_le_size lr).trans fit) (decideBody recov) f
  have z := balance_run fit f (decideBody recov)
  apply Call.body
  apply (Within.app .lam eq (Within.app .lam r z)).mono
  have bound := cover A n B (budget B) _ _ _ le lr
  have llen := Nat.mul_le_mul_right (15*B+33) (by omega : low.length≤B)
  rw [Nat.mul_add low.length,show low.length*33=low.length*18+15*low.length by ring,
    ← Nat.add_assoc,← Nat.mul_add] at llen
  unfold test at bound
  omega

end BitYReconstruct
set_option linter.hashCommand false in
#print axioms BitYReconstruct.answer_counted
