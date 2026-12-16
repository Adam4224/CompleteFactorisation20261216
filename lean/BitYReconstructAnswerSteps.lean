module

public import BitYReconstructAnswerChecks

@[expose] public section

/-! Horner evaluation on the monic word and the zero test that
activates the two unit guards. -/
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

namespace Answer

def monic : T := T.arg.branch (wordTree [1]).literal (T.arg.fst.mk (T.self.app T.arg.snd))

theorem monic_run (low : Word) (ρ : T) :
    Within monic (push (wordTree low) monic ρ) (wordTree (low++[1])) (15*low.length+6) := by
  induction low with
  | nil => exact (Within.arg.no Within.literal).mono (by simp)
  | cons a low ih =>
    have y := Within.arg (x:=wordTree (a::low)) (f:=T.pair monic ρ)
    exact (y.yes (y.left.mk (Within.app .self y.right ih))).mono (by rw [List.length_cons]; omega)

def test (A : ℕ) (low : Word) (m : ZMod n) := evaluateRun A m (low++[1])
def inspect (A : ℕ) (low p q : Word) (m : ZMod n) : Target n :=
  if (test A low m).1=0 then verified A low p q m else (.failed,0)
def total (A : ℕ) (low p q : Word) (m : ZMod n) : Target n :=
  let root := inspect A low p q m
  (root.1,(test A low m).2+root.2+(low.length+1)*(A+1)+unitTicks A n)

theorem total_eq (A : ℕ) (low p q : Word) (m : ZMod n) :
    total A low p q m=answerRun A low p q m := rfl

def branch (recov : T → T → T → T) : T :=
  T.arg.fst.branch (verifyCode recov T.outer.fst) (.literal (.pair (.pair (.tag 0) .nil) (num 0)))

theorem inspect_run (ok : Recovers recov budget) (big : 1<n) (len : p.length≤low.length)
    (width : low.length+1≤B) (fit : (inspect A low p q m).2.size≤B) (body ρ : T) :
    Within (branch recov)
      (push (runTree (residue n) (test A low m)) body
        (.pair (Field.input A n low p q m) ρ))
      (encode n (inspect A low p q m)) (40+verifyWork A n B (budget B)*((inspect A low p q m).2+1)) := by
  let e := T.pair (Field.input A n low p q m) ρ
  have x := Within.arg (x:=runTree (residue n) (test A low m)) (f:=T.pair body e)
  have y := Within.outer (x:=runTree (residue n) (test A low m)) (f:=body) (ρ:=e)
  have v := x.left
  have pos := Nat.zero_lt_of_lt big
  rw [residue_pos pos] at v
  unfold inspect at fit ⊢
  by_cases zero : (test A low m).1=0
  · rw [ite_eq_left zero] at fit ⊢
    rw [zero,ZMod.val_zero,num_zero] at v
    exact (v.no (verify_run ok big len width fit y.left)).mono (by omega)
  · rw [ite_eq_right zero]
    let _ : NeZero n := ⟨pos.ne'⟩
    have hp : 0<(test A low m).1.val :=
      Nat.pos_of_ne_zero (fun h=>zero (ZMod.val_injective n (by rw [h,ZMod.val_zero])))
    exact (v.positive hp Within.literal).mono (by omega)

def balance : T :=
  let x := T.outer.snd.snd.fst
  let amount := times (suc (measureWord x.snd.snd.fst)) (suc x.fst)
  T.arg.fst.mk (plus (plus (plus T.outer.fst.snd T.arg.snd) amount) (unitDebit x.fst x.snd.fst))

theorem balance_run (fit : (total A low p q m).2.size≤B) (ρ : T) (body : T) :
    Within balance (push (encode n (inspect A low p q m)) balance
      (push (runTree (residue n) (test A low m)) body (.pair (Field.input A n low p q m) ρ)))
      (encode n (total A low p q m)) (140+low.length*(15*B+18)+7*feeBook B+76*n.size) := by
  let v := encode n (inspect A low p q m)
  let e := push (runTree (residue n) (test A low m)) body (.pair (Field.input A n low p q m) ρ)
  have a := Within.arg (x:=v) (f:=T.pair balance e)
  have b := Within.outer (x:=v) (f:=balance) (ρ:=e)
  have y := b.right.right.left
  have hs := Nat.le_mul_of_pos_right (low.length+1) (show 0 < A+1 by omega)
  have w := (Nat.size_le_size (by unfold total; dsimp only; omega :
    low.length ≤ (total A low p q m).2)).trans fit
  have l := word_length y.right.right.left w
  have amount := (Fee.read B l).suc'.mul (Fee.read B y.left).suc' (by omega) (by omega)
  have base := (Fee.read B b.left.right).add (Fee.read B a.right)
  have sum := ((base.add amount).add (Fee.unit B y.left y.right.left)) fit
  exact (a.left.mk sum).mono (by omega)

end Answer
end BitYReconstruct
set_option linter.hashCommand false in
#print axioms BitYReconstruct.Answer.balance_run
