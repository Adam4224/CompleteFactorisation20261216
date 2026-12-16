module

public import BitYReconstructAnswerGuard
public import BitYReconstructDerivativePaid
public import BitYReconstructFieldFeeCore

@[expose] public section

/-! A zero evaluation at the anchor pays for the derivative and
two further polynomial evaluations before checking either unit. -/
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

def feed (A : ℕ) (low p : Word) (m δ d : ZMod n) (u v t : ℕ) : Target n :=
  let out := checks A low p m δ d
  (out.1,u+v+out.2+t)

def settle : T :=
  let defs := T.outer.fst.fst.snd
  let base := plus defs.fst.snd defs.snd.snd
  T.arg.fst.mk (plus (plus base T.arg.snd) T.outer.fst.snd)

def pairBody (recov : T → T → T → T) : T :=
  settle.lam.app ((first recov).lam.app T.arg.fst)

theorem feed_run {t : ℕ} (ok : Recovers recov budget) (big : 1<n) (len : p.length≤low.length)
    (width : low.length+1≤B) (fit : (feed A low p m δ d u v t).2.size≤B)
    (q : Word) (ρ : T) :
    Within (pairBody recov)
      (push (.pair (bundle A low p q m δ d u v) (num t)) (pairBody recov) ρ)
      (encode n (feed A low p m δ d u v t))
      (280+2*guardLocal A n B+3*feeBook B+extra A n B (budget B)*((checks A low p m δ d).2+1)) := by
  let params := T.pair (bundle A low p q m δ d u v) (num t)
  let e := push params (pairBody recov) ρ
  have w := (Nat.size_le_size (by unfold feed; dsimp only; omega :
    (checks A low p m δ d).2≤(feed A low p m δ d u v t).2)).trans fit
  have arg := Within.arg (x:=params) (f:=T.pair (pairBody recov) ρ)
  have found := Within.app .lam arg.left (checks_run ok big len width w q u v e)
  have a := Within.arg (x:=encode n (checks A low p m δ d)) (f:=T.pair settle e)
  have b := Within.outer (x:=encode n (checks A low p m δ d)) (f:=settle) (ρ:=e)
  have val := b.left.left.right
  have first := (Fee.read B val.left.right).add (Fee.read B val.right.right)
  have sum := ((first.add (Fee.read B a.right)).add (Fee.read B b.left.right)) fit
  exact (Within.app .lam found (a.left.mk sum)).mono (by omega)

def verified (A : ℕ) (low p q : Word) (m : ZMod n) : Target n :=
  let delta := evaluateRun A m (derivativeWord low)
  let den := evaluateRun A m q
  feed A low p m delta.1 den.1 delta.2 den.2 (derivativeFee A low)

def stage (recov : T → T → T → T) : T :=
  let x := T.arg.fst
  let eval := hornerCode x.snd.fst x.fst x.snd.snd.snd.snd.snd
  let both := (eval T.arg.snd.fst).mk (eval x.snd.snd.snd.snd.fst)
  (pairBody recov).lam.app ((x.mk both).mk T.arg.snd.snd)

def verifyCode (recov : T → T → T → T) (X : T) :=
  (stage recov).lam.app (X.mk (derivativePaid X.fst X.snd.snd.fst))

def verifyWork (A n B C : ℕ) :=
  1600+2*guardLocal A n B+4*feeBook B+hornerWork B+extra A n B C

theorem verify_run (ok : Recovers recov budget) (big : 1<n) (len : p.length≤low.length)
    (width : low.length+1≤B) (fit : (verified A low p q m).2.size≤B)
    (input : Within X ρ (Field.input A n low p q m) i) :
    Within (verifyCode recov X) ρ (encode n (verified A low p q m))
      (7*i+verifyWork A n B (budget B)*((verified A low p q m).2+1)) := by
  let delta := evaluateRun A m (derivativeWord low)
  let den := evaluateRun A m q
  let t := derivativeFee A low
  let c := (checks A low p m delta.1 den.1).2
  let full := delta.2+den.2+c+t
  change full.size≤B at fit
  have wd {b : ℕ} (hb : b≤full) := (Nat.size_le_size hb).trans fit
  have deriv := derivative_paid_counted input.left input.right.right.left
    (wd (by change t≤full; unfold full; omega))
  let x := T.pair (Field.input A n low p q m) (runTree wordTree (derivativeWord low,t))
  let env := push x (stage recov) ρ
  have arg := Within.arg (x:=x) (f:=T.pair (stage recov) ρ)
  have y := arg.left
  have h := horner_counted (Nat.zero_lt_of_lt big) y.right.left y.left y.right.right.right.right.right
    arg.right.left (wd (by change delta.2≤full; unfold full; omega))
  have z := horner_counted (Nat.zero_lt_of_lt big) y.right.left y.left y.right.right.right.right.right
    y.right.right.right.right.left (wd (by change den.2≤full; unfold full; omega))
  have next := feed_run (A:=A) (m:=m) (δ:=delta.1) (d:=den.1) (u:=delta.2) (v:=den.2) (t:=t)
    ok big len width fit q env
  have packed := (y.mk (h.mk z)).mk arg.right.right
  apply (Within.app .lam (input.mk deriv) (Within.app .lam packed next)).mono
  have bound : (feeBook B+1000)*t + (hornerWork B*delta.2+hornerWork B*den.2)
      + (280+2*guardLocal A n B+3*feeBook B+extra A n B (budget B)*(c+1)) + 160
      ≤ verifyWork A n B (budget B)*(full+1) := by
    unfold verifyWork full
    nlinarith
  unfold full c t delta den at bound
  unfold verified feed
  dsimp only [delta,den]
  omega

end Answer
end BitYReconstruct
set_option linter.hashCommand false in
#print axioms BitYReconstruct.Answer.verify_run
