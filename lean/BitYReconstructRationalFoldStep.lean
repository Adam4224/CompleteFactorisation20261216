module

public import BitYReconstructRationalFoldGate

@[expose] public section

/-! Parity and zero split the left-to-right traversal before a residue
is resolved. Every branch adds the exact guard term. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitYFeasible (Small)
open MainInternalChildLoop (Outcome)
open NativeMixedLedger (Family)
open BitYFlag (Ready)
open BitPublicOrderClock (Run width)
open BitPublicModularClock (unitTicks rationalFold guardRun powerRun)
open NativePrimeInstructionClock (gcdMeter)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

variable {A n k C B W w i j l m u v H : ℕ} {family : Family n k}
  {x y f M N K F P Z ρ : T} {z r : ZMod n} {e : Entry} {xs : List Entry}


namespace RationalFold

def attempt (A : ℕ) (family : Family n k) (e : Entry) (xs : List Entry) (z : ZMod n) :
    Run (Outcome n (ZMod n)) :=
  if e.2%2=0 then
    if e.2=0 then fold A family xs z else post A family e xs z
  else (.failed,0)

theorem cons (A : ℕ) (family : Family n k) (e : Entry) (xs : List Entry) (z : ZMod n) :
    fold A family (e::xs) z =
      ((attempt A family e xs z).1,bill A e.2 + (attempt A family e xs z).2) := by
  unfold fold
  rw [rationalFold]
  rfl

def expo := T.arg.fst.fst.snd.snd
def stage : T :=
  let skip := T.self.app (T.arg.fst.snd.mk T.arg.snd)
  let reject := T.literal (.pair (.pair (.tag 0) .nil) (num 0))
  (zeroInt (modInt expo (signed 2))).branch reject ((zeroInt expo).branch visit skip)

def pay : T :=
  let amount := billCode T.outer.snd.snd.fst T.outer.fst.fst.fst.snd.snd
  T.arg.fst.mk (plus amount T.arg.snd)

def walk : T :=
  let done := ((T.tag 1).literal.mk (T.arg.snd.mk T.nil.literal)).mk (suc T.outer.fst)
  T.arg.fst.branch done (pay.lam.app stage)

def stageFee (w : ℕ) := gateWork w+320*(w+5)^2+60

theorem stage_run (big : 1<n) (ready : Ready family f C) (small : scale A n k B C W ≤ w)
    (hj : (code e.1).size≤W) (he : e.2.natAbs.size≤W)
    (fit : (attempt A family e xs z).2.size≤B)
    (ih : Below walk A B w family f xs) :
    Within stage (frame walk A k f (e::xs) z) (encode n (attempt A family e xs z))
      (rationalFoldWork w*((attempt A family e xs z).2+1)+stageFee w) := by
  have arg := Within.arg (x:=input (e::xs) z) (f:=.pair walk (capture A n k f))
  have raw := arg.left.left.right.right
  have parity := zero_int (mod_int raw (Within.literal (y:=integer 2)))
  have test := zero_int raw
  have ub := div_le (a:=e.2) (by unfold scale at small; omega : e.2.natAbs.size≤w)
  unfold attempt at fit ⊢
  by_cases even : e.2%2=0
  · rw [ite_eq_left even] at fit ⊢
    rw [decide_eq_true even] at parity
    by_cases skip : e.2=0
    · rw [ite_eq_left skip] at fit ⊢
      rw [decide_eq_true skip] at test
      have next := Within.app .self (arg.left.right.mk arg.right) (ih z fit)
      exact (parity.yes (test.yes next)).mono (by unfold stageFee; omega)
    rw [ite_eq_right skip] at fit ⊢
    rw [decide_eq_false skip] at test
    have check := visit_run big ready small hj he fit ih
    exact (parity.yes (test.no check)).mono (by unfold stageFee; omega)
  rw [ite_eq_right even]
  rw [decide_eq_false even] at parity
  exact (parity.no Within.literal).mono (by unfold stageFee; omega)

theorem pay_run {out : Run (Outcome n (ZMod n))} (small : e.2.natAbs.size≤w)
    (fit : (bill A e.2+out.2).size≤w) :
    Within pay (push (encode n out) pay (frame walk A k f (e::xs) z))
      (encode n (out.1,bill A e.2+out.2)) (quad w + 80*w+60) := by
  have left := (Nat.size_le_size (Nat.le_add_right (bill A e.2) out.2)).trans fit
  have right := (Nat.size_le_size (Nat.le_add_left out.2 (bill A e.2))).trans fit
  have u := Within.arg (x:=encode n out) (f:=.pair pay (frame walk A k f (e::xs) z))
  have env := Within.outer (x:=encode n out) (f:=pay) (ρ:=frame walk A k f (e::xs) z)
  have amt := bill_run env.left.left.left.right.right env.right.right.left small left
  exact (u.left.mk (plus_small amt u.right left right)).mono (by omega)

end RationalFold
end BitYReconstruct
set_option linter.hashCommand false in
#print axioms BitYReconstruct.RationalFold.stage_run
