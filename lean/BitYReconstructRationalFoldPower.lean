module

public import BitYReconstructRationalFoldWork

@[expose] public section

/-! The successful unit continuation raises the resolved residue and
advances the accumulator. One evaluation of the suffix provides both
the result and the exact child debit. -/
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

def capture (A n k : ℕ) (f : T) := T.pair (num A) (.pair (num n) (.pair (num k) f))
def input (xs : List Entry) (z : ZMod n) := T.pair (listTree entryTree xs) (residue n z)
def frame (body : T) (A k : ℕ) (f : T) (xs : List Entry) (z : ZMod n) :=
  push (input xs z) body (capture A n k f)
def power (A : ℕ) (r : ZMod n) (e : Entry) := powerRun A r (e.2/2)
def fold (A : ℕ) (family : Family n k) (xs : List Entry) (z : ZMod n) :=
  rationalFold A family.keyResidue xs z
def onUnit (A : ℕ) (family : Family n k) (e : Entry) (r : ZMod n) (xs : List Entry)
    (z : ZMod n) (_ : Unit) :=
  let val := power A r e
  let rest := fold A family xs (z*val.1)
  (rest.1,val.2+rest.2+unitTicks A n)
def advance : T :=
  let u := T.outer.snd.snd.snd.snd
  let a := u.snd.snd.fst
  let n := u.snd.snd.snd.fst
  let rec' := u.snd.app (u.fst.fst.snd.mk (timesMod n u.fst.snd T.arg.fst))
  billThree.lam.app (rec'.mk (T.arg.snd.mk (unitDebit a n)))
def continueBody : T :=
  let u := T.outer.snd.snd
  let a := u.snd.snd.fst
  let n := u.snd.snd.snd.fst
  let expo := u.fst.fst.fst.snd.snd
  advance.lam.app (signedPowerCode a n T.outer.fst (divInt expo (signed 2)))
def accepted (body guard : T) (A k : ℕ) (f : T) (e : Entry) (xs : List Entry)
    (z r : ZMod n) :=
  push .nil continueBody (push (residue n r) guard (frame body A k f (e::xs) z))

variable {body guard : T}

theorem advance_run
    (big : 1<n) (fit : (onUnit A family e r xs z ()).2.size ≤ w)
    (small : n.size ≤ w)
    (rec' : Within body (frame body A k f xs (z*(power A r e).1))
      (encode n (fold A family xs (z*(power A r e).1))) H) :
    Within advance (push (runTree (residue n) (power A r e)) advance
      (accepted body guard A k f e xs z r))
      (encode n (onUnit A family e r xs z ())) (H+quad w) := by
  let v := power A r e
  let rest := fold A family xs (z*v.1)
  let status := accepted body guard A k f e xs z r
  have a := Within.arg (x:=runTree (residue n) v) (f:=.pair advance status)
  have env := Within.outer (x:=runTree (residue n) v) (f:=advance) (ρ:=status)
  have d := env.right.right.right.right
  have nm := d.right.right.right.left
  have mul := mod_mul_counted (a:=z) (b:=v.1) (by omega : 0<n) nm d.left.right a.left
  have join := Within.app d.right (d.left.left.right.mk mul) rec'
  change (v.2+rest.2+unitTicks A n).size≤w at fit
  have bound {p : ℕ} (le : p≤v.2+rest.2+unitTicks A n) := (Nat.size_le_size le).trans fit
  have unit := unit_debit d.right.right.left nm (bound (by omega))
  have bill := bill_three (outcomeTree (residue n) rest.1)
    (push (runTree (residue n) v) advance status) (a:=v.2) (b:=rest.2) (c:=unitTicks A n)
    (B:=w) (bound (by omega)) (bound (by omega)) (bound (by omega)) (bound (by omega))
  apply (Within.app .lam (join.mk (a.right.mk unit)) bill).mono
  unfold feeBook residueBasicCost quad
  nlinarith

theorem unit_run
    (big : 1<n) (fit : (onUnit A family e r xs z ()).2.size ≤ B)
    (small : A.size+n.size+e.2.natAbs.size+B+1 ≤ w)
    (rec' : Within body (frame body A k f xs (z*(power A r e).1))
      (encode n (fold A family xs (z*(power A r e).1))) H) :
    Call (.pair continueBody (push (residue n r) guard (frame body A k f (e::xs) z)))
      .nil (encode n (onUnit A family e r xs z ())) (H+signedPowerWork w+2*quad w) := by
  have pushA := Within.outer (x:=T.nil) (f:=continueBody)
    (ρ:=push (residue n r) guard (frame body A k f (e::xs) z))
  have env := pushA.right.right
  have arg := env.left.left.left.right.right
  have div := div_int arg (Within.literal (y:=integer 2))
  have e₀ := div_le (a:=e.2) (by omega : e.2.natAbs.size≤w)
  have e₁ := half_width e.2
  unfold width at e₁
  have le : (power A r e).2.size≤B :=
    (Nat.size_le_size (by unfold onUnit; dsimp only; omega :
      (power A r e).2≤(onUnit A family e r xs z ()).2)).trans fit
  have pow := signed_power_counted (e:=e.2/2) (v:=r) big env.right.right.left
    env.right.right.right.left pushA.left div le
  have c := signedPowerWork_mono (by omega : A.size+n.size+(e.2/2).natAbs.size+B≤w)
  have a := advance_run (guard:=guard) (w:=w) big (fit.trans (by omega)) (by omega) rec'
  apply Call.body
  apply (Within.app .lam pow a).mono
  unfold quad
  nlinarith

end RationalFold
end BitYReconstruct
set_option linter.hashCommand false in
#print axioms BitYReconstruct.RationalFold.unit_run
