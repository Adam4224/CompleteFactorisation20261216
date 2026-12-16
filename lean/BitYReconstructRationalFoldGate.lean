module

public import BitYReconstructRationalFoldPower
public import BitYReconstructGuard

@[expose] public section

/-! The suffix and signed power are dormant until the unit test succeeds.
In particular a failed guard spends none of the suffix allowance. -/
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

def post (A : ℕ) (family : Family n k) (e : Entry) (xs : List Entry) (z : ZMod n) :=
  let r := family.keyResidue e.1
  guardRun A r (onUnit A family e r xs z)

def gate := guardCode T.outer.snd.snd.fst T.outer.snd.snd.snd.fst .arg continueBody.lam
def visit : T :=
  let key := T.arg.fst.fst.snd.fst
  let address := T.outer.snd.snd
  gate.lam.app (keyResidueCode T.outer.snd.fst address.fst address.snd key)

def gateWork (w : ℕ) :=
  signedPowerWork w+keyPrice w+(w+2)^BitYSeed.exp ModInput.guard_fast+2*quad w+240*(w+w+5)+200

def Below (body : T) (A B w : ℕ) (family : Family n k) (f : T) (xs : List Entry) :=
  ∀ z : ZMod n, (fold A family xs z).2.size≤B →
    Within body (frame body A k f xs z) (encode n (fold A family xs z))
      (rationalFoldWork w*((fold A family xs z).2+1))

theorem paid_unit {body : T} (big : 1<n)
    (small : A.size+n.size+e.2.natAbs.size+B+1 ≤ w)
    (fit : (guardRun A r (onUnit A family e r xs z)).2.size≤B)
    (ih : Below body A B w family f xs)
    (h : (gcdMeter r.val n).1=1) :
    Call (.pair continueBody (push (residue n r) gate (frame body A k f (e::xs) z)))
      .nil (encode n (onUnit A family e r xs z ()))
      (rationalFoldWork w*((guardRun A r (onUnit A family e r xs z)).2+1)
        +signedPowerWork w+2*quad w) := by
  let child := fold A family xs (z*(power A r e).1)
  let v := (guardRun A r (onUnit A family e r xs z)).2
  have part : (onUnit A family e r xs z ()).2 ≤ v := by
    simp only [v,guardRun,h,ite_true]
    exact Nat.le_add_left _ _
  have le : child.2 ≤ v := by
    exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans part
  have call := ih _ ((Nat.size_le_size le).trans fit)
  apply (unit_run (guard:=gate) big ((Nat.size_le_size part).trans fit) small call).mono
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)) _) _

theorem visit_run {body : T} (big : 1<n) (ready : Ready family f C)
    (small : scale A n k B C W ≤ w)
    (hj : (code e.1).size≤W) (he : e.2.natAbs.size≤W)
    (fit : (post A family e xs z).2.size≤B)
    (ih : Below body A B w family f xs) :
    Within visit (frame body A k f (e::xs) z) (encode n (post A family e xs z))
      (rationalFoldWork w*((post A family e xs z).2+1)+gateWork w) := by
  let base := frame body A k f (e::xs) z
  let r := family.keyResidue e.1
  have u := Within.arg (x:=input (e::xs) z) (f:=.pair body (capture A n k f))
  have v := Within.outer (x:=input (e::xs) z) (f:=body) (ρ:=capture A n k f)
  have res := key_residue (key:=e.1) (by omega : 0<n) ready v.right.left v.right.right.left
    v.right.right.right u.left.left.right.left
  have arg := Within.arg (x:=residue n r) (f:=.pair gate base)
  have env := Within.outer (x:=residue n r) (f:=gate) (ρ:=base)
  unfold scale at small
  have use := guard_counted (v:=r) big (residue n) (onUnit A family e r xs z)
    env.right.right.left env.right.right.right.left arg
    (Within.lam (p:=continueBody)) fit
    (paid_unit (B:=B) (w:=w) (body:=body) (f:=f) big (by omega) fit ih)
  let h := rationalFoldWork w*((post A family e xs z).2+1)+signedPowerWork w+2*quad w
  have ht : (if (gcdMeter r.val n).1=1 then h else 0)≤h := by split <;> omega
  have le := keyPrice_mono (by omega : n.size+k.size+C+(code e.1).size≤w)
  have exp := Nat.pow_le_pow_left (by omega : A.size+n.size+2≤w+2)
    (BitYSeed.exp ModInput.guard_fast)
  apply (Within.app .lam res use).mono
  unfold gateWork guardLocal guardHeadWork
  unfold h at ht
  dsimp only [post,r] at ht ⊢
  omega

end RationalFold
end BitYReconstruct
set_option linter.hashCommand false in
#print axioms BitYReconstruct.RationalFold.visit_run
