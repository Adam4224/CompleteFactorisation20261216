module

public import BitYReconstructModMeter
public import BitYReconstructWordSupport
public import BitPublicBackendClock

@[expose] public section

/-! One call per reached slot. A factor or failure returns immediately.
Only a row updates the accumulator and opens the suffix. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open NativeMixedLedger (Family Archive FieldSlot)
open BitYFamily (slot)
open MainInternalChildLoop (Outcome)
open BitPublicBackendClock (fieldRun itineraryRun)
open BitPublicModularClock (unitTicks)
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000
variable {n k raw A B U : ℕ} {F : Family n k} {archive : Archive raw k}
variable {ids : List archive.Row} {js : List (FieldSlot k)} {z : ZMod n} {f : T}

def itineraryWork (B n U : ℕ) :=
  U+feeBook B+residueBasicCost n.size+250*B+100*n.size+600

namespace Itinerary

def stop := T.arg.fst.mk (suc (plus T.arg.snd T.outer.snd.snd.fst))
def advance :=
  let M := T.outer.snd.snd.fst
  let N := T.outer.snd.snd.snd.fst
  let rec' := T.outer.snd.app (T.outer.fst.fst.snd.mk
    (timesMod N T.outer.fst.snd T.arg.fst.snd.fst))
  billThree.lam.app (rec'.mk (T.arg.snd.mk (unitDebit M N)))
def dispatch := T.arg.fst.fst.branch stop (T.arg.fst.fst.snd.branch advance stop)
def done := ((T.tag 1).literal.mk (T.arg.snd.mk T.nil.literal)).mk (suc T.outer.fst)
def walk := T.arg.fst.branch done (dispatch.lam.app (T.outer.snd.snd.app T.arg.fst.fst))
def capture (A n : ℕ) (f : T) := (num A).pair ((num n).pair f)
def input (js : List (FieldSlot k)) (z : ZMod n) := (listTree slot js).pair (residue n z)
def frame (A : ℕ) (f : T) (js : List (FieldSlot k)) (z : ZMod n) :=
  push (input js z) walk (capture A n f)
abbrev encode (n : ℕ) := runTree (outcomeTree (residue n) (n:=n))

theorem done_run (le : (A+1).size ≤ B) :
    Within walk (frame A f ([] : List (FieldSlot k)) z)
      (encode n (.row z,A+1)) (itineraryWork B n U) := by
  have a := Within.arg (x:=input ([] : List (FieldSlot k)) z) (f:=.pair walk (capture A n f))
  have m := Within.outer (x:=input ([] : List (FieldSlot k)) z) (f:=walk) (ρ:=capture A n f)
  have s := suc_small m.left ((Nat.size_le_size (Nat.le_succ A)).trans le)
  exact (Within.no a.left (Within.mk (Within.mk .literal (Within.mk a.right .literal)) s)).mono
    (by unfold itineraryWork; omega)

variable {j : FieldSlot k} {c : ℕ}

theorem halt_run {out : Outcome n (ZMod n)}
    (le : (c+A+1).size ≤ B) :
    Within stop (push (encode n (out,c)) dispatch (frame A f (j::js) z))
      (encode n (out,c+A+1)) (100*B+60) := by
  let e := frame A f (j::js) z
  have x := Within.arg (x:=encode n (out,c)) (f:=.pair dispatch e)
  have ctx := Within.outer (x:=encode n (out,c)) (f:=dispatch) (ρ:=e)
  have w {d : ℕ} (h : d≤c+A+1) : d.size ≤ B := (Nat.size_le_size h).trans le
  have pay := suc_small (plus_small x.right ctx.right.right.left (w (by omega)) (w (by omega)))
    (w (by omega))
  exact (Within.mk x.left pay).mono (by omega)

theorem next_run {x : ZMod n} {r : Outcome n (ZMod n) × ℕ}
    (pos : 0<n) (le : (c+r.2+unitTicks A n).size ≤ B)
    (ih : Within walk (frame A f js (z*x)) (encode n r) (itineraryWork B n U*(r.2+1))) :
    Within advance (push (encode n (.row x,c)) dispatch (frame A f (j::js) z))
      (encode n (r.1,c+r.2+unitTicks A n))
      (itineraryWork B n U*(r.2+1)+feeBook B+residueBasicCost n.size+160*B+76*n.size+180) := by
  let e := frame A f (j::js) z
  let head := encode n (.row x,c)
  have a := Within.arg (x:=head) (f:=.pair dispatch e)
  have env := Within.outer (x:=head) (f:=dispatch) (ρ:=e)
  have nm := env.right.right.right.left
  have mul := mod_mul_counted (a:=z) (b:=x) pos nm env.left.right a.left.right.left
  have rec' := Within.app env.right (Within.mk env.left.left.right mul) ih
  have w {d : ℕ} (h : d≤c+r.2+unitTicks A n) : d.size ≤ B := (Nat.size_le_size h).trans le
  have fee := unit_debit env.right.right.left nm (w (by omega))
  have bill := bill_three (outcomeTree (residue n) r.1) (push head dispatch e)
    (a:=c) (b:=r.2) (c:=unitTicks A n) (B:=B)
    (w (by omega)) (w (by omega)) (w (by omega)) (w (by omega))
  exact (Within.app .lam (Within.mk rec' (Within.mk a.right fee)) bill).mono (by omega)

end Itinerary
end BitYReconstruct
#print axioms BitYReconstruct.Itinerary.next_run
