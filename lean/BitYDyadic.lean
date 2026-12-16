module

public import BitYFeasibleRec
public import LatePrivateCutoffs

@[expose] public section

/-! The printed leading digit, computed one position at a time with
integer comparisons. All intermediate widths are bounded at every
index, including the initial zero prefix. -/
namespace BitYParameters
open BitYFeasible BitXCode LatePrivateCutoffs
open LateAuxiliarySchedule (denominator)
set_option maxHeartbeats 3000000

theorem digit_bound (k i : ℕ) : digits k i < 2^i := by
  induction i with
  | zero => simp [digits]
  | succ i ih => rw [digits,pow_succ]; split <;> omega

variable {S : Type} {w k : S → ℕ} {e : S → T}

theorem den_fast (a : Num e w k) (h : Small w k) :
    Num e w (fun s => denominator (k s)) :=
  (Num.const 2).pow (((Num.const 3).mul a).add (.const 1))
    (((Small.const 3).mul h).add (.const 1))

theorem digit_fast (a : Num e w k) (h : Small w k) :
    Num e w (fun s => digit (k s)) := by
  let n := fun s => 3*k s+1
  have L : Num e w n := ((Num.const 3).mul a).add (.const 1)
  have l : Small w n := ((Small.const 3).mul h).add (.const 1)
  refine Num.recursion (x:=fun s => digits (k s)) L l l ?_ (.const 0) ?_
  · intro s i bound
    exact (Nat.size_le.mpr (digit_bound _ _)).trans bound
  intro orig index prev
  let r := fun u : BitYFeasible.Index n => u.1
  have len := L.bind r orig
  have den := (den_fast a h).bind r orig
  have dbl := (Num.const 2).mul prev
  have small : Small (fun u => w (r u)) (fun u => n (r u) - (u.2.val+1)) :=
    (l.pull r).mono fun _ => Nat.sub_le _ _
  have pow := (Num.const 2).pow (len.sub (index.add (.const 1))) small
  have p := (dbl.add (.const 1)).mul pow
  exact Num.branch ((Num.const 9).mul (p.power 3)) ((Num.const 8).mul (den.power 3))
    (dbl.add (.const 1)) dbl

end BitYParameters
#print axioms BitYParameters.digit_fast
