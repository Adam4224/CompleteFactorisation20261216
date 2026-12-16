module

public import BitYFlagRank
public import BitYFlagSelect
public import BitYPublicPrefixPay

@[expose] public section

/-! Link the reader result to precisely the selected rank. On an early
short prefix the point transaction has no obligation. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial count)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open BitYPre (mod_mul_body mod_inv_counted residue_pos residue_cast_counted
  residueInvCost residueBasicCost succ_apply)
open BitYSparseCode (idx push)
open BitXCode (index)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 34000
noncomputable section
variable {n p q r i j k : ℕ} {A B P ρ : T}

open BitPrivateBudgetedRank (Strip)
open BitAuxiliaryPaidTrial (prefixPay)
open BitYPublic.Transaction (Request)
variable {C : Context} {R : Frame} {m : Mode} {child : Child C.N} {u g : T}
  {bits : List Bool} {W K L H M B : ℕ}

noncomputable def read (s : Strip) (bits : List Bool) := prefixPay s (digits s) bits

theorem once_eq (C : Context) (R : Frame) (m : Mode) (child : Child C.N)
    (u g : T) (h : RMode m u) (bits : List Bool) :
    let s := strip C R m
    let t := read s bits
    once C R m child bits = match t.2 with
      | none => ((count s).2+t.1,none)
      | some (rank,tail) =>
        let after := (args C R m child rank.val u g h).answer tail
        ((count s).2+(t.1+after.1),after.2) := by
  unfold once trial BitAuxiliaryPaidPoint.extra BitAuxiliaryPaidDrive.bind
  dsimp only [read,digits,strip]
  generalize prefixPay ⟨m.prime,C.S.height,R.width,C.Q,C.r,
    (LateAuxiliaryFloorRank.residue C.Q C.r m).val⟩ ((count ⟨m.prime,C.S.height,R.width,C.Q,C.r,
      (LateAuxiliaryFloorRank.residue C.Q C.r m).val⟩).1-1).size bits = x
  cases x.2 with
  | none => rfl
  | some v => cases v; rfl

def retryCost (P M B : ℕ) := P+M+200*B+1400

theorem retry (h : RMode m u)
    (coef : ∀ l : Fin (C.n+1), Call C.v (num l.val) (integer (C.F l)) K)
    (width : ∀ l, (C.F l).natAbs.size ≤ W)
    (bound : (once C R m child bits).1.size ≤ B)
    (run : ∀ rank tail, (read (strip C R m) bits).2=some (rank,tail) →
      let a := args C R m child rank.val u g h
      a.Point (resumeEnv C R m rank.val u g ρ) tail L H)
    (price : ∀ rank tail, (read (strip C R m) bits).2=some (rank,tail) →
      let a := args C R m child rank.val u g h
      (a.answer tail).1.size≤B → a.work W K L tail≤M) :
    let s := strip C R m
    ∃ y,Call (saved s (env C R u g ρ)) (.bits bits) y
      (retryCost (prefixCost s) M B + billedCandidate (once C R m child bits).2*((C.N.size+1)*H)) := by
  let s := strip C R m
  let e := env C R u g ρ
  have eq := once_eq C R m child u g h bits
  change once C R m child bits = match (read s bits).2 with
      | none => ((count s).2+(read s bits).1,none)
      | some (rank,tail) =>
        let after := (args C R m child rank.val u g h).answer tail
        ((count s).2+((read s bits).1+after.1),after.2) at eq
  obtain ⟨y,p,r⟩ := prefix_run s (issue s e) bits
  change RRead _ (read s bits).2 y at r
  change Call _ _ (.pair (num (read s bits).1) y) _ at p
  rw [eq] at bound ⊢
  cases hit : (read s bits).2 with
  | none =>
    rw [hit] at r bound
    change y=.nil at r
    subst y
    change ((count s).2+(read s bits).1).size≤B at bound
    have u := (Nat.size_le_size (Nat.le_add_right _ _)).trans bound
    have v := (Nat.size_le_size (Nat.le_add_left _ _)).trans bound
    exact ⟨_,(wrap (empty p)).mono (by dsimp only [retryCost,s] at *; omega)⟩
  | some v =>
    obtain ⟨rank,tail⟩ := v
    rw [hit] at r bound
    obtain ⟨_,rfl,_,t,rfl,rfl,ht⟩ := r
    rw [BitYCoin.input_repr tail t ht] at p
    let a := args C R m child rank.val u g h
    change ((count s).2+((read s bits).1+(a.answer tail).1)).size≤B at bound
    have ca := (Nat.size_le_size (Nat.le_add_right _ _)).trans bound
    have total := (Nat.size_le_size (Nat.le_add_left _ _)).trans bound
    have cb := (Nat.size_le_size (Nat.le_add_right _ _)).trans total
    have cc := (Nat.size_le_size (Nat.le_add_left _ _)).trans total
    have per : a.work W K L tail≤M := price rank tail hit cc
    obtain ⟨f,i,j,z,d,q,_,le⟩ := resume_run h coef width (run rank tail hit)
    have pay := wrap (good p (Call.body d) q)
    change i+j≤a.work W K L tail+350+a.visits H tail at le
    change ∃ y,Call (saved s e) (.bits bits) y (retryCost (prefixCost s) M B+a.visits H tail)
    exact ⟨_,pay.mono (by dsimp only [retryCost,a] at *; omega)⟩

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.retry
