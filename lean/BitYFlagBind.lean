module

public import BitYFlagStrip

@[expose] public section

/-! Initialization of the installed public transaction. This is the
actual closure passed to the quota driver, including its captured rank,
strip and continuation. -/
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
open YPrograms.code.BitAuxiliaryPaidTrial (prefixPay)
noncomputable def extra := bindBody.right.left.right.left
noncomputable def select := bindBody.right.right.right.left.right.left
noncomputable def resume := bindBody.right.right.right.right.right

noncomputable def digits (s : Strip) := ((count s).1-1).size
noncomputable def prefixClosure (s : Strip) (e : T) :=
  T.pair prefixPay.right.right.right (push (num (digits s)) prefixPay.right.right
    (push (encode s) prefixPay.right e))
noncomputable def selectClosure (s : Strip) (e : T) :=
  T.pair select.right.right.right (push (.pair resume e) select.right.right
    (push (prefixClosure s e) select.right e))
noncomputable def saved (s : Strip) (e : T) :=
  let z := issue s e
  T.pair extra.right.right.right (push (selectClosure s z) extra.right.right
    (push (num (count s).2) extra.right z))

theorem measure {a : ℕ} (h : Within A ρ (num a) p) :
    Within (.app sizeCode A) ρ (num a.size) (p+38*a.size+6) := by
  obtain ⟨i,w,e⟩ := h
  obtain ⟨c,le,ev⟩ := BitYArithmetic.size_counted e
  exact ⟨c,by omega,ev⟩

theorem bind_run (s : Strip) (e : T) :
    Within bindBody (issue s e) (saved s e) (15*(count s).1.size+38*digits s+300) := by
  let t := issue s e
  have n := idx 0 (Floor.Rank.encode (count s)) (env:=t) rfl
  have a := idx 1 (encode s) (env:=t) rfl
  have l : Within (.app (.lam (.fst .arg)) (index 0)) t (num (count s).1) 7 :=
    Within.app .lam n Within.arg.left
  have d := measure (BitYPre.sub_apply l (Within.literal (y:=num 1)))
  have h : Within (.app (.lam (.snd .arg)) (index 0)) t (num (count s).2) 7 :=
    Within.app .lam n Within.arg.right
  have u : Within (.app (.app prefixPay (index 1))
      (.app sizeCode (.app (.app subCode (.app (.lam (.fst .arg)) (index 0))) (.literal (num 1)))))
      t (prefixClosure s t) (15*(count s).1.size+38*digits s+225) :=
    (Within.app (.app .lam a .lam) d (Within.lam (p:=prefixPay.right.right.right))).mono (by
      change 1+4+1+1+(7+1+15*(count s).1.size+106*1+68+38*digits s+6)+1+1 ≤ _
      omega)
  exact (Within.app (.app .lam h .lam) (.app (.app .lam u .lam) (Within.lam (p:=resume))
    (Within.lam (p:=select.right.right.right))) (Within.lam (p:=extra.right.right.right))).mono (by omega)

end
end BitYFlagLaunch
set_option linter.hashCommand false in
#print axioms BitYFlagLaunch.bind_run
