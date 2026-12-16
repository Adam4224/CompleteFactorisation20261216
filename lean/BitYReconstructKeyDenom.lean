module

public import BitYFlagData
public import BitYReconstructArchiveLists
public import BitYPreDenseOps

@[expose] public section

/-! Denominator keys index the resident family, with a separate
zero slot. Invalid finite indices have value one. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open NativeMixedLedger (FieldSlot Family slotID)
open BitYFlag (Ready)
open BitYFamily (slot)
open BitYArithmetic (divCost_le)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {n k d W C i j l m : ℕ} {family : Family n k}
variable {f ρ N K F P D : T}
namespace Key
def access (F P : T) := (F.snd.fst.app P).fst

theorem access_run {s : FieldSlot k} (hf : Ready family f C)
    (hx : Within F ρ f l) (hp : Within P ρ (slot s) m) :
    Within (access F P) ρ (num (family.proposal s).Q) (l+m+C+4) := by
  obtain ⟨a⟩ := hf s
  have h := (a.proposal.run hx.snd.fst hp).fst
  rw [show a.u.left=num (family.proposal s).Q from a.correct.1] at h
  exact h.mono (by omega)

def denominator (K F D : T) := D.branch (access F T.nil.literal)
  (((leCode.app D).app K).branch (num 1).literal
    (access F ((predCode.app D).mk T.nil.literal)))

theorem denominator_run (hf : Ready family f C)
    (hk : Within K ρ (num k) j) (hx : Within F ρ f l) (hd : Within D ρ (num d) m) :
    Within (denominator K F D) ρ (num (family.denominator d)) (j+l+3*m+C+53*d.size+80) ∧
      (family.denominator d).size ≤ C+1 := by
  cases d with
  | zero =>
    have a := access_run (s:=none) hf hx (Within.literal (y:=T.nil))
    rw [show family.denominator 0 = _ from family.denominator_slot none]
    obtain ⟨q⟩ := hf none
    rw [num_zero] at hd
    exact ⟨(Within.no hd a).mono (by omega),q.Q.trans (by omega)⟩
  | succ d =>
    have check := le_apply hd hk
    have cap := min_le_left (d+1).size k.size
    by_cases ok : d+1 ≤ k
    · let s : FieldSlot k := some ⟨d,ok⟩
      have pred := BitYReconstructArchive.pred hd
      rw [Nat.add_sub_cancel] at pred
      have a := access_run (s:=s) hf hx (Within.mk pred Within.literal)
      rw [decide_eq_true ok] at check
      rw [show family.denominator (d+1) = _ from family.denominator_slot s]
      obtain ⟨q⟩ := hf s
      exact ⟨(Within.positive hd (Nat.succ_pos d) (Within.yes check a)).mono (by omega),
        q.Q.trans (by omega)⟩
    · rw [decide_eq_false ok] at check
      have eq : family.denominator (d+1) = 1 := by
        simp [Family.denominator,show ¬ d < k by omega]
      rw [eq]
      exact ⟨(Within.positive hd (Nat.succ_pos d) (Within.no check .literal)).mono (by omega),
        (show (1:ℕ).size≤1 by decide).trans (by omega)⟩

end Key
end BitYReconstruct
#print axioms BitYReconstruct.Key.denominator_run
