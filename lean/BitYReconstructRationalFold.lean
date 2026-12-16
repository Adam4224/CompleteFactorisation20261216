module

public import BitYReconstructRationalFoldStep
public import BitYFlagAccess

@[expose] public section

/-! The original debit funds every reached entry and the terminal
case, irrespective of the length of an unvisited suffix. -/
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

theorem room (w : ℕ) :
    stageFee w + quad w + 80*w + 90 ≤ rationalFoldWork w := by
  unfold stageFee gateWork rationalFoldWork quad
  nlinarith

theorem walk_run (big : 1<n) (ready : Ready family f C)
    (small : scale A n k B C W ≤ w)
    (bounds : ∀ e∈xs,(code e.1).size≤W ∧ e.2.natAbs.size≤W)
    (fit : (fold A family xs z).2.size≤B) :
    Within walk (frame walk A k f xs z) (encode n (fold A family xs z))
      (rationalFoldWork w*((fold A family xs z).2+1)-10) := by
  have bw : B≤w := by unfold scale at small; omega
  have margin := room w
  induction xs generalizing z with
  | nil =>
    have arg := Within.arg (x:=input [] z) (f:=.pair walk (capture A n k f))
    have env := Within.outer (x:=input [] z) (f:=walk) (ρ:=capture A n k f)
    change (A+1).size≤B at fit
    have bill := suc_small env.left ((Nat.size_le_size (Nat.le_succ A)).trans fit)
    have enough := Nat.le_mul_of_pos_right (rationalFoldWork w)
      (show 0 < (fold A family [] z).2+1 from Nat.succ_pos _)
    exact (arg.left.no (Within.mk (Within.mk .literal (Within.mk arg.right .literal)) bill)).mono
      (by omega)
  | cons e xs ih =>
    have arg := Within.arg (x:=input (e::xs) z) (f:=.pair walk (capture A n k f))
    obtain ⟨key,expo⟩ := bounds e List.mem_cons_self
    have rest := fun a ha=>bounds a (List.mem_cons_of_mem e ha)
    have below : Below walk A B w family f xs := fun z ok=>(ih rest ok).mono (Nat.sub_le _ _)
    rw [cons] at fit ⊢
    dsimp only at fit ⊢
    have tail := (Nat.size_le_size (Nat.le_add_left (attempt A family e xs z).2 (bill A e.2))).trans fit
    have read := stage_run big ready small key expo tail below
    have bound : e.2.natAbs.size≤w := by unfold scale at small; omega
    have cost := pay_run (k:=k) (f:=f) (xs:=xs) (z:=z) (out:=attempt A family e xs z)
      bound (fit.trans bw)
    have paid := Nat.mul_le_mul_left (rationalFoldWork w)
      (by have pos := bill_pos A e.2; omega :
        (attempt A family e xs z).2+1+1 ≤ bill A e.2+(attempt A family e xs z).2+1)
    rw [Nat.mul_succ] at paid
    exact (arg.left.yes (Within.app .lam read cost)).mono (by omega)

end RationalFold

def rationalFoldCode (M N K F P Z : T) :=
  (RationalFold.walk.literal.mk (M.mk (N.mk (K.mk F)))).app (P.mk Z)

theorem rational_fold_counted (big : 1<n) (ready : Ready family f C)
    (bounds : ∀ e∈xs,(code e.1).size≤W ∧ e.2.natAbs.size≤W)
    (fit : (rationalFold A family.keyResidue xs z).2.size≤B)
    (ha : Within M ρ (num A) i) (hn : Within N ρ (num n) j) (hk : Within K ρ (num k) l)
    (hf : Within F ρ f m) (hp : Within P ρ (listTree entryTree xs) u) (hz : Within Z ρ (residue n z) v) :
    Within (rationalFoldCode M N K F P Z) ρ
      (runTree (outcomeTree (residue n)) (rationalFold A family.keyResidue xs z))
      (i+j+l+m+u+v+rationalFoldWork (A.size+n.size+k.size+B+C+W+1)*
        ((rationalFold A family.keyResidue xs z).2+1)) := by
  have paid := RationalFold.walk_run (z:=z) big ready le_rfl bounds fit
  have gap := RationalFold.room (A.size+n.size+k.size+B+C+W+1)
  have w := Nat.le_mul_of_pos_right (rationalFoldWork (A.size+n.size+k.size+B+C+W+1))
    (show 0 < (rationalFold A family.keyResidue xs z).2+1 from Nat.succ_pos _)
  have trusted := (Within.literal (y:=RationalFold.walk)).mk (ha.mk (hn.mk (hk.mk hf)))
  apply (Within.app trusted (hp.mk hz) paid).mono
  unfold RationalFold.scale RationalFold.fold
  omega

theorem rational_fold_value (big : 1<n) (fam : BitYFlag.RFamily n k family f)
    (ha : Eval M ρ (num A)) (hn : Eval N ρ (num n)) (hk : Eval K ρ (num k))
    (hf : Eval F ρ f) (hp : Eval P ρ (listTree entryTree xs)) (hz : Eval Z ρ (residue n z)) :
    Eval (rationalFoldCode M N K F P Z) ρ
      (runTree (outcomeTree (residue n)) (rationalFold A family.keyResidue xs z)) := by
  obtain ⟨_,ready⟩ := BitYFlag.ready fam
  have bounded : ∃ W : ℕ, ∀ e∈xs,(code e.1).size≤W ∧ e.2.natAbs.size≤W := by
    clear hp
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons e xs ih =>
      obtain ⟨W,le⟩ := ih
      refine ⟨W+(code e.1).size+e.2.natAbs.size,fun y mem=>?_⟩
      rcases List.mem_cons.mp mem with eq|h
      · subst y; omega
      · have val := le y h; omega
  obtain ⟨_,le⟩ := bounded
  obtain ⟨_,a⟩ := BitXHeap.Tree.counted ha
  obtain ⟨_,b⟩ := BitXHeap.Tree.counted hn
  obtain ⟨_,c⟩ := BitXHeap.Tree.counted hk
  obtain ⟨_,d⟩ := BitXHeap.Tree.counted hf
  obtain ⟨_,e⟩ := BitXHeap.Tree.counted hp
  obtain ⟨_,g⟩ := BitXHeap.Tree.counted hz
  exact (rational_fold_counted (z:=z) big ready le le_rfl
    (exact_cost a) (exact_cost b) (exact_cost c) (exact_cost d) (exact_cost e) (exact_cost g)).value
end BitYReconstruct
set_option linter.hashCommand false in
#print axioms BitYReconstruct.rational_fold_counted
set_option linter.hashCommand false in
#print axioms BitYReconstruct.rational_fold_value
