module

public import BitYPickStep

@[expose] public section

/-! The table builder must price each stored selector once. The bound
here pays the entire tuple walk and all finite rejection draws. -/
namespace BitYPick
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail)
open BitYDelayCost (head closure)
open BitYCarried (vec RT Fits RTable room Pick Property root_count pickBody pickEnv)
open KalaiLocalRootCRT (PrimePower moduli Tables chooseAll)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open KalaiFactoredBits (readIndex readIndex_lt)
open BitYBackend (Cost Rate)
noncomputable section
set_option maxRecDepth 36000
set_option maxHeartbeats 10400000

def Selects (D : ℤ) (K : ℕ) : ∀ ms, Tables D ms → T → Prop
  | [],_,_ => True
  | m::ms,cs,x =>
    (∀ i : Fin cs.1.size, ∃ v, Call x.left.right.left (num i.val) v K ∧
       RModularRoot D m (cs.1.pick i) v) ∧ Selects D K ms cs.2 x.right

def bounded (N K : ℕ) : Property N := fun fs cs x=>Selects (disc N) K (moduli fs) cs x

def termFee (W b K : ℕ) := BitYIndexRead.fee W b+K+38*W+1700
def cost (W b K n : ℕ) := n*termFee W b K+600

variable {D : ℤ} {N W b K : ℕ} {x : T} {fs : List PrimePower}

theorem loop (ok : Fits W fs) {cs : Tables D (moduli fs)} (rep : RT D fs cs x)
    (sel : Selects D K (moduli fs) cs x) (ρ η : T) (b : ℕ) (bits : List Bool) :
    let ans := chooseAll b (moduli fs) cs bits
    ∃ y, Recur (delay tail (vec (moduli fs)) (handler (base D b ρ)) η) x bits
        (.pair y (.bits ans.2)) (cost W b K fs.length) ∧ RO (RLocal D (moduli fs)) ans.1 y := by
  induction fs generalizing x bits with
  | nil =>
    let e := base D b ρ
    have t := head (BitYDelayCost.stop tail (handler e) η) (Call.body .lam) (Call.body .lam)
    exact ⟨.pair .nil .nil,⟨_,_,_,1,500,t,Call.body .lam,Call.body (empty e x bits),by simp [cost]⟩,_,rfl,rfl⟩
  | cons f fs ih =>
    change Tables D (f.p^f.e::moduli fs) at cs
    change RP (RTable D (f.p^f.e)) (RT D fs) cs x at rep
    obtain ⟨s,t,rfl,hs,ht⟩ := rep
    change Selects D K (f.p^f.e::moduli fs) cs (.pair s t) at sel
    rw [Selects] at sel
    let e := base D b ρ
    let z := delay tail (vec (moduli fs)) (handler e) η
    have load := head (BitYDelayCost.list (num (f.p^f.e)) (vec (moduli fs)) (handler e) η)
      (Call.body .lam) (Call.body .lam)
    have sz : cs.1.size.size ≤ W := by
      rw [cs.1.size_eq_count]
      exact (Nat.size_le_size (root_count D (pow_pos f.prime.pos _))).trans ok.head
    have val : s.left=num cs.1.size := hs.1
    change ∃ y, Recur (delay tail (vec (moduli (f::fs))) (handler e) η) (.pair s t) bits
      (.pair y (.bits (chooseAll b (f.p^f.e::moduli fs) cs bits).2)) (cost W b K (f::fs).length) ∧
      RO (RLocal D (f.p^f.e::moduli fs)) (chooseAll b (f.p^f.e::moduli fs) cs bits).1 y
    rw [chooseAll]
    dsimp only
    cases h : readIndex cs.1.size b bits with
    | mk v w c =>
      cases v with
      | none =>
        have p := failed sz val h D (f.p^f.e) ρ (vec (moduli fs)) z t
        exact ⟨.nil,⟨_,_,_,1,_,load,Call.body .lam,Call.body p,by
          rw [List.length_cons]; unfold cost; rw [Nat.succ_mul fs.length]; unfold termFee; omega⟩,rfl⟩
      | some i =>
        have lt := readIndex_lt _ _ _ (congrArg KalaiFactoredBits.IndexRead.value h)
        have fit : i < cs.1.size := lt
        simp only [dite_eq_left fit]
        obtain ⟨y,prev,rep⟩ := ih ok.tail ht sel.2 w
        cases eq : chooseAll b (moduli fs) cs.2 w with
        | mk o rest =>
          rw [eq] at prev rep
          cases o with
          | none =>
            change y=.nil at rep
            subst y
            have p := missing sz val h fit prev D (f.p^f.e) ρ (vec (moduli fs))
            exact ⟨.nil,⟨_,_,_,1,_,load,Call.body .lam,Call.body p,by
              rw [List.length_cons]; unfold cost; rw [Nat.succ_mul fs.length]; unfold termFee; omega⟩,rfl⟩
          | some rs =>
            obtain ⟨v,rfl,rv⟩ := rep
            obtain ⟨a,call,ra⟩ := sel.1 ⟨i,fit⟩
            have p := picked sz val h fit prev call D (f.p^f.e) ρ (vec (moduli fs))
            exact ⟨.pair (.pair a v) .nil,⟨_,_,_,1,_,load,Call.body .lam,Call.body p,by
              rw [List.length_cons]; unfold cost; rw [Nat.succ_mul fs.length]; unfold termFee; omega⟩,
                _,rfl,_,_,rfl,ra,rv⟩
end
end BitYPick
#print axioms BitYPick.loop
