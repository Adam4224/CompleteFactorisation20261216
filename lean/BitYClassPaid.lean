module

public import BitYClassBands
public import BitYPrivateBandBudget

@[expose] public section

/-! Charge the actual generated rectangle through all four random draws.
The arithmetic test on the reached values is the only further call. -/
namespace BitYClassBox
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
open BitYClassInner (Job Made Draw)
open BitYPrivate (drawLimitTree)
open BitYPre (add_apply)
open BitYBandBudget (fcost pickCost join budget)
open KalaiOuterAcceptance (scale)
open KalaiBinaryClassCursor (Limits)
noncomputable section
set_option maxRecDepth 29000
set_option maxHeartbeats 5500000
variable {N i j K : ℕ} {ρ x y z : T} {L : Limits}

theorem bounded (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) (L : Limits) :
    Bounded N L (fcost N L) := by
  intro lo hi p q r s e a b c d _ upper left right blocks chain
  refine ⟨BitYRetain.saved e lo hi L.blocks L.chain,?_,?_⟩
  · exact (Within.app (.app (.app (.app (.app (.app .lam .literal .lam) .literal .lam)
      left .lam) right .lam) blocks .lam) chain .lam).mono (by unfold fcost; omega)
  intro w
  have call := BitYRetain.counted rh grh lo hi L.blocks L.chain w e
  have m := BitYRetain.price_mono upper L.blocks L.chain
  cases h : KalaiBinaryClassCursor.factored rh grh lo hi L.blocks L.chain w with
  | mk v t =>
    rw [h] at call
    cases v with
    | none =>
      exact ⟨.nil,t,call.mono (by unfold fcost; omega),Or.inl rfl⟩
    | some p =>
      have mx := (BitYRetain.bounds (p:=p) (congrArg Prod.fst h)).1.trans upper
      exact ⟨.pair (.pair (BitYRetain.nums p.values) (.pair .nil .nil)) .nil,t,
        call.mono (by unfold fcost; omega),Or.inr ⟨_,rfl,p.values,by rw [BitYRetain.nums_eq],p.valid,mx⟩⟩

def Limited (i : ℕ) (u : T) := ∃ a, u=num a ∧ a<2^(i+1)

theorem indexed (hi : i ≤ scale N)
    (a : Within (index 5) ρ (num i) 12) (b : Within (index 3) ρ (drawLimitTree L) 8) :
    Made (Limited i) part4 ρ (pickCost N L) := by
  let m := 2^(i+1)
  have e := add_apply a (Within.literal (y:=num 1))
  have d := power e (show i+1 ≤ scale N+1 by omega)
  have k : Within ((index 0).fst.lam.app (index 3)) ρ (num L.blocks) 13 := .app .lam b Within.arg.left
  refine ⟨BitYClassIndex.saved ρ m L.blocks,?_,?_⟩
  · have si := BitYPre.size_self i
    exact (Within.app (.app .lam d .lam) k .lam).mono
      (by simp only [pickCost,BitYBandBudget.pcost,powerFee]; rw [show Nat.size 1=1 by decide]; omega)
  intro w
  have call := BitYClassIndex.counted m L.blocks w ρ
  have le := BitYRetain.mono (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.succ_le_succ hi)) L.blocks
  have fit : BitYClassIndex.price m L.blocks ≤ pickCost N L := by
    unfold pickCost
    dsimp only [m]
    exact le.trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  cases h : BitYClassIndex.draw m L.blocks w with
  | mk v t =>
    rw [h] at call
    cases v with
    | none => exact ⟨.nil,t,call.mono fit,Or.inl rfl⟩
    | some a =>
      have lt := KalaiFactoredBits.readIndex_lt m L.blocks w (congrArg Prod.fst h)
      exact ⟨_,t,call.mono fit,Or.inr ⟨num a,rfl,a,rfl,lt⟩⟩

noncomputable def lastEnv (ρ : T) (N : ℕ) (L : Limits) (i j : ℕ) (x y z : T) (a : ℕ) :=
  push (num a) test (afterThree ρ N L i j x y z)

def Finish (N : ℕ) (L : Limits) (ρ : T) (K : ℕ) :=
  ∀ i j, 2*i+j ≤ scale N → ∀ x y z, Factors N x → Factors N y → Factors N z →
    ∀ a, a < 2^(i+1) → Job test (lastEnv ρ N L i j x y z a) K

theorem boxes (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (h : Finish N L ρ K) :
    BitYClassProposal.Boxes N L ρ (budget N L K) := by
  apply joined (C:=join (pickCost N L) K) (bounded rh grh N L)
  intro i j le x y z hx hy hz
  let e := afterThree ρ N L i j x y z
  have k := indexed (show i ≤ scale N by omega) (idx 5 (num i) (env:=e) rfl) (idx 3 (drawLimitTree L) (env:=e) rfl)
  refine BitYClassInner.bind (j:=K) k ?_
  rintro _ ⟨a,rfl,lt⟩
  exact h i j le x y z hx hy hz a lt
end
end BitYClassBox
#print axioms BitYClassBox.boxes
