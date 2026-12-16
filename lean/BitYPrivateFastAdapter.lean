module

public import BitYPrivateFastWalk

@[expose] public section

/-! A replacement for the generic fast residual walk. The test is a
closure argument, with a receipt for each reached candidate. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open SmallFactorStreamedTrials (Input)
open BitCantorPaidTreeBound (potential)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

def fastLamN : ℕ → T → T
  | 0,p => p
  | n+1,p => .lam (fastLamN n p)

def fastFrames (p : T) : List T → T → T
  | [],ρ => ρ
  | x::xs,ρ => fastFrames p xs (.pair x (.pair (fastLamN xs.length p) ρ))

noncomputable def fastWalkBody : T :=
  let saved := T.mk (.literal fastNode) (.mk (index 6) (index 7))
  let closure := T.mk (.literal treeKernel) (.mk (index 5) (.mk (index 4) saved))
  .app closure (.mk (index 3) (.mk (index 2) (index 0)))

noncomputable def fastWalkCode : T := fastLamN 10 fastWalkBody

noncomputable def fastWalkEnv (fn : T) (B y L h a : ℕ) (w : List Bool) (ρ : T) : T :=
  fastFrames fastWalkBody [.nil,.nil,fn,num B,num y,num L,num h,num a,.nil,.bits w] ρ

abbrev RFastRead (a : ℕ) := RO (RP (RT a) (RL RB))

abbrev FastWalkRel : Rel (∀ (_ : RiemannHypothesis) (_ : CharacterAbel.GRH) (_ : ℕ → Bool)
    (_ _ _ _ : ℕ) (a : ℕ), 0<a → Input (SmallPart.Tree a)) :=
  Arrow (BitXCode.Erased RiemannHypothesis) fun _ =>
    Arrow (BitXCode.Erased CharacterAbel.GRH) fun _ =>
      Arrow (Arrow RN fun _ => RB) fun _ =>
        Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun a =>
          Arrow (BitXCode.Erased (0<a)) fun _ => Arrow (RL RB) fun _ => RFastRead a

theorem fast_tree_rel {n : ℕ} (r : Option (SmallPart.Tree n × List Bool)) :
    RFastRead n r (treeTape r) := by
  cases r with
  | none => rfl
  | some r =>
    obtain ⟨t,w⟩ := r
    exact ⟨_,rfl,_,_,rfl,rfl,bool_bits w⟩

theorem finite_test_budget {fn : T} {test : ℕ → Bool}
    (rep : Arrow RN (fun _ => RB) test fn) (R : ℕ) :
    ∃ c : ℕ, ∀ r≤R, Call fn (num r) (.bit (test r)) c := by
  have single (r : ℕ) : ∃ c, Call fn (num r) (.bit (test r)) c := by
    obtain ⟨_,⟨p,ρ,eq,ev⟩,rfl⟩ := rep r (num r) rfl
    obtain ⟨c,ev⟩ := BitXHeap.Tree.counted ev
    exact ⟨c,⟨p,ρ,eq,exact_cost ev⟩⟩
  induction R with
  | zero =>
    obtain ⟨c,law⟩ := single 0
    exact ⟨c,fun r le => (Nat.eq_zero_of_le_zero le).symm ▸ law⟩
  | succ R ih =>
    obtain ⟨a,left⟩ := ih
    obtain ⟨b,right⟩ := single (R+1)
    refine ⟨a+b,fun r le => ?_⟩
    by_cases eq : r=R+1
    · subst r
      exact right.mono (Nat.le_add_left _ _)
    · exact (left r (by omega)).mono (Nat.le_add_right _ _)

theorem bounded_fees (f : ℕ → ℕ) (N : ℕ) : ∃ Q, ∀ b≤N, f b≤Q := by
  induction N with
  | zero => exact ⟨f 0,fun b h => Nat.eq_zero_of_le_zero h ▸ Nat.le_refl _⟩
  | succ N ih =>
    obtain ⟨Q,law⟩ := ih
    refine ⟨Q+f (N+1),fun b h => ?_⟩
    by_cases eq : b=N+1
    · subst b
      exact Nat.le_add_left _ _
    · exact (law b (by omega)).trans (Nat.le_add_right _ _)

theorem fast_walk_body_counted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (test : ℕ → Bool) (fn : T) {fee F N H : ℕ} (B y L : ℕ)
    (tests : ∀ r≤FastEllipticSchedule.width y+1, Call fn (num r) (.bit (test r)) fee)
    (prices : ∀ b≤N, fastNodePrice ⟨b,y,L,B⟩ fee+walkWork b H+300≤F)
    (h a : ℕ) (hh : h≤H) (ha : a≤N) (pos : 0<a) (w : List Bool) (ρ : T) :
    Within fastWalkBody (fastWalkEnv fn B y L h a w ρ)
      (treeTape (BitScreenArithmeticGate.walkInput rh grh test B y L h a pos w)) (potential a*F+160) := by
  let env := fastWalkEnv fn B y L h a w ρ
  have testRep : Within (index 7) env fn 16 := indexed 7 rfl
  have BRep : Within (index 6) env (num B) 14 := indexed 6 rfl
  have yRep : Within (index 5) env (num y) 12 := indexed 5 rfl
  have LRep : Within (index 4) env (num L) 10 := indexed 4 rfl
  have hRep : Within (index 3) env (num h) 8 := indexed 3 rfl
  have aRep : Within (index 2) env (num a) 6 := indexed 2 rfl
  have tape : Within (index 0) env (.bits w) 2 := indexed 0 rfl
  have saved := Within.mk (Within.literal (y := fastNode)) (Within.mk BRep testRep)
  have closure := Within.mk (Within.literal (y := treeKernel)) (Within.mk yRep (Within.mk LRep saved))
  have call := fast_walk_counted rh grh test fn B y L tests prices h a hh ha pos w
  exact (Within.app closure (Within.mk hRep (Within.mk aRep tape)) call).mono (by omega)

theorem fast_walk_rule (ρ : T) : Realizes FastWalkRel BitScreenArithmeticGate.walkInput fastWalkCode ρ := by
  unfold FastWalkRel fastWalkCode
  apply Realizes.lam
  rintro rh _ rfl
  apply Realizes.lam
  rintro grh _ rfl
  apply Realizes.lam
  intro test fn spec
  apply Realizes.lam
  rintro B _ rfl
  apply Realizes.lam
  rintro y _ rfl
  apply Realizes.lam
  rintro L _ rfl
  apply Realizes.lam
  rintro h _ rfl
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  rintro pos _ rfl
  apply Realizes.lam
  intro w raw spec'
  have eq := BitYCoin.input_repr w raw spec'
  subst raw
  obtain ⟨fee,tests⟩ := finite_test_budget spec (FastEllipticSchedule.width y+1)
  obtain ⟨F,prices⟩ := bounded_fees (fun b => fastNodePrice ⟨b,y,L,B⟩ fee+walkWork b h+300) a
  exact ⟨_,(fast_walk_body_counted rh grh test fn B y L tests prices h a le_rfl le_rfl pos w ρ).value,
    fast_tree_rel _⟩

end BitYPrivate
