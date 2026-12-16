module

public import BitYClassSample

@[expose] public section

/-! The proposal estimate need only bound visits. Compiler correctness
recovers the option tag and the list required for the next attempt. -/
namespace BitYClassRetry
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
open BitYPrivate (drawLimitTree draw_limits_fast)
open KalaiBinaryClassCursor (Limits accepted)
open BitYProbeCount (evaluation_unique)
open BitPrivateCachedOutput (drawLimits)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
variable {N i j r K : ℕ} {ρ x y f z : T} {L : Limits}

def Attempts (N : ℕ) (L : Limits) (ρ : T) (K : ℕ) :=
  ∃ f, Within propose (frame ρ N L) f K ∧
    ∀ b : List Bool, ∃ z, Call f (.bits b) z K

theorem proposal_paid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (p : Within propose (frame ρ N L) f K)
    (bnd : ∀ b : List Bool, ∃ z, Call f (.bits b) z K) : Proposal f K := by
  let e := frame ρ N L
  have h := YPrograms.correct.KalaiBinaryClassCursor.propose e
  have r := h.app (a:=rh) (d:=T.nil.literal) ⟨_,.literal,rfl⟩
  have q := r.app (a:=grh) (d:=T.nil.literal) ⟨_,.literal,rfl⟩
  have s := q.app (a:=N) (d:=index 1) ⟨_,(idx 1 (num N) (env:=e) rfl).value,rfl⟩
  have t := s.app (a:=L) (d:=index 0)
    ⟨_,(idx 0 (drawLimitTree L) (env:=e) rfl).value,rfl,rfl,rfl,rfl,rfl,trivial⟩
  intro b
  obtain ⟨z,c⟩ := bnd b
  obtain ⟨v,ev,u,w,eq,opt,bits⟩ := t.app (a:=b) (d:=(T.bits b).literal) ⟨_,.literal,bool_bits b⟩
  have same := evaluation_unique (c.value.run p.value .literal) ev
  rw [same,eq,BitYCoin.input_repr _ _ bits] at c
  refine ⟨u,_,c,?_⟩
  cases h : (KalaiBinaryClassCursor.propose rh grh N L b).1 with
  | none => rw [h] at opt; exact Or.inl opt
  | some a =>
    rw [h] at opt
    obtain ⟨v,rfl,_⟩ := opt
    exact Or.inr ⟨v,rfl⟩

noncomputable def prep (N r K : ℕ) :=
  (N.size+r.size+2)^BitYSeed.exp draw_limits_fast + K + 30*(drawLimits N r).outer.size+950

theorem prepare (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : Within x ρ (num N) i) (b : Within y ρ (num r) j)
    (h : Attempts N (drawLimits N r) ρ K) :
    ∃ v, Within (mount x ((BitYPrivate.drawLimitsCode.app x).app y)) ρ v (i+i+j+prep N r K) ∧
      ∀ w : List Bool, ∃ z, Call v (.bits w) z (fee K (drawLimits N r).outer) ∧
        Result (accepted rh grh N (drawLimits N r) w) z := by
  obtain ⟨f,p,h⟩ := h
  obtain ⟨v,l,all⟩ := sampled rh grh a (BitYPrivate.draw_limits_apply a b) p
    (proposal_paid rh grh p h)
  exact ⟨v,l.mono (by unfold prep; omega),all⟩
end
end BitYClassRetry
#print axioms BitYClassRetry.prepare
