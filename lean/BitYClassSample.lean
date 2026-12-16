module

public import BitYClassRetry
public import BitYPrivateDrawLimits
public import BitYProbeCountReady
public import BitYReadWord

@[expose] public section

/-! Price the installed class sampler and recover the exact returned class
and suffix from its compiler certificate. Only the single proposal remains. -/
namespace BitYClassRetry
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitYDelayed (smaller)
open BitXCode (index)
open BitYPrivate (drawLimitTree DrawLimitsR)
open KalaiBinaryClassCursor (Limits accepted)
open KalaiClassLaw (Reduced)
open BitYProbeCount (evaluation_unique)
noncomputable section
set_option maxHeartbeats 6200000
set_option maxRecDepth 30000

variable {N i j k K : ℕ} {ρ x y f z : T} {L : Limits}

def answer (a : Reduced N) (u : T) := u.left=num a.a ∧ u.right.left=integer a.r

def Result (r : Option (Reduced N) × List Bool) (z : T) :=
  ∃ t, z=.pair t (.bits r.2) ∧
    ((r.1=none ∧ t=.nil) ∨ (∃ a u, r.1=some a ∧ t=.pair u .nil ∧ answer a u))

noncomputable def entry := (loop.lam.lam.app propose).app outer
noncomputable def frame (ρ : T) (N : ℕ) (L : Limits) :=
  put [.nil,.nil,num N,drawLimitTree L] (curry 4 entry) ρ

noncomputable def mount (x y : T) :=
  ((((YPrograms.code.KalaiBinaryClassCursor.accepted.app T.nil.literal).app T.nil.literal).app x).app y)

theorem semantic (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (b : List Bool)
    (a : Within x ρ (num N) i) (l : Within y ρ (drawLimitTree L) j)
    (m : Within (mount x y) ρ f k) (r : Call f (.bits b) z K) :
    Result (accepted rh grh N L b) z := by
  have h := YPrograms.correct.KalaiBinaryClassCursor.accepted ρ
  have p := h.app (a:=rh) (d:=T.nil.literal) ⟨_,.literal,rfl⟩
  have q := p.app (a:=grh) (d:=T.nil.literal) ⟨_,.literal,rfl⟩
  have s := q.app (a:=N) (d:=x) ⟨_,a.value,rfl⟩
  have t := s.app (a:=L) (d:=y) ⟨_,l.value,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨v,ev,u,w,eq,opt,bits⟩ := t.app (a:=b) (d:=(T.bits b).literal) ⟨_,.literal,bool_bits b⟩
  have same := evaluation_unique (r.value.run m.value .literal) ev
  refine ⟨u,same.trans (eq.trans (congrArg (T.pair u) (BitYCoin.input_repr _ _ bits))),?_⟩
  cases h : (accepted rh grh N L b).1 with
  | none =>
    rw [h] at opt
    exact Or.inl ⟨rfl,opt⟩
  | some a =>
    rw [h] at opt
    obtain ⟨u,rfl,rep⟩ := opt
    exact Or.inr ⟨a,u,rfl,rfl,rep.1,rep.2.1⟩

theorem sampled {C : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (a : Within x ρ (num N) i) (l : Within y ρ (drawLimitTree L) j)
    (p : Within propose (frame ρ N L) f C) (h : Proposal f K) :
    ∃ v, Within (mount x y) ρ v (i+j+C+30*L.outer.size+800) ∧
      ∀ b : List Bool, ∃ z, Call v (.bits b) z (fee K L.outer) ∧ Result (accepted rh grh N L b) z := by
  let e := frame ρ N L
  let r := push (num L.outer) loop (push f loop.lam e)
  have o : Within outer e (num L.outer) 25 := by
    have t := within_eval% outer at e using []
    exact t.mono (by decide)
  have looped := make (idx 0 (num L.outer) (env:=r) rfl) (idx 1 f (env:=r) rfl)
  have full : Within (mount x y) ρ (cursor f r (BitYDelayCost.closure smaller (num L.outer) r) L.outer)
      (i+j+C+30*L.outer.size+800) := by
    unfold mount
    rw [installed]
    exact (Within.app (.app (.app (.app .lam .literal .lam) .literal .lam) a .lam) l
      (.app (.app .lam p .lam) o looped)).mono (by omega)
  refine ⟨_,full,fun b => ?_⟩
  obtain ⟨v,c⟩ := counted h r (BitYDelayCost.closure smaller (num L.outer) r) L.outer b
  exact ⟨v,c,semantic rh grh b a l full c⟩

end
end BitYClassRetry
#print axioms BitYClassRetry.sampled
