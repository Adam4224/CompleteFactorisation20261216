module

public import BitYSetupProbe

@[expose] public section

namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)


abbrev RBase := Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => RI
abbrev RSeed (N n h : ℕ) : Rel (Seed N n h) := fun S =>
  more (more (more (RFinset RN S.binary.1.1) (more (Arrow RN (fun _ => RZ 2) S.binary.1.2)
    (more (Erased _ S.binary.1.3) (fun _ => True)))) (fun _ => True))
    (more (Erased _ S.monic) (more (Erased _ S.irreducible) (more (Erased _ S.degree)
      (more (more (RBase S.base.c) (more (RBase S.base.e)
        (more (Erased _ S.base.3) (fun _ => True)))) (fun _ => True)))))

abbrev RFactor (N : ℕ) : Rel (Factor N) := fun d x => x = num d.val
abbrev RAnswer (N : ℕ) := RP (RO (RFactor N)) (RL RB)
abbrev RCharge (N : ℕ) := RP (RO (RAnswer N)) RN
abbrev RNext {k N n m : ℕ} [NeZero N] (D : Data k N n m) :
    Rel (Runtime D (Option (Factor N) × List Bool)) :=
  Arrow (Arrow (I N.size) (Q D.P)) fun _ =>
  Arrow (Arrow (I N.size) (fun _ => RNumbers)) fun a =>
  Arrow (Erased (∀ i, a i=numbers (D.P i) (width N))) fun _ =>
  Arrow (Arrow (I N.size) (fun i => Arrow (RF (levels n m i+2+1)) (fun _ => RI))) fun F =>
  Arrow (Erased (∀ i,F i=(D.P i).form)) fun _ =>
  Arrow (Erased (∃ fs,D.auxResult=.row fs)) fun _ =>
  Arrow (RL RB) fun _ => RAnswer N

def finish (go : T) : T :=
  let o := T.fst .arg
  let pr := T.fst o
  let tag := T.fst pr
  .mk (.branch o (.literal .nil)
    (.mk (.branch tag pr go) (.literal .nil))) (.snd .arg)

variable {α : Type} {R : Rel α} {N B : ℕ} {ρ t go : T}
    {q : Run α} {g : α → List Bool → Option (Factor N) × List Bool}

def post (q : Run α) (g : α → List Bool → Option (Factor N) × List Bool) :=
  (q.1.map (fun (out,tail) => out.elim (none,tail) (fun x => g x tail)),q.2)

def accepted (x w : T) (k : ℕ) : T :=
  .pair (.pair (.pair (.pair x .nil) w) .nil) (num k)

def chargedEnv (t go ρ : T) := T.pair t (.pair (finish go) ρ)

theorem finish_counted (h : RRun R q t)
    (next : ∀ x xs u w, q.1=some (some x,xs) → t=accepted u w q.2 →
      R x u → RL RB xs w → ∃ v, Within go (chargedEnv t go ρ) v B ∧ RAnswer N (g x xs) v) :
    ∃ y, Within (finish go) (chargedEnv t go ρ) y (B+30) ∧ RCharge N (post q g) y := by
  obtain ⟨_,_,rfl,h,rfl⟩ := h
  rcases q with ⟨_|⟨_|b,last⟩,fee⟩
  · change _ = T.nil at h
    subst_vars
    refine ⟨_,((Within.no Within.arg.left Within.literal).mk Within.arg.right).mono (by omega),
      _,_,rfl,rfl,rfl⟩
  · obtain ⟨_,rfl,_,w,rfl,hv,hw⟩ := h
    change _ = T.nil at hv
    subst_vars
    exact ⟨_,((Within.yes Within.arg.left
      ((Within.no Within.arg.left.left.left Within.arg.left.left).mk Within.literal)).mk
      Within.arg.right).mono (by omega),_,_,rfl,⟨_,rfl,_,_,rfl,rfl,hw⟩,rfl⟩
  · obtain ⟨_,rfl,_,w,rfl,⟨x,rfl,hx⟩,hw⟩ := h
    obtain ⟨y,e,hy⟩ := next b last x w rfl rfl hx hw
    exact ⟨_,((Within.yes Within.arg.left
      ((Within.yes Within.arg.left.left.left e).mk Within.literal)).mk
      Within.arg.right).mono (by omega),_,_,rfl,⟨_,rfl,hy⟩,rfl⟩

theorem finish_realizes (h : RRun R q t)
    (next : ∀ x xs u w, R x u → RL RB xs w →
      Realizes (RAnswer N) (g x xs) go (chargedEnv (accepted u w q.2) go ρ)) :
    Realizes (RCharge N) (post q g) (finish go) (chargedEnv t go ρ) := by
  have step : ∃ B, ∀ x xs u w, q.1=some (some x,xs) → t=accepted u w q.2 →
      R x u → RL RB xs w → ∃ v, Within go (chargedEnv t go ρ) v B ∧ RAnswer N (g x xs) v := by
    by_cases ok : ∃ x xs u w, q.1=some (some x,xs) ∧ t=accepted u w q.2 ∧ R x u ∧ RL RB xs w
    · obtain ⟨x,xs,u,w,e,rfl,hx,hw⟩ := ok
      obtain ⟨v,ev,hv⟩ := next x xs u w hx hw
      obtain ⟨B,b⟩ := BitXHeap.Tree.counted ev
      refine ⟨B,?_⟩
      intro x' xs' u' w' e' et _ _
      rw [e] at e'
      simp only [Option.some.injEq,Prod.mk.injEq] at e'
      simp only [accepted,T.pair.injEq,and_true] at et
      obtain ⟨rfl,rfl⟩ := e'
      obtain ⟨rfl,rfl⟩ := et
      exact ⟨_,exact_cost b,hv⟩
    exact ⟨0,fun x xs u w e et hx hw => (ok ⟨x,xs,u,w,e,et,hx,hw⟩).elim⟩
  obtain ⟨B,b⟩ := step
  obtain ⟨v,e,hv⟩ := finish_counted h b
  exact ⟨v,e.value,hv⟩

end
end BitYSetup
#print axioms BitYSetup.finish_realizes
