module

public import BitYFlagPrepare

@[expose] public section

/-! Value and visit contracts for the arguments entering the public
queue reader. The value contract needs no seed or oracle price. -/
namespace BitYFlagPublic
open BitXCode BitYCost
open BitYFlag (RData RPublic RFamily PricedProbe AuxCalls)
open BitYPublic (RRows)
open BitYPublic.Fields (RDraw RBads RForms)
open BitYProbeCount (access RNumbers lambdas)
open BitYFamily (I Q Lookups)
open BitYSparseCode (push idx)
open BitXCode (index)
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateUniformProbeFamily (width)
open BitPublicPivotCursor (draws auxSlot)
open BitPublicPivotDebit (SourceForm)
open BitPublicSparseReserve (markWidthWith)
open NativePhysicalPrepared (Returned)
open ReachedPublicCursor (Public)
open BitXUncut (readPublic)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 31000
noncomputable section
variable {k N n m K L : ℕ} [NeZero N] {D : Data k N n m} {out : D.Probes}
  {a : FieldSlot N.size→ProbeNumbers} {known : ∀ i,a i=numbers (D.P i) (width N)}
  {log : Returned (LatePrivateCutoffs.raw k N)} {forms : SourceForm D}
  {d u b g x ρ go : T} {bits : List Bool}

theorem prepare_value (hd : RData k N n m D d)
    (hb : Arrow (I N.size) (fun _=>RNumbers) a b)
    (go u g x : T) (bits : List Bool) (ρ : T) :
    ∃ w z,Eval prepare (env go k N n m d u b g x bits ρ)
      (.pair (.pair w z) (payload n m d u b x (markWidthWith k N n m a))) ∧
      RL RDraw (draws D) w ∧ RBads (draws D).length (fun i=>(a (auxSlot D i)).bad) z := by
  obtain ⟨_,valid⟩ := BitYFlagMark.valid hb
  let e := env go k N n m d u b g x bits ρ
  have r := idx 13 (num k) (env:=e) rfl
  have s := idx 12 (num N) (env:=e) rfl
  have t := idx 11 (num n) (env:=e) rfl
  have v := idx 10 (num m) (env:=e) rfl
  have f := idx 8 d (env:=e) rfl
  have p := idx 7 u (env:=e) rfl
  have h := idx 4 b (env:=e) rfl
  obtain ⟨w,z,run,rw,rz⟩ := BitYPublic.bundle_value hd hb s.value f.value h.value
  have mark := BitYFlagMark.counted valid r s t v h
  have fam := BitYFlag.family_counted r s t v f p h
  have c := BitYFlagSolve.closure_count fam (idx 1 x (env:=e) rfl) mark
  exact ⟨w,z,.mk run c.value,rw,rz⟩

noncomputable def scope (go : T) (k N n m : ℕ) (d u b g x : T)
    (bits : List Bool) (ρ w z : T) (j : ℕ) :=
  push (.pair (.pair w z) (payload n m d u b x j)) (issue go) (env go k N n m d u b g x bits ρ)

theorem positioned (hd : RData k N n m D d) (aux : AuxCalls D d (access N.size+500))
    (hb : Lookups (fun _=>RNumbers) L a b) (valid : BitYFlagMark.Valid a b K)
    {V : ℕ} {v : T}
    (rest : ∀ w z,RL RDraw (draws D) w →
      RBads (draws D).length (fun i=>(a (auxSlot D i)).bad) z →
      BitYPublic.Bads (fun i=>(a (auxSlot D i)).bad) z (L+12) →
      Within (issue go) (scope go k N n m d u b g x bits ρ w z (markWidthWith k N n m a)) v V) :
    Within (body go) (env go k N n m d u b g x bits ρ) v (budget k N n m L K+V+2) := by
  obtain ⟨w,z,step,rw,rz,hz⟩ := assembled hd aux hb valid go u g x bits ρ
  exact (Within.app .lam step (rest w z rw rz hz)).mono (by omega)

end
end BitYFlagPublic
set_option linter.hashCommand false in
#print axioms BitYFlagPublic.prepare_value
