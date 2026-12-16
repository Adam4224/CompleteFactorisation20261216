module

public import BitYFlagInputs
public import BitYPublicGo

@[expose] public section

/-! A curried reader for the public phase, from the supplied probe closures
through the pivot queue, the exact flag archive and the sparse solver. -/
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

open BitYPublic
open BitAuxiliaryPaidTrial (trial)
abbrev Answer (N : ℕ) := Public N N.size
abbrev RA (N : ℕ) : Rel (Answer N) := RPublic N N.size

theorem read_eq (D : Data k N n m) (out : D.Probes) (rh : RiemannHypothesis)
    (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
    (known : ∀ i,a i=numbers (D.P i) (width N)) (forms : SourceForm D)
    (log : Returned (LatePrivateCutoffs.raw k N)) :
    readPublic D out rh grh a known forms log =
    Go.read Answer (k:=k) (N:=N) (m:=m) rh grh (draws D) forms
      (fun i=>(a (auxSlot D i)).bad) log (BitYFlagSolve.«continue» D out a known log) := by
  unfold readPublic BitPublicPivotDebit.pivot
  rw [BitPublicPivotCursor.memo_value]
  rfl

noncomputable def code (run : T) := driver (Go.code run)

theorem rule {run : T} (htrial : ∀ ρ,Realizes Mounted.TrialRule trial run ρ) (ρ : T) :
    Realizes Rule (@readPublic) (code run) ρ := by
  apply Realizes.lam
  rintro k _ rfl
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro inst _ rfl
  apply Realizes.lam
  intro D d hd
  apply Realizes.lam
  intro out u hu
  apply Realizes.lam
  rintro rh _ rfl
  apply Realizes.lam
  rintro grh _ rfl
  apply Realizes.lam
  intro a b hb
  apply Realizes.lam
  rintro known _ rfl
  apply Realizes.lam
  intro forms g hg
  apply Realizes.lam
  intro log x hx
  apply Realizes.lam
  intro bits t ht
  obtain rfl := BitYProbeCount.input_eq ht
  rw [read_eq]
  obtain ⟨w,z,prep,rw,rz⟩ := prepare_value hd hb (Go.code run) u g x bits ρ
  let j := markWidthWith k N n m a
  let e := scope (Go.code run) k N n m d u b g x bits ρ w z j
  have arg : Within .arg e (.pair (.pair w z) (payload n m d u b x j)) 2 := .arg
  have c := BitYFlagSolve.continue_exact (BitYFlag.bundle_exact known hd hu hb) hx
  have h0 : Realizes RN k (index 14) e := ⟨_,(idx 14 (num k) (env:=e) rfl).value,rfl⟩
  have h1 : Realizes RN N (index 13) e := ⟨_,(idx 13 (num N) (env:=e) rfl).value,rfl⟩
  have h2 : Realizes RN m (index 11) e := ⟨_,(idx 11 (num m) (env:=e) rfl).value,rfl⟩
  have h3 : Realizes (Erased RiemannHypothesis) rh (.literal .nil) e := ⟨_,.literal,rfl⟩
  have h4 : Realizes (Erased CharacterAbel.GRH) grh (.literal .nil) e := ⟨_,.literal,rfl⟩
  have hg0 := (((((Go.realizes RA htrial e).app h0).app h1).app h2).app h3).app h4
  have hg1 := hg0.app (a:=draws D) ⟨_,arg.left.left.value,rw⟩
  have hg2 := hg1.app (a:=forms) ⟨_,(idx 3 g (env:=e) rfl).value,hg⟩
  have hg3 := hg2.app (a:=fun i=>(a (auxSlot D i)).bad) ⟨_,arg.left.right.value,rz⟩
  have hg4 := hg3.app (a:=log) ⟨_,(idx 2 x (env:=e) rfl).value,hx⟩
  have hg5 := hg4.app (a:=BitYFlagSolve.«continue» D out a known log) ⟨_,arg.right.value,c⟩
  obtain ⟨v,ev,hv⟩ := hg5.app (a:=bits) ⟨_,(idx 1 (.bits bits) (env:=e) rfl).value,ht⟩
  exact ⟨v,.app .lam prep ev,hv⟩

end
end BitYFlagPublic
set_option linter.hashCommand false in
#print axioms BitYFlagPublic.rule
