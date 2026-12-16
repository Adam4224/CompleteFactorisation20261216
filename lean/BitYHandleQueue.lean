module

public import BitYHandleReply
public import BitYFlagPublic

@[expose] public section

/-! Instantiate the queue's parametric result relation with the
access bound carried by the successful family. -/
namespace BitYFlagSolve
open BitXCode BitYCost BitYFlag
open BitYPublic (RRows)
open BitYSparseCode (push idx)
open NativeMixedLedger (Family FieldSlot)
open NativeObservedArchive (PivotRows)
open NativePhysicalPrepared (Returned)
open MainInternalChildLoop (Outcome)
open BitXUncut (solve)
open BitYProbeCount (lambdas)
open BitXCode (index)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
noncomputable section
variable {N m k s B K j : ℕ} {F : Family N k} {rs : Returned m}
  {f x y t : T} {packer : PivotRows s → PivotRows k}

open LateOpenedProbePayoff (Data)
open BitPublicPivotCursor (draws)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicSparseReserve (pack markWidthWith)
open LateUniformProbeFamily (width)
open BitPublicResidentField (family)
open BitPublicPaidTerminal (numericalRows rawAgreement)
variable {n : ℕ} [NeZero N] {D : Data k N n m} {out : D.Probes}
  {a : FieldSlot N.size→ProbeNumbers} {known : ∀ i,a i=numbers (D.P i) (width N)}
  {log : Returned (LatePrivateCutoffs.raw k N)}


abbrev Keep (K N s : ℕ) := Arrow (ROutcome N (RPivots s)) fun _=>Arrow (RL RB) fun _=>
  Retained K N N.size

theorem continue_ready (r : Ready (family D out a known) f K)
    (hr : RRows (LatePrivateCutoffs.raw k N) log x) :
    Keep K N (draws D).length («continue» D out a known log) (reader f x (markWidthWith k N n m a)) := by
  intro p t h
  refine ⟨_,(Call.body Within.lam).value,?_⟩
  intro bits z hz
  rw [BitYCoin.input_repr bits z hz]
  obtain ⟨v,e,hv⟩ := retain_response r (log_repr hr) (pivot_repr D) h (markWidthWith k N n m a) bits
  exact ⟨v,e.value,hv⟩


end
end BitYFlagSolve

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


theorem resident {run : T} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    (htrial : ∀ ρ,Realizes Mounted.TrialRule trial run ρ)
    (hd : RData k N n m D d) (hb : Arrow (I N.size) (fun _=>RNumbers) a b)
    (ready : BitYFlag.Ready (BitPublicResidentField.family D out a known) (BitYFlag.bundle n m d u b) K)
    (hg : RForms (draws D).length m forms g) (hx : RRows (LatePrivateCutoffs.raw k N) log x)
    (bits : List Bool) (ρ : T) :
    Realizes (BitYFlag.Retained K N N.size) (readPublic D out rh grh a known forms log bits)
      (body (Go.code run)) (env (Go.code run) k N n m d u b g x bits ρ) := by
  rw [read_eq]
  obtain ⟨w,z,prep,rw,rz⟩ := prepare_value hd hb (Go.code run) u g x bits ρ
  let j := markWidthWith k N n m a
  let e := scope (Go.code run) k N n m d u b g x bits ρ w z j
  have arg : Within .arg e (.pair (.pair w z) (payload n m d u b x j)) 2 := .arg
  have c := BitYFlagSolve.continue_ready ready hx
  have h0 : Realizes RN k (index 14) e := ⟨_,(idx 14 (num k) (env:=e) rfl).value,rfl⟩
  have h1 : Realizes RN N (index 13) e := ⟨_,(idx 13 (num N) (env:=e) rfl).value,rfl⟩
  have h2 : Realizes RN m (index 11) e := ⟨_,(idx 11 (num m) (env:=e) rfl).value,rfl⟩
  have h3 : Realizes (Erased RiemannHypothesis) rh (.literal .nil) e := ⟨_,.literal,rfl⟩
  have h4 : Realizes (Erased CharacterAbel.GRH) grh (.literal .nil) e := ⟨_,.literal,rfl⟩
  have hg0 := (((((Go.realizes (A:=Answer) (fun n => BitYFlag.Resident K n n.size) htrial e).app h0).app h1).app h2).app h3).app h4
  have hg1 := hg0.app (a:=draws D) ⟨_,arg.left.left.value,rw⟩
  have hg2 := hg1.app (a:=forms) ⟨_,(idx 3 g (env:=e) rfl).value,hg⟩
  have hg3 := hg2.app (a:=fun i=>(a (auxSlot D i)).bad) ⟨_,arg.left.right.value,rz⟩
  have hg4 := hg3.app (a:=log) ⟨_,(idx 2 x (env:=e) rfl).value,hx⟩
  have hg5 := hg4.app (a:=BitYFlagSolve.«continue» D out a known log) ⟨_,arg.right.value,c⟩
  obtain ⟨v,ev,hv⟩ := hg5.app (a:=bits) ⟨_,(idx 1 (.bits bits) (env:=e) rfl).value,bool_bits bits⟩
  exact ⟨v,.app .lam prep ev,hv⟩

end
end BitYFlagPublic

#print axioms BitYFlagPublic.resident
