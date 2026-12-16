module

public import BitYFlagFamily
public import BitYFlagMarkTree
public import BitYFlagContinue
public import BitYPublicBundle

@[expose] public section

/-! Bind the draw list and the sparse continuation once before the public
queue. The mark calculation uses the supplied metadata closure. -/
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

abbrev Rule :=
  Arrow RN fun {k}=>Arrow RN fun {N}=>Arrow RN fun {n}=>Arrow RN fun {m}=>
  Arrow (Erased (NeZero N)) fun [NeZero N]=>
  Arrow (RData k N n m) fun D=>Arrow (Arrow (I N.size) (Q D.P)) fun _=>
  Arrow (Erased RiemannHypothesis) fun _=>Arrow (Erased CharacterAbel.GRH) fun _=>
  Arrow (Arrow (I N.size) (fun _=>RNumbers)) fun a=>
  Arrow (Erased (∀ i,a i=numbers (D.P i) (width N))) fun _=>
  Arrow (RForms (draws D).length m) fun _=>
  Arrow (RRows (LatePrivateCutoffs.raw k N)) fun _=>Arrow (RL RB) fun _=>
    BitYFlag.Response N N.size

def issue (go : T) :=
  T.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app go
    (index 14)) (index 13)) (index 11)) (.literal .nil)) (.literal .nil))
      (.fst (.fst .arg))) (index 3)) (.snd (.fst .arg))) (index 2)) (.snd .arg)) (index 1)

noncomputable def prepare : T :=
  let x := BitYPublic.bundle (index 12) (index 8) (index 4)
  let f := BitYFlag.formFamily (index 13) (index 12) (index 11) (index 10) (index 8) (index 7) (index 4)
  let j := BitYFlagMark.read (index 13) (index 12) (index 11) (index 10) (index 4)
  .mk x (BitYFlagSolve.closure f (index 1) j)

noncomputable def body (go : T) := T.app (.lam (issue go)) prepare
noncomputable def driver (go : T) := lambdas 14 (body go)
noncomputable def env (go : T) (k N n m : ℕ) (d u b g x : T) (bits : List Bool) (ρ : T) :=
  let p := body go
  push (.bits bits) (lambdas 0 p) (
    push (x) (lambdas 1 p) (
    push (g) (lambdas 2 p) (
    push (.nil) (lambdas 3 p) (
    push (b) (lambdas 4 p) (
    push (.nil) (lambdas 5 p) (
    push (.nil) (lambdas 6 p) (
    push (u) (lambdas 7 p) (
    push (d) (lambdas 8 p) (
    push (.nil) (lambdas 9 p) (
    push (num m) (lambdas 10 p) (
    push (num n) (lambdas 11 p) (
    push (num N) (lambdas 12 p) (
    push (num k) (lambdas 13 p) (ρ))))))))))))))

noncomputable def payload (n m : ℕ) (d u b x : T) (j : ℕ) :=
  BitYFlagSolve.reader (BitYFlag.bundle n m d u b) x j

noncomputable def budget (k N n m L K : ℕ) :=
  BitYPublic.fee N L + BitYFlagMark.cost k N n m K + 550

theorem assembled (hd : RData k N n m D d) (aux : AuxCalls D d (access N.size+500))
    (hb : Lookups (fun _=>RNumbers) L a b) (valid : BitYFlagMark.Valid a b K)
    (go u g x : T) (bits : List Bool) (ρ : T) :
    ∃ w z,Within prepare (env go k N n m d u b g x bits ρ)
      (.pair (.pair w z) (payload n m d u b x (markWidthWith k N n m a))) (budget k N n m L K) ∧
      RL RDraw (draws D) w ∧ RBads (draws D).length (fun i=>(a (auxSlot D i)).bad) z ∧
      BitYPublic.Bads (fun i=>(a (auxSlot D i)).bad) z (L+12) := by
  let e := env go k N n m d u b g x bits ρ
  have r := idx 13 (num k) (env:=e) rfl
  have s := idx 12 (num N) (env:=e) rfl
  have t := idx 11 (num n) (env:=e) rfl
  have v := idx 10 (num m) (env:=e) rfl
  have f := idx 8 d (env:=e) rfl
  have p := idx 7 u (env:=e) rfl
  have h := idx 4 b (env:=e) rfl
  obtain ⟨w,z,run,rw,rz,fee⟩ := BitYPublic.bundle_counted hd aux hb s f h
  have mark := BitYFlagMark.counted valid r s t v h
  have fam := BitYFlag.family_counted r s t v f p h
  have c := BitYFlagSolve.closure_count fam (idx 1 x (env:=e) rfl) mark
  exact ⟨w,z,(run.mk c).mono (by unfold budget; omega),rw,rz,fee⟩

end
end BitYFlagPublic
set_option linter.hashCommand false in
#print axioms BitYFlagPublic.assembled
