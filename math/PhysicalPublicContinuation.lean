module

public import PublicPivotFinishLaw
public import PhysicalPrivateEpoch

@[expose] public section

/-! Astra 6.2. A fixed pre-quota book and its finite reachable logs.
For this true recorder the local public probability is exactly the
post-quota mass required by the shared-class sign comparison. -/
noncomputable section
namespace PhysicalPublicContinuation
open Finset MainPrivateStoppedDriver MainPrivateJointSign MainPrivateScreenScan
open MainPrivateObservedLedger MainPrivatePostQuota MainPrivateEpochProbability
open KalaiClassLaw KalaiCompositeRow KalaiCompositeHalving KalaiCompositeAmbient
open KalaiAdaptiveTranscript PrivateWordProduct PrivateAddressedSlots
open PublicReachedCoinLaw
open scoped Classical BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4096

variable {u v n : ℕ} [Fact (2<u)] [Fact (2<v)]
variable (X : Context (u*v)) (caps : Caps) (book : ArrayBook X n)
abbrev Hist (u v n : ℕ) [Fact (2<u)] [Fact (2<v)] := PublicLog u v n Records
abbrev Draw (u v n : ℕ) [Fact (2<u)] [Fact (2<v)] := Classes u v × (Fin n→Classes u v)

def logOf (x : Draw u v n) : Hist u v n :=
  recorded n caps (tapes X book) x.1 (endpointClasses x.1 x.2)

variable {FieldIndex Aux B : Type*} {K Atom Probe : FieldIndex→Type*}
variable [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]
local notation "Output" => ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe)
variable (U : Hist u v n→Type) [∀L,Fintype (U L)] [∀L,Nonempty (U L)]
variable (localRun : ∀ L : Hist u v n, U L→Reply (u*v) (Output L))

abbrev Coins := Book (logOf X caps book) U

def post (localRun : ∀ L : Hist u v n, U L→Reply (u*v) (Output L)) (b : Coins X caps book U) : Continuation (u:=u) (v:=v) (Payload:=Records)
    (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) n :=
  fun L => PublicReachedCoinLaw.execute (logOf X caps book) U (Out:=fun l=>Reply (u*v) (Output l)) localRun (fun _=>Reply.failure) b L

theorem actual (localRun : ∀ L : Hist u v n, U L→Reply (u*v) (Output L)) (I : Classes u v) (t : Fin n→Classes u v) :
    let L := recorded n caps (tapes X book) I (endpointClasses I t)
    (∑ b : Coins X caps book U,if ReplySuccess (post (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) X caps book U localRun b L) then weight b else 0)=
       PrivateVirtualUniform.prob (fun w=>ReplySuccess (localRun L w)) := by
  exact actual_weight (logOf X caps book) U localRun (fun _=>.failure) (I,t) ReplySuccess
end PhysicalPublicContinuation
