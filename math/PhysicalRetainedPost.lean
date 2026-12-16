module

public import PhysicalPublicContinuation
public import PhysicalPivotCoverage

@[expose] public section

/-! Astra 6.2. Post-quota randomness for the actual public field loop
and a following marked solver. Each stopped private log uses precisely
the local coin law for that log. An early public factor is absorbing. -/
noncomputable section
namespace PhysicalRetainedPost
open Finset PrivateVirtualUniform MainPrivateEpochProbability MainPrivatePostQuota
open MainPrivateJointSign MainPrivateObservedLedger MainPrivateStoppedDriver MainPrivateScreenScan
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open PrivateWordProduct PrivateAddressedSlots PhysicalPivotPool PublicPivotFinishLaw
open scoped Classical BigOperators
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4096

variable {F : Type} [Fintype F] (D : F→FieldData) (fields : List F)
variable {u v n : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {FieldIndex Aux B : Type*} {K Atom Probe : FieldIndex→Type*}
variable [∀ f,Field (K f)] [∀ f,NumberField (K f)] [∀ f,Fintype (Probe f)]

variable (S : (PhysicalPublicContinuation.Hist u v n) → Pivots F→Type) [∀L w,Fintype (S L w)] [∀L w,Nonempty (S L w)]
variable (solve : ∀L : PhysicalPublicContinuation.Hist u v n,(w : Pivots F)→S L w→Reply (u*v) (ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) L))

abbrev Coins (L : PhysicalPublicContinuation.Hist u v n) := PublicPivotFinishLaw.Work (N:=u*v) (LocalTape D (u*v)) L ×
  PublicPivotFinishLaw.Book (N:=u*v) (LocalTape D (u*v)) (trial D (u*v)) fields L (S L)

def localRun (L : PhysicalPublicContinuation.Hist u v n) (t : Coins (u:=u) (v:=v) (n:=n) D fields S L) : Reply (u*v) (ObservedOutput (FieldIndex:=FieldIndex) (Aux:=Aux) (B:=B) (K:=K) (Atom:=Atom) (Probe:=Probe) L) :=
  PublicPivotFinishLaw.finish (N:=u*v) (LocalTape D (u*v)) (trial D (u*v)) fields L (S L) (solve L) t

variable (X : Context (u*v)) (caps : Caps) (pre : ArrayBook X n)

attribute [local irreducible] recorded AuxiliaryExecutedTree.source

def abortMass (L : PhysicalPublicContinuation.Hist u v n) : ℝ :=
  @PrivateVirtualUniform.prob (PhysicalPivotPool.Book (Obs:=NormRep u v) (R:=Halt (u*v)) D (u*v) L)
    (PrivateFactorSearchLoop.finiteCoins (fun p=>(f : F)→LocalTape D (u*v) p f) _)
    (fun a=>(PhysicalPivotPool.execute (Obs:=NormRep u v) (R:=Halt (u*v)) D (u*v) fields L a).failedFlag=true)

def completedRate (L : PhysicalPublicContinuation.Hist u v n) (ρ : ℝ) : Prop :=
  ∀ a w,PhysicalPivotPool.execute (Obs:=NormRep u v) (R:=Halt (u*v)) D (u*v) fields L a=.row w →
    ρ≤PrivateVirtualUniform.prob (fun z : S L w=>ReplySuccess (solve L w z))

theorem local_bound (L : PhysicalPublicContinuation.Hist u v n) (ε ρ : ℝ) (r0 : 0≤ρ) (r1 : ρ≤1)
    (abort : abortMass D fields L≤ε) (rates : completedRate D fields S solve L ρ) :
    (1-ε)*ρ≤PrivateVirtualUniform.prob (fun z : Coins D fields S L=>ReplySuccess (localRun D fields S solve L z)) :=
  after_rate (LocalTape D (u*v)) (trial D (u*v)) fields L (S L) (solve L) ε ρ r0 r1 abort rates

theorem local_mass (I : Classes u v) (t : Fin n→Classes u v) (ε ρ : ℝ) (r0 : 0≤ρ) (r1 : ρ≤1)
    (L : PhysicalPublicContinuation.Hist u v n) (logged : L=recorded n caps (tapes X pre) I (endpointClasses I t))
    (abort : abortMass D fields L≤ε) (rates : completedRate D fields S solve L ρ) :
    (1-ε)*ρ ≤
      ∑ b : PhysicalPublicContinuation.Coins X caps pre (Coins (u:=u) (v:=v) (n:=n) D fields S),
        if ReplySuccess (PhysicalPublicContinuation.post X caps pre (Coins (u:=u) (v:=v) (n:=n) D fields S)
          (localRun D fields S solve) b L) then PublicReachedCoinLaw.weight b else 0 := by
  have lower := local_bound D fields S solve L ε ρ r0 r1 abort rates
  subst L
  exact lower.trans_eq (PhysicalPublicContinuation.actual X caps pre
    (Coins (u:=u) (v:=v) (n:=n) D fields S) (localRun D fields S solve) I t).symm
end PhysicalRetainedPost
