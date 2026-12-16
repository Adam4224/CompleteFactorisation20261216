module

public import PhysicalNativeGate

@[expose] public section

/-! Astra 6.2. At each stopped public log the ordered field search and
the sparse marked solve draw separate finite random words. The private
screen's post-quota tape exposes only the coordinate of the log reached. -/
noncomputable section
namespace PhysicalMarkedContinuation
open NativeMixedLedger NativeMixedPrepared PhysicalNativeGate PhysicalColumnAllowance
open MainPrivateStoppedDriver MainPrivateEpochProbability MainPrivatePostQuota MainPrivateObservedLedger
open MainPrivateJointSign MainPrivateEpochSuccess MainPrivateScreenScan
open KalaiCompositeRow KalaiCompositeHalving KalaiAdaptiveTranscript KalaiClassLaw
open PhysicalPivotPool PhysicalPublicContinuation PrivateAddressedSlots PrivateAddressedArray
open KalaiPhysicalPrivateRow KalaiCompositeAmbient Finset
open scoped Classical BigOperators
set_option maxHeartbeats 5800000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 4096

variable {u v k raw : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (F : Family (u*v) k) (G : NativeMixedPrepared.Family.Guards F)
    (T : NativeMixedPrepared.Family.ProbeBook F) (use : PhysicalNativeGate.Usable F)
    (fields : List (Fin k))

abbrev S (L : Hist u v raw) (w : NativeObservedArchive.PivotRows k) :=
  (action F G T use L w).Tape
abbrev U (L : Hist u v raw) :=
  PhysicalRetainedPost.Coins (PhysicalArchiveHigh.data F) fields (S F G T use) L

def run (L : Hist u v raw) (a : U F G T use fields L) :=
  PhysicalRetainedPost.localRun (PhysicalArchiveHigh.data F) fields (S F G T use)
    (fun l w=>(action F G T use l w).run) L a

variable (X : Context (u*v))
abbrev Toss (pre : ArrayBook X raw) :=
  PhysicalPublicContinuation.Coins X (printedCaps (u*v) (pages F)) pre (U F G T use fields)

def post (pre : ArrayBook X raw) (t : Toss F G T use fields X pre) :=
  PhysicalPublicContinuation.post X (printedCaps (u*v) (pages F)) pre (U F G T use fields)
    (run F G T use fields) t

attribute [local irreducible] PhysicalNativeGate.action recorded PhysicalPublicContinuation.post
attribute [local irreducible] PrivateFactorSearchLoop.Coins RetainedPivotExecution.tasks PublicReachedCoinLaw.logs

private theorem sameProb {A : Type*} (i j : Fintype A) (f g : A→Prop)
    (same : ∀x,f x↔g x) : @PrivateVirtualUniform.prob A i f = @PrivateVirtualUniform.prob A j g := by
  have eq : i=j := Subsingleton.elim _ _
  subst j
  exact congrArg (@PrivateVirtualUniform.prob A i) (funext (fun x=>propext (same x)))

theorem local_probability (pre : ArrayBook X raw) (shared : Classes u v) (ends : Fin raw→Classes u v)
    (L : Hist u v raw)
    (logged : L=recorded raw (printedCaps (u*v) (pages F)) (tapes X pre) shared (endpointClasses shared ends))
    (ε : ℝ) (abort : PhysicalRetainedPost.abortMass (PhysicalArchiveHigh.data F) fields L≤ε)
    (rates : ∀bits w,PhysicalPivotPool.execute (PhysicalArchiveHigh.data F) (u*v) fields L bits=.row w →
      (105/128:ℝ)≤PhysicalPublicAction.mass (action F G T use L w) ReplySuccess) :
    (1-ε)*(105/128:ℝ)≤ ∑z : Toss F G T use fields X pre,
      if ReplySuccess (post F G T use fields X pre z L) then PublicReachedCoinLaw.weight z else 0 := by
  have hb : (1-ε)*(105/128:ℝ)≤PrivateVirtualUniform.prob
      (fun t : U F G T use fields L=>ReplySuccess (run F G T use fields L t)) := by
    have estimate := PhysicalRetainedPost.local_bound (u:=u) (v:=v) (n:=raw) (FieldIndex:=FieldSlot k) (Aux:=ℕ)
      (B:=FifthSignedSourceWord.RationalKey) (K:=F.K) (Atom:=fun _=>NativeFixedLedger.AtomKey raw) (Probe:=F.Probe)
      (PhysicalArchiveHigh.data F) fields (S F G T use) (fun l w=>(action F G T use l w).run)
      L ε (105/128) (by norm_num) (by norm_num) abort rates
    apply estimate.trans_eq
    exact sameProb _ _ _ _ (fun _=>Iff.rfl)
  have same := PhysicalPublicContinuation.actual (u:=u) (v:=v) (n:=raw) (FieldIndex:=FieldSlot k) (Aux:=ℕ)
    (B:=FifthSignedSourceWord.RationalKey) (K:=F.K) (Atom:=fun _=>NativeFixedLedger.AtomKey raw) (Probe:=F.Probe)
    X (printedCaps (u*v) (pages F)) pre (U F G T use fields) (run F G T use fields) shared ends
  subst L
  unfold post
  exact hb.trans_eq same.symm

def factorMass {b : ℕ} (bound : cap (u*v)≤2^b) :=
  ∑ a : ArrayBook X (printedRaw (u*v)), physicalWeight X a *
    (∑ z : Toss F G T use fields X a,PublicReachedCoinLaw.weight z *
      physicalEventMass bound (fun t : Fin (printedRaw (u*v)+1)→Classes u v =>
        (MainPrivatePostQuota.execute (post F G T use fields X a z) (printedCaps (u*v) (pages F))
          (tapes X a) (t 0) (fun i=>t i.succ)).isSome))
end PhysicalMarkedContinuation
