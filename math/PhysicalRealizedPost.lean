module

public import PhysicalMixedLog
public import PhysicalPoolLogAbort
public import PhysicalMarkedContinuation

@[expose] public section

/-! Astra 6.2. Every genuine five-screen log reaching quota has a
concrete public continuation. A completed pivot queue runs the sparse
coded solver. A proper factor from an earlier field search is absorbing. -/
noncomputable section
namespace PhysicalRealizedPost
open Finset Filter Real IntegerInputScales PhysicalNativeSetup PhysicalColumnAllowance
open NativeMixedLedger NativeObservedArchive NativeActualMixedArchive
open PhysicalMarkedContinuation MainPrivateStoppedDriver MainPrivateScreenScan
open MainPrivatePostQuota MainPrivateJointSign MainPrivateEpochProbability
open MainPrivateObservedLedger PrivateAddressedSlots
open KalaiAdaptiveTranscript KalaiCompositeRow KalaiCompositeHalving KalaiCompositeAmbient
set_option autoImplicit false
open scoped Classical BigOperators Topology
set_option maxRecDepth 24000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 8000000
attribute [local irreducible] recorded MainPrivateStoppedDriver.printedRaw PrivateFactorSearchLoop.Coins
attribute [local irreducible] RetainedPivotExecution.tasks PhysicalNativeGate.action

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) :
  ∀ᶠ N : ℕ in atTop,∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)] (_eq : u*v=N),
    MainPrivateGenusLimit.Rough N →
    ∀(X : Context (u*v)) (xm : PhysicalRetainedLedger.admissible X)
      (P : Pool (u*v)) (p : Probes P X xm) (C : Checked P X xm p), P.covers →
    let F:=family P X xm p
    ∀(pre : ArrayBook X (printedRaw (u*v))) (shared : Classes u v) (ends : Fin (printedRaw (u*v))→Classes u v),
    let L:=recorded _ (printedCaps (u*v) (pages F)) (tapes X pre) shared (endpointClasses shared ends)
    L.result=.rows →
      (1-exp (-H N))*(105/128:ℝ)≤∑z : Toss F C.guard C.book C.usable P.fields X pre,
        if ReplySuccess (post F C.guard C.book C.usable P.fields X pre z L)
        then PublicReachedCoinLaw.weight z else 0 := by
  filter_upwards [PhysicalMixedLog.original,PhysicalPoolLogAbort.original rh grh lpp] with N logs searches
  intro u v hu hv nz eq rough X xm P p C cover F pre shared ends L rows
  have lost := searches u v eq rough X xm P p cover _ (printedCaps (u*v) (pages F)) pre shared (endpointClasses shared ends)
  apply PhysicalMarkedContinuation.local_probability F C.guard C.book C.usable P.fields X pre shared ends L rfl
    (exp (-H N)) lost
  intro bits w done
  obtain ⟨pu,seen,au,good,rat,high⟩:=logs u v eq rough X xm xm.1 xm.2.1 _
    (printedCaps (u*v) (pages F)) pre shared (endpointClasses shared ends)
    P.m P.k P.aux p.count p.draws C.guard P.fields bits w done
  have valid : PhysicalNativeGate.Valid F L w :=
    ⟨pu,au,good,seen,RetainedLogSolver.reached_length (pages F) (tapes X pre) shared (endpointClasses shared ends) rows⟩
  exact PhysicalNativeGate.native_rate F C.guard C.book C.usable L w valid C.nonzeroBad P.fields bits done
    (fun j _=>leading P X xm p j) rat high
end PhysicalRealizedPost
