module

public import NativeActualMixedArchive
public import PhysicalArchiveHigh
public import RetainedLogSolver

@[expose] public section

/-! Astra 6.2. On a genuine completed private log and returned auxiliary
words the public row identities, prime bounds, high-column cancellations
and index guards hold together, for the very same execution. -/
noncomputable section
namespace PhysicalMixedLog
open Filter FifthWindowCase FifthIncoming FifthIncomingPublic FifthIncomingNormalization
open NativeMixedLedger NativeMixedPrepared NativeObservedArchive NativeActualMixedArchive
open PhysicalPivotPool MainPrivateStoppedDriver MainPrivateScreenScan
open KalaiAdaptiveTranscript KalaiCompositeRow KalaiCompositeHalving
open MainPrivateObservedLedger MainPrivateEpochSuccess PrivateAddressedSlots
open NativePhysicalPrepared (proposal)
open scoped Classical Topology
set_option maxHeartbeats 7500000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096

attribute [local irreducible] recorded PrivateAddressedSlots.tapes

private theorem pivot_nodup {N raw k : ℕ} {Obs Res : Type*}
    (D : Fin k→FieldData) (fs : List (Fin k)) (L : Log Obs PrivateWordProduct.Records Res raw)
    (bits : Book D N L) (ws : PivotRows k) (ret : PhysicalPivotPool.execute D N fs L bits=.row ws) :
    (ws.map (Prod.fst ∘ Prod.fst)).Nodup := by
  exact (RetainedPivotExecution.requested (N:=N) (LocalTape D N) (trial D N) fs L bits (out:=ws) ret).2

attribute [local irreducible] PrivateFactorSearchLoop.Coins RetainedPivotExecution.tasks

theorem original :
  ∀ᶠ N : ℕ in atTop,∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] (_eq : u*v=N),
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(X : Context (u*v)) (_admitted : PhysicalRetainedLedger.admissible X)
      (hQ : X.Q∈fieldPrimes (M (u*v))) (hr : X.r∈offsets (M (u*v)))
      (raw : ℕ) (caps : Caps) (pre : ArrayBook X raw) (shared : Classes u v) (ends : Fin raw→Classes u v),
    let L:=recorded raw caps (tapes X pre) shared ends
    ∀(m k : ℕ) (aux : Fin k→AuxDraw (u*v) m) (count : FieldSlot k→ℕ)
      (probes : (j : FieldSlot k)→Fin (count j)→SignedCertificates.Probe (combinedProposal (proposal X hQ hr) aux j).f),
    let F:=combined (proposal X hQ hr) X.bad aux count probes
    let D : Fin k→FieldData:=fun f=>(aux f).data
    ∀(_G : NativeMixedPrepared.Family.Guards F) (fields : List (Fin k))
      (bits : Book D (u*v) L) (ws : PivotRows k),
      PhysicalPivotPool.execute (Obs:=NormRep u v) (n:=raw) (R:=Halt (u*v)) D (u*v) fields L bits=.row ws →
      (L.retained.map Prod.fst).Nodup ∧ L.retainedIDs ⊆ L.visited ∧
      (ws.map (Prod.fst ∘ Prod.fst)).Nodup ∧ EvalRows F L ws ∧
      (∀r∈L.retained,∀w∈r.2,PrivatePhysicalColumns.coveredRational (u*v) w.2) ∧
      (∀r∈L.retained,PhysicalArchiveHigh.high F r.2 none) := by
  filter_upwards [PhysicalRetainedLedger.all_returns,NativeActualMixedArchive.actual_rows] with N ret arith
  intro u v hu hv eq rough X admitted hQ hr raw caps pre shared ends L m k aux count probes F D G fields bits ws done
  have main := (ret u v eq rough X admitted raw caps pre shared ends).1
  have «public» := recorded_ids raw caps (tapes X pre) shared ends
  have piv := pivot_nodup (N:=u*v) (Obs:=NormRep u v) (Res:=Halt (u*v)) (raw:=raw) D fields L bits ws done
  refine ⟨«public».1,«public».2,piv,
    arith u v eq rough X admitted hQ hr raw caps pre shared ends m k aux count probes G fields bits ws done,?_,?_⟩
  · intro r hr
    obtain ⟨_,_,sound⟩:= main r.1 r.2 hr
    exact sound.rational
  · intro r hr
    obtain ⟨_,_,sound⟩:= main r.1 r.2 hr
    exact sound.high
end PhysicalMixedLog
