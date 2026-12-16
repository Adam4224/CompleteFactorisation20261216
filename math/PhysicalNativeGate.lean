module

public import NativeSparseReady
public import PhysicalCompletedSolve
public import PhysicalPublicAction

@[expose] public section

/-! Astra 6.2. The marked action on the exact public log and returned
pivot words. The guards on usable probes are fixed properties of the
initialized fields. On reached inputs the action is the native sparse
solver with its own fair bit word. -/
noncomputable section
namespace PhysicalNativeGate
open Finset NativeFixedLedger NativeMixedLedger NativeMixedPrepared NativeObservedArchive
open PhysicalPublicAction PhysicalColumnAllowance PhysicalCompletedSolve
open MainPrivatePostQuota MainPrivateObservedLedger MainPrivateEpochProbability
open KalaiAdaptiveTranscript PrivateWordProduct PhysicalPivotPool
open scoped Classical BigOperators
set_option maxHeartbeats 6700000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 4096

variable {u v k raw : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (F : Family (u*v) k) (G : NativeMixedPrepared.Family.Guards F)
    (T : NativeMixedPrepared.Family.ProbeBook F)
abbrev Usable := ∀ j, SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f (F.proposal j).A
    (NativePhysicalPrepared.keep (F.bad j)) (F.probes j)
variable (usable : Usable F) (L : PhysicalPublicContinuation.Hist u v raw) (w : PivotRows k)
abbrev Output := ObservedOutput (FieldIndex:=FieldSlot k) (Aux:=ℕ) (B:=FifthSignedSourceWord.RationalKey)
    (K:=F.K) (Atom:=fun _=>AtomKey raw) (Probe:=F.Probe) L

structure Valid : Prop where
  pu : (L.retained.map Prod.fst).Nodup
  au : (w.map (Prod.fst ∘ Prod.fst)).Nodup
  rows : EvalRows F L w
  seen : L.retainedIDs ⊆ L.visited
  lengthEq : L.retained.length=2^Nat.clog 2 (8*pages F)

def runValid (h : Valid F L w) : Action (Reply (u*v) (Output F L)) where
  Tape := RetainedLogSolver.Coins (NativeSparseReady.codedData F L w G h.pu h.au h.rows).compact (pages F)
  finite := inferInstance
  live := by
    letI (b : ℕ) : Nonempty (KalaiExactCoin.Word b) := Fintype.card_pos_iff.mp (by rw [KalaiExactCoin.word_card];exact Nat.pow_pos (by decide))
    infer_instance
  run t := reply (NativeSparseReady.codedRun F L w G T h.pu h.au h.rows h.seen usable (pages F) h.lengthEq t)

def action : Action (Reply (u*v) (Output F L)) :=
  gate (Valid F L w) (runValid F G T usable L w) Reply.failure

theorem native_rate (h : Valid F L w) (badNZ : ∀j,F.bad j≠0)
    (fields : List (Fin k)) (bits : Book (PhysicalArchiveHigh.data F) (u*v) L)
    (returned : execute (PhysicalArchiveHigh.data F) (u*v) fields L bits=.row w)
    (lead : ∀j∈fields,(PhysicalArchiveHigh.data F j).form (Fin.last (PhysicalArchiveHigh.data F j).degree)∣
      (PhysicalArchiveHigh.data F j).bad)
    (privateRat : ∀r∈L.retained,∀e∈r.2,PrivatePhysicalColumns.coveredRational (u*v) e.2)
    (privateHigh : ∀r∈L.retained,PhysicalArchiveHigh.high F r.2 none) :
    (105/128:ℝ)≤ mass (action F G T usable L w) ReplySuccess := by
  rw [action,PhysicalPublicAction.reached h]
  let I := (NativeSparseReady.codedData F L w G h.pu h.au h.rows).compact
  have queue := (RetainedPivotExecution.requested (N:=u*v)
    (PhysicalPivotPool.LocalTape (PhysicalArchiveHigh.data F) (u*v))
    (PhysicalPivotPool.trial (PhysicalArchiveHigh.data F) (u*v)) fields L bits returned).1
  exact PhysicalCompletedSolve.marked L F (observedValue L) h.pu h.au I rfl rfl queue G T
    h.rows badNZ fields bits returned lead privateRat privateHigh
    (NativeSparseReady.codedReady F L w G T h.pu h.au h.rows h.seen usable)
    (NativeSparseReady.codedData F L w G h.pu h.au h.rows).pattern h.lengthEq
end PhysicalNativeGate
