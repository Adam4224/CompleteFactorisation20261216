module

public import LateMarkedMatrix
public import PhysicalNativeGate

@[expose] public section

/-! Astra 6.2. Price the native sparse action on a genuine stopped log and
its recorded pivot rows. The list may transport a field slot along an
equality of pool lengths; only its public field and rational key matter. -/
noncomputable section
namespace LateCertifiedMatrix
open NativeMixedLedger NativeMixedPrepared NativeObservedArchive NativeFixedLedger
open NativeSparseReady PhysicalPublicAction MainPrivatePostQuota MainPrivateEpochProbability
open MainPrivateObservedLedger KalaiAdaptiveTranscript
open MainInternalRequestLoop FifthSignedSourceWord
open LateAuxiliarySchedule (baseCut)
open PhysicalNativeGate (Usable Output)
open PhysicalPublicContinuation (Hist)
open scoped Classical
set_option maxRecDepth 25000
set_option maxHeartbeats 7600000
set_option synthInstance.maxSize 4096

variable {u v s raw : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (idx : ℕ) (F : Family (u*v) s) (G : NativeMixedPrepared.Family.Guards F)
    (T : NativeMixedPrepared.Family.ProbeBook F) (usable : Usable F)
    (L : Hist u v raw) (w : PivotRows s)

structure Valid : Prop where
  pu : (L.retained.map Prod.fst).Nodup
  au : (w.map (Prod.fst ∘ Prod.fst)).Nodup
  rows : EvalRows F L w
  seen : L.retainedIDs ⊆ L.visited
  filled : L.retained.length=2^Nat.clog 2 (8*LatePrivateColumnBudget.pages F idx)

def native (vld : Valid idx F L w) : Action (Reply (u*v) (Output F L)) where
  Tape := RetainedLogSolver.Coins (codedData F L w G vld.pu vld.au vld.rows).compact (LatePrivateColumnBudget.pages F idx)
  finite := inferInstance
  live := by
    letI (b : ℕ) : Nonempty (KalaiExactCoin.Word b) := Fintype.card_pos_iff.mp
      (by rw [KalaiExactCoin.word_card];exact Nat.pow_pos (by decide))
    infer_instance
  run t:=PhysicalCompletedSolve.reply (codedRun F L w G T vld.pu vld.au vld.rows vld.seen usable _ vld.filled t)

def action : Action (Reply (u*v) (Output F L)) :=
  gate (Valid idx F L w) (native idx F G T usable L w) Reply.failure

theorem marked (vld : Valid idx F L w) (nz : ∀j,F.bad j≠0)
    (tags : w.map (fun t=>t.1.1)=LateAuxiliaryPivotQueue.demanded idx (u*v) L)
    (h : ∀r : (PhysicalRationalRoom.archive L w).Row,LateMatrixAllowance.high F (baseCut idx (u*v))
        ((PhysicalRationalRoom.archive L w).record r) ((PhysicalRationalRoom.archive L w).origin r))
    (entries : ∀pe i W,(pe,i,W)∈w → pe.2=1 ∧ ∀q,baseCut idx (u*v)<q →
        (PrintedPublicMatrixLayout.exponentVector ((W.map (correction (NativeMixedLedger.slotID (some i)))).flatten) (.prime q):ZMod 2)=
          if q=pe.1 then 1 else 0) :
    (105/128:ℝ)≤mass (action idx F G T usable L w) ReplySuccess := by
  rw [action,PhysicalPublicAction.reached vld]
  let D:=codedData F L w G vld.pu vld.au vld.rows
  exact LateMarkedMatrix.marked L F (observedValue L) vld.pu vld.au D.compact idx rfl rfl rfl tags nz
    (fun r=>(vld.rows r).normAtoms) (fun r w hw a ha pe hp=>((vld.rows r).rough w hw a ha pe hp).1)
    h entries (codedReady F L w G T vld.pu vld.au vld.rows vld.seen usable) D.pattern vld.filled

end LateCertifiedMatrix
set_option linter.hashCommand false in
#print axioms LateCertifiedMatrix.marked
