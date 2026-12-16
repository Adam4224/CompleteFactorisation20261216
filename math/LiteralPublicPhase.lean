module

public import LiteralPublicFlags
public import LiteralNumericReplay
public import LatePublicSparseTape
public import LateOpenedFieldColumns

@[expose] public section

/-! Astra 6.2. The numerical public continuation consumes the original
fair mark and scalar packet streams and builds its own table from the
reached rows and successful pivot words. -/
namespace LiteralPublicPhase
open NativeMixedLedger NativeObservedArchive NativeSparseReady
open PhysicalPublicContinuation PhysicalNativeGate
open MainPrivatePostQuota MainPrivateEpochProbability MainInternalChildLoop
open SparseSolverField SparseSequentialProducts SparseSequentialBits
open LatePublicSparseErasure LatePublicSparseTape
open scoped Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 8192

def run {N raw s k : ℕ} (F : Family N s) (w : PivotRows s) (mark : ℕ)
    (d e v u : SparseSequentialBits.Tape k) (rows : NativePhysicalPrepared.Returned raw) :
    Outcome N (PivotRows s×List (ℕ×ZMod 2)) :=
  let A : Archive raw s := ⟨rows,w⟩
  let xs := LiteralPublicFlags.flags F A
  match LiteralNumericReplay.raw (RetainedColumnCodes.code F.probeCount) xs (rows.length+w.length) mark d e v u with
  | none => MainInternalChildLoop.Outcome.failed
  | some payload => MainInternalChildLoop.Outcome.row (w,payload)

section Native
variable {u v raw s : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (idx : ℕ) (F : Family (u*v) s) (L : Hist u v raw) (w : PivotRows s)
variable (G : NativeMixedPrepared.Family.Guards F)
variable (T : NativeMixedPrepared.Family.ProbeBook F) (use : Usable F)
variable (h : LateCertifiedMatrix.Valid idx F L w)

include h in
theorem onFair (badEq : ∀j,F.bad j=NativeProbeParameters.bad (F.proposal j))
    (t : Coins idx F L w) :
    run F w ((KalaiExactCoin.binaryDecode _) t.1).val
      (coordinates t.2.1.1) (coordinates t.2.1.2) (coordinates t.2.2.1) (coordinates t.2.2.2)
      L.retained =
    match LatePublicSparseTape.compute idx F L w t with
    | none => MainInternalChildLoop.Outcome.failed
    | some payload => MainInternalChildLoop.Outcome.row (w,payload) := by
  have eq : LiteralPublicFlags.flags F (archive L w)=table F L w :=
    LiteralPublicFlags.flags_eq F (archive L w) badEq (observedValue L) h.rows
  unfold run LatePublicSparseTape.compute replay
  change (match LiteralNumericReplay.raw (RetainedColumnCodes.code F.probeCount)
    (LiteralPublicFlags.flags F (archive L w)) (rowCount L w) ((KalaiExactCoin.binaryDecode _) t.1).val
      (coordinates t.2.1.1) (coordinates t.2.1.2) (coordinates t.2.2.1) (coordinates t.2.2.2) with
    | none => MainInternalChildLoop.Outcome.failed
    | some payload => MainInternalChildLoop.Outcome.row (w,payload))=_
  rw [eq]
  let output : Option (List (ℕ × ZMod 2)) → Outcome (u*v) (PivotRows s × List (ℕ × ZMod 2)) :=
    fun result => match result with
    | none => .failed
    | some payload => .row (w,payload)
  exact congrArg output
    (LiteralNumericReplay.raw_eq (RetainedColumnCodes.code F.probeCount) (table F L w)
      (rowCount L w) ((KalaiExactCoin.binaryDecode _) t.1).val t.2.1.1 t.2.2.1 t.2.2.2 t.2.1.2)

theorem returned (badEq : ∀j,F.bad j=NativeProbeParameters.bad (F.proposal j))
    (coin : (LateCertifiedMatrix.native idx F G T use L w h).Tape)
    (out : Output F L)
    (ret : ((LateCertifiedMatrix.native idx F G T use L w h).run coin).output=some out) :
    let t := fairEquiv idx F L w G T use h coin
    run F w ((KalaiExactCoin.binaryDecode _) t.1).val
      (coordinates t.2.1.1) (coordinates t.2.1.2) (coordinates t.2.2.1) (coordinates t.2.2.2)
      L.retained = .row
        (w,selectedPayload (codedData F L w G h.pu h.au h.rows) out) := by
  intro t
  rw [onFair idx F L w h badEq t,
    compute_payload idx F L w G T use h coin,ret]
  rfl
end Native

theorem printed_bad {N s : ℕ} {n : FieldSlot s→ℕ}
    (p : (i : FieldSlot s)→NativeInitializedField.Proposal N (n i))
    (probes : (i : FieldSlot s)→Fin (LateOpenedFieldColumns.count (p i))→SignedCertificates.Probe (p i).f) :
    ∀j,(LateOpenedFieldColumns.family p probes).bad j =
      NativeProbeParameters.bad ((LateOpenedFieldColumns.family p probes).proposal j) := fun _=>rfl

end LiteralPublicPhase
set_option linter.hashCommand false in
#print axioms LiteralPublicPhase.returned
