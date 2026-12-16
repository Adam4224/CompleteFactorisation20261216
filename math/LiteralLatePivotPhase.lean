module

public import LiteralArchiveLazy
public import LateOpenedEpoch
public import LateOpenedFieldColumns

@[expose] public section

/-! Astra 6.2. Bind the public continuation to the actual ordered late
auxiliary pivot loop, its verified word list and the attained physical
probe table. The sparse phase is invoked only on an actual pivot return. -/
namespace LiteralLatePivotPhase
open LiteralReachedArchive
open NativeMixedLedger NativeObservedArchive NativeSparseReady
open PhysicalPublicContinuation PhysicalNativeGate MainInternalChildLoop
open KalaiAdaptiveTranscript PrivateWordProduct
open SparseSolverField SparseSequentialProducts
open scoped Classical
set_option maxHeartbeats 12500000
set_option maxRecDepth 30000
set_option synthInstance.maxSize 8192

structure Packet (j : ℕ) where
  mark : ℕ
  left : SparseSequentialBits.Tape j
  right : SparseSequentialBits.Tape j
  vector : SparseSequentialBits.Tape j
  test : SparseSequentialBits.Tape j

def afterPivot {N raw s : ℕ} {W : Type*}
    (F : Family N s) (pack : W→PivotRows s) (rows : NativePhysicalPrepared.Returned raw)
    (bits : (w : PivotRows s)→Packet (width (rows.length+w.length)))
    (returning : MainInternalChildLoop.Outcome N W) :
    MainInternalChildLoop.Outcome N (Family N s×Payload s) :=
  match returning with
  | .factor d h => .factor d h
  | .failed => .failed
  | .row w =>
    let p := pack w
    let z := bits p
    match LiteralPublicPhase.run F p z.mark z.left z.right z.vector z.test rows with
    | .factor d h => .factor d h
    | .failed => .failed
    | .row x => .row (F,x)

abbrev snapshot {raw : ℕ} (rows : NativePhysicalPrepared.Returned raw) :
    Log Unit Records Unit raw := ⟨[],rows,()⟩

section Actual
variable {k u v n m raw : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m)

abbrev Work (rows : NativePhysicalPrepared.Returned raw) :=
  LateAuxiliaryRoutedPivot.Book (j:=k) (N:=u*v) (LateUniformOpenedProbes.auxiliaryDraws A.aux).get
    (snapshot rows)

noncomputable def pivot (rows : NativePhysicalPrepared.Returned raw) (t : Work A rows) :=
  LateAuxiliaryRoutedPool.execute (j:=k) (N:=u*v) A.auxSeed.base.form
    (LateUniformOpenedProbes.auxiliaryDraws A.aux) (LateOpenedAuxiliaryRows.bad A.aux A.auxSeed)
    (snapshot rows) t

noncomputable def native (rows : NativePhysicalPrepared.Returned raw) (t : Work A rows)
    (bits : (w : PivotRows (u*v).size)→Packet (width (rows.length+w.length))) :
    MainInternalChildLoop.Outcome (u*v) (Family (u*v) (u*v).size×Payload (u*v).size) :=
  afterPivot A.F A.pack rows bits (pivot A rows t)

theorem pivot_exact (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (t : LateOpenedEpoch.Work A L) :
    pivot A L.retained t=LateOpenedEpoch.pivot A L t := rfl

theorem factor (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (t : LateOpenedEpoch.Work A L)
    (bits : (w : PivotRows (u*v).size)→Packet (width (L.retained.length+w.length)))
    {d} (good : KalaiCompositeHalving.proper (u*v) d)
    (r : LateOpenedEpoch.pivot A L t=.factor d good) :
    native A L.retained t bits=.factor d good := by
  unfold native afterPivot
  rw [pivot_exact,r]

theorem failed (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (t : LateOpenedEpoch.Work A L)
    (bits : (w : PivotRows (u*v).size)→Packet (width (L.retained.length+w.length)))
    (r : LateOpenedEpoch.pivot A L t=.failed) :
    native A L.retained t bits=.failed := by
  unfold native afterPivot
  rw [pivot_exact,r]

theorem returns (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (t : LateOpenedEpoch.Work A L)
    (bits : (w : PivotRows (u*v).size)→Packet (width (L.retained.length+w.length)))
    {ws} (r : LateOpenedEpoch.pivot A L t=.row ws)
    (out : Output A.F L) (h : LateCertifiedMatrix.Valid k A.F L (A.pack ws))
    (coin : (LateCertifiedMatrix.native k A.F A.guards A.book A.usable L (A.pack ws) h).Tape)
    (returned : ((LateCertifiedMatrix.native k A.F A.guards A.book A.usable L (A.pack ws) h).run coin).output=some out)
    (reads : let bit := LatePublicSparseTape.fairEquiv k A.F L (A.pack ws) A.guards A.book A.usable h coin
      bits (A.pack ws)=⟨((KalaiExactCoin.binaryDecode _) bit.1).val,
        coordinates bit.2.1.1,coordinates bit.2.1.2,coordinates bit.2.2.1,coordinates bit.2.2.2⟩) :
    native A L.retained t bits=.row (A.F,A.pack ws,
      LatePublicSparseErasure.selectedPayload (codedData A.F L (A.pack ws) A.guards h.pu h.au h.rows) out) := by
  unfold native afterPivot
  rw [pivot_exact,r]
  dsimp only at reads ⊢
  rw [reads]
  have bad : ∀j,A.F.bad j=NativeProbeParameters.bad (A.F.proposal j) := fun _=>rfl
  have good := LiteralPublicPhase.returned k A.F L (A.pack ws) A.guards A.book A.usable h bad coin out returned
  dsimp only at good
  dsimp only
  erw [good]

end Actual
end LiteralLatePivotPhase
set_option linter.hashCommand false in
#print axioms LiteralLatePivotPhase.returns
