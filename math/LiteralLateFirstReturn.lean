module

public import LiteralNativeFirstReturn
public import LiteralSparsePacket

@[expose] public section

/-! Astra 6.2. The actual retained auxiliary queue is evaluated before
the original sparse bit stream is read. Its own proper factors are
absorbing. A successful fair marked packet binds the genuine selected
dependency to the physical private first-return comparison. -/
namespace LiteralLateFirstReturn
open LiteralNativeFirstReturn LiteralLatePivotPhase LiteralReachedArchive
open LiteralLateEpochComparison LiteralLateFibre NativeObservedArchive NativeMixedLedger NativeSparseReady
open PhysicalPublicContinuation PhysicalNativeGate MainPrivateStoppedDriver MainInternalChildLoop
open PrivateCanonicalProduct PrivateCompletedTape KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open scoped Classical
set_option maxHeartbeats 7500000
set_option maxRecDepth 28500
set_option synthInstance.maxSize 8192

def afterPivot {N raw m : ℕ} {W : Type*}
    (F : Family N m) (pack : W→PivotRows m)
    (rows : NativePhysicalPrepared.Returned raw) (j : ℕ) (bits : List Bool)
    (pivots : MainInternalChildLoop.Outcome N W) :
    MainInternalChildLoop.Outcome N (Family N m×Payload m)×List Bool :=
  match pivots with
  | .failed => (.failed,bits)
  | .factor d hd => (.factor d hd,bits)
  | .row w =>
    match LiteralSparsePacket.run F (pack w) rows j bits with
    | (.failed,tail) => (.failed,tail)
    | (.factor d hd,tail) => (.factor d hd,tail)
    | (.row x,tail) => (.row (F,x),tail)

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m)

noncomputable def phase
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))
    (work : LiteralLatePivotPhase.Work A rows) (bits : List Bool) :=
  afterPivot A.F A.pack rows (Nat.clog 2 (8*A.pages)) bits (LiteralLatePivotPhase.pivot A rows work)

theorem early_auxiliary
    (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (work : LateOpenedEpoch.Work A L) (bits : List Bool)
    {d} (good : proper (u*v) d) (ret : LateOpenedEpoch.pivot A L work=.factor d good) :
    phase A L.retained work bits=(.factor d good,bits) := by
  unfold phase afterPivot
  rw [LiteralLatePivotPhase.pivot_exact,ret]

theorem packed_return
    (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (work : LateOpenedEpoch.Work A L)
    {ws} (ret : LateOpenedEpoch.pivot A L work=.row ws)
    (h : LateCertifiedMatrix.Valid k A.F L (A.pack ws))
    (coin : (LateCertifiedMatrix.native k A.F A.guards A.book A.usable L (A.pack ws) h).Tape)
    (out : Output A.F L)
    (yes : ((LateCertifiedMatrix.native k A.F A.guards A.book A.usable L (A.pack ws) h).run coin).output=some out)
    (tail : List Bool) :
    let packet := LatePublicSparseTape.fairEquiv k A.F L (A.pack ws) A.guards A.book A.usable h coin
    let rs := LatePublicSparseErasure.selectedPayload (codedData A.F L (A.pack ws) A.guards h.pu h.au h.rows) out
    phase A L.retained work (LiteralSparsePacket.write packet++tail)=(.row (A.F,A.pack ws,rs),tail) := by
  intro packet rs
  unfold phase afterPivot
  rw [LiteralLatePivotPhase.pivot_exact,ret]
  dsimp only
  have bad : ∀j,A.F.bad j=NativeProbeParameters.bad (A.F.proposal j) := fun _=>rfl
  have returned := LiteralSparsePacket.onFair k A.F L (A.pack ws) A.guards A.book A.usable h bad coin out yes tail
  dsimp only at returned
  rw [show LiteralSparsePacket.run A.F (A.pack ws) L.retained (Nat.clog 2 (8*A.pages))
    (LiteralSparsePacket.write packet++tail)=(.row (A.pack ws,rs),tail) from returned]

section Reached
variable (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (ends : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)

theorem half_at
    (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (e : L=observed A.source b A.limits I ends)
    (work : (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))→LiteralLatePivotPhase.Work A rows)
    (bits : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v))→List Bool)
    (got : L.result=.rows)
    {ws} (ret : LateOpenedEpoch.pivot A L (work L.retained)=.row ws)
    (h : LateCertifiedMatrix.Valid k A.F L (A.pack ws))
    (coin : (LateCertifiedMatrix.native k A.F A.guards A.book A.usable L (A.pack ws) h).Tape)
    (out : Output A.F L)
    (yes : ((LateCertifiedMatrix.native k A.F A.guards A.book A.usable L (A.pack ws) h).run coin).output=some out)
    (bs : List Bool)
    (placed : bits L.retained = LiteralSparsePacket.write
      (LatePublicSparseTape.fairEquiv k A.F L (A.pack ws) A.guards A.book A.usable h coin)++bs)
    (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    [Fintype (RawFibre (canonical I) (canonical ∘ ends))] [Nonempty (RawFibre (canonical I) (canonical ∘ ends))]
    (suffix : List PairCode) :
    (1:ℝ)/2≤PrivateVirtualUniform.prob (fun r : RawFibre (canonical I) (canonical ∘ ends) =>
      (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
        (privatePacket I ends r suffix) (fun rows=>(phase A rows (work rows) (bits rows)).1)).isSome) := by
  have reply := packed_return A L (work L.retained) ret h coin out yes bs
  dsimp only at reply
  rw [←placed] at reply
  have once := congrArg Prod.fst reply
  subst L
  exact LiteralNativeFirstReturn.half A.source b A.limits I ends k A.F (A.pack ws) A.guards A.book
    A.usable h coin out yes (fun rows=>(phase A rows (work rows) (bits rows)).1) got once odd cop suffix

theorem on_binary
    {State : Type*} (draw : State→Option PairCode×State) (state : State)
    (work : (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))→LiteralLatePivotPhase.Work A rows)
    (bits : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v))→List Bool)
    (r : RawFibre (canonical I) (canonical ∘ ends))
    (first : (draw state).1=some (PairCode.ofAccepted (PrivateChronological.canonPair I)))
    (all : ∀i : Fin (LatePrivateCutoffs.raw k (u*v)),
      PrivateChronologicalLinear.tapeAt draw i.val (draw state).2=
        some (PairCode.ofAccepted (PrivateChronological.canonPair (r i).val)))
    (tail : List PairCode) :
    let after := fun rows=>(phase A rows (work rows) (bits rows)).1
    (LiteralFusedFinish.run draw (LateNumericPrivateDriver.attemptNat A.source b A.limits) A.limits state after).1 =
      LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
        (privatePacket I ends r tail) after := by
  intro after
  exact LiteralFusedPacket.same A.source b A.limits I ends draw state r first all tail after


end Reached
end LiteralLateFirstReturn
set_option linter.hashCommand false in
#print axioms LiteralLateFirstReturn.half_at
