module

public import LiteralFloorFirstReturn
public import LiteralFirstReturnUniform

@[expose] public section

/-! Astra 6.2. Transfer the original sparse-prefix success bound to the
actual Euclidean-rank pivot program. The public book permutation is
used only at the reached archive in this comparison. -/
namespace LiteralFloorReturnUniform
open LiteralLateEpochComparison LiteralLateFibre LiteralReachedArchive
open NativeMixedLedger NativeObservedArchive
open MainPrivateEpochProbability MainPrivatePostQuota
open PhysicalPublicContinuation PhysicalNativeGate MainPrivateStoppedDriver
open PrivateCanonicalProduct PrivateCompletedTape KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open PrivateWordProduct (Records)
open SparseSolverField PrivateVirtualUniform
open scoped Classical
set_option maxHeartbeats 6600000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 8192

private theorem same_at_reached {N raw k : ℕ} [NeZero N] {State : Type*}
    (draw : State→Option PairCode×State)
    (code : KalaiAdaptiveTranscript.Driver ℕ Records (Halt N) raw) (state : State)
    (a b : NativePhysicalPrepared.Returned raw→MainInternalChildLoop.Outcome N (Family N k×Payload k))
    (rows : NativePhysicalPrepared.Returned raw)
    (safe : ∀ obs kept scalars,
      (PrivateChronologicalLinear.execute (N:=N) draw code state).1=.returned obs kept .rows scalars →
        readSlots kept=some rows)
    (same : a rows=b rows) :
    LiteralArchiveLazy.drive draw code state a=LiteralArchiveLazy.drive draw code state b := by
  have e := congrArg Prod.fst (LiteralChronologicalBackend.remember_trace (N:=N) draw code state)
  unfold LiteralArchiveLazy.drive
  dsimp only
  rw [e]
  cases seen : (PrivateChronologicalLinear.execute (N:=N) draw code state).1 with
  | factor d tested => rfl
  | exhausted tested => rfl
  | returned obs kept result scalars =>
    cases result with
    | factor d => rfl
    | exhaustion reason => rfl
    | invalidNorm => rfl
    | rows =>
      dsimp only
      rw [safe obs kept scalars seen]
      dsimp only
      rw [same]

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m) (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (ends : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
variable [Fintype (RawFibre (canonical I) (canonical ∘ ends))]
variable [Nonempty (RawFibre (canonical I) (canonical ∘ ends))]

theorem original
    (L : Hist u v (LatePrivateCutoffs.raw k (u*v))) (seen : L=observed A.source b A.limits I ends)
    (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v))
    (work : (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))→LiteralLatePivotPhase.Work A rows)
    (got : L.result=.rows)
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (publicSuffix : List Bool) (privateSuffix : List PairCode) :
    ∃ E : Equiv.Perm (LateOpenedEpoch.Work A L), ∀ ws
      (_ret : LateOpenedEpoch.pivot A L (E (work L.retained))=.row ws)
      (_h : LateCertifiedMatrix.Valid k A.F L (A.pack ws)),
      (1:ℝ)/2 * PhysicalPublicAction.mass (LateCertifiedMatrix.action k A.F A.guards A.book A.usable L (A.pack ws)) ReplySuccess
      ≤ prob (fun tr : LiteralSparseFair.Raw (LiteralFirstReturnUniform.prefixLen A L (A.pack ws))×
        RawFibre (canonical I) (canonical ∘ ends) =>
        (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
          (privatePacket I ends tr.2 privateSuffix)
          (fun rows=>(LiteralFloorFirstReturn.phase A rows (work rows) (tr.1.val++publicSuffix)).1)).isSome) := by
  obtain ⟨E,law⟩ := LiteralFloorFirstReturn.addressed A L arg
  refine ⟨E,?_⟩
  intro ws ret h
  let sem := Function.update (β:=LiteralLatePivotPhase.Work A) work L.retained (E (work L.retained))
  have eq : sem L.retained=E (work L.retained) := Function.update_self _ _ _
  have forwarded : LateOpenedEpoch.pivot A L (sem L.retained)=.row ws := eq.symm ▸ ret
  have before := LiteralFirstReturnUniform.original A b I ends L seen sem got forwarded h odd cop publicSuffix privateSuffix
  apply le_trans before
  apply prob_mono
  intro tr win
  let packet := privatePacket I ends tr.2 privateSuffix
  let D := physical A.source b A.limits I
  let left := fun rows=>(LiteralLateFirstReturn.phase A rows (sem rows) (tr.1.val++publicSuffix)).1
  let right := fun rows=>(LiteralFloorFirstReturn.phase A rows (work rows) (tr.1.val++publicSuffix)).1
  have tie : left L.retained=right L.retained := by
    dsimp only [left,right]
    rw [eq]
    exact congrArg Prod.fst (law (work L.retained) (tr.1.val++publicSuffix)).symm
  have decoded obs kept scalars
      (came : (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read D packet).1=.returned obs kept .rows scalars) :
      readSlots kept=some L.retained := by
    have trace := LiteralReachedArchive.actual_log A.source b A.limits I ends tr.2 privateSuffix
    dsimp only at trace
    rw [show (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read
      (physical A.source b A.limits I) (privatePacket I ends tr.2 privateSuffix)).1=_ from came] at trace
    rw [seen]
    exact trace.1
  have ordered := same_at_reached PrivateCompletedTape.read D packet left right L.retained decoded tie
  change (LiteralArchiveLazy.drive PrivateCompletedTape.read D packet left).isSome at win
  change (LiteralArchiveLazy.drive PrivateCompletedTape.read D packet right).isSome
  rw [←ordered]
  exact win

end LiteralFloorReturnUniform
set_option linter.hashCommand false in
#print axioms LiteralFloorReturnUniform.original
