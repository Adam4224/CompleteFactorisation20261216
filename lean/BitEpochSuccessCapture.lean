module

public import ReachedFibreFinish
public import ReachedNativePublicReader
public import ReachedPublicNumericWidth

@[expose] public section

/-! Astra 6.2. Expand the numerical public reader at the one archive
actually returned by the private capture. The private scalars stay in
the payoff while the reached pivot chooses the length of its sparse word. -/
noncomputable section
namespace BitEpochSuccessCapture
open FairStoppedSuffix FairStoppedSuffix.Reader AdaptiveClassDraw
open MainPrivateScreenScan MainPrivateStoppedDriver
open LiteralLateEpochComparison LiteralLateFibre LiteralReachedArchive
open PhysicalPublicContinuation PrivateCanonicalProduct PrivateCompletedTape
open PrivateChronological PrivateChronologicalLinear
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open ReachedProductMeanDraft ReachedPublicAverage ReachedPivotPermutation
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 8000
set_option autoImplicit false

section Finish
variable {N raw s : ℕ} [NeZero N]
  (rows : NativePhysicalPrepared.Returned raw) (shared : ℕ)
  (what : ReachedPublicCursor.Private N)

abbrev AtRows : Prop := ∀ obs kept scalars,what=.returned obs kept .rows scalars →
  LiteralReachedArchive.readSlots kept=some rows

theorem finish_at (atRows : AtRows rows what)
    (a b : NativePhysicalPrepared.Returned raw→Reader (ReachedPublicCursor.Public N s))
    (same : a rows=b rows) : ReachedPrivatePlan.finish a shared what=ReachedPrivatePlan.finish b shared what := by
  cases what with
  | factor | exhausted => rfl
  | returned obs kept result scalars =>
    cases result with
    | factor | exhaustion | invalidNorm => rfl
    | rows => simp only [ReachedPrivatePlan.finish,atRows obs kept scalars rfl,same]

theorem finish_mean_at (atRows : AtRows rows what)
    (afterRows : NativePhysicalPrepared.Returned raw→Reader (ReachedPublicCursor.Public N s)) :
    (ReachedPrivatePlan.finish afterRows shared what).mean score=
      (afterRows rows).mean (fun z=>(ReachedPrivatePlan.finish (raw:=raw) (fun _=>.done z) shared what).mean score) := by
  cases what with
  | factor | exhausted => exact (mean_const _ _).symm
  | returned obs kept result scalars =>
    cases result with
    | factor | exhaustion | invalidNorm => exact (mean_const _ _).symm
    | rows => simp only [ReachedPrivatePlan.finish,atRows obs kept scalars rfl,mean_bind,Reader.bind,Reader.mean]

end Finish

section Captured
open LateAddressedSlots (Source ArrayBook)

def capturePacket {u v raw schedule : ℕ} [Fact (2<u)] [Fact (2<v)]
    (X : Source (u*v)) (book : ArrayBook schedule X raw)
    (caps : Caps) (packet : List PairCode) : ℕ×(ReachedPublicCursor.Private (u*v)×List PairCode) :=
  LiteralFusedFinish.capture (N:=u*v) (raw:=raw) PrivateCompletedTape.read
    (LateNumericPrivateDriver.attemptNat (u:=u) (v:=v) X book caps) caps packet

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
  (A : LateOpenedEpoch.Tuple k (u*v) n m) (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (ends : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
  (r : RawFibre (canonical I) (canonical ∘ ends))

def keep (suffix : List PairCode) : ℕ×(ReachedPublicCursor.Private (u*v)×List PairCode) :=
  capturePacket (u:=u) (v:=v) (raw:=LatePrivateCutoffs.raw k (u*v)) (schedule:=k)
    A.source b A.limits (privatePacket I ends r suffix)

theorem trace (suffix : List PairCode) :
    (keep A b I ends r suffix).2=
      PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read
        (physical A.source b A.limits I) (privatePacket I ends r suffix) := by
  unfold keep capturePacket
  have h := (LiteralFusedFinish.capture_trace (raw:=LatePrivateCutoffs.raw k (u*v)) PrivateCompletedTape.read
    (LateNumericPrivateDriver.attemptNat (u:=u) (v:=v) A.source b A.limits) A.limits (privatePacket I ends r suffix)).trans
    (PrivateSinglePass.agrees (u:=u) (v:=v) A.source b A.limits PrivateCompletedTape.read (privatePacket I ends r suffix)
      (PairCode.ofAccepted (canonPair I)) rfl)
  change _=PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read
    (LateNumericPrivateDriver.numeric (u:=u) (v:=v) A.source b A.limits (canonical I).norm) (privatePacket I ends r suffix)
  rw [←canonPair_norm I]
  exact h

theorem captured_log (suffix : List PairCode) :
    let L := observed A.source b A.limits I ends
    match (keep A b I ends r suffix).2.1 with
    | .factor d _ => proper (u*v) d
    | .exhausted _ => False
    | .returned _ kept result _ => readSlots kept=some L.retained ∧ result=L.result := by
  dsimp only
  rw [trace A b I ends r suffix]
  exact LiteralReachedArchive.actual_log A.source b A.limits I ends r suffix

theorem archive_at (suffix : List PairCode) :
    AtRows (observed A.source b A.limits I ends).retained (keep A b I ends r suffix).2.1 := by
  intro obs kept scalars hit
  have log := captured_log A b I ends r suffix
  dsimp only at log
  rw [hit] at log
  exact log.1

variable (L : Hist u v (LatePrivateCutoffs.raw k (u*v)))

def floorReply (base : WorkMap A) (w : LateOpenedEpoch.Work A L) (bits : List Bool)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v))) :
    ReachedPublicCursor.Public (u*v) (u*v).size :=
  (LiteralFloorFirstReturn.phase A rows
    (Function.update (β:=LiteralLatePivotPhase.Work A) base L.retained w rows) bits).1

theorem reply_reached (base : WorkMap A) (w : LateOpenedEpoch.Work A L) (bits : List Bool) :
    floorReply A L base w bits L.retained=(LiteralFloorFirstReturn.phase A L.retained w bits).1 := by
  unfold floorReply
  erw [Function.update_self]

private theorem prefix_avg_congr {a b : ℕ} (eq : a=b) (f g : List Bool→ℝ)
    (same : ∀s : LiteralSparseFair.Raw b,f s.val=g s.val) :
    avg (fun s : LiteralSparseFair.Raw a=>f s.val)=avg (fun s : LiteralSparseFair.Raw b=>g s.val) := by
  cases eq
  exact congrArg avg (funext same)

theorem replay (base : WorkMap A) (seen : L=observed A.source b A.limits I ends)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (suffix : List PairCode) :
    let c := keep A b I ends r suffix
    (ReachedPrivatePlan.finish (ReachedNativePublicReader.run A rh grh) c.1 c.2.1).mean score=
      avg (fun w : LateOpenedEpoch.Work A L=>
        avg (fun s : LiteralSparseFair.Raw (ReachedPublicNumericWidth.quota A L (floorPivot A L.retained w)) =>
          score (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
            (privatePacket I ends r suffix) (floorReply A L base w s.val)).isSome)) := by
  dsimp only
  let c := keep A b I ends r suffix
  change (ReachedPrivatePlan.finish (ReachedNativePublicReader.run A rh grh) c.1 c.2.1).mean score=_
  have atRows := archive_at A b I ends r suffix
  rw [←seen] at atRows
  rw [finish_mean_at L.retained c.1 c.2.1 atRows,ReachedNativePublicReader.original]
  apply congrArg avg
  funext w
  have quotaEq : ReachedNativePublicReader.quota A.F A.pack L.retained (Nat.clog 2 (8*A.pages))
      (floorPivot A L.retained w)=ReachedPublicNumericWidth.quota A L (floorPivot A L.retained w) := by
    cases floorPivot A L.retained w <;> rfl
  apply prefix_avg_congr quotaEq
    (fun bits=>(ReachedPrivatePlan.finish (raw:=LatePrivateCutoffs.raw k (u*v))
      (fun _=>.done (LiteralFloorFirstReturn.phase A L.retained w bits).1) c.1 c.2.1).mean score)
    (fun bits=>score (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
      (privatePacket I ends r suffix) (floorReply A L base w bits)).isSome)
  intro s
  have fixed := finish_at L.retained c.1 c.2.1 atRows
    (fun _=>.done (LiteralFloorFirstReturn.phase A L.retained w s.val).1)
    (fun rows=>.done (floorReply A L base w s.val rows))
    (congrArg Reader.done (reply_reached A L base w s.val).symm)
  rw [fixed]
  simpa only [c,keep,capturePacket] using
    ReachedFibreFinish.original A.source b A.limits I ends r suffix (floorReply A L base w s.val)

end Captured
end BitEpochSuccessCapture

set_option linter.hashCommand false in
#print axioms BitEpochSuccessCapture.captured_log
set_option linter.hashCommand false in
#print axioms BitEpochSuccessCapture.replay
set_option linter.hashCommand false in
#print axioms BitEpochSuccessCapture.finish_mean_at
