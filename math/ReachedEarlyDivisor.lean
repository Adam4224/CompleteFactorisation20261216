module

public import ReachedPivotPermutation
public import ReachedPublicCursor

@[expose] public section

/-! Astra 6.2. A divisor from a public screen or from the pivot
continuation is absorbing on every compatible private-sign fibre. -/
namespace ReachedEarlyDivisor
open LiteralLateEpochComparison LiteralLateFibre LiteralReachedArchive
open PhysicalPublicContinuation MainPrivateStoppedDriver
open PrivateCanonicalProduct PrivateCompletedTape KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m) (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (ends : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)

theorem original {pubSlots : ℕ} (L : Hist u v (LatePrivateCutoffs.raw k (u*v)))
    (seen : L=observed A.source b A.limits I ends)
    (afterRows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)) →
      ReachedPublicCursor.Public (u*v) pubSlots)
    (hit : (∃ d, L.result=.factor d) ∨
      (L.result=.rows ∧ ∃ d h, afterRows L.retained=.factor d h))
    (r : RawFibre (canonical I) (canonical ∘ ends)) (tail : List PairCode) :
    (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
      (privatePacket I ends r tail) afterRows).isSome := by
  let D:=physical A.source b A.limits I
  let packet:=privatePacket I ends r tail
  have trace:=LiteralReachedArchive.actual_log A.source b A.limits I ends r tail
  dsimp only at trace
  rw [←seen] at trace
  cases h : (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read D packet).1 with
  | factor d tested =>
    rw [show (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read
      (physical A.source b A.limits I) (privatePacket I ends r tail)).1=_ from h] at trace
    rw [LiteralArchiveLazy.early_private _ _ _ _ h trace]
    rfl
  | exhausted tested =>
    rw [show (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read
      (physical A.source b A.limits I) (privatePacket I ends r tail)).1=_ from h] at trace
    exact trace.elim
  | returned obs kept res scalars =>
    rw [show (PrivateChronologicalLinear.execute (N:=u*v) PrivateCompletedTape.read
      (physical A.source b A.limits I) (privatePacket I ends r tail)).1=_ from h] at trace
    rcases hit with ⟨d,hd⟩ | ⟨hr,d,good,hd⟩
    · have matchResult : res=.factor d := trace.2.trans hd
      subst res
      rw [LiteralArchiveLazy.early_public _ _ _ _ h]
      rfl
    · have matchResult : res=.rows := trace.2.trans hr
      subst res
      rw [LiteralArchiveLazy.early_auxiliary _ _ _ _ good h trace.1 hd]
      rfl

end ReachedEarlyDivisor
set_option linter.hashCommand false in
#print axioms ReachedEarlyDivisor.original
