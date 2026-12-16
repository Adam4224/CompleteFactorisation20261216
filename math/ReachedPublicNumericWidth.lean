module

public import ReachedActualSparseWidth
import all ReachedPublicAverage

@[expose] public section

/-! Astra 6.2. The expected debit at a reached log is paid using the numeric
packet length on every pivot branch, including invalid returned matrices. -/
noncomputable section
namespace ReachedPublicNumericWidth
open ReachedPublicAverage
open private all_pay from ReachedPublicAverage
open LiteralLateEpochComparison LiteralLateFibre LiteralReachedArchive
open PhysicalPublicContinuation PhysicalNativeGate MainPrivateStoppedDriver MainInternalChildLoop
open PrivateCanonicalProduct PrivateCompletedTape KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open MainPrivateEpochProbability MainPrivatePostQuota
open PrivateVirtualUniform ReachedProductMeanDraft ReachedPivotPermutation
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 8192
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m) (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (ends : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
variable [Fintype (RawFibre (canonical I) (canonical ∘ ends))] [Nonempty (RawFibre (canonical I) (canonical ∘ ends))]
variable (L : Hist u v (LatePrivateCutoffs.raw k (u*v)))

def quota : Outcome (u*v) (LateOpenedAuxiliaryRows.RawRows A.aux) → ℕ
  | .failed | .factor _ _ => 0
  | .row ws => ReachedActualSparseWidth.size A.F (Nat.clog 2 (8*A.pages)) L.retained (A.pack ws)

theorem average (base : WorkMap A) (seen : L=observed A.source b A.limits I ends)
    (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v)) (got : L.result=.rows)
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (ps : List Bool) (ts : List PairCode)
    :
    avg (fun w : LateOpenedEpoch.Work A L =>
      debit A L (LateOpenedEpoch.pivot A L w)) ≤
    avg (fun w : LateOpenedEpoch.Work A L => successAt A b I ends L base w
      (quota A L (floorPivot A L.retained w)) ps ts) := by
  obtain ⟨E,align,good⟩ := uniform_work A b I ends L seen arg got odd cop ps ts
  let rate := fun w : LateOpenedEpoch.Work A L => debit A L (LateOpenedEpoch.pivot A L w)
  change avg rate ≤ _
  rw [←avg_equiv E rate]
  apply PrivateVirtualUniform.avg_mono
  intro w
  change rate (E w) ≤ successAt A b I ends L base w (quota A L (floorPivot A L.retained w)) ps ts
  rw [align w]
  let f : WorkMap A := Function.update (β:=LiteralLatePivotPhase.Work A) base L.retained w
  have atLog : f L.retained=w := Function.update_self _ _ _
  cases ret : LateOpenedEpoch.pivot A L (E w) with
  | failed =>
    simp only [rate,ret,debit,quota]
    exact prob_nonnegative _
  | factor d hd =>
    simp only [rate,ret,debit,quota]
    have all (t : LiteralSparseFair.Raw 0 × RawFibre (canonical I) (canonical ∘ ends)) :
        (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
          (privatePacket I ends t.2 ts) (fun r=>(LiteralFloorFirstReturn.phase A r (f r) (t.1.val++ps)).1)).isSome := by
      apply ReachedEarlyDivisor.original A b I ends L seen _ (Or.inr ⟨got, d, hd, ?_⟩) t.2 ts
      rw [atLog]
      change (LiteralLateFirstReturn.afterPivot _ _ _ _ _ (floorPivot A L.retained w)).1=_
      rw [align w,ret]
      rfl
    letI : Nonempty (LiteralSparseFair.Raw 0) := ⟨⟨[],rfl⟩⟩
    exact all_pay _ all
  | row ws =>
    simp only [rate,ret,debit,quota]
    split
    · rename_i valid
      have ret' : LateOpenedEpoch.pivot A L (E (f L.retained))=.row ws := atLog.symm ▸ ret
      rw [ReachedActualSparseWidth.valid A L (A.pack ws) valid]
      exact good f ws ret' valid
    · exact prob_nonnegative _

end ReachedPublicNumericWidth
set_option linter.hashCommand false in
#print axioms ReachedPublicNumericWidth.average
