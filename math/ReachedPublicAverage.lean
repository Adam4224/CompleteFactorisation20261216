module

public import ReachedEarlyDivisor

@[expose] public section

/-! Astra 6.2. Average the literal first-return bound over the pivot
work at one retained log. Its actual pivot result determines the sparse
word length. Failed pivots, prompt divisors and returned rows all enter
the same uniform average. -/
noncomputable section
namespace ReachedPublicAverage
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
abbrev WorkMap := (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k (u*v)))→LiteralLatePivotPhase.Work A rows

def lengthFor : Outcome (u*v) (LateOpenedAuxiliaryRows.RawRows A.aux) → ℕ
  | .failed | .factor _ _ => 0
  | .row ws => LiteralFirstReturnUniform.prefixLen A L (A.pack ws)

def successAt (base : WorkMap A) (work : LateOpenedEpoch.Work A L) (length : ℕ)
    (publicSuffix : List Bool) (privateSuffix : List PairCode) :=
  let workAt := Function.update (β:=LiteralLatePivotPhase.Work A) base L.retained work
  prob (fun tr : LiteralSparseFair.Raw length × RawFibre (canonical I) (canonical ∘ ends) =>
    (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
      (privatePacket I ends tr.2 privateSuffix)
      (fun rows=>(LiteralFloorFirstReturn.phase A rows (workAt rows) (tr.1.val++publicSuffix)).1)).isSome)

def debit : Outcome (u*v) (LateOpenedAuxiliaryRows.RawRows A.aux) → ℝ
  | .failed => 0
  | .factor _ _ => 1
  | .row ws => if LateCertifiedMatrix.Valid k A.F L (A.pack ws) then
      (1:ℝ)/2*PhysicalPublicAction.mass (LateCertifiedMatrix.action k A.F A.guards A.book A.usable L (A.pack ws)) ReplySuccess
    else 0

private theorem all_pay {T : Type*} [Fintype T] [Nonempty T] (p : T→Prop) (h : ∀t,p t) :
    1≤prob p := by
  have eq : (fun t=>indicator (p t)) = (fun _ : T=>(1:ℝ)) :=
    funext (fun t=>if_pos (h t))
  unfold prob
  change 1 ≤ (∑t : T,(fun x=>indicator (p x)) t) / (Fintype.card T:ℝ)
  rw [eq,PrivateVirtualUniform.avg_const]

theorem average (base : WorkMap A) (seen : L=observed A.source b A.limits I ends)
    (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v)) (got : L.result=.rows)
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (ps : List Bool) (ts : List PairCode)
    :
    avg (fun w : LateOpenedEpoch.Work A L =>
      debit A L (LateOpenedEpoch.pivot A L w)) ≤
    avg (fun w : LateOpenedEpoch.Work A L => successAt A b I ends L base w
      (lengthFor A L (floorPivot A L.retained w)) ps ts) := by
  obtain ⟨E,align,good⟩ := uniform_work A b I ends L seen arg got odd cop ps ts
  let rate := fun w : LateOpenedEpoch.Work A L => debit A L (LateOpenedEpoch.pivot A L w)
  change avg rate ≤ _
  rw [←avg_equiv E rate]
  apply PrivateVirtualUniform.avg_mono
  intro w
  change rate (E w) ≤ successAt A b I ends L base w (lengthFor A L (floorPivot A L.retained w)) ps ts
  rw [align w]
  let f : WorkMap A := Function.update (β:=LiteralLatePivotPhase.Work A) base L.retained w
  have atLog : f L.retained=w := Function.update_self _ _ _
  cases ret : LateOpenedEpoch.pivot A L (E w) with
  | failed =>
    simp only [rate,ret,debit,lengthFor]
    exact prob_nonnegative _
  | factor d hd =>
    simp only [rate,ret,debit,lengthFor]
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
    simp only [rate,ret,debit,lengthFor]
    split
    · rename_i valid
      have ret' : LateOpenedEpoch.pivot A L (E (f L.retained))=.row ws := atLog.symm ▸ ret
      exact good f ws ret' valid
    · exact prob_nonnegative _

end ReachedPublicAverage
set_option linter.hashCommand false in
#print axioms ReachedPublicAverage.average
