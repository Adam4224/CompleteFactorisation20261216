module

public import ReachedPublicAverage
public import ReachedPivotMass
public import ReachedModeledSuccess

@[expose] public section

/-! Astra 6.2. The old success event at a reached row log is bounded by
twice the literal success on its private fibre and its own pivotal work.
The fresh sparse prefix length varies with the returned pivot rows. -/
noncomputable section
namespace ReachedPublicLogBound
open LiteralLateEpochComparison LiteralLateFibre LiteralReachedArchive
open PhysicalPublicContinuation PhysicalNativeGate MainPrivateStoppedDriver MainInternalChildLoop
open PrivateCanonicalProduct PrivateCompletedTape KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open MainPrivateEpochProbability MainPrivatePostQuota MainPrivateObservedLedger
open PrivateVirtualUniform ReachedProductMeanDraft ReachedPivotPermutation ReachedPublicAverage
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 24000
set_option autoImplicit false
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m) (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (t : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
variable (L : PhysicalPublicContinuation.Hist u v (LatePrivateCutoffs.raw k (u*v)))
private abbrev solver (ws : LateOpenedAuxiliaryRows.RawRows A.aux) :
    LateReachedMarkedPost.Solver k A.F A.guards A.book A.usable A.pack L ws →
      MainPrivatePostQuota.Reply (u*v) (PhysicalNativeGate.Output A.F L) :=
  (LateCertifiedMatrix.action k A.F A.guards A.book A.usable L (A.pack ws)).run

private theorem debit_pays (x : Outcome (u*v) (LateOpenedAuxiliaryRows.RawRows A.aux)) :
    (1:ℝ)/2*ReachedPivotMass.rate _ (solver A L) x ≤ debit A L x := by
  cases x with
  | failed => simp [ReachedPivotMass.rate,debit]
  | factor d hd => norm_num [ReachedPivotMass.rate,debit]
  | row ws =>
    change (1:ℝ)/2*PhysicalPublicAction.mass
      (LateCertifiedMatrix.action k A.F A.guards A.book A.usable L (A.pack ws)) ReplySuccess ≤ _
    by_cases ok : LateCertifiedMatrix.Valid k A.F L (A.pack ws)
    · simp only [debit,if_pos ok,le_refl]
    · simp only [debit,if_neg ok]
      rw [LateCertifiedMatrix.action,PhysicalPublicAction.gate,dif_neg ok]
      simp [PhysicalPublicAction.mass,PhysicalPublicAction.stopped,prob,indicator,
        ReplySuccess,Reply.output,Reply.divisor]

theorem returned (base : WorkMap A)
    [Fintype (RawFibre (canonical I) (canonical ∘ endpointClasses I t))]
    [Nonempty (RawFibre (canonical I) (canonical ∘ endpointClasses I t))]
    (seen : L=observed A.source b A.limits I (endpointClasses I t))
    (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v)) (got : L.result=.rows)
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (ps : List Bool) (ts : List PairCode) :
    (1:ℝ)/2 * (∑z : LateOpenedEpoch.Toss A b, if
      (MainPrivatePostQuota.execute (LateOpenedEpoch.post A b z) A.limits
        (LateAddressedSlots.tapes A.source b) I t).isSome then PublicReachedCoinLaw.weight z else 0) ≤
    avg (fun w : LateOpenedEpoch.Work A L=>successAt A b I (endpointClasses I t) L base w
      (lengthFor A L (floorPivot A L.retained w)) ps ts) := by
  let live := fun z : LateOpenedEpoch.Toss A b => ReplySuccess (LateOpenedEpoch.post A b z L)
  have h (z : LateOpenedEpoch.Toss A b) (win : (MainPrivatePostQuota.execute (LateOpenedEpoch.post A b z)
      A.limits (LateAddressedSlots.tapes A.source b) I t).isSome) : live z := by
    have h := ReachedModeledSuccess.original A b z I t win
    change ReplySuccess (terminal (LateOpenedEpoch.post A b z)
      (observed A.source b A.limits I (endpointClasses I t))) at h
    rw [←seen] at h
    simpa only [terminal,got,live] using h
  apply le_trans (b:=(1:ℝ)/2*(∑z : LateOpenedEpoch.Toss A b, if live z then PublicReachedCoinLaw.weight z else 0))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro z _
    by_cases win : (MainPrivatePostQuota.execute (LateOpenedEpoch.post A b z)
        A.limits (LateAddressedSlots.tapes A.source b) I t).isSome
    · simp only [if_pos win,if_pos (h z win),le_refl]
    · rw [if_neg win]
      split
      · exact PublicReachedCoinLaw.weight_nonneg _
      · exact le_rfl
  have reach := LatePublicContinuation.actual A.source A.limits b _
    (LateReachedMarkedPost.localRun k A.F A.guards A.book A.usable A.pack
      (LateOpenedEpoch.Work A) (LateOpenedEpoch.pivot A)) I t
  change (∑z : LateOpenedEpoch.Toss A b, if ReplySuccess (LateOpenedEpoch.post A b z
      (observed A.source b A.limits I (endpointClasses I t))) then PublicReachedCoinLaw.weight z else 0) = _ at reach
  rw [←seen] at reach
  change (1:ℝ)/2*(∑z : LateOpenedEpoch.Toss A b,
    if ReplySuccess (LateOpenedEpoch.post A b z L) then PublicReachedCoinLaw.weight z else 0) ≤ _
  rw [reach]
  let S:=LateReachedMarkedPost.Solver k A.F A.guards A.book A.usable A.pack L
  let get:=LateOpenedEpoch.pivot A L
  have price:=ReachedPivotMass.original get S (solver A L)
  simp only [LateReachedMarkedPost.localRun]
  have sameLog : recorded (LatePrivateCutoffs.raw k (u*v)) A.limits
      (LateAddressedSlots.tapes A.source b) I (endpointClasses I t)=L := seen.symm
  rw [sameLog]
  rw [show prob (fun z=>ReplySuccess (LatePublicContinuation.finish get S (solver A L) z))=_ from price,
    ReachedPivotMass.half_avg]
  exact (PrivateVirtualUniform.avg_mono (fun w=>debit_pays A L (LateOpenedEpoch.pivot A L w))).trans
    (average A b I (endpointClasses I t) L base seen arg got odd cop ps ts)

end ReachedPublicLogBound
set_option linter.hashCommand false in
#print axioms ReachedPublicLogBound.returned
