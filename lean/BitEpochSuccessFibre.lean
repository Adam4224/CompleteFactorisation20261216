module

public import Batteries.Tactic.OpenPrivate
public import BitEpochSuccessCapture
public import ReachedPublicLogBound
public import ReachedOriginalMass
import all ReachedPublicLogBound

@[expose] public section

/-! Astra 6.2. Compare the old success contribution with the reached
numeric continuation on one endpoint fibre. The public work is uniform
on that fibre's retained archive. -/
noncomputable section
namespace BitEpochSuccessFibre
open MainPrivateScreenScan MainPrivateStoppedDriver MainPrivatePostQuota MainPrivateEpochProbability
open LiteralLateEpochComparison LiteralLateFibre LiteralReachedArchive NativeMixedLedger
open PhysicalPublicContinuation PhysicalNativeGate MainInternalChildLoop
open PrivateCanonicalProduct PrivateCompletedTape KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient RamifiedTranslation
open ReachedProductMeanDraft ReachedPublicAverage ReachedPivotPermutation
open FairStoppedSuffix FairStoppedSuffix.Reader AdaptiveClassDraw
open private solver debit_pays from ReachedPublicLogBound
open scoped Classical BigOperators
set_option maxHeartbeats 900000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 8500
set_option autoImplicit false

private theorem score_indicator (b : Bool) : PrivateVirtualUniform.indicator (b=true)=score b := by
  cases b <;> norm_num [PrivateVirtualUniform.indicator,score]

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
  (A : LateOpenedEpoch.Tuple k (u*v) n m) (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (L : Hist u v (LatePrivateCutoffs.raw k (u*v)))

theorem row_price (t : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
    (seen : L=observed A.source b A.limits I (endpointClasses I t)) (got : L.result=.rows) :
    (1:ℝ)/2*ReachedOriginalMass.success A b I t ≤
      avg (fun w : LateOpenedEpoch.Work A L=>debit A L (LateOpenedEpoch.pivot A L w)) := by
  let live := fun z : LateOpenedEpoch.Toss A b => ReplySuccess (LateOpenedEpoch.post A b z L)
  have h (z : LateOpenedEpoch.Toss A b) (win : (MainPrivatePostQuota.execute (LateOpenedEpoch.post A b z)
      A.limits (LateAddressedSlots.tapes A.source b) I t).isSome) : live z := by
    have h := ReachedModeledSuccess.original A b z I t win
    change ReplySuccess (terminal (LateOpenedEpoch.post A b z)
      (observed A.source b A.limits I (endpointClasses I t))) at h
    rw [←seen] at h
    simpa only [terminal,got,live] using h
  apply le_trans (b:=(1:ℝ)/2*(∑z : LateOpenedEpoch.Toss A b, if live z then PublicReachedCoinLaw.weight z else 0))
  · rw [PublicReachedCoinLaw.event_weight]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold ReachedOriginalMass.success
    exact PrivateVirtualUniform.prob_mono h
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
  rw [show PrivateVirtualUniform.prob
      (fun z=>ReplySuccess (LatePublicContinuation.finish get S (solver A L) z))=_ from price,
    ReachedPivotMass.half_avg]
  exact PrivateVirtualUniform.avg_mono (fun w=>debit_pays A L (LateOpenedEpoch.pivot A L w))

section Fibre
variable (ends : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
variable [Fintype (RawFibre (canonical I) (canonical ∘ ends))]
  [Nonempty (RawFibre (canonical I) (canonical ∘ ends))]

abbrev wordLen (w : LateOpenedEpoch.Work A L) :=
  ReachedPublicNumericWidth.quota A L (floorPivot A L.retained w)

def publicFibre (base : WorkMap A) (w : LateOpenedEpoch.Work A L)
    (s : LiteralSparseFair.Raw (wordLen A L w)) (r : RawFibre (canonical I) (canonical ∘ ends)) : ℝ :=
  score (LiteralArchiveLazy.drive PrivateCompletedTape.read (physical A.source b A.limits I)
    (privatePacket I ends r []) (BitEpochSuccessCapture.floorReply A L base w s.val)).isSome

abbrev capturedScore (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (r : RawFibre (canonical I) (canonical ∘ ends)) :=
  let c := BitEpochSuccessCapture.keep A b I ends r []
  (ReachedPrivatePlan.finish (ReachedNativePublicReader.run A rh grh) c.1 c.2.1).mean score

theorem swap_public_fibre (base : WorkMap A) (seen : L=observed A.source b A.limits I ends)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    avg (fun w : LateOpenedEpoch.Work A L=>successAt A b I ends L base w (wordLen A L w) [] [])=
      avg (fun r : RawFibre (canonical I) (canonical ∘ ends)=>capturedScore A b I ends rh grh r) := by
  calc
    _=avg (fun w : LateOpenedEpoch.Work A L=>
        avg (fun z : LiteralSparseFair.Raw (wordLen A L w)×RawFibre (canonical I) (canonical ∘ ends)=>
          publicFibre A b I L ends base w z.1 z.2)) := by
      apply congrArg avg
      funext w
      simp only [successAt,publicFibre,List.append_nil,PrivateVirtualUniform.prob,score_indicator,avg]; rfl
    _=avg (fun w : LateOpenedEpoch.Work A L=>
        avg (fun r : RawFibre (canonical I) (canonical ∘ ends)=>
          avg (fun s : LiteralSparseFair.Raw (wordLen A L w)=>publicFibre A b I L ends base w s r))) := by
      apply congrArg avg
      funext w
      rw [avg_prod (publicFibre A b I L ends base w)]
      exact ReachedOriginalMass.swap (publicFibre A b I L ends base w)
    _=avg (fun r : RawFibre (canonical I) (canonical ∘ ends)=>avg (fun w : LateOpenedEpoch.Work A L=>
        avg (fun s : LiteralSparseFair.Raw (wordLen A L w)=>publicFibre A b I L ends base w s r))) :=
      ReachedOriginalMass.swap _
    _=_ := by
      apply congrArg avg
      funext r
      exact (BitEpochSuccessCapture.replay A b I ends r L base seen rh grh []).symm

theorem rows_bound (base : WorkMap A) (seen : L=observed A.source b A.limits I ends)
    (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v)) (got : L.result=.rows)
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    avg (fun r : RawFibre (canonical I) (canonical ∘ ends)=>(1:ℝ)/2*ReachedOriginalMass.success A b I (fun j=>(r j).val))≤
      avg (fun r : RawFibre (canonical I) (canonical ∘ ends)=>capturedScore A b I ends rh grh r) := by
  let price := avg (fun w : LateOpenedEpoch.Work A L=>debit A L (LateOpenedEpoch.pivot A L w))
  apply le_trans (b:=price)
  · rw [←avg_const (RawFibre (canonical I) (canonical ∘ ends)) price]
    apply PrivateVirtualUniform.avg_mono
    intro r
    apply row_price A b I L (fun j=>(r j).val) _ got
    rwa [ends_are_raw I ends r]
  · have pricePaid := ReachedPublicNumericWidth.average A b I ends L base seen arg got odd cop [] []
    exact pricePaid.trans_eq (swap_public_fibre A b I L ends base seen rh grh)

end Fibre
end BitEpochSuccessFibre

set_option linter.hashCommand false in
#print axioms BitEpochSuccessFibre.rows_bound
