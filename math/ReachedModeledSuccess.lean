module

public import LateOpenedEpoch
public import ReachedProductMeanDraft

@[expose] public section

/-! Astra 6.2. If the old comparison returned a divisor, its public log
must have a successful terminal reply. This upper bound lets the new
literal run pay for public success without matching the selected signs
pointwise. -/
noncomputable section
namespace ReachedModeledSuccess
open MainPrivateStoppedDriver MainPrivateEpochProbability MainPrivatePostQuota
open MainPrivateObservedLedger KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiAdaptiveTranscript
open PhysicalPublicContinuation LateAddressedSlots PrivateVirtualUniform
open scoped Classical BigOperators
set_option maxRecDepth 22000
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 6500
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (A : LateOpenedEpoch.Tuple k (u*v) n m) (b : LateOpenedEpoch.Pre A)

theorem original (z : LateOpenedEpoch.Toss A b) (I : Classes u v)
    (t : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v) :
    let L := recorded _ A.limits (tapes A.source b) I (endpointClasses I t)
    (MainPrivatePostQuota.execute (LateOpenedEpoch.post A b z) A.limits (tapes A.source b) I t).isSome →
      ReplySuccess (terminal (LateOpenedEpoch.post A b z) L) := by
  intro L
  let post := LateOpenedEpoch.post A b z
  let reply := terminal post L
  change (MainPrivatePostQuota.execute post A.limits (tapes A.source b) I t).isSome → ReplySuccess reply
  by_cases hd : reply.divisor.isSome
  · exact fun _=>Or.inl hd
  by_cases ho : reply.output.isSome
  · exact fun _=>Or.inr ho
  have noDiv : reply.divisor=none := Option.not_isSome_iff_eq_none.mp hd
  have noOut : reply.output=none := Option.not_isSome_iff_eq_none.mp ho
  have noPlan : (exactObservedSelector (start _ A.limits (tapes A.source b) I)
      (fun l=>(terminal post l).output)) (endpointClasses I t) = none := by
    unfold exactObservedSelector selectorFromDriver
    change ((reply.output.map _).map _) = none
    rw [noOut]
    rfl
  unfold MainPrivatePostQuota.execute
  change (match reply.divisor with
    | some d => some d
    | none => KalaiCompositeAmbient.actual I
        (exactObservedSelector (start _ A.limits (tapes A.source b) I) (fun l=>(terminal post l).output)) t).isSome →
    ReplySuccess reply
  simp only [noDiv,KalaiCompositeAmbient.actual,noPlan,Option.isSome_none,Bool.false_eq_true,false_implies]

end ReachedModeledSuccess
set_option linter.hashCommand false in
#print axioms ReachedModeledSuccess.original
