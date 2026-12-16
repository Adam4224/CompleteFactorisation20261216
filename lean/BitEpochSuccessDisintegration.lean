module

public import BitEpochSuccessFibre
public import ReachedClassFibreMean

@[expose] public section

/-! Astra 6.2. The reached row estimate extends to every private fibre.
Early divisors score one, and an old closed log scores zero. Sum the
fibre comparisons before averaging the shared draw and source book. -/
noncomputable section
namespace BitEpochSuccessDisintegration
open FairStoppedSuffix FairStoppedSuffix.Reader AdaptiveClassDraw
open LiteralLateEpochComparison LiteralLateFibre LiteralReachedArchive
open MainPrivateStoppedDriver MainPrivatePostQuota MainPrivateEpochProbability
open PhysicalPublicContinuation PrivateCanonicalProduct PrivateCompletedTape
open PrivateChronological PrivateChronologicalLinear
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient RamifiedTranslation
open ReachedProductMeanDraft ReachedPublicAverage BitEpochSuccessFibre
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 24500
set_option synthInstance.maxSize 8200
set_option autoImplicit false

private theorem prob_atMostOne {X : Type*} [Fintype X] (p : X→Prop) :
    PrivateVirtualUniform.prob p≤1 := by
  rw [PrivateVirtualUniform.prob_card]
  by_cases empty : Fintype.card X=0
  · simp [empty]
  · apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty) : 0<(Fintype.card X:ℝ))).mpr
    exact_mod_cast (Finset.card_filter_le (s:=(Finset.univ : Finset X)) (p:=p))

private theorem nonneg_score (r : Reader Bool) : 0≤r.mean score := by
  induction r with
  | done z => cases z <;> norm_num [Reader.mean,score]
  | draw a b ha hb => exact div_nonneg (add_nonneg ha hb) (by norm_num)

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
  (A : LateOpenedEpoch.Tuple k (u*v) n m) (b : LateOpenedEpoch.Pre A) (I : Classes u v)
variable (L : Hist u v (LatePrivateCutoffs.raw k (u*v)))
  (ends : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
theorem factor_score (r : RawFibre (canonical I) (canonical ∘ ends)) (seen : L=observed A.source b A.limits I ends)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (d : {x : ℕ // proper (u*v) x}) (got : L.result=.factor d) :
    capturedScore A b I ends rh grh r=1 := by
  let c := BitEpochSuccessCapture.keep A b I ends r []
  change (ReachedPrivatePlan.finish (ReachedNativePublicReader.run A rh grh) c.1 c.2.1).mean score=1
  have log := BitEpochSuccessCapture.captured_log A b I ends r []
  dsimp only at log
  rw [←seen] at log
  change (match c.2.1 with
    | .factor x _ => proper (u*v) x
    | .exhausted _ => False
    | .returned _ kept result _ => readSlots kept=some L.retained ∧ result=L.result) at log
  cases h : c.2.1 with
  | factor x _ =>
    rw [h] at log
    simp only [ReachedPrivatePlan.finish,LiteralChronologicalBackend.verify,dif_pos log,
      Option.isSome_some,Reader.mean,score,if_true]
  | exhausted _ =>
    rw [h] at log
    exact log.elim
  | returned _ _ _ _ =>
    rw [h] at log
    rw [show _=.factor d from log.2.trans got]; rfl

theorem closed_zero (t : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v)
    (seen : L=observed A.source b A.limits I (endpointClasses I t))
    (closed : L.result≠.rows) (noFactor : ∀d,L.result≠.factor d) :
    ReachedOriginalMass.success A b I t=0 := by
  have zero (z : LateOpenedEpoch.Toss A b) : ¬(MainPrivatePostQuota.execute (LateOpenedEpoch.post A b z)
      A.limits (LateAddressedSlots.tapes A.source b) I t).isSome := by
    intro win
    have term := ReachedModeledSuccess.original A b z I t win
    change ReplySuccess (terminal (LateOpenedEpoch.post A b z)
      (observed A.source b A.limits I (endpointClasses I t))) at term
    rw [←seen] at term
    cases e : L.result with
    | rows => exact closed e
    | factor d => exact noFactor d e
    | invalidNorm => simp only [terminal,e,ReplySuccess,Reply.divisor,Reply.output,Option.isSome_none,
        Bool.false_eq_true,or_self] at term
    | exhaustion _ => simp only [terminal,e,ReplySuccess,Reply.divisor,Reply.output,Option.isSome_none,
        Bool.false_eq_true,or_self] at term
  unfold ReachedOriginalMass.success
  have eq : (fun z : LateOpenedEpoch.Toss A b => (MainPrivatePostQuota.execute (LateOpenedEpoch.post A b z)
      A.limits (LateAddressedSlots.tapes A.source b) I t).isSome = true)=(fun _=>False) :=
    funext fun z=>propext (iff_false_intro (zero z))
  rw [eq,PrivateVirtualUniform.prob_false]

theorem fibre_bound [Fintype (RawFibre (canonical I) (canonical ∘ ends))]
    [Nonempty (RawFibre (canonical I) (canonical ∘ ends))] (base : WorkMap A)
    (seen : L=observed A.source b A.limits I ends) (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v))
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    avg (fun r : RawFibre (canonical I) (canonical ∘ ends)=>(1:ℝ)/2*ReachedOriginalMass.success A b I (fun j=>(r j).val))≤
      avg (fun r : RawFibre (canonical I) (canonical ∘ ends)=>capturedScore A b I ends rh grh r) := by
  have closed (no : L.result≠.rows) (nof : ∀d,L.result≠.factor d) :
      avg (fun r : RawFibre (canonical I) (canonical ∘ ends)=>(1:ℝ)/2*ReachedOriginalMass.success A b I (fun j=>(r j).val))≤
        avg (fun r : RawFibre (canonical I) (canonical ∘ ends)=>capturedScore A b I ends rh grh r) := by
    apply PrivateVirtualUniform.avg_mono
    intro r
    have h : L=observed A.source b A.limits I (endpointClasses I (fun i=>(r i).val)) := by
      rwa [ends_are_raw I ends r]
    change (1:ℝ)/2*ReachedOriginalMass.success A b I (fun j=>(r j).val)≤capturedScore A b I ends rh grh r
    rw [closed_zero A b I L _ h no nof,mul_zero]
    exact nonneg_score _
  cases got : L.result with
  | rows => exact rows_bound A b I L ends base seen arg got odd cop rh grh
  | invalidNorm => exact closed (by simp [got]) (by simp [got])
  | exhaustion _ => exact closed (by simp [got]) (by simp [got])
  | factor d =>
    apply PrivateVirtualUniform.avg_mono
    intro r
    change (1:ℝ)/2*ReachedOriginalMass.success A b I (fun j=>(r j).val)≤capturedScore A b I ends rh grh r
    rw [factor_score A b I L ends r seen rh grh d got]
    have h : ReachedOriginalMass.success A b I (fun j=>(r j).val)≤1 := prob_atMostOne _
    linarith only [h]

def classCapture (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (t : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v) : ℝ :=
  let packet := PrivateCompletedTape.pack (canonPair I) (fun i=>canonPair (t i)) []
  let c := LiteralFusedFinish.capture (raw:=LatePrivateCutoffs.raw k (u*v)) PrivateCompletedTape.read
    (LateNumericPrivateDriver.attemptNat (u:=u) (v:=v) A.source b A.limits) A.limits packet
  (ReachedPrivatePlan.finish (ReachedNativePublicReader.run A rh grh) c.1 c.2.1).mean score

theorem shared (base : WorkMap A) (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v))
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    (1:ℝ)/2*avg (ReachedOriginalMass.success A b I)≤avg (classCapture A b I rh grh) := by
  rw [ReachedPivotMass.half_avg]
  apply ReachedClassFibreMean.original I
  intro ends finite live
  simpa only [classCapture,capturedScore,BitEpochSuccessCapture.keep,BitEpochSuccessCapture.capturePacket,
    privatePacket] using @fibre_bound k u v n m _ _ _ A b I (observed A.source b A.limits I ends) ends finite live
      base rfl arg odd cop rh grh

end BitEpochSuccessDisintegration

set_option linter.hashCommand false in
#print axioms BitEpochSuccessDisintegration.shared
