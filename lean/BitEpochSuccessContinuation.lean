module

public import BitEpochSuccessBit

@[expose] public section

/-! Astra 6.2. A single model of the printed bounded class sampler can
be used for every setup result at a fixed N. Its reader is fitted to
the actual factor-valued post-probe cursor on the same unread word. -/
noncomputable section
namespace BitEpochSuccessContinuation
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw AdaptiveClassDraw
open FairCursorProduct (hit)
open BoundedClassVector ClassSamplerPrecision KalaiOuterAcceptance KalaiClassLaw
open LateAddressedSlots ReachedPrivatePlan
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 25500
set_option synthInstance.maxSize 8500

export ReachedEveryProbeTable (classBudget classDraw slot)

section Uniform
variable {k N n m : ℕ} [NeZero N] (D : LateOpenedProbePayoff.Data k N n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ)

abbrev model (q : Reader (Option (Reduced N))) :=
  AdaptiveClassDraw.physical q (ReachedPrivatePlan.plan (slot D out rh grh C d)
    (ReachedEveryProbeTable.caps D out) (ReachedEveryProbeTable.publicReader D out rh grh))

def observe (bits : List Bool) : Bool×List Bool :=
  let result := ReachedEveryProbeTable.run D out rh grh C d bits
  (result.1.isSome,result.2)

theorem sameTape (q : Reader (Option (Reduced N))) (agrees : fits q (classDraw rh grh k N)) :
    fits (model D out rh grh C d q) (observe D out rh grh C d) := by
  have connected := AdaptiveClassTape.connected agrees
    (ReachedPrivatePlan.plan (slot D out rh grh C d) (ReachedEveryProbeTable.caps D out)
      (ReachedEveryProbeTable.publicReader D out rh grh))
  obtain ⟨B,eq⟩ := connected
  refine ⟨B,fun bits room=>?_⟩
  have same := ReachedVerifiedFactorOutput.execute_project (classDraw rh grh k N)
    (slot D out rh grh C d) (ReachedEveryProbeTable.caps D out)
    (ReachedEveryProbeTable.publicReader D out rh grh) bits
  change observe D out rh grh C d bits=_ at same
  exact (eq bits room).trans (congrArg some same.symm)

end Uniform

section Good
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)] [Nonempty (Reduced (u*v))]
  (D : LateOpenedProbePayoff.Data k (u*v) n m) (out : D.Probes)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ)
theorem good_lower (q : Reader (Option (Reduced (u*v))))
    (atoms : ∀x : Reduced (u*v),
      (1-((19:ℝ)+4*scale (u*v))*eps (precisionBits (scale (u*v)) (LatePrivateCutoffs.raw k (u*v)+1)))/
        (Fintype.card (Reduced (u*v)):ℝ)≤q.mean (hit x))
    (forms) (ret : D.auxResult=.row forms) (good : LateUniformProbeFamily.Good D.P out)
    (arg : 16≤LateAuxiliarySchedule.fieldHeight k (u*v)) (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (fit : LateInternalFloorMachine.Fit k (u*v) D.z.val.1.1 D.z.val.1.2)
    (boxes : ∀j : Fin 5,16≤FifthIncomingNormalization.M (u*v)*NativeLateMainSchedule.sourceWidth k (u*v) j) :
    (3/8:ℝ)*LateOpenedEpoch.factorMass (D.toTuple forms ret out good)≤
      (model D out rh grh C d q).mean score := by
  let A := D.toTuple forms ret out good
  let caps := ReachedEveryProbeTable.caps D out
  let post := ReachedEveryProbeTable.publicReader D out rh grh
  let plan := ReachedPrivatePlan.plan (slot D out rh grh C d) caps post
  let K := scale (u*v)
  let R := LatePrivateCutoffs.raw k (u*v)
  let r := precisionBits K (R+1)
  let δ := ((19:ℝ)+4*K)*eps r
  have acc := precisionBits_ok K (R+1)
  have δ0 : 0≤δ := mul_nonneg (by positivity) (range acc.1).1
  have h : (R+1:ℝ)*δ≤1/2 := by
    simpa only [δ,←mul_assoc,Nat.cast_add,Nat.cast_one] using accuracy acc.2
  have δupper : δ≤1/2 := by
    exact (le_mul_of_one_le_left δ0 (by linarith only [Nat.cast_nonneg (α:=ℝ) R] : 1≤(R+1:ℝ))).trans h
  have priced := AdaptiveClassDraw.lower q (1-δ) (by linarith only [δupper]) (sub_le_self _ δ0) atoms plan
  have retained := (mul_le_mul_of_nonneg_right (ReachedPrintedClassBudget.retention K (R+1) (by omega))
    (AdaptiveClassDraw.nonneg plan)).trans priced
  have modeled := ReachedNativePrivateArchive.original (k:=k) caps post
    (D.main.base.form D.z.val.1.1 D.z.val.1.2) D.z.val.2 ((ReachedEveryProbeTable.family D out).bad none)
    rh grh fit boxes C d
  have half := BitEpochSuccessBit.numeric A arg odd cop rh grh
  change (3/4:ℝ)*ideal plan≤_ at retained
  rw [show ideal plan=_ from modeled] at retained
  simp only [post,ReachedEveryProbeTable.certified D out forms ret good rh grh] at retained
  rw [show (3/8:ℝ)*LateOpenedEpoch.factorMass A=(3/4:ℝ)*((1:ℝ)/2*LateOpenedEpoch.factorMass A) by ring]
  exact (mul_le_mul_of_nonneg_left half (by norm_num : (0:ℝ)≤3/4)).trans retained

end Good
end BitEpochSuccessContinuation

set_option linter.hashCommand false in
#print axioms BitEpochSuccessContinuation.sameTape
set_option linter.hashCommand false in
#print axioms BitEpochSuccessContinuation.good_lower
