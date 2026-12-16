module

public import PrintedSmallFactorCost
public import PrintedSmallFactorNativeStages
public import BitEpochCostBudget
public import BitAdmissible

@[expose] public section

/-! The actual preliminary caller's exact false-pass law and the
leading price when its elementary stage work has a fixed polynomial bound. -/
noncomputable section
namespace BitEpochCostPreliminary
open Filter Real IntegerInputScales FairStoppedSuffix FairStoppedSuffix.Reader
open FifthOwnRationalPopulation (timeTop)
open PrintedSmallFactorPreliminary
open scoped Topology
set_option maxHeartbeats 2500000

def stageRate : ℝ := (2001/1000:ℝ)*sqrt (500/1077:ℝ)

theorem native_miss_of_dispatcher (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (price : ProbeTowerCoarseRecognition.DispatcherPrice) :
    ∀ᶠ N : ℕ in atTop,∀ pos : 0<N,NativeLiteralPrimeTest.test N=false →
      ¬BitInput.admissible N →
      uniform (wordBits N) (fun w => miss ((PrintedSmallFactorNativeStages.readInput rh grh N pos w).bind
        (fun z => z.1))) ≤ 2*(N.size:ℝ)/(2^(128*N.size):ℝ) := by
  simpa only [PrintedSmallFactorNativeStages.actual,←PrintedSmallFactorCursor.run_eq] using
    failure_of_dispatcher rh grh price

theorem native_miss (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (stark : LPPStarkGeometry.Proposition42) (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) :
    ∀ᶠ N : ℕ in atTop,∀ pos : 0<N,NativeLiteralPrimeTest.test N=false →
      ¬BitInput.admissible N →
      uniform (wordBits N) (fun w => miss ((PrintedSmallFactorNativeStages.readInput rh grh N pos w).bind
        (fun z => z.1))) ≤ 2*(N.size:ℝ)/(2^(128*N.size):ℝ) :=
  native_miss_of_dispatcher rh grh (SmallFactorConductorReduction.dispatcher rh stark picard geometry)

theorem repriced (C rate : ℝ) (Cp : 0<C) (room : stageRate<rate) (degree : ℕ) :
    ∀ᶠ N : ℕ in atTop,C*((N.size:ℝ)+1)^degree*(1+stageUnits N+wordBits N)≤exp (rate*H N) := by
  let half := (rate-stageRate)/2
  let mid := stageRate+half
  have hp : 0<half := half_pos (sub_pos.mpr room)
  have positive : 0<sqrt (500/1077:ℝ) := sqrt_pos.mpr (by norm_num)
  have cmp : ((1001/1000:ℝ)*sqrt (500/1077:ℝ))<mid := by
    dsimp only [mid,stageRate]
    linarith only [positive,hp]
  have mc : stageRate<mid := lt_add_of_pos_right _ hp
  filter_upwards [PrintedSmallFactorCost.stageLimit.eventually (gt_mem_nhds mc),
    PrintedSmallFactorCost.wordLimit.eventually (gt_mem_nhds cmp),
    LateInternalOverhead.polynomial half (3*C) hp (by positivity) degree,
    timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N num bits factor Hpos Npos
  have stagePos : 0<(stageUnits N:ℝ) := by
    rw [stage_units]
    have sp : 0<N.size := Nat.size_pos.mpr Npos
    positivity
  have wordPos : 0<(wordBits N:ℝ) := by
    rw [word_length,trial_count]
    have sp : 0<N.size := Nat.size_pos.mpr Npos
    positivity
  have stages : (stageUnits N:ℝ)≤exp (mid*H N) := by
    apply (log_le_log_iff stagePos (exp_pos _)).mp
    rw [log_exp]
    exact ((div_lt_iff₀ Hpos).mp num).le
  have words : (wordBits N:ℝ)≤exp (mid*H N) := by
    apply (log_le_log_iff wordPos (exp_pos _)).mp
    rw [log_exp]
    exact ((div_lt_iff₀ Hpos).mp bits).le
  have m0 : 0≤mid := by dsimp only [mid,stageRate]; positivity
  have one : 1≤exp (mid*H N) := one_le_exp (mul_nonneg m0 Hpos.le)
  have sum : (1:ℝ)+stageUnits N+wordBits N≤3*exp (mid*H N) := by linarith only [one,stages,words]
  calc
    _ ≤ C*((N.size:ℝ)+1)^degree*(3*exp (mid*H N)) := mul_le_mul_of_nonneg_left sum (by positivity)
    _ = ((3*C)*((N.size:ℝ)+1)^degree)*exp (mid*H N) := by ring
    _ ≤ exp (half*H N)*exp (mid*H N) := mul_le_mul_of_nonneg_right factor (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; dsimp only [mid,half]; ring

theorem false_pass_bill (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (stark : LPPStarkGeometry.Proposition42) (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) :
    ∀ᶠ N : ℕ in atTop,∀ pos : 0<N,NativeLiteralPrimeTest.test N=false →
      ¬BitInput.admissible N →∀ base clock : ℝ,0≤clock →∀ cost : List Bool→ℝ,
      (∀ w,cost w≤base+clock*miss ((PrintedSmallFactorNativeStages.readInput rh grh N pos w).bind
        (fun z => z.1))) → uniform (wordBits N) cost≤base+clock*(2*(N.size:ℝ)/(2^(128*N.size):ℝ)) := by
  filter_upwards [native_miss rh grh stark picard geometry] with N small
  intro pos test inad base clock cp cost charged
  calc
    _ ≤ uniform (wordBits N) (fun w=>base+clock*miss
        ((PrintedSmallFactorNativeStages.readInput rh grh N pos w).bind (fun z => z.1))) :=
      BitEpochCostBudget.uniform_mono _ _ _ charged
    _ = _ := BitEpochCostBudget.uniform_linear _ base clock _
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (small pos test inad) cp) base

end BitEpochCostPreliminary

set_option linter.hashCommand false in
#print axioms BitEpochCostPreliminary.native_miss
set_option linter.hashCommand false in
#print axioms BitEpochCostPreliminary.repriced
set_option linter.hashCommand false in
#print axioms BitEpochCostPreliminary.false_pass_bill
