module

public import BitPrivateSupportedSlot
public import BitScreenArithmeticCutoffs
public import Batteries.Tactic.OpenPrivate
import all BitSeedSelection

@[expose] public section

/-! Evaluate the late private schedule using integer and rational
operations on the input, including the k-dependent rounded recurrence. -/
namespace BitPrivateNumberSchedule

open BitSeedSelection.IntegerSchedule (mainDegree mainHeight mainTime mainTop ceilSqrt auxiliaryDigit baseDenominator)
open FifthIncomingNormalization (M y)
open LateInternalGeometry (lower upper cut)
open private mainTime_eq mainLevel_eq auxiliaryDigit_eq ceilCast from BitSeedSelection
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

def baseRat (k : ℕ) : ℚ := (auxiliaryDigit k : ℚ)/baseDenominator k
def baseBits (k N : ℕ) : ℕ := ⌈baseRat k*mainTime N/(83/100)⌉₊
def reserve (k : ℕ) : ℚ := LateInternalCounterQuotas.reserveQ k
def interior (k : ℕ) : ℚ := (1+(5001/10000)/(359/415))*(83/100:ℚ)⁻¹^3+reserve k
def high (N e : ℕ) : Bool := decide (ceilSqrt (mainDegree N)*mainTime N < e)
def proposed (k N e : ℕ) (theta : ℚ) : ℕ :=
  max (baseBits k N) ⌈((5001/10000:ℚ)*e+(5099/10000:ℚ)*baseBits k N+interior k*mainTime N)/theta⌉₊
def step (k N e : ℕ) : ℕ := if high N e then proposed k N e (61/50) else proposed k N e (69/20)

def level (k N : ℕ) : ℕ → ℕ
  | 0 => mainTop N
  | j+1 => step k N (level k N j)

def width (k N e : ℕ) : ℕ := 2^FifthWindowCase.boxBits e (baseBits k N)
def rational (N : ℕ) : ℕ := 2^⌈(1024:ℚ)*mainTime N/(83/100)⌉₊
def inverse (N : ℕ) (c : ℚ) : ℕ := 2^⌈c*(mainTime N:ℚ)⌉₊

private theorem base_value (k : ℕ) : (baseRat k:ℝ) = LateAuxiliarySchedule.base k := by
  rw [baseRat, auxiliaryDigit_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rfl

theorem base_bits {N : ℕ} (pos : 0 < N) (k : ℕ) : baseBits k N = lower k N := by
  change baseBits k N = NativeLateMainSchedule.baseBits k N
  unfold baseBits
  rw [NativeLateMainSchedule.baseFormula, ←ceilCast, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    mainTime_eq pos, base_value]
  norm_num

theorem high_iff {N : ℕ} (pos : 0 < N) (e : ℕ) :
    high N e = true ↔ MainInternalRationalOddsScale.high N e := by
  rw [high, decide_eq_true_iff, BitSeedSelection.IntegerSchedule.ceilSqrt_eq,
    BitSeedSelection.IntegerSchedule.mainDegree_eq pos, mainTime_eq pos]
  rfl

private theorem interior_value (k : ℕ) : (interior k:ℝ) = NativeLateMainSchedule.interior k := by
  norm_num [interior, NativeLateMainSchedule.interior, reserve, LateInternalCounterQuotas.reserveCast]

theorem proposed_eq {N : ℕ} (pos : 0 < N) (k e : ℕ) (theta : ℚ) :
    proposed k N e theta = NativeLateMainSchedule.step k N e (theta:ℝ) := by
  unfold proposed NativeLateMainSchedule.step NativeLateMainSchedule.proposal
  rw [base_bits pos, ←ceilCast, Rat.cast_div, Rat.cast_add, Rat.cast_add, Rat.cast_mul,
    Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast,
    mainTime_eq pos, interior_value]
  norm_num

theorem step_eq {N : ℕ} (pos : 0 < N) (k e : ℕ) : step k N e = cut k N e := by
  have same : MainInternalRationalOddsScale.high N e ↔
      ⌈Real.sqrt (FifthWindowCase.mainDegree N : ℝ)⌉₊ * FifthWindowCase.timeBits N < e := Iff.rfl
  change step k N e = NativeLateMainSchedule.nextBits k N e
  unfold step NativeLateMainSchedule.nextBits NativeLateMainSchedule.theta
  by_cases hi : MainInternalRationalOddsScale.high N e
  · simp only [if_pos ((high_iff pos e).mpr hi), if_pos (same.mp hi), proposed_eq pos,
      Rat.cast_div, Rat.cast_ofNat]
  · have no := fun yes => hi ((high_iff pos e).mp yes)
    simp only [if_neg no, if_neg (fun yes => hi (same.mpr yes)), proposed_eq pos,
      Rat.cast_div, Rat.cast_ofNat]

theorem level_eq {N : ℕ} (pos : 0 < N) (k j : ℕ) : level k N j = NativeLateMainSchedule.levelBits k N j := by
  induction j with
  | zero => exact mainLevel_eq pos 0
  | succ j ih => simp only [level, NativeLateMainSchedule.levelBits, ih, step_eq pos]

theorem width_eq {N : ℕ} (pos : 0 < N) (k e : ℕ) : width k N e = NativeLateMainSchedule.width k N e := by
  simp only [width, NativeLateMainSchedule.width, NativeLateMainSchedule.widthBits, base_bits pos]

theorem rational_eq {N : ℕ} (pos : 0 < N) : rational N = y N := by
  unfold rational FifthIncomingNormalization.y FifthOwnRationalPopulation.rationalCutoff
    FifthOwnRationalPopulation.rationalBits
  rw [←ceilCast, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, mainTime_eq pos]
  norm_num

theorem inverse_eq {N : ℕ} (pos : 0 < N) (c : ℚ) : inverse N c = MainInternalCleanQuotas.quota N c := by
  simp only [inverse, MainInternalCleanQuotas.quota, mainTime_eq pos]

open FifthPrintedStoppedSource (rawFromInverse)
open LateInternalCounterQuotas (rawHi rawLo algHi algLo)

def frame (k N e : ℕ) : BitPrivateInternalInput.Params :=
  let isHigh := high N e
  let repeats := FifthPrintedRawQuota.repeats N
  ⟨mainHeight N, width k N e, rational N, baseBits k N, level k N 1,
    step k N e, isHigh, N.size+1,
    rawFromInverse (inverse N (if isHigh then rawHi k else rawLo k)) N,
    4096*inverse N (if isHigh then algHi k else algLo k)*repeats, 128*repeats⟩

theorem frame_eq {N : ℕ} (pos : 0 < N) (k e : ℕ) :
    frame k N e = BitPrivateInternalInput.reference k N e := by
  classical
  by_cases hi : MainInternalRationalOddsScale.high N e
  · simp only [frame, BitPrivateInternalInput.reference,
      BitSeedSelection.IntegerSchedule.mainHeight_eq pos, width_eq pos, rational_eq pos, base_bits pos,
      level_eq pos, step_eq pos, (high_iff pos e).mpr hi, if_true, decide_eq_true hi, inverse_eq pos,
      LateInternalStopped.childrenRoom, LateInternalStopped.rawCount, LateInternalStopped.algCount,
      LateInternalStopped.candCount, LateInternalCounterQuotas.raw, LateInternalCounterQuotas.alg, if_pos hi]
  · have no : high N e = false := Bool.eq_false_iff.mpr (fun h => hi ((high_iff pos e).mp h))
    simp only [frame, BitPrivateInternalInput.reference,
      BitSeedSelection.IntegerSchedule.mainHeight_eq pos, width_eq pos, rational_eq pos, base_bits pos,
      level_eq pos, step_eq pos, no, Bool.false_eq_true, if_false, decide_eq_false hi, inverse_eq pos,
      LateInternalStopped.childrenRoom, LateInternalStopped.rawCount, LateInternalStopped.algCount,
      LateInternalStopped.candCount, LateInternalCounterQuotas.raw, LateInternalCounterQuotas.alg, if_neg hi]

def schedule (k N : ℕ) : BitPrivateRecursiveInput.Schedule :=
  ⟨baseBits k N, level k N 1, fun j => let e := level k N j; ⟨e,frame k N e⟩⟩

theorem schedule_eq {N : ℕ} (pos : 0 < N) (k : ℕ) :
    schedule k N = BitPrivateRecursiveInput.reference k N := by
  simp only [schedule, BitPrivateRecursiveInput.reference, base_bits pos, level_eq pos, frame_eq pos]

def top (k N : ℕ) (i : Fin 5) : BitPrivateTopInput.Params :=
  let route := MainRoutedSchedule.route i
  let next := level k N (route+1)
  let z := reserve k
  let repeats := FifthPrintedRawQuota.repeats N
  ⟨mainHeight N, width k N (level k N route), rational N, 2^baseBits k N, 2^next,
    rawFromInverse (inverse N (FifthPrintedRawQuota.high z)) N,
    4096*inverse N (FifthPrintedRawQuota.theta/3+z)*repeats, 128*repeats⟩

theorem top_eq {N : ℕ} (pos : 0 < N) (k : ℕ) (i : Fin 5) :
    top k N i = BitPrivateTopInput.reference k N i := by
  simp only [top, BitPrivateTopInput.reference, BitSeedSelection.IntegerSchedule.mainHeight_eq pos,
    level_eq pos, width_eq pos, rational_eq pos, base_bits pos, NativeLateMainSchedule.terminal,
    LatePrivateCutoffs.base_eq, NativeLateMainSchedule.sourceWidth, NativeLateMainSchedule.childCeiling,
    inverse, mainTime_eq pos, reserve, LateInternalCounterQuotas.reserveQ, LatePrivateCutoffs.zetaQ,
    FifthPrintedStoppedSource.rawInverse, FifthPrintedStoppedSource.algebraicInverse,
    RoutedSourceTransaction.algebraicCap, RoutedSourceTransaction.candidateCap]

open FairStoppedSuffix FairStoppedSuffix.Reader
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
open PrivateWordProduct (Records)

def run {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0 < N)
    (genus : BitScreenArithmeticGenusPrefix.Trial) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (caps : Caps) (used : Counts) (a : ℕ) :
    SmallFactorStreamedTrials.Input (SlotReply N Records) :=
  BitPrivateSlotInput.run (k:=k) rh grh pos Q r caps genus
    (BitPrivateSinglePrime.single rh grh genus N Q r (top k N) (schedule k N) f xs bad) used a

theorem run_eq {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0 < N)
    (genus : BitScreenArithmeticGenusPrefix.Trial) (law : BitScreenArithmeticGenusPrefix.ExactTrial genus)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ)
    (caps : Caps) (used : Counts) (a b : ℕ) (ready : BitPrivateRecursiveInput.FieldReady k N Q r) :
    run (k:=k) (Q:=Q) (r:=r) rh grh pos genus f xs bad caps used a =
      (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps b used a).read := by
  have all : top k N = BitPrivateTopInput.reference k N := funext (top_eq pos k)
  rw [run, all, schedule_eq pos]
  exact BitPrivateSupportedSlot.run_eq rh grh pos f xs bad C d caps genus law ready b used a

end BitPrivateNumberSchedule

set_option linter.hashCommand false in
#print axioms BitPrivateNumberSchedule.run_eq
