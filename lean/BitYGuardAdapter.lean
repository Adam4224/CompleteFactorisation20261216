module

public import BitYUniform
public import BitYScale

@[expose] public section

/-! Install counted arithmetic for the public guard, both degrees, heights,
and the scales needed when the guard succeeds. -/
open BitXCode BitYSeed
noncomputable section

theorem BitYSeed.fast_mainDegree : Unary BitSeedSelection.IntegerSchedule.mainDegree :=
  (main natural).fast

def YPrograms.code.BitSeedSelection.IntegerSchedule.mainDegree : T :=
  unary fast_mainDegree

theorem YPrograms.correct.BitSeedSelection.IntegerSchedule.mainDegree (ρ : T) :
    Realizes (Arrow RN fun _ => RN) BitSeedSelection.IntegerSchedule.mainDegree
      YPrograms.code.BitSeedSelection.IntegerSchedule.mainDegree ρ :=
  unary_rule fast_mainDegree ρ

theorem BitYSeed.fast_auxiliaryDegree : Binary (fun k N => num (BitSeedSelection.IntegerSchedule.auxiliaryDegree k N)) :=
  (aux firstArg.num firstArg.small secondArg).fast

def YPrograms.code.BitSeedSelection.IntegerSchedule.auxiliaryDegree : T :=
  binary fast_auxiliaryDegree

theorem YPrograms.correct.BitSeedSelection.IntegerSchedule.auxiliaryDegree (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => RN) BitSeedSelection.IntegerSchedule.auxiliaryDegree
      YPrograms.code.BitSeedSelection.IntegerSchedule.auxiliaryDegree ρ :=
  binary_rule (f:=_root_.BitSeedSelection.IntegerSchedule.auxiliaryDegree) (R:=RN) fast_auxiliaryDegree (fun _ _ => rfl) ρ

theorem BitYSeed.fast_mainHeight : Unary BitSeedSelection.IntegerSchedule.mainHeight :=
  (mainSize natural).fast

def YPrograms.code.BitSeedSelection.IntegerSchedule.mainHeight : T :=
  unary fast_mainHeight

theorem YPrograms.correct.BitSeedSelection.IntegerSchedule.mainHeight (ρ : T) :
    Realizes (Arrow RN fun _ => RN) BitSeedSelection.IntegerSchedule.mainHeight
      YPrograms.code.BitSeedSelection.IntegerSchedule.mainHeight ρ :=
  unary_rule fast_mainHeight ρ

theorem BitYSeed.fast_auxiliaryHeight : Binary (fun k N => num (BitSeedSelection.IntegerSchedule.auxiliaryHeight k N)) :=
  (auxSize firstArg.num firstArg.small secondArg).fast

def YPrograms.code.BitSeedSelection.IntegerSchedule.auxiliaryHeight : T :=
  binary fast_auxiliaryHeight

theorem YPrograms.correct.BitSeedSelection.IntegerSchedule.auxiliaryHeight (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => RN) BitSeedSelection.IntegerSchedule.auxiliaryHeight
      YPrograms.code.BitSeedSelection.IntegerSchedule.auxiliaryHeight ρ :=
  binary_rule (f:=_root_.BitSeedSelection.IntegerSchedule.auxiliaryHeight) (R:=RN) fast_auxiliaryHeight (fun _ _ => rfl) ρ

theorem BitYSeed.fast_mainTime : Unary BitSeedSelection.IntegerSchedule.mainTime :=
  ((time natural).num).fast

def YPrograms.code.BitSeedSelection.IntegerSchedule.mainTime : T :=
  unary fast_mainTime

theorem YPrograms.correct.BitSeedSelection.IntegerSchedule.mainTime (ρ : T) :
    Realizes (Arrow RN fun _ => RN) BitSeedSelection.IntegerSchedule.mainTime
      YPrograms.code.BitSeedSelection.IntegerSchedule.mainTime ρ :=
  unary_rule fast_mainTime ρ

theorem BitYSeed.fast_mainTop : Unary BitSeedSelection.IntegerSchedule.mainTop :=
  ((top natural).num).fast

def YPrograms.code.BitSeedSelection.IntegerSchedule.mainTop : T :=
  unary fast_mainTop

theorem YPrograms.correct.BitSeedSelection.IntegerSchedule.mainTop (ρ : T) :
    Realizes (Arrow RN fun _ => RN) BitSeedSelection.IntegerSchedule.mainTop
      YPrograms.code.BitSeedSelection.IntegerSchedule.mainTop ρ :=
  unary_rule fast_mainTop ρ

theorem BitYSeed.fast_ceilSqrt : Unary BitSeedSelection.IntegerSchedule.ceilSqrt :=
  (root natural).fast

def YPrograms.code.BitSeedSelection.IntegerSchedule.ceilSqrt : T :=
  unary fast_ceilSqrt

theorem YPrograms.correct.BitSeedSelection.IntegerSchedule.ceilSqrt (ρ : T) :
    Realizes (Arrow RN fun _ => RN) BitSeedSelection.IntegerSchedule.ceilSqrt
      YPrograms.code.BitSeedSelection.IntegerSchedule.ceilSqrt ρ :=
  unary_rule fast_ceilSqrt ρ

theorem BitYSeed.fast_mainWidth : Unary BitSeedSelection.IntegerSchedule.mainWidth :=
  (width natural).fast

def YPrograms.code.BitSeedSelection.IntegerSchedule.mainWidth : T :=
  unary fast_mainWidth

theorem YPrograms.correct.BitSeedSelection.IntegerSchedule.mainWidth (ρ : T) :
    Realizes (Arrow RN fun _ => RN) BitSeedSelection.IntegerSchedule.mainWidth
      YPrograms.code.BitSeedSelection.IntegerSchedule.mainWidth ρ :=
  unary_rule fast_mainWidth ρ

theorem BitYSeed.fast_auxiliaryWidth : Unary BitSeedSelection.IntegerSchedule.auxiliaryWidth :=
  (auxWidth natural).fast

def YPrograms.code.BitSeedSelection.IntegerSchedule.auxiliaryWidth : T :=
  unary fast_auxiliaryWidth

theorem YPrograms.correct.BitSeedSelection.IntegerSchedule.auxiliaryWidth (ρ : T) :
    Realizes (Arrow RN fun _ => RN) BitSeedSelection.IntegerSchedule.auxiliaryWidth
      YPrograms.code.BitSeedSelection.IntegerSchedule.auxiliaryWidth ρ :=
  unary_rule fast_auxiliaryWidth ρ

theorem BitYSeed.fast_beta : Binary (fun k N => num (BitNumericalSetupCursor.beta k N)) :=
  ((betaCost firstArg secondArg).num).fast

def YPrograms.code.BitNumericalSetupCursor.beta : T :=
  binary fast_beta

theorem YPrograms.correct.BitNumericalSetupCursor.beta (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => RN) BitNumericalSetupCursor.beta
      YPrograms.code.BitNumericalSetupCursor.beta ρ :=
  binary_rule (f:=_root_.BitNumericalSetupCursor.beta) (R:=RN) fast_beta (fun _ _ => rfl) ρ

theorem BitYSeed.fast_mainScale : Binary (fun k N => num (BitNumericalSetupCursor.mainScale k N)) :=
  (mainScaleCost firstArg secondArg).fast

def YPrograms.code.BitNumericalSetupCursor.mainScale : T :=
  binary fast_mainScale

theorem YPrograms.correct.BitNumericalSetupCursor.mainScale (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => RN) BitNumericalSetupCursor.mainScale
      YPrograms.code.BitNumericalSetupCursor.mainScale ρ :=
  binary_rule (f:=_root_.BitNumericalSetupCursor.mainScale) (R:=RN) fast_mainScale (fun _ _ => rfl) ρ

theorem BitYSeed.fast_auxScale : Unary BitNumericalSetupCursor.auxScale :=
  (auxScaleCost natural).fast

def YPrograms.code.BitNumericalSetupCursor.auxScale : T :=
  unary fast_auxScale

theorem YPrograms.correct.BitNumericalSetupCursor.auxScale (ρ : T) :
    Realizes (Arrow RN fun _ => RN) BitNumericalSetupCursor.auxScale
      YPrograms.code.BitNumericalSetupCursor.auxScale ρ :=
  unary_rule fast_auxScale ρ

theorem BitYSeed.fast_guard : Binary (fun k N => T.bit (BitPublicAttempt.guard k N)) :=
  guardFast firstArg secondArg

def YPrograms.code.BitPublicAttempt.guard : T :=
  binary fast_guard

theorem YPrograms.correct.BitPublicAttempt.guard (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => RB) BitPublicAttempt.guard
      YPrograms.code.BitPublicAttempt.guard ρ :=
  binary_rule (f:=_root_.BitPublicAttempt.guard) (R:=RB) fast_guard (fun _ _ => rfl) ρ

end

set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitPublicAttempt.guard
set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitNumericalSetupCursor.mainScale
