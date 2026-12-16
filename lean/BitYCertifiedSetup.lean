module

public import BitYMetadata
public import BitYBinaryPoly
public import BitYCertifiedGaussian
public import BitYCertifiedAffine
public import BitYSetupRun
public import BitYSetupCharged
public import BitYDigitProgram
public import BitYCorrectionProgram
public import BitYCertifiedArchive

@[expose] public section

/-! The two ordered seed programs and the numerical setup callbacks. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

noncomputable def YPrograms.code.BitIntegerProbeCursor.numbers : BitXCode.T := BitYMetadata.code

open BitXCode in
theorem YPrograms.correct.BitIntegerProbeCursor.numbers (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun n =>
      Arrow (Arrow (RF (n+2+1)) fun _ => RI) fun _ =>
      Arrow RN fun _ obj => more (RI obj.bad)
        (more (RN obj.discriminant) (more (RN obj.height)
          (more (RN obj.precision) (more (RN obj.count) (more (RN obj.cap) fun _ => True))))))
      BitIntegerProbeCursor.numbers YPrograms.code.BitIntegerProbeCursor.numbers ρ :=
  BitYMetadata.numbers ρ

noncomputable def YPrograms.code.BitChargedSetup.charged := BitYSetup.program

open BitXCode in
theorem YPrograms.correct.BitChargedSetup.charged (ρ : T) :
    Realizes BitYSetup.RCharged (@BitChargedSetup.charged)
      YPrograms.code.BitChargedSetup.charged ρ := BitYSetup.charged rfl ρ

noncomputable def YPrograms.code.BitNumericalFieldSetup.run := BitYSetup.Field.Guard.program

open BitXCode in
theorem YPrograms.correct.BitNumericalFieldSetup.run (ρ : T) :
    Realizes BitYSetup.Field.RunR (@BitNumericalFieldSetup.run)
      YPrograms.code.BitNumericalFieldSetup.run ρ :=
  BitYSetup.Field.Guard.realizes ρ

#print axioms YPrograms.correct.BitNumericalFieldSetup.run

noncomputable def YPrograms.code.BitNumericalFieldSetup.finish :=
  BitYSetup.Field.finish YPrograms.code.BitNumericalFieldSetup.run

open BitXCode in
theorem YPrograms.correct.BitNumericalFieldSetup.finish (ρ : T) :
    Realizes (BitYSetup.Field.FinishR BitYSetup.Row) (@BitNumericalFieldSetup.finish)
      YPrograms.code.BitNumericalFieldSetup.finish ρ :=
  BitYSetup.Field.realizes YPrograms.correct.BitNumericalFieldSetup.run ρ

#print axioms YPrograms.correct.BitNumericalFieldSetup.finish

run_meta do YCompile.certify [
  ``BitOrderedBaseSeed.mainSeed,
  ``BitOrderedBaseSeed.auxiliarySeed,
  ``BitNumericalSetupCursor.run,
  ``RoughSourcedProbeCursor.data,
  ``BitChargedSetup.charged,
  ``BitIntegerProbeCursor.numbers]

#print axioms YPrograms.correct.BitOrderedBaseSeed.mainSeed
#print axioms YPrograms.correct.BitOrderedBaseSeed.auxiliarySeed
#print axioms YPrograms.correct.BitNumericalSetupCursor.run
#print axioms YPrograms.correct.RoughSourcedProbeCursor.data
#print axioms YPrograms.correct.BitChargedSetup.charged
#print axioms YPrograms.correct.BitIntegerProbeCursor.numbers
