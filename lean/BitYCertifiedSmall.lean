module

public import BitYProbeCountPrimeCode
public import BitYCertified

@[expose] public section

/-! Small-factor extraction and the guarded trial loop. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

noncomputable def YPrograms.code.NativePrimeInstructionClock.meteredTest : BitXCode.T :=
  BitYProbeCount.clockCode

open BitXCode in
theorem YPrograms.correct.NativePrimeInstructionClock.meteredTest (ρ : T) :
    Realizes (Arrow RN (fun _ => Arrow RN (fun _ => RP RB RN)))
      NativePrimeInstructionClock.meteredTest YPrograms.code.NativePrimeInstructionClock.meteredTest ρ :=
  BitYProbeCount.meteredTest_rule ρ

run_meta do YCompile.certify [
  ``SmallPart.extract,
  ``BitAuxiliaryPaidReport.factors,
  ``BitScreenArithmeticGenusPrefix.run]

#print axioms YPrograms.correct.SmallPart.extract
#print axioms YPrograms.correct.BitAuxiliaryPaidReport.factors
#print axioms YPrograms.correct.BitScreenArithmeticGenusPrefix.run
