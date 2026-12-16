module

public import BitXCertifiedArchive

@[expose] public section

/-! The two ordered seed programs and the numerical setup callbacks. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitOrderedBaseSeed.mainSeed,
  ``BitOrderedBaseSeed.auxiliarySeed,
  ``BitNumericalSetupCursor.run,
  ``RoughSourcedProbeCursor.data,
  ``BitChargedSetup.charged,
  ``BitIntegerProbeCursor.numbers]

#print axioms XPrograms.correct.BitOrderedBaseSeed.mainSeed
#print axioms XPrograms.correct.BitOrderedBaseSeed.auxiliarySeed
#print axioms XPrograms.correct.BitNumericalSetupCursor.run
#print axioms XPrograms.correct.RoughSourcedProbeCursor.data
#print axioms XPrograms.correct.BitChargedSetup.charged
#print axioms XPrograms.correct.BitIntegerProbeCursor.numbers
