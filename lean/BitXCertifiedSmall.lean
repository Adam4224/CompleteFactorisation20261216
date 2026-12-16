module

public import BitXCertified

@[expose] public section

/-! Small-factor extraction and the guarded trial loop. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``SmallPart.extract,
  ``BitAuxiliaryPaidReport.factors,
  ``BitScreenArithmeticGenusPrefix.run]

#print axioms XPrograms.correct.SmallPart.extract
#print axioms XPrograms.correct.BitAuxiliaryPaidReport.factors
#print axioms XPrograms.correct.BitScreenArithmeticGenusPrefix.run
