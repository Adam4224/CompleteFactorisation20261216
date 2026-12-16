module

public import BitXCertifiedPre
import all BitProbePaidCursor

@[expose] public section

/-! Numerical probe report and the first rational draw. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitProbePaidCursor.report,
  ``BitNumericalRationalSetup.first]

#print axioms XPrograms.correct.BitProbePaidCursor.report
#print axioms XPrograms.correct.BitNumericalRationalSetup.first
