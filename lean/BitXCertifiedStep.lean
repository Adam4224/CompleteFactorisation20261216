module

public import BitXCertifiedEuclid

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitCantorDenseStep.addPoint]

#print axioms XPrograms.correct.BitCantorDenseStep.addPoint
