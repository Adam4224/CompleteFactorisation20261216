module

public import BitYCertifiedEuclid

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``BitCantorDenseStep.addPoint]

#print axioms YPrograms.correct.BitCantorDenseStep.addPoint
