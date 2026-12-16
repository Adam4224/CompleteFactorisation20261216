module

public import BitXCertifiedSmall

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitCantorDenseEuclid.euclid,
  ``BitCantorDenseSetup.setup]

#print axioms XPrograms.correct.BitCantorDenseEuclid.euclid
#print axioms XPrograms.correct.BitCantorDenseSetup.setup
