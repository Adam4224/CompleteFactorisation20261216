module

public import BitYCertifiedSmall

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``BitCantorDenseEuclid.euclid,
  ``BitCantorDenseSetup.setup]

#print axioms YPrograms.correct.BitCantorDenseEuclid.euclid
#print axioms YPrograms.correct.BitCantorDenseSetup.setup
