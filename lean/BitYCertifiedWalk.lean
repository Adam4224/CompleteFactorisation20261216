module

public import BitYCertifiedSource

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``BitPrivatePaidScreen.paidWalk,
  ``BitScreenArithmeticNativeGate.run]

#print axioms YPrograms.correct.BitPrivatePaidScreen.paidWalk
#print axioms YPrograms.correct.BitScreenArithmeticNativeGate.run
