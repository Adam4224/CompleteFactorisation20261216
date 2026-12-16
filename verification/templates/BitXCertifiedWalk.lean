module

public import BitXCertifiedSource

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitPrivatePaidScreen.paidWalk,
  ``BitScreenArithmeticNativeGate.run]

#print axioms XPrograms.correct.BitPrivatePaidScreen.paidWalk
#print axioms XPrograms.correct.BitScreenArithmeticNativeGate.run
