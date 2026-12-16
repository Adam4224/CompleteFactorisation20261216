module

public import BitXCertifiedWalk

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitPrivatePaidScreen.gate]

#print axioms XPrograms.correct.BitPrivatePaidScreen.gate
