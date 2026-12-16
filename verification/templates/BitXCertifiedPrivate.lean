module

public import BitXCertifiedScreen

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitPrivateCapture.run]

#print axioms XPrograms.correct.BitPrivateCapture.run
