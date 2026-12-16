module

public import BitXCertifiedMount

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitSparsePaidKrylov.observe,
  ``BitSparsePaidKrylov.replay]

#print axioms XPrograms.correct.BitSparsePaidKrylov.observe
#print axioms XPrograms.correct.BitSparsePaidKrylov.replay
