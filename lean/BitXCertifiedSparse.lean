module

public import BitXCertifiedKrylov

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitSparsePaidTrial.trial,
  ``BitSparsePaidMounted.solve]

#print axioms XPrograms.correct.BitSparsePaidTrial.trial
#print axioms XPrograms.correct.BitSparsePaidMounted.solve
