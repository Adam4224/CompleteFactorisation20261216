module

public import BitYCertifiedCantor

@[expose] public section

/-! The complete preliminary branch, including its actual cursor result. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``BitDirectJoinedPaidAttempt.pre]

#print axioms YPrograms.correct.BitDirectJoinedPaidAttempt.pre
