module

public import BitYCertifiedPublic

@[expose] public section

/-! Local root counts, selector programs, exact coins and root combination. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``KalaiLocalRootCRT.run]

#print axioms YPrograms.correct.KalaiLocalRootCRT.run
