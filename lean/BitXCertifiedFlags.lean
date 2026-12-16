module

public import BitXCertifiedFamily

@[expose] public section

/-! Emission and parity preparation of the public rows. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitFlagRows.flags]

#print axioms XPrograms.correct.BitFlagRows.flags
