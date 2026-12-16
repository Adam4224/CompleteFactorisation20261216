module

public import BitXCertifiedSparse
import all BitMountColumns

@[expose] public section

/-! Build the two sparse orientations from the reached rows and run the solver on the actual suffix. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitFlagMountedCall.build,
  ``BitXUncut.archive]

#print axioms XPrograms.correct.BitFlagMountedCall.build
#print axioms XPrograms.correct.BitXUncut.archive
