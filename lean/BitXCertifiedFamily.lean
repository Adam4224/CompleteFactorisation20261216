module

public import BitXCertifiedProbe
import all BitProbePackedReader

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitProbePaidCursor.family]

#print axioms XPrograms.correct.BitProbePaidCursor.family
