module

public import BitXCertifiedPrivate

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitPrivatePaidPublic.capture,
  ``BitXUncut.continued]

#print axioms XPrograms.correct.BitPrivatePaidPublic.capture
#print axioms XPrograms.correct.BitXUncut.continued
