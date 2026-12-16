module

public import BitYCertifiedPrivate

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``BitPrivatePaidPublic.capture,
  ``BitXUncut.continued]

#print axioms YPrograms.correct.BitPrivatePaidPublic.capture
#print axioms YPrograms.correct.BitXUncut.continued
