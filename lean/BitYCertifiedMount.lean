module

public import BitYCertifiedFlags

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``BitMountArchive.mount,
  ``BitFlagMountedCall.tariff]

#print axioms YPrograms.correct.BitMountArchive.mount
#print axioms YPrograms.correct.BitFlagMountedCall.tariff
