module

public import BitXCertifiedFlags

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitMountArchive.mount,
  ``BitFlagMountedCall.tariff]

#print axioms XPrograms.correct.BitMountArchive.mount
#print axioms XPrograms.correct.BitFlagMountedCall.tariff
