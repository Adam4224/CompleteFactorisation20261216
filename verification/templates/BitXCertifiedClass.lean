module

public import BitXCertifiedRoots

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``KalaiBinaryClassCursor.accepted,
  ``BitPrivateInitializedSlot.caps]

#print axioms XPrograms.correct.KalaiBinaryClassCursor.accepted
#print axioms XPrograms.correct.BitPrivateInitializedSlot.caps
