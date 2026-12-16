module

public import BitXCertifiedSlot

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitPrivateSlotInput.sourceInput]

#print axioms XPrograms.correct.BitPrivateSlotInput.sourceInput
