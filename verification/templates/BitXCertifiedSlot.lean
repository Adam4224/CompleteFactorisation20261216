module

public import BitXCertifiedClass

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitPrivateSinglePrime.single,
  ``BitPrivateNumberSchedule.top,
  ``BitPrivateNumberSchedule.schedule,
  ``BitPrivateSlotInput.slotInput]

#print axioms XPrograms.correct.BitPrivateSinglePrime.single
#print axioms XPrograms.correct.BitPrivateNumberSchedule.top
#print axioms XPrograms.correct.BitPrivateNumberSchedule.schedule
#print axioms XPrograms.correct.BitPrivateSlotInput.slotInput
