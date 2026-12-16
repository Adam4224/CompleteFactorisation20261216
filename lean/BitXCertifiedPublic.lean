module

public import BitXCertifiedSetup
import all BitMountColumns
import all BitPublicResidentField
import all BitPublicResidentHandoff
import all BitPublicFinalCursor

@[expose] public section

/-! Public pivot draws, sparse solution, reconstruction and terminal result. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitXUncut.readPublic,
  ``BitXUncut.finish]

#print axioms XPrograms.correct.BitXUncut.readPublic
#print axioms XPrograms.correct.BitXUncut.finish
