module

public import BitYFamilyAdapter
public import BitYCertifiedProbe
import all BitProbePackedReader

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``BitProbePaidCursor.family]

#print axioms YPrograms.correct.BitProbePaidCursor.family

/-- The installed closure uses the priced report, including its actual capture. -/
theorem BitYFamily.installed_report :
    YPrograms.code.BitProbePaidCursor.family = BitYFamily.code BitYProbeCount.reportCode := by
  rfl
#print axioms BitYFamily.installed_report
