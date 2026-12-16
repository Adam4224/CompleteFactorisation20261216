module

public import BitYFlagArchive
public import BitYCertifiedSparse
import all BitMountColumns

@[expose] public section

/-! Build the two sparse orientations from the reached rows and run the solver on the actual suffix. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

noncomputable def YPrograms.code.BitXUncut.archive : BitXCode.T :=
  BitYFlag.archiveCode

theorem YPrograms.correct.BitXUncut.archive (ρ : BitXCode.T) :
    BitXCode.Realizes BitYFlag.ArchiveRel (@BitXUncut.archive)
      YPrograms.code.BitXUncut.archive ρ :=
  BitYFlag.archive_rule ρ

run_meta do YCompile.certify [
  ``BitFlagMountedCall.build,
  ``BitXUncut.archive]

#print axioms YPrograms.correct.BitFlagMountedCall.build
#print axioms YPrograms.correct.BitXUncut.archive
