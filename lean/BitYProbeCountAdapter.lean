module

public import BitYCertifiedProbe
public import BitYProbeCountProgram

@[expose] public section

/-! Install the metered field driver around the compiled report function. -/
open BitXCode
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

noncomputable def YPrograms.code.BitProbePaidCursor.field : T :=
  BitYProbeCount.fieldCode YPrograms.code.BitProbePaidCursor.report

theorem YPrograms.correct.BitProbePaidCursor.field (ρ : T) :
    Realizes BitYProbeCount.RField (@BitProbePaidCursor.field)
      YPrograms.code.BitProbePaidCursor.field ρ :=
  BitYProbeCount.field_realizes YPrograms.correct.BitProbePaidCursor.report ρ

set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitProbePaidCursor.field
