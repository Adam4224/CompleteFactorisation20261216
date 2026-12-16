module

public import BitYFamilyInvoke

@[expose] public section

/-! The family calling convention used by the charged setup. -/
open BitXCode BitYFamily BitYProbeCount
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

noncomputable def YPrograms.code.BitProbePaidCursor.family : T := code reportProgram

theorem YPrograms.correct.BitProbePaidCursor.family (ρ : T) :
    Realizes RFamily (@BitProbePaidCursor.family) YPrograms.code.BitProbePaidCursor.family ρ :=
  rule YPrograms.correct.BitProbePaidCursor.report ρ

set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitProbePaidCursor.family
