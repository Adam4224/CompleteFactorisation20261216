module

public import BitYCertifiedGaussian
public import BitYCertifiedAffine
public import BitYRowsCompiler
public import BitYCertifiedMount

@[expose] public section

/-! Transport the strong lookup property through the real packet parser,
the auxiliary pool and combination with the main record. -/
open BitXCode BitYSetup.Field
set_option maxHeartbeats 40000000
set_option maxRecDepth 26000

noncomputable def YPrograms.code.StrongRows.BitNumericalFieldSetup.finish :=
  BitYSetup.Field.finish Guard.program

theorem YPrograms.correct.StrongRows.BitNumericalFieldSetup.finish (ρ : T) :
    Realizes (FinishR Strong) (@BitNumericalFieldSetup.finish)
      YPrograms.code.StrongRows.BitNumericalFieldSetup.finish ρ :=
  priced Guard.realizes ρ

run_meta do YRowsCompile.certify [``BitNumericalSetupCursor.run]

#print axioms YPrograms.correct.StrongRows.BitNumericalSetupCursor.run
