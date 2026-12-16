module

public import BitYAffineAdapter

@[expose] public section

/-! Both logical relations for the setup packet use this one reader. -/
noncomputable def YPrograms.code.BitNumericalRationalSetup.run := BitYAffine.program

open BitXCode in
theorem YPrograms.correct.BitNumericalRationalSetup.run (ρ : T) :
    Realizes BitYAffine.Relation (@BitNumericalRationalSetup.run)
      YPrograms.code.BitNumericalRationalSetup.run ρ :=
  BitYAffine.realizes ρ

#print axioms YPrograms.correct.BitNumericalRationalSetup.run
