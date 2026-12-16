module

public import BitYCertifiedTick
public import BitYPreTrialAdapter

@[expose] public section

/-! The metered trial evaluates the validated scan on the supplied allowance. -/
noncomputable def YPrograms.code.BitCantorBudgetedTrial.execute : BitXCode.T :=
  BitYPre.executeCode

open BitXCode in
theorem YPrograms.correct.BitCantorBudgetedTrial.execute (ρ : T) :
    Realizes BitYPre.ExecuteRel BitCantorBudgetedTrial.execute
      YPrograms.code.BitCantorBudgetedTrial.execute ρ :=
  BitYPre.execute_rule ρ

#print axioms YPrograms.correct.BitCantorBudgetedTrial.execute
