module

public import BitYPreAddAdapter
public import BitYCertifiedStep

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

noncomputable def YPrograms.code.BitCantorDenseScalar.power : BitXCode.T :=
  BitYPre.pricedScalarCode

theorem YPrograms.correct.BitCantorDenseScalar.power (ρ : BitXCode.T) :
    BitXCode.Realizes BitYPre.ScalarRel (@BitCantorDenseScalar.power)
      YPrograms.code.BitCantorDenseScalar.power ρ :=
  BitYPre.priced_scalar_rule ρ

#print axioms YPrograms.correct.BitCantorDenseScalar.power

run_meta do YCompile.certify [
  ``BitCantorBudgetedTrial.tick,
  ``BitCantorBudgetedTrial.allowance]

#print axioms YPrograms.correct.BitCantorBudgetedTrial.tick
#print axioms YPrograms.correct.BitCantorBudgetedTrial.allowance
