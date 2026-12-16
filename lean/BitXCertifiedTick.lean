module

public import BitXCertifiedStep

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do XCompile.certify [
  ``BitCantorBudgetedTrial.tick,
  ``BitCantorBudgetedTrial.allowance]

#print axioms XPrograms.correct.BitCantorBudgetedTrial.tick
#print axioms XPrograms.correct.BitCantorBudgetedTrial.allowance
