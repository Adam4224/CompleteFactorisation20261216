module

public import BitYPublicPlan
public import BitYCertifiedSetup

@[expose] public section

set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
run_meta do YCompile.certify [``BitYPublic.Plan.prepare]
#print axioms YPrograms.correct.BitYPublic.Plan.prepare
