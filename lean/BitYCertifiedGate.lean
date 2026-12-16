module

public import BitYPrivateGateMounted
public import BitYCertifiedWalk

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

noncomputable def YPrograms.code.BitPrivatePaidScreen.gate :=
  BitYPrivate.countedGateCode

theorem YPrograms.correct.BitPrivatePaidScreen.gate (ρ : BitXCode.T) :
    BitXCode.Realizes BitYPrivate.PaidGateRel BitPrivatePaidScreen.gate
      YPrograms.code.BitPrivatePaidScreen.gate ρ :=
  BitYPrivate.counted_gate_rule ρ

run_meta do YCompile.certify [
  ``BitPrivatePaidScreen.gate]

#print axioms YPrograms.correct.BitPrivatePaidScreen.gate
