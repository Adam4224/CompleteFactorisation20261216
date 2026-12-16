module

public import BitYCertifiedSlot
public import BitYSourceSingle

@[expose] public section

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

noncomputable def YPrograms.code.BitYSource.single := BitYSource.singleCode

theorem YPrograms.correct.BitYSource.single (ρ : BitXCode.T) :
    BitXCode.Realizes BitYSource.SingleRule (@BitYSource.single) YPrograms.code.BitYSource.single ρ :=
  BitYSource.single_rule ρ

#print axioms YPrograms.correct.BitYSource.single

noncomputable def YPrograms.code.BitYSource.source := BitYSource.code

theorem YPrograms.correct.BitYSource.source (ρ : BitXCode.T) :
    BitXCode.Realizes BitYSource.Rule (@BitYSource.source) YPrograms.code.BitYSource.source ρ :=
  BitYSource.rule ρ

#print axioms YPrograms.correct.BitYSource.source
