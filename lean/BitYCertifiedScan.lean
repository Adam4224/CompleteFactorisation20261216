module

public import BitYCertifiedClass
public import BitYVisitUpdate
public import BitYScreenUpdate
public import BitYScreenReady
public import BitYScreenPass
public import BitYRetainPair

@[expose] public section

/-! Install the five fixed counters, exact interval decisions and state
update before compiling the private window scan. -/
set_option maxRecDepth 18000
set_option maxHeartbeats 40000000

noncomputable def YPrograms.code.MainPrivateScreenScan.bumpVisit := BitYVisit.code

theorem YPrograms.correct.MainPrivateScreenScan.bumpVisit (ρ : BitXCode.T) :
    BitXCode.Realizes BitYVisit.Rule (@MainPrivateScreenScan.bumpVisit) YPrograms.code.MainPrivateScreenScan.bumpVisit ρ :=
  BitYVisit.rule ρ

#print axioms YPrograms.correct.MainPrivateScreenScan.bumpVisit

noncomputable def YPrograms.code.BitLiteralWindowScan.update := BitYScreen.updateCode

theorem YPrograms.correct.BitLiteralWindowScan.update (ρ : BitXCode.T) :
    BitXCode.Realizes BitYScreen.UpdateRule (@BitLiteralWindowScan.update) YPrograms.code.BitLiteralWindowScan.update ρ :=
  BitYScreen.update_rule ρ

#print axioms YPrograms.correct.BitLiteralWindowScan.update

noncomputable def YPrograms.code.BitPrivateBandTest.passes := BitYScreen.passCode

theorem YPrograms.correct.BitPrivateBandTest.passes (ρ : BitXCode.T) :
    BitXCode.Realizes BitYScreen.PassRule (@BitPrivateBandTest.passes) YPrograms.code.BitPrivateBandTest.passes ρ :=
  BitYScreen.pass_rule ρ

#print axioms YPrograms.correct.BitPrivateBandTest.passes

noncomputable def YPrograms.code.BitPrivateBandTest.ready := BitYScreen.readyCode

theorem YPrograms.correct.BitPrivateBandTest.ready (ρ : BitXCode.T) :
    BitXCode.Realizes BitYScreen.ReadyRule (@BitPrivateBandTest.ready) YPrograms.code.BitPrivateBandTest.ready ρ :=
  BitYScreen.ready_rule ρ

#print axioms YPrograms.correct.BitPrivateBandTest.ready

noncomputable def YPrograms.code.PrivateCanonicalProduct.PairCode.reduce := BitYGauss.code

theorem YPrograms.correct.PrivateCanonicalProduct.PairCode.reduce (ρ : BitXCode.T) :
    BitXCode.Realizes BitYGauss.Rule (@PrivateCanonicalProduct.PairCode.reduce) YPrograms.code.PrivateCanonicalProduct.PairCode.reduce ρ :=
  BitYGauss.rule ρ

#print axioms YPrograms.correct.PrivateCanonicalProduct.PairCode.reduce

run_meta do YCompile.certify [
  ``BitLiteralWindowScan.run,
  ``BitPrivateSlotInput.slotInput]

#print axioms YPrograms.correct.BitLiteralWindowScan.run
#print axioms YPrograms.correct.BitPrivateSlotInput.slotInput
