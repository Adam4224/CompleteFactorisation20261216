module

public import BitYReconstructRowsMount
public import BitYScalarSettle
public import BitYFlagPublic
public import BitYCarriedEarly
public import BitYPublicSelect
public import BitYFlagGateNeedCode
public import BitYFlagPaidAdapter
public import BitYFlagAccept
public import BitYPublicPreparers
public import BitYPublicCountAdapter
public import BitYPublicPlanAdapter
public import BitYCertifiedSetup
import all BitMountColumns
import all BitPublicResidentField
import all BitPublicResidentHandoff
import all BitPublicFinalCursor

@[expose] public section

/-! Public pivot draws, sparse solution, reconstruction and terminal result. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

noncomputable def YPrograms.code.BitPrivateChildrenInput.childList :=
  BitYPublic.Select.code BitYFlagGates.needCode

theorem YPrograms.correct.BitPrivateChildrenInput.childList (ρ : BitXCode.T) :
    BitXCode.Realizes BitYPublic.Select.Rule BitPrivateChildrenInput.childList
      YPrograms.code.BitPrivateChildrenInput.childList ρ :=
  BitYPublic.Select.realizes BitYFlagGates.need_rule ρ

#print axioms YPrograms.correct.BitPrivateChildrenInput.childList

noncomputable def YPrograms.code.BitAuxiliaryPaidReport.report :=
  BitYFlagPaid.code

theorem YPrograms.correct.BitAuxiliaryPaidReport.report (ρ : BitXCode.T) :
    BitXCode.Realizes BitYFlagPaid.Rule BitAuxiliaryPaidReport.report
      YPrograms.code.BitAuxiliaryPaidReport.report ρ :=
  BitYFlagPaid.rule ρ

noncomputable def YPrograms.code.BitPrivatePointInput.acceptTest :=
  BitYFlagAccept.code

theorem YPrograms.correct.BitPrivatePointInput.acceptTest (ρ : BitXCode.T) :
    BitXCode.Realizes BitYFlagAccept.Rule BitPrivatePointInput.acceptTest
      YPrograms.code.BitPrivatePointInput.acceptTest ρ :=
  BitYFlagAccept.rule ρ

#print axioms YPrograms.correct.BitAuxiliaryPaidReport.report
#print axioms YPrograms.correct.BitPrivatePointInput.acceptTest

run_meta do YCompile.certify [
  ``BitAuxiliaryPaidTrial.trial]

noncomputable def YPrograms.code.BitXUncut.readPublic :=
  BitYFlagPublic.code YPrograms.code.BitAuxiliaryPaidTrial.trial

theorem YPrograms.correct.BitXUncut.readPublic (ρ : BitXCode.T) :
    BitXCode.Realizes BitYFlagPublic.Rule (@BitXUncut.readPublic)
      YPrograms.code.BitXUncut.readPublic ρ :=
  BitYFlagPublic.rule YPrograms.correct.BitAuxiliaryPaidTrial.trial ρ

noncomputable def YPrograms.code.BitPublicBackendClock.runRows := BitYReconstruct.Rows.runRowsCode

theorem YPrograms.correct.BitPublicBackendClock.runRows (ρ : BitXCode.T) :
    BitXCode.Realizes BitYReconstruct.Rows.Rule (@BitPublicBackendClock.runRows) YPrograms.code.BitPublicBackendClock.runRows ρ :=
  BitYReconstruct.Rows.run_rows_rule ρ

#print axioms YPrograms.correct.BitPublicBackendClock.runRows

noncomputable def YPrograms.code.BitYScalar.settle := BitYScalar.settleCode

theorem YPrograms.correct.BitYScalar.settle (ρ : BitXCode.T) :
    BitXCode.Realizes BitYScalar.RSettle (@BitYScalar.settle) YPrograms.code.BitYScalar.settle ρ :=
  BitYScalar.settle_rule ρ

#print axioms YPrograms.correct.BitYScalar.settle

run_meta do YCompile.certify [
  ``BitXUncut.readPublic,
  ``BitYScalar.complete]

noncomputable def YPrograms.code.BitPublicFinalClock.finish := YPrograms.code.BitYScalar.complete

def finishRelation {α : Type} {R : BitXCode.Rel α} {f : α} {p e : BitXCode.T}
    (_ : BitXCode.Realizes R f p e) := R

theorem YPrograms.correct.BitPublicFinalClock.finish (e : BitXCode.T) :
    BitXCode.Realizes (finishRelation (YPrograms.correct.BitYScalar.complete e))
      (@BitPublicFinalClock.finish) YPrograms.code.BitPublicFinalClock.finish e := by
  rw [← BitYScalar.complete_exact]
  exact YPrograms.correct.BitYScalar.complete e

run_meta do YCompile.certify [``BitXUncut.finish]
#print axioms YPrograms.correct.BitPublicFinalClock.finish

#print axioms YPrograms.correct.BitXUncut.readPublic
#print axioms YPrograms.correct.BitXUncut.finish
