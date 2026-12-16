"""Reproduce the Y certificate stages on the same source calls as X.
The final uncut entry lives in BitYEntry.lean.
"""
from pathlib import Path

# Include the counted implementations before compiling their first callers.
BINDINGS = {
    "Class": ("BitYPrivateColumnsRule", """noncomputable def YPrograms.code.KalaiBinaryClassCursor.factored :=
  BitYRetain.code

theorem YPrograms.correct.KalaiBinaryClassCursor.factored (ρ : BitXCode.T) :
    BitXCode.Realizes BitYRetain.Rule KalaiBinaryClassCursor.factored
      YPrograms.code.KalaiBinaryClassCursor.factored ρ :=
  BitYRetain.rule ρ

#print axioms YPrograms.correct.KalaiBinaryClassCursor.factored

noncomputable def YPrograms.code.KalaiBinaryClassCursor.rectangles :=
  BitYClassGrid.code

open BitXCode in
theorem YPrograms.correct.KalaiBinaryClassCursor.rectangles (ρ : T) :
    Realizes (Arrow RN fun _ => RL (RP RN RN)) KalaiBinaryClassCursor.rectangles
      YPrograms.code.KalaiBinaryClassCursor.rectangles ρ :=
  BitYClassGrid.rule ρ

noncomputable def YPrograms.code.KalaiBinaryClassCursor.index :=
  BitYClassIndex.code

open BitXCode in
theorem YPrograms.correct.KalaiBinaryClassCursor.index (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => Arrow (RL RB) fun _ => RP (RO RN) (RL RB))
      KalaiBinaryClassCursor.index YPrograms.code.KalaiBinaryClassCursor.index ρ :=
  BitYClassIndex.rule ρ

#print axioms YPrograms.correct.KalaiBinaryClassCursor.rectangles
#print axioms YPrograms.correct.KalaiBinaryClassCursor.index

noncomputable def YPrograms.code.BitPrivateInitializedSlot.caps :=
  BitYPrivate.capsCode

open BitXCode in
theorem YPrograms.correct.BitPrivateInitializedSlot.caps (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => BitYPrivate.CapsR)
      BitPrivateInitializedSlot.caps YPrograms.code.BitPrivateInitializedSlot.caps ρ :=
  BitYPrivate.caps_rule ρ

noncomputable def YPrograms.code.BitPrivateInitializedSlot.columns :=
  BitYPrivate.columnsCode

open BitXCode in
theorem YPrograms.correct.BitPrivateInitializedSlot.columns (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun N => Arrow RN fun _ => Arrow RN fun _ =>
      Arrow (BitYPrivate.ColumnTableR N.size) fun _ => RN)
      BitPrivateInitializedSlot.columns YPrograms.code.BitPrivateInitializedSlot.columns ρ :=
  BitYPrivate.columns_rule ρ

noncomputable def YPrograms.code.BitPrivateCachedOutput.drawLimits :=
  BitYPrivate.drawLimitsCode

open BitXCode in
theorem YPrograms.correct.BitPrivateCachedOutput.drawLimits (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => BitYPrivate.DrawLimitsR)
      BitPrivateCachedOutput.drawLimits YPrograms.code.BitPrivateCachedOutput.drawLimits ρ :=
  BitYPrivate.draw_limits_rule ρ

#print axioms YPrograms.correct.BitPrivateCachedOutput.drawLimits
#print axioms YPrograms.correct.BitPrivateInitializedSlot.columns"""),
    "Public": ("BitYFlagPublic", """noncomputable def YPrograms.code.BitPrivateChildrenInput.childList :=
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
  BitYFlagPublic.rule YPrograms.correct.BitAuxiliaryPaidTrial.trial ρ"""),
    "Slot": ("BitYPrivateFastAdapter", """noncomputable def YPrograms.code.BitScreenArithmeticGate.walkInput :=
  BitYPrivate.fastWalkCode

theorem YPrograms.correct.BitScreenArithmeticGate.walkInput (ρ : BitXCode.T) :
    BitXCode.Realizes BitYPrivate.FastWalkRel BitScreenArithmeticGate.walkInput
      YPrograms.code.BitScreenArithmeticGate.walkInput ρ :=
  BitYPrivate.fast_walk_rule ρ

#print axioms YPrograms.correct.BitScreenArithmeticGate.walkInput"""),
    "Gate": ("BitYPrivateGateMounted", """noncomputable def YPrograms.code.BitPrivatePaidScreen.gate :=
  BitYPrivate.countedGateCode

theorem YPrograms.correct.BitPrivatePaidScreen.gate (ρ : BitXCode.T) :
    BitXCode.Realizes BitYPrivate.PaidGateRel BitPrivatePaidScreen.gate
      YPrograms.code.BitPrivatePaidScreen.gate ρ :=
  BitYPrivate.counted_gate_rule ρ"""),
    "Archive": ("BitYFlagArchive", """noncomputable def YPrograms.code.BitXUncut.archive : BitXCode.T :=
  BitYFlag.archiveCode

theorem YPrograms.correct.BitXUncut.archive (ρ : BitXCode.T) :
    BitXCode.Realizes BitYFlag.ArchiveRel (@BitXUncut.archive)
      YPrograms.code.BitXUncut.archive ρ :=
  BitYFlag.archive_rule ρ"""),
    "Small": ("BitYProbeCountPrimeCode", """noncomputable def YPrograms.code.NativePrimeInstructionClock.meteredTest : BitXCode.T :=
  BitYProbeCount.clockCode

open BitXCode in
theorem YPrograms.correct.NativePrimeInstructionClock.meteredTest (ρ : T) :
    Realizes (Arrow RN (fun _ => Arrow RN (fun _ => RP RB RN)))
      NativePrimeInstructionClock.meteredTest YPrograms.code.NativePrimeInstructionClock.meteredTest ρ :=
  BitYProbeCount.meteredTest_rule ρ"""),
    "Tick": ("BitYPreAddAdapter", """noncomputable def YPrograms.code.BitCantorDenseScalar.power : BitXCode.T :=
  BitYPre.pricedScalarCode

theorem YPrograms.correct.BitCantorDenseScalar.power (ρ : BitXCode.T) :
    BitXCode.Realizes BitYPre.ScalarRel (@BitCantorDenseScalar.power)
      YPrograms.code.BitCantorDenseScalar.power ρ :=
  BitYPre.priced_scalar_rule ρ

#print axioms YPrograms.correct.BitCantorDenseScalar.power"""),
    "Probe": ("BitYProbeCountRaw", """open BitXCode NativeInitializedField NativeProbeLiteralField in
noncomputable def YPrograms.code.BitProbePackedReader.raw : T := BitYProbeCount.rawCode

open BitXCode NativeInitializedField NativeProbeLiteralField in
theorem YPrograms.correct.BitProbePackedReader.raw (ρ : T) :
    Realizes (Arrow RN fun {N} => Arrow RN fun {n} => Arrow (BitYProbeCount.RProposal N n) fun P =>
      Arrow RN fun w => Arrow RN fun prec =>
      Arrow (BitXCode.Erased (prec = NativeProbeParameters.precision P w)) fun _ =>
      Arrow (RL RB) fun _ => RO (RP (BitYProbeCount.RRaw P w) (RL RB)))
      (@BitProbePackedReader.raw) YPrograms.code.BitProbePackedReader.raw ρ :=
  BitYProbeCount.raw ρ

#print axioms YPrograms.correct.BitProbePackedReader.raw

noncomputable def YPrograms.code.BitProbePaidCursor.report : BitXCode.T :=
  BitYProbeCount.reportCode

open BitXCode in
theorem YPrograms.correct.BitProbePaidCursor.report (ρ : T) :
    Realizes BitYProbeCount.RReport (@BitProbePaidCursor.report)
      YPrograms.code.BitProbePaidCursor.report ρ :=
  BitYProbeCount.report_realizes ρ"""),
    "Sparse": ("BitYPacketAdapter", """noncomputable def YPrograms.code.BitSparsePaidMounted.solve : BitXCode.T :=
  BitYPacket.solveCode BitYSparseCore.coreBody

open BitXCode BitYSparseCore in
theorem YPrograms.correct.BitSparsePaidMounted.solve (ρ : T) :
    Realizes (Arrow RN fun {m} => Arrow RN fun {c} => Arrow (RMount m c) fun _ =>
      Arrow RN fun _ => Arrow (RL RB) fun _ => BitYSparseCode.RR BitYPacket.RAnswer)
      (@BitSparsePaidMounted.solve) YPrograms.code.BitSparsePaidMounted.solve ρ :=
  BitYPacket.solve_rule core_counted ρ"""),
    "Setup": ("BitYMetadata", """noncomputable def YPrograms.code.BitIntegerProbeCursor.numbers : BitXCode.T := BitYMetadata.code

open BitXCode in
theorem YPrograms.correct.BitIntegerProbeCursor.numbers (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun n =>
      Arrow (Arrow (RF (n+2+1)) fun _ => RI) fun _ =>
      Arrow RN fun _ obj => more (RI obj.bad)
        (more (RN obj.discriminant) (more (RN obj.height)
          (more (RN obj.precision) (more (RN obj.count) (more (RN obj.cap) fun _ => True))))))
      BitIntegerProbeCursor.numbers YPrograms.code.BitIntegerProbeCursor.numbers ρ :=
  BitYMetadata.numbers ρ

noncomputable def YPrograms.code.BitChargedSetup.charged := BitYSetup.program

open BitXCode in
theorem YPrograms.correct.BitChargedSetup.charged (ρ : T) :
    Realizes BitYSetup.RCharged (@BitChargedSetup.charged)
      YPrograms.code.BitChargedSetup.charged ρ := BitYSetup.charged rfl ρ

noncomputable def YPrograms.code.BitNumericalFieldSetup.run := BitYSetup.Field.Guard.program

open BitXCode in
theorem YPrograms.correct.BitNumericalFieldSetup.run (ρ : T) :
    Realizes BitYSetup.Field.RunR (@BitNumericalFieldSetup.run)
      YPrograms.code.BitNumericalFieldSetup.run ρ :=
  BitYSetup.Field.Guard.realizes ρ

#print axioms YPrograms.correct.BitNumericalFieldSetup.run

noncomputable def YPrograms.code.BitNumericalFieldSetup.finish :=
  BitYSetup.Field.finish YPrograms.code.BitNumericalFieldSetup.run

open BitXCode in
theorem YPrograms.correct.BitNumericalFieldSetup.finish (ρ : T) :
    Realizes (BitYSetup.Field.FinishR BitYSetup.Row) (@BitNumericalFieldSetup.finish)
      YPrograms.code.BitNumericalFieldSetup.finish ρ :=
  BitYSetup.Field.realizes YPrograms.correct.BitNumericalFieldSetup.run ρ

#print axioms YPrograms.correct.BitNumericalFieldSetup.finish"""),
}

IMPORTS = {
    "Probe": "BitYProbeCountReport",
    "Family": "BitYFamilyAdapter",
    "Krylov": "BitYSparseCheck",
    "Sparse": "BitYSparseCore",
    "Setup": "BitYBinaryPoly",
}

for stage in 'Small Euclid Step Tick Cantor Pre Probe Family Flags Mount Krylov Sparse Archive Setup Public Roots Class Slot Source Walk Gate Screen Private Continuation'.split():
    source = Path('lean/BitXCertified' + stage + '.lean')
    if not source.exists():
        source = Path('verification/templates') / source.name
    src = source.read_text(encoding='utf-8-sig')
    # Rebuild the header after the stage-specific imports have been selected.
    src = src.removeprefix('module\n\n').replace('public import ', 'import ').replace('@[expose] public section\n\n', '', 1)
    src = src.replace('BitXCertified','BitYCertified').replace('XCompile.certify','YCompile.certify').replace('XPrograms.', 'YPrograms.')
    if stage == "Public":
        src = "import BitYCarriedEarly\nimport BitYPublicSelect\nimport BitYFlagGateNeedCode\nimport BitYFlagPaidAdapter\nimport BitYFlagAccept\nimport BitYPublicPreparers\nimport BitYPublicCountAdapter\nimport BitYPublicPlanAdapter\n" + src
    if stage == "Class":
        src = "import BitYRetain\nimport BitYClassGrid\nimport BitYClassIndex\nimport BitYPrivateDrawLimits\nimport BitYPrivateCaps\n" + src
    if stage == "Setup":
        src = "import BitYCertifiedGaussian\nimport BitYCertifiedAffine\nimport BitYSetupRun\nimport BitYSetupCharged\nimport BitYDigitProgram\nimport BitYCorrectionProgram\n" + src
    if stage == "Cantor":
        src = """import BitYCertifiedTick
import BitYPreTrialAdapter

/-! The metered trial evaluates the validated scan on the supplied allowance. -/
noncomputable def YPrograms.code.BitCantorBudgetedTrial.execute : BitXCode.T :=
  BitYPre.executeCode

open BitXCode in
theorem YPrograms.correct.BitCantorBudgetedTrial.execute (ρ : T) :
    Realizes BitYPre.ExecuteRel BitCantorBudgetedTrial.execute
      YPrograms.code.BitCantorBudgetedTrial.execute ρ :=
  BitYPre.execute_rule ρ

#print axioms YPrograms.correct.BitCantorBudgetedTrial.execute
"""
    if stage in IMPORTS:
        src = "import " + IMPORTS[stage] + "\n" + src
    if stage in BINDINGS:
        dependency, proof = BINDINGS[stage]
        src = 'import ' + dependency + '\n' + src.replace('run_meta do',proof + '\n\nrun_meta do',1)
    if stage == "Public":
        # Bind the counted scalar continuation on the nonzero modulus.
        src = "import BitYReconstructRowsMount\nimport BitYScalarSettle\n" + src.replace("""run_meta do YCompile.certify [
  ``BitXUncut.readPublic,
  ``BitXUncut.finish]""", """noncomputable def YPrograms.code.BitPublicBackendClock.runRows := BitYReconstruct.Rows.runRowsCode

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
#print axioms YPrograms.correct.BitPublicFinalClock.finish""")
        assert "YPrograms.correct.BitPublicFinalClock.finish" in src
    if stage == "Slot":
        # The visit closure and the reached reduction must precede the scan.
        src = src.replace('import BitYCertifiedClass', 'import BitYCertifiedScan')
        src = "import BitYNumberProgram\n" + src.split("run_meta do", 1)[0] + """noncomputable def YPrograms.code.BitPrivateNumberSchedule.top := BitYNumber.topCode

theorem YPrograms.correct.BitPrivateNumberSchedule.top (ρ : BitXCode.T) :
    BitXCode.Realizes BitYNumber.TopRule (@BitPrivateNumberSchedule.top) YPrograms.code.BitPrivateNumberSchedule.top ρ :=
  BitYNumber.top_rule ρ

#print axioms YPrograms.correct.BitPrivateNumberSchedule.top

noncomputable def YPrograms.code.BitPrivateNumberSchedule.schedule := BitYNumber.scheduleCode

theorem YPrograms.correct.BitPrivateNumberSchedule.schedule (ρ : BitXCode.T) :
    BitXCode.Realizes BitYNumber.ScheduleRule (@BitPrivateNumberSchedule.schedule) YPrograms.code.BitPrivateNumberSchedule.schedule ρ :=
  BitYNumber.schedule_rule ρ

#print axioms YPrograms.correct.BitPrivateNumberSchedule.schedule
"""
    if stage == "Source":
        src = """import BitYCertifiedSlot
import BitYSourceSingle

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
"""
    if stage == "Screen":
        src = """import BitYCertifiedGate

/-! Freeze the genus trial before lowering the single-prime callback. -/
set_option maxRecDepth 24000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``BitYSource.mount]

#print axioms YPrograms.correct.BitYSource.mount

open BitXCode
noncomputable def YPrograms.code.BitPrivatePaidScreen.mount := YPrograms.code.BitYSource.mount

def screenRelation {α : Type} {R : Rel α} {f : α} {p e : T} (_ : Realizes R f p e) := R

theorem YPrograms.correct.BitPrivatePaidScreen.mount (e : T) :
    Realizes (screenRelation (YPrograms.correct.BitYSource.mount e))
      (@BitPrivatePaidScreen.mount) YPrograms.code.BitPrivatePaidScreen.mount e := by
  rw [← BitYSource.same]
  exact YPrograms.correct.BitYSource.mount e

#print axioms YPrograms.correct.BitPrivatePaidScreen.mount
"""
    if stage == "Private":
        src = """import BitYGuardedCapture

/-! Install the guarded run under the original private capture specification. -/
open BitXCode

noncomputable def YPrograms.code.BitPrivateCapture.run := YPrograms.code.BitYGuarded.run

def captureRelation {α : Type} {R : Rel α} {f : α} {p e : T} (_ : Realizes R f p e) := R

theorem YPrograms.correct.BitPrivateCapture.run (e : T) :
    Realizes (captureRelation (YPrograms.correct.BitYGuarded.run e))
      (@BitPrivateCapture.run) YPrograms.code.BitPrivateCapture.run e := by
  rw [← BitYGuarded.same]
  exact YPrograms.correct.BitYGuarded.run e

#print axioms YPrograms.correct.BitPrivateCapture.run
"""
    if stage == "Family":
        src += """
/-- The installed closure uses the priced report, including its actual capture. -/
theorem BitYFamily.installed_report :
    YPrograms.code.BitProbePaidCursor.family = BitYFamily.code BitYProbeCount.reportCode := by
  rfl
#print axioms BitYFamily.installed_report
"""
    if stage == "Krylov":
        src += """
/-- Check the curried arities and both counted bodies at the certificate boundary. -/
theorem BitYSparseCode.installed_kernels :
    YPrograms.code.BitSparsePaidKrylov.observe =
      BitYProbeCount.lambdas 12 BitYSparseCode.observeKernel ∧
    YPrograms.code.BitSparsePaidKrylov.replay =
      BitYProbeCount.lambdas 11 BitYSparseCode.replayKernel := by
  exact ⟨rfl,rfl⟩
#print axioms BitYSparseCode.installed_kernels
"""
    parts = src.splitlines(keepends=True)
    k = 0
    while k < len(parts) and (not parts[k].strip() or parts[k].startswith('import ')):
        k += 1
    header = ''.join(
        'public ' + line if line.startswith('import ') and not line.startswith('import all ') else line
        for line in parts[:k]
    ).rstrip()
    src = 'module\n\n' + header + '\n\n@[expose] public section\n\n' + ''.join(parts[k:])
    path = Path('lean/BitYCertified' + stage + '.lean')
    if not path.exists() or path.read_text(encoding='utf-8-sig') != src:
        path.write_text(src, encoding='utf-8', newline="\n")
