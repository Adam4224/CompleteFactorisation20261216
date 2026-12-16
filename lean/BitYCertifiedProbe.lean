module

public import BitYProbeCountRaw
public import BitYProbeCountReport
public import BitYCertifiedPre
import all BitProbePaidCursor

@[expose] public section

/-! Numerical probe report and the first rational draw. -/
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

open BitXCode NativeInitializedField NativeProbeLiteralField in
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
  BitYProbeCount.report_realizes ρ

run_meta do YCompile.certify [
  ``BitProbePaidCursor.report,
  ``BitNumericalRationalSetup.first]

#print axioms YPrograms.correct.BitProbePaidCursor.report
#print axioms YPrograms.correct.BitNumericalRationalSetup.first
