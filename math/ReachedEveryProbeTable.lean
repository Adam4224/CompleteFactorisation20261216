module

public import ReachedNativePublicReader
public import ReachedNativePrivateArchive
public import ReachedPrintedClassBudget
public import ReachedVerifiedFactorOutput
public import LateOpenedProbePayoff

@[expose] public section

/-! Astra 6.2. Continue on every returned table. Field data and numeric
probe outputs determine the class cursor, all private screens, the pivot
and the final root test. Simultaneous separation is used only to compare
this execution with the certified tuple on the good event. -/
noncomputable section
namespace ReachedEveryProbeTable
open FairStoppedSuffix FairStoppedSuffix.Reader
open LateOpenedProbePayoff ReachedPrivatePlan
open BoundedClassVector ClassSamplerPrecision KalaiOuterAcceptance
open scoped Classical
set_option maxRecDepth 26000
set_option synthInstance.maxSize 6200
set_option maxHeartbeats 1200000

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)

abbrev family:=LateUniformProbeFamily.family D.P out
abbrev pages:=LatePrivateColumnBudget.pages (family D out) k
abbrev caps:=LatePrivateCutoffs.caps k N (pages D out)

def publicReader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rows : NativePhysicalPrepared.Returned (LatePrivateCutoffs.raw k N)) :
    Reader (ReachedPublicCursor.Public N N.size) :=
  (ReachedAuxiliaryPivot.execute rh grh k N (LateUniformOpenedProbes.auxiliaryDraws D.aux)
    D.auxSeed.base.form (LateOpenedAuxiliaryRows.bad D.aux D.auxSeed)
    (LiteralLatePivotPhase.snapshot rows)).bind
    (ReachedNativePublicReader.solve (family D out)
      (fun ws=>ws.map (LateOpenedAuxiliaryRows.liftRow D.aux)) rows (Nat.clog 2 (8*pages D out)))

abbrev classBudget (k N : ℕ) :=
  let r := precisionBits (scale N) (LatePrivateCutoffs.raw k N+1)
  PhysicalRectangleRatio.limits (scale N) r (count (scale N) r)

abbrev classDraw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) :=
  KalaiBinaryClassCursor.accepted rh grh N (classBudget k N)

abbrev slot (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ) :=
  ReachedNativePrivateArchive.readSlot rh grh k N n D.z.val.1.1 D.z.val.1.2
    (D.main.base.form D.z.val.1.1 D.z.val.1.2) D.z.val.2 ((family D out).bad none) C d (caps D out)

def run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C d : ℕ) :=
  ReachedVerifiedFactorOutput.execute (classDraw rh grh k N) (slot D out rh grh C d)
    (caps D out) (publicReader D out rh grh)

theorem certified {u v k n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
    (D : Data k (u*v) n m) (out : D.Probes) (forms) (ret : D.auxResult=.row forms)
    (good : LateUniformProbeFamily.Good D.P out) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    publicReader D out rh grh=ReachedNativePublicReader.run (D.toTuple forms ret out good) rh grh := rfl

end ReachedEveryProbeTable
set_option linter.hashCommand false in
#print axioms ReachedEveryProbeTable.certified
