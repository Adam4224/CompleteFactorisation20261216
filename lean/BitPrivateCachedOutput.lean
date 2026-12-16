module

public import BitPrivateDirectOutput
public import BitPrivateProbeCache

@[expose] public section

/-! Run the initialized private epoch from the probe metadata and pass
the actual retained rows and suffix to a public cursor. -/
namespace BitPrivateCachedOutput

open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)
open FifthIncomingNormalization (M)
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps)
open ReachedVerifiedFactorOutput (Factor)
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500

def drawLimits (N fuel : ℕ) : KalaiBinaryClassCursor.Limits :=
  let K := KalaiOuterAcceptance.scale N
  let r := BoundedClassVector.precisionBits K (fuel+1)
  PhysicalRectangleRatio.limits K r (ClassSamplerPrecision.count K r)

theorem draw_limits_eq {N : ℕ} (pos : 0 < N) (k : ℕ) :
    drawLimits N (BitPrivateInitializedSlot.raw k N) = ReachedEveryProbeTable.classBudget k N := by
  rw [BitPrivateInitializedSlot.raw_eq pos]; rfl

def run {k N n m : ℕ} [NeZero N] (D : Data k N n m) (a : FieldSlot N.size → ProbeNumbers)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0 < N)
    (genus : BitScreenArithmeticGenusPrefix.Trial)
    (after : NativePhysicalPrepared.Returned (BitPrivateInitializedSlot.raw k N) →
      SmallFactorStreamedTrials.Input (ReachedPublicCursor.Public N N.size)) : Cursor (Option (Factor N)) :=
  let fuel := BitPrivateInitializedSlot.raw k N
  let draw := KalaiBinaryClassCursor.accepted rh grh N (drawLimits N fuel)
  let caps := BitPrivateInitializedSlot.caps k N (BitPrivateInitializedSlot.columns k N n m a)
  let screen : BitPrivateDirectDriver.Screen N := fun _ => BitPrivateInitializedSlot.mount D a rh grh pos genus
  BitPrivateDirectOutput.execute draw screen caps fuel (BitPrivateDirectOutput.endOfRun after)

private theorem execute_cast {N raw refRaw pub : ℕ} [NeZero N] (h : raw = refRaw)
    (draw : Cursor (Option (Reduced N))) (screen : BitPrivateDirectDriver.Screen N)
    (ref : ReachedPrivatePlan.Screen N) (agree : ∀ b used a, screen b used a = (ref b used a).read)
    (caps : Caps) (refAfter : NativePhysicalPrepared.Returned refRaw → Reader (ReachedPublicCursor.Public N pub))
    (after : NativePhysicalPrepared.Returned raw → SmallFactorStreamedTrials.Input (ReachedPublicCursor.Public N pub))
    (afterEq : ∀ rows, after rows = (refAfter (cast (congrArg NativePhysicalPrepared.Returned h) rows)).read) :
    BitPrivateDirectOutput.execute draw screen caps raw (BitPrivateDirectOutput.endOfRun after) =
      ReachedVerifiedFactorOutput.execute draw ref caps refAfter := by
  cases h
  have same : after = fun rows => (refAfter rows).read := funext afterEq
  rw [same]
  exact BitPrivateDirectOutput.execute_eq draw screen ref agree caps refAfter _
    (BitPrivateDirectOutput.end_of_run refAfter)

theorem run_eq {k N n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
    (a : FieldSlot N.size → ProbeNumbers) (same : ∀ i,
      a i = RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0 < N) (big : 16 ≤ M N)
    (genus : BitScreenArithmeticGenusPrefix.Trial) (law : BitScreenArithmeticGenusPrefix.ExactTrial genus)
    (after : NativePhysicalPrepared.Returned (BitPrivateInitializedSlot.raw k N) →
      SmallFactorStreamedTrials.Input (ReachedPublicCursor.Public N N.size))
    (sameAfter : ∀ rows, after rows = (ReachedEveryProbeTable.publicReader D out rh grh
      (cast (congrArg NativePhysicalPrepared.Returned (BitPrivateInitializedSlot.raw_eq pos k)) rows)).read)
    (C d : ℕ) : run D a rh grh pos genus after = ReachedEveryProbeTable.run D out rh grh C d := by
  dsimp only [run]
  rw [draw_limits_eq pos, BitPrivateInitializedSlot.caps_eq pos,
    BitPrivateInitializedSlot.columns_eq pos D out a same]
  exact execute_cast (BitPrivateInitializedSlot.raw_eq pos k) _ _ (ReachedEveryProbeTable.slot D out rh grh C d)
    (BitPrivateInitializedSlot.mount_eq D out a same rh grh pos big genus law C d) _
    (ReachedEveryProbeTable.publicReader D out rh grh) _ sameAfter

end BitPrivateCachedOutput

set_option linter.hashCommand false in
#print axioms BitPrivateCachedOutput.run_eq
