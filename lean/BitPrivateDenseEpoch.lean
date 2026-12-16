module

public import BitPrivateCachedOutput
public import BitCantorBudgetedTrial

@[expose] public section

/-! Mount the actual reached dense genus cursor in the initialized private
epoch. Each routed child and each reached slot uses this same implementation. -/
namespace BitPrivateDenseEpoch

open FairStoppedSuffix FairCursorLaw
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)
open FifthIncomingNormalization (M)
open ReachedVerifiedFactorOutput (Factor)

abbrev Public (k N : ℕ) := NativePhysicalPrepared.Returned (BitPrivateInitializedSlot.raw k N) →
  SmallFactorStreamedTrials.Input (ReachedPublicCursor.Public N N.size)

def run {k N n m : ℕ} [NeZero N] (D : Data k N n m) (a : FieldSlot N.size → ProbeNumbers)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) (after : Public k N) :
    Cursor (Option (Factor N)) :=
  let fuel := BitPrivateInitializedSlot.raw k N
  let draw := KalaiBinaryClassCursor.accepted rh grh N (BitPrivateCachedOutput.drawLimits N fuel)
  let caps := BitPrivateInitializedSlot.caps k N (BitPrivateInitializedSlot.columns k N n m a)
  let screen : BitPrivateDirectDriver.Screen N := fun _ =>
    BitPrivateInitializedSlot.mount D a rh grh pos BitCantorBudgetedTrial.execute
  BitPrivateDirectOutput.execute draw screen caps fuel (BitPrivateDirectOutput.endOfRun after)

theorem run_cached {k N n m : ℕ} [NeZero N] (D : Data k N n m) (a : FieldSlot N.size → ProbeNumbers)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) (after : Public k N) :
    run D a rh grh pos after = BitPrivateCachedOutput.run D a rh grh pos BitCantorBudgetedTrial.execute after := rfl

theorem run_eq {k N n m : ℕ} [NeZero N] (D : Data k N n m) (probes : D.Probes)
    (a : FieldSlot N.size → ProbeNumbers)
    (values : ∀ i, a i = RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) (big : 16≤M N)
    (after : Public k N)
    (same : ∀ rows, after rows = (ReachedEveryProbeTable.publicReader D probes rh grh
      (cast (congrArg NativePhysicalPrepared.Returned (BitPrivateInitializedSlot.raw_eq pos k)) rows)).read)
    (C d : ℕ) : run D a rh grh pos after = ReachedEveryProbeTable.run D probes rh grh C d :=
  (run_cached D a rh grh pos after).trans
    (BitPrivateCachedOutput.run_eq D probes a values rh grh pos big BitCantorBudgetedTrial.execute
      (BitCantorBudgetedTrial.exact_trial rh grh) after same C d)

end BitPrivateDenseEpoch

set_option linter.hashCommand false in
#print axioms BitPrivateDenseEpoch.run_eq
