module

public import BitYPrivateJoinedReserve
public import BitPrivatePaidScreen

@[expose] public section

/-! Specialize the reached reservation to the initialized probe table
and the private slot that immediately precedes the public continuation. -/
noncomputable section
namespace BitYPrivate

open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers)
open NativeMixedLedger (FieldSlot)
open FifthIncomingNormalization (M)
open FairCursorLaw (Cursor)
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct (PairCode)

variable {k N n m : ℕ} [NeZero N]

def mountedMeter (D : Data k N n m) (out : D.Probes) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C d launch : ℕ) (fee : Fin 5 → ℕ) : BitPrivateScreenEpoch.Meter N :=
  joinedMeter (k := k) (Q := D.z.val.1.1) (r := D.z.val.1.2) rh grh
    (D.main.base.form D.z.val.1.1 D.z.val.1.2) D.z.val.2 ((ReachedEveryProbeTable.family D out).bad none)
    C d launch (ReachedEveryProbeTable.caps D out) fee

theorem mounted_capture_quota (D : Data k N n m) (out : D.Probes)
    (table : FieldSlot N.size → ProbeNumbers) (known : ∀ j,
      table j=RoughReachedSetupData.numbers (D.P j) (LateUniformProbeFamily.width N))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N) (big : 16≤M N)
    (C d launch : ℕ) (fee : Fin 5 → ℕ) (draw : Cursor (Option (Reduced N))) (I : PairCode) :
    let caps := BitPrivateInitializedSlot.caps k N (BitPrivateInitializedSlot.columns k N n m table)
    let screen : BitPrivateDirectDriver.Screen N := fun _ => BitPrivatePaidScreen.mount D table rh grh pos
    CaptureQuota (captureSlotValue draw screen I)
      (captureSlotCharge draw (mountedMeter D out rh grh C d launch fee) I)
      (joinedInvariant caps) (joinedReserve caps fee launch) := by
  dsimp only
  rw [BitPrivateInitializedSlot.caps_eq pos,BitPrivateInitializedSlot.columns_eq pos D out table known]
  refine joined_capture_quota (k := k) (N := N) (Q := D.z.val.1.1) (r := D.z.val.1.2)
    rh grh (D.main.base.form D.z.val.1.1 D.z.val.1.2) D.z.val.2 ((ReachedEveryProbeTable.family D out).bad none)
    C d launch (ReachedEveryProbeTable.caps D out) fee draw I (fun _ => BitPrivatePaidScreen.mount D table rh grh pos) ?_
  intro b c a w
  rw [BitPrivatePaidScreen.mount_eq]
  exact congrFun (BitPrivateInitializedSlot.mount_eq D out table known rh grh pos big BitCantorBudgetedTrial.execute
    (BitCantorBudgetedTrial.exact_trial rh grh) C d b c a) w

end BitYPrivate
