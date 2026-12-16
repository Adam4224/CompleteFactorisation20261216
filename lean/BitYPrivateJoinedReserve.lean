module

public import BitYPrivateVisitReserve

@[expose] public section

/-! Keep a separate reservation for numerical screen calls and source
launches, using the same reached private slot in both meters. -/
noncomputable section
namespace BitYPrivate

open MainPrivateScreenScan (Caps Counts)
open BitPrivateScreenEpoch (Meter native native_sound reserve Fits Conserves)
open FairCursorLaw (Cursor)
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct (PairCode)

def joinedReserve (caps : Caps) (fee : Fin 5 → ℕ) (launch : ℕ) (c : Counts) : ℕ :=
  reserve caps c fee+(caps.launches-c.launches)*launch

def joinedInvariant (caps : Caps) (c : Counts) : Prop := Fits caps c ∧ c.launches≤caps.launches

def joinedMeter {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (C d launch : ℕ) (caps : Caps) (fee : Fin 5 → ℕ) : Meter N :=
  BitPrivateJoinedBudget.addMeter
    (repricedScreens (native (k := k) (Q := Q) (r := r) rh grh f xs bad C d caps) fee)
    (BitReachedDescentCharge.chargeSlot (k := k) (Q := Q) (r := r) rh grh f xs bad C d launch caps)

theorem joined_meter_exact {k N n Q r : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (C d launch : ℕ) (caps : Caps) (fee : Fin 5 → ℕ) (b : ℕ) (c : Counts) (a : ℕ) (w : List Bool) :
    (joinedMeter (k := k) (N := N) (Q := Q) (r := r) rh grh f xs bad C d launch caps fee b c a w).result =
      (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps b c a).read w :=
  BitScreenTraffic.actual_exact (k := k) (N := N) (Q := Q) (r := r) rh grh f xs bad C d caps c a w

theorem joined_meter_conserves {k N n Q r : ℕ} [NeZero N] (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (C d launch : ℕ) (caps : Caps) (fee : Fin 5 → ℕ) :
    Conserves (joinedMeter (k := k) (N := N) (Q := Q) (r := r) rh grh f xs bad C d launch caps fee)
      (joinedInvariant caps) (joinedReserve caps fee launch) := by
  apply BitPrivateJoinedBudget.conserves
  · intro b c a w
    exact (BitScreenTraffic.actual_exact (k := k) (N := N) (Q := Q) (r := r) rh grh f xs bad C d caps c a w).trans
      (BitReachedDescentCharge.charge_exact (k := k) (N := N) (Q := Q) (r := r) rh grh f xs bad C d launch caps b c a w).symm
  · exact repriced_conserves (native_sound (k := k) (Q := Q) (r := r) rh grh f xs bad C d caps) fee
  · exact BitReachedDescentCharge.launch_budget (k := k) (Q := Q) (r := r) rh grh f xs bad C d launch caps

theorem joined_capture_quota {k N n Q r : ℕ} [NeZero N] (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (C d launch : ℕ) (caps : Caps) (fee : Fin 5 → ℕ)
    (draw : Cursor (Option (Reduced N))) (I : PairCode) (screen : BitPrivateDirectDriver.Screen N)
    (agrees : ∀ b c a w, screen b c a w = (ReachedNativePrivateArchive.readSlot rh grh k N n Q r f xs bad C d caps b c a).read w) :
    let m := joinedMeter (k := k) (N := N) (Q := Q) (r := r) rh grh f xs bad C d launch caps fee
    CaptureQuota (captureSlotValue draw screen I) (captureSlotCharge draw m I) (joinedInvariant caps) (joinedReserve caps fee launch) :=
  capture_quota_reached draw screen I
    (joined_meter_conserves (k := k) (Q := Q) (r := r) rh grh f xs bad C d launch caps fee)
    (fun b c a w => (joined_meter_exact (k := k) (Q := Q) (r := r) rh grh f xs bad C d launch caps fee b c a w).trans
      (agrees b c a w).symm)

end BitYPrivate
