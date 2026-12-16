module

public import LateMainSourceFloorLink
public import LateInternalFloorClock

@[expose] public section

/-! Astra 6.2. The smooth-part stage may hand the private descent any
checked factor list for a reduced positive norm up to N. On each such
reached state the arithmetic implementation has the same full outcome
law as the stopped native descent and carries its explicit work bound. -/
noncomputable section
namespace LatePrivateDescendantMeter

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open MainRoutedSchedule (route)
open NativeLateMainJointLaw (Tape law)
open MainPrivateScreenReports (State)
open LatePrivatePhysicalSearch (Coins Addresses)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainParentChildIncidences (tapeForm)
open LateInternalRecursiveMachine (legal)
open LateInternalGeometry (lower)
open LateInternalChargedWork (localWork poly)
open LateInternalRecursiveMachine (keyAt)
open scoped Classical
set_option maxRecDepth 25000
set_option maxHeartbeats 9700000

def descendantWork (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (C d : ℕ) (i : Fin 5) (q : ℕ) (s : ZMod q) (bits : Coins k N Q r i) : ℕ :=
  if q≤2^lower k N then 0
  else if ok : legal k N q then
    LateInternalFloorClock.work (localWork k N C d) (poly N C d)
      (LateInternalExecutedRecognition.internal k N n Q r (tapeForm Q r f xs))
      bad N.size.size (route i) (keyAt ok s) bits ()
  else 0

theorem descendantBound {k : ℕ} (late : 15≤k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀{n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (i : Fin 5) (q : ℕ) (s : ZMod q) (bits : Coins k N Q r i),
    (descendantWork k N n Q r f xs bad C d i q s bits:ℝ)≤exp ((958/1000:ℝ)*H N) := by
  filter_upwards [LateInternalFloorClock.total late C d] with N price
  intro n Q r f xs bad i q s bits
  unfold descendantWork
  by_cases base : q≤2^lower k N
  · simp only [if_pos base,Nat.cast_zero,(exp_pos _).le]
  · by_cases ok : legal k N q
    · simpa only [if_neg base,dif_pos ok] using
        price (LateInternalExecutedRecognition.internal k N n Q r (tapeForm Q r f xs))
          bad (route i) (keyAt ok s) bits ()
    · simp only [if_neg base,dif_neg ok,Nat.cast_zero,(exp_pos _).le]

end LatePrivateDescendantMeter
set_option linter.hashCommand false in
#print axioms LatePrivateDescendantMeter.descendantBound
