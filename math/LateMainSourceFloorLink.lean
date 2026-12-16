module

public import LateInternalFloorMachine
public import LateMainSourceFloor
public import LatePrivatePhysicalSearchCode
import all LateInternalFloorChildren
import all LateInternalFloorTrial
import all LateMainSourceFloor

@[expose] public section

/-! Astra 6.2. Bind the arithmetic decoder to the real top source and its
actual recursively drawn child tapes. No descendant is sampled before
the cached verified attempt asks for it. -/

noncomputable section
namespace LateMainSourceFloorRecursion

open Filter Finset FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth childCeiling levelBits)
open LateInternalGeometry (lower upper)
open MainRoutedSchedule (route)
open LateInternalRecursiveMachine (FamilyTape legal)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open MainInternalRecursiveExecution (Recognizers)
open MainParentChildIncidences (tapeForm)
open FifthSourceIncidence (pointSlope)
open FifthPrintedGateWiring (rationalArgument algebraicArgument)
open FifthPrintedStoppedSource (rawFromInverse rawInverse)
open FifthRecursiveSourceTransaction (point search)
open LateSourceCommonQuota (domain)
open LateMainSourceSearch (Address RatCoins AlgCoins code)
open LatePrivatePhysicalSearch (Coins)
open LateInternalRecursiveMachine (keyAt)
open private liftTape unpack from LateInternalFloorTrial
open private mapped from LateMainSourceFloor
open private loop_mapped from LateInternalFloorChildren
open scoped Classical
set_option maxRecDepth 26500
set_option maxHeartbeats 3000000

def launch {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA : Type}
    (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ) (fuel j q : ℕ) (s : ZMod q)
    (bits : FamilyTape k N Q r GR GA fuel j) : Outcome N Word :=
  if q≤2^lower k N then .row []
  else if ok : legal k N q then (LateInternalFloorMachine.run R bad fuel j (keyAt ok s) bits ()).2
  else .failed

theorem launchCoupled {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {GR GA : Type}
    (R : Recognizers N n Q r F Unit GR GA) (bad : ℤ) (fit : LateInternalFloorMachine.Fit k N Q r)
    (fuel j : ℕ) :
    ∃ E : Equiv.Perm (FamilyTape k N Q r GR GA fuel j),∀q s bits,
      launch R bad fuel j q s bits=(LateInternalPhysicalMachine.launch R bad fuel j q s (E bits) ()).2 := by
  obtain ⟨E,eq⟩:=LateInternalFloorMachine.coupled R bad fit fuel j
  refine ⟨E,?_⟩
  intro q s bits
  by_cases base : q≤2^lower k N
  · simp only [launch,LateInternalPhysicalMachine.launch,if_pos base]
  · by_cases ok : legal k N q
    · simpa only [launch,LateInternalPhysicalMachine.launch,if_neg base,dif_pos ok] using
        congrArg Prod.snd (eq (keyAt ok s) bits ())
    · simp only [launch,LateInternalPhysicalMachine.launch,if_neg base,dif_neg ok]

def descend (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    (i : Fin 5) (q : ℕ) (s : ZMod q) (bits : Coins k N Q r i) : Outcome N Word :=
  launch (LateInternalExecutedRecognition.internal k N n Q r (tapeForm Q r f xs))
    fieldBad N.size.size (route i) q s bits

theorem sourceFit {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
      LateInternalFloorMachine.Fit k N Q r ∧ ∀i : Fin 5,16≤M N*sourceWidth k N i := by
  filter_upwards [LateInternalFloorMachine.fits late,LateInternalGeometry.reserveReady late]
    with N fit ready
  intro Q hQ r hr
  have f := fit Q hQ r hr
  refine ⟨f,?_⟩
  intro i
  unfold sourceWidth
  cases route i with
  | zero =>
    exact (f.boxes 0).trans (Nat.mul_le_mul_left _
      (LateInternalGeometry.widthMonotone k N ready.2.2.2.2.1))
  | succ j => exact f.boxes j

end LateMainSourceFloorRecursion
