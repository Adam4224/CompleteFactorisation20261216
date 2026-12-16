module

public import LatePrivateSourceListCode
public import LateMainSourceWordSupport
public import LateInternalAtPhysicalRoot
public import LateInternalExecutedRecognition
public import FastEllipticWeightedSource
public import LateInternalPhysicalMachine

@[expose] public section

/-! Astra 6.2. This is the late private source driver with the actual
internal finite machine as its continuation, on the original field tape. -/
noncomputable section
namespace LatePrivatePhysicalSearch
open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open MainPrivateGenusLimit (Rough)
open MainRoutedSchedule (route)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open MainInternalDepthFirst (budgetScale)
open MainPrivateScreenReports (State launchable)
open MainParentChildIncidences (tapeForm)
open LateInternalRecursiveMachine (FamilyTape)
open LatePrivateSourceList (Tapes execute)
open LateInternalExecutedRecognition (internal)
open LateMainSourceFirstStep (Child address bound)
open LateMainSourceSearch (NextPrice)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open PrivateWindowMinimum (represented)
open LatePrivateSourceCoverage (mask)
open KalaiClassLaw (Reduced)
open NativeLateMainJointLaw (Tape law accepted)
open OriginalFieldLaw FiniteExpectation
open scoped Topology Classical
set_option maxRecDepth 27000
set_option maxHeartbeats 12000000

abbrev Coins (k N Q r : ℕ) (i : Fin 5) :=
  FamilyTape k N Q r (MainExecutedGateJoin.RatCoins N) (LateInternalExecutedAlgebraic.Coins k N) N.size.size (route i)

def descend (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    (i : Fin 5) (q : ℕ) (s : ZMod q) (bits : Coins k N Q r i) : Outcome N Word :=
  (LateInternalRecursiveMachine.launch (internal k N n Q r (tapeForm Q r f xs))
    fieldBad N.size.size (route i) q s bits ()).2

abbrev Addresses (k N Q r : ℕ) (fs : SmallPart.Factors) :=
  Tapes k N Q r (Coins k N Q r) fs

instance blockNonempty (k N Q r p : ℕ) : Nonempty (LatePrivateSourceList.Block k N Q r (Coins k N Q r) p) := by
  let i := PrivateFactorSearchLoop.slot N p
  let D := LateSourceCommonQuota.domain k N i p Q r
  letI : Nonempty (Fin (FifthOwnRawSearch.rankSpace D.card)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  change Nonempty (MainInternalChildLoop.Tape
    (RoutedSourceTransaction.RankBlock D (LateMainSourceSearch.RatCoins N) (LateMainSourceSearch.AlgCoins k N i)
      (MainInternalChildLoop.Tape (Coins k N Q r i) (N.size+1))) _)
  infer_instance

instance addressesNonempty (k N Q r : ℕ) (fs : SmallPart.Factors) : Nonempty (Addresses k N Q r fs) :=
  PrivateFactorSearchLoop.liveCoins _ _

def run (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    (fs : SmallPart.Factors) (bits : Addresses k N Q r fs) : Outcome N (List ((ℕ×ℕ)×Word)) :=
  execute k N n Q r f xs fieldBad (descend k N n Q r f xs fieldBad) fs bits

/-- Use the read-on-reach internal machine as the actual child driver.
The normalized finite address law is the proof model for this call. -/
def physicalDescend (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    (i : Fin 5) (q : ℕ) (s : ZMod q) (bits : Coins k N Q r i) : Outcome N Word :=
  (LateInternalPhysicalMachine.launch (internal k N n Q r (tapeForm Q r f xs))
    fieldBad N.size.size (route i) q s bits ()).2

theorem descendMatches (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) :
    physicalDescend k N n Q r f xs fieldBad=descend k N n Q r f xs fieldBad := by
  funext i q s bits
  exact congrArg Prod.snd (LateInternalPhysicalMachine.launchMatches (internal k N n Q r (tapeForm Q r f xs))
    fieldBad N.size.size (route i) q s bits ())

def physicalRun (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (fieldBad : ℤ)
    (fs : SmallPart.Factors) (bits : Addresses k N Q r fs) : Outcome N (List ((ℕ×ℕ)×Word)) :=
  execute k N n Q r f xs fieldBad (physicalDescend k N n Q r f xs fieldBad) fs bits

theorem runMatches (k N n Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (fieldBad : ℤ) :
    physicalRun k N n Q r f xs fieldBad=run k N n Q r f xs fieldBad := by
  unfold physicalRun run
  rw [descendMatches]


end LatePrivatePhysicalSearch
