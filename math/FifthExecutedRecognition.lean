module

public import MainExecutedAlgebraicGate
public import MainPrintedNormArguments
public import FifthPhysicalRecursiveSource

@[expose] public section

/-! Astra 6.2. The two source reports and every recursive rational
and algebraic report are executed on addressed fair-bit blocks. -/
noncomputable section
namespace FifthExecutedRecognition
open Filter Finset FifthWindowCase FifthIncoming FifthOwnRationalPopulation MainRoutedSchedule
open FifthIncomingNormalization (M y)
open MainActualDescentDepth (step)
open MainParentChildIncidences (tapeForm)
open MainExecutedNormHeight (Supported)
open MainExecutedGateJoin (RatCoins Algebraic)
open MainExecutedAlgebraicGate (Coins)
open FifthPrintedGateWiring (TreeResult incompleteTrees rationalArgument algebraicArgument)
open FifthRecursiveSourceExecution (SourceRecognizers)
open FifthRecursiveSourceSearch (SourceBounds)
open MainInternalRecursiveExecution (Recognizers GateBounds)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open scoped Classical Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 4600000

def alg (N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) : Algebraic N n Q r F Unit (Coins N) where
  recognize e p _ v _ := MainExecutedAlgebraicGate.report N (step N e)
    (decide (MainInternalRationalOddsScale.high N e)) (FieldIncidences.norm F v/p)
  enter := fun _ _ s _ _ _=>s
  resume := fun _ _ s _ _ _=>s

abbrev internal (N n Q r : ℕ) (F : FieldIncidences.Form (n+2)) :=
  MainExecutedGateJoin.attach (alg N n Q r F)

def source (N n p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    SourceRecognizers N n p Q r f xs Unit (RatCoins N) (Coins N) where
  rational _ v := MainExecutedRationalGate.report N (y N) (rationalArgument p Q r v)
  algebraic _ v _ := MainExecutedAlgebraicGate.report N (firstBits N) true (algebraicArgument n Q r f xs v)
  enter := fun s _ _ _=>s
  resume := fun s _=>s

theorem both (rh : RiemannHypothesis) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (elliptic : PublishedTriples c) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ},n+2=mainDegree N →
    ∀{b : Polynomial (ZMod 2)} (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀xs : List (Option ℤ),Supported N xs →
    ∀p : ℕ,SourceBounds (source N n p Q r (base.form Q r) xs) ∧
      GateBounds (internal N n Q r (tapeForm Q r (base.form Q r) xs)) := by
  filter_upwards [MainRoutedTopOwn.topGeometry,MainExecutedGateJoin.sources rh lpp,MainExecutedGateJoin.gates rh lpp,
    MainExecutedAlgebraicGate.gate rh lpp cp elliptic,MainPrintedNormArguments.sources,
    MainPrintedNormArguments.internal,MainActualDescentDepth.half] with N geom rat ratGate algPrice hS hI dec
  intro n deg b base Q hQ r hr xs supported p
  let f := base.form Q r
  let F := tapeForm Q r f xs
  have same : childCeiling N 4=2^firstBits N := (geom 4 (by decide)).2
  constructor
  · constructor
    · intro _ v hv sm
      exact rat 4 p Q r hr v hv sm
    · intro _ v _ hv sm good _ _
      have bound := hS deg base Q hQ r hr xs supported 4 p v hv
      have pos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)
      have pay := algPrice (firstBits N) true (algebraicArgument n Q r f xs v)
        (le_max_left _ _) le_rfl pos bound (fun q qp cut divides _=>good q qp cut divides)
      rw [same]
      exact pay
  · apply ratGate (alg N n Q r F) hr
    intro e k lo hi _ _ _ _ v _ hv sm good _ _
    have bound := hI deg base Q hQ r hr xs supported e lo hi k v hv
    have pos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)
    have bot : baseBits N≤step N e := le_max_left _ _
    have headroom := dec e lo hi
    have top : step N e≤firstBits N := by omega
    exact algPrice (step N e) (decide (MainInternalRationalOddsScale.high N e))
      (FieldIncidences.norm F v/k.1.val) bot top pos bound (fun q qp cut divides _=>good q qp cut divides)

end FifthExecutedRecognition
#print axioms FifthExecutedRecognition.both
