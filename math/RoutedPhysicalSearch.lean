module

public import RoutedNumericalReports

@[expose] public section

/-! Astra 6.2. The physical finite-schedule search in each source window
runs through its own cutoff and consumes the original field throughout. -/
noncomputable section
namespace RoutedPhysicalSearch
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainRoutedSchedule MainTopRecursiveInterface
open MainExecutedGateJoin (RatCoins)
open MainExecutedAlgebraicGate (Coins)
open MainExecutedNormHeight (Supported)
open OriginalMainLocalCount (fieldForm)
open RoutedNumericalReports (code Children)
open RoutedExecutedChildren (passes)
open FifthPrintedStoppedSource (algebraicInverse rawInverse)
open MainInternalDepthFirst (budgetScale)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

abbrev Addresses (N : ℕ) (j : Fin 5) (p Q r : ℕ) (reserve : ℚ) :=
  RoutedSourceTransaction.SearchTape N (MainRoutedRaw.domain N j p Q r) (RatCoins N) (Coins N)
    (Children N Q r j) (rawInverse reserve N)

def search (N n : ℕ) (A : OriginalMainLocalCount.BaseFamily N n) (j : Fin 5) (p Q r : ℕ)
    (xs : List (Option ℤ)) (bad : ℤ) (reserve : ℚ) (bits : Addresses N j p Q r reserve) :=
  RoutedSourceTransaction.run (code N n p Q r j (fieldForm A Q r) xs bad)
    (algebraicInverse reserve N) (rawInverse reserve N) bits ()

theorem completed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (elliptic : PublishedTriples c) (reserve : ℚ) (rr : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ}(deg : n+2=mainDegree N),0<N → ¬N.Prime →
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    let A:=asInternal deg mo ir bd base
    ∀(j : Fin 5)(p Q r : ℕ),Tagged N j p → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀xs : List (Option ℤ),xs.length=n+2 → Supported N xs → passes A j p Q r xs → ∀bad : ℤ,
    budgetScale N*((univ : Finset (Addresses N j p Q r reserve)).filter
      (fun bits=>(search N n A j p Q r xs bad reserve bits).2.failedFlag=true)).card ≤
      Fintype.card (Addresses N j p Q r reserve) := by
  filter_upwards [RoutedPhysicalInputs.prices rh grh reserve rr,RoutedNumericalReports.gates rh grh lpp cp elliptic]
    with N allPrices allGates
  intro n deg pos comp rough b mo ir bd base A j p Q r tag hQ hr xs len sup pass bad
  have price := allPrices deg rough b mo ir bd base j p Q r tag hQ hr xs pass
  have gate := allGates deg pos comp rough b mo ir bd base j p Q r tag hQ hr xs len sup reserve price bad
  exact RoutedSourceTransaction.abortCard _ gate price.rational price.ordinary price.clean
    (algebraicInverse reserve N) (rawInverse reserve N) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    price.algebraic price.candidates price.raw ()

end RoutedPhysicalSearch
#print axioms RoutedPhysicalSearch.completed
