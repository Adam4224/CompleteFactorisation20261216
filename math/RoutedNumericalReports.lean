module

public import RoutedPhysicalInputs
public import RoutedSourceTransactionBounds

@[expose] public section

/-! Astra 6.2. The same finite numerical recognizers and genuine ordered
child recursion implement all five routes from a physical private norm. -/
noncomputable section
namespace RoutedNumericalReports
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open MainRoutedSchedule MainTopRecursiveInterface
open MainParentChildIncidences (tapeForm)
open MainExecutedGateJoin (RatCoins)
open MainExecutedAlgebraicGate (Coins)
open MainExecutedNormHeight (Supported)
open FifthExecutedRecognition (internal)
open FifthPrintedGateWiring (rationalArgument algebraicArgument missesFromTrees)
open RoutedExecutedChildren (start)
open OriginalMainLocalCount (fieldForm)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxRecDepth 18000
set_option maxHeartbeats 45000000

abbrev Children (N Q r : ℕ) (j : Fin 5) := RoutedExecutedDescendants.AllTape N Q r j (RatCoins N) (Coins N)

def code (N n p Q r : ℕ) (j : Fin 5) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) :
    RoutedSourceTransaction.Code N p (y N) (childCeiling N j) (MainRoutedRaw.domain N j p Q r)
      (rationalArgument p Q r) (algebraicArgument n Q r f xs) Unit (RatCoins N) (Coins N) (Children N Q r j) where
  rational _ v t := (MainExecutedRationalGate.report N (y N) (rationalArgument p Q r v) t).report (y N)
  algebraic _ v _ t := (MainExecutedAlgebraicGate.report N (start N j) true (algebraicArgument n Q r f xs v) t).report (childCeiling N j)
  resume _ _ := ()
  cont _ v _ _ alg bits := RoutedExecutedDescendants.run j (internal N n Q r (tapeForm Q r f xs)) bad v alg.factors () bits

private theorem inSubset {S T : Finset FieldIncidences.Point} (inc : S⊆T) (x : FieldIncidences.Point) (h : x∈S) : x∈T := inc h

theorem gates (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (elliptic : PublishedTriples c) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ}(deg : n+2=mainDegree N),0<N → ¬N.Prime →
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) b),
    let A:=asInternal deg mo ir bd base
    ∀(j : Fin 5)(p Q r : ℕ),Tagged N j p → Q∈fieldPrimes (M N) → r∈offsets (M N) →
    ∀xs : List (Option ℤ),xs.length=n+2 → Supported N xs → ∀reserve : ℚ,
    RoutedPhysicalInputs.Prices A j p Q r xs reserve → ∀bad : ℤ,
    RoutedSourceTransaction.GateBounds (code N n p Q r j (fieldForm A Q r) xs bad)
      (MainRoutedRaw.rationalPoints N j p Q r) (MainRoutedRaw.ordinaryPoints N n j p Q r (fieldForm A Q r) xs)
      (RoutedExecutedChildren.points A j p Q r xs) := by
  filter_upwards [RoutedExecutedChildren.levels,RoutedExecutedChildren.usable,MainExecutedGateJoin.sources rh lpp,
    MainExecutedAlgebraicGate.gate rh lpp cp elliptic,MainPrintedNormArguments.sources,
    FifthExecutedRecognition.both rh lpp cp elliptic,RoutedExecutedDescendants.budget rh grh] with N levels mark rat alg heights recGate descend
  intro n deg pos comp rough b mo ir bd base A j p Q r tag hQ hr xs len supported reserve price bad
  have eqF : fieldForm A Q r=base.form Q r := OriginalMainLocalCount.fieldForm_at A hQ hr
  have anchor : FieldIncidences.evaluation (fieldForm A Q r) (r,Q)=(N:ℤ) := by
    rw [eqF]; exact (base.valid Q hQ r hr).2.2.2.1
  have rGate := (recGate deg base Q hQ r hr xs supported p).2
  have recBound : MainInternalRecursiveExecution.GateBounds (internal N n Q r (tapeForm Q r (fieldForm A Q r) xs)) :=
    eqF.symm ▸ rGate
  obtain ⟨lo,hi,_⟩:=levels j
  have inZ (v : FieldIncidences.Point) (hv : v∈RoutedExecutedChildren.points A j p Q r xs) :
      v∈MainRoutedRaw.ordinaryPoints N n j p Q r (fieldForm A Q r) xs := inSubset price.clean v hv
  have inR (v : FieldIncidences.Point) (hv : v∈RoutedExecutedChildren.points A j p Q r xs) :
      v∈MainRoutedRaw.rationalPoints N j p Q r := inSubset price.ordinary v (inZ v hv)
  have inD (v : FieldIncidences.Point) (hv : v∈RoutedExecutedChildren.points A j p Q r xs) :
      v∈MainRoutedRaw.domain N j p Q r := inSubset price.rational v (inR v hv)
  have ratClean (v : FieldIncidences.Point) (hv : v∈RoutedExecutedChildren.points A j p Q r xs) :=
    @MainRoutedGate.rationalCleanPoint j N p Q r tag.1 hQ hr v (inR v hv)
  constructor
  · intro v hv raw fs ok
    exact @MainRoutedGate.rationalVerifiedPoint j N p Q r tag.1 hQ hr price.below v hv raw fs ok
  · intro v hv fs ok
    exact @MainRoutedGate.algebraicVerifiedPoint j N n p Q r (fieldForm A Q r) xs price.done v hv fs ok
  · intro v hv
    exact (ratClean v hv).1
  · intro _ v hv
    have sm := (ratClean v hv).2
    exact (Nat.mul_le_mul_left 16 (missesFromTrees N (y N) (MainExecutedRationalGate.report N (y N) (rationalArgument p Q r v)) sm)).trans
      (rat j p Q r hr v (inD v hv) sm)
  · intro _ v _ hv _ _
    let a:=algebraicArgument n Q r (fieldForm A Q r) xs v
    have sm := @MainRoutedGate.algebraicCleanPoint j N n p Q r (fieldForm A Q r) xs v (inZ v hv)
    have fit := heights deg base Q hQ r hr xs supported j p v (inD v hv)
    rw [←eqF] at fit
    have pay:=alg (start N j) true a lo hi (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) fit
      (fun q pr above div cap=>MainInternalRecognizable.passing A N.size.size (start N j) q Q r pr _ xs
        (mark A j p Q r xs tag hQ hr len rough anchor v hv q pr above cap div).2)
    exact (Nat.mul_le_mul_left 16 (missesFromTrees N (childCeiling N j) (MainExecutedAlgebraicGate.report N (start N j) true a) sm)).trans pay
  · intro h v g t hv accepted
    exact descend n p Q r A j xs deg pos comp rough tag hQ hr len anchor
      (internal N n Q r (tapeForm Q r (fieldForm A Q r) xs)) bad recBound v hv ((code N n p Q r j (fieldForm A Q r) xs bad).algebraic h v g t).factors () accepted

end RoutedNumericalReports
#print axioms RoutedNumericalReports.gates
