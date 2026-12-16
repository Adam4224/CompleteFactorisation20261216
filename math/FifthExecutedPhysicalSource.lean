module

public import FifthExecutedRecognition
public import FifthRecursiveSourceTransaction
public import MainExecutedCoefficientSupport

@[expose] public section

/-! Astra 6.2. A physical fifth-window prime supplied by a private norm
enters the capped search on the same coefficient tape all the way down.
The conclusion measures aborts of the single-evaluation transaction. -/
noncomputable section
namespace FifthExecutedPhysicalSource
open Filter FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open FifthPrintedStoppedSource MainTopRecursiveInterface FifthPhysicalRecursiveSource
open FifthRecursiveSourceExecution (SourceTape)
open FifthExecutedRecognition (source internal)
open MainExecutedGateJoin (RatCoins)
open MainExecutedAlgebraicGate (Coins)
open MainExecutedNormHeight (Supported)
open MainParentChildIncidences (tapeForm)
open MainInternalDepthFirst (budgetScale)
open PrivateWindowMinimum (represented)
open CantorPointCountFibres
open FastEllipticPublished (PublishedTriples)
open scoped Classical Topology
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 5300000

theorem completed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {c : ℝ} (cp : 0<c) (elliptic : PublishedTriples c) (reserve : ℚ) (res : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ) (deg : n+2=mainDegree N) (height : 4≤M N) (odd : Odd N),
    0<N → ¬N.Prime → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀(b : Polynomial (ZMod 2)) (monic : b.Monic) (irr : Irreducible b) (bd : b.natDegree=n+2),
    let base:=physicalBase N n height odd b irr bd
    let A:=asInternal deg monic irr bd base
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),
    ∀xs : List (Option ℤ),xs.length=n+2 → Supported N xs →
    ∀z : KalaiClassLaw.Reduced N,z∈represented (MainFivePrivateClasses.mask A base.form Q r xs) →
    ∀p : ℕ,printedWindow N p → p∣z.a → ∀fieldBad : ℤ,
    let f:=base.form Q r
    let ts := tapes (blocks (MainRoutedRaw.domain N 4 p Q r)
      (RatCoins N×(Coins N×SourceTape N Q r (RatCoins N) (Coins N)))) (FifthPrintedRawQuota.rawCap reserve N)
    budgetScale N * CommonField.mass ts (fun bits=>CommonField.flag
      ((FifthRecursiveSourceTransaction.run (source N n p Q r f xs)
        (internal N n Q r (tapeForm Q r f xs)) fieldBad reserve bits ()).2.failedFlag))≤ts.length := by
  filter_upwards [onePhysicalSource rh grh reserve res,FifthExecutedRecognition.both rh lpp cp elliptic] with N search gates
  intro n deg height odd pos comp rough b monic irr bd base A Q hQ r hr xs len sup z rz p pr dvd fieldBad f ts
  have e : OriginalMainLocalCount.fieldForm A Q r=base.form Q r := OriginalMainLocalCount.fieldForm_at A hQ hr
  have h := search n deg height odd pos comp rough b monic irr bd Q r hQ hr xs len z rz p pr dvd
    (H:=Unit) (GR:=RatCoins N) (GA:=Coins N)
  dsimp only at h
  change (OriginalMainLocalCount.fieldForm A Q r)=f at e
  rw [e] at h
  have bound := gates deg base Q hQ r hr xs sup p
  simp only [FifthRecursiveSourceTransaction.runView]
  exact h (source N n p Q r f xs) (internal N n Q r (tapeForm Q r f xs)) fieldBad () bound.1 bound.2

end FifthExecutedPhysicalSource
#print axioms FifthExecutedPhysicalSource.completed
