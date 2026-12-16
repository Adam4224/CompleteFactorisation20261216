module

public import BitGenusArithmeticHandoff
public import BitGenusCMJacobians
public import BitGenusDirichletGRH436

@[expose] public section

/-! Apply the verified CM realization to the existing arithmetic handoff.
The genus-two fibre bound now needs only RH and Dirichlet GRH.
The numerical conclusion retains its elliptic and probe hypotheses. -/
namespace BitGenusVerifiedHandoff

open Filter FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open MainPrivateGenusLimit (Rough squareMapCard)
open NativeMixedLedger (FieldSlot)
open FairStoppedSuffix.Reader (uniform)
open BitProbeArithmeticInput
open scoped Classical Topology

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

theorem pointCount (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    CantorPointCountFibres.LPPPointCountFibres :=
  BitGenusArithmeticHandoff.pointCount_of_jacobians rh grh BitGenusCM.CM.jacobian_input

open BitGenusDirichletGRHImport in
theorem pointCount_of_alpoge_claude (rh : RiemannHypothesis)
    (nonvanishing : DirichletLNonvanishingRightOfHalf) (zeros : DirichletLZerosOnLine) :
    CantorPointCountFibres.LPPPointCountFibres :=
  pointCount rh (ofDirichletLFunction nonvanishing zeros)

theorem numerical {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ordinary : EllipticSeparableOrdinaryMass.TraceExistence)
    {zero : RealZero} (primeIdeal : WeightedPrimeIdealTheorem zero)
    (stark : StarkDescent zero) (inherit : QuadraticInheritance zero) :
    ∀ᶠ N : ℕ in atTop, ∀ odd : Odd N, Rough N → ∀ u v : ℕ, ∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    ∀ eq : u*v=N, u.Coprime (3*v) → ∀ n m : ℕ, n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀ (hmain : 4≤M (u*v)) (haux : 4≤fieldHeight k (u*v))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    let S := BitOrderedBaseSeed.seed (u*v) n (M (u*v)) (eq.symm ▸ odd) hmain
    let T := BitOrderedBaseSeed.seed (u*v) m (fieldHeight k (u*v)) (eq.symm ▸ odd) haux
    ∃ widths : ∀ i : FieldSlot (u*v).size,
      NativeMixedPrepared.Family.width (N:=u*v) i≤LateUniformProbeFamily.width (u*v),
    ∀ C d : ℕ, ∃ B : ℕ, ∀ L : ℕ, B≤L → (41013/524288:ℝ)/(squareMapCard (u*v):ℝ)≤
      uniform L (fun bits=>BitSeededSuccess.scoreRun
        (BitSeededFactor.run NativeLiteralPrimeTest.test (NativeLiteralPrimeTest.correct rh grh)
          S T large jp env pool widths rh grh C d bits)) :=
  BitGenusArithmeticHandoff.numerical late rh grh BitGenusCM.CM.odd_orbit
    ordinary primeIdeal stark inherit

end BitGenusVerifiedHandoff

set_option linter.hashCommand false in
#print axioms BitGenusVerifiedHandoff.pointCount
set_option linter.hashCommand false in
#print axioms BitGenusVerifiedHandoff.pointCount_of_alpoge_claude
set_option linter.hashCommand false in
#print axioms BitGenusVerifiedHandoff.numerical
