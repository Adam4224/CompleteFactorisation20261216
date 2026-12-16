module

public import BitGenusAnalyticClosure
public import BitGenusLatticeCurves
public import BitVeluFamilyCompositeSource
public import BitProbeArithmeticInput
public import BitOrderedSeedSuccess

@[expose] public section

/-! Numerical seed success using the proved genus-two class bound.
The remaining genus-two input is the odd orbit injection. A geometric
realization of the explicit polarized lattices would suffice for it. -/
namespace BitGenusArithmeticHandoff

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

theorem pointCount (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (realization : BitGenusLatticeCurves.RealizationInput) :
    CantorPointCountFibres.LPPPointCountFibres :=
  BitGenusAnalyticClosure.pointCount rh grh (BitGenusLatticeCurves.oddOrbit realization)

theorem pointCount_of_jacobians (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (realization : BitGenusLatticeCurves.JacobianInput) :
    CantorPointCountFibres.LPPPointCountFibres :=
  pointCount rh grh (BitGenusLatticeCurves.fromJacobian realization)

theorem numerical {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (geometry : BitGenusPlaneExceptions.OddOrbitInput)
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
          S T large jp env pool widths rh grh C d bits)) := by
  obtain ⟨c, hc, probe⟩ := sources primeIdeal stark inherit
  exact BitOrderedSeedSuccess.numerical late rh grh
    (BitGenusAnalyticClosure.pointCount rh grh geometry)
    EllipticEpsteinTarget.triplePrice_pos (BitVeluFamilyCompositeSource.target grh ordinary) hc probe

end BitGenusArithmeticHandoff

set_option linter.hashCommand false in
#print axioms BitGenusArithmeticHandoff.pointCount
set_option linter.hashCommand false in
#print axioms BitGenusArithmeticHandoff.pointCount_of_jacobians
set_option linter.hashCommand false in
#print axioms BitGenusArithmeticHandoff.numerical
