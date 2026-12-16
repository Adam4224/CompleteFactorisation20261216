module

public import EllipticOrdinaryLowerRecognition
public import EllipticPrimitiveOrdinaryMass
public import LateSharpPacketRate

@[expose] public section

/-! Astra 6.2. The original late stopped input and packet laws now use
ordinary elliptic geometry at both primes. -/
noncomputable section
namespace LatePrimitiveOrdinaryRecognition
open Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open LateOpenedFieldColumns (Seed)
open MainPrivateGenusLimit (Rough squareMapCard)
open CantorPointCountFibres (LPPPointCountFibres)
open EllipticSeparableOrdinaryMass (TraceExistence)
open EllipticPrimitiveOrdinaryMass (Geometry lower)
open scoped Classical Topology
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7800000
set_option synthInstance.maxSize 6000

/-- The sharp inverse-genus bound on the actual stopped packet sampler. -/
theorem packet {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) (ordinary : TraceExistence) (geometry : Geometry)
    {cProbe : ℝ} (probePos : 0<cProbe) (source : PhysicalProbeSourceLaw.Sources cProbe) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → ∀ n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀ (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
      (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v))),
    ∃ widths,1/(5*(squareMapCard (u*v):ℝ))≤LateStoppedFactorRate.probability S T large jp env pool widths (fun p=>decide p.Prime) :=
  LateSharpPacketRate.actual late rh grh lpp EllipticOrdinaryLowerRecognition.constant_pos
    (EllipticOrdinaryLowerRecognition.both grh (lower ordinary geometry)) probePos source

/-- The actual stopped-input law on every admissible rough composite and any
fixed generated late schedule. -/
theorem input {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) (ordinary : TraceExistence) (geometry : Geometry)
    {cProbe : ℝ} (probePos : 0<cProbe) (source : PhysicalProbeSourceLaw.Sources cProbe)
    (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,1<N → N.Coprime 6 → Odd N → Rough N → ¬N.Prime →
    (¬∃ b e : ℕ,1<b ∧ 1<e ∧ b^e=N) →
    Nonempty (LateInputSeeds.Instance k N) ∧ ∀ i : LateInputSeeds.Instance k N,
      ∃ w,exp (-(η*H N))≤LateStoppedInput.chance i w :=
  LateStoppedInput.actual late rh grh lpp EllipticOrdinaryLowerRecognition.constant_pos
    (EllipticOrdinaryLowerRecognition.both grh (lower ordinary geometry)) probePos source η ηp

end LatePrimitiveOrdinaryRecognition
set_option linter.hashCommand false in
#print axioms LatePrimitiveOrdinaryRecognition.packet
set_option linter.hashCommand false in
#print axioms LatePrimitiveOrdinaryRecognition.input
