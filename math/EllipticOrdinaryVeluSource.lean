module

public import EllipticFiniteGeneratedKernel
public import EllipticVeluPointDual
public import EllipticOrdinaryLowerRecognition

@[expose] public section

/-! Astra 6.2. The target-only recognition law from one ordinary base
curve in each trace class. Integer-normalized orbit data, finite quotient
kernels, and the point duals are assembled by their native constructors. -/
noncomputable section
namespace EllipticOrdinaryVeluSource
open EllipticTraceExceptions EllipticOrdinaryTarget EllipticOrdinaryLocalMass
open EllipticGeneratedKernel EllipticFiniteGeneratedKernel EllipticPrimeLocalBasis
open EllipticOrdinaryDualClearing (FrobeniusDual)
open EllipticSeparableOrdinaryMass (pointsEq populate)
open EllipticPrimitiveOrdinaryMass (AtBase CompositeTrace weakGeometry)
open FastEllipticPublished (centred)
open FastEllipticShortOrbits (Auto)
open scoped WeierstrassCurve.Affine
set_option maxHeartbeats 6500000
set_option maxRecDepth 15000

/-- A single ordinary curve and the rational-coordinate lifts into its
geometric point group. The two integral bounds express commensurability
with the standard lattice away from the characteristic. -/
structure LiftSource (p m : ℕ) [Fact p.Prime] where
  base : Curves p m
  lifts : EllipticVeluFamily.SourceLifts base
  integral : killsIntegral lifts
  denominator : ℤ
  bound : boundedIntegral lifts denominator
  unit : ¬(p:ℤ)∣denominator

variable {p m : ℕ} [Fact p.Prime]

def basis (L : LiftSource p m) (ordinary : ordinaryTrace p m) (q : Forms p m) :
    Normalization p (trace p m) (reducedMatrix q).1 :=
  scaled (normal (reducedMatrix q) ordinary) L.denominator L.unit

/-- The smoothness and pointed coordinate realization of the stable
kernel quotient are the remaining existence conditions for Vélu. -/
def Decodes (L : LiftSource p m) (ordinary : ordinaryTrace p m) : Prop :=
  ∀ q : Forms p m,
    letI : Finite (generated L.lifts (basis L ordinary q)) :=
      finite_generated L.lifts (basis L ordinary q) L.integral
    Nonempty (EllipticVeluQuotient.Decoded (generated L.lifts (basis L ordinary q))
      (stable L.lifts (basis L ordinary q)))

def source (L : LiftSource p m) (ordinary : ordinaryTrace p m) (decoded : Decodes L ordinary) :
    EllipticVeluFamily.Source L.base where
  lifts := L.lifts
  basis := basis L ordinary
  finite q := finite_generated L.lifts (basis L ordinary q) L.integral
  inclusion q ell := scaled_inclusion L.lifts (normal (reducedMatrix q) ordinary) L.denominator L.unit L.bound ell
  decoded := decoded

variable {c : Curves p m}

/-- Once the quotient is decoded, its point dual and the short-coordinate
automorphisms have canonical constructions. The remaining relations are
the Frobenius trace and norm and the two composite trace identities. -/
structure TraceSource (S : EllipticVeluFamily.Source c) where
  frobenius : FrobeniusDual (EllipticVeluFamily.actual S)
  matching : ∀ q r : Forms p m,
    ∀ e : EllipticVeluFamily.selected S r=EllipticVeluFamily.selected S q,
      Nonempty (CompositeTrace frobenius (EllipticVeluPointDual.actual S q)
        (EllipticVeluPointDual.actual S r) (pointsEq e))
  scalar : ∀ q : Forms p m,∀ u : Auto (EllipticVeluFamily.selected S q),
    Nonempty (CompositeTrace frobenius (EllipticVeluPointDual.actual S q)
      (EllipticVeluPointDual.actual S q) (EllipticShortPointScaling.actual _ u))

def atBase (S : EllipticVeluFamily.Source c) (T : TraceSource S) : AtBase p m c where
  Q := EllipticVeluFamily.actual S
  usesBase := rfl
  F := T.frobenius
  dual := EllipticVeluPointDual.actual S
  matched := T.matching
  scaled q u := ⟨EllipticShortPointScaling.canonicalScaled T.frobenius
    (EllipticVeluPointDual.actual S q) u (Classical.choice (T.scalar q u))⟩

/-- One base and its geometric source per ordinary trace class suffice. -/
def OrdinarySource : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],3<p → ∀ m,centred p m → ∀ ordinary : ordinaryTrace p m,
    ∃ L : LiftSource p m,∃ decoded : Decodes L ordinary,
      Nonempty (TraceSource (source L ordinary decoded))

theorem mass (H : OrdinarySource) : OrdinaryMassLower := by
  apply oneSided
  intro p hp p3 m middle ordinary
  obtain ⟨L,decoded,⟨T⟩⟩ := H p p3 m middle ordinary
  exact ⟨populate p3 ordinary
    (weakGeometry (discrRange hp.out.pos middle).2.1 ordinary (atBase (source L ordinary decoded) T))⟩

theorem target (grh : CharacterAbel.GRH) (H : OrdinarySource) :
    FastEllipticTargetOnly.TargetTriples EllipticEpsteinTarget.triplePrice :=
  EllipticOrdinaryLowerRecognition.target grh (mass H)

end EllipticOrdinaryVeluSource
set_option linter.hashCommand false in
#print axioms EllipticOrdinaryVeluSource.target
