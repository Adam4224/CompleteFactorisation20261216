module

public import EllipticUntaggedQuotients
public import EllipticPrimitiveOrdinaryMass

@[expose] public section

/-! Astra 6.2. The primitive ordinary geometry may be instantiated on the
raw supported quotient outputs. Their common order is established by
the geometric-point count comparison. -/
noncomputable section
namespace EllipticUntaggedOrdinaryGeometry
open EllipticTraceExceptions EllipticOrdinaryTarget EllipticOrdinaryLocalMass
open EllipticUntaggedQuotients EllipticOrdinaryDualClearing
open EllipticSeparableOrdinaryMass (TraceExistence pointsEq)
open EllipticPrimitiveOrdinaryMass (QuotientDual CompositeTrace ScaledTraces Geometry)
open FastEllipticPublished FastEllipticShortOrbits
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 12000

structure AtBase (p m : ℕ) [Fact p.Prime] (base : Curves p m) where
  raw : RawFamily base
  F : FrobeniusDual (raw.tag base)
  dual : ∀ q : Forms p m, QuotientDual (raw.tag base) q
  matching : ∀ q r (e : (raw.tag base).realised r=(raw.tag base).realised q),
    Nonempty (CompositeTrace F (dual q) (dual r) (pointsEq e))
  scaled : ∀ q (u : Auto ((raw.tag base).realised q)), Nonempty (ScaledTraces F (dual q) u)

def AtBase.tag {p m : ℕ} [Fact p.Prime] {base : Curves p m} (H : AtBase p m base) :
    EllipticPrimitiveOrdinaryMass.AtBase p m base where
  Q := H.raw.tag base
  usesBase := rfl
  F := H.F
  dual := H.dual
  matched := H.matching
  scaled := H.scaled

def RawGeometry : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],3<p → ∀ m,centred p m → ordinaryTrace p m →
    ∀ c : Curves p m, Nonempty (AtBase p m c)

theorem geometry (H : RawGeometry) : Geometry := by
  intro p _ p3 m middle ord base
  obtain ⟨raw⟩ := H p p3 m middle ord base
  exact ⟨raw.tag⟩

theorem lower (traceExists : TraceExistence) (H : RawGeometry) : OrdinaryMassLower :=
  EllipticPrimitiveOrdinaryMass.lower traceExists (geometry H)

end EllipticUntaggedOrdinaryGeometry
set_option linter.hashCommand false in
#print axioms EllipticUntaggedOrdinaryGeometry.lower
