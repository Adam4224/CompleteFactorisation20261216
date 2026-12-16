module

public import BitVeluOrdinarySource
public import BitEllipticFrobeniusCharacteristic

@[expose] public section

/-! Astra 6.2. The ordinary target caller uses the actual finite-kernel
addition law and the actual base Frobenius trace and norm. Its
remaining input consists of the trace-class lift and the two
composite traces. -/
noncomputable section
namespace BitVeluOrdinaryCharacteristicSource
open EllipticOrdinaryTarget EllipticOrdinaryLocalMass EllipticOrdinaryVeluSource
open EllipticOrdinaryVeluAdditiveSource
open EllipticPrimitiveOrdinaryMass (CompositeTrace)
open EllipticSeparableOrdinaryMass (pointsEq)
open FastEllipticPublished (centred)
open FastEllipticShortOrbits (Auto)

variable {p m : ℕ} [Fact p.Prime]

def actualSource (L : LiftSource p m) (ordinary : ordinaryTrace p m) (p3 : 3<p) :
    EllipticVeluFamily.Source L.base :=
  source L ordinary (decodes L ordinary p3 (BitVeluOrdinarySource.additions L ordinary p3))

variable {c : Curves p m}

def actualFrobenius (S : EllipticVeluFamily.Source c) (p3 : 3<p) :=
  BitEllipticFrobeniusCharacteristic.actualDual (EllipticVeluFamily.actual S) p3

structure CompositeSource (S : EllipticVeluFamily.Source c) (p3 : 3<p) : Prop where
  matching : ∀ q r : Forms p m,
    ∀ e : EllipticVeluFamily.selected S r=EllipticVeluFamily.selected S q,
      Nonempty (CompositeTrace (actualFrobenius S p3) (EllipticVeluPointDual.actual S q)
        (EllipticVeluPointDual.actual S r) (pointsEq e))
  scalar : ∀ q : Forms p m,∀ u : Auto (EllipticVeluFamily.selected S q),
    Nonempty (CompositeTrace (actualFrobenius S p3) (EllipticVeluPointDual.actual S q)
      (EllipticVeluPointDual.actual S q) (EllipticShortPointScaling.actual _ u))

def LiftAndCompositeTrace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],∀ p3 : 3<p,∀ m,centred p m → ∀ ordinary : ordinaryTrace p m,
    ∃ L : LiftSource p m, CompositeSource (actualSource L ordinary p3) p3

theorem target (grh : CharacterAbel.GRH) (H : LiftAndCompositeTrace) :
    FastEllipticTargetOnly.TargetTriples EllipticEpsteinTarget.triplePrice := by
  apply BitVeluOrdinarySource.target grh
  intro p hp p3 m middle ordinary
  obtain ⟨L,T⟩ := H p p3 m middle ordinary
  exact ⟨L,⟨⟨actualFrobenius (actualSource L ordinary p3) p3,T.matching,T.scalar⟩⟩⟩

end BitVeluOrdinaryCharacteristicSource

set_option linter.hashCommand false in
#print axioms BitVeluOrdinaryCharacteristicSource.target
