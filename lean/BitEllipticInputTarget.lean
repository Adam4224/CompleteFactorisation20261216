module

public import BitEllipticInputTrace
public import BitOrdinaryActualLifts
public import BitVeluCompositeTraceCriterion

@[expose] public section

/-! Astra 6.2. The exact target bound from a native Weierstrass witness
and characteristic equations for the actual matching and scalar maps. -/

noncomputable section
namespace BitEllipticInputTarget
open FastEllipticPublished EllipticOrdinaryLocalMass EllipticOrdinaryTarget
open EllipticQuotientTorsion EllipticPrimitiveOrdinaryMass EllipticOrdinaryDualClearing
open EllipticSeparableOrdinaryMass (pointsEq)
open FastEllipticShortOrbits (Auto)
open BitVeluCompositeTraceCriterion (HasEquation)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option autoImplicit false

section Geometric
variable {p m : ℕ} [Fact p.Prime] {c : Curves p m} (S : EllipticVeluFamily.Source c)
local notation "QQ" => EllipticVeluFamily.actual S
local notation "A" => EllipticVeluPointDual.actual S
local notation "d" => EllipticVeluPointDual.degree S

/-- Characteristic equations on the original curve for the literal
composite and its Frobenius composite at the actual kernel degrees. -/
def MapEquations {a b : Forms p m}
    (g : Points (Quotients.realised QQ b) ≃+ Points (Quotients.realised QQ a)) : Prop :=
  let η : End (Quotients.base QQ) := composite (Q := QQ) (a := a) (b := b) (A a) g
  let n := d a * d b
  HasEquation η n ∧ HasEquation (baseFrobEnd (Quotients.base QQ) * η) (p * n)

/-- The two families of maps actually inspected by the ordinary mass
comparison. Neither equation is requested for unrelated point maps. -/
structure Equations : Prop where
  matching : ∀ a b : Forms p m, ∀ e : Quotients.realised QQ b = Quotients.realised QQ a,
    MapEquations S (a := a) (b := b) (pointsEq e)
  scalar : ∀ a : Forms p m, ∀ u : Auto (Quotients.realised QQ a),
    MapEquations S (a := a) (b := a) (EllipticShortPointScaling.actual _ u)

theorem compositeSource (p3 : 3 < p) (h : Equations S) :
    BitVeluOrdinaryCharacteristicSource.CompositeSource S p3 where
  matching a b e :=
    let h₁ := h.matching a b e
    BitVeluCompositeTraceCriterion.actual S (BitVeluOrdinaryCharacteristicSource.actualFrobenius S p3)
      (a := a) (b := b) (pointsEq e) p3 h₁.1 h₁.2
  scalar a u :=
    let h₁ := h.scalar a u
    BitVeluCompositeTraceCriterion.actual S (BitVeluOrdinaryCharacteristicSource.actualFrobenius S p3)
      (a := a) (b := a) (EllipticShortPointScaling.actual _ u) p3 h₁.1 h₁.2

end Geometric

/-- Only the quotient families constructed by the existing caller
at the actual centred ordinary witness curves enter the source. -/
def SourceEquations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ p3 : 3 < p, ∀ m, ∀ central : centred p m,
    ∀ ordinary : ordinaryTrace p m, ∀ c : Curves p m,
      Equations (BitVeluOrdinaryCharacteristicSource.actualSource
        (BitOrdinaryActualLifts.fromCurve c p3 central) ordinary p3)

theorem target (grh : CharacterAbel.GRH) (existsCurve : BitEllipticInputTrace.WeierstrassExistence)
    (equations : SourceEquations) : FastEllipticTargetOnly.TargetTriples EllipticEpsteinTarget.triplePrice := by
  apply BitOrdinaryActualLifts.target grh
  intro p hp p3 m central ordinary
  obtain ⟨c⟩ := BitEllipticInputTrace.fromWeierstrass existsCurve p p3 m central ordinary
  exact ⟨c,compositeSource _ p3 (equations p p3 m central ordinary c)⟩

end BitEllipticInputTarget

set_option linter.hashCommand false in
#print axioms BitEllipticInputTarget.compositeSource
set_option linter.hashCommand false in
#print axioms BitEllipticInputTarget.target
