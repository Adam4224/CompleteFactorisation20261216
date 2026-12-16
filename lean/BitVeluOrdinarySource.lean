module

public import BitVeluAdditive
public import EllipticOrdinaryVeluAdditiveSource
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Astra 6.2. The existing ordinary-source caller receives its
addition law from the actual generated finite Vélu kernel. Base and
trace data remain as the explicit arithmetic source. -/
noncomputable section
namespace BitVeluOrdinarySource
open EllipticOrdinaryTarget EllipticOrdinaryLocalMass EllipticOrdinaryVeluSource
open EllipticOrdinaryVeluAdditiveSource EllipticFiniteGeneratedKernel
open FastEllipticPublished (centred)
open FastEllipticShortOrbits (representative)
open EllipticOrdinaryVeluAdditiveSource (two_ne_zero three_ne_zero)
open scoped WeierstrassCurve.Affine

theorem additions {p m : ℕ} [Fact p.Prime] (L : LiftSource p m)
    (ordinary : ordinaryTrace p m) (p3 : 3<p) : Additions L ordinary p3 := by
  intro q P Q
  letI : Finite (kernel L ordinary q) := finite_generated L.lifts (basis L ordinary q) L.integral
  exact BitVeluAdditive.additive (kernel L ordinary q) (stableKernel L ordinary q)
    (two_ne_zero p3) (three_ne_zero p3) (degree_unit L ordinary q) (representative L.base).2.1 P Q

/-- Remaining ordinary input after the literal quotient is decoded. -/
def LiftAndTrace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],∀ p3 : 3<p,∀ m,centred p m → ∀ ordinary : ordinaryTrace p m,
    ∃ L : LiftSource p m,
      Nonempty (TraceSource (source L ordinary (decodes L ordinary p3 (additions L ordinary p3))))

theorem target (grh : CharacterAbel.GRH) (H : LiftAndTrace) :
    FastEllipticTargetOnly.TargetTriples EllipticEpsteinTarget.triplePrice := by
  apply EllipticOrdinaryVeluAdditiveSource.target grh
  intro p hp p3 m middle ordinary
  obtain ⟨L,traces⟩ := H p p3 m middle ordinary
  exact ⟨L,additions L ordinary p3,traces⟩

end BitVeluOrdinarySource

set_option linter.hashCommand false in
#print axioms BitVeluOrdinarySource.additions
set_option linter.hashCommand false in
#print axioms BitVeluOrdinarySource.target
