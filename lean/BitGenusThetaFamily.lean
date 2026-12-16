module

public import BitGenusPeriodicLang
public import BitGenusTheta
public import BitGenusLatticeCurves

@[expose] public section

/-! Produce the Jacobian data from intersection theory on the periodic
lattice quotient. A theta support need only be stable up to translation.
No fixed group, Abel map, curve counts or rational branch is input. -/
noncomputable section
namespace BitGenusTheta
open LPPActualPicard LPPWeilBox BitGenusPeriodic BitGenusGeometricMark
open BitGenusCurveDescent BitGenusChartAlgebra BitGenusWittCM
open BitGenusDelignePolarization BitGenusLatticeCurves
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

variable {p : ℕ} [Fact p.Prime] {a b : ℤ}

structure Geometric (I : Pairs p a b) where
  divisor : Theta (A I)
  offset : A I
  stableClass : ∀ x, F I x - offset ∈ divisor.S ↔ x ∈ divisor.S

structure Rational (I : Pairs p a b) where
  divisor : Theta (A I)
  stable : divisor.Stable (F I)

variable {I : Pairs p a b}
omit [Fact p.Prime] in
theorem rational (D : Geometric I) (t : A I) (h : F I t - t = -D.offset) :
    (D.divisor.translate t).Stable (F I) :=
  D.divisor.stable_translate D.stableClass h

def Geometric.descend (D : Geometric I) (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b) :
    Rational I :=
  let h := lang I R ord (n := 1) (by decide) (-D.offset)
  ⟨D.divisor.translate h.choose, rational D h.choose h.choose_spec⟩

namespace Rational

variable (D : Rational I) (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b)

def curve : Curve := D.divisor.curve D.stable (finite_fixed I R ord)

structure Projection (D : Rational I) where
  x : D.divisor.S → Option (Closure p)
  onto : Function.Surjective x
  fibers : ∀ y z, x z = x y ↔ z = y ∨ z = D.divisor.flip y
  base : ∀ y, x (D.divisor.perm D.stable y) = BitGenusTwistCounts.line p (x y)

def jacobian (X : D.Projection) : BitGenusTwistCounts.Jacobian (D.curve R ord) I where
  cover := X.x
  onto := X.onto
  fibers := X.fibers
  base := X.base
  A := A I
  abel := D.divisor.abel
  frob := F I
  minus := fun x => - F I x
  frob_zero := map_zero _
  minus_zero := (congrArg Neg.neg (map_zero (F I))).trans neg_zero
  acts := D.divisor.acts D.stable
  twists := D.divisor.twists D.stable
  quadratic := presentation I R ord

theorem counts [NeZero p] (X : D.Projection) :
    (Nat.card (Points (D.curve R ord) 1) : ℤ) = LPPTracePointCounts.firstTrace p a ∧
    (Nat.card (Points (D.curve R ord) 2) : ℤ) = LPPTracePointCounts.secondTrace p a b :=
  BitGenusTwistCounts.counts R (D.jacobian R ord X)

end Rational

structure Models (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b) where
  theta : ∀ I : Pairs p a b, Geometric I
  projection : ∀ I, ((theta I).descend R ord).Projection
  coordinates : ∀ I (r : Mark (((theta I).descend R ord).curve R ord)), Coordinates p (Closure p) r
  reflect : ∀ I J (r : Mark (((theta I).descend R ord).curve R ord))
      (s : Mark (((theta J).descend R ord).curve R ord)),
    Nonempty (CoordinateRing (coordinates I r).f ≃ₐ[Closure p] CoordinateRing (coordinates J s).f) →
      BitGenusDelignePolarization.Isometry R I J

def Models.family {R : Regular p a b} {ord : ¬ (p:ℤ) ∣ b} (M : Models R ord) :
    JacobianFamily R where
  curve I := ((M.theta I).descend R ord).curve R ord
  jacobian I := ((M.theta I).descend R ord).jacobian R ord (M.projection I)
  coordinates := M.coordinates
  reflect := M.reflect

def ThetaInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ) (R : Regular p a b),
    ∀ ord : ¬(p:ℤ)∣b, (¬∃d : ℤ,d^2=deltaTwo p a b) →
    ∀ D : Common R, (∀ I, Polarized D I) → Nonempty (Models R ord)

theorem jacobians (source : ThetaInput) : JacobianInput := by
  intro p _ _ _ a b R ord reg D h
  obtain ⟨M⟩ := source p a b R ord reg D h
  exact ⟨M.family⟩

theorem realization (source : ThetaInput) : RealizationInput := fromJacobian (jacobians source)

theorem oddOrbit (source : ThetaInput) : BitGenusPlaneExceptions.OddOrbitInput :=
  BitGenusLatticeCurves.oddOrbit (realization source)

end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Rational.counts
set_option linter.hashCommand false in
#print axioms BitGenusTheta.jacobians
set_option linter.hashCommand false in
#print axioms BitGenusTheta.oddOrbit
