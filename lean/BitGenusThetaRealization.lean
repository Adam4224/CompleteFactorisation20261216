module

public import BitGenusThetaFamily
public import BitGenusThetaBranch
public import BitGenusThetaBranchMap

@[expose] public section

/-! The surviving geometric obligations stated on the periodic quotient
itself. There is no assumed affine chart, Jacobian map or trace identity.
The separation condition concerns the six branch values on a line. -/
noncomputable section
namespace BitGenusTheta
open LPPActualPicard LPPWeilBox BitGenusPeriodic BitGenusGeometricMark
open BitGenusCurveDescent BitGenusWittCM BitGenusDelignePolarization
open BitGenusThetaSections BitGenusLatticeCurves
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {I : Pairs p a b}

theorem six (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b) (D : Rational I) :
    Nat.card {u // (D.curve R ord).invol u = u} = 6 :=
  D.divisor.six (two_size I R ((Fact.out : p.Prime).odd_of_ne_two (by have := R.large; omega)))

theorem two [NeZero p] (large : 8100 ≤ p) : (2 : Closure p) ≠ 0 := by
  intro h
  apply LPPGeometryTransfer.two_ne large
  apply (embed p).injective
  rw [map_ofNat,h,map_zero]

structure Sections (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b) (I : Pairs p a b) where
  theta : Geometric I
  line : Line p (Closure p) ((theta.descend R ord).curve R ord)
  spaces : ∀ r, Nonempty (line.Functions r)

variable {R : Regular p a b} {ord : ¬ (p:ℤ) ∣ b}

def Sections.projection (M : Sections R ord I) : (M.theta.descend R ord).Projection where
  x := M.line.q
  onto := M.line.onto
  fibers := M.line.fibers
  base := M.line.base

theorem Sections.marked [NeZero p] (M : Sections R ord I)
    (r : Mark ((M.theta.descend R ord).curve R ord)) :
    ∃ A : Coordinates p (Closure p) r, ∀ u, (A.e u).val.1 = M.line.x r u :=
  M.line.coordinates r (Classical.choice (M.spaces r)) (six R ord _) (two R.large)

structure System (R : Regular p a b) (ord : ¬ (p:ℤ) ∣ b) where
  sectionData : ∀ I : Pairs p a b, Sections R ord I
  compare : ∀ I J, Related (sectionData I).line.branches (sectionData J).line.branches →
    BitGenusDelignePolarization.Isometry R I J

def System.models [NeZero p] (M : System R ord) : Models R ord where
  theta I := (M.sectionData I).theta
  projection I := (M.sectionData I).projection
  coordinates I r := ((M.sectionData I).marked r).choose
  reflect I J r s e := by
    obtain ⟨e⟩ := e
    apply M.compare
    exact Line.related _ _ r s _ _ ((M.sectionData I).marked r).choose_spec
      ((M.sectionData J).marked s).choose_spec (two R.large) e

def SectionInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ) (R : Regular p a b),
    ∀ ord : ¬(p:ℤ)∣b, (¬∃d : ℤ,d^2=deltaTwo p a b) →
    ∀ D : Common R, (∀ I, Polarized D I) → Nonempty (System R ord)

theorem theta (source : SectionInput) : ThetaInput := by
  intro p _ _ _ a b R ord reg D h
  obtain ⟨M⟩ := source p a b R ord reg D h
  exact ⟨M.models⟩

theorem jacobian_of_sections (source : SectionInput) : JacobianInput := jacobians (theta source)
theorem realized (source : SectionInput) : RealizationInput := realization (theta source)
theorem orbit (source : SectionInput) : BitGenusPlaneExceptions.OddOrbitInput :=
  BitGenusTheta.oddOrbit (theta source)

end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.six
set_option linter.hashCommand false in
#print axioms BitGenusTheta.jacobian_of_sections
set_option linter.hashCommand false in
#print axioms BitGenusTheta.realized
set_option linter.hashCommand false in
#print axioms BitGenusTheta.orbit
