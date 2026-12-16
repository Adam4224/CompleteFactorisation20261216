module

public import BitGenusDelignePolarization
public import BitGenusLatticeTraces
public import BitGenusTwistCounts
public import BitGenusCurveDescent
public import BitGenusPlaneRealization

@[expose] public section

/-! From a geometric realization of the polarized lattices to rational
quintics. The realization remains an explicit premise. It supplies no
rational mark, rational equation, orbit injection or numerical trace. -/
noncomputable section
namespace BitGenusLatticeCurves
open LPPActualPicard LPPNativeDeligne LPPWeilBox LPPTracePointCounts LPPGeometryTransfer
open CantorPointCountField CantorPointCountFibres CantorRawQuinticMass BitGenusPlaneRealization
open BitGenusWittCM BitGenusDelignePolarization
open BitGenusGeometricMark BitGenusCurveDescent BitGenusPowerIsometry BitGenusChartAlgebra
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
variable {p : ℕ} [Fact p.Prime] [NeZero p] [Fact (1<p)] {a b : ℤ}

/-- The geometric data needed from the polarized Jacobian construction.
Only the chosen coordinates on each punctured curve are compared.
For separation even an isometry after a finite extension suffices. -/
structure Family (R : Regular p a b) where
  curve : Pairs p a b → Curve
  traces : ∀ I (n : ℕ), (n = 1 ∨ n = 2) →
    (Nat.card (Points (curve I) n) : ℤ) = (p:ℤ)^n + 1 - Matrix.trace ((integerMatrix R I)^n)
  coordinates : ∀ I (r : Mark (curve I)), Coordinates p (Closure p) r
  reflect : ∀ I J (r : Mark (curve I)) (s : Mark (curve J)),
    Nonempty (CoordinateRing (coordinates I r).f ≃ₐ[Closure p] CoordinateRing (coordinates J s).f) →
      BitGenusDelignePolarization.Isometry R I J

/-- This is the open geometric step. The hypotheses on the actual polarized
Deligne modules are furnished by the existing integral lattice proofs. -/
def RealizationInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ) (R : Regular p a b),
    ¬(p:ℤ)∣b → (¬∃d : ℤ,d^2=deltaTwo p a b) →
    ∀ D : Common R, (∀ I, Polarized D I) → Nonempty (Family R)

/-- An alternative geometric input with no point-count or trace formula.
The Jacobian data describe fibres of the Abel map and compare its quadratic-
extension points with a quotient of the actual lattice. -/
structure JacobianFamily (R : Regular p a b) where
  curve : Pairs p a b → Curve
  jacobian : ∀ I, BitGenusTwistCounts.Jacobian (curve I) I
  coordinates : ∀ I (r : Mark (curve I)), Coordinates p (Closure p) r
  reflect : ∀ I J (r : Mark (curve I)) (s : Mark (curve J)),
    Nonempty (CoordinateRing (coordinates I r).f ≃ₐ[Closure p] CoordinateRing (coordinates J s).f) →
      BitGenusDelignePolarization.Isometry R I J

def JacobianInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ) (R : Regular p a b),
    ¬(p:ℤ)∣b → (¬∃d : ℤ,d^2=deltaTwo p a b) →
    ∀ D : Common R, (∀ I, Polarized D I) → Nonempty (JacobianFamily R)

variable {R : Regular p a b}

def JacobianFamily.toFamily (F : JacobianFamily R) : Family R where
  curve := F.curve
  coordinates := F.coordinates
  reflect := F.reflect
  traces := by
    intro I n hn
    have c := BitGenusTwistCounts.counts R (F.jacobian I)
    rcases hn with rfl|rfl
    · rw [pow_one,pow_one,BitGenusLatticeTraces.first]
      exact c.1
    · rw [BitGenusLatticeTraces.second]
      exact c.2

theorem fromJacobian (source : JacobianInput) : RealizationInput := by
  intro p _ _ _ a b R ord reg D h
  obtain ⟨F⟩ := source p a b R ord reg D h
  exact ⟨F.toFamily⟩

omit [NeZero p] [Fact (1<p)] in
theorem Family.first (F : Family R) (I : Pairs p a b) :
    (Nat.card (Points (F.curve I) 1) : ℤ) = firstTrace p a := by
  simpa only [pow_one, BitGenusLatticeTraces.first, firstTrace] using F.traces I 1 (.inl rfl)

omit [NeZero p] [Fact (1<p)] in
theorem Family.second (F : Family R) (I : Pairs p a b) :
    (Nat.card (Points (F.curve I) 2) : ℤ) = secondTrace p a b := by
  simpa only [BitGenusLatticeTraces.second, secondTrace] using F.traces I 2 (.inr rfl)

def Family.mark (F : Family R) (I : Pairs p a b) : Mark (F.curve I) :=
  Classical.choice (mark_of_odd _ (odd_count (oddPrime R.large) R.box.2.2.1 (F.first I)))

def Family.model (F : Family R) (I : Pairs p a b) : Descent (F.coordinates I (F.mark I)) :=
  Classical.choice (exists_descent _ (two_ne R.large))

theorem Family.counts (F : Family R) (I : Pairs p a b) :
    Chart p (F.model I).equation ∧ traceCounts a b (F.model I).equation := by
  have good := (F.model I).valid
  refine ⟨⟨good.1, Or.inl good.2⟩, ?_, ?_⟩
  · rw [countOne, ite_eq_left good.2, (F.model I).counts.1]
    exact F.first I
  · rw [countTwo, ite_eq_left good.2, (F.model I).counts.2]
    exact F.second I

theorem Family.marked (F : Family R) (I : Pairs p a b) {g : (Base p)[X]}
    (h : MarkedFrom (F.model I).equation g) : g = (F.model I).equation := by
  rcases h with ⟨_,e⟩ | ⟨six,_⟩
  · exact e
  · have := (F.model I).valid.2
    omega

def Family.charts (F : Family R) (ord : ¬(p:ℤ)∣b) (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) :
    Charts R where
  curve c := (F.model c.out).equation
  counts c := F.counts c.out
  separates := by
    intro x y g h mg mh same
    rw [F.marked x.out mg, F.marked y.out mh] at same
    have iso := (F.model x.out).geometric_equiv (F.model y.out) same
    have comparison := F.reflect x.out y.out (F.mark x.out) (F.mark y.out) iso
    have eq := (actual_isomorphic R x.out y.out).mpr (integral R Fact.out ord reg (powerIso comparison))
    simpa only [Quotient.out_eq] using eq

theorem charts (source : RealizationInput) : RationalCharts := by
  intro p _ _ _ a b R ord reg
  obtain ⟨D,hD⟩ := simultaneous R ord reg
  obtain ⟨F⟩ := source p a b R ord reg D hD
  exact ⟨F.charts ord reg⟩

theorem oddOrbit (source : RealizationInput) : BitGenusPlaneExceptions.OddOrbitInput :=
  BitGenusPlaneRealization.oddOrbit (charts source)

end BitGenusLatticeCurves
set_option linter.hashCommand false in
#print axioms BitGenusLatticeCurves.charts
set_option linter.hashCommand false in
#print axioms BitGenusLatticeCurves.oddOrbit
