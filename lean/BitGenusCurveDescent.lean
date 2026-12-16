module

public import BitGenusGeometricMark
public import BitGenusChartAlgebra
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! Descend a marked geometric curve over the algebraic closure to a squarefree
quintic. A common orbit of any two resulting equations gives a regular
isomorphism of the geometric affine complements commuting with Frobenius. -/
noncomputable section
namespace BitGenusCurveDescent
open Polynomial CantorPointCountField CantorPointCountBase CantorPointCountFibres
open CantorRawQuinticOrbit CantorRawQuinticMass BitGenusAffineLang
open BitGenusFrobeniusPoints BitGenusFrobeniusOrbit BitGenusSemilinearChart
open BitGenusGeometricMark BitGenusChartAlgebra
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
variable {C D : Curve} {r : Mark C} {s : Mark D}

def RegularMap {f g : K[X]} (h : AffinePoint f → AffinePoint g) : Prop :=
  Regular (RingHom.id K) (fun x => (h x).val.1) ∧
  Regular (RingHom.id K) (fun x => (h x).val.2)

/-- Isomorphism on the affine complements with the two marked points removed.
The two maps are regular and preserve the arithmetic descent data. -/
def Isomorphic (A : Coordinates p K r) (B : Coordinates p K s) : Prop :=
  ∃ e : AffinePoint B.f ≃ AffinePoint A.f, RegularMap e ∧ RegularMap e.symm ∧
    Function.Semiconj e (inCoordinates B.e) (inCoordinates A.e)

private theorem move_regular {f g : K[X]} (n : Move K) (e : AffinePoint g → AffinePoint f)
    (acts : ∀ x, (e x).val = act n x.val) : RegularMap e := by
  constructor
  · refine ⟨linear n,0,fun x => ?_⟩
    simp [acts, act, linear]
  · refine ⟨0,Polynomial.C ((n.1 : K)⁻¹),fun x => ?_⟩
    simp [acts, act, mul_comm]

theorem isomorphic_of_related (A : Coordinates p K r) (B : Coordinates p K s)
    (a b : Move K) (ha : ∀ x, (inCoordinates A.e x).val = step p a x.val)
    (hb : ∀ x, (inCoordinates B.e x).val = step p b x.val)
    (related : Related p A.f a B.f b) : Isomorphic A B := by
  obtain ⟨m,hm,comm⟩ := related
  let e : AffinePoint B.f ≃ AffinePoint A.f := (action m).subtypeEquiv (by
    intro x
    change x.2^2 = B.f.eval x.1 ↔ (act m x).2^2 = A.f.eval (act m x).1
    rw [on_curve, hm])
  refine ⟨e, move_regular m e (fun _ => rfl), move_regular (reverse m) e.symm (fun _ => rfl), ?_⟩
  intro x
  apply Subtype.ext
  change act m (inCoordinates B.e x).val = (inCoordinates A.e (e x)).val
  rw [hb,ha]
  exact comm.points x.val

/-- Fix a single geometric field containing both fields used by the sampler. -/
abbrev Closure (p : ℕ) [Fact p.Prime] := AlgebraicClosure (Ext p)
instance closureChar (p : ℕ) [Fact p.Prime] : CharP (Closure p) p :=
  charP_of_injective_algebraMap' (Ext p) (A := Closure p) p

def extend (p : ℕ) [Fact p.Prime] : Ext p →+* Closure p := algebraMap (Ext p) (Closure p)
def embed (p : ℕ) [Fact p.Prime] : Base p →+* Closure p := (extend p).comp (lift p)

structure Descent (A : Coordinates p (Closure p) r) where
  equation : (Base p)[X]
  d : Move (Closure p)
  t : Move (Closure p)
  model : equation.map (embed p) = transform t A.f
  gauge : compose d (moveMap (frobenius (Closure p) p) t) = t
  action_eq : ∀ x, (inCoordinates A.e x).val = step p d x.val

theorem exists_descent (A : Coordinates p (Closure p) r) (two : (2 : Base p) ≠ 0) :
    Nonempty (Descent A) := by
  have nz : (2 : Closure p) ≠ 0 := by
    intro h
    apply two
    apply (embed p).injective
    rw [map_ofNat, h, map_zero]
  obtain ⟨d,stable,act⟩ := rigid nz A.degree (compatible A)
  obtain ⟨g,t,hg,ht⟩ := descend (embed p) A.f d stable
  exact ⟨⟨g,d,t,hg,ht,act⟩⟩

theorem Descent.valid {A : Coordinates p (Closure p) r} (U : Descent A) :
    Squarefree U.equation ∧ U.equation.natDegree = 5 :=
  good (embed p) A.sf A.degree U.model

theorem Descent.counts [NeZero p] {A : Coordinates p (Closure p) r} (U : Descent A) :
    projectiveCountOne U.equation = Nat.card (Points C 1) ∧
    projectiveCountTwo U.equation = Nat.card (Points C 2) := by
  rw [count_eq A U.action_eq (by decide : 0 < 1), count_eq A U.action_eq (by decide : 0 < 2)]
  exact both_counts (extend p) U.model U.gauge

theorem Descent.isomorphic {A : Coordinates p (Closure p) r} {B : Coordinates p (Closure p) s}
    (U : Descent A) (V : Descent B) (same : orbit U.equation = orbit V.equation) :
    Isomorphic A B :=
  isomorphic_of_related A B U.d V.d U.action_eq V.action_eq
    ((orbit_iff (embed p) U.model V.model U.gauge V.gauge).mp same)

theorem Descent.geometric_equiv {A : Coordinates p (Closure p) r} {B : Coordinates p (Closure p) s}
    (U : Descent A) (V : Descent B) (same : orbit U.equation = orbit V.equation) :
    Nonempty (CoordinateRing A.f ≃ₐ[Closure p] CoordinateRing B.f) := by
  obtain ⟨m,hm,_⟩ := (orbit_iff (embed p) U.model V.model U.gauge V.gauge).mp same
  rw [← hm]
  exact ⟨moveEquiv m A.f⟩

end BitGenusCurveDescent
set_option linter.hashCommand false in
#print axioms BitGenusCurveDescent.exists_descent
set_option linter.hashCommand false in
#print axioms BitGenusCurveDescent.Descent.counts
set_option linter.hashCommand false in
#print axioms BitGenusCurveDescent.Descent.isomorphic
