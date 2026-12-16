module

public import EllipticQuotientAutomorphisms

@[expose] public section

/-! Astra 6.2. The actual elliptic mass law follows from one ordinary
trace model and its prime-to-p quotient construction. The arithmetic
comparison proves injectivity and the exact weighted direction. -/
noncomputable section
namespace EllipticSeparableOrdinaryMass
open EllipticTraceExceptions EllipticOrdinaryTarget EllipticOrdinaryLocalMass
open EllipticQuotientTorsion EllipticQuotientFaithful EllipticQuotientAutomorphisms
open FastEllipticPublished FastEllipticShortOrbits
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 10500

def pointsEq {p m : ℕ} [Fact p.Prime] {a b : Curves p m} (e : a=b) :
    Points a ≃+ Points b := by
  subst b
  exact AddEquiv.refl _

/-- When the actual short-model orbits agree, the chosen representative
is the same physical curve. The point maps of the two cleared identities
are consequently the identity transported across that equality. -/
structure Coincident {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) (a b : Forms p m)
    (e : Q.realised b=Q.realised a) where
  forward : ClearedMap Q a b (pointsEq e).toAddMonoidHom
  backward : ClearedMap Q b a (pointsEq e).symm.toAddMonoidHom

def Coincident.iso {p m : ℕ} [Fact p.Prime] {Q : Quotients p m} {a b : Forms p m}
    {e : Q.realised b=Q.realised a} (D : Coincident Q a b e) : RationalIso Q a b :=
  ⟨pointsEq e,D.forward,D.backward⟩

structure AtBase (p m : ℕ) [Fact p.Prime] (base : Curves p m) where
  Q : Quotients p m
  usesBase : Q.base=base
  coincident : ∀ a b (e : Q.realised b=Q.realised a), Nonempty (Coincident Q a b e)
  automorphism : ∀ q (u : Auto (Q.realised q)), Nonempty (PhysicalAuto Q q u)

/-- The ordinary trace-existence clause of Waterhouse Theorem 4.1(1), on
the precise central orders used by the tape. -/
def TraceExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ m,centred p m → ordinaryTrace p m → Nonempty (Curves p m)

/-- Prime-to-characteristic quotient geometry on a chosen input curve.
The data are on actual points and literal rational lattice coordinates. -/
def SeparableGeometry : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3<p → ∀ m,centred p m → ordinaryTrace p m →
    ∀ c : Curves p m, Nonempty (AtBase p m c)

def populate {p m : ℕ} [Fact p.Prime] (p3 : 3<p) (ord : ordinaryTrace p m)
    {c : Curves p m} (D : AtBase p m c) : PrimeToPQuotientData p m where
  realised := D.Q.realised
  ifIso a b equal := by
    obtain ⟨P⟩ := D.coincident a b equal.symm
    exact ⟨integralComparison p3 ord P.iso⟩
  automorphism q u := integralComparison p3 ord (Classical.choice (D.automorphism q u)).iso
  faithful q := by
    intro u v same
    exact EllipticQuotientAutomorphisms.faithful p3 D.Q q
      (Classical.choice (D.automorphism q u)) (Classical.choice (D.automorphism q v)) same

theorem realization (traceExists : TraceExistence) (geometry : SeparableGeometry) :
    LocalRealization := by
  intro p _ p3 m mid ord
  obtain ⟨c⟩ := traceExists p p3 m mid ord
  obtain ⟨D⟩ := geometry p p3 m mid ord c
  exact ⟨populate p3 ord D⟩

theorem lower (traceExists : TraceExistence) (geometry : SeparableGeometry) :
    OrdinaryMassLower :=
  oneSided (realization traceExists geometry)

end EllipticSeparableOrdinaryMass
set_option linter.hashCommand false in
#print axioms EllipticSeparableOrdinaryMass.lower
