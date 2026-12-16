module

public import EllipticOrdinaryVeluSource
public import EllipticVeluCurveEquation

@[expose] public section

/-! Astra 6.2. The target-only recognition source uses the actual
literal Vélu point maps. The quotient realization datum is their
addition law; the equation, smoothness, and onto proofs are supplied by
the computed kernels and coordinates. -/
noncomputable section
namespace EllipticOrdinaryVeluAdditiveSource
open EllipticTraceExceptions EllipticOrdinaryTarget EllipticOrdinaryLocalMass EllipticOrdinaryVeluSource
open EllipticGeneratedKernel EllipticFiniteGeneratedKernel EllipticQuotientAutomorphisms
open FastEllipticPublished (centred)
open FastEllipticShortOrbits (representative)
open GuardedEllipticArithmetic EllipticVeluDescent
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 7000000
set_option maxRecDepth 15000

variable {p m : ℕ} [Fact p.Prime]

private theorem cast_nonzero (n : ℕ) (unit : ¬p∣n) : (n:Closure p)≠0 := by
  intro e
  apply unit
  apply (ZMod.natCast_eq_zero_iff n p).mp
  let map := algebraMap (ZMod p) (Closure p)
  apply map.injective
  simpa only [map_natCast,map_zero] using e

theorem two_ne_zero (p3 : 3<p) : (2:Closure p)≠0 := by
  have divides : ¬p∣2 := by
    intro h
    have b := Nat.le_of_dvd (by decide : 0<2) h
    omega
  simpa only [Nat.cast_ofNat] using cast_nonzero (p:=p) 2 divides

theorem three_ne_zero (p3 : 3<p) : (3:Closure p)≠0 := by
  have divides : ¬p∣3 := by
    intro h
    have b := Nat.le_of_dvd (by decide : 0<3) h
    omega
  simpa only [Nat.cast_ofNat] using cast_nonzero (p:=p) 3 divides

variable (L : LiftSource p m) (ordinary : ordinaryTrace p m) (q : Forms p m)

abbrev kernel := generated L.lifts (basis L ordinary q)

local instance finiteKernel : Finite (kernel L ordinary q) :=
  finite_generated L.lifts (basis L ordinary q) L.integral

theorem degree_unit : (Nat.card (kernel L ordinary q):Closure p)≠0 :=
  cast_nonzero _ (unitCard L.lifts (basis L ordinary q))

abbrev stableKernel := stable L.lifts (basis L ordinary q)

def pointMap (p3 : 3<p) :=
  EllipticVeluCurveEquation.pointMap (kernel L ordinary q) (stableKernel L ordinary q)
    (two_ne_zero p3) (three_ne_zero p3) (degree_unit L ordinary q) (representative L.base).2.1

def Additions (p3 : 3<p) : Prop :=
  ∀ q : Forms p m,∀ P Q,pointMap L ordinary q p3 (P+Q)=pointMap L ordinary q p3 P+pointMap L ordinary q p3 Q

theorem decodes (p3 : 3<p) (adds : Additions L ordinary p3) : Decodes L ordinary := by
  intro q
  exact ⟨EllipticVeluCurveEquation.decode (kernel L ordinary q) (stableKernel L ordinary q)
    (two_ne_zero p3) (three_ne_zero p3) (degree_unit L ordinary q) (representative L.base).2.1 (adds q)⟩

def OrdinaryAdditiveSource : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],∀ p3 : 3<p,∀ m,centred p m → ∀ ordinary : ordinaryTrace p m,
    ∃ L : LiftSource p m,∃ adds : Additions L ordinary p3,
      Nonempty (TraceSource (source L ordinary (decodes L ordinary p3 adds)))

theorem target (grh : CharacterAbel.GRH) (H : OrdinaryAdditiveSource) :
    FastEllipticTargetOnly.TargetTriples EllipticEpsteinTarget.triplePrice := by
  apply EllipticOrdinaryVeluSource.target grh
  intro p hp p3 m centered ordinary
  obtain ⟨L,adds,traces⟩ := H p p3 m centered ordinary
  exact ⟨L,decodes L ordinary p3 adds,traces⟩

end EllipticOrdinaryVeluAdditiveSource
set_option linter.hashCommand false in
#print axioms EllipticOrdinaryVeluAdditiveSource.target
