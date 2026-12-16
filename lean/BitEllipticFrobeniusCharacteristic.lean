module

public import BitEllipticFrobeniusComposition
public import BitEllipticFrobeniusReadback
public import BitEllipticDegreeQuadratic
public import BitEllipticFrobeniusDual

@[expose] public section

/-! Astra 6.2. The Frobenius characteristic polynomial on the actual
smooth short model, using its geometric degree and its exact rational
point count. In particular the ordinary source's Frobenius dual needs
no separate trace or norm premise. -/
noncomputable section
namespace BitEllipticFrobeniusCharacteristic
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open BitEllipticGenericDegree BitEllipticFrobeniusSecants
open EllipticOrdinaryLocalMass EllipticQuotientTorsion EllipticOrdinaryDualClearing
open FastEllipticShortOrbits (representative)
open scoped Classical WeierstrassCurve.Affine
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

set_option maxHeartbeats 9750000
set_option maxRecDepth 17000

variable {p : ℕ} [Fact p.Prime] {a b : ZMod p}

private theorem two_nonzero {K : Type*} [Field K] [Algebra (ZMod p) K] (p3 : 3<p) : (2:K)≠0 := by
  intro e
  have h : (2:ZMod p)=0 := (algebraMap (ZMod p) K).injective (by simpa only [map_ofNat,map_zero] using e)
  have d : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have small := Nat.le_of_dvd (by decide : 0<2) d
  omega

theorem pointwise {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
    (source : (model a b).Δ≠0) (p3 : 3<p) (P : EllipticVeluDescent.Points K a b) :
    BitEllipticFrobeniusReadback.actual K
      (EllipticTraceExceptions.trace p (Nat.card (model a b).toAffine.Point)) P=0 := by
  let two : (2:K)≠0 := two_nonzero p3
  let g := generator (K:=K) source
  let F := frobenius (a:=a) (b:=b) (K:=K)
  let d (Z : Odd (a:=a) (b:=b) (K:=K)) : ℤ := (degree two Z:ℤ)
  have d0 : d 0=0 := by
    dsimp only [d]
    exact_mod_cast degree_zero (a:=a) (b:=b) two
  have parallelogram (X Y : Odd (a:=a) (b:=b) (K:=K)) :
      d (X+Y)+d (X-Y)=2*(d X+d Y) := by
    dsimp only [d]
    exact_mod_cast degree_parallelogram source two X Y
  have scaling (X : Odd (a:=a) (b:=b) (K:=K)) : d (F X)=(p:ℤ)*d X := by
    dsimp only [d,F]
    exact_mod_cast degree_frobenius two X
  have dg : d g=1 := by
    dsimp only [d,g]
    exact_mod_cast degree_generator source two
  have composition : d (g-F (F g))=d (g-F g)*d (g+F g) := by
    dsimp only [d,g,F]
    exact_mod_cast BitEllipticFrobeniusComposition.degree_composition source p3 two
  have e := BitEllipticDegreeQuadratic.characteristic_degree d d0 parallelogram F g (p:ℤ) scaling dg composition
  have trace : (p:ℤ)+1-d (g-F g)=EllipticTraceExceptions.trace p (Nat.card (model a b).toAffine.Point) := by
    change (p:ℤ)+1-(degree two (g-F g):ℤ)=_
    rw [minus_degree source p3 two]
    rfl
  rw [trace] at e
  dsimp only [d,g,F] at e
  exact BitEllipticFrobeniusReadback.readback source two _ (by exact_mod_cast e) P

/-- The exact Frobenius characteristic equation on the curve used by
the ordinary quotient caller. -/
theorem actualCurve {m : ℕ} (c : Curves p m) (p3 : 3<p) : BitEllipticFrobeniusDual.PointCharacteristic c := by
  let a₀ := (representative c).1.1
  let b₀ := (representative c).1.2
  have count : Nat.card (model a₀ b₀).toAffine.Point=m := Finset.mem_singleton.mp (representative c).2.2
  have smooth : (model a₀ b₀).Δ≠0 := (representative c).2.1
  apply AddMonoidHom.ext
  intro P
  have h := pointwise (K:=AlgebraicClosure (ZMod p)) smooth p3 P
  rw [count] at h
  let F := baseFrobEnd c
  let t := EllipticTraceExceptions.trace p m
  change F (F P)-t • F P+(p:ℤ) • P=0 at h
  change F (F P)+(p:End c) P=(t:End c) (F P)
  rw [AddMonoid.End.natCast_apply,AddMonoid.End.intCast_apply]
  apply sub_eq_zero.mp
  calc
    _ = F (F P)-t • F P+(p:ℤ) • P := by rw [natCast_zsmul]; abel
    _ = _ := h

def actualDual {m : ℕ} (Q : Quotients p m) (p3 : 3<p) : FrobeniusDual Q :=
  BitEllipticFrobeniusDual.fromCharacteristic Q (actualCurve Q.base p3)

end BitEllipticFrobeniusCharacteristic

set_option linter.hashCommand false in
#print axioms BitEllipticFrobeniusCharacteristic.actualCurve
set_option linter.hashCommand false in
#print axioms BitEllipticFrobeniusCharacteristic.actualDual
