module

public import EllipticOrdinaryDualClearing

@[expose] public section

/-! Astra 6.2. On actual geometric points the Frobenius dual required
by the ordinary-source trace diagram is canonical. Its norm identity
comes from inverting the coefficient Frobenius and multiplying by p.
The remaining trace identity is precisely the characteristic equation. -/
noncomputable section
namespace BitEllipticFrobeniusDual
open GuardedEllipticArithmetic EllipticFrobeniusGroup
open EllipticOrdinaryLocalMass EllipticQuotientTorsion EllipticOrdinaryDualClearing
open FastEllipticShortOrbits (representative)
open WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 6000000
set_option maxRecDepth 13500

section Geometric
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]

private theorem coefficient_bijective : Function.Bijective (power (p:=p) K) := by
  refine ⟨(power (p:=p) K).injective,?_⟩
  intro y
  exact IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos

theorem geometric_bijective (a b : ZMod p) : Function.Bijective (frob K a b) := by
  let sigma : K≃ₐ[ZMod p]K := AlgEquiv.ofBijective (power K) coefficient_bijective
  refine ⟨Point.map_injective (W':=(model a b).toAffine) (power K),?_⟩
  intro P
  refine ⟨Point.map (W':=(model a b).toAffine) sigma.symm.toAlgHom P,?_⟩
  change Point.map (W':=(model a b).toAffine) (power K)
    (Point.map (W':=(model a b).toAffine) sigma.symm.toAlgHom P)=P
  rw [Point.map_map]
  have comp : (power K).comp sigma.symm.toAlgHom=AlgHom.id (ZMod p) K := by
    apply AlgHom.ext
    intro z
    exact sigma.apply_symm_apply z
  rw [comp]
  cases P <;> rfl

end Geometric

variable {p m : ℕ} [Fact p.Prime] (c : Curves p m)

def geometricFrobenius : Points c≃+Points c :=
  AddEquiv.ofBijective (baseFrobenius c)
    (geometric_bijective (K:=AlgebraicClosure (ZMod p)) (representative c).1.1 (representative c).1.2)

def dual : End c := (p:End c).comp (geometricFrobenius c).symm.toAddMonoidHom

/-- The actual dual has the required norm on the literal point group. -/
theorem norm : baseFrobEnd c*dual c=(p:End c) := by
  apply AddMonoidHom.ext
  intro P
  change baseFrobenius c ((p:End c) ((geometricFrobenius c).symm P))=(p:End c) P
  simp only [AddMonoid.End.natCast_apply,map_nsmul]
  exact congrArg (p • ·) ((geometricFrobenius c).apply_symm_apply P)

theorem unique (V : End c) (h : baseFrobEnd c*V=(p:End c)) : V=dual c := by
  apply AddMonoidHom.ext
  intro P
  apply (geometricFrobenius c).injective
  change (baseFrobEnd c*V) P=(baseFrobEnd c*dual c) P
  rw [h,norm]

/-- The characteristic equation of the original Frobenius on the
same actual geometric points used by the ordinary quotient. -/
def PointCharacteristic : Prop :=
  baseFrobEnd c*baseFrobEnd c+(p:End c)=(EllipticTraceExceptions.trace p m:End c)*baseFrobEnd c

theorem trace_iff :
    baseFrobEnd c+dual c=(EllipticTraceExceptions.trace p m:End c) ↔ PointCharacteristic c := by
  let pi := baseFrobEnd c
  let t := EllipticTraceExceptions.trace p m
  have commute : (t:End c)*pi=pi*(t:End c) := (Int.cast_commute t pi).eq
  have expand : pi*(pi+dual c)=pi*pi+(p:End c) := by
    rw [← norm c]
    apply AddMonoidHom.ext
    intro P
    change pi (pi P + dual c P) = pi (pi P) + pi (dual c P)
    exact map_add pi _ _
  constructor
  · intro trace
    exact expand.symm.trans ((congrArg (fun u : End c => pi*u) trace).trans commute.symm)
  · intro equation
    have comp : pi*(pi+dual c)=pi*(t:End c) :=
      expand.trans (equation.trans commute)
    apply AddMonoidHom.ext
    intro P
    apply (geometricFrobenius c).injective
    change (pi*(pi+dual c)) P=(pi*(t:End c)) P
    rw [comp]

/-- Supply the Frobenius-dual input using the characteristic equation
alone. Any input satisfying the old norm law has this same dual. -/
def fromCharacteristic (Q : Quotients p m) (h : PointCharacteristic Q.base) : FrobeniusDual Q :=
  ⟨dual Q.base,(trace_iff Q.base).mpr h,norm Q.base⟩

end BitEllipticFrobeniusDual

set_option linter.hashCommand false in
#print axioms BitEllipticFrobeniusDual.fromCharacteristic
