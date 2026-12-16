module

public import EllipticPrimeToPComparison
public import EllipticFrobeniusGroup
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! Astra 6.2. The quotient identity on the single base curve's actual
prime-to-characteristic torsion implies the away-prime integrality of the
intertwiners. No Tate module or full-faithfulness assertion about any
target curve is needed in this argument. -/
noncomputable section
namespace EllipticQuotientTorsion
open EllipticTraceExceptions EllipticOrdinaryLocalMass EllipticLocalLatticeGlue
open EllipticPrimeLocalBasis EllipticPrimeToPComparison
open FastEllipticShortOrbits
open scoped Classical Matrix WeierstrassCurve.Affine
set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 11000

abbrev Coords := Fin 2 → ℚ

abbrev Points {p m : ℕ} [Fact p.Prime] (c : Curves p m) :=
  (EllipticFrobeniusGroup.baseChanged (AlgebraicClosure (ZMod p))
    (representative c).1.1 (representative c).1.2).toAffine.Point

def baseFrobenius {p m : ℕ} [Fact p.Prime] (c : Curves p m) : Points c →+ Points c :=
  EllipticFrobeniusGroup.frob (AlgebraicClosure (ZMod p)) (representative c).1.1 (representative c).1.2

structure Quotients (p m : ℕ) [Fact p.Prime] where
  base : Curves p m
  realised : Forms p m → Curves p m
  basis : ∀ q : Forms p m, Normalization p (trace p m) (reducedMatrix q).1
  lift : ℕ → (Coords →+ Points base)
  frobenius : ∀ (ℓ : ℕ) (v : Coords),
    lift ℓ (rational (companion p (trace p m)) *ᵥ v)=baseFrobenius base (lift ℓ v)
  quotient : ∀ q : Forms p m, Points base →+ Points (realised q)
  kernel : ∀ (ℓ : ℕ), ℓ.Prime → ℓ≠p → ∀ (q : Forms p m) (v : Coords),
    quotient q (lift ℓ v)=0 ↔ ∀ i,integral ℓ ((rational (basis q).C *ᵥ v) i)

structure ClearedMap {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) (a b : Forms p m)
    (g : Points (Q.realised b) →+ Points (Q.realised a)) where
  scalar : QuasiScalar p (trace p m)
  degreeMultiplier : ℕ
  degreePositive : 0<degreeMultiplier
  first : ℤ
  second : ℤ
  clearedScalar : (degreeMultiplier:ℚ) • scalar.matrix =
    scalarMatrix p (trace p m) first second
  clearedPoints : ∀ P : Points Q.base,
    Q.quotient a (first • P+second • baseFrobenius Q.base P)=
      degreeMultiplier • g (Q.quotient b P)

private lemma scalarLinear (p : ℕ) (t : ℤ) (x y : ℚ) :
    scalarMatrix p t x y=x • (1:RMatrix)+y • rational (companion p t) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change x=x*1+y*0
    ring
  · change -(p:ℚ)*y=x*0+y*(-(p:ℚ))
    ring
  · change y=x*0+y*1
    ring
  · change x+(t:ℚ)*y=x*1+y*(t:ℚ)
    ring

private lemma integralCoefficientsAction {p m : ℕ} [Fact p.Prime] (Q : Quotients p m)
    (ℓ : ℕ) (x y : ℤ) (v : Coords) :
    Q.lift ℓ (scalarMatrix p (trace p m) x y *ᵥ v)=
      x • Q.lift ℓ v+y • baseFrobenius Q.base (Q.lift ℓ v) := by
  rw [scalarLinear,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,map_add]
  rw [map_intCast_smul (Q.lift ℓ) ℚ ℤ, map_intCast_smul (Q.lift ℓ) ℚ ℤ, Q.frobenius]
  rfl

/-- Clearing denominators gives the action on lifts even when the
clearing multiplier is divisible by the torsion prime. Division takes
place on rational coordinates before applying the torsion lift. -/
theorem onLift {p m : ℕ} [Fact p.Prime] {Q : Quotients p m} {a b : Forms p m}
    {g : Points (Q.realised b) →+ Points (Q.realised a)}
    (D : ClearedMap Q a b g) (ℓ : ℕ) (v : Coords) :
    Q.quotient a (Q.lift ℓ (D.scalar.matrix *ᵥ v))=
      g (Q.quotient b (Q.lift ℓ v)) := by
  let n := D.degreeMultiplier
  let v' : Coords := (n:ℚ)⁻¹ • v
  have n0 : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr D.degreePositive.ne'
  have hv : (n:ℚ) • v'=v := smul_inv_smul₀ n0 _
  have hscaled : scalarMatrix p (trace p m) D.first D.second *ᵥ v' =
      D.scalar.matrix *ᵥ v := by
    rw [←D.clearedScalar,Matrix.smul_mulVec,←Matrix.mulVec_smul,hv]
  have h := D.clearedPoints (Q.lift ℓ v')
  rw [←integralCoefficientsAction,hscaled] at h
  have move : n • g (Q.quotient b (Q.lift ℓ v'))=
      g (Q.quotient b (Q.lift ℓ v)) := by
    rw [←map_nsmul g,←map_nsmul (Q.quotient b),←map_nsmul (Q.lift ℓ),
      ←Nat.cast_smul_eq_nsmul ℚ,hv]
  exact h.trans move

private lemma detBasisNe {p m : ℕ} [Fact p.Prime] (Q : Quotients p m) (q : Forms p m) :
    EllipticFrobeniusForms.det (Q.basis q).C≠0 :=
  normalizationNe (Q.basis q)

/-- The rational intertwiner is integral away from p, on the literal
basis used by the curve population. Only the base torsion lift is used. -/
theorem away {p m : ℕ} [Fact p.Prime] {Q : Quotients p m} {a b : Forms p m}
    {g : Points (Q.realised b) →+ Points (Q.realised a)} (D : ClearedMap Q a b g)
    {ℓ : ℕ} (lp : ℓ.Prime) (diff : ℓ≠p) :
    IntegralAt ℓ (inBases (Q.basis a) (Q.basis b) D.scalar) := by
  intro i j
  let v : Coords := reciprocal (Q.basis b).C *ᵥ Pi.single j 1
  have hv : rational (Q.basis b).C *ᵥ v=Pi.single j 1 := by
    rw [show v=reciprocal (Q.basis b).C *ᵥ Pi.single j 1 from rfl,
      Matrix.mulVec_mulVec,reciprocalRight (detBasisNe Q b),Matrix.one_mulVec]
  have orig : Q.quotient b (Q.lift ℓ v)=0 := by
    apply (Q.kernel ℓ lp diff b v).mpr
    rw [hv]
    intro l
    by_cases e : l=j
    · subst l
      rw [Pi.single_eq_same]
      exact int ℓ lp 1
    · rw [Pi.single_eq_of_ne e]
      exact int ℓ lp 0
  have target : Q.quotient a (Q.lift ℓ (D.scalar.matrix *ᵥ v))=0 := by
    rw [onLift D ℓ v,orig,map_zero]
  have h := (Q.kernel ℓ lp diff a _).mp target i
  change integral ℓ ((rational (Q.basis a).C *ᵥ (D.scalar.matrix *ᵥ v)) i) at h
  rw [show v=reciprocal (Q.basis b).C *ᵥ Pi.single j 1 from rfl,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←inBases,Matrix.mulVec_single] at h
  change integral ℓ ((inBases (Q.basis a) (Q.basis b) D.scalar) i j)
  simpa only [MulOpposite.op_one,one_smul,Matrix.col,Matrix.transpose_apply] using h

end EllipticQuotientTorsion
set_option linter.hashCommand false in
#print axioms EllipticQuotientTorsion.away
