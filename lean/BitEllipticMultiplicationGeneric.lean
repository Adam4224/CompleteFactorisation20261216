module

public import BitEllipticRationalPointPullback
public import BitEllipticPullbackDegree
public import BitEllipticDegreeQuadratic
public import Batteries.Tactic.OpenPrivate
import all BitEllipticGenericDegree
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. Multiplication by a positive integer takes the literal
generic point to a point with transcendental abscissa and gives a
function-field extension of degree n². -/
noncomputable section
namespace BitEllipticMultiplicationGeneric
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusDegree EllipticFrobeniusGroup EllipticVeluAbscissa
open EllipticShortFunctionField BitEllipticGenericDegree BitEllipticKummerDegree
open scoped Classical WeierstrassCurve.Affine
open EllipticVeluInvariance (generic)
open private represents_rational from BitEllipticGenericDegree
open BitEllipticGenericDegree (rational_read)
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "O" => Odd (a:=a) (b:=b) (K:=K)
attribute [local instance] EllipticVeluInvariance.lowAlgebra
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

local instance towerK : @IsScalarTower (ZMod p) K T
    (inferInstance : Algebra (ZMod p) K).toSMul (inferInstance : Algebra K T).toSMul
    (inferInstance : Algebra (ZMod p) T).toSMul := IsScalarTower.of_algebraMap_eq fun _=>rfl

variable (source : (model a b).Δ≠0) (two : (2:K)≠0)

theorem degree_multiple (n : ℕ) :
    BitEllipticGenericDegree.degree two (n • generator (K:=K) source)=n^2 := by
  let d (X : O) : ℤ := (BitEllipticGenericDegree.degree two X:ℤ)
  have d0 : d 0=0 := by
    dsimp only [d]
    exact_mod_cast BitEllipticGenericDegree.degree_zero (a:=a) (b:=b) two
  have pl (X Y : O) : d (X+Y)+d (X-Y)=2*(d X+d Y) := by
    dsimp only [d]
    exact_mod_cast degree_parallelogram source two X Y
  have q := BitEllipticDegreeQuadratic.degree_zsmul d d0 pl (n:ℤ) (generator (K:=K) source)
  have dg : d (generator (K:=K) source)=1 := by
    dsimp only [d]
    exact_mod_cast degree_generator source two
  rw [natCast_zsmul,dg,mul_one] at q
  dsimp only [d] at q
  exact_mod_cast q

include two in
theorem multiple_live {n : ℕ} (positive : 0<n) :
    (n • (generator (K:=K) source)).val≠0 := by
  intro e
  have eq := degree_multiple source two n
  have z : n • (generator (K:=K) source)=0 := Subtype.ext e
  rw [z,BitEllipticGenericDegree.degree_zero] at eq
  exact pow_ne_zero 2 positive.ne' eq.symm

include two in
theorem multiple_nonconstant {n : ℕ} (positive : 0<n) (u : K) :
    pointX (n • (generator (K:=K) source)).val≠algebraMap K T u := by
  intro e
  have abscissa : embed A B (RatFunc.C u)=pointX (n • (generator (K:=K) source)).val :=
    (BitEllipticPullbackDegree.embed_constant A B u).trans e.symm
  have d := represented_degree two _ _ (represents_rational (multiple_live source two positive) abscissa)
  rw [degree_multiple source two] at d
  simp only [height,ofRational,RatFunc.num_C,RatFunc.denom_C,Polynomial.natDegree_C,Polynomial.natDegree_one,max_self] at d
  exact pow_ne_zero 2 positive.ne' d

def pullback {n : ℕ} (positive : 0<n) : T→ₐ[ZMod p]T :=
  BitEllipticRationalPointPullback.asAlgHom (n • (generator (K:=K) source)).val
    (multiple_nonconstant source two positive)

theorem on_generic {n : ℕ} (positive : 0<n) :
    EllipticVeluScalarExtension.pointMap (pullback source two positive) (generic (K:=K) source)=
      n • generic (K:=K) source :=
  BitEllipticRationalPointPullback.generic_maps _ _ source

theorem constants {n : ℕ} (positive : 0<n) (u : K) :
    pullback source two positive (algebraMap K T u)=algebraMap K T u :=
  BitEllipticRationalPointPullback.constant (n • (generator (K:=K) source)).val (multiple_nonconstant source two positive) u

theorem degree {n : ℕ} (positive : 0<n) :
    Module.finrank (pullback source two positive).toRingHom.fieldRange T=n^2 := by
  let P := n • (generator (K:=K) source)
  let f := (pullback source two positive).toRingHom
  obtain ⟨r,hr⟩ := rational_read two P
  have nonconstant : BitRatFuncAllDegrees.Nonconstant r := by
    intro u e
    have h := hr
    rw [e,BitEllipticPullbackDegree.embed_constant] at h
    exact multiple_nonconstant source two positive u h.symm
  have abscissa : f (xField (W A B))=embed A B r :=
    (BitEllipticRationalPointPullback.x P.val (multiple_nonconstant source two positive)).trans hr.symm
  have D := BitEllipticPullbackDegree.actual f r nonconstant (constants source two positive) abscissa
  have dp : BitEllipticGenericDegree.degree two P=BitRatFuncAllDegrees.rationalHeight r :=
    represented_degree two P _ (represents_rational (multiple_live source two positive) hr)
  rw [←dp,degree_multiple source two] at D
  exact D

end BitEllipticMultiplicationGeneric

set_option linter.hashCommand false in
#print axioms BitEllipticMultiplicationGeneric.degree
