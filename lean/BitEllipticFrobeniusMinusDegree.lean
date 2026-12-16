module

public import BitEllipticFrobeniusCharacteristic
public import BitEllipticMultiplicationGeneric
public import Batteries.Tactic.OpenPrivate
import all BitEllipticGenericDegree
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. The degree of a generic Frobenius minus an integer
multiple is the exact trace quadratic, with the trace read from the
finite point count. -/
noncomputable section
namespace BitEllipticFrobeniusMinusDegree
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup EllipticVeluAbscissa
open EllipticShortFunctionField EllipticFrobeniusDegree
open BitEllipticGenericDegree BitEllipticDegreeQuadratic
open scoped Classical WeierstrassCurve.Affine
open EllipticVeluInvariance (generic)
open private represents_rational from BitEllipticGenericDegree
open BitEllipticGenericDegree (rational_read)
set_option maxHeartbeats 12000000
set_option maxRecDepth 17500

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "O" => Odd (a:=a) (b:=b) (K:=K)
abbrev traceAt (a b : ZMod p) : ℤ :=
  EllipticTraceExceptions.trace p (Nat.card (model a b).toAffine.Point)
local notation "t" => traceAt a b
attribute [local instance] EllipticVeluInvariance.lowAlgebra
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _
local instance towerK : @IsScalarTower (ZMod p) K T
    (inferInstance : Algebra (ZMod p) K).toSMul (inferInstance : Algebra K T).toSMul
    (inferInstance : Algebra (ZMod p) T).toSMul := IsScalarTower.of_algebraMap_eq fun _=>rfl

variable (source : (model a b).Δ≠0) (two : (2:K)≠0) (p3 : 3<p) (r : ℤ)
local notation "g" => generator (K:=K) source
local notation "Φ" => BitEllipticGenericDegree.frobenius (a:=a) (b:=b) (K:=K)
local notation "P" => Φ g - r • g
local notation "norm" => r^2-t*r+(p:ℤ)

include two p3

theorem quadratic : (BitEllipticGenericDegree.degree two (Φ g-r • g):ℤ)=norm := by
  let D (X : O) : ℤ := (BitEllipticGenericDegree.degree two X:ℤ)
  have d0 : D 0=0 := by
    dsimp only [D]
    exact_mod_cast BitEllipticGenericDegree.degree_zero (a:=a) (b:=b) two
  have pl (X Y : O) : D (X+Y)+D (X-Y)=2*(D X+D Y) := by
    dsimp only [D]
    exact_mod_cast degree_parallelogram source two X Y
  have g1 : D g=1 := by
    dsimp only [D]
    exact_mod_cast degree_generator source two
  have dF : D (Φ g)=(p:ℤ) := by
    dsimp only [D]
    rw [degree_frobenius,degree_generator source two,mul_one]
  have dSub : D (g-Φ g)=(Nat.card (model a b).toAffine.Point:ℤ) := by
    dsimp only [D]
    rw [BitEllipticFrobeniusSecants.minus_degree source p3 two]
  have pr : pair D (Φ g) g=t := by
    have e := degree_sub D pl g (Φ g)
    rw [dSub,g1,dF,pair_symm D] at e
    unfold traceAt EllipticTraceExceptions.trace
    omega
  change D (Φ g-r • g)=norm
  rw [degree_sub D pl,degree_zsmul D d0 pl,pair_zsmul_right D d0 pl,dF,g1,pr]
  ring

theorem live (positive : 0<norm) : (Φ g-r • g).val≠0 := by
  intro e
  have n := quadratic source two p3 r
  have bad : Φ g-r • g=0 := Subtype.ext e
  rw [bad,BitEllipticGenericDegree.degree_zero,Nat.cast_zero] at n
  omega

theorem nonconstant (positive : 0<norm) (u : K) :
    pointX (Φ g-r • g).val≠algebraMap K T u := by
  intro e
  have h := represented_degree two P _ (represents_rational (live source two p3 r positive)
    ((BitEllipticPullbackDegree.embed_constant A B u).trans e.symm))
  simp only [BitEllipticKummerDegree.height,BitEllipticKummerDegree.ofRational,RatFunc.num_C,RatFunc.denom_C,
    Polynomial.natDegree_C,Polynomial.natDegree_one,max_self] at h
  have n := quadratic source two p3 r
  rw [h,Nat.cast_zero] at n
  omega

def pullback (positive : 0<norm) : T→ₐ[ZMod p]T :=
  BitEllipticRationalPointPullback.asAlgHom (Φ g-r • g).val (nonconstant source two p3 r positive)

theorem on_generic (positive : 0<norm) :
    EllipticVeluScalarExtension.pointMap (pullback source two p3 r positive) (generic (K:=K) source)=
      frob T a b (generic (K:=K) source)-r • generic (K:=K) source :=
  BitEllipticRationalPointPullback.generic_maps _ _ source

theorem constants (positive : 0<norm) (u : K) :
    pullback source two p3 r positive (algebraMap K T u)=algebraMap K T u :=
  BitEllipticRationalPointPullback.constant (P).val (nonconstant source two p3 r positive) u

theorem fieldDegree (positive : 0<norm) :
    (Module.finrank (pullback source two p3 r positive).toRingHom.fieldRange T:ℤ)=norm := by
  let f := (pullback source two p3 r positive).toRingHom
  obtain ⟨s,hs⟩ := rational_read two P
  have good : BitRatFuncAllDegrees.Nonconstant s := by
    intro u e
    have h := hs
    rw [e,BitEllipticPullbackDegree.embed_constant] at h
    exact nonconstant source two p3 r positive u h.symm
  have abscissa : f (xField (W A B))=embed A B s :=
    (BitEllipticRationalPointPullback.x (P).val (nonconstant source two p3 r positive)).trans hs.symm
  have D := BitEllipticPullbackDegree.actual f s good (constants source two p3 r positive) abscissa
  have dp : BitEllipticGenericDegree.degree two P=BitRatFuncAllDegrees.rationalHeight s :=
    represented_degree two P _ (represents_rational (live source two p3 r positive) hs)
  change (Module.finrank f.fieldRange T:ℤ)=norm
  rw [D,←dp]
  exact quadratic source two p3 r

end BitEllipticFrobeniusMinusDegree

set_option linter.hashCommand false in
#print axioms BitEllipticFrobeniusMinusDegree.fieldDegree
