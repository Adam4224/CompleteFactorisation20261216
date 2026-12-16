module

public import EllipticVeluPolynomial
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! Astra 6.2. The actual rational Vélu coordinates are regular at each
affine source point outside their kernel abscissas. Construct the local
domain and its two maps explicitly, so a later chord product can be
specialized without specializing the whole function field. -/
noncomputable section
namespace BitVeluAffineLocal
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup
open EllipticVeluDescent EllipticVeluAbscissa EllipticVeluPolynomial
open WeierstrassCurve.Affine
open scoped Polynomial Polynomial.Bivariate nonZeroDivisors WeierstrassCurve.Affine
set_option maxHeartbeats 5200000
set_option maxRecDepth 17000

section Place
variable {K : Type*} [Field K] (A B : K)

abbrev Curve := (model A B).toAffine
abbrev Coord := (Curve A B).CoordinateRing
abbrev Functions := (Curve A B).FunctionField

abbrev poly : K[X]→+*Coord A B := AdjoinRoot.of (Curve A B).polynomial
abbrev ordinate : Coord A B := AdjoinRoot.root (Curve A B).polynomial

private theorem polynomial_eq : (Curve A B).polynomial =
    (X:K[X][X])^2-C (X^3+C A*X+C B) := by
  simp only [Curve,model,WeierstrassCurve.toAffine,polynomial,C_0,zero_mul,add_zero]

variable {u v : K} (h : v^2=u^3+A*u+B)

include h in
theorem root_at : (Curve A B).polynomial.eval₂ (evalRingHom u) v=0 := by
  rw [polynomial_eq,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
  change v^2-(X^3+C A*X+C B : K[X]).eval u=0
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C,sub_eq_zero]
  exact h

def pointEval : Coord A B→+*K := AdjoinRoot.lift (evalRingHom u) v (root_at A B h)

theorem point_poly (P : K[X]) : pointEval A B h (poly A B P)=P.eval u :=
  AdjoinRoot.lift_of _

theorem point_ordinate : pointEval A B h (ordinate A B)=v := AdjoinRoot.lift_root _

def denominators : Submonoid (Coord A B) :=
  (IsUnit.submonoid K).comap (pointEval A B h).toMonoidHom

abbrev At := Localization (denominators A B h)

theorem denom_at (q : denominators A B h) : IsUnit (pointEval A B h q.val) := q.property

private theorem denom_safe : denominators A B h≤nonZeroDivisors (Coord A B) := by
  intro z hz
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro z0
  apply (isUnit_iff_ne_zero.mp (denom_at A B h ⟨z,hz⟩))
  change pointEval A B h z=0
  rw [z0,map_zero]

instance : IsDomain (At A B h) := IsLocalization.isDomain_localization (denom_safe A B h)

theorem denom_function (q : denominators A B h) :
    IsUnit (algebraMap (Coord A B) (Functions A B) q.val) := by
  apply isUnit_iff_ne_zero.mpr
  have q0 : q.val≠0 := mem_nonZeroDivisors_iff_ne_zero.mp (denom_safe A B h q.property)
  exact fun eq=>q0 ((IsFractionRing.injective (Coord A B) (Functions A B)) (eq.trans (map_zero _).symm))

def specialize : At A B h→+*K := IsLocalization.lift (denom_at A B h)

def intoFunctions : At A B h→+*Functions A B := IsLocalization.lift (denom_function A B h)

theorem intoFunctions_injective : Function.Injective (intoFunctions A B h) := by
  unfold intoFunctions
  apply (IsLocalization.lift_injective_iff (denom_function A B h)).mpr
  intro n d
  exact ⟨fun eq=>congrArg (algebraMap (Coord A B) (Functions A B))
    (IsLocalization.injective (At A B h) (denom_safe A B h) eq),
    fun eq=>congrArg (algebraMap (Coord A B) (At A B h))
      (IsFractionRing.injective (Coord A B) (Functions A B) eq)⟩

def liveDenominator (d : Coord A B) (live : pointEval A B h d≠0) : denominators A B h :=
  ⟨d,by change IsUnit (pointEval A B h d); exact isUnit_iff_ne_zero.mpr live⟩

def fraction (n d : Coord A B) (live : pointEval A B h d≠0) : At A B h :=
  IsLocalization.mk' (At A B h) n (liveDenominator A B h d live)

theorem specialize_fraction (n d : Coord A B) (live : pointEval A B h d≠0) :
    specialize A B h (fraction A B h n d live) = pointEval A B h n/pointEval A B h d := by
  unfold specialize fraction
  apply (IsLocalization.lift_mk'_spec (denom_at A B h) _ _ _).mpr
  change pointEval A B h n=pointEval A B h d*(pointEval A B h n/pointEval A B h d)
  rw [mul_comm,div_mul_cancel₀ _ live]

theorem functions_fraction (n d : Coord A B) (live : pointEval A B h d≠0) :
    intoFunctions A B h (fraction A B h n d live) =
      algebraMap (Coord A B) (Functions A B) n/algebraMap (Coord A B) (Functions A B) d := by
  unfold intoFunctions fraction
  apply (IsLocalization.lift_mk'_spec (denom_function A B h) _ _ _).mpr
  let f : Coord A B→+*Functions A B := algebraMap _ _
  change f n=f d*(f n/f d)
  have h0 : f d≠0 := isUnit_iff_ne_zero.mp (denom_function A B h (liveDenominator A B h d live))
  rw [mul_comm,div_mul_cancel₀ _ h0]

end Place

section Velu
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]

local notation "A" => coefficient a K
local notation "B" => coefficient b K

abbrev inField : Coord A B→+*Functions A B := algebraMap _ _

theorem pulled_regular {u v : K} (h : v^2=u^3+A*u+B) (off : u∉abscissas G) :
    ∃ x y : At A B h,
      intoFunctions A B h x = inField (a:=a) (b:=b) (poly A B (num G))/
        inField (a:=a) (b:=b) (poly A B (den G)) ∧
      intoFunctions A B h y = inField (a:=a) (b:=b) (ordinate A B)*
        (inField (a:=a) (b:=b) (poly A B (EllipticVeluSmoothCriterion.wronskian (num G) (den G)))/
          (inField (a:=a) (b:=b) (poly A B (den G)))^2) ∧
      specialize A B h x = (num G).eval u/(den G).eval u ∧
      specialize A B h y = v*((EllipticVeluSmoothCriterion.wronskian (num G) (den G)).eval u/(den G).eval u^2) := by
  let D := poly A B (den G)
  let N := poly A B (num G)
  let W := poly A B (EllipticVeluSmoothCriterion.wronskian (num G) (den G))
  have d0 : (den G).eval u≠0 := EllipticPoleSurjectivity.eval_denominator_ne
    (abscissas G) (EllipticVeluOnto.order G) off
  have d1 : pointEval A B h D≠0 := by
    change pointEval A B h (poly A B (den G))≠0
    rw [point_poly]
    exact d0
  have d2 : pointEval A B h (D^2)≠0 := by rw [map_pow]; exact pow_ne_zero 2 d1
  refine ⟨fraction A B h N D d1,fraction A B h (ordinate A B*W) (D^2) d2,
    functions_fraction A B h N D d1,?_,?_,?_⟩
  · rw [functions_fraction,map_mul,map_pow,mul_div_assoc]
  · rw [specialize_fraction]
    dsimp only [N,D]
    rw [point_poly,point_poly]
  · rw [specialize_fraction,map_mul,map_pow,point_ordinate]
    dsimp only [W,D]
    rw [point_poly,point_poly,mul_div_assoc]

end Velu
end BitVeluAffineLocal

set_option linter.hashCommand false in
#print axioms BitVeluAffineLocal.pulled_regular
