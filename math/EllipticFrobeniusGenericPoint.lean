module

public import EllipticFrobeniusDegree
public import EllipticFrobeniusSecantDegree

@[expose] public section

/-! Astra 6.2. The reduced rational function computed in the secant
calculation is the native abscissa of the generic point minus its
Frobenius image on the actual smooth short Weierstrass equation. -/
noncomputable section
namespace EllipticFrobeniusGenericPoint
open Polynomial EllipticFrobeniusDegree EllipticAffinePoleShape EllipticCoordinateIsomorphism
open GuardedEllipticArithmetic FastEllipticModelFibres EllipticFrobeniusSecant
open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial
set_option maxHeartbeats 15000000
set_option maxRecDepth 10000
variable {p : ℕ} [Fact p.Prime] (a b : ZMod p)

abbrev F := FieldAt a b
abbrev W := curve a b
abbrev coefficients := constantField (W a b)
abbrev extended := model (coefficients a b a) (coefficients a b b)
abbrev xx := xField (W a b)
abbrev yy := yField (W a b)

local instance char : CharP (F a b) p :=
  charP_of_injective_ringHom (coefficients a b).injective p

def injectPolynomial : (ZMod p)[X] →+* F a b :=
  (algebraMap (W a b).CoordinateRing (F a b)).comp (base (W a b))

private lemma inj (P Q : (ZMod p)[X]) (h : injectPolynomial a b P=injectPolynomial a b Q) :
    P=Q := by
  have h1 := IsFractionRing.injective (W a b).CoordinateRing (F a b) h
  have h2 : write (W a b) P 0=write (W a b) Q 0 := by
    rw [show write (W a b) P 0=base (W a b) P from by
      rw [write_algebra,(base (W a b)).map_zero,zero_mul,add_zero],
      show write (W a b) Q 0=base (W a b) Q from by
      rw [write_algebra,(base (W a b)).map_zero,zero_mul,add_zero]]
    exact h1
  exact (write_injective _ h2).1

lemma safe : nonZeroDivisors ((ZMod p)[X]) ≤
    (nonZeroDivisors (F a b)).comap (injectPolynomial a b) := by
  intro P hP
  change injectPolynomial a b P∈nonZeroDivisors _
  rw [mem_nonZeroDivisors_iff_ne_zero]
  exact fun z=>(mem_nonZeroDivisors_iff_ne_zero.mp hP) (inj a b _ 0 (z.trans (map_zero _).symm))

/-- Embed the rational abscissa field at the actual polynomial coordinate. -/
def embed : RatFunc (ZMod p) →+* F a b :=
  RatFunc.liftRingHom (injectPolynomial a b) (safe a b)

lemma embedPolynomial (P : (ZMod p)[X]) :
    embed a b (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) P)=injectPolynomial a b P := by
  have e := RatFunc.liftRingHom_apply_div (injectPolynomial a b) (safe a b) P 1
  simpa only [embed,map_one,div_one] using e
lemma coordX : injectPolynomial a b X=xx a b := by
  change (algebraMap (W a b).CoordinateRing (F a b)) ((base (W a b)) X)=_
  rw [←x_base]

lemma coordC (z : ZMod p) : injectPolynomial a b (C z)=coefficients a b z := by
  change (algebraMap (W a b).CoordinateRing (F a b)) ((base (W a b)) (C z))=_
  rw [const_base]
  rfl

lemma eqn : (yy a b)^2=(xx a b)^3+coefficients a b a*xx a b+coefficients a b b := by
  have e := congrArg (algebraMap (W a b).CoordinateRing (F a b)) (equation a b)
  simpa only [coefficients,constantField,RingHom.comp_apply,map_pow,map_add,map_mul] using e

lemma evalCubic : injectPolynomial a b (cubic a b)=(yy a b)^2 := by
  simp only [cubic,map_add,map_mul,map_pow,coordX,coordC,eqn]

lemma coeffFixed (z : ZMod p) : (coefficients a b z)^p=coefficients a b z := by
  rw [←map_pow,ZMod.pow_card]

lemma smoothExt (h : (model a b).Δ≠0) : (extended a b).toAffine.Δ≠0 := by
  change (extended a b).Δ≠0
  have eq : extended a b=(model a b).map (coefficients a b) := by
    simp [extended,model,WeierstrassCurve.map]
  rw [eq,WeierstrassCurve.map_Δ]
  exact fun e=>h ((coefficients a b).injective (e.trans (map_zero _).symm))

lemma shortEquation (x y : F a b) :
    (extended a b).toAffine.Equation x y ↔
      y^2 = x^3 + coefficients a b a*x + coefficients a b b := by
  rw [equation_iff]
  simp only [extended, model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add]

/-- The generic affine point over the native function field. -/
def generic (h : (model a b).Δ≠0) : (extended a b).toAffine.Point :=
  Point.some (xx a b) (yy a b) (((extended a b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero (smoothExt a b h)).mp
    ((shortEquation a b _ _).mpr (eqn a b)))

/-- Frobenius at the generic affine point, using literal p-th powers. -/
def genericFrob (h : (model a b).Δ≠0) : (extended a b).toAffine.Point :=
  Point.some ((xx a b)^p) ((yy a b)^p)
    (((extended a b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero (smoothExt a b h)).mp
    ((shortEquation a b _ _).mpr (by
      have H := congrArg (fun f : F a b=>f^p) (eqn a b)
      change ((yy a b)^2)^p=(((xx a b)^3)+coefficients a b a*xx a b+coefficients a b b)^p at H
      rw [add_pow_char,add_pow_char,mul_pow,coeffFixed,coeffFixed,pow_right_comm (yy a b) 2 p,
        pow_right_comm (xx a b) 3 p] at H
      exact H)))

private lemma gapNe (p3 : 3<p) : (xx a b)^p-xx a b≠0 := by
  have hP : gap p≠0 := Polynomial.X_pow_sub_X_ne_zero (by omega : 1 < p)
  have e : injectPolynomial a b (gap p)=(xx a b)^p-xx a b := by
    change injectPolynomial a b (X^p-X)=_
    rw [map_sub,map_pow,coordX]
  exact fun z=>hP (inj a b _ 0 (e.trans (z.trans (map_zero _).symm)))

private lemma secantFormula (p3 : 3<p) :
    (((yy a b) - -(yy a b)^p)/((xx a b)-(xx a b)^p))^2-(xx a b)-(xx a b)^p =
      embed a b (EllipticFrobeniusSecantDegree.abscissa a b) := by
  let x := xx a b
  let y := yy a b
  have odd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have ix : p=1+2*((p-1)/2) := by omega
  have yp : y^p=y*(y^2)^((p-1)/2) :=
    (congrArg (fun j : ℕ=>y^j) ix).trans (by rw [pow_add,pow_one,pow_mul])
  have ng := gapNe a b p3
  change x^p-x≠0 at ng
  rw [EllipticFrobeniusSecantDegree.abscissa,embed,RatFunc.liftRingHom_apply_div]
  change ((y- -(y^p))/(x-x^p))^2-x-x^p =
    injectPolynomial a b (cubic a b*((cubic a b)^((p-1)/2)+1)^2-(X^p+X)*(X^p-X)^2) /
      injectPolynomial a b ((X^p-X)^2)
  simp only [map_sub,map_mul,map_pow,map_add,map_one,evalCubic,coordX]
  change ((y- -(y^p))/(x-x^p))^2-x-x^p =
    (y^2*((y^2)^((p-1)/2)+1)^2-(x^p+x)*(x^p-x)^2)/(x^p-x)^2
  have ng' : x-x^p≠0 := fun e=>ng (sub_eq_zero.mpr (sub_eq_zero.mp e).symm)
  rw [yp]
  field_simp [ng,ng']
  ring

/-- The literal native group difference has the computed secant abscissa. -/
theorem coordinates_actual (p3 : 3<p) (h : (model a b).Δ≠0) :
    ∃ ordinate, coordinates (generic a b h - genericFrob a b h) =
      .affine (embed a b (EllipticFrobeniusSecantDegree.abscissa a b)) ordinate := by
  have nx : xx a b≠(xx a b)^p := fun e=>gapNe a b p3 (sub_eq_zero.mpr e.symm)
  rw [sub_eq_add_neg,generic,genericFrob,Point.neg_some,Point.add_of_X_ne nx]
  simp only [coordinates]
  let A := (extended a b).toAffine
  let n := A.negY ((xx a b)^p) ((yy a b)^p)
  let m := A.slope (xx a b) ((xx a b)^p) (yy a b) n
  refine ⟨A.addY (xx a b) ((xx a b)^p) (yy a b) m,?_⟩
  apply congrArg (fun z : F a b=>RawPoint.affine z (A.addY (xx a b) ((xx a b)^p) (yy a b) m))
  try dsimp only [A,n,m]
  rw [addX,slope_of_X_ne nx]
  have nY : (extended a b).toAffine.negY ((xx a b)^p) ((yy a b)^p) = -((yy a b)^p) := by
    simp [extended,model,WeierstrassCurve.toAffine,negY]
  rw [nY]
  simpa only [extended,model,WeierstrassCurve.toAffine,zero_mul,add_zero,sub_zero] using secantFormula a b p3

end EllipticFrobeniusGenericPoint
set_option linter.hashCommand false in
#print axioms EllipticFrobeniusGenericPoint.coordinates_actual
