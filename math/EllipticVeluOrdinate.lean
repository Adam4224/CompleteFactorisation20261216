module

public import EllipticVeluAbscissa

@[expose] public section

/-! Astra 6.2. In the literal Vélu sum the ordinate is the old ordinate
times the derivative of the rational abscissa. This gives the exact
derivative terms before grouping by kernel abscissa. -/
noncomputable section
namespace EllipticVeluOrdinate
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent EllipticVeluAbscissa
open FastEllipticModelFibres (modelEquation)
open WeierstrassCurve.Affine Finset
open scoped Classical BigOperators WeierstrassCurve.Affine
set_option maxHeartbeats 9500000
set_option maxRecDepth 15000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p}

private theorem secantY {P Q : Points K a b} (hp : P≠0) (hq : Q≠0) (different : pointX P≠pointX Q) :
    pointY (P+Q) = ((pointY P-pointY Q)/(pointX P-pointX Q)) *
      (2*pointX P+pointX Q)-((pointY P-pointY Q)/(pointX P-pointX Q))^3-pointY P := by
  cases P with
  | zero => exact (hp rfl).elim
  | @some x y nonsing =>
    cases Q with
    | zero => exact (hq rfl).elim
    | @some u v other =>
      change x≠u at different
      rw [Point.add_of_X_ne different]
      change (baseChanged K a b).toAffine.addY x u y
        ((baseChanged K a b).toAffine.slope x u y v) =
        ((y-v)/(x-u))*(2*x+u)-((y-v)/(x-u))^3-y
      rw [slope_of_X_ne different,baseChangedModel]
      simp only [addY,negY,negAddY,addX,model,zero_mul,add_zero,sub_zero,zero_sub]
      ring

private theorem equation_of_point {P : Points K a b} (hp : P≠0) :
    (pointY P)^2=(pointX P)^3+coefficient a K*(pointX P)+coefficient b K := by
  cases P with
  | zero => exact (hp rfl).elim
  | @some x y good =>
    have e := good.1
    rw [baseChangedModel] at e
    change y^2=x^3+coefficient a K*x+coefficient b K
    rw [equation_iff] at e
    simpa only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add, coefficient] using e

def term (x : K) (Q : Points K a b) : K :=
  -((3*(pointX Q)^2+coefficient a K)/(x-pointX Q)^2)-
    (4*(pointY Q)^2/(x-pointX Q)^3)

theorem pair {P Q : Points K a b} (hp : P≠0) (hq : Q≠0) (different : pointX P≠pointX Q) :
    (pointY (P+Q)-pointY Q)+(pointY (P+(-Q))-pointY (-Q)) =
      2*pointY P*term (pointX P) Q := by
  have hneg : -Q≠0 := by simpa only [neg_ne_zero] using hq
  have xn : pointX P≠pointX (-Q) := by rwa [x_neg]
  rw [secantY hp hq different,secantY hp hneg xn,x_neg,y_neg]
  let x := pointX P
  let y := pointY P
  let u := pointX Q
  let v := pointY Q
  let A := coefficient a K
  let B := coefficient b K
  have ey : y^2=x^3+A*x+B := equation_of_point hp
  have ev : v^2=u^3+A*u+B := equation_of_point hq
  change (((y-v)/(x-u))*(2*x+u)-((y-v)/(x-u))^3-y-v)+
      (((y- -v)/(x-u))*(2*x+u)-((y- -v)/(x-u))^3-y- -v) =
      2*y*(-((3*u^2+A)/(x-u)^2)-(4*v^2/(x-u)^3))
  have nz : x-u≠0 := sub_ne_zero.mpr different
  have normal (z : K) : ((y-z)/(x-u))*(2*x+u)-((y-z)/(x-u))^3-y-z =
      ((y-z)*(2*x+u)*(x-u)^2-(y-z)^3-(y+z)*(x-u)^3)/(x-u)^3 := by
    field_simp [nz]
    ring
  have rhs : 2*y*(-((3*u^2+A)/(x-u)^2)-(4*v^2/(x-u)^3)) =
      (-2*y*((3*u^2+A)*(x-u)+4*v^2))/(x-u)^3 := by
    field_simp [nz]
    ring
  rw [normal v,normal (-v),←add_div,rhs]
  congr 1
  linear_combination -2*y*ey+2*y*ev

variable (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFintype : Fintype G := Fintype.ofFinite G

theorem translate_y {P : Points K a b} (hp : P≠0) (off : pointX P∉abscissas G)
    (two : (2:K)≠0) :
    yCoord (raw G P)=pointY P*(1+∑ q∈nonzeroMembers G,term (pointX P) q.val) := by
  let x := pointX P
  let y := pointY P
  let S := nonzeroMembers G
  let f (q : G) : K := pointY (P+q.val)-memberY G q
  let g (q : G) : K := term x q.val
  have split : ∑ q : G,f q=y+∑ q∈S,f q := by
    rw [←Finset.sum_erase_add Finset.univ f (Finset.mem_univ 0)]
    simp [f,S,nonzeroMembers,y,coordinates,yCoord,add_comm]
    rfl
  have reverse : ∑ q∈S,f (-q)=∑ q∈S,f q := by
    apply Finset.sum_equiv (Equiv.neg G)
    · intro q
      simp [S,nonzeroMembers]
    · intro q _
      rfl
  have pair_sum : ∑ q∈S,(f q+f (-q))=∑ q∈S,2*y*g q := by
    apply Finset.sum_congr rfl
    intro q hq
    have away : x≠memberX G q := fun e=>off (Finset.mem_image.mpr ⟨q,hq,e.symm⟩)
    exact pair hp (member_point_nonzero G hq) away
  rw [Finset.sum_add_distrib,reverse,←Finset.mul_sum,←two_mul] at pair_sum
  have sum_eq : ∑ q∈S,f q=y*(∑ q∈S,g q) := by
    apply mul_left_cancel₀ two
    exact pair_sum.trans (mul_assoc _ _ _)
  rw [raw,if_neg (not_kernel G hp off)]
  change (∑ q : G,f q)=y*(1+∑ q∈S,g q)
  rw [split,sum_eq,mul_add,mul_one]

end EllipticVeluOrdinate
set_option linter.hashCommand false in
#print axioms EllipticVeluOrdinate.translate_y
