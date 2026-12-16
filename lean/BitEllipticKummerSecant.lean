module

public import BitEllipticKummerDegree
public import BitVeluChordLocal
public import Batteries.Tactic.OpenPrivate
import all BitVeluChordLocal
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. The homogeneous abscissa formulas are the actual native
group chord and tangent formulas. Comparing the two primitive triples
gives the degree parallelogram on all represented point pairs. -/
noncomputable section
namespace BitEllipticKummerSecant
open Polynomial BitEllipticKummerDegree GuardedEllipticArithmetic
open EllipticFrobeniusGroup EllipticVeluDescent EllipticVeluAbscissa
open WeierstrassCurve.Affine
open private affine_sum_x from BitVeluChordLocal
open private equation_of_point from EllipticVeluOrdinate
open scoped Polynomial Classical WeierstrassCurve.Affine
local notation "symPoly" => BitEllipticKummerDegree.Symmetric
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

section PolynomialTriples
variable {K : Type*} [Field K] [IsAlgClosed K]

private structure Cross (T S : Triple K) : Prop where
  ds : T.den*S.sum=T.sum*S.den
  dp : T.den*S.prod=T.prod*S.den
  sp : T.sum*S.prod=T.prod*S.sum

private theorem bezout (S : Triple K) (hS : Primitive S) :
    ∃ r s t : K[X],r*S.den+s*S.sum+t*S.prod=1 := by
  let u := EuclideanDomain.gcd S.den S.sum
  let v := EuclideanDomain.gcd u S.prod
  have unit : IsUnit v := by
    by_contra notUnit
    obtain ⟨z,zr⟩ := IsAlgClosed.exists_root v (fun e=>notUnit (isUnit_iff_degree_eq_zero.mpr e))
    have ⟨left,right⟩ := isRoot_gcd_iff_isRoot_left_right.mp zr
    have both := isRoot_gcd_iff_isRoot_left_right.mp left
    exact hS z ⟨both.1,both.2,right⟩
  obtain ⟨inv,eq⟩ := unit.exists_right_inv
  let i := EuclideanDomain.gcdA u S.prod
  let j := EuclideanDomain.gcdB u S.prod
  let a := EuclideanDomain.gcdA S.den S.sum
  let b := EuclideanDomain.gcdB S.den S.sum
  have hu : u=S.den*a+S.sum*b := EuclideanDomain.gcd_eq_gcd_ab _ _
  have hv : v=u*i+S.prod*j := EuclideanDomain.gcd_eq_gcd_ab _ _
  refine ⟨a*i*inv,b*i*inv,j*inv,?_⟩
  calc
    _ = ((S.den*a+S.sum*b)*i+S.prod*j)*inv := by ring
    _ = _ := by rw [←hu,←hv,eq]

private theorem same_height {T S : Triple K} (hT : Primitive T) (hS : Primitive S) (e : Cross T S) :
    tripleHeight T=tripleHeight S := by
  obtain ⟨a,b,c,one⟩ := bezout S hS
  let scale := a*T.den+b*T.sum+c*T.prod
  have d : T.den=scale*S.den := by
    dsimp only [scale]
    linear_combination -T.den*one+b*e.ds+c*e.dp
  have s : T.sum=scale*S.sum := by
    dsimp only [scale]
    linear_combination -T.sum*one-a*e.ds+c*e.sp
  have p : T.prod=scale*S.prod := by
    dsimp only [scale]
    linear_combination -T.prod*one-a*e.dp-b*e.sp
  have unit : IsUnit scale := by
    by_contra nonunit
    obtain ⟨z,zr⟩ := IsAlgClosed.exists_root scale (fun eq=>nonunit (isUnit_iff_degree_eq_zero.mpr eq))
    change scale.eval z=0 at zr
    apply hT z
    simp only [d,s,p,eval_mul,zr,zero_mul,and_self]
  have deg (P : K[X]) : (scale*P).natDegree=P.natDegree := by
    by_cases zero : P=0
    · simp only [zero,mul_zero]
    rw [natDegree_mul unit.ne_zero zero,natDegree_eq_zero_of_isUnit unit,zero_add]
  unfold tripleHeight
  rw [d,s,p,deg,deg,deg]

theorem same_abscissa_height (P Q : Abscissa K) (eq : P.num*Q.den=Q.num*P.den) : height P=height Q := by
  have cross : Cross (symPoly P infinity) (symPoly Q infinity) := by
    constructor
    · simp only [BitEllipticKummerDegree.Symmetric,infinity,mul_zero,zero_mul]
    · simp only [BitEllipticKummerDegree.Symmetric,infinity,mul_zero,zero_mul]
    · simpa only [BitEllipticKummerDegree.Symmetric,infinity,mul_zero,one_mul,mul_one,zero_add,mul_comm P.den]
        using eq.symm
  have e := same_height (symmetric_primitive P infinity) (symmetric_primitive Q infinity) cross
  rw [symmetric_height,symmetric_height] at e
  exact Nat.add_right_cancel e

end PolynomialTriples

section FieldPoints
variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L] {a b : ZMod p}

private def homogeneous (P : Points L a b) : L×L :=
  if P=0 then (1,0) else (pointX P,1)

private theorem homogeneous_zero : homogeneous (0:Points L a b)=(1,0) := by
  unfold homogeneous
  rw [if_pos rfl]

private def fieldKummer (A B : L) (P Q : L×L) : L×L×L :=
  let n := P.1*Q.1
  let d := P.2*Q.2
  let s := P.1*Q.2+Q.1*P.2
  let gap := P.1*Q.2-Q.1*P.2
  (gap^2,2*s*(n+A*d)+4*B*d^2,(n-A*d)^2-4*B*s*d)

private def fieldSymmetric (P Q : L×L) : L×L×L :=
  (P.2*Q.2,P.1*Q.2+Q.1*P.2,P.1*Q.1)

private def scalePair (r : L) (P : L×L) : L×L := (r*P.1,r*P.2)
private def scaleTriple (r : L) (T : L×L×L) : L×L×L := (r*T.1,r*T.2.1,r*T.2.2)

private theorem scale_scale (r s : L) (T : L×L×L) :
    scaleTriple r (scaleTriple s T)=scaleTriple (r*s) T := by
  simp only [scaleTriple,mul_assoc]

private theorem scale_kummer (A B : L) (r s : L) (P Q : L×L) :
    fieldKummer A B (scalePair r P) (scalePair s Q)=scaleTriple ((r*s)^2) (fieldKummer A B P Q) := by
  simp only [fieldKummer,scalePair,scaleTriple,Prod.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

private theorem scale_symmetric (r s : L) (P Q : L×L) :
    fieldSymmetric (scalePair r P) (scalePair s Q)=scaleTriple (r*s) (fieldSymmetric P Q) := by
  simp only [fieldSymmetric,scalePair,scaleTriple,Prod.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

private theorem symmetric_comm (P Q : L×L) : fieldSymmetric P Q=fieldSymmetric Q P := by
  simp only [fieldSymmetric,mul_comm,add_comm]

private theorem homogeneous_neg (P : Points L a b) : homogeneous (-P)=homogeneous P := by
  by_cases zero : P=0
  · rw [zero,neg_zero]
  · rw [homogeneous,homogeneous,if_neg (neg_ne_zero.mpr zero),if_neg zero,x_neg]

private theorem nonzero_add {P Q : Points L a b} (different : pointX P≠pointX Q) : P+Q≠0 := by
  intro zero
  have e : P= -Q := eq_neg_of_add_eq_zero_left zero
  apply different
  rw [e,x_neg]

private theorem four_ne_zero (two : (2:L)≠0) : (4:L)≠0 := by
  have four : (4:L)=2*2 := by norm_num
  rw [four]
  exact mul_ne_zero two two

local notation "A" => coefficient a L
local notation "B" => coefficient b L

private theorem tangent {P : Points L a b} (p0 : P≠0) (y0 : pointY P≠0) (two : (2:L)≠0) :
    P+P≠0 ∧ (4*(pointY P)^2)*pointX (P+P)=
      ((pointX P)^2-A)^2-8*B*pointX P := by
  cases P with
  | zero => exact (p0 rfl).elim
  | @some x y h =>
    change y≠0 at y0
    have yne : y≠(baseChanged L a b).toAffine.negY x y := by
      rw [shortNeg]
      intro e
      have z : (2:L)*y=0 := by linear_combination e
      exact y0 ((mul_eq_zero.mp z).resolve_left two)
    have eq : y^2=x^3+A*x+B := equation_of_point p0
    rw [Point.add_self_of_Y_ne yne]
    refine ⟨?_,?_⟩
    · intro e
      cases e
    change (4*y^2)*(baseChanged L a b).toAffine.addX x x ((baseChanged L a b).toAffine.slope x x y y)=
      (x^2-A)^2-8*B*x
    rw [slope_of_Y_ne rfl yne,baseChangedModel]
    simp only [model,negY,addX,zero_mul,mul_zero,add_zero,sub_zero,zero_sub,sub_neg_eq_add]
    have dy : y+y≠0 := by rw [←two_mul]; exact mul_ne_zero two y0
    have dy2 : (y+y)^2 = 4*y^2 := by ring
    calc
      _ = (3*x^2+A)^2-8*x*y^2 := by
        rw [←dy2, mul_sub, mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 dy), dy2]
        ring
      _ = _ := by linear_combination (-8*x)*eq

private theorem diagonal (P : Points L a b) (p0 : P≠0) (two : (2:L)≠0) :
    ∃ h : L,fieldKummer A B (homogeneous P) (homogeneous P)=
      scaleTriple h (fieldSymmetric (homogeneous (P+P)) (homogeneous (0:Points L a b))) := by
  have eq : (pointY P)^2=(pointX P)^3+A*pointX P+B := equation_of_point p0
  have eqSum : 2*(pointX P+pointX P)*(pointX P*pointX P+A)+4*B=4*(pointY P)^2 := by
    linear_combination -4*eq
  by_cases y : pointY P=0
  · have neg : P= -P := by
      cases P with
      | zero => rfl
      | @some x y' witness =>
        change y'=0 at y
        rw [Point.neg_some,Point.some.injEq,shortNeg,y,neg_zero]
        exact ⟨rfl,rfl⟩
    have twice : P+P=0 := by
      calc
        _ = P+(-P) := congrArg (P+·) neg
        _ = _ := add_neg_cancel P
    refine ⟨(pointX P*pointX P-A)^2-4*B*(pointX P+pointX P),?_⟩
    rw [twice,homogeneous_zero]
    simp only [homogeneous,if_neg p0,fieldKummer,fieldSymmetric,scaleTriple,
      mul_one,one_mul,mul_zero,zero_mul,add_zero,sub_self,zero_pow (by decide : 2≠0),one_pow]
    simp only [y,zero_pow (by decide : 2≠0),mul_zero] at eqSum
    rw [eqSum]
  · obtain ⟨nonzero,tx⟩ := tangent p0 y two
    refine ⟨4*(pointY P)^2,?_⟩
    rw [homogeneous_zero]
    simp only [homogeneous,if_neg p0,if_neg nonzero,fieldKummer,fieldSymmetric,scaleTriple,
      mul_one,one_mul,mul_zero,zero_mul,zero_add,add_zero,sub_self,zero_pow (by decide : 2≠0),one_pow,
      Prod.mk.injEq]
    refine ⟨True.intro,eqSum,?_⟩
    rw [pow_two (pointX P)] at tx
    linear_combination -tx

private theorem secants (P Q : Points L a b) (p0 : P≠0) (q0 : Q≠0) (distinct : pointX P≠pointX Q) :
    ∃ h : L,fieldKummer A B (homogeneous P) (homogeneous Q)=
      scaleTriple h (fieldSymmetric (homogeneous (P+Q)) (homogeneous (P-Q))) := by
  let x := pointX P
  let y := pointY P
  let u := pointX Q
  let v := pointY Q
  let d := (x-u)^2
  have gap : x-u≠0 := sub_ne_zero.mpr distinct
  have d0 : d≠0 := pow_ne_zero _ gap
  have eqP : y^2=x^3+A*x+B := equation_of_point p0
  have eqQ : v^2=u^3+A*u+B := equation_of_point q0
  have plus : P+Q≠0 := nonzero_add distinct
  have minus : P-Q≠0 := by
    rw [sub_eq_add_neg]
    exact nonzero_add (by simpa only [x_neg] using distinct)
  have xp : pointX (P+Q)=((y-v)/(x-u))^2-x-u := affine_sum_x p0 q0 distinct
  have xm : pointX (P-Q)=((y+v)/(x-u))^2-x-u := by
    rw [sub_eq_add_neg,affine_sum_x p0 (neg_ne_zero.mpr q0) (by simpa only [x_neg] using distinct),
      x_neg,y_neg,sub_neg_eq_add]
  have pNum : d*pointX (P+Q)=(y-v)^2-(x+u)*d := by
    rw [xp,div_pow]
    change (x-u)^2*(((y-v)^2/(x-u)^2)-x-u)=_
    field_simp [gap]
    ring
  have mNum : d*pointX (P-Q)=(y+v)^2-(x+u)*d := by
    rw [xm,div_pow]
    change (x-u)^2*(((y+v)^2/(x-u)^2)-x-u)=_
    field_simp [gap]
    ring
  have sum : d*(pointX (P+Q)+pointX (P-Q))=2*(x+u)*(x*u+A)+4*B := by
    dsimp only [d] at pNum mNum ⊢
    linear_combination pNum+mNum+2*eqP+2*eqQ
  have product : d*(pointX (P+Q)*pointX (P-Q))=(x*u-A)^2-4*B*(x+u) := by
    apply mul_left_cancel₀ d0
    calc
      _ = (d*pointX (P+Q))*(d*pointX (P-Q)) := by ring
      _ = (y^2+v^2-(x+u)*d)^2-4*y^2*v^2 := by rw [pNum,mNum]; ring
      _ = _ := by rw [eqP,eqQ]; dsimp only [d]; ring
  refine ⟨d,?_⟩
  simp only [homogeneous,if_neg p0,if_neg q0,if_neg plus,if_neg minus,fieldKummer,fieldSymmetric,
    scaleTriple,mul_one,one_mul,one_pow,Prod.mk.injEq]
  exact ⟨rfl,sum.symm,product.symm⟩

private theorem literal (two : (2:L)≠0) (P Q : Points L a b) :
    ∃ h : L,fieldKummer A B (homogeneous P) (homogeneous Q)=
      scaleTriple h (fieldSymmetric (homogeneous (P+Q)) (homogeneous (P-Q))) := by
  by_cases p0 : P=0
  · subst P
    refine ⟨1,?_⟩
    rw [zero_add,zero_sub,homogeneous_neg]
    rw [homogeneous_zero]
    by_cases h : Q = 0 <;>
      simp [homogeneous, h, fieldKummer, fieldSymmetric, scaleTriple] <;>
      (repeat' constructor) <;> ring
  by_cases q0 : Q=0
  · subst Q
    refine ⟨1,?_⟩
    rw [add_zero, sub_zero, homogeneous_zero]
    by_cases h : P = 0 <;>
      simp [homogeneous, h, fieldKummer, fieldSymmetric, scaleTriple] <;>
      (repeat' constructor) <;> ring
  by_cases eq : pointX P=pointX Q
  · rcases eq_or_neg p0 q0 eq with h|h
    · subst Q
      simpa only [sub_self] using diagonal P p0 two
    have replace : Q= -P := by rw [h,neg_neg]
    subst Q
    rw [homogeneous_neg,add_neg_cancel,sub_neg_eq_add,symmetric_comm]
    exact diagonal P p0 two
  exact secants P Q p0 q0 eq

end FieldPoints

section LiftedPoints
variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] [IsAlgClosed K] {a b : ZMod p}
variable (j : K[X]→+*L)

/-- A reduced polynomial pair represents the abscissa of an actual
point. The point at infinity uses zero denominator. -/
def Represents (P : Points L a b) (R : Abscissa K) : Prop :=
  if P=0 then j R.den=0 else j R.den≠0 ∧ j R.num=pointX P*j R.den

private theorem represented_pair {P : Points L a b} {R : Abscissa K} (rep : Represents j P R) :
    ∃ r : L,(j R.num,j R.den)=scalePair r (homogeneous P) := by
  by_cases zero : P=0
  · rw [Represents,if_pos zero] at rep
    refine ⟨j R.num,?_⟩
    simp only [homogeneous,if_pos zero,scalePair,mul_one,mul_zero,rep]
  · rw [Represents,if_neg zero] at rep
    refine ⟨j R.den,?_⟩
    simp only [homogeneous,if_neg zero,scalePair,mul_one,rep.2,mul_comm (pointX P)]

private def mapped (T : Triple K) : L×L×L := (j T.den,j T.sum,j T.prod)

private theorem mapped_kummer (coeff : ∀ c : ZMod p,j (C (coefficient c K))=coefficient c L)
    (P Q : Abscissa K) : mapped j (Kummer (coefficient a K) (coefficient b K) P Q)=
      fieldKummer (coefficient a L) (coefficient b L) (j P.num,j P.den) (j Q.num,j Q.den) := by
  have scalar4 : j (C 4)=4 := by rw [map_ofNat,map_ofNat]
  have scalar2 : j (C 2)=2 := by rw [map_ofNat,map_ofNat]
  simp only [mapped,Kummer,fieldKummer,map_sub,map_add,map_mul,map_pow,scalar2,scalar4,coeff]

private theorem mapped_symmetric (P Q : Abscissa K) : mapped j (symPoly P Q)=
      fieldSymmetric (j P.num,j P.den) (j Q.num,j Q.den) := by
  simp only [mapped,BitEllipticKummerDegree.Symmetric,fieldSymmetric,map_add,map_mul]

private theorem cross_of_scales {T S : Triple K} (inj : Function.Injective j) (v : L×L×L)
    {c d : L} (t : mapped j T=scaleTriple c v) (s : mapped j S=scaleTriple d v) : Cross T S := by
  have td := congrArg Prod.fst t
  have ts := congrArg (fun V : L×L×L=>V.2.1) t
  have tp := congrArg (fun V : L×L×L=>V.2.2) t
  have sd := congrArg Prod.fst s
  have ss := congrArg (fun V : L×L×L=>V.2.1) s
  have sp := congrArg (fun V : L×L×L=>V.2.2) s
  simp only [mapped,scaleTriple] at td ts tp sd ss sp
  constructor
  · apply inj
    rw [map_mul,map_mul,td,ts,sd,ss]
    ring
  · apply inj
    rw [map_mul,map_mul,td,tp,sd,sp]
    ring
  · apply inj
    rw [map_mul,map_mul,ts,tp,ss,sp]
    ring

/-- Native group addition and subtraction satisfy the exact abscissa
degree parallelogram over any injecting polynomial coordinate. All
four inputs are the represented abscissas of the actual points. -/
theorem parallelogram (inj : Function.Injective j)
    (coeff : ∀ c : ZMod p,j (C (coefficient c K))=coefficient c L)
    (twoK : (2:K)≠0) (twoL : (2:L)≠0)
    (smooth : ∀ z : K,z^3+coefficient a K*z+coefficient b K=0 → 3*z^2+coefficient a K≠0)
    {P Q : Points L a b} {R S U V : Abscissa K}
    (hr : Represents j P R) (hs : Represents j Q S)
    (hu : Represents j (P+Q) U) (hv : Represents j (P-Q) V) :
    height U+height V=2*(height R+height S) := by
  let T := Kummer (coefficient a K) (coefficient b K) R S
  let W := symPoly U V
  let normalized := fieldSymmetric (homogeneous (P+Q)) (homogeneous (P-Q))
  obtain ⟨r,er⟩ := represented_pair j hr
  obtain ⟨s,es⟩ := represented_pair j hs
  obtain ⟨u,eu⟩ := represented_pair j hu
  obtain ⟨v,ev⟩ := represented_pair j hv
  obtain ⟨c,actual⟩ := literal twoL P Q
  have tm : mapped j T=scaleTriple ((r*s)^2*c) normalized := by
    change mapped j (Kummer (coefficient a K) (coefficient b K) R S)=_
    rw [mapped_kummer j coeff,er,es,scale_kummer,actual,scale_scale]
  have wm : mapped j W=scaleTriple (u*v) normalized := by
    change mapped j (symPoly U V)=_
    rw [mapped_symmetric,eu,ev,scale_symmetric]
  have deg := same_height (kummer_primitive _ _ twoK smooth R S) (symmetric_primitive U V)
    (cross_of_scales j inj normalized tm wm)
  rw [kummer_height _ _ twoK smooth,symmetric_height] at deg
  exact deg.symm

end LiftedPoints
end BitEllipticKummerSecant

set_option linter.hashCommand false in
#print axioms BitEllipticKummerSecant.parallelogram
