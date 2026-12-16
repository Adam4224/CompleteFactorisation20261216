module

public import EllipticVeluResidualDegree
public import EllipticVeluCosetNorm
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. The literal Vélu abscissa and ordinate satisfy the stated
quotient equation. The cleared difference has negative degree at
infinity, and its conjugate factors at kernel translates forbid a
genuine finite pole. -/
noncomputable section
namespace EllipticVeluCurveEquation
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticVeluOnto EllipticVeluPolynomial
open EllipticVeluResidualDegree EllipticPoleSurjectivity
open EllipticVeluSmoothCriterion (wronskian cubicNumerator)
open WeierstrassCurve.Affine Finset Polynomial
open FastEllipticModelFibres (modelEquation)
open EllipticFrobeniusGroup (smooth_ext)
open private equation_of_point from EllipticVeluOrdinate
open scoped Classical Polynomial BigOperators WeierstrassCurve.Affine
set_option maxHeartbeats 12500000
set_option maxRecDepth 20000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFintype : Fintype G := Fintype.ofFinite G

def α : K := ∑ u∈abscissas G,simpleCoefficient G u
def β : K := ∑ u∈abscissas G,(u*simpleCoefficient G u+doubleCoefficient G u)

def H : K[X] := ∑ u∈abscissas G,(numerator G u)*denominator ((abscissas G).erase u) (order G)

private theorem num_shape : num G=X*den G+H G := by simp only [num,cleared,map_zero,sub_zero,den,H]

private theorem fiber_sum (f : G→K) :
    (∑ q : G,f q)=f 0+∑ u∈abscissas G,∑ q∈fiber G u,f q := by
  rw [←Finset.sum_erase_add Finset.univ f (Finset.mem_univ 0),add_comm]
  congr 1
  exact (Finset.sum_fiberwise_of_maps_to (t:=abscissas G) (g:=memberX G)
    (s:=nonzeroMembers G) (fun _ hq=>Finset.mem_image_of_mem _ hq) f).symm

private theorem point_t (P : Points K a b) (p0 : P≠0) :
    tWeight (coefficient a K) (coordinates P)=3*(pointX P)^2+coefficient a K := by
  cases P with
  | zero => exact (p0 rfl).elim
  | some => rfl

private theorem point_w (P : Points K a b) (p0 : P≠0) :
    wWeight (coefficient a K) (coefficient b K) (coordinates P)=
      pointX P*(3*(pointX P)^2+coefficient a K)+2*(pointY P)^2 := by
  cases P with
  | zero => exact (p0 rfl).elim
  | @some x y good =>
    have e := equation_of_point p0
    change y^2=x^3+coefficient a K*x+coefficient b K at e
    change 5*x^3+3*coefficient a K*x+2*coefficient b K =
      x*(3*x^2+coefficient a K)+2*y^2
    rw [e]
    ring

private theorem coefficients_A : (coefficients G).1=coefficient a K-5*α G := by
  have sum : (∑ q : G,tWeight (coefficient a K) (coordinates q.val))=α G := by
    rw [fiber_sum G,α]
    change 0+_=_
    rw [zero_add]
    apply Finset.sum_congr rfl
    intro u _
    unfold simpleCoefficient
    apply Finset.sum_congr rfl
    intro q hq
    exact point_t q.val (member_point_nonzero G (Finset.mem_filter.mp hq).1)
  change coefficient a K-5*(∑ q : G,tWeight (coefficient a K) (coordinates q.val))=_
  rw [sum]

private theorem coefficients_B : (coefficients G).2=coefficient b K-7*β G := by
  have sum : (∑ q : G,wWeight (coefficient a K) (coefficient b K) (coordinates q.val))=β G := by
    rw [fiber_sum G,β]
    change 0+_=_
    rw [zero_add]
    apply Finset.sum_congr rfl
    intro u _
    simp only [simpleCoefficient,doubleCoefficient,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [←(Finset.mem_filter.mp hq).2]
    exact point_w q.val (member_point_nonzero G (Finset.mem_filter.mp hq).1)
  change coefficient b K-7*(∑ q : G,wWeight (coefficient a K) (coefficient b K) (coordinates q.val))=_
  rw [sum]

private theorem degree_sum {F : K→K[X]} (positive : 0<(den G).natDegree)
    (small : ∀ u∈abscissas G,(F u).natDegree<order G u) :
    (∑ u∈abscissas G,F u*denominator ((abscissas G).erase u) (order G)).natDegree<
      (den G).natDegree := by
  have upper : (∑ u∈abscissas G,F u*denominator ((abscissas G).erase u) (order G)).natDegree≤
      (den G).natDegree-1 := by
    apply natDegree_sum_le_of_forall_le
    intro u hu
    have one : (poleFactor (order G) u).Monic := (monic_X_sub_C u).pow _
    have rest : (denominator ((abscissas G).erase u) (order G)).Monic := denominator_monic _ _
    have degree : (den G).natDegree=order G u+(denominator ((abscissas G).erase u) (order G)).natDegree := by
      rw [den,split_denominator _ _ hu,natDegree_mul one.ne_zero rest.ne_zero,poleFactor,
        (monic_X_sub_C u).natDegree_pow,natDegree_X_sub_C,mul_one]
    have bound := natDegree_mul_le (p:=F u) (q:=denominator ((abscissas G).erase u) (order G))
    have exactOrder := small u hu
    omega
  omega

private def errorTerm (u : K) : K[X] :=
  X^2*numerator G u-(C (simpleCoefficient G u)*X+
    C (u*simpleCoefficient G u+doubleCoefficient G u))*poleFactor (order G) u

private theorem error_degree (u : K) : (errorTerm G u).natDegree<order G u := by
  by_cases h : doubleCoefficient G u=0
  · have e : errorTerm G u=C ((simpleCoefficient G u)*u^2) := by
      simp only [errorTerm,numerator,poleFactor,order,h,if_pos,pow_one,add_zero,map_mul,map_pow]
      ring
    rw [e,natDegree_C,order,if_pos h]
    decide
  · have e : errorTerm G u=C (simpleCoefficient G u*u^2)*(X-C u)+
          C (doubleCoefficient G u)*(C (2*u)*X-C (u^2)) := by
      simp only [errorTerm,numerator,poleFactor,order,if_neg h,map_mul,map_pow,map_add,map_ofNat]
      ring
    rw [e,order,if_neg h]
    apply (natDegree_add_le _ _).trans_lt
    apply max_lt
    · exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_sub_C]; decide)
    · apply (natDegree_C_mul_le _ _).trans_lt
      apply (natDegree_sub_le _ _).trans_lt
      rw [natDegree_C,max_eq_left (Nat.zero_le _)]
      exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; decide)

private theorem tail_shape :
    tail (den G) (H G) (α G) (β G)=
      ∑ u∈abscissas G,errorTerm G u*denominator ((abscissas G).erase u) (order G) := by
  unfold tail α β H
  simp only [map_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [show den G=poleFactor (order G) u*denominator ((abscissas G).erase u) (order G) from
    split_denominator _ _ hu]
  unfold errorTerm
  ring

def residualPoly : K[X] :=
  EllipticVeluResidualDegree.residual (coefficient a K) (coefficient b K) (α G) (β G) (den G) (H G)

private theorem residual_shape :
    residualPoly G=shortCubic (coefficient a K) (coefficient b K)*(wronskian (num G) (den G))^2-
      den G*cubicNumerator (coefficients G).1 (coefficients G).2 (num G) (den G) := by
  simp only [residualPoly,EllipticVeluResidualDegree.residual,num_shape,coefficients_A,coefficients_B]

private theorem proper_residual (positive : 0<(den G).natDegree) :
    (residualPoly G).natDegree<((den G)^4).natDegree := by
  rw [residualPoly,natDegree_pow]
  apply EllipticVeluResidualDegree.proper
  · exact degree_sum G positive (fun u _=>exponent_bound G u)
  · rw [tail_shape]
    exact degree_sum G positive (fun u _=>error_degree G u)

private def residualValue (r : RawPoint K) : K :=
  yCoord r^2-xCoord r^3-(coefficients G).1*xCoord r-(coefficients G).2

private theorem eval_residual (two : (2:K)≠0) {P : Points K a b} (outside : P∉G) :
    (residualPoly G).eval (pointX P)=((den G)^4).eval (pointX P)*residualValue G (raw G P) := by
  have hP : P≠0 := fun e=>outside (e.symm ▸ G.zero_mem)
  have off := off_kernel_abscissas G outside
  let x := pointX P
  let y := pointY P
  let D := (den G).eval x
  let N := (num G).eval x
  let W := (wronskian (num G) (den G)).eval x
  let A := (coefficients G).1
  let B := (coefficients G).2
  let S := x^3+coefficient a K*x+coefficient b K
  have nz : D≠0 := eval_denominator_ne (abscissas G) (order G) off
  have eq : y^2=S := equation_of_point hP
  rw [residual_shape,residualValue,raw_x G hP off two,raw_y G hP off two]
  simp only [shortCubic,cubicNumerator,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  change S*W^2-D*(N^3+A*N*D^2+B*D^3)=D^4*((y*(W/D^2))^2-(N/D)^3-A*(N/D)-B)
  rw [mul_pow,eq]
  field_simp [nz]
  ring

private theorem outside_translate {P : Points K a b} (outside : P∉G) (q : G) :
    P+q.val∉G := fun h=>outside (by simpa only [add_sub_cancel_right] using G.sub_mem h q.property)

private theorem cross_coset (two : (2:K)≠0) {P : Points K a b} (outside : P∉G) (q : G) :
    (residualPoly G).eval (pointX P)*((den G)^4).eval (pointX (P+q.val))=
      ((den G)^4).eval (pointX P)*(residualPoly G).eval (pointX (P+q.val)) := by
  rw [eval_residual G two outside,eval_residual G two (outside_translate G outside q),rawCoset G P q]
  ring

private theorem secant_shape {P Q : Points K a b} (hp : P≠0) (hq : Q≠0) (away : pointX P≠pointX Q) :
    pointX (P+Q)=EllipticVeluCosetNorm.secantX (pointX Q) (pointY Q) (3*(pointX Q)^2+coefficient a K)
      (pointX P) (pointY P) := by
  have result := x_add_term hp hq away
  let x := pointX P
  let u := pointX Q
  let y := pointY P
  let v := pointY Q
  let T := 3*u^2+coefficient a K
  change pointX (P+Q)=EllipticVeluCosetNorm.secantX u v T x y
  calc
    _ = u+(T/(x-u)+(2*v^2-2*y*v)/(x-u)^2) := by
      change pointX (P+Q)-u=T/(x-u)+(2*v^2-2*y*v)/(x-u)^2 at result
      linear_combination result
    _ = _ := by
      unfold EllipticVeluCosetNorm.secantX
      field_simp [sub_ne_zero.mpr away]
      ring

private theorem reduce {P0 Q0 : K[X]} (p0 : P0≠0) (q0 : Q0≠0) (proper : P0.natDegree<Q0.natDegree) :
    ∃ g P Q : K[X],P0=g*P ∧ Q0=g*Q ∧ P≠0 ∧ Q≠0 ∧ IsCoprime P Q ∧ P.natDegree<Q.natDegree := by
  classical
  letI : GCDMonoid K[X] := EuclideanDomain.gcdMonoid _
  let g := GCDMonoid.gcd P0 Q0
  let P := P0/g
  let Q := Q0/g
  have g0 : g≠0 := gcd_ne_zero_of_right q0
  have pEq : P0=g*P := (EuclideanDomain.mul_div_cancel' g0 (GCDMonoid.gcd_dvd_left P0 Q0)).symm
  have qEq : Q0=g*Q := (EuclideanDomain.mul_div_cancel' g0 (GCDMonoid.gcd_dvd_right P0 Q0)).symm
  have hp : P≠0 := fun e=>p0 (by rw [pEq,e,mul_zero])
  have hq : Q≠0 := fun e=>q0 (by rw [qEq,e,mul_zero])
  refine ⟨g,P,Q,pEq,qEq,hp,hq,isCoprime_div_gcd_div_gcd q0,?_⟩
  rw [pEq,qEq,natDegree_mul g0 hp,natDegree_mul g0 hq] at proper
  omega

private theorem empty_residual (empty : abscissas G=∅) : residualPoly G=0 := by
  have denOne : den G=1 := by simp [den,denominator,empty]
  simp only [residualPoly,EllipticVeluResidualDegree.residual,H,α,β,empty,Finset.sum_empty,denOne,mul_zero,sub_zero,
    mul_one,add_zero,one_mul,one_pow,wronskian,derivative_X,derivative_one,cubicNumerator,shortCubic]
  ring

private theorem cubic_degree (A B : K) : (shortCubic A B).natDegree=3 := by
  have first : ((X:K[X])^3).natDegree=3 := by rw [natDegree_pow,natDegree_X,mul_one]
  have second : (C A*X : K[X]).natDegree<3 :=
    (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; decide)
  have third : (C B : K[X]).natDegree<3 := by rw [natDegree_C]; decide
  unfold shortCubic
  have mix : ((X:K[X])^3+C A*X).natDegree=3 :=
    (natDegree_add_eq_left_of_natDegree_lt (first.symm ▸ second)).trans first
  exact (natDegree_add_eq_left_of_natDegree_lt (mix.symm ▸ third)).trans mix

theorem equation [IsAlgClosed K] (source : (model a b).Δ≠0) (two : (2:K)≠0) : CurveEquation G := by
  have monic : (den G).Monic := denominator_monic _ _
  unfold CurveEquation
  apply sub_eq_zero.mp
  rw [←residual_shape]
  by_cases empty : abscissas G=∅
  · exact empty_residual G empty
  have count : 0<(nonzeroMembers G).card := by
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨q,hq,_⟩ := Finset.mem_image.mp hu
    exact Finset.card_pos.mpr ⟨q,hq⟩
  have positive : 0<(den G).natDegree := by rwa [den_degree G two]
  by_contra nonzero
  obtain ⟨g,P,Q,pEq,qEq,p0,q0,cop,proper⟩ := reduce nonzero (pow_ne_zero 4 monic.ne_zero) (proper_residual G positive)
  have Qdeg : Q.degree≠0 := by
    rw [degree_eq_natDegree q0]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr ((Nat.zero_le _).trans_lt proper))
  obtain ⟨u,root⟩ := IsAlgClosed.exists_root Q Qdeg
  change Q.eval u=0 at root
  have nonroot : P.eval u≠0 := by
    intro z
    obtain ⟨f,h,e⟩ := cop
    have ev := congrArg (Polynomial.eval u) e
    simp only [eval_add,eval_mul,eval_one,z,root,mul_zero,add_zero,zero_ne_one] at ev
  have uin : u∈abscissas G := by
    by_contra absent
    have z := congrArg (Polynomial.eval u) qEq
    simp only [eval_mul,eval_pow,root,mul_zero] at z
    exact (pow_ne_zero 4 (eval_denominator_ne (abscissas G) (order G) absent)) z
  obtain ⟨q,hq⟩ := fiber_nonempty G uin
  have q0' := member_point_nonzero G (Finset.mem_filter.mp hq).1
  have qx : pointX q.val=u := (Finset.mem_filter.mp hq).2
  let v := pointY q.val
  let t := 3*u^2+coefficient a K
  let S := shortCubic (coefficient a K) (coefficient b K)
  have simple : v=0 → t≠0 := by
    intro e
    have nz := derivative_not_zero q0' e
    rwa [qx] at nz
  apply EllipticVeluCosetNorm.no_pole (S:=S) (cubic_degree _ _) two simple p0 q0 proper nonroot root
  refine ⟨abscissas G,?_⟩
  intro x off
  obtain ⟨y,ey⟩ := IsAlgClosed.exists_pow_nat_eq (S.eval x) (by decide : 0<2)
  have eq : (baseChanged K a b).toAffine.Equation x y := by
    rw [baseChangedModel, equation_iff]
    simpa only [S, shortCubic, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add, coefficient] using ey
  let R : Points K a b := Point.some x y (((baseChanged K a b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (smooth_ext K a b source)).mp eq)
  have rx : pointX R=x := rfl
  have ry : pointY R=y := rfl
  have nr : R≠0 := by
    change Point.some x y _≠Point.zero
    intro h
    cases h
  have outer : R∉G := not_kernel G nr off
  have diff : pointX R≠pointX q.val := fun e=>off ((rx.symm.trans (e.trans qx)).symm ▸ uin)
  have plus : pointX (R+q.val)=EllipticVeluCosetNorm.secantX u v t x y := by
    rw [secant_shape nr q0' diff,qx,rx,ry]
  have minus : pointX (R+(-q).val)=EllipticVeluCosetNorm.secantX u v t x (-y) := by
    change pointX (R+-q.val)=_
    have neg : -q.val≠0 := neg_ne_zero.mpr q0'
    have diff' : pointX R≠pointX (-q.val) := by rwa [x_neg]
    rw [secant_shape nr neg diff',x_neg,y_neg,qx,rx,ry]
    simp only [EllipticVeluCosetNorm.secantX,neg_sq,neg_mul,mul_neg] <;> rfl
  have cross (j : G) : P.eval x*Q.eval (pointX (R+j.val))=Q.eval x*P.eval (pointX (R+j.val)) := by
    let x' := pointX (R+j.val)
    have h := cross_coset G two outer j
    rw [rx,pEq,qEq] at h
    simp only [eval_mul] at h
    have gx (z : K) (away : z∉abscissas G) : g.eval z≠0 := by
      intro zero
      have zEq := congrArg (Polynomial.eval z) qEq
      simp only [eval_pow,eval_mul,zero,zero_mul] at zEq
      exact (pow_ne_zero 4 (eval_denominator_ne (abscissas G) (order G) away)) zEq
    apply mul_left_cancel₀ (mul_ne_zero (gx x off)
      (gx x' (off_kernel_abscissas G (outside_translate G outer j))))
    linear_combination h
  refine ⟨y,ey,?_⟩
  intro w branch
  rcases branch with rfl|rfl
  · exact plus ▸ cross q
  · exact minus ▸ cross (-q)

def pointMap [IsAlgClosed K] (stable : Stable G) (two : (2:K)≠0) (three : (3:K)≠0)
    (unit : (Nat.card G:K)≠0) (source : (model a b).Δ≠0) :=
  EllipticVeluPolynomial.pointMap G stable two three unit source (equation G source two)

def decode [IsAlgClosed K] (stable : Stable G) (two : (2:K)≠0) (three : (3:K)≠0)
    (unit : (Nat.card G:K)≠0) (source : (model a b).Δ≠0)
    (adds : ∀ P Q,pointMap G stable two three unit source (P+Q)=
      pointMap G stable two three unit source P+pointMap G stable two three unit source Q) :
    EllipticVeluQuotient.Decoded G stable :=
  EllipticVeluPolynomial.decode G stable two three unit source (equation G source two) adds

end EllipticVeluCurveEquation
set_option linter.hashCommand false in
#print axioms EllipticVeluCurveEquation.proper_residual
set_option linter.hashCommand false in
#print axioms EllipticVeluCurveEquation.equation
set_option linter.hashCommand false in
#print axioms EllipticVeluCurveEquation.decode
