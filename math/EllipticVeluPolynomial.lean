module

public import EllipticVeluOnto
public import EllipticVeluSmoothCriterion
public import EllipticVeluOrdinate
public import Mathlib.FieldTheory.Separable
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. The reduced rational abscissa has numerator of degree
equal to the order of the actual finite kernel and a coprime denominator.
Every kernel abscissa contributes its actual number of affine points. -/
noncomputable section
namespace EllipticVeluPolynomial
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticVeluOnto EllipticPoleSurjectivity
open WeierstrassCurve.Affine Finset Polynomial
open FastEllipticModelFibres (modelEquation)
open EllipticFrobeniusGroup (smooth_ext)
open private equation_of_point from EllipticVeluOrdinate
open scoped Classical BigOperators Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 9000000
set_option maxRecDepth 15000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFintype : Fintype G := Fintype.ofFinite G

def den : K[X] := denominator (abscissas G) (order G)
def num : K[X] := cleared (abscissas G) (order G) (numerator G) 0

private theorem neg_eq_self {P : Points K a b} (h : pointY P=0) : -P=P := by
  cases P with
  | zero => rfl
  | @some x y good =>
    change y=0 at h
    rw [Point.neg_some,Point.some.injEq,shortNeg,h,neg_zero]
    exact ⟨rfl,rfl⟩

private theorem fiber_pair {u : K} {q : G} (hq : q∈fiber G u) :
    fiber G u=({q,-q}:Finset G) := by
  have kn : q≠0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
  have neq : -q≠0 := neg_ne_zero.mpr kn
  have hn : -q∈fiber G u := by
    apply Finset.mem_filter.mpr
    refine ⟨nonzero_in_set G neq,?_⟩
    change pointX (-q.val)=u
    rw [x_neg]
    exact (Finset.mem_filter.mp hq).2
  ext r
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hr
    have hx := (Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp hq).2.symm
    have h := eq_or_neg (member_point_nonzero G (Finset.mem_filter.mp hr).1)
      (member_point_nonzero G (Finset.mem_filter.mp hq).1) hx
    exact h.imp (fun e=>Subtype.ext e) (fun e=>Subtype.ext e)
  · rintro (rfl|rfl)
    · exact hq
    · exact hn

theorem order_eq_card (two : (2:K)≠0) {u : K} (hu : u∈abscissas G) :
    order G u=(fiber G u).card := by
  obtain ⟨q,hq⟩ := fiber_nonempty G hu
  by_cases zero : memberY G q=0
  · have negate : -q=q := Subtype.ext (neg_eq_self zero)
    have dbl : doubleCoefficient G u=0 := by rw [constant_double G hq,zero]; simp
    rw [order,if_pos dbl,fiber_pair G hq,negate]
    simp
  · have distinct : q≠ -q := by
      intro qe
      have y := congrArg (memberY G) qe
      change pointY q.val=pointY (-q.val) at y
      rw [y_neg] at y
      have z : (2:K)*(pointY q.val)=0 := by linear_combination y
      exact zero ((mul_eq_zero.mp z).resolve_left two)
    have card : (fiber G u).card=2 := by rw [fiber_pair G hq]; simp [distinct]
    have dbl : doubleCoefficient G u≠0 := by
      rw [constant_double G hq,card,Nat.cast_ofNat]
      exact mul_ne_zero two (mul_ne_zero two (pow_ne_zero _ zero))
    rw [order,if_neg dbl,card]

theorem den_degree (two : (2:K)≠0) : (den G).natDegree=(nonzeroMembers G).card := by
  unfold den denominator
  rw [Polynomial.natDegree_prod_of_monic (abscissas G) (poleFactor (order G))
    (fun u _=>(monic_X_sub_C u).pow (order G u))]
  rw [Finset.card_eq_sum_card_image (memberX G) (nonzeroMembers G)]
  apply Finset.sum_congr rfl
  intro u hu
  change (poleFactor (order G) u).natDegree=(fiber G u).card
  rw [poleFactor,(monic_X_sub_C u).natDegree_pow,natDegree_X_sub_C,mul_one]
  exact order_eq_card G two hu

theorem degree (two : (2:K)≠0) : (num G).natDegree=Nat.card G := by
  rw [num,cleared_degree _ _ _ (fun u _=>exponent_bound G u)]
  change (den G).natDegree+1=Nat.card G
  rw [den_degree G two,nonzeroMembers,Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ,Nat.card_eq_fintype_card]
  letI : Nonempty G := ⟨0⟩
  have h : 0<Fintype.card G := Fintype.card_pos
  omega

theorem dominant : (den G).natDegree<(num G).natDegree := by
  rw [num,cleared_degree _ _ _ (fun u _=>exponent_bound G u)]
  exact Nat.lt_succ_self _

theorem eval_num {x : K} (hx : x∉abscissas G) :
    (num G).eval x=(den G).eval x*
      (x+∑ u∈abscissas G,(numerator G u).eval x/(x-u)^(order G u)) := by
  simpa only [num,den,sub_zero] using
    cleared_eval (abscissas G) (order G) (numerator G) 0 hx

theorem raw_x {P : Points K a b} (hp : P≠0) (off : pointX P∉abscissas G) (two : (2:K)≠0) :
    xCoord (raw G P)=(num G).eval (pointX P)/(den G).eval (pointX P) := by
  rw [raw_abscissa G hp off two,eval_num G off,mul_div_cancel_left₀]
  exact eval_denominator_ne (abscissas G) (order G) off

open EllipticVeluSmoothCriterion (wronskian)

private theorem scale_wronskian (N D E : K[X]) :
    wronskian (N*E) (D*E)=E^2*wronskian N D := by
  simp only [wronskian,derivative_mul]
  ring

private theorem numerator_wronskian :
    wronskian (num G) (den G)=(den G)^2+
      ∑ u∈abscissas G,wronskian ((numerator G u)*denominator ((abscissas G).erase u) (order G)) (den G) := by
  let D := den G
  let F (u : K) := (numerator G u)*denominator ((abscissas G).erase u) (order G)
  have shape : num G=X*D+∑ u∈abscissas G,F u := by simp only [num,cleared,den,D,F,map_zero,sub_zero]
  rw [shape]
  change wronskian (X*D+∑ u∈abscissas G,F u) D=D^2+∑ u∈abscissas G,wronskian (F u) D
  simp only [wronskian,map_add,map_sum,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  have first : derivative (X*D)*D-X*D*derivative D=D^2 := by
    simp only [derivative_mul,derivative_X,one_mul]
    ring
  rw [←first]
  ring

private theorem fraction_wronskian {x u : K} (off : x∉abscissas G) (hu : u∈abscissas G) :
    (wronskian ((numerator G u)*denominator ((abscissas G).erase u) (order G)) (den G)).eval x/
      ((den G).eval x)^2 =
        (wronskian (numerator G u) (poleFactor (order G) u)).eval x/
          ((poleFactor (order G) u).eval x)^2 := by
  have hs : den G=poleFactor (order G) u*denominator ((abscissas G).erase u) (order G) :=
    split_denominator (abscissas G) (order G) hu
  rw [hs,scale_wronskian,eval_mul,eval_pow,eval_mul,mul_pow]
  have away : x∉(abscissas G).erase u := fun h=>off (Finset.mem_of_mem_erase h)
  have nz := pow_ne_zero 2 (eval_denominator_ne ((abscissas G).erase u) (order G) away)
  rw [mul_comm (((denominator ((abscissas G).erase u) (order G)).eval x)^2),
    mul_div_mul_right _ _ nz]

private theorem local_derivative (x u : K) (different : x≠u) :
    (wronskian (numerator G u) (poleFactor (order G) u)).eval x/
      ((poleFactor (order G) u).eval x)^2 =
      -(simpleCoefficient G u/(x-u)^2)-2*doubleCoefficient G u/(x-u)^3 := by
  unfold wronskian
  by_cases h : doubleCoefficient G u=0
  · simp only [numerator,order,h,if_pos,poleFactor,pow_one,map_sub,derivative_X,derivative_C,
      sub_zero,zero_mul,mul_one,zero_sub,eval_neg,eval_C,eval_sub,eval_X,mul_zero,zero_div,neg_div]
  · simp only [numerator,order,if_neg h,poleFactor,map_add,map_sub,derivative_mul,derivative_pow,
      derivative_X,derivative_C,zero_mul,one_mul,mul_one,zero_add,add_zero,sub_zero,
      eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_natCast]
    field_simp [sub_ne_zero.mpr different]
    ring

private theorem sum_local_derivative (x u : K) :
    -(simpleCoefficient G u/(x-u)^2)-2*doubleCoefficient G u/(x-u)^3 =
      ∑ q∈fiber G u,EllipticVeluOrdinate.term x q.val := by
  simp only [simpleCoefficient,doubleCoefficient,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,
    ←Finset.sum_neg_distrib,←Finset.sum_sub_distrib,EllipticVeluOrdinate.term]
  apply Finset.sum_congr rfl
  intro q hq
  have hx := (Finset.mem_filter.mp hq).2
  change memberX G q=u at hx
  change -((3*(memberX G q)^2+coefficient a K)*((x-u)^2)⁻¹)-
    (2*(2*(memberY G q)^2)*((x-u)^3)⁻¹) =
    -((3*(memberX G q)^2+coefficient a K)*((x-memberX G q)^2)⁻¹)-
      4*(memberY G q)^2*((x-memberX G q)^3)⁻¹
  rw [hx]
  ring

theorem raw_y {P : Points K a b} (hp : P≠0) (off : pointX P∉abscissas G) (two : (2:K)≠0) :
    yCoord (raw G P)=pointY P*
      ((wronskian (num G) (den G)).eval (pointX P)/((den G).eval (pointX P))^2) := by
  rw [EllipticVeluOrdinate.translate_y G hp off two]
  congr 1
  let x := pointX P
  let D := den G
  let F (u : K) := (numerator G u)*denominator ((abscissas G).erase u) (order G)
  have nz : D.eval x≠0 := eval_denominator_ne (abscissas G) (order G) off
  change 1+∑ q∈nonzeroMembers G,EllipticVeluOrdinate.term x q.val = (wronskian (num G) D).eval x/(D.eval x)^2
  rw [show wronskian (num G) D=D^2+∑ u∈abscissas G,wronskian (F u) D from numerator_wronskian G,
    eval_add,eval_pow,eval_finsetSum,add_div,Finset.sum_div,div_self (pow_ne_zero 2 nz)]
  congr 1
  rw [←Finset.sum_fiberwise_of_maps_to (s:=nonzeroMembers G) (t:=abscissas G) (g:=memberX G)
    (fun _ hq=>Finset.mem_image_of_mem _ hq) (fun q=>EllipticVeluOrdinate.term x q.val)]
  apply Finset.sum_congr rfl
  intro u hu
  have offX : x∉abscissas G := off
  have different : x≠u := fun h=>offX (h.symm ▸ hu)
  rw [fraction_wronskian G off hu,local_derivative G x u different,sum_local_derivative G x u]
  rfl

theorem coprime [IsAlgClosed K] (two : (2:K)≠0) : IsCoprime (num G) (den G) := by
  have monic : (den G).Monic := denominator_monic _ _
  apply EuclideanDomain.isCoprime_of_dvd (fun h=>monic.ne_zero h.2)
  intro g nonunit _ ndiv ddiv
  have gd : g.degree≠0 := fun e=>nonunit (isUnit_iff_degree_eq_zero.mpr e)
  obtain ⟨x,root⟩ := IsAlgClosed.exists_root g gd
  change g.eval x=0 at root
  have zeroN : (num G).eval x=0 := by
    obtain ⟨j,e⟩ := ndiv
    rw [e,eval_mul,root,zero_mul]
  have zeroD : (den G).eval x=0 := by
    obtain ⟨j,e⟩ := ddiv
    rw [e,eval_mul,root,zero_mul]
  have hx : x∈abscissas G := by
    by_contra absent
    exact eval_denominator_ne (abscissas G) (order G) absent zeroD
  rw [num,cleared_at _ _ _ (fun u _=>order_positive G u) _ hx] at zeroN
  exact (mul_ne_zero (numerator_nonzero G two hx)
    (eval_denominator_ne ((abscissas G).erase x) (order G) (Finset.notMem_erase _ _))) zeroN

theorem no_repeated_target [IsAlgClosed K] (two : (2:K)≠0) (unit : (Nat.card G:K)≠0)
    {S : K[X]} {A B r : K} (smoothSource : Squarefree S)
    (curve : S*(EllipticVeluSmoothCriterion.wronskian (num G) (den G))^2 =
      den G*EllipticVeluSmoothCriterion.cubicNumerator A B (num G) (den G))
    (root : r^3+A*r+B=0) (critical : 3*r^2+A=0) : False := by
  apply EllipticVeluSmoothCriterion.no_repeated_root smoothSource (coprime G two) (dominant G) _ curve root critical
  rwa [degree G two]

def shortCubic (A B : K) : K[X] := X^3+C A*X+C B

def CurveEquation : Prop :=
  shortCubic (coefficient a K) (coefficient b K)*
    (wronskian (num G) (den G))^2 =
    den G*EllipticVeluSmoothCriterion.cubicNumerator (coefficients G).1 (coefficients G).2 (num G) (den G)

private theorem model_delta (A B : K) : (model A B).Δ= -16*(4*A^3+27*B^2) := by
  simp only [model,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

private theorem source_simple {A B x : K} (smooth : (model A B).Δ≠0)
    (root : x^3+A*x+B=0) (crit : 3*x^2+A=0) : False := by
  have ae : A= -(3*x^2) := by linear_combination crit
  have be : B=2*x^3 := by linear_combination root-x*crit
  apply smooth
  rw [ae,be,model_delta]
  ring

theorem source_squarefree [IsAlgClosed K] {A B : K} (smooth : (model A B).Δ≠0) :
    Squarefree (shortCubic A B) := by
  have evals (x : K) : (shortCubic A B).eval x=x^3+A*x+B := by simp [shortCubic]
  have evald (x : K) : (derivative (shortCubic A B)).eval x=3*x^2+A := by
    simp only [shortCubic,map_add,derivative_X_pow,derivative_mul,derivative_C,derivative_X,
      zero_mul,mul_one,zero_add,add_zero,eval_add,eval_mul,eval_natCast,eval_pow,eval_X,eval_C]
    rfl
  apply Separable.squarefree
  rw [separable_def']
  change IsCoprime (shortCubic A B) (derivative (shortCubic A B))
  have noZeros (x : K) (hx : (shortCubic A B).eval x=0) (hy : (derivative (shortCubic A B)).eval x=0) :
      False := source_simple smooth ((evals x).symm.trans hx) ((evald x).symm.trans hy)
  apply EuclideanDomain.isCoprime_of_dvd
  · rintro ⟨h,j⟩
    exact noZeros 0 (by rw [h,eval_zero]) (by rw [j,eval_zero])
  · intro g nonunit _ poly deriv
    have dg : g.degree≠0 := fun e=>nonunit (isUnit_iff_degree_eq_zero.mpr e)
    obtain ⟨r,root⟩ := IsAlgClosed.exists_root g dg
    change g.eval r=0 at root
    apply noZeros r
    · obtain ⟨j,e⟩ := poly
      rw [e,eval_mul,root,zero_mul]
    · obtain ⟨j,e⟩ := deriv
      rw [e,eval_mul,root,zero_mul]

theorem smooth [IsAlgClosed K] (stable : Stable G) (two : (2:K)≠0) (three : (3:K)≠0)
    (unit : (Nat.card G:K)≠0) (source : (model a b).Δ≠0)
    (curve : CurveEquation G) :
    (model (EllipticVeluQuotient.groundValues G stable).1
      (EllipticVeluQuotient.groundValues G stable).2).Δ≠0 := by
  have sourceK : (model (coefficient a K) (coefficient b K)).Δ≠0 := by
    rw [←baseChangedModel]
    intro h
    change ((model a b).map (algebraMap (ZMod p) K)).Δ=0 at h
    rw [WeierstrassCurve.map_Δ] at h
    exact source ((algebraMap (ZMod p) K).injective (h.trans (map_zero _).symm))
  have discr : 4*(coefficients G).1^3+27*(coefficients G).2^2≠0 :=
    EllipticVeluSmoothCriterion.discriminant_ne_zero two three
      (fun _ root crit=>no_repeated_target G two unit (source_squarefree sourceK) curve root crit)
  have unit16 : (-16:K)≠0 := by
    simpa only [neg_ne_zero,show (16:K)=(2:K)^4 by norm_num] using pow_ne_zero 4 two
  intro singular
  have h := congrArg (algebraMap (ZMod p) K) singular
  rw [←WeierstrassCurve.map_Δ,map_zero] at h
  change (baseChanged K (EllipticVeluQuotient.groundValues G stable).1
    (EllipticVeluQuotient.groundValues G stable).2).Δ=0 at h
  rw [baseChangedModel,(EllipticVeluQuotient.groundValues_spec G stable).1,
    (EllipticVeluQuotient.groundValues_spec G stable).2,model_delta] at h
  exact (mul_ne_zero unit16 discr) h

theorem raw_on_curve (two : (2:K)≠0) (curve : CurveEquation G) {P : Points K a b} (outside : P∉G) :
    yCoord (raw G P)^2=xCoord (raw G P)^3+(coefficients G).1*xCoord (raw G P)+(coefficients G).2 := by
  have nonzero : P≠0 := fun h=>outside (h.symm ▸ G.zero_mem)
  have off : pointX P∉abscissas G := off_kernel_abscissas G outside
  let x := pointX P
  let y := pointY P
  let D := (den G).eval x
  let N := (num G).eval x
  let W := (wronskian (num G) (den G)).eval x
  let A := (coefficients G).1
  let B := (coefficients G).2
  let S := x^3+coefficient a K*x+coefficient b K
  have nz : D≠0 := eval_denominator_ne (abscissas G) (order G) off
  have source : y^2=S := equation_of_point nonzero
  have target : S*W^2=D*(N^3+A*N*D^2+B*D^3) := by
    unfold CurveEquation at curve
    have h := congrArg (Polynomial.eval x) curve
    simpa only [shortCubic,EllipticVeluSmoothCriterion.cubicNumerator,eval_mul,eval_pow,eval_add,eval_X,
      eval_C,D,N,W,A,B,S] using h
  rw [raw_x G nonzero off two,raw_y G nonzero off two]
  change (y*(W/D^2))^2=(N/D)^3+A*(N/D)+B
  calc
    _ = (S*W^2)/D^4 := by rw [mul_pow,source,div_pow,←mul_div_assoc,←pow_mul]
    _ = _ := by rw [target]; field_simp [nz] <;> ring

/-- The precise coordinate rule yields a pointed map as soon as its
cleared equation holds. Additivity is a separate point identity. -/
def pointMap [IsAlgClosed K] (stable : Stable G) (two : (2:K)≠0) (three : (3:K)≠0)
    (unit : (Nat.card G:K)≠0) (source : (model a b).Δ≠0) (curve : CurveEquation G) :
    Points K a b→Points K (EllipticVeluQuotient.groundValues G stable).1
      (EllipticVeluQuotient.groundValues G stable).2 := by
  intro P
  by_cases inKernel : P∈G
  · exact 0
  let x := xCoord (raw G P)
  let y := yCoord (raw G P)
  let M := EllipticVeluQuotient.groundValues G stable
  have eq : (baseChanged K M.1 M.2).toAffine.Equation x y := by
    rw [baseChangedModel, equation_iff]
    simp only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add]
    rw [(EllipticVeluQuotient.groundValues_spec G stable).1,
      (EllipticVeluQuotient.groundValues_spec G stable).2]
    exact raw_on_curve G two curve inKernel
  exact Point.some x y (((baseChanged K M.1 M.2).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (smooth_ext K M.1 M.2 (smooth G stable two three unit source curve))).mp eq)

theorem pointMap_coordinates [IsAlgClosed K] (stable : Stable G) (two : (2:K)≠0) (three : (3:K)≠0)
    (unit : (Nat.card G:K)≠0) (source : (model a b).Δ≠0) (curve : CurveEquation G) (P : Points K a b) :
    coordinates (pointMap G stable two three unit source curve P)=raw G P := by
  unfold pointMap
  split
  · rename_i h
    simp [raw,h,coordinates]
  · rename_i h
    change RawPoint.affine (xCoord (raw G P)) (yCoord (raw G P))=raw G P
    rw [raw,if_neg h] <;> rfl

def decode [IsAlgClosed K] (stable : Stable G) (two : (2:K)≠0) (three : (3:K)≠0)
    (unit : (Nat.card G:K)≠0) (source : (model a b).Δ≠0) (curve : CurveEquation G)
    (adds : ∀ P Q,pointMap G stable two three unit source curve (P+Q)=
      pointMap G stable two three unit source curve P+pointMap G stable two three unit source curve Q) :
    EllipticVeluQuotient.Decoded G stable := by
  let f : Points K a b→+Points K (EllipticVeluQuotient.groundValues G stable).1
      (EllipticVeluQuotient.groundValues G stable).2 :=
    { toFun := pointMap G stable two three unit source curve
      map_zero' := by simp [pointMap,G.zero_mem]
      map_add' := adds }
  refine EllipticVeluOnto.decode G stable source two (smooth G stable two three unit source curve) f ?_
  exact pointMap_coordinates G stable two three unit source curve

end EllipticVeluPolynomial
set_option linter.hashCommand false in
#print axioms EllipticVeluPolynomial.degree
set_option linter.hashCommand false in
#print axioms EllipticVeluPolynomial.raw_y
set_option linter.hashCommand false in
#print axioms EllipticVeluPolynomial.no_repeated_target
set_option linter.hashCommand false in
#print axioms EllipticVeluPolynomial.smooth
set_option linter.hashCommand false in
#print axioms EllipticVeluPolynomial.decode
