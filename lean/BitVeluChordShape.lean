module

public import BitVeluChordNoPole
public import BitVeluChordInfinity
public import Batteries.Tactic.OpenPrivate
import all EllipticShortFunctionField
import all EllipticVeluFunctionField

@[expose] public section

/-! Astra 6.2. The descended norm has a constant denominator and a
numerator that is linear in x plus a constant multiple of y. -/
noncomputable section
namespace BitVeluChordShape
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticVeluPolynomial EllipticVeluFunctionField
open EllipticFrobeniusDegree EllipticShortFunctionField
open EllipticCoordinateIsomorphism (cubic)
open BitVeluInfinityOrder BitVeluChordPullback BitVeluChordLocal BitVeluChordNoPole
open BitVeluChordInfinity BitVeluReducedPair
open EllipticVeluSmoothCriterion (wronskian)
open private pullback_poly y_shape from EllipticVeluFunctionField
open EllipticVeluFunctionField (polynomialSubstitution)
open private polyInjective from EllipticShortFunctionField
open BitVeluChordLocal (line)
open scoped Classical BigOperators Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 10000000
set_option maxRecDepth 19500

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFinite : Fintype G := Fintype.ofFinite G
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "A₁" => Prod.fst (coefficients G)
local notation "B₁" => Prod.snd (coefficients G)
local notation "T" => F₀ (a:=a) (b:=b) (K:=K)
local notation "Y₀" => yField (C₀ (a:=a) (b:=b) (K:=K))
local notation "ground" => algebraMap K T
local notation "order" => OrderLE A B

variable (source : (model a b).Δ≠0) (two : (2:K)≠0)

include two in
private theorem abscissa_degree : (rationalX G).intDegree=1 := by
  unfold RatFunc.intDegree
  rw [(rationalDegrees G two).1,(rationalDegrees G two).2]
  have eq : (num G).natDegree=(den G).natDegree+1 :=
    EllipticPoleSurjectivity.cleared_degree _ _ _ (fun u _=>EllipticVeluOnto.exponent_bound G u) _
  omega

private def evaluate (P : K[X]) : RatFunc K := RationalMapEmbedding.evalAt (rationalX G) P

include two in
private theorem evaluate_degree {P : K[X]} (nz : P≠0) :
    evaluate G P≠0 ∧ (evaluate G P).intDegree=P.natDegree := by
  have e := RationalMapEmbedding.evaluate (rationalX G) (rational_positive G two) P nz
  simpa only [evaluate,abscissa_degree G two,mul_one] using e

private theorem substitution_evaluate (P : K[X]) :
    polynomialSubstitution G two P=embed A B (evaluate G P) := by
  change embed A B (RationalMapEmbedding.substit (rationalX G) (rational_positive G two)
    (algebraMap K[X] (RatFunc K) P))=_
  rw [RationalMapEmbedding.poly]
  rfl

private theorem pulled_poly (P : K[X]) :
    pullback G source two (polyMap A₁ B₁ P)=embed A B (evaluate G P) := by
  rw [←embed_polynomial,pullback_poly]
  exact substitution_evaluate G two P

private def ordinateScale : RatFunc K :=
  algebraMap K[X] (RatFunc K) (wronskian (num G) (den G))/(algebraMap K[X] (RatFunc K) (den G))^2

private theorem ordinate_shape : pulledY G=Y₀*embed A B (ordinateScale G) := by
  unfold pulledY ordinateScale
  rw [map_div₀,map_pow,embed_polynomial,embed_polynomial]

include source two in
private theorem ordinate_degree : ordinateScale G≠0 ∧ (ordinateScale G).intDegree=0 := by
  have nz : cubic A₁ B₁≠0 := fun h=>by
    have e := cubic_degree A₁ B₁
    rw [h,natDegree_zero] at e
    omega
  have ev := evaluate_degree G two nz
  have equation := y_shape G source two
  rw [ordinate_shape,mul_pow,y_square_field,←map_pow,←map_mul,substitution_evaluate] at equation
  have rel := (embed A B).injective equation
  have sc : ordinateScale G≠0 := fun h=>ev.1 (by
    rw [←rel,h,zero_pow (by decide : 2≠0),mul_zero])
  have src : cubicFunc A B≠0 := RatFunc.algebraMap_ne_zero (fun e=>by
    have h := cubic_degree A B
    rw [e,natDegree_zero] at h
    omega)
  have d := congrArg RatFunc.intDegree rel
  rw [RatFunc.intDegree_mul src (pow_ne_zero _ sc),pow_two,RatFunc.intDegree_mul sc sc,
    RatFunc.intDegree_polynomial,cubic_degree,ev.2,cubic_degree] at d
  exact ⟨sc,by omega⟩

private theorem small_numerators (P Q : K[X])
    (bounded : order (pullback G source two (polyMap A₁ B₁ P+yField (C₁ G)*polyMap A₁ B₁ Q)) 3) :
    P.natDegree≤1 ∧ Q.natDegree=0 := by
  rw [map_add,map_mul,pulled_poly,pulled_poly,pullback_y,ordinate_shape,mul_assoc,←map_mul] at bounded
  change order (pair A B (evaluate G P) (ordinateScale G*evaluate G Q)) 3 at bounded
  have ⟨hp,hq⟩ := (order_pair A B).mp bounded
  have esc := ordinate_degree G source two
  constructor
  · by_cases z : P=0
    · simp only [z,natDegree_zero,zero_le]
    have ⟨nz,d⟩ := evaluate_degree G two z
    have h := hp nz
    rw [d] at h
    omega
  · by_cases z : Q=0
    · rw [z,natDegree_zero]
    have ⟨nz,d⟩ := evaluate_degree G two z
    have h := hq (mul_ne_zero esc.1 nz)
    rw [RatFunc.intDegree_mul esc.1 nz,esc.2,d] at h
    omega

private theorem source_line_nonzero (m c : K) : sourceLine (a:=a) (b:=b) m c≠0 := by
  let r : RatFunc K := -(RatFunc.C m*RatFunc.X+RatFunc.C c)
  have e : sourceLine (a:=a) (b:=b) m c=pair A B r 1 := by
    rw [sourceLine,line,pair,map_one,mul_one]
    dsimp only [r]
    rw [map_neg,map_add,map_mul,rational_const,rational_const,rational_x]
    ring
  intro bad
  have pair0 : pair A B r 1=pair A B 0 0 := by rw [←e,bad,pair_rational,map_zero]
  exact one_ne_zero (pair_injective A B pair0).2

include source in
theorem product_nonzero (m c : K) : (∏ q : G,chord G m c q)≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro q _
  rw [←translate_line G source]
  exact fun e=>source_line_nonzero m c ((EllipticVeluFixedField.action G source q).injective
    (e.trans (map_zero _).symm))

variable (stable : Stable G) (three : (3:K)≠0) (unit : (Nat.card G:K)≠0)

include stable three unit in
/-- The coefficient bounds and nonzero numerator for the actual
descended chord, together with its numerical expression. -/
theorem norm_shape (m c : K) :
    ∃ z : F₁ G,pullback G source two z=∏ q : G,chord G m c q ∧
      ∃ R : Representation A₁ B₁ z,R.P.natDegree≤1 ∧ R.Q.natDegree=0 ∧
        (R.P≠0 ∨ R.Q≠0) := by
  obtain ⟨z,norm,R,den⟩ := norm_has_unit_denominator G source two stable three unit m c
  have constDen := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit den)
  have const : pullback G source two (polyMap A₁ B₁ R.D)=ground (R.D.coeff 0) := by
    conv_lhs => rw [constDen]
    rw [pulled_poly]
    change embed A B (RationalMapEmbedding.evalAt (rationalX G) (C (R.D.coeff 0)))=_
    rw [RationalMapEmbedding.eval_C,rational_const]
  have normBound : order (pullback G source two z) 3 := by
    rw [norm]
    exact product_order G source m c
  have denBound : order (pullback G source two (polyMap A₁ B₁ R.D)) 0 := by
    rw [const,←rational_const]
    exact order_const A B _
  have shapeBound := order_mul A B denBound normBound
  rw [←map_mul,R.equation,zero_add] at shapeBound
  have degrees := small_numerators G source two R.P R.Q shapeBound
  refine ⟨z,norm,R,degrees.1,degrees.2,?_⟩
  by_contra! both
  have e := R.equation
  simp only [both.1,both.2,map_zero,mul_zero,add_zero] at e
  have d0 : polyMap A₁ B₁ R.D≠0 := fun h=> R.nonzero
    (polyInjective A₁ B₁ (h.trans (map_zero _).symm))
  have z0 := (mul_eq_zero.mp e).resolve_left d0
  rw [z0,map_zero] at norm
  exact product_nonzero G source m c norm.symm

end BitVeluChordShape

set_option linter.hashCommand false in
#print axioms BitVeluChordShape.norm_shape
