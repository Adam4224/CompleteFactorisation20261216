module

public import BitVeluChordPullback
public import BitVeluReducedPair
public import EllipticVeluAffineDescent
public import EllipticVeluPointMap
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluAffineDescent
import all EllipticVeluFunctionField
import all EllipticVeluOrdinate
import all EllipticVeluPointMap

@[expose] public section

/-! Astra 6.2. A norm of a literal source chord has no finite poles on
the actual target cubic. Each target affine point is checked by using
its genuine nonkernel preimage and the same local rational expressions. -/
noncomputable section
namespace BitVeluChordNoPole
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup
open EllipticVeluAbscissa EllipticVeluDescent EllipticVeluFunctionField EllipticVeluPolynomial
open EllipticFrobeniusDegree EllipticCoordinateIsomorphism EllipticShortFunctionField
open BitVeluAffineLocal BitVeluChordLocal BitVeluChordPullback BitVeluReducedPair
open WeierstrassCurve.Affine
open private equation_of_point from EllipticVeluOrdinate
open private coordinates_formula from EllipticVeluPointMap
open EllipticFrobeniusGroup (smooth_ext)
open private pullback_poly polynomial_eval x_shape y_shape from EllipticVeluFunctionField
open EllipticVeluFunctionField (polynomialSubstitution)
open BitVeluChordLocal (line)
open private pol eval_specialize from EllipticVeluAffineDescent
open scoped Classical BigOperators Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 10500000
set_option maxRecDepth 21000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFinite : Fintype G := Fintype.ofFinite G
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "A₁" => Prod.fst (coefficients G)
local notation "B₁" => Prod.snd (coefficients G)
local notation "S₁" => cubic A₁ B₁
local notation "T" => F₀ (a:=a) (b:=b) (K:=K)

variable (source : (model a b).Δ≠0) (two : (2:K)≠0)

private theorem pulled_polynomial (F : K[X]) :
    pullback G source two (polyMap A₁ B₁ F)=F.eval₂ (algebraMap K T) (pulledX G) := by
  rw [←embed_polynomial, pullback_poly]
  change polynomialSubstitution G two F=_
  rw [polynomial_eval]
  congr 1

private def groundAt {u v : K} (h : v^2=u^3+A*u+B) : K→+*At A B h :=
  (algebraMap (Coord A B) (At A B h)).comp (algebraMap K (Coord A B))

private theorem ground_specialize {u v : K} (h : v^2=u^3+A*u+B) (c : K) :
    specialize A B h (groundAt (a:=a) (b:=b) h c)=c := by
  have e : groundAt (a:=a) (b:=b) h c = algebraMap (Coord A B) (At A B h) (poly A B (C c)) := by
    change (algebraMap (Coord A B) (At A B h)) (algebraMap K (Coord A B) c)=_
    rw [←const_base (Curve A B) c]
    rfl
  rw [e,specialize,IsLocalization.lift_eq,point_poly,eval_C]

private theorem ground_into {u v : K} (h : v^2=u^3+A*u+B) :
    (intoFunctions A B h).comp (groundAt (a:=a) (b:=b) h)=algebraMap K T := by
  apply RingHom.ext
  intro c
  change intoFunctions A B h (algebraMap (Coord A B) (At A B h) (algebraMap K (Coord A B) c))=_
  rw [intoFunctions,IsLocalization.lift_eq,←IsScalarTower.algebraMap_apply]

variable (stable : Stable G) (three : (3:K)≠0) (unit : (Nat.card G:K)≠0)

private abbrev gValues := EllipticVeluQuotient.groundValues G stable

include source two three unit in
private theorem target_smooth :
    (baseChanged K (gValues G stable).1 (gValues G stable).2).Δ≠0 :=
  smooth_ext K _ _ (smooth G stable two three unit source (EllipticVeluCurveEquation.equation G source two))

include source two unit in
private theorem target_simple (u : K) (root : (S₁).eval u=0) : (derivative S₁).eval u≠0 := by
  have eq : u^3+A₁*u+B₁=0 := by simpa only [cubic,eval_add,eval_mul,eval_pow,eval_X,eval_C] using root
  intro repeated
  have deriv : 3*u^2+A₁=0 := by
    simp only [cubic,map_add,derivative_X_pow,derivative_mul,derivative_C,derivative_X,
      zero_mul,mul_one,zero_add,add_zero,eval_add,eval_mul,eval_natCast,eval_pow,eval_X,eval_C] at repeated
    exact repeated
  have srcSmooth : (model A B).Δ≠0 := by
    rw [←baseChangedModel]
    exact smooth_ext K _ _ source
  exact no_repeated_target G two unit (source_squarefree srcSmooth)
    (EllipticVeluCurveEquation.equation G source two) eq deriv

include source two stable three unit in
private theorem affine_preimage (u v : K) (pointEq : v^2=(S₁).eval u) :
    ∃ P : Points K a b,P∉G ∧ xCoord (raw G P)=u ∧ yCoord (raw G P)=v := by
  let values := gValues G stable
  have eq : (baseChanged K values.1 values.2).toAffine.Equation u v := by
    rw [baseChangedModel, equation_iff]
    simp only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add]
    change v^2=u^3+coefficient values.1 K*u+coefficient values.2 K
    rw [show coefficient values.1 K=A₁ from (EllipticVeluQuotient.groundValues_spec G stable).1,
      show coefficient values.2 K=B₁ from (EllipticVeluQuotient.groundValues_spec G stable).2]
    simpa only [cubic,eval_add,eval_mul,eval_pow,eval_X,eval_C] using pointEq
  let final : Points K values.1 values.2 :=
    Point.some u v (((baseChanged K values.1 values.2).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
      (target_smooth G source two stable three unit)).mp eq)
  obtain ⟨P,arrived⟩ := EllipticVeluPointMap.onto G stable two three unit source final
  have reached : raw G P=RawPoint.affine u v := by
    rw [←coordinates_formula G stable two three unit source,arrived]
    rfl
  have off : P∉G := by
    intro inside
    rw [raw,if_pos inside] at reached
    cases reached
  exact ⟨P,off,congrArg xCoord reached,congrArg yCoord reached⟩

private theorem localValue {m c : K} {z : F₁ G} (rep : Representation A₁ B₁ z)
    (norm : pullback G source two z=∏ q : G,chord G m c q)
    {P : Points K a b} (away : P∉G) :
    ∃ L : EllipticVeluAffineDescent.LocalValue S₁ rep.P rep.Q rep.D (xCoord (raw G P)) (yCoord (raw G P)),
      L.specialize L.f=∏ q : G,line m c (pointX (P+q.val)) (pointY (P+q.val)) := by
  have hp : P≠0 := fun e=>away (e.symm ▸ G.zero_mem)
  let h := equation_of_point hp
  have off := off_kernel_abscissas G away
  obtain ⟨U,V,ux,vy,uEval,vEval⟩ := pulled_regular G h off
  obtain ⟨L,Lfield,atPoint⟩ := product_regular G m c hp off
  have UF : intoFunctions A B h U=pulledX G := by rw [ux,x_shape]; rfl
  have VF : intoFunctions A B h V=pulledY G := by rw [vy,field_ordinate]; rfl
  have LF : intoFunctions A B h L=pullback G source two z := Lfield.trans norm.symm
  have Uat : specialize A B h U=xCoord (raw G P) := uEval.trans (raw_x G hp off two).symm
  have Vat : specialize A B h V=yCoord (raw G P) := vEval.trans (raw_y G hp off two).symm
  let g := groundAt (a:=a) (b:=b) h
  have polynomial (F : K[X]) :
      intoFunctions A B h (F.eval₂ g U)=pullback G source two (polyMap A₁ B₁ F) := by
    rw [hom_eval₂,UF,show (intoFunctions A B h).comp g=algebraMap K T from ground_into h,
      pulled_polynomial]
  have YY : intoFunctions A B h V=pullback G source two (yField (C₁ G)) := by rw [VF,pullback_y]
  have nonzero : V≠0 := by
    intro e
    have y0 := (EllipticAffinePoleShape.y_nonzero (C₁ G))
    have yz : yField (C₁ G)≠0 := fun f=>y0 ((IsFractionRing.injective _ _) (f.trans (map_zero _).symm))
    apply yz ((pullback G source two).injective ?_)
    calc
      _ = intoFunctions A B h V := YY.symm
      _ = _ := by simp only [e,map_zero]
  refine ⟨{ R := At A B h
            comm := inferInstance
            domain := inferInstance
            ground := g
            specialize := specialize A B h
            constants := ground_specialize h
            x := U
            y := V
            f := L
            x_value := Uat
            y_value := Vat
            y_nonzero := nonzero
            curve := ?_
            expression := ?_ },atPoint⟩
  · apply intoFunctions_injective A B h
    rw [map_pow,VF,polynomial,←embed_polynomial,pullback_poly]
    exact y_shape G source two
  · apply intoFunctions_injective A B h
    rw [map_mul,map_add,map_mul,polynomial,polynomial,polynomial,YY,LF,←map_mul,←map_mul,←map_add,rep.equation]

/-- A source point on the chord gives a zero of its descended
numerator at that point's actual image. -/
theorem vanishes_at {m c : K} {z : F₁ G} (rep : Representation A₁ B₁ z)
    (norm : pullback G source two z=∏ q : G,chord G m c q)
    {P : Points K a b} (away : P∉G) (pointEq : pointY P=m*pointX P+c) :
    rep.P.eval (xCoord (raw G P))+yCoord (raw G P)*rep.Q.eval (xCoord (raw G P))=0 := by
  obtain ⟨L,v⟩ := localValue G source two rep norm away
  have vanishes : L.specialize L.f=0 := by
    rw [v]
    apply Finset.prod_eq_zero (Finset.mem_univ (0:G))
    change line m c (pointX (P+0)) (pointY (P+0))=0
    rw [add_zero,line,pointEq]
    ring
  have e := congrArg L.specialize L.expression
  change L.specialize (pol L rep.D*L.f)=L.specialize (pol L rep.P+L.y*pol L rep.Q) at e
  rw [map_mul,map_add,map_mul,eval_specialize,eval_specialize,eval_specialize,L.y_value,vanishes,mul_zero] at e
  exact e.symm

include stable three unit in
/-- The reduced polynomial denominator of the descended chord norm is
a unit. All affine target points are realized by the same quotient. -/
theorem norm_has_unit_denominator (m c : K) :
    ∃ z : F₁ G,pullback G source two z=∏ q : G,chord G m c q ∧
      ∃ R : Representation A₁ B₁ z,IsUnit R.D := by
  obtain ⟨z,norm,_⟩ := descends G source two m c
  obtain ⟨R,reduced⟩ := reduced_pair A₁ B₁ z
  refine ⟨z,norm,R,EllipticVeluAffineDescent.denominator_unit two
    (target_simple G source two unit) reduced ?_⟩
  intro u v pointEq
  obtain ⟨P,away,hx,hy⟩ := affine_preimage G source two stable three unit u v pointEq
  rw [←hx,←hy]
  obtain ⟨L,_⟩ := localValue G source two R norm away
  exact ⟨L⟩

end BitVeluChordNoPole

set_option linter.hashCommand false in
#print axioms BitVeluChordNoPole.norm_has_unit_denominator
