module

public import BitVeluAffineLocal
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. Every factor of the translated chord product has a value
in the same affine local domain away from the Vélu kernel. Its
specialization is the product on the actual translated points. -/
noncomputable section
namespace BitVeluChordLocal
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa BitVeluAffineLocal WeierstrassCurve.Affine
open private secantY equation_of_point from EllipticVeluOrdinate
open scoped BigOperators Classical Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 6300000
set_option maxRecDepth 18500

def line {R : Type*} [Ring R] (m c x y : R) : R := y-m*x-c

def fromSlope {R : Type*} [Ring R] (s x y u m c : R) : R :=
  line m c (s^2-x-u) (s*(2*x+u)-s^3-y)

private theorem map_fromSlope {R S : Type*} [Ring R] [Ring S] (f : R→+*S)
    (s x y u m c : R) : f (fromSlope s x y u m c)=fromSlope (f s) (f x) (f y) (f u) (f m) (f c) := by
  simp only [fromSlope,line,map_sub,map_mul,map_add,map_pow,map_ofNat]

section Place
variable {K : Type*} [Field K] {A B u v : K} (h : v^2=u^3+A*u+B)

private abbrev localMap : Coord A B→+*At A B h := algebraMap _ _
abbrev function : Coord A B→+*Functions A B := algebraMap _ _

private theorem specialize_include (w : Coord A B) : specialize A B h (localMap h w)=pointEval A B h w :=
  IsLocalization.lift_eq _ _

private theorem functions_include (w : Coord A B) : intoFunctions A B h (localMap h w)=function w :=
  IsLocalization.lift_eq _ _

private theorem secant_regular (u' v' m c : K) (off : u≠u') :
    ∃ z : At A B h,
      intoFunctions A B h z=fromSlope
        ((function (ordinate A B)-function (poly A B (C v')))/
          (function (poly A B X)-function (poly A B (C u'))))
        (function (poly A B X)) (function (ordinate A B)) (function (poly A B (C u')))
        (function (poly A B (C m))) (function (poly A B (C c))) ∧
      specialize A B h z=fromSlope ((v-v')/(u-u')) u v u' m c := by
  let x := poly A B X
  let y := ordinate A B
  let a := poly A B (C u')
  let b := poly A B (C v')
  have evx : pointEval A B h x=u := by simpa only [x,eval_X] using point_poly A B h X
  have evy : pointEval A B h y=v := point_ordinate A B h
  have eva : pointEval A B h a=u' := by simpa only [a,eval_C] using point_poly A B h (C u')
  have evb : pointEval A B h b=v' := by simpa only [b,eval_C] using point_poly A B h (C v')
  have live : pointEval A B h (x-a)≠0 := by rw [map_sub,evx,eva]; exact sub_ne_zero.mpr off
  let slope := fraction A B h (y-b) (x-a) live
  refine ⟨fromSlope slope (localMap h x) (localMap h y) (localMap h a)
    (localMap h (poly A B (C m))) (localMap h (poly A B (C c))), ?_, ?_⟩
  · rw [map_fromSlope,functions_include,functions_include,functions_include,
      functions_include,functions_include]
    change fromSlope (intoFunctions A B h (fraction A B h _ _ live)) _ _ _ _ _=_
    rw [functions_fraction,map_sub,map_sub]
  · rw [map_fromSlope,specialize_include,specialize_include,specialize_include,
      specialize_include,specialize_include]
    change fromSlope (specialize A B h (fraction A B h _ _ live)) _ _ _ _ _=_
    rw [specialize_fraction,map_sub,map_sub,evx,evy,eva,evb,point_poly,point_poly,eval_C,eval_C]

end Place

section Norm
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFinite : Fintype G := Fintype.ofFinite G
local notation "A" => coefficient a K
local notation "B" => coefficient b K

private theorem affine_sum_x {P Q : Points K a b} (hp : P≠0) (hq : Q≠0)
    (away : pointX P≠pointX Q) :
    pointX (P+Q)=((pointY P-pointY Q)/(pointX P-pointX Q))^2-pointX P-pointX Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | @some x y hx =>
    cases Q with
    | zero => exact (hq rfl).elim
    | @some u v hu =>
      change x≠u at away
      rw [Point.add_of_X_ne away]
      change (baseChanged K a b).toAffine.addX x u ((baseChanged K a b).toAffine.slope x u y v)=
        ((y-v)/(x-u))^2-x-u
      rw [slope_of_X_ne away,baseChangedModel]
      simp only [addX,model,zero_mul,add_zero,sub_zero]

def chord (m c : K) (q : G) : Functions A B :=
  let X₀ := function (poly A B X)
  let Y₀ := function (ordinate A B)
  let const := fun t : K=>function (poly A B (C t))
  if q.val=0 then line (const m) (const c) X₀ Y₀
  else fromSlope ((Y₀-const (pointY q.val))/(X₀-const (pointX q.val))) X₀ Y₀
    (const (pointX q.val)) (const m) (const c)

private theorem lift_chord (m c : K) {P : Points K a b} (hp : P≠0) (off : pointX P∉abscissas G)
    (q : G) :
    let h := equation_of_point hp
    ∃ z : At A B h, intoFunctions A B h z=chord G m c q ∧
      specialize A B h z=line m c (pointX (P+q.val)) (pointY (P+q.val)) := by
  let h := equation_of_point hp
  by_cases zero : q.val=0
  · refine ⟨localMap h (line (poly A B (C m)) (poly A B (C c)) (poly A B X) (ordinate A B)), ?_, ?_⟩
    · rw [functions_include,chord,if_pos zero]
      simp only [line,map_sub,map_mul]
    · rw [specialize_include,zero,add_zero]
      simp only [line,map_sub,map_mul,point_poly,point_ordinate,eval_X,eval_C]
  · have sq : q≠0 := fun eq=>zero (congrArg Subtype.val eq)
    have away : pointX P≠pointX q.val := fun eq=>off (Finset.mem_image.mpr ⟨q,nonzero_in_set G sq,eq.symm⟩)
    obtain ⟨z,f,atPoint⟩ := secant_regular h (pointX q.val) (pointY q.val) m c away
    refine ⟨z,?_,?_⟩
    · rw [chord,if_neg zero]
      exact f
    · simpa only [fromSlope,affine_sum_x hp zero away,secantY hp zero away] using atPoint

theorem affine_equation {P : Points K a b} (hp : P≠0) :
    (pointY P)^2=(pointX P)^3+coefficient a K*(pointX P)+coefficient b K :=
  equation_of_point hp

/-- The product of the literal translated line functions is regular at
each finite preimage of an affine target point, with exact point value. -/
theorem product_regular (m c : K) {P : Points K a b} (hp : P≠0) (off : pointX P∉abscissas G) :
    let h := affine_equation hp
    ∃ z : At A B h,
      intoFunctions A B h z=∏ q : G,chord G m c q ∧
      specialize A B h z=∏ q : G,line m c (pointX (P+q.val)) (pointY (P+q.val)) := by
  have local_values (q : G) := lift_chord G m c hp off q
  choose value inField atPoint using local_values
  refine ⟨∏ q : G,value q,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_congr rfl (fun q _=>inField q)
  · rw [map_prod]
    exact Finset.prod_congr rfl (fun q _=>atPoint q)

end Norm
end BitVeluChordLocal

set_option linter.hashCommand false in
#print axioms BitVeluChordLocal.product_regular
