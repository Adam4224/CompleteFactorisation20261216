module

public import BitEllipticFrobeniusSecants
public import BitRatFuncCompositionDegree
public import Batteries.Tactic.OpenPrivate
import all BitEllipticGenericDegree
import all EllipticShortFunctionField
import all EllipticVeluInvariance
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. The actual point pullback of 1+F sends the generic
difference 1−F to 1−F². The two positive rational abscissas therefore
compose, giving the exact composition degree needed for Frobenius. -/
noncomputable section
namespace BitEllipticFrobeniusComposition
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticCoordinateIsomorphism EllipticFrobeniusDegree EllipticShortFunctionField
open BitEllipticGenericDegree BitEllipticFrobeniusSecants BitEllipticKummerDegree
open WeierstrassCurve.Affine
open EllipticVeluInvariance (generic)
open private generic_coordinates coordinates_inj from EllipticVeluInvariance
open private represents_rational from BitEllipticGenericDegree
open private coordPullback_base from EllipticShortFunctionField
open private equation_of_point from EllipticVeluOrdinate
open scoped Classical Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "X₀" => xField (W A B)
local notation "Y₀" => yField (W A B)
local notation "polys" => polyMap A B
local notation "ground" => algebraMap K T
local notation "rat" => embed A B
local notation "r₊" => plusAbscissa (a:=a) (b:=b) (K:=K)
local notation "r₋" => minusAbscissa (a:=a) (b:=b) (K:=K)

attribute [local instance] EllipticVeluInvariance.lowAlgebra

local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

variable (source : (model a b).Δ≠0) (p3 : 3<p)
local notation "g" => generator (K:=K) source
local notation "Frob" => frobenius (a:=a) (b:=b) (K:=K)
local notation "P₊" => Subtype.val (g+Frob g)
local notation "x₊" => pointX P₊
local notation "y₊" => pointY P₊

include p3 in
private theorem eval_plus (P : K[X]) :
    eval₂RingHom ground x₊ P=rat (RationalMapEmbedding.evalAt r₊ P) := by
  refine Polynomial.induction_on' P (fun P Q p q=>?_) (fun n c=>?_)
  · rw [map_add,map_add,map_add,p,q]
  · rw [←C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,RationalMapEmbedding.eval_C,
      RationalMapEmbedding.eval_X,BitVeluChordInfinity.rational_const,x_plus source p3]

include p3 in
private theorem eval_plus_injective : Function.Injective (eval₂RingHom ground x₊) := by
  intro P Q e
  rw [eval_plus source p3,eval_plus source p3] at e
  exact RationalMapEmbedding.inj r₊ (plus_positive p3) ((rat).injective e)

include p3 in
private theorem plus_equation : y₊^2=x₊^3+ground A*x₊+ground B :=
  equation_of_point (plus_live source p3)

private def pullPlus : T→+*T :=
  pointPullback A B ground x₊ y₊ (eval_plus_injective source p3) (plus_equation source p3)

private theorem pull_constant (c : K) : pullPlus source p3 (ground c)=ground c := by
  have hc : constantField (W A B) c=ground c :=
    (IsScalarTower.algebraMap_apply K (W A B).CoordinateRing T c).symm
  rw [←hc]
  exact pointPullback_constant A B ground x₊ y₊ (eval_plus_injective source p3) (plus_equation source p3) c

private theorem pull_x : pullPlus source p3 X₀=x₊ :=
  pointPullback_x A B ground x₊ y₊ (eval_plus_injective source p3) (plus_equation source p3)

private theorem pull_y : pullPlus source p3 Y₀=y₊ :=
  pointPullback_y A B ground x₊ y₊ (eval_plus_injective source p3) (plus_equation source p3)

private theorem pull_polynomial (P : K[X]) :
    pullPlus source p3 (polys P)=rat (RationalMapEmbedding.evalAt r₊ P) := by
  unfold pullPlus pointPullback
  change IsFractionRing.lift _ (algebraMap (W A B).CoordinateRing T (base (W A B) P))=_
  rw [IsFractionRing.lift_algebraMap,coordPullback_base]
  exact eval_plus source p3 P

private theorem pull_rational (r : RatFunc K) :
    pullPlus source p3 (rat r)=rat (RationalMapEmbedding.substit r₊ (plus_positive p3) r) := by
  rw [←RatFunc.num_div_denom r]
  simp only [map_div₀,embed_polynomial,pull_polynomial,RationalMapEmbedding.poly]

private def pullMap : T→ₐ[ZMod p]T :=
  ⟨pullPlus source p3,fun c=>pull_constant source p3 (coefficient c K)⟩

private theorem mapped_generic : EllipticVeluScalarExtension.pointMap (pullMap source p3) (g).val=P₊ := by
  apply coordinates_inj
  change coordinates (EllipticVeluScalarExtension.pointMap (pullMap source p3) (g).val)=coordinates P₊
  change coordinates (EllipticVeluScalarExtension.pointMap (pullMap source p3)
    (generic (K:=K) source))=coordinates P₊
  rw [EllipticVeluScalarExtension.coordinates_map,generic_coordinates]
  change RawPoint.affine (pullPlus source p3 X₀) (pullPlus source p3 Y₀)=coordinates P₊
  rw [pull_x,pull_y]
  cases e : P₊ with
  | zero => exact (plus_live source p3 e).elim
  | some => rfl

private theorem read_mapped (P : Points T a b) :
    pointX (EllipticVeluScalarExtension.pointMap (pullMap source p3) P)=pullPlus source p3 (pointX P) := by
  change xCoord (coordinates (EllipticVeluScalarExtension.pointMap (pullMap source p3) P))=_
  rw [EllipticVeluScalarExtension.coordinates_map]
  cases P with
  | zero => exact (map_zero _).symm
  | some => rfl

private theorem mapped_difference :
    EllipticVeluScalarExtension.pointMap (pullMap source p3) (g-Frob g).val=(g-Frob (Frob g)).val := by
  change EllipticVeluScalarExtension.pointMap (pullMap source p3) ((g).val-frob T a b (g).val)=
    (g).val-frob T a b (frob T a b (g).val)
  rw [map_sub,map_frobenius,mapped_generic]
  change ((g).val+frob T a b (g).val)-frob T a b ((g).val+frob T a b (g).val)=_
  rw [map_add]
  abel

private theorem height_positive {r : RatFunc K} (hr : 0<r.intDegree) :
    height (ofRational r)=r.num.natDegree := by
  apply max_eq_left
  unfold RatFunc.intDegree at hr
  change r.denom.natDegree≤r.num.natDegree
  omega

include p3 in
/-- The literal point difference after two Frobenius steps has the
product degree of the two single secants. -/
theorem degree_composition (two : (2:K)≠0) :
    BitEllipticGenericDegree.degree two (g-Frob (Frob g))=
      BitEllipticGenericDegree.degree two (g-Frob g)*BitEllipticGenericDegree.degree two (g+Frob g) := by
  let r := RationalMapEmbedding.substit r₊ (plus_positive p3) r₋
  have rpos : 0<r.intDegree := by
    dsimp only [r]
    rw [BitRatFuncCompositionDegree.positive_degree r₊ r₋ (plus_positive p3) (minus_positive p3)]
    exact mul_pos (minus_positive p3) (plus_positive p3)
  have nonzero : (g-Frob (Frob g)).val≠0 := by
    intro z
    apply minus_live (K:=K) source p3
    apply pointMap_injective (L:=T) (M:=T) (a:=a) (b:=b) (pullMap (K:=K) source p3)
    rw [mapped_difference, map_zero, z]
  have coord : pointX (g-Frob (Frob g)).val=rat r := by
    rw [←mapped_difference source p3,read_mapped source p3,x_minus source p3,pull_rational source p3]
  have compDeg : BitEllipticGenericDegree.degree two (g-Frob (Frob g))=height (ofRational r) :=
    represented_degree two (g-Frob (Frob g)) (ofRational r) (represents_rational nonzero coord.symm)
  have leftDeg : BitEllipticGenericDegree.degree two (g-Frob g)=height (ofRational r₋) :=
    represented_degree two (g-Frob g) (ofRational r₋)
      (represents_rational (minus_live source p3) (x_minus source p3).symm)
  have rightDeg : BitEllipticGenericDegree.degree two (g+Frob g)=height (ofRational r₊) :=
    represented_degree two (g+Frob g) (ofRational r₊)
      (represents_rational (plus_live source p3) (x_plus source p3).symm)
  have hr : height (ofRational r)=r.num.natDegree := height_positive (r:=r) rpos
  have hm : height (ofRational r₋)=r₋.num.natDegree :=
    height_positive (r:=r₋) (minus_positive (a:=a) (b:=b) (K:=K) p3)
  have hp : height (ofRational r₊)=r₊.num.natDegree :=
    height_positive (r:=r₊) (plus_positive (a:=a) (b:=b) (K:=K) p3)
  exact compDeg.trans (hr.trans
    ((BitRatFuncCompositionDegree.numerator_degree r₊ r₋ (plus_positive p3) (minus_positive p3)).trans
      (congrArg₂ Nat.mul (leftDeg.trans hm) (rightDeg.trans hp)).symm))

end BitEllipticFrobeniusComposition

set_option linter.hashCommand false in
#print axioms BitEllipticFrobeniusComposition.degree_composition
