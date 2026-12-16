module

public import BitEllipticRationalPointPullback
public import BitEllipticPullbackDegree
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Astra 6.2. A literal short-coordinate unit change gives an
isomorphism of the two actual function fields, with the same
coordinate powers as the geometric point equivalence. -/
noncomputable section
namespace BitShortScaleField
open Polynomial EllipticShortFunctionField EllipticFrobeniusDegree EllipticCoordinateIsomorphism
open scoped Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 3300

variable {K : Type*} [Field K] [IsAlgClosed K]
variable {A B C D : K} (u : Kˣ) (aEq : C=(u:K)^4*A) (bEq : D=(u:K)^6*B)
local notation "T" => F A B
local notation "k" => (algebraMap K T)
local notation "X₀" => xField (W A B)
local notation "Y₀" => yField (W A B)
local notation "x₁" => k ((u:K)^2)*X₀
local notation "y₁" => k ((u:K)^3)*Y₀

private theorem intrinsic (A B : K) :
    yField (W A B)^2=xField (W A B)^3+algebraMap K (F A B) A*xField (W A B)+algebraMap K (F A B) B := by
  rw [y_square_field]
  change embed A B (algebraMap K[X] (RatFunc K) (cubic A B))=_
  unfold cubic
  simp only [map_add,map_mul,map_pow]
  change embed A B (RatFunc.X : RatFunc K)^3+embed A B (RatFunc.C A)*embed A B (RatFunc.X : RatFunc K)+
    embed A B (RatFunc.C B)=_
  rw [BitEllipticPullbackDegree.embed_x,BitEllipticPullbackDegree.embed_constant,
    BitEllipticPullbackDegree.embed_constant]

theorem transcendental (c : K) : x₁≠k c := by
  intro e
  have nz : (u:K)^2≠0 := pow_ne_zero _ u.ne_zero
  have nzk : k ((u:K)^2)≠0 := fun h=>nz ((k).injective (h.trans (map_zero _).symm))
  have shape : X₀=k (c/(u:K)^2) := by
    rw [map_div₀]
    exact (eq_div_iff nzk).mpr (by rw [mul_comm,e])
  rw [←BitEllipticPullbackDegree.embed_x A B,←BitEllipticPullbackDegree.embed_constant A B] at shape
  have h := (embed A B).injective shape
  have d := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_X,RatFunc.intDegree_C] at d
  exact (by decide : (1:ℤ)≠0) d

include aEq bEq in
theorem relation : y₁^2=x₁^3+k C*x₁+k D := by
  have left : (y₁)^2=k ((u:K)^6)*Y₀^2 := by
    rw [mul_pow,←map_pow,←pow_mul]
  rw [left,aEq,bEq,intrinsic A B]
  simp only [map_mul,map_pow]
  ring

def pull : F C D→+*T :=
  pointPullback C D k x₁ y₁ (BitEllipticRationalPointPullback.evaluate_injective _ (transcendental u))
    (relation u aEq bEq)

theorem constants (c : K) : pull u aEq bEq (algebraMap K (F C D) c)=k c := by
  have e : constantField (W C D) c=algebraMap K (F C D) c :=
    (IsScalarTower.algebraMap_apply K (W C D).CoordinateRing (F C D) c).symm
  rw [←e]
  exact pointPullback_constant C D _ _ _ _ _ c

theorem abscissa : pull u aEq bEq (xField (W C D))=x₁ :=
  pointPullback_x C D _ _ _ _ _

theorem ordinate : pull u aEq bEq (yField (W C D))=y₁ :=
  pointPullback_y C D _ _ _ _ _

theorem reverseCoefficient (u : Kˣ) (n : ℕ) {x y : K} (h : y=(u:K)^n*x) :
    x=((u⁻¹:Kˣ):K)^n*y := by
  rw [h,←mul_assoc,←mul_pow,←Units.val_mul,inv_mul_cancel,Units.val_one,one_pow,one_mul]

theorem inverse_left :
    (pull u⁻¹ (reverseCoefficient u 4 aEq) (reverseCoefficient u 6 bEq)).comp (pull u aEq bEq)=
      RingHom.id (F C D) := by
  let r := pull u⁻¹ (reverseCoefficient u 4 aEq) (reverseCoefficient u 6 bEq)
  let f := pull u aEq bEq
  refine EllipticShortFunctionField.ext_xy C D ?_ ?_ ?_
  · intro c
    have e : constantField (W C D) c=algebraMap K (F C D) c :=
      (IsScalarTower.algebraMap_apply K (W C D).CoordinateRing (F C D) c).symm
    rw [e]
    change r (f (algebraMap K (F C D) c))=algebraMap K (F C D) c
    rw [constants,constants]
  · change r (f (xField (W C D)))=xField (W C D)
    rw [abscissa,map_mul,constants,abscissa,←mul_assoc,←map_mul,←mul_pow,←Units.val_mul,
      mul_inv_cancel,Units.val_one,one_pow,map_one,one_mul]
  · change r (f (yField (W C D)))=yField (W C D)
    rw [ordinate,map_mul,constants,ordinate,←mul_assoc,←map_mul,←mul_pow,←Units.val_mul,
      mul_inv_cancel,Units.val_one,one_pow,map_one,one_mul]

def equiv : F C D≃+*T := by
  let r := pull u⁻¹ (reverseCoefficient u 4 aEq) (reverseCoefficient u 6 bEq)
  let f := pull u aEq bEq
  refine RingEquiv.ofBijective f ⟨f.injective,?_⟩
  intro z
  refine ⟨r z,r.injective ?_⟩
  exact DFunLike.congr_fun (inverse_left u aEq bEq) (r z)

end BitShortScaleField

set_option linter.hashCommand false in
#print axioms BitShortScaleField.equiv
