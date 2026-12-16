module

public import BitEllipticGenericDegree
public import Batteries.Tactic.OpenPrivate
import all EllipticShortFunctionField
import all EllipticVeluInvariance
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. A point with transcendental abscissa defines a literal
pullback of the short-curve function field, and pulling back the
generic point gives the supplied point on the nose. -/
noncomputable section
namespace BitEllipticRationalPointPullback
open Polynomial GuardedEllipticArithmetic EllipticVeluDescent EllipticVeluAbscissa
open EllipticFrobeniusDegree EllipticCoordinateIsomorphism EllipticShortFunctionField
open private equation_of_point from EllipticVeluOrdinate
open EllipticVeluInvariance (generic)
open private generic_coordinates coordinates_inj from EllipticVeluInvariance
open private coordPullback_base from EllipticShortFunctionField
open scoped Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [IsAlgClosed K] [Field L]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra K L] [IsScalarTower (ZMod p) K L]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "X₀" => xField (W A B)
local notation "Y₀" => yField (W A B)

attribute [local instance] EllipticVeluInvariance.lowAlgebra

theorem evaluate_injective (u : L) (nonconstant : ∀ k : K,u≠(algebraMap K L) k) :
    Function.Injective (eval₂RingHom (algebraMap K L) u) := by
  let f := eval₂RingHom (algebraMap K L) u
  suffices zeros : ∀ P : K[X],f P=0 → P=0 by
    intro P Q e
    exact sub_eq_zero.mp (zeros (P-Q) (by rw [map_sub,e,sub_self]))
  intro P h
  by_contra ne
  rw [(IsAlgClosed.splits P).eq_prod_roots,map_mul,map_multiset_prod,Multiset.map_map] at h
  have evC (c : K) : f (C c)=(algebraMap K L) c := eval₂_C _ _
  have evX : f X=u := eval₂_X _ _
  have lc : f (C P.leadingCoeff)≠0 := by
    rw [evC]
    exact fun e=>(leadingCoeff_ne_zero.mpr ne) ((algebraMap K L).injective (e.trans (map_zero _).symm))
  have roots : (0:L)∉P.roots.map (f ∘ (fun c=>X-C c)) := by
    intro z
    obtain ⟨c,_,e⟩ := Multiset.mem_map.mp z
    simp only [Function.comp_apply,map_sub,evC,evX] at e
    exact nonconstant c (sub_eq_zero.mp e)
  exact (mul_ne_zero lc (Multiset.prod_ne_zero roots)) h

variable (P : Points L a b) (nonconstant : ∀ k : K,pointX P ≠ algebraMap K L k)

include nonconstant in
private theorem live : P≠0 := by
  intro e
  apply nonconstant 0
  rw [e,map_zero]
  rfl

include nonconstant in
theorem equation : pointY P ^ 2 = pointX P ^3+(algebraMap K L) A*pointX P+(algebraMap K L) B := by
  simp only [←IsScalarTower.algebraMap_apply (ZMod p) K L]
  exact equation_of_point (live P nonconstant)

/-- The function-field map associated to a point with transcendental
abscissa, over the original coefficient field. -/
def pull : T→+*L :=
  pointPullback A B (algebraMap K L) (pointX P) (pointY P) (evaluate_injective _ nonconstant) (equation P nonconstant)

theorem constant (c : K) : pull P nonconstant (algebraMap K T c)=(algebraMap K L) c := by
  have e : constantField (W A B) c=algebraMap K T c :=
    (IsScalarTower.algebraMap_apply K (W A B).CoordinateRing T c).symm
  rw [←e]
  exact pointPullback_constant A B (algebraMap K L) _ _ _ _ c

theorem x : pull P nonconstant X₀=pointX P :=
  pointPullback_x A B (algebraMap K L) _ _ _ _

theorem y : pull P nonconstant Y₀=pointY P :=
  pointPullback_y A B (algebraMap K L) _ _ _ _

theorem polynomial (f : K[X]) :
    pull P nonconstant (polyMap A B f)=eval₂RingHom (algebraMap K L) (pointX P) f := by
  unfold pull pointPullback
  change IsFractionRing.lift _ (algebraMap (W A B).CoordinateRing T (base (W A B) f))=_
  rw [IsFractionRing.lift_algebraMap,coordPullback_base]

def asAlgHom : T→ₐ[ZMod p]L where
  toRingHom := pull P nonconstant
  commutes' c := (constant P nonconstant (coefficient c K)).trans (IsScalarTower.algebraMap_apply _ _ _ c).symm

theorem generic_maps (smooth : (model a b).Δ≠0) :
    EllipticVeluScalarExtension.pointMap (asAlgHom P nonconstant) (generic (K:=K) smooth)=P := by
  apply coordinates_inj
  change coordinates (EllipticVeluScalarExtension.pointMap (asAlgHom P nonconstant) (generic (K:=K) smooth))=coordinates P
  rw [EllipticVeluScalarExtension.coordinates_map,generic_coordinates]
  change RawPoint.affine (pull P nonconstant X₀) (pull P nonconstant Y₀)=coordinates P
  rw [x,y]
  cases P with
  | zero => exact (live _ nonconstant rfl).elim
  | some => rfl

end BitEllipticRationalPointPullback

set_option linter.hashCommand false in
#print axioms BitEllipticRationalPointPullback.generic_maps
