module

public import BitShortScaleField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import EllipticShortPointScaling
public import BitEllipticConstantPoints
public import Batteries.Tactic.OpenPrivate
import all EllipticShortPointScaling
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. A literal coefficient scaling is the same additive
point equivalence before and after arbitrary coefficient extension.
The coordinate powers also give its function-field action. -/
noncomputable section
namespace BitShortScaleRational
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluScalarExtension EllipticVeluAbscissa
open EllipticShortPointScaling EllipticShortFunctionField
open private coordinates_inj from EllipticVeluInvariance
open private sameCurve_coords sameCurve_symm_coords from EllipticShortPointScaling
open EllipticShortPointScaling (sameCurve)
open EllipticFrobeniusGroup (smooth_ext)
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300

variable {p : ℕ} [Fact p.Prime] {K L M : Type*} [Field K] [Field L] [Field M]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra (ZMod p) M]
variable [Algebra K L] [Algebra K M] [IsScalarTower (ZMod p) K L] [IsScalarTower (ZMod p) K M]
variable {a b c d : ZMod p} (unit : Kˣ)
variable (ha : coefficient c K=(unit:K)^4*coefficient a K)
variable (hb : coefficient d K=(unit:K)^6*coefficient b K)
variable (src : (model a b).Δ≠0) (dst : (model c d).Δ≠0)

abbrev unitL (L : Type*) [Field L] [Algebra K L] : Lˣ :=
  Units.map (algebraMap K L).toMonoidHom unit

theorem lift_coefficient {s t : ZMod p} {n : ℕ}
    (h : coefficient t K=(unit:K)^n*coefficient s K) :
    coefficient t L=(unitL unit L:L)^n*coefficient s L := by
  change algebraMap (ZMod p) L t=(algebraMap K L (unit:K))^n*algebraMap (ZMod p) L s
  rw [IsScalarTower.algebraMap_apply (ZMod p) K L t,IsScalarTower.algebraMap_apply (ZMod p) K L s]
  change algebraMap K L (coefficient t K)=_
  rw [h,map_mul,map_pow]

theorem smoothModel {s t : ZMod p} (h : (model s t).Δ≠0) :
    (model (coefficient s L) (coefficient t L)).Δ≠0 := by
  rw [←baseChangedModel]
  exact smooth_ext L s t h

def scale : Points L a b ≃+ Points L c d :=
  (sameCurve (baseChangedModel L a b)).trans
    ((EllipticShortPointScaling.additiveEquiv (unitL unit L)
      (lift_coefficient unit ha) (lift_coefficient unit hb)
      (smoothModel src) (smoothModel dst)).trans (sameCurve (baseChangedModel L c d)).symm)

theorem coordinates_scale (P : Points L a b) :
    coordinates (scale unit ha hb src dst P)=scaleCoords (unitL unit L) (coordinates P) := by
  unfold scale
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,sameCurve_symm_coords,additiveCoordinates,sameCurve_coords]

theorem natural (f : L→ₐ[ZMod p]M) (preserves : ∀ x : K,f (algebraMap K L x)=algebraMap K M x)
    (P : Points L a b) :
    pointMap f (scale unit ha hb src dst P)=scale unit ha hb src dst (pointMap f P) := by
  apply coordinates_inj
  change coordinates (pointMap f (scale unit ha hb src dst P))=
    coordinates (scale unit ha hb src dst (pointMap f P))
  rw [coordinates_map,coordinates_scale unit ha hb src dst P]
  change _ = coordinates (scale unit ha hb src dst (pointMap f P))
  rw [coordinates_scale unit ha hb src dst (pointMap f P),coordinates_map]
  cases coordinates P with
  | infinity => rfl
  | affine x y =>
    simp only [RawPoint.map,scaleCoords,map_mul,map_pow]
    change RawPoint.affine ((f (algebraMap K L (unit:K)))^2*f x)
      ((f (algebraMap K L (unit:K)))^3*f y)=
      RawPoint.affine ((algebraMap K M (unit:K))^2*f x) ((algebraMap K M (unit:K))^3*f y)
    rw [preserves]

end BitShortScaleRational

set_option linter.hashCommand false in
#print axioms BitShortScaleRational.natural
