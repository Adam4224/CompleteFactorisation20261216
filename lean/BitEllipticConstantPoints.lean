module

public import BitEllipticGenericDegree
public import BitEllipticPullbackDegree
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluInvariance
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. Constant abscissa implies constant point over an
algebraically closed coefficient field. A coefficient-preserving map
of the short function field is determined by its two generic coordinates. -/
noncomputable section
namespace BitEllipticConstantPoints
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent EllipticVeluAbscissa
open EllipticFrobeniusDegree EllipticShortFunctionField
open WeierstrassCurve.Affine
open EllipticFrobeniusGroup (smooth_ext)
open private equation_of_point from EllipticVeluOrdinate
open private coordinates_inj from EllipticVeluInvariance
open scoped Classical Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 9500000
set_option maxRecDepth 17500

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]
variable [IsAlgClosed K] [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra K L] [IsScalarTower (ZMod p) K L]
variable {a b : ZMod p}
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "ι" => (algebraMap K L)

def ringInclusion : K→ₐ[ZMod p]L := IsScalarTower.toAlgHom (ZMod p) K L

abbrev inclusion : Points K a b→+Points L a b := EllipticVeluScalarExtension.pointMap ringInclusion

theorem x_map {L₀ L₁ : Type*} [Field L₀] [Field L₁] [Algebra (ZMod p) L₀] [Algebra (ZMod p) L₁]
    (f : L₀→ₐ[ZMod p]L₁) (P : Points L₀ a b) :
    pointX (EllipticVeluScalarExtension.pointMap f P)=f (pointX P) := by
  change xCoord (coordinates (EllipticVeluScalarExtension.pointMap f P))=f (pointX P)
  rw [EllipticVeluScalarExtension.coordinates_map]
  cases P with
  | zero => exact (map_zero _).symm
  | some => rfl

theorem y_map {L₀ L₁ : Type*} [Field L₀] [Field L₁] [Algebra (ZMod p) L₀] [Algebra (ZMod p) L₁]
    (f : L₀→ₐ[ZMod p]L₁) (P : Points L₀ a b) :
    pointY (EllipticVeluScalarExtension.pointMap f P)=f (pointY P) := by
  change yCoord (coordinates (EllipticVeluScalarExtension.pointMap f P))=f (pointY P)
  rw [EllipticVeluScalarExtension.coordinates_map]
  cases P with
  | zero => exact (map_zero _).symm
  | some => rfl

theorem from_x (source : (model a b).Δ≠0) {P : Points L a b} (x : K) (given : pointX P=ι x) :
    ∃ Q : Points K a b,inclusion Q=P := by
  by_cases zero : P=0
  · exact ⟨0,(map_zero _).trans zero.symm⟩
  have c := equation_of_point zero
  rw [show coefficient a L=ι A from IsScalarTower.algebraMap_apply (ZMod p) K L a,
    show coefficient b L=ι B from IsScalarTower.algebraMap_apply (ZMod p) K L b,
    given,←map_pow,←map_mul,←map_add,←map_add] at c
  obtain ⟨y,root⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+A*x+B) (by decide : 0<2)
  have square : (pointY P)^2=(ι y)^2 := by rw [←map_pow,root,c]
  obtain ⟨z,zshape,zroot⟩ : ∃ z : K,pointY P=ι z ∧ z^2=x^3+A*x+B := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with pos|neg
    · exact ⟨y,pos,root⟩
    · exact ⟨-y,by rwa [map_neg],by rwa [neg_sq]⟩
  have srcEq : (baseChanged K a b).toAffine.Equation x z := by
    rw [baseChangedModel]
    rw [equation_iff]
    simpa only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add] using zroot
  let Q : Points K a b := Point.some x z
    (((baseChanged K a b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
      (smooth_ext K a b source)).mp srcEq)
  refine ⟨Q,?_⟩
  apply coordinates_inj
  change coordinates (inclusion Q)=coordinates P
  unfold inclusion
  rw [EllipticVeluScalarExtension.coordinates_map]
  change RawPoint.affine (ι x) (ι z)=coordinates P
  cases P with
  | zero => exact (zero rfl).elim
  | some =>
    exact congrArg₂ RawPoint.affine given.symm zshape.symm

variable {A₀ B₀ : K} {f g : F A₀ B₀→+*L}

theorem ring_ext (k : ∀ c : K,f (algebraMap K (F A₀ B₀) c)=g (algebraMap K (F A₀ B₀) c))
    (x : f (xField (W A₀ B₀))=g (xField (W A₀ B₀)))
    (y : f (yField (W A₀ B₀))=g (yField (W A₀ B₀))) : f=g := by
  have poly (P : K[X]) : f (embed A₀ B₀ (algebraMap K[X] (RatFunc K) P))=
      g (embed A₀ B₀ (algebraMap K[X] (RatFunc K) P)) := by
    refine Polynomial.induction_on' P (fun P Q hp hq=>?_ ) (fun n c=>?_ )
    · simp only [map_add,hp,hq]
    · rw [←Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul,map_pow]
      change f (embed A₀ B₀ (RatFunc.C c))*f (embed A₀ B₀ (RatFunc.X : RatFunc K))^n =
        g (embed A₀ B₀ (RatFunc.C c))*g (embed A₀ B₀ (RatFunc.X : RatFunc K))^n
      rw [BitEllipticPullbackDegree.embed_constant,BitEllipticPullbackDegree.embed_x,k,x]
  have rat (r : RatFunc K) : f (embed A₀ B₀ r)=g (embed A₀ B₀ r) := by
    rw [←RatFunc.num_div_denom r]
    simp only [map_div₀,poly]
  ext z
  obtain ⟨r,s,e⟩ := rational_pair A₀ B₀ z
  rw [e,map_add,map_add,map_mul,map_mul,rat,rat,y]

end BitEllipticConstantPoints

set_option linter.hashCommand false in
#print axioms BitEllipticConstantPoints.from_x
set_option linter.hashCommand false in
#print axioms BitEllipticConstantPoints.ring_ext
