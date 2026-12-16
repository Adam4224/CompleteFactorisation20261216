module

public import BitVeluPointNaturality
public import BitEllipticRationalPointPullback
public import BitEllipticConstantPoints
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluFunctionField

@[expose] public section

/-! Astra 6.2. Evaluation at a transcendental source point sends
the literal Vélu pullback coordinates to the literal geometric
point map over the extended kernel. -/
noncomputable section
namespace BitVeluGenericEvaluation
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluAbscissa EllipticVeluPolynomial EllipticShortFunctionField
open EllipticVeluFunctionField EllipticVeluScalarExtension
open BitEllipticRationalPointPullback BitEllipticConstantPoints
open private x_shape from EllipticVeluFunctionField
open scoped Classical Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [IsAlgClosed K]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra K L] [IsScalarTower (ZMod p) K L]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "H" => extended G (ringInclusion (p:=p) (K:=K) (L:=L))
local notation "ι" => inclusion (K:=K) (L:=L) (a:=a) (b:=b)

variable (two : (2:K)≠0) (P : Points L a b) (nonconstant : ∀ c : K,pointX P≠algebraMap K L c)
local notation "ev" => BitEllipticRationalPointPullback.pull P nonconstant

include nonconstant in
private theorem outside : P∉H := by
  intro member
  obtain ⟨Q,_,e⟩ := AddSubgroup.mem_map.mp member
  change ι Q=P at e
  have x := congrArg pointX e
  rw [x_map] at x
  exact nonconstant (pointX Q) x.symm

include G nonconstant in
private theorem nonzero : P≠0 := fun e=>outside G P nonconstant (e.symm ▸ (H).zero_mem)

include two in
private theorem twoL : (2:L)≠0 := by
  intro e
  exact two ((algebraMap K L).injective (by simpa only [map_ofNat,map_zero] using e))

private theorem eval_poly (D : K[X]) :
    ev (polyMap A B D)=(D.map (algebraMap K L)).eval (pointX P) := by
  rw [BitEllipticRationalPointPullback.polynomial,coe_eval₂RingHom,eval₂_eq_eval_map]

include two in
theorem x_raw : xCoord (raw H P)=ev (pulledX G) := by
  have off := off_kernel_abscissas H (outside G P nonconstant)
  rw [raw_x H (nonzero G P nonconstant) off (twoL two),num_map,den_map,x_shape,map_div₀,eval_poly,eval_poly]
  rfl

include two in
theorem y_raw : yCoord (raw H P)=ev (pulledY G) := by
  have off := off_kernel_abscissas H (outside G P nonconstant)
  rw [raw_y H (nonzero G P nonconstant) off (twoL two),wronskian_map,den_map]
  unfold pulledY
  rw [map_mul,map_div₀,map_pow,BitEllipticRationalPointPullback.y,eval_poly,eval_poly]
  rfl

include two in
theorem evaluated :
    raw H P=RawPoint.affine (ev (pulledX G)) (ev (pulledY G)) := by
  apply Eq.trans ?_ (congrArg₂ RawPoint.affine (x_raw G two P nonconstant) (y_raw G two P nonconstant))
  have off : raw H P≠RawPoint.infinity :=
    fun e=>outside G P nonconstant ((rawInfinity H P).mp (by simp only [e,RawPoint.isInfinity]))
  cases h : raw H P with
  | infinity => exact (off h).elim
  | affine x y => rfl

include two nonconstant in
/-- The image of a transcendental input still has transcendental
abscissa. Hence generic evaluations do not encounter the kernel. -/
theorem target_nonconstant {c : K} : xCoord (raw H P)≠algebraMap K L c := by
  intro h
  rw [x_raw G two P nonconstant,←BitEllipticRationalPointPullback.constant P nonconstant c] at h
  have e := (ev).injective h
  change embed A B (rationalX G)=algebraMap K (F A B) c at e
  rw [←BitEllipticPullbackDegree.embed_constant A B c] at e
  have equal := (embed A B).injective e
  have large := rational_positive G two
  rw [equal,RatFunc.intDegree_C] at large
  exact (lt_irrefl _ large)

end BitVeluGenericEvaluation

set_option linter.hashCommand false in
#print axioms BitVeluGenericEvaluation.evaluated
