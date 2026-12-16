module

public import BitEllipticConstantPoints
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. An affine geometric point whose coordinates lie in
a smaller coefficient field descends to that field. Nonsingularity
reflects under the field embedding, and the point at infinity
descends by the same pointed map. -/
noncomputable section
namespace BitEllipticRawPointDescent
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open WeierstrassCurve.Affine
open private coordinates_inj from EllipticVeluInvariance
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] {a b : ZMod p}
variable (f : K→ₐ[ZMod p]L)

theorem descends (P : Points L a b) (w : RawPoint K) (given : coordinates P=w.map f) :
    ∃ Q : Points K a b,EllipticVeluScalarExtension.pointMap f Q=P := by
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y hp =>
    cases w with
    | infinity => cases given
    | affine s t =>
      have eq : x=f s ∧ y=f t := Eq.mp (RawPoint.affine.injEq x y (f s) (f t)) given
      have h : (baseChanged L a b).toAffine.Nonsingular (f s) (f t) := by
        rwa [←eq.1,←eq.2]
      have h₀ : (baseChanged K a b).toAffine.Nonsingular s t :=
        ((model a b).toAffine.baseChange_nonsingular (f:=f) f.injective s t).mp h
      refine ⟨Point.some s t h₀,?_⟩
      apply coordinates_inj
      change coordinates (EllipticVeluScalarExtension.pointMap f (Point.some s t h₀))=
        coordinates (Point.some x y hp)
      rw [EllipticVeluScalarExtension.coordinates_map]
      exact given.symm

end BitEllipticRawPointDescent

set_option linter.hashCommand false in
#print axioms BitEllipticRawPointDescent.descends
