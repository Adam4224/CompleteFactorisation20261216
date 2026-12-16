module

public import BitVeluGenericDual
public import BitEllipticMultiplicationGeneric
public import BitEllipticConstantPoints
public import Batteries.Tactic.OpenPrivate
import all BitVeluGenericDual
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. The descended Vélu dual is a coefficient-preserving
pullback of the exact kernel cardinality. Its composite with the
Vélu pullback is the literal multiplication function-field map. -/
noncomputable section
namespace BitVeluDualFieldDegree
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup EllipticVeluAbscissa
open EllipticFrobeniusDegree EllipticShortFunctionField EllipticVeluFunctionField
open BitEllipticConstantPoints
open EllipticVeluInvariance (generic)
open private generic_coordinates from EllipticVeluInvariance
open private multiplied_value transcendental ordinate_equation evaluate_injective pulled_constant from BitVeluGenericDual
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 2400

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
variable (source : (model a b).Δ≠0) (two : (2:K)≠0)
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "n" => Nat.card G
local notation "φ" => EllipticVeluFunctionField.pullback (K:=K) (a:=a) (b:=b) G source two
local notation "g" => generic (K:=K) source
attribute [local instance] EllipticVeluInvariance.lowAlgebra

theorem pos : 0<n := by
  letI : Nonempty G := ⟨0⟩
  exact Nat.card_pos

local notation "m" => BitEllipticMultiplicationGeneric.pullback (K:=K) (a:=a) (b:=b) source two (pos G)

/-- With domain and range in their native coordinate fields, pullback
by the dual has exactly the same degree as the separable quotient. -/
theorem actual :
    ∃ d : T→+*F₁ G,
      (∀ c : K,d (algebraMap K T c)=algebraMap K (F₁ G) c) ∧
      (φ).comp d=(m).toRingHom ∧
      Module.finrank d.fieldRange (F₁ G)=n := by
  obtain ⟨u,v,hu,hv⟩ := BitVeluGenericDual.coordinates G source two
  let nonconstant := transcendental G source two hu
  let inj := evaluate_injective G nonconstant
  let relation := ordinate_equation G source two hu hv
  let d := pointPullback A B (algebraMap K (F₁ G)) u v inj relation
  have constant (c : K) : d (algebraMap K T c)=algebraMap K (F₁ G) c := by
    have e : constantField (W A B) c=algebraMap K T c :=
      (IsScalarTower.algebraMap_apply K (W A B).CoordinateRing T c).symm
    rw [←e]
    exact pointPullback_constant A B _ _ _ _ _ c
  have genericX : pointX g=xField (W A B) := congrArg xCoord (generic_coordinates (K:=K) source)
  have genericY : pointY g=yField (W A B) := congrArg yCoord (generic_coordinates (K:=K) source)
  have genericMap := BitEllipticMultiplicationGeneric.on_generic source two (pos G)
  have multX := congrArg pointX genericMap
  have multY := congrArg pointY genericMap
  rw [x_map,genericX] at multX
  rw [y_map,genericY] at multY
  have composite : (φ).comp d=(m).toRingHom := by
    refine EllipticShortFunctionField.ext_xy A B ?_ ?_ ?_
    · intro c
      have e : constantField (W A B) c=algebraMap K T c :=
        (IsScalarTower.algebraMap_apply K (W A B).CoordinateRing T c).symm
      rw [e]
      change φ (d (algebraMap K T c))=m (algebraMap K T c)
      rw [constant,pulled_constant,BitEllipticMultiplicationGeneric.constants]
    · change φ (pointPullback A B _ u v inj relation (xField (W A B)))=m (xField (W A B))
      rw [pointPullback_x,hu,multiplied_value]
      exact multX.symm
    · change φ (pointPullback A B _ u v inj relation (yField (W A B)))=m (yField (W A B))
      rw [pointPullback_y,hv,multiplied_value]
      exact multY.symm
  refine ⟨d,constant,composite,?_⟩
  have D := BitEllipticPullbackDegree.degree_comp φ d
  have multDegree : Module.finrank (m).toRingHom.fieldRange T=n^2 :=
    BitEllipticMultiplicationGeneric.degree source two (pos G)
  have veluDegree : Module.finrank (φ).fieldRange T=n :=
    EllipticVeluFunctionField.degree G source two
  rw [composite,multDegree,veluDegree] at D
  apply mul_right_cancel₀ (pos G).ne'
  exact D.symm.trans (pow_two n)

end BitVeluDualFieldDegree

set_option linter.hashCommand false in
#print axioms BitVeluDualFieldDegree.actual
