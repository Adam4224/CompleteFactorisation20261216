module

public import BitVeluScaledEvaluation
public import BitEllipticInputScaledTrace
public import Batteries.Tactic.OpenPrivate
import all BitVeluGenericDual
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. Both characteristic equations for the literal
scaled Vélu composite, with constants equal to the product of the
two finite kernel cardinalities and that product times p. -/
noncomputable section
namespace BitVeluScaledTraceLaws
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup
open EllipticVeluScalarExtension EllipticVeluQuotient EllipticVeluFunctionField EllipticShortFunctionField
open EllipticVeluAbscissa BitEllipticConstantPoints BitEllipticGenericDegree

open private pulled_constant from BitVeluGenericDual
open EllipticVeluInvariance (generic incl)
open private generic_coordinates coordinates_inj from EllipticVeluInvariance
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 55000
set_option maxRecDepth 3500

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [IsAlgClosed K] [Algebra (ZMod p) K]
variable {a b : ZMod p} (G H : AddSubgroup (Points K a b)) [Finite G] [Finite H]
variable (sG : Stable G) (sH : Stable H) (DG : Decoded G sG) (DH : Decoded H sH)
variable (two : (2:K)≠0) (three : (3:K)≠0) (uG : (Nat.card G:K)≠0) (uH : (Nat.card H:K)≠0)
variable (src : (model a b).Δ≠0)
variable (u : Kˣ)
variable (ha : (coefficients G).1=(u:K)^4*(coefficients H).1)
variable (hb : (coefficients G).2=(u:K)^6*(coefficients H).2)
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "j" => incl (p:=p) (K:=K) (a:=a) (b:=b)
local notation "φ" => EllipticVeluFunctionField.pullback (K:=K) (a:=a) (b:=b) H src two
local notation "σ" => BitShortScaleField.pull u ha hb
local notation "g" => generator (K:=K) src
local notation "pm" => EllipticVeluScalarExtension.pointMap (a:=a) (b:=b)
local notation "n" => (Nat.card G*Nat.card H)
attribute [local instance] EllipticVeluInvariance.lowAlgebra
attribute [local irreducible] groundValues
attribute [local instance] BitVeluScaledTraceLaws.tower

local notation "η" => onPoints (L:=T) G H sG sH DG DH two three uG uH src u ha hb
local notation "ξ" => onBase G H sG sH DG DH u ha hb

include two three uG uH src in
theorem actual :
    (∃ t : ℤ,∀ P : Points K a b,ξ (ξ P)-t • ξ P+n • P=0) ∧
    (∃ t : ℤ,∀ P : Points K a b,
      (frob K a b) (ξ ((frob K a b) (ξ P)))-t • ((frob K a b) (ξ P))+(p*n) • P=0) := by
  obtain ⟨d,fixes,degree,coordinatesEq⟩ :=
    BitVeluScaledEvaluation.evaluated G H sG sH DG DH two three uG uH src u ha hb
  exact trace_of_coordinates G H sG sH DG DH two three uG uH src u ha hb d fixes degree coordinatesEq

end BitVeluScaledTraceLaws

set_option linter.hashCommand false in
#print axioms BitVeluScaledTraceLaws.actual
