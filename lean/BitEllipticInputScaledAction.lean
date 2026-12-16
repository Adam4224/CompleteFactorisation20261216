module

public import BitVeluRationalMaps
public import BitShortScaleRational
public import BitEllipticPullbackCharacteristic
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. The scaled quotient and dual commute with coefficient extension and restrict to the actual base action. -/
noncomputable section
namespace BitVeluScaledEvaluation
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup
open EllipticVeluScalarExtension EllipticVeluQuotient EllipticVeluFunctionField EllipticShortFunctionField
open EllipticVeluAbscissa BitEllipticConstantPoints BitEllipticGenericDegree
open EllipticVeluInvariance (generic incl)
open private generic_coordinates coordinates_inj from EllipticVeluInvariance
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 700000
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
include ha in
theorem haGround : coefficient (Prod.fst (groundValues G sG)) K=(u:K)^4*coefficient (Prod.fst (groundValues H sH)) K := by
  simpa only [coefficient,(groundValues_spec G sG).1,(groundValues_spec H sH).1] using ha

include hb in
theorem hbGround : coefficient (Prod.snd (groundValues G sG)) K=(u:K)^6*coefficient (Prod.snd (groundValues H sH)) K := by
  simpa only [coefficient,(groundValues_spec G sG).2,(groundValues_spec H sH).2] using hb

end BitVeluScaledEvaluation

namespace BitVeluScaledTraceLaws
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup
open EllipticVeluScalarExtension EllipticVeluQuotient EllipticVeluFunctionField EllipticShortFunctionField
open EllipticVeluAbscissa BitEllipticConstantPoints BitEllipticGenericDegree
open BitVeluScaledEvaluation (haGround hbGround)
open EllipticVeluInvariance (generic incl)
open private generic_coordinates coordinates_inj from EllipticVeluInvariance
open scoped Classical WeierstrassCurve.Affine
local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _
set_option maxHeartbeats 700000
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
local instance tower : @IsScalarTower (ZMod p) K T
    (inferInstance : Algebra (ZMod p) K).toSMul (inferInstance : Algebra K T).toSMul
    (inferInstance : Algebra (ZMod p) T).toSMul := IsScalarTower.of_algebraMap_eq fun _=>rfl

section Action
variable [Field L] [Algebra (ZMod p) L] [Algebra K L] [IsScalarTower (ZMod p) K L]

abbrev scaling : Points L (groundValues H sH).1 (groundValues H sH).2 ≃+
    Points L (groundValues G sG).1 (groundValues G sG).2 :=
  BitShortScaleRational.scale u (haGround G H sG sH u ha) (hbGround G H sG sH u hb) DH.smooth DG.smooth

def onPoints : Points L a b→+Points L a b :=
  (BitVeluRationalMaps.dual G sG two three uG src DG).comp
    ((scaling G H sG sH DG DH u ha hb).toAddMonoidHom.comp
      (BitVeluRationalMaps.quotient H sH two three uH src))

end Action

def onBase : Points K a b→+Points K a b :=
  (BitVeluPointNaturality.dual G sG DG).comp
    ((scaling G H sG sH DG DH u ha hb).toAddMonoidHom.comp DH.map)

local notation "η" => onPoints (L:=T) G H sG sH DG DH two three uG uH src u ha hb
local notation "ξ" => onBase G H sG sH DG DH u ha hb

theorem compatibility (P : Points K a b) : η (pm j P)=pm j (ξ P) := by
  unfold onPoints onBase
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  let inclusion := ringInclusion (p:=p) (K:=K) (L:=T)
  have identical : j = inclusion := by ext x; rfl
  rw [identical]
  rw [BitVeluRationalMaps.quotient_base H sH two three uH src DH P]
  have fixed (x : K) : inclusion (algebraMap K K x)=algebraMap K T x := rfl
  rw [←BitShortScaleRational.natural u (haGround G H sG sH u ha) (hbGround G H sG sH u hb)
    DH.smooth DG.smooth inclusion fixed,BitVeluRationalMaps.dual_base G sG two three uG src DG]

theorem natural : BitEllipticNaturalCharacteristic.Natural η := by
  intro f fixed P
  unfold onPoints
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  rw [BitVeluRationalMaps.dual_natural G sG two three uG src DG f fixed,
    BitShortScaleRational.natural u (haGround G H sG sH u ha) (hbGround G H sG sH u hb)
      DH.smooth DG.smooth f fixed,
    BitVeluRationalMaps.quotient_natural H sH two three uH src f fixed]

end BitVeluScaledTraceLaws

set_option linter.hashCommand false in
#print axioms BitVeluScaledTraceLaws.natural
