module

public import BitVeluRationalCoordinates
public import BitEllipticInputScaledAction
public import Batteries.Tactic.OpenPrivate
import all BitVeluGenericDual
import all BitVeluPointNaturality
import all EllipticShortTranslations
import all EllipticVeluInvariance
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. For a literal scaled pair of Vélu quotients, the
rational generic composite is read by the product pullback
Vélu, scaling, dual. This includes the degree computation on the
actual function fields. -/
noncomputable section
namespace BitVeluScaledEvaluation
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup
open EllipticVeluScalarExtension EllipticVeluQuotient EllipticVeluFunctionField EllipticShortFunctionField
open EllipticVeluAbscissa BitEllipticConstantPoints
open EllipticFrobeniusDegree
open private cast_coordinates from BitVeluPointNaturality
open BitVeluPointNaturality (castTarget)
open BitShortScaleRational (unitL)
open private pulled_constant from BitVeluGenericDual
open private gx_not_constant from EllipticShortTranslations
open EllipticVeluInvariance (generic)
open private generic_coordinates from EllipticVeluInvariance
open private equation_of_point from EllipticVeluOrdinate
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 3700

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [IsAlgClosed K] [Algebra (ZMod p) K]
variable {a b : ZMod p} (G H : AddSubgroup (Points K a b)) [Finite G] [Finite H]
variable (sG : Stable G) (sH : Stable H) (DG : Decoded G sG) (DH : Decoded H sH)
variable (two : (2:K)≠0) (three : (3:K)≠0) (uG : (Nat.card G:K)≠0) (uH : (Nat.card H:K)≠0)
variable (src : (model a b).Δ≠0)
variable (scaleUnit : Kˣ)
variable (ha : (coefficients G).1=(scaleUnit:K)^4*(coefficients H).1)
variable (hb : (coefficients G).2=(scaleUnit:K)^6*(coefficients H).2)
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "j" => ringInclusion (p:=p) (K:=K) (L:=T)
local notation "X₀" => xField (W A B)
local notation "Y₀" => yField (W A B)
local notation "φ" => EllipticVeluFunctionField.pullback (K:=K) (a:=a) (b:=b) H src two
local notation "σ" => BitShortScaleField.pull scaleUnit ha hb
local notation "G₀" => groundValues G sG
local notation "H₀" => groundValues H sH
local notation "G₁" => groundValues (extended G j)
  (BitVeluPointNaturality.stable_map G j sG)
attribute [local irreducible] groundValues
attribute [local instance] EllipticVeluInvariance.lowAlgebra
local instance tower : @IsScalarTower (ZMod p) K T
    (inferInstance : Algebra (ZMod p) K).toSMul (inferInstance : Algebra K T).toSMul
    (inferInstance : Algebra (ZMod p) T).toSMul := IsScalarTower.of_algebraMap_eq fun _=>rfl

abbrev midPoint : Points T (Prod.fst G₀) (Prod.snd G₀) :=
  BitShortScaleRational.scale scaleUnit (haGround G H sG sH scaleUnit ha)
    (hbGround G H sG sH scaleUnit hb) DH.smooth DG.smooth
    (BitVeluRationalMaps.quotient H sH two three uH src (generic (K:=K) src))

private theorem generic_nonconstant (c : K) : pointX (generic (K:=K) src)≠algebraMap K T c := by
  have e := congrArg xCoord (generic_coordinates (K:=K) src)
  change pointX (generic (K:=K) src)=X₀ at e
  rw [e]
  exact gx_not_constant A B c

private theorem generic_eval :
    BitEllipticRationalPointPullback.pull (generic (K:=K) src) (generic_nonconstant src)=RingHom.id T := by
  refine BitEllipticConstantPoints.ring_ext ?_ ?_ ?_
  · exact BitEllipticRationalPointPullback.constant _ _
  · rw [BitEllipticRationalPointPullback.x]
    exact congrArg xCoord (generic_coordinates (K:=K) src)
  · rw [BitEllipticRationalPointPullback.y]
    exact congrArg yCoord (generic_coordinates (K:=K) src)

private theorem scaled_coordinates :
    coordinates (midPoint G H sG sH DG DH two three uH src scaleUnit ha hb)=
      RawPoint.affine ((φ).comp σ (xField (C₁ G))) ((φ).comp σ (yField (C₁ G))) := by
  rw [midPoint,BitShortScaleRational.coordinates_scale,BitVeluRationalCoordinates.quotient_coordinate,
    BitVeluGenericEvaluation.evaluated H two _ (generic_nonconstant src), generic_eval src]
  simp only [EllipticShortPointScaling.scaleCoords,RingHom.id_apply,RingHom.comp_apply]
  rw [BitShortScaleField.abscissa,BitShortScaleField.ordinate,map_mul,map_mul,
    pulled_constant,pulled_constant,EllipticVeluFunctionField.pullback_x,
    EllipticVeluFunctionField.pullback_y]
  simp only [map_pow,unitL,Units.coe_map,RingHom.toMonoidHom_eq_coe]
  rfl

local notation "M₁" => midPoint G H sG sH DG DH two three uH src scaleUnit ha hb
local notation "M₂" => castTarget (L:=T) (U:=G₀) (V:=G₁)
  (BitVeluPointNaturality.ground_eq G j sG) M₁

private theorem mid_coordinates :
    coordinates M₂=RawPoint.affine ((φ).comp σ (xField (C₁ G))) ((φ).comp σ (yField (C₁ G))) := by
  rw [cast_coordinates,scaled_coordinates]

private theorem mid_transcendental (c : K) :
    pointX (K:=T) (a:=Prod.fst G₁) (b:=Prod.snd G₁) M₂≠algebraMap K T c := by
  have e := congrArg xCoord (mid_coordinates G H sG sH DG DH two three uH src scaleUnit ha hb)
  change pointX M₂=(φ).comp σ (xField (C₁ G)) at e
  rw [e]
  intro given
  have fixed : (φ).comp σ (algebraMap K (F₁ G) c)=algebraMap K T c := by
    rw [RingHom.comp_apply,BitShortScaleField.constants,pulled_constant]
  rw [←fixed] at given
  have constantX := ((φ).comp σ).injective given
  exact gx_not_constant (coefficients G).1 (coefficients G).2 c constantX

private theorem evaluate_mid :
    BitVeluDualGenericEvaluation.evaluate G sG M₂
      (mid_transcendental G H sG sH DG DH two three uH src scaleUnit ha hb)=(φ).comp σ := by
  refine EllipticShortFunctionField.ext_xy (coefficients G).1 (coefficients G).2 ?_ ?_ ?_
  · intro c
    unfold BitVeluDualGenericEvaluation.evaluate
    rw [pointPullback_constant]
    have e : constantField (C₁ G) c=algebraMap K (F₁ G) c :=
      (IsScalarTower.algebraMap_apply K (C₁ G).CoordinateRing (F₁ G) c).symm
    rw [e,RingHom.comp_apply,BitShortScaleField.constants,pulled_constant]
  · unfold BitVeluDualGenericEvaluation.evaluate
    rw [pointPullback_x]
    exact congrArg xCoord (mid_coordinates G H sG sH DG DH two three uH src scaleUnit ha hb)
  · unfold BitVeluDualGenericEvaluation.evaluate
    rw [pointPullback_y]
    exact congrArg yCoord (mid_coordinates G H sG sH DG DH two three uH src scaleUnit ha hb)

/-- Actual endpoint coordinates of one literal composite, together
with its exact pullback factors and the degree of the two isogenies. -/
theorem evaluated :
    ∃ d : T→+*F₁ G,
      (∀ c : K,d (algebraMap K T c)=algebraMap K (F₁ G) c) ∧
      Module.finrank (((φ).comp σ).comp d).fieldRange T=Nat.card G*Nat.card H ∧
      coordinates (BitVeluRationalMaps.dual G sG two three uG src DG M₁)=
        RawPoint.affine (((φ).comp σ).comp d X₀) (((φ).comp σ).comp d Y₀) := by
  obtain ⟨d,fixes,composes,deg⟩ := BitVeluDualFieldDegree.actual G src two
  letI : Nonempty G := ⟨0⟩
  have pos : 0<Nat.card G := Nat.card_pos
  have onto : Function.Surjective σ := (BitShortScaleField.equiv scaleUnit ha hb).surjective
  have same : ((φ).comp σ).fieldRange=(φ).fieldRange := by
    ext z
    simp only [RingHom.mem_fieldRange]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨σ y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,hx⟩ := onto y
      exact ⟨x,congrArg (φ) hx⟩
  refine ⟨d,fixes,?_,?_⟩
  · have scalingDegree := congrArg (fun E : Subfield T => Module.finrank E T) same
    exact (BitEllipticPullbackDegree.degree_comp ((φ).comp σ) d).trans
      (congrArg₂ Nat.mul deg (scalingDegree.trans (EllipticVeluFunctionField.degree H src two)))
  · rw [BitVeluRationalCoordinates.dual_coordinate G sG two three uG src DG pos M₁
      (mid_transcendental G H sG sH DG DH two three uH src scaleUnit ha hb) d composes,
      evaluate_mid G H sG sH DG DH two three uH src scaleUnit ha hb]
    rfl

end BitVeluScaledEvaluation

set_option linter.hashCommand false in
#print axioms BitVeluScaledEvaluation.evaluated
