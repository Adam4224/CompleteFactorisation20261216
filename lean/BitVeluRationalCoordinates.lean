module

public import BitVeluRationalMaps
public import Batteries.Tactic.OpenPrivate
import all BitVeluEvaluationDescent
import all BitVeluRationalMaps

@[expose] public section

/-! Astra 6.2. The actual rational quotient is read by the finite raw
sum, and the actual rational dual is read at a transcendental point
by the same function-field homomorphism as its geometric lift. -/
noncomputable section
namespace BitVeluRationalCoordinates
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup
open EllipticVeluScalarExtension EllipticVeluQuotient EllipticVeluFunctionField EllipticShortFunctionField
open EllipticFrobeniusDegree EllipticVeluAbscissa
open BitEllipticConstantPoints BitEllipticPointClosure BitVeluRationalMaps
open BitVeluEvaluationDescent (lowerCast nonconstant)
open private kernel_comp upperPoint extends_transcendental evaluation
  from BitVeluEvaluationDescent
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 3500

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] [IsAlgClosed K] [Algebra K L]
variable [IsScalarTower (ZMod p) K L] {a b : ZMod p}
variable (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)
variable (two : (2:K)≠0) (three : (3:K)≠0) (unit : (Nat.card G:K)≠0)
variable (source : (model a b).Δ≠0)
local notation "i" => ringInclusion (p:=p) (K:=K) (L:=L)
local notation "j" => toClosure (p:=p) (K:=K) L
local notation "ι" => close (p:=p) L
local notation "H" => extended G i
local notation "J" => extended G j
local notation "sH" => BitVeluPointNaturality.stable_map G i stable
local notation "sJ" => BitVeluPointNaturality.stable_map G j stable
local notation "B₀" => groundValues G stable
local notation "c₁" => lowerCast (L:=L) G stable
local notation "ω" => BitVeluGroundMaps.native G stable j two three unit source
attribute [local irreducible] groundValues

private theorem raw_inj (f : L→ₐ[ZMod p]AlgebraicClosure L) :
    Function.Injective fun R : RawPoint L=>R.map f := by
  intro S U e
  cases S <;> cases U
  · rfl
  · cases e
  · cases e
  · simp only [RawPoint.map,RawPoint.affine.injEq] at e ⊢
    exact ⟨f.injective e.1,f.injective e.2⟩

theorem quotient_coordinate (P : Points L a b) :
    coordinates (BitVeluRationalMaps.quotient G stable two three unit source P)=raw H P := by
  apply raw_inj (p:=p) (L:=L) ι
  change (coordinates (BitVeluRationalMaps.quotient G stable two three unit source P)).map ι =
    (raw H P).map ι
  erw [←coordinates_map ι,BitVeluRationalMaps.quotient,reads_back]
  let Q := pointMap (a:=a) (b:=b) ι P
  change coordinates (BitVeluGroundMaps.quotient G stable j ω Q)=(raw H P).map ι
  exact (BitVeluGroundMaps.coordinates_quotient G stable j ω Q).trans
    ((BitVeluEvaluationDescent.raw_transport J (extended H ι)
      (kernel_comp (L:=L) (M:=AlgebraicClosure L) G).symm Q).trans
      (BitVeluPointNaturality.raw_map H ι P))

local notation "φ" => EllipticVeluFunctionField.pullback (K:=K) (a:=a) (b:=b) G source two
attribute [local instance] EllipticVeluInvariance.lowAlgebra
local notation "m" => BitEllipticMultiplicationGeneric.pullback
  (K:=K) (a:=a) (b:=b) (n:=Nat.card G) source two
local notation "V" => upperPoint (L:=L) (M:=AlgebraicClosure L) G stable
local notation "evalAt" => BitVeluDualGenericEvaluation.evaluate (L:=L) G stable
local notation "X₀" => xField (C₀ (a:=a) (b:=b) (K:=K))
local notation "Y₀" => yField (C₀ (a:=a) (b:=b) (K:=K))

theorem dual_coordinate (D₀ : Decoded G stable) (positive : 0<Nat.card G)
    (P : Points L (Prod.fst B₀) (Prod.snd B₀))
    (transcendental : nonconstant (L:=L) G stable P)
    (d : F₀ (a:=a) (b:=b) (K:=K)→+*F₁ G) (composes : (φ).comp d=(m positive).toRingHom) :
    coordinates (BitVeluRationalMaps.dual G stable two three unit source D₀ P)=
      RawPoint.affine (evalAt (c₁ P) transcendental (d X₀))
        (evalAt (c₁ P) transcendental (d Y₀)) := by
  apply raw_inj (p:=p) (L:=L) ι
  change (coordinates (BitVeluRationalMaps.dual G stable two three unit source D₀ P)).map ι =
    (RawPoint.affine (evalAt (c₁ P) transcendental (d X₀))
      (evalAt (c₁ P) transcendental (d Y₀))).map ι
  rw [←coordinates_map ι,BitVeluRationalMaps.dual,reads_back]
  change coordinates (BitVeluPointNaturality.dual J sJ ω (V P))=_
  rw [BitVeluDualGenericEvaluation.actual (L:=AlgebraicClosure L) G stable (V P)
    (extends_transcendental (L:=L) (M:=AlgebraicClosure L) G stable P transcendental)
    source two ω positive d composes,
    evaluation (L:=L) (M:=AlgebraicClosure L) G stable P transcendental]
  rfl

end BitVeluRationalCoordinates

set_option linter.hashCommand false in
#print axioms BitVeluRationalCoordinates.quotient_coordinate
set_option linter.hashCommand false in
#print axioms BitVeluRationalCoordinates.dual_coordinate
