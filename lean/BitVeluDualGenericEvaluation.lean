module

public import BitVeluDualFieldDegree
public import BitVeluGenericEvaluation
public import BitVeluPointNaturality
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluInvariance
import all EllipticVeluOrdinate

@[expose] public section

/-! Astra 6.2. On a transcendental point, evaluation of the
descended function-field dual gives the actual canonical point dual.
A quotient preimage is transcendental, and the two evaluations then
compose to the literal multiplication map. -/
noncomputable section
namespace BitVeluDualGenericEvaluation
open GuardedEllipticArithmetic EllipticVeluDescent EllipticVeluAbscissa EllipticFrobeniusGroup
open EllipticShortFunctionField EllipticFrobeniusDegree EllipticVeluFunctionField
open EllipticVeluScalarExtension EllipticVeluQuotient BitEllipticConstantPoints
open private equation_of_point from EllipticVeluOrdinate
open EllipticVeluInvariance (generic)
open private generic_coordinates from EllipticVeluInvariance
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 75000
set_option maxRecDepth 3000

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [IsAlgClosed K]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra K L] [IsScalarTower (ZMod p) K L]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)
local notation "T" => F₀ (a:=a) (b:=b) (K:=K)
local notation "A" => Prod.fst (coefficients G)
local notation "B" => Prod.snd (coefficients G)
abbrev kernel : AddSubgroup (Points L a b) :=
  extended G (ringInclusion (p:=p) (K:=K) (L:=L))

abbrev stableKernel : Stable (kernel (L:=L) G) :=
  BitVeluPointNaturality.stable_map G (ringInclusion (p:=p) (K:=K) (L:=L)) stable

abbrev targetPair : ZMod p×ZMod p :=
  groundValues (kernel (L:=L) G) (stableKernel (L:=L) G stable)

abbrev TargetPoint :=
  Points L (targetPair (L:=L) G stable).1 (targetPair (L:=L) G stable).2

local notation "j" => ringInclusion (p:=p) (K:=K) (L:=L)
local notation "H" => kernel (L:=L) G
local notation "sH" => stableKernel (L:=L) G stable
local notation "M₁" => targetPair (L:=L) G stable
attribute [local instance] EllipticVeluInvariance.lowAlgebra

private theorem target_a :
    coefficient (Prod.fst M₁) L=algebraMap K L A := by
  have e := congrArg Prod.fst (BitVeluPointNaturality.ground_eq G j stable)
  change algebraMap (ZMod p) L (Prod.fst M₁)=_
  rw [←e,IsScalarTower.algebraMap_apply (ZMod p) K L,(groundValues_spec G stable).1]

private theorem target_b :
    coefficient (Prod.snd M₁) L=algebraMap K L B := by
  have e := congrArg Prod.snd (BitVeluPointNaturality.ground_eq G j stable)
  change algebraMap (ZMod p) L (Prod.snd M₁)=_
  rw [←e,IsScalarTower.algebraMap_apply (ZMod p) K L,(groundValues_spec G stable).2]

variable (Q : TargetPoint (L:=L) G stable) (nonconstant : ∀ c : K, pointX Q ≠ algebraMap K L c)

include nonconstant in
private theorem target_live : Q≠0 := by
  intro h
  apply nonconstant 0
  rw [h,map_zero]
  rfl

include nonconstant in
theorem equation :
    pointY Q^2=pointX Q^3+algebraMap K L A*pointX Q+algebraMap K L B := by
  rw [←target_a G stable,←target_b G stable]
  exact equation_of_point (target_live G stable Q nonconstant)

def evaluate : F₁ G→+*L :=
  pointPullback A B (algebraMap K L) (pointX Q) (pointY Q)
    (BitEllipticRationalPointPullback.evaluate_injective _ nonconstant) (equation G stable Q nonconstant)

local notation "evQ" => evaluate G stable Q nonconstant

variable (source : (model a b).Δ≠0) (two : (2:K)≠0) (D : Decoded (kernel (L:=L) G) (stableKernel (L:=L) G stable))
local notation "φ" => EllipticVeluFunctionField.pullback (K:=K) (a:=a) (b:=b) G source two

include nonconstant source in
private theorem preimage_nonconstant (P : Points L a b) (hP : D.map P=Q) (c : K) :
    pointX P≠algebraMap K L c := by
  intro h
  obtain ⟨V,hV⟩ := from_x source c h
  have e : coordinates Q=(raw G V).map j := by
    rw [←hP,D.coordinate,←hV,BitVeluPointNaturality.raw_map]
  have hx := congrArg xCoord e
  have cx : xCoord ((raw G V).map j)=algebraMap K L (xCoord (raw G V)) := by
    cases raw G V <;> simp only [xCoord,RawPoint.map,map_zero]
    rfl
  exact nonconstant (xCoord (raw G V)) (hx.trans cx)

private theorem compose_evaluation (P : Points L a b) (hP : D.map P=Q) :
    evQ=(BitEllipticRationalPointPullback.pull P
      (preimage_nonconstant G stable Q nonconstant source D P hP)).comp φ := by
  let tp := preimage_nonconstant G stable Q nonconstant source D P hP
  let evP := BitEllipticRationalPointPullback.pull P tp
  have image : coordinates Q=raw H P := by rw [←hP,D.coordinate]
  refine EllipticShortFunctionField.ext_xy A B ?_ ?_ ?_
  · intro c
    change evQ (constantField (C₁ G) c)=evP (φ (constantField (C₁ G) c))
    rw [pullback_constant]
    have base : constantField (C₀ (a:=a) (b:=b) (K:=K)) c=algebraMap K T c :=
      (IsScalarTower.algebraMap_apply K (C₀ (a:=a) (b:=b) (K:=K)).CoordinateRing T c).symm
    rw [base,BitEllipticRationalPointPullback.constant P tp c]
    exact pointPullback_constant A B _ _ _ _ _ c
  · change evQ (xField (C₁ G))=evP (φ (xField (C₁ G)))
    rw [pullback_x]
    calc
      _ = pointX Q := pointPullback_x A B _ _ _ _ _
      _ = xCoord (raw H P) := congrArg xCoord image
      _ = _ := BitVeluGenericEvaluation.x_raw G two P tp
  · change evQ (yField (C₁ G))=evP (φ (yField (C₁ G)))
    rw [EllipticVeluFunctionField.pullback_y]
    calc
      _ = pointY Q := pointPullback_y A B _ _ _ _ _
      _ = yCoord (raw H P) := congrArg yCoord image
      _ = _ := BitVeluGenericEvaluation.y_raw G two P tp

local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

variable (positive : 0<Nat.card G)
local notation "m" => BitEllipticMultiplicationGeneric.pullback (K:=K) (a:=a) (b:=b) source two positive

theorem actual (dualPull : T→+*F₁ G) (composition : (φ).comp dualPull=(m).toRingHom) :
    coordinates (BitVeluPointNaturality.dual H sH D Q)=
      RawPoint.affine (evQ (dualPull (xField (C₀ (a:=a) (b:=b) (K:=K)))))
        (evQ (dualPull (yField (C₀ (a:=a) (b:=b) (K:=K))))) := by
  obtain ⟨P,hP⟩ := D.onto Q
  let tp := preimage_nonconstant G stable Q nonconstant source D P hP
  let evP := BitEllipticRationalPointPullback.asAlgHom P tp
  let g := generic (K:=K) source
  have isEval : evQ=evP.toRingHom.comp φ :=
    compose_evaluation G stable Q nonconstant source two D P hP
  have pairEq (c : T) : evQ (dualPull c)=evP (m c) := by
    have e := DFunLike.congr_fun isEval (dualPull c)
    have u := DFunLike.congr_fun composition c
    change φ (dualPull c)=m c at u
    change evQ (dualPull c)=evP (φ (dualPull c)) at e
    rwa [u] at e
  have mult : pointMap evP (pointMap m g)=(Nat.card G) • P := by
    rw [BitEllipticMultiplicationGeneric.on_generic source two positive,map_nsmul,
      BitEllipticRationalPointPullback.generic_maps P tp source]
  have card : Nat.card H=Nat.card G := Nat.card_congr (subgroupMap G j).toEquiv.symm
  have dual : BitVeluPointNaturality.dual H sH D Q=(Nat.card G) • P := by
    rw [←hP]
    unfold BitVeluPointNaturality.dual
    rw [EllipticVeluPointDual.descend_left,card]
  rw [dual,←mult,coordinates_map,coordinates_map,generic_coordinates]
  change RawPoint.affine (evP (m _)) (evP (m _))=_
  rw [←pairEq,←pairEq]

end BitVeluDualGenericEvaluation

set_option linter.hashCommand false in
#print axioms BitVeluDualGenericEvaluation.actual
