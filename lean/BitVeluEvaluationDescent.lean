module

public import BitVeluGroundMaps
public import BitVeluDualGenericEvaluation
public import BitEllipticRawPointDescent
public import Batteries.Tactic.OpenPrivate
import all BitVeluPointNaturality

@[expose] public section

/-! Astra 6.2. Both geometric point maps preserve rational points in
an arbitrary intermediate field. The quotient uses its raw finite
coordinate sum. The dual uses the checked function-field evaluation
on transcendental points and the original point map on constants. -/
noncomputable section
namespace BitVeluEvaluationDescent
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup
open EllipticVeluAbscissa EllipticVeluScalarExtension EllipticVeluQuotient
open EllipticVeluFunctionField EllipticShortFunctionField BitEllipticConstantPoints
open EllipticFrobeniusDegree
open private cast_coordinates from BitVeluPointNaturality
open BitVeluPointNaturality (castTarget)
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 18000
set_option maxRecDepth 3800

variable {p : ℕ} [Fact p.Prime] {K L M : Type*} [Field K] [Field L] [Field M]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra (ZMod p) M]
variable [IsAlgClosed K] [Algebra K L] [Algebra K M] [Algebra L M]
variable [IsScalarTower (ZMod p) K L] [IsScalarTower (ZMod p) K M] [IsScalarTower (ZMod p) L M]
variable [IsScalarTower K L M] {a b : ZMod p}
variable (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)
local notation "i" => ringInclusion (p:=p) (K:=K) (L:=L)
local notation "j" => ringInclusion (p:=p) (K:=K) (L:=M)
local notation "f" => ringInclusion (p:=p) (K:=L) (L:=M)
local notation "H" => extended G i
local notation "J" => extended G j
local notation "sH" => BitVeluPointNaturality.stable_map G i stable
local notation "sJ" => BitVeluPointNaturality.stable_map G j stable
local notation "B₀" => groundValues G stable
local notation "B₁" => groundValues H sH
local notation "B₂" => groundValues J sJ
abbrev lowerCast : Points L (Prod.fst B₀) (Prod.snd B₀) ≃+ Points L (Prod.fst B₁) (Prod.snd B₁) :=
  castTarget (L:=L) (U:=B₀) (V:=B₁) (BitVeluPointNaturality.ground_eq G i stable)
private abbrev upperCast : Points M (Prod.fst B₀) (Prod.snd B₀) ≃+ Points M (Prod.fst B₂) (Prod.snd B₂) :=
  castTarget (L:=M) (U:=B₀) (V:=B₂) (BitVeluPointNaturality.ground_eq G j stable)
local notation "c₁" => lowerCast (L:=L) G stable
local notation "c₂" => upperCast (M:=M) G stable
local notation "T" => F₀ (a:=a) (b:=b) (K:=K)
attribute [local instance] EllipticVeluInvariance.lowAlgebra
attribute [local irreducible] groundValues

private theorem embedding_comp : (f).comp i=j := by
  apply AlgHom.ext
  exact fun c => (IsScalarTower.algebraMap_apply K L M c).symm

private theorem point_comp {s t : ZMod p} (P : Points K s t) :
    pointMap f (pointMap i P)=pointMap j P := by
  have h : pointMap f (pointMap i P)=pointMap ((f).comp i) P := by
    cases P <;> rfl
  rw [h,embedding_comp]

private theorem kernel_comp : extended H f=J := by
  rw [extended,extended,AddSubgroup.map_map]
  have h : (pointMap f).comp ((pointMap i) : Points K a b→+Points L a b)=pointMap j := by
    exact AddMonoidHom.ext (point_comp (p:=p) (K:=K) (L:=L) (M:=M))
  exact congrArg (fun r=>G.map r) h

theorem raw_transport (U W : AddSubgroup (Points M a b)) [Finite U] [Finite W]
    (same : U=W) (Q : Points M a b) : raw U Q=raw W Q := by
  subst W
  rfl

theorem quotient_descends (E : Decoded J sJ) (P : Points L a b) :
    ∃ V : Points L (Prod.fst B₀) (Prod.snd B₀),pointMap f V=
      BitVeluGroundMaps.quotient G stable j E (pointMap f P) := by
  let q := pointMap (a:=a) (b:=b) f P
  apply BitEllipticRawPointDescent.descends (a:=Prod.fst B₀) (b:=Prod.snd B₀) f
    (BitVeluGroundMaps.quotient G stable j E q) (raw H P)
  exact (BitVeluGroundMaps.coordinates_quotient G stable j E q).trans
    ((raw_transport J (extended H f) (kernel_comp (L:=L) (M:=M) G).symm q).trans
      (BitVeluPointNaturality.raw_map H f P))

private theorem target_coordinates (P : Points L (Prod.fst B₀) (Prod.snd B₀)) :
    coordinates (c₂ (pointMap f P))=(coordinates (c₁ P)).map f := by
  unfold upperCast lowerCast
  rw [cast_coordinates,cast_coordinates,coordinates_map]

private theorem target_x (P : Points L (Prod.fst B₀) (Prod.snd B₀)) :
    pointX (c₂ (pointMap f P))=f (pointX (c₁ P)) := by
  refine (congrArg xCoord (target_coordinates G stable P)).trans ?_
  change xCoord ((coordinates (c₁ P)).map f)=f (xCoord (coordinates (c₁ P)))
  cases coordinates (c₁ P) <;> simp only [xCoord,RawPoint.map,map_zero]

private theorem target_y (P : Points L (Prod.fst B₀) (Prod.snd B₀)) :
    pointY (c₂ (pointMap f P))=f (pointY (c₁ P)) := by
  refine (congrArg yCoord (target_coordinates G stable P)).trans ?_
  change yCoord ((coordinates (c₁ P)).map f)=f (yCoord (coordinates (c₁ P)))
  cases coordinates (c₁ P) <;> simp only [yCoord,RawPoint.map,map_zero]

abbrev nonconstant (P : Points L (Prod.fst B₀) (Prod.snd B₀)) : Prop :=
  ∀ c : K, pointX (K:=L) (a:=Prod.fst B₁) (b:=Prod.snd B₁) (c₁ P)≠algebraMap K L c
private abbrev upperPoint (P : Points L (Prod.fst B₀) (Prod.snd B₀)) :
    Points M (Prod.fst B₂) (Prod.snd B₂) := c₂ (pointMap (a:=Prod.fst B₀) (b:=Prod.snd B₀) f P)
local notation "upPoint" => upperPoint (L:=L) (M:=M) G stable

private theorem extends_transcendental (P : Points L (Prod.fst B₀) (Prod.snd B₀))
    (transcendental : nonconstant (L:=L) G stable P) (c : K) :
    pointX (K:=M) (a:=Prod.fst B₂) (b:=Prod.snd B₂) (upPoint P)≠algebraMap K M c := by
  unfold upperPoint
  rw [target_x (L:=L) (M:=M) G stable,IsScalarTower.algebraMap_apply K L M]
  exact fun h=>transcendental c ((f).injective h)

private theorem evaluation (P : Points L (Prod.fst B₀) (Prod.snd B₀)) (transcendental : nonconstant (L:=L) G stable P) :
    BitVeluDualGenericEvaluation.evaluate (L:=M) G stable (upPoint P) (extends_transcendental (L:=L) (M:=M) G stable P transcendental)=
      (f).toRingHom.comp (BitVeluDualGenericEvaluation.evaluate (L:=L) G stable (c₁ P) transcendental) := by
  refine EllipticShortFunctionField.ext_xy (coefficients G).1 (coefficients G).2 ?_ ?_ ?_
  · intro c
    unfold BitVeluDualGenericEvaluation.evaluate
    rw [RingHom.comp_apply,pointPullback_constant,pointPullback_constant]
    exact IsScalarTower.algebraMap_apply K L M c
  · unfold BitVeluDualGenericEvaluation.evaluate
    rw [RingHom.comp_apply,pointPullback_x,pointPullback_x]
    exact target_x G stable P
  · unfold BitVeluDualGenericEvaluation.evaluate
    rw [RingHom.comp_apply,pointPullback_y,pointPullback_y]
    exact target_y G stable P

private theorem descends_transcendental (E : Decoded J sJ) (P : Points L (Prod.fst B₀) (Prod.snd B₀))
    (transcendental : nonconstant (L:=L) G stable P) (source : (model a b).Δ≠0) (two : (2:K)≠0)
    (positive : 0<Nat.card G) (d : T→+*F₁ G) (composition :
      (EllipticVeluFunctionField.pullback G source two).comp d=(BitEllipticMultiplicationGeneric.pullback source two positive).toRingHom) :
    ∃ R : Points L a b,pointMap (a:=a) (b:=b) f R=BitVeluGroundMaps.dual G stable j E (pointMap (a:=Prod.fst B₀) (b:=Prod.snd B₀) f P) := by
  let ev := BitVeluDualGenericEvaluation.evaluate G stable (c₁ P) transcendental
  apply BitEllipticRawPointDescent.descends f _
    (RawPoint.affine (ev (d (xField (C₀ (a:=a) (b:=b) (K:=K)))))
      (ev (d (yField (C₀ (a:=a) (b:=b) (K:=K))))))
  change coordinates (BitVeluPointNaturality.dual J sJ E (upPoint P))=_
  rw [BitVeluDualGenericEvaluation.actual (L:=M) G stable (upPoint P)
    (extends_transcendental (L:=L) (M:=M) G stable P transcendental) source two E positive d composition,
    evaluation (L:=L) (M:=M) G stable P transcendental]
  rfl

theorem dual_descends (E : Decoded J sJ) (P : Points L (Prod.fst B₀) (Prod.snd B₀))
    (source : (model a b).Δ≠0) (two : (2:K)≠0) (positive : 0<Nat.card G)
    (D₀ : Decoded G stable) (d : T→+*F₁ G) (composition :
      (EllipticVeluFunctionField.pullback G source two).comp d=(BitEllipticMultiplicationGeneric.pullback source two positive).toRingHom) :
    ∃ R : Points L a b,pointMap (a:=a) (b:=b) f R=BitVeluGroundMaps.dual G stable j E (pointMap (a:=Prod.fst B₀) (b:=Prod.snd B₀) f P) := by
  by_cases h : ∀ c : K,pointX (K:=L) (a:=Prod.fst B₁) (b:=Prod.snd B₁) (c₁ P)≠algebraMap K L c
  · exact descends_transcendental (L:=L) (M:=M) G stable E P h source two positive d composition
  push_neg at h
  obtain ⟨x,hx⟩ := h
  have same : pointX (c₁ P)=pointX P := congrArg xCoord (cast_coordinates _ P)
  rw [same] at hx
  obtain ⟨Q,hQ⟩ := from_x D₀.smooth x hx
  refine ⟨pointMap i (BitVeluPointNaturality.dual G stable D₀ Q),?_⟩
  rw [←hQ,point_comp,point_comp]
  exact (BitVeluPointNaturality.dual_map G j stable D₀ E Q).symm

end BitVeluEvaluationDescent

set_option linter.hashCommand false in
#print axioms BitVeluEvaluationDescent.quotient_descends
set_option linter.hashCommand false in
#print axioms BitVeluEvaluationDescent.dual_descends
