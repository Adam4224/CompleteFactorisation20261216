module

public import BitVeluEvaluationDescent
public import BitEllipticPointClosure
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Astra 6.2. Actual quotient and dual maps on points of an arbitrary
coefficient extension. Their geometric definitions descend to the
field itself and commute with all coefficient-preserving embeddings. -/
noncomputable section
namespace BitVeluRationalMaps
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup
open EllipticVeluScalarExtension EllipticVeluQuotient EllipticVeluFunctionField
open BitEllipticConstantPoints BitEllipticPointClosure
open BitVeluPointNaturality (castTarget)
open scoped Classical WeierstrassCurve.Affine
attribute [local instance] EllipticVeluInvariance.lowAlgebra
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 35000
set_option maxRecDepth 3800

variable {p : ℕ} [Fact p.Prime] {K L M : Type*} [Field K] [Field L] [Field M]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra (ZMod p) M]
variable [IsAlgClosed K] [Algebra K L] [Algebra K M]
variable [IsScalarTower (ZMod p) K L] [IsScalarTower (ZMod p) K M] {a b : ZMod p}
variable (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)
variable (two : (2:K)≠0) (three : (3:K)≠0) (unit : (Nat.card G:K)≠0)
variable (source : (model a b).Δ≠0)
variable (D₀ : Decoded G stable)
local notation "B₀" => groundValues G stable

abbrev toClosure (L : Type*) [Field L] [Algebra (ZMod p) L]
    [Algebra K L] [IsScalarTower (ZMod p) K L] :
    K→ₐ[ZMod p]AlgebraicClosure L := ringInclusion

local notation "J" => toClosure (p:=p) (K:=K) L
local notation "H" => toClosure (p:=p) (K:=K) M

def GQ :
    Points (AlgebraicClosure L) a b→+Points (AlgebraicClosure L) (Prod.fst B₀) (Prod.snd B₀) :=
  BitVeluGroundMaps.quotient G stable J (BitVeluGroundMaps.native G stable J two three unit source)

def GD :
    Points (AlgebraicClosure L) (Prod.fst B₀) (Prod.snd B₀)→+Points (AlgebraicClosure L) a b :=
  BitVeluGroundMaps.dual G stable J (BitVeluGroundMaps.native G stable J two three unit source)

def quotient : Points L a b→+Points L (Prod.fst B₀) (Prod.snd B₀) :=
  descend (GQ G stable two three unit source) (fun P=>
    BitVeluEvaluationDescent.quotient_descends G stable
      (BitVeluGroundMaps.native G stable J two three unit source) P)

def dual : Points L (Prod.fst B₀) (Prod.snd B₀)→+Points L a b :=
  descend (GD G stable two three unit source) (fun P=>by
    letI : Nonempty G := ⟨0⟩
    have pos : 0<Nat.card G := Nat.card_pos
    obtain ⟨map,_,compose,_⟩ := BitVeluDualFieldDegree.actual G source two
    exact BitVeluEvaluationDescent.dual_descends G stable
      (BitVeluGroundMaps.native G stable J two three unit source) P source two pos D₀ map compose)

theorem quotient_base (P : Points K a b) :
    quotient G stable two three unit source (pointMap (a:=a) (b:=b) (ringInclusion (p:=p) (K:=K) (L:=L)) P)=
      pointMap (a:=Prod.fst B₀) (b:=Prod.snd B₀) (ringInclusion (p:=p) (K:=K) (L:=L)) (D₀.map P) := by
  apply BitEllipticGenericDegree.pointMap_injective (close L)
  erw [quotient,reads_back,←map_comp,←map_comp]
  change GQ G stable two three unit source (pointMap J P)=pointMap J (D₀.map P)
  unfold GQ BitVeluGroundMaps.quotient
  change (castTarget (BitVeluPointNaturality.ground_eq G J stable)).symm
    ((BitVeluGroundMaps.native G stable J two three unit source).map (pointMap J P))=_
  rw [BitVeluPointNaturality.decoded_map G J stable D₀,AddEquiv.symm_apply_apply]

theorem dual_base (P : Points K (Prod.fst B₀) (Prod.snd B₀)) :
    dual G stable two three unit source D₀ (pointMap (a:=Prod.fst B₀) (b:=Prod.snd B₀)
      (ringInclusion (p:=p) (K:=K) (L:=L)) P)=
      pointMap (a:=a) (b:=b) (ringInclusion (p:=p) (K:=K) (L:=L)) (BitVeluPointNaturality.dual G stable D₀ P) := by
  apply BitEllipticGenericDegree.pointMap_injective (close L)
  rw [dual,reads_back,←map_comp,←map_comp]
  change GD G stable two three unit source (pointMap J P)=pointMap J (BitVeluPointNaturality.dual G stable D₀ P)
  exact BitVeluPointNaturality.dual_map G J stable D₀ _ P

variable (f : L→ₐ[ZMod p]M)
variable (preserves : ∀ x : K,f (algebraMap K L x)=algebraMap K M x)

include preserves in
private theorem square (g : AlgebraicClosure L→ₐ[ZMod p]AlgebraicClosure M)
    (e : g.comp (close L)=(close M).comp f) : g.comp J=H := by
  apply AlgHom.ext
  intro c
  have h := DFunLike.congr_fun e (algebraMap K L c)
  change g (J c)=close (p:=p) M (f (algebraMap K L c)) at h
  exact h.trans (congrArg (close (p:=p) M) (preserves c))

include preserves in
theorem quotient_natural (P : Points L a b) :
    pointMap (a:=Prod.fst B₀) (b:=Prod.snd B₀) f (quotient G stable two three unit source P)=
      quotient G stable two three unit source (pointMap (a:=a) (b:=b) f P) := by
  unfold quotient
  apply BitEllipticPointClosure.natural
  intro g e R
  exact BitVeluGroundMaps.quotient_natural G stable J _ H g (square f preserves g e) _ R

include preserves in
theorem dual_natural (P : Points L (Prod.fst B₀) (Prod.snd B₀)) :
    pointMap (a:=a) (b:=b) f (dual G stable two three unit source D₀ P)=
      dual G stable two three unit source D₀ (pointMap (a:=Prod.fst B₀) (b:=Prod.snd B₀) f P) := by
  unfold dual
  apply BitEllipticPointClosure.natural
  intro g e R
  exact BitVeluGroundMaps.dual_natural G stable J _ H g (square f preserves g e) _ R

end BitVeluRationalMaps

set_option linter.hashCommand false in
#print axioms BitVeluRationalMaps.quotient_natural
set_option linter.hashCommand false in
#print axioms BitVeluRationalMaps.dual_natural
