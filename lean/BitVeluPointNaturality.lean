module

public import BitVeluAdditive
public import EllipticVeluPointDual
public import BitEllipticGenericDegree
public import Batteries.Tactic.OpenPrivate
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. The actual quotient and its cardinality dual commute
with a coefficient-field embedding, including on the kernel and
at infinity. The chosen ground coefficients agree because their
embedded finite sums agree. -/
noncomputable section
namespace BitVeluPointNaturality
open GuardedEllipticArithmetic EllipticVeluDescent EllipticFrobeniusGroup
open EllipticVeluScalarExtension EllipticVeluQuotient
open private coordinates_inj from EllipticVeluInvariance
open scoped BigOperators Classical WeierstrassCurve.Affine
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] {a b : ZMod p}
variable (G : AddSubgroup (Points K a b)) [Finite G] (f : K→ₐ[ZMod p]L)
local notation "H" => extended G f
local notation "κ" => subgroupMap G f
local notation "ι" => pointMap (a:=a) (b:=b) f
local instance kernelBase : Fintype G := Fintype.ofFinite _
local instance kernelExt : Fintype H := Fintype.ofFinite _

theorem stable_map (stable : Stable G) : Stable H := by
  intro P hp
  obtain ⟨Q,hQ,h⟩ := AddSubgroup.mem_map.mp hp
  rw [←h,←BitEllipticGenericDegree.map_frobenius]
  exact AddSubgroup.mem_map.mpr ⟨_,stable Q hQ,rfl⟩

theorem member_map (P : Points K a b) : ι P∈H ↔ P∈G := by
  constructor
  · intro hp
    obtain ⟨Q,hQ,eq⟩ := AddSubgroup.mem_map.mp hp
    change ι Q=ι P at eq
    exact (BitEllipticGenericDegree.pointMap_injective f eq) ▸ hQ
  · intro hp
    exact AddSubgroup.mem_map.mpr ⟨P,hp,rfl⟩

private theorem mapped_sum (g : RawPoint K→K) (h : RawPoint L→L)
    (compatible : ∀ R : RawPoint K,h (R.map f)=f (g R)) (P : Points K a b) :
    translationSum H h (ι P)=f (translationSum G g P) := by
  unfold translationSum
  rw [map_sum]
  calc
    _ = ∑ Q : G,(h (coordinates (ι P+(κ Q).val))-h (coordinates (κ Q).val)) :=
      (Equiv.sum_comp (κ).toEquiv (fun Q : H=>h (coordinates (ι P+Q.val))-h (coordinates Q.val))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro Q _
      change h (coordinates (ι P+ι Q.val))-h (coordinates (ι Q.val))=_
      rw [←map_add,coordinates_map,coordinates_map,compatible,compatible,map_sub]

private theorem mapped_weight (g : RawPoint K→K) (h : RawPoint L→L)
    (compatible : ∀ R : RawPoint K,h (R.map f)=f (g R)) :
    (∑ Q : H,h (coordinates Q.val))=f (∑ Q : G,g (coordinates Q.val)) := by
  rw [map_sum]
  calc
    _ = ∑ Q : G,h (coordinates (κ Q).val) :=
      (Equiv.sum_comp (κ).toEquiv (fun Q : H=>h (coordinates Q.val))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro Q _
      change h (coordinates (ι Q.val))=_
      rw [coordinates_map,compatible]

theorem raw_map (P : Points K a b) : raw H (ι P)=(raw G P).map f := by
  by_cases h : P∈G
  · simp only [raw,if_pos h,if_pos ((member_map G f P).mpr h),RawPoint.map]
  have off : ι P∉H := fun e=>(h ((member_map G f P).mp e))
  simp only [raw,if_neg h,if_neg off,RawPoint.map]
  change RawPoint.affine (translationSum H xCoord (ι P)) (translationSum H yCoord (ι P))=
    RawPoint.affine (f (translationSum G xCoord P)) (f (translationSum G yCoord P))
  apply congrArg₂ RawPoint.affine
  · exact mapped_sum G f xCoord xCoord (fun R=>by cases R <;> simp only [RawPoint.map,xCoord,map_zero]) P
  · exact mapped_sum G f yCoord yCoord (fun R=>by cases R <;> simp only [RawPoint.map,yCoord,map_zero]) P

private theorem coefficients_map :
    coefficients H=(f (coefficients G).1,f (coefficients G).2) := by
  have tw : ∀ R : RawPoint K,tWeight (algebraMap (ZMod p) L a) (R.map f)=
      f (tWeight (algebraMap (ZMod p) K a) R) := by
    intro R
    cases R <;> simp only [RawPoint.map,tWeight,map_zero,map_add,map_mul,map_pow,map_ofNat,AlgHom.commutes]
  have ww : ∀ R : RawPoint K,wWeight (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b) (R.map f)=
      f (wWeight (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) R) := by
    intro R
    cases R <;> simp only [RawPoint.map,wWeight,map_zero,map_add,map_mul,map_pow,map_ofNat,AlgHom.commutes]
  apply Prod.ext
  · change algebraMap (ZMod p) L a-5*(∑ Q : H,tWeight _ (coordinates Q.val))=
      f (algebraMap (ZMod p) K a-5*(∑ Q : G,tWeight _ (coordinates Q.val)))
    rw [mapped_weight G f _ _ tw,map_sub,map_mul,map_ofNat,AlgHom.commutes]
  · change algebraMap (ZMod p) L b-7*(∑ Q : H,wWeight _ _ (coordinates Q.val))=
      f (algebraMap (ZMod p) K b-7*(∑ Q : G,wWeight _ _ (coordinates Q.val)))
    rw [mapped_weight G f _ _ ww,map_sub,map_mul,map_ofNat,AlgHom.commutes]

variable (stable : Stable G)
local notation "sH" => stable_map G f stable
local notation "M₀" => groundValues G stable
local notation "M₁" => groundValues H sH

theorem ground_eq : M₀=M₁ := by
  apply Prod.ext
  · apply (algebraMap (ZMod p) L).injective
    have h := congrArg Prod.fst (coefficients_map G f)
    change (coefficients H).1=f (coefficients G).1 at h
    rw [(groundValues_spec H sH).1,h,←(groundValues_spec G stable).1,AlgHom.commutes]
  · apply (algebraMap (ZMod p) L).injective
    have h := congrArg Prod.snd (coefficients_map G f)
    change (coefficients H).2=f (coefficients G).2 at h
    rw [(groundValues_spec H sH).2,h,←(groundValues_spec G stable).2,AlgHom.commutes]

def castTarget {U V : ZMod p×ZMod p} (h : U=V) :
    Points L U.1 U.2≃+Points L V.1 V.2 := by
  cases h
  exact AddEquiv.refl _

private theorem cast_coordinates {U V : ZMod p×ZMod p} (h : U=V) (P : Points L U.1 U.2) :
    coordinates (castTarget h P)=coordinates P := by cases h; rfl

theorem decoded_map (D : Decoded G stable) (A : Decoded H sH) (P : Points K a b) :
    A.map (ι P)=castTarget (ground_eq G f stable) (pointMap f (D.map P)) := by
  apply coordinates_inj
  change coordinates (A.map (ι P))=
    coordinates (castTarget (ground_eq G f stable) (pointMap f (D.map P)))
  rw [A.coordinate,cast_coordinates,coordinates_map,D.coordinate,raw_map]

section Dual
open EllipticVeluPointDual (descend descend_left)

theorem kills_base (D : Decoded G stable) :
    ∀ P∈D.map.ker,Nat.card G • P=0 := by
  intro P h
  rw [D.kernel] at h
  let Q : G := ⟨P,h⟩
  have e : Nat.card G • Q=0 := card_nsmul_eq_zero'
  exact congrArg Subtype.val e

def dual (D : Decoded G stable) :=
  descend D.map D.onto (Nat.card G) (kills_base G stable D)

theorem dual_map (D : Decoded G stable) (A : Decoded H sH) (Q : Points K M₀.1 M₀.2) :
    dual H sH A (castTarget (ground_eq G f stable) (pointMap f Q))=
      ι (dual G stable D Q) := by
  obtain ⟨P,rfl⟩ := D.onto Q
  have card : Nat.card H=Nat.card G := Nat.card_congr (κ).toEquiv.symm
  rw [←decoded_map G f stable D A P]
  unfold dual
  rw [descend_left,descend_left,card,map_nsmul]

end Dual

end BitVeluPointNaturality

set_option linter.hashCommand false in
#print axioms BitVeluPointNaturality.decoded_map
set_option linter.hashCommand false in
#print axioms BitVeluPointNaturality.dual_map
