module

public import BitVeluPointNaturality
public import Batteries.Tactic.OpenPrivate
import all BitVeluPointNaturality
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. Extend a fixed finite Vélu kernel over a coefficient
embedding while keeping the target equation fixed. Quotient and dual
point maps commute with arbitrary compatible embeddings of algebraically
closed coefficient extensions. -/
noncomputable section
namespace BitVeluGroundMaps
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluDescent
open EllipticVeluQuotient EllipticVeluScalarExtension
open private cast_coordinates from BitVeluPointNaturality
open BitVeluPointNaturality (castTarget)
open private coordinates_inj from EllipticVeluInvariance
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 40000
set_option maxRecDepth 3600

variable {p : ℕ} [Fact p.Prime] {K L M : Type*} [Field K] [Field L] [Field M]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) L] [Algebra (ZMod p) M]
variable {a b : ZMod p}
variable (G : AddSubgroup (Points K a b)) [Finite G] (stable : Stable G)
variable (i : K→ₐ[ZMod p]L)
local notation "H" => extended G i
local notation "sH" => BitVeluPointNaturality.stable_map G i stable
local notation "gnd" => groundValues G stable

theorem card_ext : Nat.card H=Nat.card G :=
  Nat.card_congr (subgroupMap G i).toEquiv.symm

variable (two : (2:K)≠0) (three : (3:K)≠0) (unit : (Nat.card G:K)≠0)
variable (source : (model a b).Δ≠0)

def native [IsAlgClosed L] : Decoded H sH := by
  have twoL : (2:L)≠0 := by simpa only [map_ofNat] using ((map_ne_zero i).mpr two)
  have threeL : (3:L)≠0 := by simpa only [map_ofNat] using ((map_ne_zero i).mpr three)
  have unitL : (Nat.card H:L)≠0 := by
    rw [card_ext G i,←map_natCast i]
    exact (map_ne_zero i).mpr unit
  exact EllipticVeluCurveEquation.decode H sH twoL threeL unitL source
    (BitVeluAdditive.additive H sH twoL threeL unitL source)

section Comparison
variable (D : Decoded (extended G i) (BitVeluPointNaturality.stable_map G i stable))
local notation "castMap" => castTarget (L:=L) (BitVeluPointNaturality.ground_eq G i stable)

def quotient : Points L a b→+Points L (Prod.fst gnd) (Prod.snd gnd) :=
  (castMap).symm.toAddMonoidHom.comp (Decoded.map D)

def dual : Points L (Prod.fst gnd) (Prod.snd gnd)→+Points L a b :=
  (BitVeluPointNaturality.dual (extended G i) (BitVeluPointNaturality.stable_map G i stable) D).comp
    (castMap).toAddMonoidHom

theorem coordinates_quotient (P : Points L a b) :
    coordinates (quotient G stable i D P)=raw H P := by
  change coordinates ((castMap).symm (D.map P))=_
  have h : ∀ {V W : ZMod p×ZMod p} (e : V=W) (Q : Points L W.1 W.2),
      coordinates ((castTarget (L:=L) e).symm Q)=coordinates Q := by
    intros V W e Q
    cases e
    rfl
  rw [h,D.coordinate]

theorem quotient_onto : Function.Surjective (quotient G stable i D) :=
  (castMap).symm.surjective.comp D.onto

theorem dual_quotient (P : Points L a b) :
    dual G stable i D (quotient G stable i D P)=Nat.card G • P := by
  change BitVeluPointNaturality.dual H sH D (castMap ((castMap).symm (D.map P)))=_
  rw [AddEquiv.apply_symm_apply,BitVeluPointNaturality.dual,
    EllipticVeluPointDual.descend_left,card_ext G i]

variable (j : K→ₐ[ZMod p]M) (f : L→ₐ[ZMod p]M) (commutes : f.comp i=j)
variable (E : Decoded (extended G j) (BitVeluPointNaturality.stable_map G j stable))

private theorem comp_point {s t : ZMod p} (Q : Points K s t) :
    pointMap f (pointMap i Q)=pointMap (f.comp i) Q := by
  cases Q <;> rfl

include commutes in
private theorem kernel_comp : extended H f=extended G j := by
  rw [extended,extended,AddSubgroup.map_map]
  have h : (pointMap f).comp ((pointMap i) : Points K a b→+Points L a b)=pointMap j := by
    apply AddMonoidHom.ext
    intro P
    rw [AddMonoidHom.comp_apply,comp_point i f,commutes]
  exact congrArg (fun r=>G.map r) h

include commutes in
theorem quotient_natural (P : Points L a b) :
    pointMap f (quotient G stable i D P)=quotient G stable j E (pointMap f P) := by
  apply coordinates_inj
  change coordinates (pointMap f (quotient G stable i D P))=
    coordinates (quotient G stable j E (pointMap f P))
  rw [coordinates_map,coordinates_quotient,coordinates_quotient,←BitVeluPointNaturality.raw_map]
  have transport (V W : AddSubgroup (Points M a b)) [Finite V] [Finite W]
      (h : V=W) : raw V (pointMap f P)=raw W (pointMap f P) := by
    subst W
    rfl
  exact transport _ _ (kernel_comp G i j f commutes)

include commutes in
theorem dual_natural (Q : Points L (Prod.fst gnd) (Prod.snd gnd)) :
    pointMap f (dual G stable i D Q)=dual G stable j E (pointMap f Q) := by
  obtain ⟨P,rfl⟩ := quotient_onto G stable i D Q
  rw [quotient_natural G stable i D j f commutes E,dual_quotient,dual_quotient,map_nsmul]

end Comparison

end BitVeluGroundMaps

set_option linter.hashCommand false in
#print axioms BitVeluGroundMaps.native
set_option linter.hashCommand false in
#print axioms BitVeluGroundMaps.quotient_natural
set_option linter.hashCommand false in
#print axioms BitVeluGroundMaps.dual_natural
