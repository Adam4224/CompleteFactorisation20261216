module

public import BitGenusNormClassKernel
public import BitGenusNormOrderUnits
public import BitGenusRealClassBound

@[expose] public section

/-! Astra 6.2. The narrow sign correction and the positive-unit fibre
combine with an exact factor of at most four for the actual real trace order. -/
noncomputable section
namespace BitGenusNormPolarizedMass
open LPPActualPicard LPPIntegralClass LPPWeilBox LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField LPPIntegralTrace
open LPPActualIdealClassGroups LPPPicardNormKernel LPPPicardFibres LPPPicardUnits
open BitGenusInputNarrowClasses BitGenusInputRealSigns BitGenusNormOrderUnits
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 2500000
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)
local notation "O" => RealOrder a b
local notation "S" => LPPIntegralClass.Order p a b
local notation "Upos" => Subgroup.comap (fieldUnitsOfOrder a b) (totallyPositive a b)

theorem unit_index :
    (realNorm R).range.index=Nat.card (UnitQuotient R)*(Upos).index := by
  let f := (positiveEquiv R).symm.toMonoidHom
  let H := (LPPPicardUnits.normUnit R).range
  have ih : (H.map f).index=H.index := Subgroup.index_map_eq H
    (positiveEquiv R).symm.surjective (by
      intro u hu
      have z : u=1 := (positiveEquiv R).symm.injective ((show f u=1 from hu).trans (map_one f).symm)
      exact z ▸ H.one_mem)
  have r : (realNorm R).range=(H.map f).map (Upos).subtype := by
    rw [MonoidHom.map_range,MonoidHom.map_range]
    rfl
  have card : Nat.card (UnitQuotient R)=H.index := Nat.card_congr (quotientEquiv R)
  rw [r,Subgroup.index_map,Subgroup.ker_subtype,sup_bot_eq,Subgroup.subtype_range,ih,card]

include R in
theorem sign_cost :
    Nat.card (NarrowPicard a b)*(Upos).index≤4*Nat.card (ordinaryClasses a b) := by
  let f := signature R
  let g := f.comp (fieldUnitsOfOrder a b)
  let H := (fieldUnitsOfOrder a b).range.map f
  have hker : Upos=g.ker := by rw [←positive_kernel R]; rfl
  have hr : H=g.range := MonoidHom.map_range _ _
  have posIndex : (Upos).index=Nat.card H := by
    rw [hker,Subgroup.index_ker,hr]
  have signedCard : Nat.card H*H.relIndex f.range=Nat.card f.range := by
    have le : H≤f.range := Subgroup.map_le_range _ _
    have e := (H.subgroupOf f.range).card_mul_index
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv] at e
  have cap : Nat.card f.range ≤ 4 := by
    rw [←signature_space_card (a:=a) (b:=b)]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [narrow_via_signatures R,posIndex]
  calc
    _ = (Nat.card H*H.relIndex f.range)*Nat.card (ordinaryClasses a b) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (signedCard.le.trans cap)

theorem count :
    Nat.card (PicGroup p a b)*(realNorm R).range.index ≤
      4*Nat.card (ordinaryClasses a b)*Nat.card (PicStar R) := by
  letI := BitGenusRealClassBound.finite_classes R
  have h := BitGenusNormClassKernel.count R
  rw [unit_index,Nat.card_congr (fullPicture R),Nat.card_prod]
  calc
    _ ≤ (Nat.card (RelativeKernel R)*Nat.card (NarrowPicard a b))*
        (Nat.card (UnitQuotient R)*(Upos).index) := Nat.mul_le_mul_right _ h
    _ = (Nat.card (NarrowPicard a b)*(Upos).index)*
        (Nat.card (RelativeKernel R)*Nat.card (UnitQuotient R)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (sign_cost R)
end BitGenusNormPolarizedMass
set_option linter.hashCommand false in
#print axioms BitGenusNormPolarizedMass.count
