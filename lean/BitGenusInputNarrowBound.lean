module

public import BitGenusInputRealSigns

@[expose] public section

/-! Astra 6.2. The sign correction for the actual real quadratic order is at most two. -/
noncomputable section
namespace BitGenusInputNarrowBound
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPIntegralTrace LPPActualIdealClassGroups BitGenusInputNarrowClasses BitGenusInputRealSigns
set_option autoImplicit false
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)
local notation "K" => TraceOrder a b
local notation "O" => RealOrder a b

theorem correction_le_two :
    ((fieldUnitsOfOrder a b).range.map (signature R)).relIndex (signature R).range ≤ 2 := by
  classical
  let S := (fieldUnitsOfOrder a b).range.map (signature R)
  let u := fieldUnitsOfOrder a b (-1 : Oˣ)
  have inside : signature R u ∈ S := ⟨u,⟨-1,rfl⟩,rfl⟩
  have distinct : signature R u ≠ 1 := by
    intro eq
    have pos : u ∈ (signature R).ker := eq
    rw [positive_kernel] at pos
    let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    have h := (pos e).1
    change 0 < (e (LPPCMMajorOrder.realMap a b (-1))).re at h
    norm_num at h
  have two : 2 ≤ Nat.card S := by
    letI : Nontrivial S := ⟨⟨⟨signature R u,inside⟩,1,fun eq => distinct (congrArg Subtype.val eq)⟩⟩
    letI : Fintype S := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have total := S.card_mul_index
  rw [signature_space_card (a:=a) (b:=b)] at total
  have mul := Nat.mul_le_mul_right S.index two
  have small : S.index ≤ 2 := by omega
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at total; omega))
    (Subgroup.relIndex_dvd_index_of_le (Subgroup.map_le_range _ _))).trans small

include R in
theorem narrow_le_twice_ordinary :
    Nat.card (NarrowPicard a b) ≤ 2 * Nat.card (ordinaryClasses a b) := by
  rw [narrow_via_signatures R]
  exact Nat.mul_le_mul_right _ (correction_le_two R)
end BitGenusInputNarrowBound
set_option linter.hashCommand false in
#print axioms BitGenusInputNarrowBound.narrow_le_twice_ordinary
