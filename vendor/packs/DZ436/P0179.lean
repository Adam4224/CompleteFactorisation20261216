-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.CharP.Subring
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0154
public import DZ436.P0169
public import DZ436.P0027
public import DZ436.P0076
public import DZ436.P0064
public import DZ436.P0151
public import DZ436.P0058
public import DZ436.P0034
public import DZ436.P0074

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.LubinTateTransport
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Lubin--Tate application: transport to an equal-characteristic local field

The reusable Lubin--Tate calculation is carried out over the standard
Laurent-series model.  This application-layer file transports its exact
norm-subgroup result to an arbitrary equal-characteristic local field.  The
chosen field equivalence sends the inverse Laurent parameter to the prescribed
positive uniformizer, controls the required principal-unit filtration, and
transports both the finite Galois structure and the actual field-norm subgroup.
-/

noncomputable section

open scoped LaurentSeries PowerSeries ValuativeRel

namespace LubinTate
namespace EqualCharacteristic

open LocalClassFieldTheory

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The positive residue-field degree used by the equal-characteristic
Laurent-series model. -/
noncomputable def equalCharacteristicResidueRank
    {L : Type} [Field L] (F : LocalField L) : ℕ+ :=
  ⟨CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F,
    Nat.pos_of_ne_zero fun hrank => by
      have hcard :=
        CompleteDVF.higherPrincipalUnitGroup.residueField_card_eq_residueCharacteristic_pow_iwasawaResidueRank
          F
      rw [hrank, pow_zero] at hcard
      exact
        (Finite.one_lt_card : 1 < Nat.card F.residueField).ne' hcard⟩

theorem equalCharacteristicResidueCard
    {L : Type} [Field L] (F : LocalField L) :
    Nat.card F.residueField =
      F.residueCharacteristic ^
        (equalCharacteristicResidueRank F : ℕ) := by
  simpa [equalCharacteristicResidueRank] using
    CompleteDVF.higherPrincipalUnitGroup.residueField_card_eq_residueCharacteristic_pow_iwasawaResidueRank F

/-! ## The prescribed prime element in the target local field -/

/-- The canonical complete-DVF package attached to the target local field. -/
noncomputable def equalCharacteristicTargetLocalField :
    LocalField K := by
  exact
    { toCompleteDVF := LocalFieldTheory.localCompleteDVF K
      residueFinite := by
        change Finite 𝓀[K]
        infer_instance }

/-- The target local-field package uses the canonical valuative relation on
the underlying field. -/
theorem equalCharacteristicTargetLocalField_valuation_eq :
    (equalCharacteristicTargetLocalField K).valuation =
      ValuativeRel.valuation K := by
  unfold equalCharacteristicTargetLocalField
  unfold LocalFieldTheory.localCompleteDVF
  unfold ValuationTheory.Valuations.completeDVFOfCompleteValuedField
  rfl

/-- The target valuation ring and the valuation ring in the chosen
complete-DVF package are the same subring of the field. -/
noncomputable def equalCharacteristicTargetIntegerEquiv :
    𝒪[K] ≃+* (equalCharacteristicTargetLocalField K).valuationSubring where
  toFun x := ⟨x, by
    have hx := x.property
    change ValuativeRel.valuation K (x : K) ≤ 1 at hx
    change (equalCharacteristicTargetLocalField K).valuation (x : K) ≤ 1
    rw [equalCharacteristicTargetLocalField_valuation_eq]
    exact hx⟩
  invFun x := ⟨x, by
    have hx := x.property
    change (equalCharacteristicTargetLocalField K).valuation (x : K) ≤ 1 at hx
    rw [equalCharacteristicTargetLocalField_valuation_eq] at hx
    change ValuativeRel.valuation K (x : K) ≤ 1
    exact hx⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

/-- The integer-ring equivalence preserves the underlying field element. -/
@[simp]
theorem equalCharacteristicTargetIntegerEquiv_apply_coe (x : 𝒪[K]) :
    (((equalCharacteristicTargetIntegerEquiv K x :
      (equalCharacteristicTargetLocalField K).valuationSubring)) : K) =
      (x : K) := by
  rfl

/-- The inverse integer-ring equivalence preserves the underlying field element. -/
@[simp]
theorem equalCharacteristicTargetIntegerEquiv_symm_apply_coe
    (x : (equalCharacteristicTargetLocalField K).valuationSubring) :
    ((((equalCharacteristicTargetIntegerEquiv K).symm x : 𝒪[K])) : K) =
      (x : K) := by
  rfl

/-- The residue characteristic in the canonical local-field package is the
given positive characteristic. -/
theorem equalCharacteristicTargetResidueCharacteristicCharP
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    CharP K (equalCharacteristicTargetLocalField K).residueCharacteristic := by
  let F := equalCharacteristicTargetLocalField K
  have hres : F.residueCharacteristic = p :=
    F.residueCharacteristic_eq_of_charP p
      ((Fact.out : Nat.Prime p).ne_zero)
  rw [hres]
  infer_instance

 theorem equalCharacteristicUniformizerRatio_valuationMap
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    valuationMap K
        (Additive.ofMul
          (ϖ / inverseIntegerRingUniformizerFieldUnit K)) = 0 := by
  have hcanonical :
      valuationMap K
        (Additive.ofMul (inverseIntegerRingUniformizerFieldUnit K)) = 1 := by
    rw [valuationMap_apply]
    exact v_inverseIntegerRingUniformizerFieldUnit K
  rw [valuationMap_ofMul_div, hϖ, hcanonical, sub_self]

/-- The unit by which the canonical prime element must be changed in order
to obtain the inverse of the prescribed positive uniformizer. -/
noncomputable def equalCharacteristicUniformizerRatioIntegerUnit
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    𝒪[K]ˣ :=
  integerUnitOfValuationMapZero K
    (ϖ / inverseIntegerRingUniformizerFieldUnit K)
    (equalCharacteristicUniformizerRatio_valuationMap K ϖ hϖ)

/-- The uniformizer-ratio integer unit maps to the prescribed ratio of field units. -/
@[simp]
theorem integerUnitsToFieldUnits_equalCharacteristicUniformizerRatioIntegerUnit
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    integerUnitsToFieldUnits K
        (equalCharacteristicUniformizerRatioIntegerUnit K ϖ hϖ) =
      ϖ / inverseIntegerRingUniformizerFieldUnit K :=
  integerUnitOfValuationMapZero_spec K
    (ϖ / inverseIntegerRingUniformizerFieldUnit K)
    (equalCharacteristicUniformizerRatio_valuationMap K ϖ hϖ)

/-- A prime element of the target integer ring whose inverse in the field is
the prescribed positive uniformizer. -/
noncomputable def equalCharacteristicTargetUniformizerInteger
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) : 𝒪[K] :=
  chosenIntegerRingUniformizer K *
    ((equalCharacteristicUniformizerRatioIntegerUnit K ϖ hϖ)⁻¹ : 𝒪[K]ˣ)

/-- The adjusted prime element in the target integer ring is irreducible. -/
theorem equalCharacteristicTargetUniformizerInteger_irreducible
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    Irreducible
      (equalCharacteristicTargetUniformizerInteger K ϖ hϖ) := by
  unfold equalCharacteristicTargetUniformizerInteger
  exact
    (irreducible_mul_units
      (equalCharacteristicUniformizerRatioIntegerUnit K ϖ hϖ)⁻¹).2
      (chosenIntegerRingUniformizer_irreducible K)

/-- The adjusted target prime element coerces to the inverse prescribed uniformizer. -/
@[simp]
theorem equalCharacteristicTargetUniformizerInteger_coe
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    ((equalCharacteristicTargetUniformizerInteger K ϖ hϖ : 𝒪[K]) : K) =
      ((ϖ⁻¹ : Kˣ) : K) := by
  let η := inverseIntegerRingUniformizerFieldUnit K
  let u := equalCharacteristicUniformizerRatioIntegerUnit K ϖ hϖ
  have hu : integerUnitsToFieldUnits K u = ϖ / η := by
    exact
      integerUnitsToFieldUnits_equalCharacteristicUniformizerRatioIntegerUnit
        K ϖ hϖ
  change
    ((integerRingUniformizerFieldUnit K *
        integerUnitsToFieldUnits K u⁻¹ : Kˣ) : K) =
      ((ϖ⁻¹ : Kˣ) : K)
  have hunit :
      integerRingUniformizerFieldUnit K *
          integerUnitsToFieldUnits K u⁻¹ =
        ϖ⁻¹ := by
    rw [map_inv, hu]
    dsimp [η, inverseIntegerRingUniformizerFieldUnit]
    rw [div_eq_mul_inv, inv_inv, mul_inv_rev]
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  exact congrArg Units.val hunit

/-- The preceding prime element, in the valuation ring of the canonical
complete-DVF package. -/
noncomputable def equalCharacteristicTargetUniformizer
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    (equalCharacteristicTargetLocalField K).valuationSubring :=
  equalCharacteristicTargetIntegerEquiv K
    (equalCharacteristicTargetUniformizerInteger K ϖ hϖ)

/-- The target valuation-ring uniformizer coerces to the inverse prescribed field unit. -/
@[simp]
theorem equalCharacteristicTargetUniformizer_coe
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    ((equalCharacteristicTargetUniformizer K ϖ hϖ :
      (equalCharacteristicTargetLocalField K).valuationSubring) : K) =
      ((ϖ⁻¹ : Kˣ) : K) := by
  rw [equalCharacteristicTargetUniformizer,
    equalCharacteristicTargetIntegerEquiv_apply_coe,
    equalCharacteristicTargetUniformizerInteger_coe]

/-- The adjusted target prime element is a uniformizer for the canonical valuation. -/
theorem equalCharacteristicTargetUniformizer_isUniformizer
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    (equalCharacteristicTargetLocalField K).valuation.IsUniformizer
      (equalCharacteristicTargetUniformizer K ϖ hϖ : K) := by
  have hirr :
      Irreducible (equalCharacteristicTargetUniformizer K ϖ hϖ) :=
    (equalCharacteristicTargetUniformizerInteger_irreducible K ϖ hϖ).map
      (equalCharacteristicTargetIntegerEquiv K)
  exact Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (equalCharacteristicTargetLocalField K).valuation)
    hirr.maximalIdeal_eq

/-! ## The Laurent equivalence -/

/-- The Laurent-series model of the target equal-characteristic local field,
normalized by the prescribed positive uniformizer. -/
noncomputable def equalCharacteristicTargetLaurentRingEquiv
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    (equalCharacteristicTargetLocalField K).residueField⸨X⸩ ≃+* K := by
  let F := equalCharacteristicTargetLocalField K
  letI : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  exact equalCharacteristicLaurentRingEquiv F
    (equalCharacteristicTargetUniformizer_isUniformizer K ϖ hϖ)

/-- The Laurent-series equivalence sends its formal uniformizer to the inverse prescribed unit. -/
@[simp]
theorem equalCharacteristicTargetLaurentRingEquiv_uniformizer
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ
        (equalCharacteristicLaurentUniformizer
          (equalCharacteristicTargetLocalField K)) =
      ((ϖ⁻¹ : Kˣ) : K) := by
  let F := equalCharacteristicTargetLocalField K
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  change
    equalCharacteristicLaurentRingEquiv F
        (equalCharacteristicTargetUniformizer_isUniformizer K ϖ hϖ)
        (equalCharacteristicLaurentUniformizer F) =
      ((ϖ⁻¹ : Kˣ) : K)
  unfold equalCharacteristicLaurentUniformizer
  rw [equalCharacteristicLaurentRingEquiv_algebraMap_X,
    equalCharacteristicTargetUniformizer_coe]

/-- The induced equivalence of field-unit groups. -/
noncomputable def equalCharacteristicTargetLaurentUnitsEquiv
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    (equalCharacteristicTargetLocalField K).residueField⸨X⸩ˣ ≃* Kˣ :=
  Units.mapEquiv
    (equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ).toMulEquiv

/-- The Laurent parameter itself maps to the inverse prescribed
uniformizer, at the level of field units. -/
@[simp]
theorem equalCharacteristicTargetLaurentUnitsEquiv_uniformizer
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ
        (equalCharacteristicLaurentUniformizerUnit
          (equalCharacteristicTargetLocalField K)) =
      ϖ⁻¹ := by
  apply Units.ext
  exact equalCharacteristicTargetLaurentRingEquiv_uniformizer K p ϖ hϖ

/-- The inverse Laurent parameter is sent exactly to the prescribed positive
uniformizer. -/
@[simp]
theorem equalCharacteristicTargetLaurentUnitsEquiv_uniformizer_inv
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ
        (equalCharacteristicLaurentUniformizerUnit
          (equalCharacteristicTargetLocalField K))⁻¹ =
      ϖ := by
  rw [map_inv,
    equalCharacteristicTargetLaurentUnitsEquiv_uniformizer]
  simp

/-! ## Principal-unit containment under the Laurent equivalence -/

/-- A power-series higher unit remains a principal unit after evaluating the
Laurent parameter at the prescribed target prime element.  This pointwise
form is all that the equal-characteristic Laurent-series classification needs and avoids constructing a second, expensive
integer-ring equivalence. -/
theorem equalCharacteristicTargetLaurentUnitsEquiv_mem_fieldPrincipalUnits_of_mem_higherUnit
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ)
    (a :
      (equalCharacteristicTargetLocalField K).residueField⟦X⟧ˣ)
    (ha :
      a ∈ equalCharacteristicLubinTateHigherUnitSubgroup
        (equalCharacteristicTargetLocalField K) m) :
    equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ
        (equalCharacteristicPowerSeriesUnitToLaurentFieldUnit
          (equalCharacteristicTargetLocalField K) a) ∈
      LocalFieldTheory.fieldPrincipalUnits K (m + 1) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let π := equalCharacteristicTargetUniformizer K ϖ hϖ
  let hπ := equalCharacteristicTargetUniformizer_isUniformizer K ϖ hϖ
  let eval :=
    CompleteDVF.EqualCharacteristicLaurent.adicPowerSeriesEvalSubringHom
      (F := F.toCompleteDVF) F.residueCharacteristic
      (n := equalCharacteristicResidueRank F)
      (equalCharacteristicResidueCard F) π hπ
  let uF : F.valuationSubringˣ := Units.map eval.toMonoidHom a
  let uK : 𝒪[K]ˣ :=
    Units.map (equalCharacteristicTargetIntegerEquiv K).symm.toMonoidHom uF
  have hcomp :=
    congrArg DFunLike.coe
      (CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom_comp_powerSeries
        (F := F.toCompleteDVF) F.residueCharacteristic
        (n := equalCharacteristicResidueRank F)
        (equalCharacteristicResidueCard F) π hπ)
  have heval (f : F.residueField⟦X⟧) :
      equalCharacteristicLaurentRingEquiv F hπ
          (algebraMap F.residueField⟦X⟧ B f) =
        ((eval f : F.valuationSubring) : K) := by
    rw [equalCharacteristicLaurentRingEquiv_apply]
    exact congrFun hcomp f
  have hX :
      eval (PowerSeries.X : F.residueField⟦X⟧) = π := by
    apply Subtype.ext
    change
      ((eval (PowerSeries.X : F.residueField⟦X⟧) :
        F.valuationSubring) : K) = (π : K)
    exact
      (heval (PowerSeries.X : F.residueField⟦X⟧)).symm.trans
        (equalCharacteristicLaurentRingEquiv_algebraMap_X F hπ)
  have hev :
      eval ((a : F.residueField⟦X⟧) - 1) ∈
        F.maximalIdeal ^ (m + 1) := by
    have ha' :=
      (mem_equalCharacteristicLubinTateHigherUnitSubgroup F m a).1 ha
    rw [F.maximalIdeal_pow_eq_span_uniformizer_pow hπ (m + 1),
      Ideal.mem_span_singleton]
    rw [Ideal.mem_span_singleton] at ha'
    obtain ⟨c, hc⟩ := ha'
    refine ⟨eval c, ?_⟩
    calc
      eval ((a : F.residueField⟦X⟧) - 1) =
          eval ((PowerSeries.X : F.residueField⟦X⟧) ^ (m + 1) * c) :=
        congrArg eval hc
      _ = π ^ (m + 1) * eval c := by
        rw [map_mul, map_pow, hX]
  have huF :
      (uF : F.valuationSubring) - 1 ∈
        F.maximalIdeal ^ (m + 1) := by
    change
      eval (a : F.residueField⟦X⟧) - 1 ∈
        F.maximalIdeal ^ (m + 1)
    simpa only [map_sub, map_one] using hev
  have huK : uK ∈ principalUnits K (m + 1) := by
    rw [mem_principalUnits_iff]
    have htransport :
        (equalCharacteristicTargetIntegerEquiv K).symm
            ((uF : F.valuationSubring) - 1) ∈
          IsLocalRing.maximalIdeal 𝒪[K] ^ (m + 1) :=
      (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
        (equalCharacteristicTargetIntegerEquiv K).symm (m + 1)
        ((uF : F.valuationSubring) - 1)).2 huF
    change
      (equalCharacteristicTargetIntegerEquiv K).symm
          (uF : F.valuationSubring) - 1 ∈
        IsLocalRing.maximalIdeal 𝒪[K] ^ (m + 1)
    simpa only [map_sub, map_one] using htransport
  refine ⟨uK, huK, ?_⟩
  rw [equalCharacteristicPowerSeriesUnitToLaurentFieldUnit_apply]
  apply Units.ext
  change
    (((equalCharacteristicTargetIntegerEquiv K).symm
        (eval (a : F.residueField⟦X⟧)) : 𝒪[K]) : K) =
      equalCharacteristicLaurentRingEquiv F hπ
        (algebraMap F.residueField⟦X⟧ B
          (a : F.residueField⟦X⟧))
  rw [equalCharacteristicTargetIntegerEquiv_symm_apply_coe]
  exact (heval (a : F.residueField⟦X⟧)).symm

/-- The normalized Laurent equivalence carries every level-m+1 principal
unit into the corresponding target principal-unit group. -/
theorem equalCharacteristicTargetLaurent_fieldPrincipalUnits_map_le
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    (LocalFieldTheory.fieldPrincipalUnits B (m + 1)).map
        (equalCharacteristicTargetLaurentUnitsEquiv
          K p ϖ hϖ).toMonoidHom ≤
      LocalFieldTheory.fieldPrincipalUnits K (m + 1) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  change
    (LocalFieldTheory.fieldPrincipalUnits B (m + 1)).map
        (equalCharacteristicTargetLaurentUnitsEquiv
          K p ϖ hϖ).toMonoidHom ≤
      LocalFieldTheory.fieldPrincipalUnits K (m + 1)
  rw [←
    equalCharacteristicLubinTateHigherUnitSubgroup_map_toLaurentField_eq
      F m]
  rintro x ⟨y, ⟨a, ha, rfl⟩, rfl⟩
  exact
    equalCharacteristicTargetLaurentUnitsEquiv_mem_fieldPrincipalUnits_of_mem_higherUnit
      K p ϖ hϖ m a ha

/-- Consequently the explicit norm-subgroup computation maps the standard subgroup into the target
standard subgroup with the prescribed positive uniformizer. -/
theorem equalCharacteristicTargetLaurent_uniformizerPrincipalSubgroup_map_le
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    (LocalFieldTheory.uniformizerPrincipalSubgroup B
        (equalCharacteristicLaurentUniformizerUnit F)⁻¹
        1 (m + 1)).map
        (equalCharacteristicTargetLaurentUnitsEquiv
          K p ϖ hϖ).toMonoidHom ≤
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 (m + 1) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  change
    (LocalFieldTheory.uniformizerPrincipalSubgroup B
        (equalCharacteristicLaurentUniformizerUnit F)⁻¹
        1 (m + 1)).map
        (equalCharacteristicTargetLaurentUnitsEquiv
          K p ϖ hϖ).toMonoidHom ≤
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 (m + 1)
  unfold LocalFieldTheory.uniformizerPrincipalSubgroup
  rw [Subgroup.map_sup, MonoidHom.map_zpowers]
  apply sup_le_sup
  · apply (Subgroup.zpowers_le).2
    rw [map_pow]
    change
      (equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ
        ((equalCharacteristicLaurentUniformizerUnit F)⁻¹)) ^ 1 ∈
        Subgroup.zpowers (ϖ ^ 1)
    rw [equalCharacteristicTargetLaurentUnitsEquiv_uniformizer_inv]
    exact Subgroup.mem_zpowers (ϖ ^ 1)
  · exact
      equalCharacteristicTargetLaurent_fieldPrincipalUnits_map_le
        K p ϖ hϖ m

/-! ## Transport of the finite Lubin--Tate extension and its norm subgroup -/

/-- The level field with its base algebra transported from the Laurent model
to the target field. -/
@[reducible]
noncomputable def equalCharacteristicTransportedLubinTateLevelAlgebra
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    Algebra K (equalCharacteristicLubinTateLevelField F m) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  letI : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  letI : Algebra B E := equalCharacteristicLubinTateLevelAlgebra F m
  letI : CharP K p := hKp
  exact RingHom.toAlgebra
    ((algebraMap B E).comp
      (equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ).symm.toRingHom)

/-- The transported `K`-algebra map agrees with the original Laurent-series base map. -/
theorem equalCharacteristicTransportedLubinTateLevelAlgebra_comp
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    letI : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F m
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
    (algebraMap K E).comp
        (equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ).toRingHom =
      (RingEquiv.refl E).toRingHom.comp (algebraMap B E) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let : Algebra B E := equalCharacteristicLubinTateLevelAlgebra F m
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
  apply RingHom.ext
  intro x
  change
    (algebraMap B E)
        ((equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ).symm
          (equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ x)) =
      (algebraMap B E) x
  rw [RingEquiv.symm_apply_apply]

/-- Finite-dimensionality of the uniformizer norm identity survives the change of base field. -/
theorem equalCharacteristicTransportedLubinTateLevel_finiteDimensional
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
    letI : Module K E := Algebra.toModule
    Module.Finite K E := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let algBE : Algebra B E := equalCharacteristicLubinTateLevelAlgebra F m
  let : Algebra B E := algBE
  let : Module B E := algBE.toModule
  let : Module.Finite B E :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F m
  let : CharP K p := hKp
  let algKE : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
  let : Algebra K E := algKE
  let : Module K E := algKE.toModule
  exact Module.Finite.of_equiv_equiv
    (equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ)
    (RingEquiv.refl E)
    (equalCharacteristicTransportedLubinTateLevelAlgebra_comp
      K p ϖ hϖ m)

/-- Galoisness of the uniformizer norm identity survives the same change of base field. -/
theorem equalCharacteristicTransportedLubinTateLevel_isGalois
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
    IsGalois K E := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let : Algebra B E := equalCharacteristicLubinTateLevelAlgebra F m
  let : IsGalois B E :=
    equalCharacteristicLubinTateLevelField_isGalois F m
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
  exact IsGalois.of_equiv_equiv
    (F := B) («E» := E)
    (f := equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ)
    (g := RingEquiv.refl E)
    (equalCharacteristicTransportedLubinTateLevelAlgebra_comp
      K p ϖ hϖ m)

/-- Abelian Galoisness of the Lubin--Tate level field is preserved when its
base algebra is transported from the Laurent model to the target field. -/
theorem equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
    IsAbelianGalois K E := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let : Algebra B E := equalCharacteristicLubinTateLevelAlgebra F m
  let : IsAbelianGalois B E :=
    equalCharacteristicLubinTateLevelField_isAbelianGalois F m
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
  let e := equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ
  have he (x : B) :
      algebraMap K E (e x) = algebraMap B E x := by
    exact DFunLike.congr_fun
      (equalCharacteristicTransportedLubinTateLevelAlgebra_comp
        K p ϖ hϖ m) x
  let : IsGalois K E :=
    equalCharacteristicTransportedLubinTateLevel_isGalois
      K p ϖ hϖ m
  let restrictToLaurent :
      Gal(E / K) →* Gal(E / B) :=
    { toFun := fun (σ : Gal(E / K)) =>
        show Gal(E / B) from
          { σ.toRingEquiv with
            commutes' := fun x => by
              rw [← he x]
              exact σ.commutes (e x) }
      map_one' := by
        ext x
        rfl
      map_mul' σ τ := by
        ext x
        rfl }
  have hrestrict :
      Function.Injective restrictToLaurent := by
    intro σ τ hστ
    apply AlgEquiv.ext
    intro x
    exact DFunLike.congr_fun hστ x
  refine { is_comm.comm := fun σ τ => hrestrict ?_ }
  exact
    (inferInstance : IsMulCommutative (Gal(E / B))).is_comm.comm
      (restrictToLaurent σ) (restrictToLaurent τ)

/-- The actual norm subgroup of the transported level field. -/
noncomputable def equalCharacteristicTransportedLubinTateNormSubgroup
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) : Subgroup Kˣ := by
  let F := equalCharacteristicTargetLocalField K
  letI : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  letI : CharP K p := hKp
  letI : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
  exact _root_.LocalFieldTheory.localNormSubgroup K E

private theorem equalCharacteristicTransported_normUnits
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ)
    (x :
      let F := equalCharacteristicTargetLocalField K
      letI : CharP K F.residueCharacteristic :=
        equalCharacteristicTargetResidueCharacteristicCharP K p
      (equalCharacteristicLubinTateLevelField F m)ˣ) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    letI : Algebra B E := equalCharacteristicLubinTateLevelAlgebra F m
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
    equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ
        (LocalFieldTheory.normUnits B E x) =
      LocalFieldTheory.normUnits K E x := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  change Eˣ at x
  let : Algebra B E := equalCharacteristicLubinTateLevelAlgebra F m
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
  have hnorm :=
    Algebra.norm_eq_of_equiv_equiv
      (equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ)
      (RingEquiv.refl E)
      (equalCharacteristicTransportedLubinTateLevelAlgebra_comp
        K p ϖ hϖ m)
      x.val
  apply Units.ext
  change
    equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ
        (Algebra.norm B x.val) =
      Algebra.norm K x.val
  rw [hnorm,
    (equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ).apply_symm_apply]
  rfl

/-- Mapping the explicit norm-subgroup computation norm subgroup along the base-field equivalence gives
the actual norm subgroup for the transported algebra. -/
theorem equalCharacteristicLubinTateNormSubgroup_map_eq_transported
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let N := equalCharacteristicLubinTateNormSubgroup F m
    letI : CharP K p := hKp
    N.map
        (equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ).toMonoidHom =
      equalCharacteristicTransportedLubinTateNormSubgroup K p ϖ hϖ m := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let : Algebra B E := equalCharacteristicLubinTateLevelAlgebra F m
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
  change
    (_root_.LocalFieldTheory.localNormSubgroup B E).map
        (equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ).toMonoidHom =
      _root_.LocalFieldTheory.localNormSubgroup K E
  ext x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact
      ⟨z,
        (equalCharacteristicTransported_normUnits K p ϖ hϖ m z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨LocalFieldTheory.normUnits B E z, ⟨z, rfl⟩, ?_⟩
    exact equalCharacteristicTransported_normUnits K p ϖ hϖ m z

/-- The explicit norm-subgroup computation over an arbitrary equal-characteristic local field: the
transported actual norm subgroup is contained in the prescribed standard
subgroup at division level m+1. -/
theorem equalCharacteristicTransportedLubinTateNormSubgroup_le_uniformizerPrincipalSubgroup
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    equalCharacteristicTransportedLubinTateNormSubgroup K p ϖ hϖ m ≤
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 (m + 1) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  have hLubinTateNormSubgroup :
      equalCharacteristicLubinTateNormSubgroup F m =
        LocalFieldTheory.uniformizerPrincipalSubgroup B
          (equalCharacteristicLaurentUniformizerUnit F)⁻¹
          1 (m + 1) :=
    equalCharacteristicLubinTateNormSubgroup_eq_uniformizerPrincipalSubgroup
      F m
  let : CharP K p := hKp
  rw [← equalCharacteristicLubinTateNormSubgroup_map_eq_transported
      K p ϖ hϖ m,
    hLubinTateNormSubgroup]
  exact
    equalCharacteristicTargetLaurent_uniformizerPrincipalSubgroup_map_le
      K p ϖ hϖ m

/-- The same containment indexed directly by a positive division level. -/
theorem equalCharacteristicTransportedLubinTateNormSubgroup_le_of_pos
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    equalCharacteristicTransportedLubinTateNormSubgroup
        K p ϖ hϖ (n - 1) ≤
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n := by
  simpa [Nat.sub_add_cancel hn] using
    (equalCharacteristicTransportedLubinTateNormSubgroup_le_uniformizerPrincipalSubgroup
      K p ϖ hϖ (n - 1))

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.LaurentPrincipalUnitTransport
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Exact principal-unit transport from the Laurent model

The normalized Laurent-series equivalence used in the equal-characteristic
Lubin--Tate construction restricts to an equivalence between the
power-series coefficient ring and the target integer ring.  Consequently it
carries every principal-unit level onto, rather than merely into, the
corresponding target principal-unit level.
-/

noncomputable section

open scoped LaurentSeries PowerSeries ValuativeRel

namespace LubinTate
namespace EqualCharacteristic

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Power-series evaluation at the chosen target uniformizer, with codomain
the canonical target valuation ring. -/
noncomputable def equalCharacteristicTargetPowerSeriesEvalSubringHom
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    let F := equalCharacteristicTargetLocalField K
    F.residueField⟦X⟧ →+* F.valuationSubring := by
  let F := equalCharacteristicTargetLocalField K
  letI : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  exact
    CompleteDVF.EqualCharacteristicLaurent.adicPowerSeriesEvalSubringHom
      (F := F.toCompleteDVF) F.residueCharacteristic
      (n := equalCharacteristicResidueRank F)
      (equalCharacteristicResidueCard F)
      (equalCharacteristicTargetUniformizer K ϖ hϖ)
      (equalCharacteristicTargetUniformizer_isUniformizer K ϖ hϖ)

/-- Power-series evaluation agrees with the normalized Laurent equivalence
after both values are included in the target field. -/
theorem equalCharacteristicTargetPowerSeriesEvalSubringHom_coe
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (f :
      (equalCharacteristicTargetLocalField K).residueField⟦X⟧) :
    (((equalCharacteristicTargetPowerSeriesEvalSubringHom
        K p ϖ hϖ f :
          (equalCharacteristicTargetLocalField K).valuationSubring)) : K) =
      equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ
        (algebraMap
          (equalCharacteristicTargetLocalField K).residueField⟦X⟧
          (equalCharacteristicTargetLocalField K).residueField⸨X⸩ f) := by
  let F := equalCharacteristicTargetLocalField K
  let e := equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ
  let eval := equalCharacteristicTargetPowerSeriesEvalSubringHom K p ϖ hϖ
  let π := equalCharacteristicTargetUniformizer K ϖ hϖ
  let hπ := equalCharacteristicTargetUniformizer_isUniformizer K ϖ hϖ
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  have hcomp :=
    congrArg DFunLike.coe
      (CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom_comp_powerSeries
        (F := F.toCompleteDVF) F.residueCharacteristic
        (n := equalCharacteristicResidueRank F)
        (equalCharacteristicResidueCard F) π hπ)
  symm
  change
    equalCharacteristicLaurentRingEquiv F hπ
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩ f) =
      (((eval f : F.valuationSubring)) : K)
  rw [equalCharacteristicLaurentRingEquiv_apply]
  exact congrFun hcomp f

/-- The target power-series evaluation is bijective onto the target
valuation ring. -/
theorem equalCharacteristicTargetPowerSeriesEvalSubringHom_bijective
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    Function.Bijective
      (equalCharacteristicTargetPowerSeriesEvalSubringHom K p ϖ hϖ) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let e := equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ
  let eval := equalCharacteristicTargetPowerSeriesEvalSubringHom K p ϖ hϖ
  have heval (f : F.residueField⟦X⟧) :
      (((eval f : F.valuationSubring)) : K) =
        e (algebraMap F.residueField⟦X⟧ B f) := by
    exact
      equalCharacteristicTargetPowerSeriesEvalSubringHom_coe
        K p ϖ hϖ f
  let π := equalCharacteristicTargetUniformizer K ϖ hϖ
  let hπ := equalCharacteristicTargetUniformizer_isUniformizer K ϖ hϖ
  change Function.Bijective eval
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  constructor
  · intro f g hfg
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F.residueField)
    apply e.injective
    rw [← LaurentSeries.coe_algebraMap]
    rw [← heval f, ← heval g]
    exact congrArg F.valuation.valuationSubring.subtype hfg
  · exact
      CompleteDVF.EqualCharacteristicLaurent.adicPowerSeriesEvalSubringHom_surjective
        (F := F.toCompleteDVF) F.residueCharacteristic
        (n := equalCharacteristicResidueRank F)
        (equalCharacteristicResidueCard F)
        π hπ

/-- The normalized Laurent-series equivalence identifies the source and
target valuation rings.  This is the valuation-theoretic compatibility
needed to transport ramification groups across the change of base field. -/
theorem equalCharacteristicTargetLaurentRingEquiv_val_le_one_iff
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (x :
      let F := equalCharacteristicTargetLocalField K
      F.residueField⸨X⸩) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    ValuativeRel.valuation B x ≤ 1 ↔
      ValuativeRel.valuation K
        (equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ x) ≤ 1 := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let e := equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ
  let eval := equalCharacteristicTargetPowerSeriesEvalSubringHom K p ϖ hϖ
  have heval (f : F.residueField⟦X⟧) :
      (((eval f : F.valuationSubring)) : K) =
        e (algebraMap F.residueField⟦X⟧ B f) := by
    exact
      equalCharacteristicTargetPowerSeriesEvalSubringHom_coe
        K p ϖ hϖ f
  have hbij : Function.Bijective eval :=
    equalCharacteristicTargetPowerSeriesEvalSubringHom_bijective
      K p ϖ hϖ
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let vB : Valuation B (WithZero (Multiplicative ℤ)) := Valued.v
  let : vB.Compatible := Valuation.Compatible.ofValuation vB
  change
    ValuativeRel.valuation B x ≤ 1 ↔
      ValuativeRel.valuation K (e x) ≤ 1
  rw [← map_one (ValuativeRel.valuation B),
    ← Valuation.Compatible.vle_iff_le
      (v := ValuativeRel.valuation B),
    Valuation.Compatible.vle_iff_le (v := vB)]
  simp only [map_one]
  constructor
  · intro hx
    obtain ⟨f, rfl⟩ :=
      (LaurentSeries.val_le_one_iff_eq_coe F.residueField x).1 hx
    rw [← LaurentSeries.coe_algebraMap]
    rw [← heval f]
    rw [← equalCharacteristicTargetLocalField_valuation_eq K]
    exact (eval f).property
  · intro hx
    let y : F.valuationSubring := ⟨e x, by
      change F.valuation (e x) ≤ 1
      rw [equalCharacteristicTargetLocalField_valuation_eq K]
      exact hx⟩
    obtain ⟨f, hf⟩ :=
      hbij.2 y
    have hfield :
        e (algebraMap F.residueField⟦X⟧ B f) = e x := by
      rw [← heval f]
      exact congrArg (fun z : F.valuationSubring => (z : K)) hf
    have hsource :
        algebraMap F.residueField⟦X⟧ B f = x :=
      e.injective hfield
    rw [← hsource]
    exact
      (LaurentSeries.val_le_one_iff_eq_coe
        F.residueField
        (algebraMap F.residueField⟦X⟧ B f)).2
        ⟨f, rfl⟩

/-- The normalized evaluation identifies the power-series coefficient ring
with the target field's canonical integer ring. -/
noncomputable def equalCharacteristicPowerSeriesEquivTargetInteger
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    let F := equalCharacteristicTargetLocalField K
    F.residueField⟦X⟧ ≃+* 𝒪[K] :=
  (RingEquiv.ofBijective
      (equalCharacteristicTargetPowerSeriesEvalSubringHom K p ϖ hϖ)
      (equalCharacteristicTargetPowerSeriesEvalSubringHom_bijective
        K p ϖ hϖ)).trans
    (equalCharacteristicTargetIntegerEquiv K).symm

/-- The induced equivalence from power-series units to target integer
units. -/
noncomputable def equalCharacteristicPowerSeriesUnitsEquivTargetInteger
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    let F := equalCharacteristicTargetLocalField K
    F.residueField⟦X⟧ˣ ≃* 𝒪[K]ˣ :=
  Units.mapEquiv
    (equalCharacteristicPowerSeriesEquivTargetInteger
      K p ϖ hϖ).toMulEquiv

/-- The target integer-unit equivalence preserves every explicit
Lubin--Tate higher-unit level. -/
theorem
    equalCharacteristicPowerSeriesUnitsEquivTargetInteger_mem_principalUnits_iff
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ)
    (a : (equalCharacteristicTargetLocalField K).residueField⟦X⟧ˣ) :
    equalCharacteristicPowerSeriesUnitsEquivTargetInteger
        K p ϖ hϖ a ∈ principalUnits K (m + 1) ↔
      a ∈ equalCharacteristicLubinTateHigherUnitSubgroup
        (equalCharacteristicTargetLocalField K) m := by
  let F := equalCharacteristicTargetLocalField K
  let r := equalCharacteristicPowerSeriesEquivTargetInteger K p ϖ hϖ
  rw [mem_principalUnits_iff,
    mem_equalCharacteristicLubinTateHigherUnitSubgroup]
  change
    r (a : F.residueField⟦X⟧) - 1 ∈
        IsLocalRing.maximalIdeal 𝒪[K] ^ (m + 1) ↔
      (a : F.residueField⟦X⟧) - 1 ∈
        Ideal.span ({PowerSeries.X ^ (m + 1)} :
          Set F.residueField⟦X⟧)
  have h :=
    ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
      r (m + 1) ((a : F.residueField⟦X⟧) - 1)
  simpa [map_sub, PowerSeries.maximalIdeal_eq_span_X,
    Ideal.span_singleton_pow] using h

/-- The explicit higher-unit subgroup maps exactly to the target principal
units. -/
theorem
    equalCharacteristicLubinTateHigherUnitSubgroup_map_eq_targetPrincipalUnits
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    (equalCharacteristicLubinTateHigherUnitSubgroup F m).map
        (equalCharacteristicPowerSeriesUnitsEquivTargetInteger
          K p ϖ hϖ).toMonoidHom =
      principalUnits K (m + 1) := by
  let F := equalCharacteristicTargetLocalField K
  let e :=
    equalCharacteristicPowerSeriesUnitsEquivTargetInteger K p ϖ hϖ
  ext u
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact
      (equalCharacteristicPowerSeriesUnitsEquivTargetInteger_mem_principalUnits_iff
        K p ϖ hϖ m a).2 ha
  · intro hu
    refine ⟨e.symm u, ?_, by simp [e]⟩
    exact
      (equalCharacteristicPowerSeriesUnitsEquivTargetInteger_mem_principalUnits_iff
        K p ϖ hϖ m (e.symm u)).1 (by simpa [e] using hu)

/-- Evaluation through the target integer ring agrees with applying the
Laurent field-unit equivalence to the canonical power-series unit. -/
theorem
    integerUnitsToFieldUnits_equalCharacteristicPowerSeriesUnitsEquivTargetInteger
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (a : (equalCharacteristicTargetLocalField K).residueField⟦X⟧ˣ) :
    integerUnitsToFieldUnits K
        (equalCharacteristicPowerSeriesUnitsEquivTargetInteger
          K p ϖ hϖ a) =
      equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ
        (equalCharacteristicPowerSeriesUnitToLaurentFieldUnit
          (equalCharacteristicTargetLocalField K) a) := by
  apply Units.ext
  change
    (((equalCharacteristicPowerSeriesEquivTargetInteger
        K p ϖ hϖ) (a :
          (equalCharacteristicTargetLocalField K).residueField⟦X⟧) :
        𝒪[K]) : K) =
      equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ
        (algebraMap
          (equalCharacteristicTargetLocalField K).residueField⟦X⟧
          (equalCharacteristicTargetLocalField K).residueField⸨X⸩
          (a :
            (equalCharacteristicTargetLocalField K).residueField⟦X⟧))
  exact
    equalCharacteristicTargetPowerSeriesEvalSubringHom_coe
      K p ϖ hϖ (a :
        (equalCharacteristicTargetLocalField K).residueField⟦X⟧)

/-- Exact subgroup form: the normalized Laurent equivalence carries
`U^(m+1)` onto the target group `U^(m+1)`. -/
theorem equalCharacteristicTargetLaurent_fieldPrincipalUnits_map_eq
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    (LocalFieldTheory.fieldPrincipalUnits B (m + 1)).map
        (equalCharacteristicTargetLaurentUnitsEquiv
          K p ϖ hϖ).toMonoidHom =
      LocalFieldTheory.fieldPrincipalUnits K (m + 1) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let H := equalCharacteristicLubinTateHigherUnitSubgroup F m
  let source :=
    equalCharacteristicPowerSeriesUnitToLaurentFieldUnit F
  let target :=
    equalCharacteristicPowerSeriesUnitsEquivTargetInteger K p ϖ hϖ
  let e := equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ
  have hsource : H.map source = LocalFieldTheory.fieldPrincipalUnits B (m + 1) := by
    simpa [H, source] using
      equalCharacteristicLubinTateHigherUnitSubgroup_map_toLaurentField_eq
        F m
  have htarget :
      H.map target.toMonoidHom = principalUnits K (m + 1) := by
    simpa [H, target] using
      equalCharacteristicLubinTateHigherUnitSubgroup_map_eq_targetPrincipalUnits
        K p ϖ hϖ m
  have hcomp :
      e.toMonoidHom.comp source =
        (integerUnitsToFieldUnits K).comp target.toMonoidHom := by
    apply DFunLike.ext _ _
    intro a
    exact
      (integerUnitsToFieldUnits_equalCharacteristicPowerSeriesUnitsEquivTargetInteger
        K p ϖ hϖ a).symm
  change
    (LocalFieldTheory.fieldPrincipalUnits B (m + 1)).map e.toMonoidHom =
      LocalFieldTheory.fieldPrincipalUnits K (m + 1)
  rw [← hsource, Subgroup.map_map, hcomp, ← Subgroup.map_map, htarget]
  rfl

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.TransportedNormSubgroupExact
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Exact transported Lubin--Tate norm subgroup

The exact principal-unit transport upgrades the transported
equal-characteristic Lubin--Tate norm containment to the sharp standard
subgroup formula.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

namespace LubinTate
namespace EqualCharacteristic

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The transported level-`m+1` Lubin--Tate norm subgroup is exactly
`⟨ϖ⟩ · U^(m+1)` in the target local field. -/
theorem
    equalCharacteristicTransportedLubinTateNormSubgroup_eq_uniformizerPrincipalSubgroup
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    equalCharacteristicTransportedLubinTateNormSubgroup
        K p ϖ hϖ m =
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 (m + 1) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let pi : Bˣ := (equalCharacteristicLaurentUniformizerUnit F)⁻¹
  let e := equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ
  have htransport :=
    equalCharacteristicLubinTateNormSubgroup_map_eq_transported
      K p ϖ hϖ m
  have hepi : e pi = ϖ := by
    change
      equalCharacteristicTargetLaurentUnitsEquiv K p ϖ hϖ
          (equalCharacteristicLaurentUniformizerUnit
            (equalCharacteristicTargetLocalField K))⁻¹ =
        ϖ
    exact
      equalCharacteristicTargetLaurentUnitsEquiv_uniformizer_inv
        K p ϖ hϖ
  have hprincipal :=
    equalCharacteristicTargetLaurent_fieldPrincipalUnits_map_eq
      K p ϖ hϖ m
  rw [← htransport]
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  rw [
    equalCharacteristicLubinTateNormSubgroup_eq_uniformizerPrincipalSubgroup]
  unfold LocalFieldTheory.uniformizerPrincipalSubgroup
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, map_pow]
  change
    Subgroup.zpowers ((e pi) ^ 1) ⊔
        (LocalFieldTheory.fieldPrincipalUnits B (m + 1)).map e.toMonoidHom =
      Subgroup.zpowers (ϖ ^ 1) ⊔ LocalFieldTheory.fieldPrincipalUnits K (m + 1)
  rw [hepi]
  rw [hprincipal]

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.LocalAbsoluteData
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Absolute data for finite local existence

This file isolates the common abstract Galois-theoretic realization of the absolute Galois
group, its unit representation, and the ground-field fixing subgroup.  Both
the characteristic-zero and equal-characteristic existence arguments use
these definitions.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory

/-- An open finite-index subgroup of the ordinary topological group `Kˣ`.

This is a genuine public object rather than a transparent subtype alias: its
topological and finite-index contracts remain available without exposing a
particular nested-pair representation. -/
structure OpenFiniteIndexSubgroup
    (K : Type) [Field K] [TopologicalSpace K] where
  /-- The underlying subgroup of field units. -/
  subgroup : Subgroup Kˣ
  /-- The underlying subgroup is open in the unit-group topology. -/
  isOpen : IsOpen (subgroup : Set Kˣ)
  /-- The underlying subgroup has finite index. -/
  finiteIndex : subgroup.FiniteIndex

namespace OpenFiniteIndexSubgroup

variable {K : Type} [Field K] [TopologicalSpace K]

/-- Provides this instance. -/
instance : Coe (OpenFiniteIndexSubgroup K) (Subgroup Kˣ) :=
  ⟨OpenFiniteIndexSubgroup.subgroup⟩

/-- States the theorem `ext`. -/
@[ext]
theorem ext {H H' : OpenFiniteIndexSubgroup K}
    (h : H.subgroup = H'.subgroup) : H = H' := by
  cases H
  cases H'
  cases h
  rfl

/-- Provides this instance. -/
instance : PartialOrder (OpenFiniteIndexSubgroup K) :=
  PartialOrder.lift OpenFiniteIndexSubgroup.subgroup
    (fun _ _ h ↦ OpenFiniteIndexSubgroup.ext h)

end OpenFiniteIndexSubgroup

/-- Normality over the abstract base fixing group makes the represented
fixed field Galois over the concrete local base field. -/
theorem abstractFixedField_isGalois_of_base_normal
    (K : Type) [Field K]
    (H : ClosedSubgroup (Gal(SeparableClosure K / K)))
    (hnormal :
      (extensionSubgroup
        (baseField (Gal(SeparableClosure K / K))) H
        (le_baseField H)).Normal) :
    IsGalois K (abstractFixedField K (SeparableClosure K) H) := by
  let B := baseField (Gal(SeparableClosure K / K))
  have hsub :
      extensionSubgroup B H (le_baseField H) =
        H.toSubgroup.subgroupOf B.toSubgroup := by
    ext sigma
    rw [mem_extensionSubgroup_iff]
  have hrelative :
      (H.toSubgroup.subgroupOf B.toSubgroup).Normal := by
    rw [← hsub]
    exact hnormal
  have hconj :
      ∀ h g : Gal(SeparableClosure K / K),
        h ∈ H.toSubgroup → g ∈ B.toSubgroup →
          g * h * g⁻¹ ∈ H.toSubgroup :=
    (Subgroup.normal_subgroupOf_iff (le_baseField H)).1 hrelative
  let : H.toSubgroup.Normal :=
    { conj_mem := fun h hh g => hconj h g hh (by simp [B, baseField]) }
  apply (InfiniteGalois.normal_iff_isGalois
    (abstractFixedField K (SeparableClosure K) H)).1
  have hfix :
      (abstractFixedField K (SeparableClosure K) H).fixingSubgroup =
        H.toSubgroup := by
    have hclosed := closedFixingSubgroup_abstractFixedField_eq
      K (SeparableClosure K) H
    exact congrArg ClosedSubgroup.toSubgroup hclosed
  rw [hfix]
  infer_instance

variable (K : Type) [Field K]

/-- The closed fixing group of the ground field is absolutely finite in the
abstract Galois-theoretic sense (indeed, it is the full absolute Galois group). -/
noncomputable instance intrinsicAbstractBase_index_finite :
    Finite ((baseField (intrinsicAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (intrinsicAbsoluteGalois K))
        (intrinsicAbstractBase K) (le_baseField (intrinsicAbstractBase K))) := by
  exact (intrinsicFiniteAbstractBase K).finite

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.NormSubgroupOrderEmbedding
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Finite abelian subextensions and native norm subgroups

A finite abelian subextension of the fixed separable closure determines an
ordinary norm subgroup of the local multiplicative group. This module proves
that the resulting assignment is an order embedding into the opposite poset
of native open finite-index subgroups. Surjectivity is the remaining local
existence-theorem input.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

variable (K : Type) [Field K]

/-- Finiteness over the concrete ground-field fixing group implies
finiteness over the abstract class-formation `baseField`. -/
theorem finiteAbelianSubextension_finite_over_absoluteBase
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    Finite ((baseField (intrinsicAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (intrinsicAbsoluteGalois K)) L.field
        (le_baseField L.field)) := by
  let : Finite ((intrinsicAbstractBase K).toSubgroup ⧸
      extensionSubgroup (intrinsicAbstractBase K) L.field L.below) :=
    L.finite
  simpa only using
    (FiniteGaloisSubextension.finite_extension_trans L.below
      (le_baseField (intrinsicAbstractBase K)))

/-- Normality over the concrete ground-field fixing group is normality over
the abstract class-formation `baseField`. -/
theorem finiteAbelianSubextension_normal_over_absoluteBase
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    (extensionSubgroup (baseField (intrinsicAbsoluteGalois K)) L.field
      (le_baseField L.field)).Normal := by
  refine { conj_mem := fun h hh g ↦ ?_ }
  rw [mem_extensionSubgroup_iff] at hh ⊢
  let h' : (intrinsicAbstractBase K).toSubgroup := ⟨h, L.below hh⟩
  let g' : (intrinsicAbstractBase K).toSubgroup := ⟨g, by
    rw [show intrinsicAbstractBase K =
        baseField (intrinsicAbsoluteGalois K) from
      closedFixingSubgroup_bot_eq_baseField K (SeparableClosure K)]
    exact g.property⟩
  have hh' : h' ∈ extensionSubgroup
      (intrinsicAbstractBase K) L.field L.below :=
    (mem_extensionSubgroup_iff
      (intrinsicAbstractBase K) L.field L.below h').2 hh
  have hout := L.normal.conj_mem h' hh' g'
  have hout' := (mem_extensionSubgroup_iff
    (intrinsicAbstractBase K) L.field L.below _).1 hout
  change ((g : intrinsicAbsoluteGalois K) *
      (h : intrinsicAbsoluteGalois K) *
      (g : intrinsicAbsoluteGalois K)⁻¹) ∈ L.field
  change ((g' : intrinsicAbsoluteGalois K) *
      (h' : intrinsicAbsoluteGalois K) *
      (g' : intrinsicAbsoluteGalois K)⁻¹) ∈ L.field at hout'
  exact hout'

/-- The actual norm subgroup of the fixed field represented by an abstract
finite abelian extension. -/
def finiteAbelianNormSubgroup
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) : Subgroup Kˣ :=
  localNormSubgroup K (abstractFixedField K (SeparableClosure K) L.field)

/-- The fixed field represented by an abstract finite abelian extension is
an actual finite abelian extension of `K`.  The commutativity assertion is
transported across the concrete quotient--Galois-group equivalence, rather
than being inferred merely from the name of the abstract package. -/
theorem finiteAbelianSubextension_fixedField_isAbelianGalois
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    IsAbelianGalois K
      (abstractFixedField K (SeparableClosure K) L.field) := by
  let E := abstractFixedField K (SeparableClosure K) L.field
  let : Finite ((baseField (intrinsicAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (intrinsicAbsoluteGalois K)) L.field
        (le_baseField L.field)) :=
    finiteAbelianSubextension_finite_over_absoluteBase K L
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) L.field inferInstance
  let : IsGalois K E :=
    abstractFixedField_isGalois_of_base_normal K L.field
      (finiteAbelianSubextension_normal_over_absoluteBase K L)
  let : (extensionSubgroup
      (intrinsicAbstractBase K) L.field L.below).Normal := L.normal
  let e : L.extensionQuotient ≃* Gal(E / K) := by
    let e₀ := baseFixingExtensionQuotientEquivGaloisGroup
      K (SeparableClosure K) E
    have hclosed : closedFixingSubgroup K (SeparableClosure K) E =
        L.field :=
      closedFixingSubgroup_abstractFixedField_eq
        K (SeparableClosure K) L.field
    have hsub :
        extensionSubgroup (intrinsicAbstractBase K)
            (closedFixingSubgroup K (SeparableClosure K) E)
            (fixingSubgroupLeBase K (SeparableClosure K) E) =
          extensionSubgroup (intrinsicAbstractBase K) L.field L.below := by
      ext σ
      rw [mem_extensionSubgroup_iff, mem_extensionSubgroup_iff]
      exact SetLike.ext_iff.mp hclosed σ.1
    exact L.extensionQuotientMulEquiv.trans
      ((QuotientGroup.quotientMulEquivOfEq hsub.symm).trans e₀)
  refine { is_comm.comm := fun σ τ ↦ ?_ }
  exact e.symm.injective (by
    simpa only [map_mul] using
      mul_comm (e.symm σ) (e.symm τ))

/-- The concrete fixed field of an abstract compositum is the compositum of
the two concrete fixed fields inside the chosen separable closure. -/
theorem finiteAbelianSubextension_compositum_fixedField
    (U T : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    abstractFixedField K (SeparableClosure K) (U.compositum T).field =
      abstractFixedField K (SeparableClosure K) U.field ⊔
        abstractFixedField K (SeparableClosure K) T.field := by
  let EU := abstractFixedField K (SeparableClosure K) U.field
  let ET := abstractFixedField K (SeparableClosure K) T.field
  rw [← InfiniteGalois.fixedField_fixingSubgroup (EU ⊔ ET)]
  apply congrArg IntermediateField.fixedField
  change
    (U.field.toSubgroup ⊓ T.field.toSubgroup) =
      (EU ⊔ ET).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup]
  rw [show EU.fixingSubgroup = U.field.toSubgroup by
      exact InfiniteGalois.fixingSubgroup_fixedField U.field,
    show ET.fixingSubgroup = T.field.toSubgroup by
      exact InfiniteGalois.fixingSubgroup_fixedField T.field]

/-- The relative class-formation norm of a unit in an arbitrary abstract fixed
field is the ordinary field norm, before identifying the base fixed units
with `Kˣ`. -/
theorem relativeNorm_abstractFixedFieldUnit_val_of_isGalois
    (H : ClosedSubgroup (intrinsicAbsoluteGalois K))
    (hH : H.toSubgroup ≤ (intrinsicAbstractBase K).toSubgroup)
    [Finite ((intrinsicAbstractBase K).toSubgroup ⧸
      extensionSubgroup (intrinsicAbstractBase K) H hH)]
    [FiniteDimensional K
      (abstractFixedField K (SeparableClosure K) H)]
    [IsGalois K (abstractFixedField K (SeparableClosure K) H)]
    (x : (abstractFixedField K (SeparableClosure K) H)ˣ) :
    ((Additive.toMul
      ((relativeNorm (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K)
        H hH (abstractFixedFieldUnitsEquivGaloisFixed
          K (SeparableClosure K) H (Additive.ofMul x))).1 :
        Additive (SeparableClosure K)ˣ) : (SeparableClosure K)ˣ) :
      SeparableClosure K) =
      algebraMap K (SeparableClosure K)
        (Algebra.norm K
          (x : abstractFixedField K (SeparableClosure K) H)) := by
  let E := abstractFixedField K (SeparableClosure K) H
  let y : ambientFixedAddSubgroup (intrinsicAbsoluteUnits K) H :=
    abstractFixedFieldUnitsEquivGaloisFixed
      K (SeparableClosure K) H (Additive.ofMul x)
  let yE := intermediateFieldUnitsEquivGaloisFixed
    K (SeparableClosure K) E (Additive.ofMul x)
  have hy : yE.1 = y.1 := by
    rw [intermediateFieldUnitsEquivGaloisFixed_coe]
    exact (abstractFixedFieldUnitsEquivGaloisFixed_coe
      K (SeparableClosure K) H (Additive.ofMul x)).symm
  have hnorm :=
    relativeNorm_intermediateFieldUnit_val_of_isSeparable
      K (SeparableClosure K) E x
  have htransport := relativeNorm_coe_eq_of_closedSubgroup_eq
    (intrinsicAbsoluteUnits K)
    (intrinsicAbstractBase K) (intrinsicAbstractBase K)
    (closedFixingSubgroup K (SeparableClosure K) E) H
    (fixingSubgroupLeBase K (SeparableClosure K) E) hH
    rfl (closedFixingSubgroup_abstractFixedField_eq
      K (SeparableClosure K) H)
    yE y hy
  have htransport' := congrArg
    (fun z : Additive (SeparableClosure K)ˣ ↦
      ((Additive.toMul z : (SeparableClosure K)ˣ) : SeparableClosure K))
    htransport
  change
    ((Additive.toMul
      ((relativeNorm (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K)
        H hH y).1 : Additive (SeparableClosure K)ˣ) :
        (SeparableClosure K)ˣ) : SeparableClosure K) = _
  exact htransport'.symm.trans hnorm

/-- The preceding norm identity after identifying the base fixed units with
`Additive Kˣ`. -/
theorem baseUnitsEquivGaloisAmbientFixed_symm_relativeNorm_abstractFixedFieldUnit_eq_normUnits
    (H : ClosedSubgroup (intrinsicAbsoluteGalois K))
    (hH : H.toSubgroup ≤ (intrinsicAbstractBase K).toSubgroup)
    [Finite ((intrinsicAbstractBase K).toSubgroup ⧸
      extensionSubgroup (intrinsicAbstractBase K) H hH)]
    [FiniteDimensional K
      (abstractFixedField K (SeparableClosure K) H)]
    [IsGalois K (abstractFixedField K (SeparableClosure K) H)]
    (x : (abstractFixedField K (SeparableClosure K) H)ˣ) :
    (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
      (relativeNorm (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K)
        H hH (abstractFixedFieldUnitsEquivGaloisFixed
          K (SeparableClosure K) H (Additive.ofMul x))) =
      Additive.ofMul
        (normUnits K (abstractFixedField K (SeparableClosure K) H) x) := by
  apply (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).injective
  rw [(baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).apply_symm_apply]
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  calc
    _ = algebraMap K (SeparableClosure K)
        (Algebra.norm K
          (x : abstractFixedField K (SeparableClosure K) H)) :=
      relativeNorm_abstractFixedFieldUnit_val_of_isGalois K H hH x
    _ = algebraMap K (SeparableClosure K)
        ((normUnits K (abstractFixedField K (SeparableClosure K) H) x :
          Kˣ) : K) := by
      rw [LocalFieldTheory.normUnits_apply_coe]
    _ = _ :=
      (baseUnitsEquivGaloisAmbientFixed_val K (SeparableClosure K)
        (normUnits K (abstractFixedField K (SeparableClosure K) H) x)).symm

/-- Transporting the abstract finite norm subgroup back to `Kˣ` gives
literally the ordinary norm subgroup of the represented fixed field. -/
theorem map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    (L.normSubgroup (intrinsicAbsoluteUnits K)).map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom =
      additiveNormSubgroup K
        (abstractFixedField K (SeparableClosure K) L.field) := by
  let : Finite ((intrinsicAbstractBase K).toSubgroup ⧸
      extensionSubgroup (intrinsicAbstractBase K) L.field L.below) :=
    L.finite
  let : Finite ((baseField (intrinsicAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (intrinsicAbsoluteGalois K)) L.field
        (le_baseField L.field)) :=
    finiteAbelianSubextension_finite_over_absoluteBase K L
  let E := abstractFixedField K (SeparableClosure K) L.field
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) L.field inferInstance
  let : IsGalois K E :=
    abstractFixedField_isGalois_of_base_normal K L.field
      (finiteAbelianSubextension_normal_over_absoluteBase K L)
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases ha with ⟨b, rfl⟩
    let u : Eˣ := Additive.toMul
      ((abstractFixedFieldUnitsEquivGaloisFixed
        K (SeparableClosure K) L.field).symm b)
    have hb :
        abstractFixedFieldUnitsEquivGaloisFixed
            K (SeparableClosure K) L.field (Additive.ofMul u) = b := by
      change abstractFixedFieldUnitsEquivGaloisFixed
          K (SeparableClosure K) L.field
            ((abstractFixedFieldUnitsEquivGaloisFixed
              K (SeparableClosure K) L.field).symm b) = b
      exact (abstractFixedFieldUnitsEquivGaloisFixed
        K (SeparableClosure K) L.field).apply_symm_apply b
    rw [← hb]
    change (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
      (relativeNorm (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K)
        L.field L.below (abstractFixedFieldUnitsEquivGaloisFixed
          K (SeparableClosure K) L.field (Additive.ofMul u))) ∈
        additiveNormSubgroup K E
    rw [baseUnitsEquivGaloisAmbientFixed_symm_relativeNorm_abstractFixedFieldUnit_eq_normUnits]
    exact ⟨u, rfl⟩
  · intro hy
    change Additive.toMul y ∈ localNormSubgroup K E at hy
    rcases hy with ⟨u, hu⟩
    refine ⟨baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
      (Additive.ofMul (normUnits K E u)), ?_, ?_⟩
    · refine ⟨abstractFixedFieldUnitsEquivGaloisFixed
          K (SeparableClosure K) L.field (Additive.ofMul u), ?_⟩
      apply (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.injective
      change (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
          (relativeNorm (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K)
            L.field L.below (abstractFixedFieldUnitsEquivGaloisFixed
              K (SeparableClosure K) L.field (Additive.ofMul u))) =
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul (normUnits K E u)))
      rw [baseUnitsEquivGaloisAmbientFixed_symm_relativeNorm_abstractFixedFieldUnit_eq_normUnits,
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm_apply_apply]
    · change (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul (normUnits K E u))) = y
      rw [(baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm_apply_apply]
      exact congrArg Additive.ofMul hu

/-- An abstract fixed-coefficient norm containment transports back to the
corresponding containment of ordinary norm subgroups in `Kˣ`. -/
theorem finiteAbelianNormSubgroup_le_of_abstractNormSubgroup_le_map
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K))
    (H : Subgroup Kˣ)
    (h :
      L.normSubgroup (intrinsicAbsoluteUnits K) ≤
        H.toAddSubgroup.map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).toAddMonoidHom) :
    finiteAbelianNormSubgroup K L ≤ H := by
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  intro x hx
  have hxAdd :
      Additive.ofMul x ∈
        additiveNormSubgroup K
          (abstractFixedField K (SeparableClosure K) L.field) := by
    exact hx
  rw [← map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup K L] at hxAdd
  rcases hxAdd with ⟨y, hy, hyx⟩
  rcases h hy with ⟨z, hz, hzy⟩
  have hzEq : z = Additive.ofMul x := by
    calc
      z = e.symm (e z) := (e.symm_apply_apply z).symm
      _ = e.symm y := congrArg e.symm hzy
      _ = Additive.ofMul x := hyx
  change Additive.ofMul x ∈ H.toAddSubgroup
  simpa [hzEq] using hz

section LocalField

variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- States the theorem `finiteAbelianNormSubgroup_isOpen`. -/
theorem finiteAbelianNormSubgroup_isOpen
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    IsOpen (finiteAbelianNormSubgroup K L : Set Kˣ) := by
  let E := abstractFixedField K (SeparableClosure K) L.field
  let : Finite ((baseField (intrinsicAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (intrinsicAbsoluteGalois K)) L.field
        (le_baseField L.field)) :=
    finiteAbelianSubextension_finite_over_absoluteBase K L
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) L.field inferInstance
  let : IsGalois K E :=
    abstractFixedField_isGalois_of_base_normal K L.field
      (finiteAbelianSubextension_normal_over_absoluteBase K L)
  exact localNormSubgroup_isOpen K E

/-- States the theorem `finiteAbelianNormSubgroup_finiteIndex`. -/
theorem finiteAbelianNormSubgroup_finiteIndex
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    (finiteAbelianNormSubgroup K L).FiniteIndex := by
  let E := abstractFixedField K (SeparableClosure K) L.field
  let : Finite ((baseField (intrinsicAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (intrinsicAbsoluteGalois K)) L.field
        (le_baseField L.field)) :=
    finiteAbelianSubextension_finite_over_absoluteBase K L
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) L.field inferInstance
  let : IsGalois K E :=
    abstractFixedField_isGalois_of_base_normal K L.field
      (finiteAbelianSubextension_normal_over_absoluteBase K L)
  let : Finite (Gal(E / K)) := by
    apply Nat.finite_of_card_ne_zero
    rw [IsGalois.card_aut_eq_finrank K E]
    exact Nat.ne_of_gt Module.finrank_pos
  let : Finite (Group.Abelianization (Gal(E / K))) :=
    Finite.of_surjective Group.Abelianization.of QuotientGroup.mk_surjective
  let : Finite (NormQuotient K E) :=
    Finite.of_equiv (Group.Abelianization (Gal(E / K)))
      (abelianizationEquivNormQuotient K E).toEquiv
  let : Finite (Kˣ ⧸ localNormSubgroup K E) := by
    change Finite (NormQuotient K E)
    infer_instance
  change (localNormSubgroup K E).FiniteIndex
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The norm-subgroup map, sending a finite abelian extension to its ordinary
norm subgroup, with native openness and finite index recorded. -/
noncomputable def finiteAbelianNormSubgroupMap :
    FiniteAbelianSubextension (intrinsicAbstractBase K) →
      OpenFiniteIndexSubgroup K :=
  fun L ↦ ⟨finiteAbelianNormSubgroup K L,
    finiteAbelianNormSubgroup_isOpen K L,
    finiteAbelianNormSubgroup_finiteIndex K L⟩

/-- States the theorem `finiteAbelianNormSubgroupMap_injective`. -/
theorem finiteAbelianNormSubgroupMap_injective :
    Function.Injective (finiteAbelianNormSubgroupMap K) := by
  intro L₁ L₂ hL
  apply FiniteAbelianSubextension.normSubgroupMap_injective
    (localHenselianValuation K)
    (separableClosureUnits_isClassFormation K)
    (intrinsicFiniteAbstractBase K)
  apply Subtype.ext
  apply (AddSubgroup.map_injective
    (f := (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom)
    (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.injective)
  change (L₁.normSubgroup (intrinsicAbsoluteUnits K)).map
      (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom =
    (L₂.normSubgroup (intrinsicAbsoluteUnits K)).map
      (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom
  rw [map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup,
    map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup]
  have hsub : finiteAbelianNormSubgroup K L₁ =
      finiteAbelianNormSubgroup K L₂ :=
    congrArg OpenFiniteIndexSubgroup.subgroup hL
  exact congrArg Subgroup.toAddSubgroup hsub

/-- The order reversal for finite abelian subextensions, expressed for the actual fixed fields and
their ordinary norm subgroups. -/
theorem finiteAbelianSubextension_le_iff_normSubgroup_le
    (L₁ L₂ : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    L₁ ≤ L₂ ↔
      finiteAbelianNormSubgroup K L₂ ≤
        finiteAbelianNormSubgroup K L₁ := by
  refine (FiniteAbelianSubextension.le_iff_normSubgroup_le
    (localHenselianValuation K)
    (separableClosureUnits_isClassFormation K)
    (intrinsicFiniteAbstractBase K) L₁ L₂).trans ?_
  rw [← AddSubgroup.map_le_map_iff_of_injective
    (f := (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom)
    (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.injective]
  rw [map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup,
    map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup]
  rfl

/-- The ordinary norm-subgroup assignment is an order embedding into the
opposite poset of native open finite-index subgroups. -/
noncomputable def finiteAbelianNormSubgroupOrderEmbedding :
    FiniteAbelianSubextension (intrinsicAbstractBase K) ↪o
      (OpenFiniteIndexSubgroup K)ᵒᵈ where
  toFun := finiteAbelianNormSubgroupMap K
  inj' := finiteAbelianNormSubgroupMap_injective K
  map_rel_iff' := by
    intro L₁ L₂
    change finiteAbelianNormSubgroup K L₂ ≤
        finiteAbelianNormSubgroup K L₁ ↔ L₁ ≤ L₂
    exact (finiteAbelianSubextension_le_iff_normSubgroup_le K L₁ L₂).symm

end LocalField

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.OrderReversal
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Field-facing order reversal for finite abelian extensions

This module realizes a finite abelian extension inside a fixed separable
closure and packages it as an abstract finite abelian subextension. It then
transports the abstract order reversal for norm subgroups back to ordinary
field norms. The final lemmas record the standard open subgroups contained in
the norm subgroup of a finite abelian extension.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

/-- A finite abelian extension, realized by an explicit embedding in the
fixed separable closure, as an abstract finite abelian subextension. -/
def finiteAbelianAbstractExtensionOfEmbedding
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (i : L →ₐ[K] SeparableClosure K) :
    FiniteAbelianSubextension (intrinsicAbstractBase K) where
  toFiniteGaloisExtension :=
    finiteGaloisAbstractExtensionOfEmbedding K L i
  commutative := by
    change IsMulCommutative
      ((closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup ⧸
        extensionSubgroup
          (closedFixingSubgroup K (SeparableClosure K)
            (⊥ : IntermediateField K (SeparableClosure K)))
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
          (fixingSubgroupLeBase K (SeparableClosure K)
            (finiteGaloisFieldRangeOfEmbedding K L i)))
    let e := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
    exact
      { is_comm.comm := fun x y => by
          apply e.injective
          simp only [map_mul]
          exact
            (inferInstance :
              IsMulCommutative (Gal(L / K))).is_comm.comm (e x) (e y) }

/-- Under the canonical identification of the abstract base fixed units with
`Kˣ`, the abstract norm subgroup of an embedded finite abelian extension is
its ordinary field-norm subgroup. -/
theorem map_finiteAbelianAbstractExtension_normSubgroup_eq
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (i : L →ₐ[K] SeparableClosure K) :
    ((finiteAbelianAbstractExtensionOfEmbedding K L i).normSubgroup
        (intrinsicAbsoluteUnits K)).map
      (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom =
      additiveNormSubgroup K L := by
  let : FiniteDimensional K (AlgHom.fieldRange i) :=
    (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional
  let : IsGalois K (AlgHom.fieldRange i) :=
    IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField i)
  rw [show additiveNormSubgroup K L =
      additiveNormSubgroup K (AlgHom.fieldRange i) by
    exact congrArg Subgroup.toAddSubgroup
      (localNormSubgroup_fieldRange_eq K (SeparableClosure K) L i).symm]
  exact map_finiteNormSubgroup_eq_additiveNormSubgroup K
    (SeparableClosure K) (AlgHom.fieldRange i)

/-- Reverse inclusion of ordinary norm subgroups produces an embedding of
finite abelian extensions over the common local base field. -/
theorem nonempty_algHom_of_normSubgroup_le
    (K L M : Type) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsAbelianGalois K L] [IsAbelianGalois K M]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (h : localNormSubgroup K M ≤ localNormSubgroup K L) :
    Nonempty (L →ₐ[K] M) := by
  let iL := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L
  let iM := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K M
  let AL := finiteAbelianAbstractExtensionOfEmbedding K L iL
  let AM := finiteAbelianAbstractExtensionOfEmbedding K M iM
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  have hAbs : AM.normSubgroup (intrinsicAbsoluteUnits K) ≤
      AL.normSubgroup (intrinsicAbsoluteUnits K) := by
    intro x hx
    have hxM : e.symm x ∈ additiveNormSubgroup K M := by
      rw [← map_finiteAbelianAbstractExtension_normSubgroup_eq K M iM]
      exact ⟨x, hx, rfl⟩
    have hxL : e.symm x ∈ additiveNormSubgroup K L := by
      change Additive.toMul (e.symm x) ∈ localNormSubgroup K L
      apply h
      exact hxM
    rw [← map_finiteAbelianAbstractExtension_normSubgroup_eq K L iL] at hxL
    rcases hxL with ⟨y, hy, hyx⟩
    have hyEq : y = x := by
      apply e.symm.injective
      exact hyx
    simpa [hyEq] using hy
  have hALAM : AL ≤ AM :=
    (FiniteAbelianSubextension.le_iff_normSubgroup_le
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      (intrinsicFiniteAbstractBase K) AL AM).2 hAbs
  have hRange : AlgHom.fieldRange iL ≤ AlgHom.fieldRange iM := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (AlgHom.fieldRange iM)]
    apply (IntermediateField.le_iff_le
      (AlgHom.fieldRange iM).fixingSubgroup (AlgHom.fieldRange iL)).2
    exact hALAM
  exact ⟨(finiteGaloisFieldRangeEquivOfEmbedding K M iM).symm.toAlgHom.comp
    ((IntermediateField.inclusion hRange).comp
      (finiteGaloisFieldRangeEquivOfEmbedding K L iL).toAlgHom)⟩

/-- For a prescribed prime element, the norm subgroup of a finite abelian
extension contains a standard subgroup `⟨ϖᵈ⟩ Uⁿ` for some positive
integers `d` and `n`. -/
theorem exists_uniformizerPrincipalSubgroup_le_normSubgroup
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) :
    ∃ d n : ℕ, 0 < d ∧ 1 ≤ n ∧
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ d n ≤
        localNormSubgroup K L := by
  let : Finite (Gal(L / K)) := by
    apply Nat.finite_of_card_ne_zero
    rw [IsGalois.card_aut_eq_finrank K L]
    exact Nat.ne_of_gt Module.finrank_pos
  let : Finite (Group.Abelianization (Gal(L / K))) :=
    Finite.of_surjective Group.Abelianization.of QuotientGroup.mk_surjective
  let : Finite (NormQuotient K L) :=
    Finite.of_equiv
      (Group.Abelianization (Gal(L / K)))
      (abelianizationEquivNormQuotient K L).toEquiv
  let : Finite (Kˣ ⧸ localNormSubgroup K L) := by
    change Finite (NormQuotient K L)
    infer_instance
  let : (localNormSubgroup K L).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn, hUn⟩ :=
    LocalFieldTheory.exists_fieldPrincipalUnits_le_of_isOpen K (localNormSubgroup K L)
      (localNormSubgroup_isOpen K L)
  refine ⟨(localNormSubgroup K L).index, n,
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, hn, ?_⟩
  apply sup_le
  · exact (Subgroup.zpowers_le).2
      ((localNormSubgroup K L).pow_index_mem ϖ)
  · exact hUn

/-- If the prescribed prime element is itself a norm, the norm subgroup
contains a standard subgroup with uniformizer exponent one. -/
theorem exists_uniformizerPrincipalSubgroup_one_le_normSubgroup
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : ϖ ∈ localNormSubgroup K L) :
    ∃ n : ℕ, 1 ≤ n ∧
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n ≤
        localNormSubgroup K L := by
  obtain ⟨n, hn, hUn⟩ :=
    LocalFieldTheory.exists_fieldPrincipalUnits_le_of_isOpen K (localNormSubgroup K L)
      (localNormSubgroup_isOpen K L)
  refine ⟨n, hn, sup_le ?_ hUn⟩
  simpa using (Subgroup.zpowers_le).2 hϖ

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.NormSubgroupSurjectivity
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# Surjectivity criteria for the local norm-subgroup map

This file translates the abstract existence theorem into ordinary field norms.
It proves the compositum and intersection formulas, isolates the norm-topology
criterion which makes the ordinary norm-subgroup order embedding surjective,
and constructs norm-topology witnesses from concrete finite Galois extensions.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

variable (K : Type) [Field K]

section LocalField

variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The ordinary norm subgroup of a compositum is the intersection of the
two ordinary norm subgroups. -/
theorem finiteAbelianNormSubgroup_compositum
    (L₁ L₂ : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    finiteAbelianNormSubgroup K (L₁.compositum L₂) =
      finiteAbelianNormSubgroup K L₁ ⊓
        finiteAbelianNormSubgroup K L₂ := by
  have habs :=
    FiniteAbelianSubextension.normSubgroup_compositum
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      (intrinsicFiniteAbstractBase K) L₁ L₂
  have hmapped := congrArg
    (fun S : AddSubgroup
        (ambientFixedAddSubgroup (intrinsicAbsoluteUnits K)
          (intrinsicAbstractBase K)) ↦
      S.map (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom) habs
  change ((L₁.compositum L₂).normSubgroup
      (intrinsicAbsoluteUnits K)).map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom =
    (L₁.normSubgroup (intrinsicAbsoluteUnits K) ⊓
      L₂.normSubgroup (intrinsicAbsoluteUnits K)).map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom at hmapped
  rw [AddSubgroup.map_inf _ _ _
    (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.injective] at hmapped
  rw [map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup,
    map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup,
    map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup] at hmapped
  apply Subgroup.ext
  intro x
  change Additive.ofMul x ∈ additiveNormSubgroup K
      (abstractFixedField K (SeparableClosure K)
        (L₁.compositum L₂).field) ↔
    Additive.ofMul x ∈
      (additiveNormSubgroup K
        (abstractFixedField K (SeparableClosure K) L₁.field) ⊓
       additiveNormSubgroup K
        (abstractFixedField K (SeparableClosure K) L₂.field))
  exact Iff.of_eq (congrArg
    (fun S : AddSubgroup (Additive Kˣ) => Additive.ofMul x ∈ S) hmapped)

/-- The ordinary norm subgroup of an intersection field is the supremum of
the two ordinary norm subgroups. -/
theorem finiteAbelianNormSubgroup_intersection
    (L₁ L₂ : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    finiteAbelianNormSubgroup K (L₁.intersection L₂) =
      finiteAbelianNormSubgroup K L₁ ⊔
        finiteAbelianNormSubgroup K L₂ := by
  have habs :=
    FiniteAbelianSubextension.normSubgroup_intersection
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      (intrinsicFiniteAbstractBase K) L₁ L₂
  have hmapped := congrArg
    (fun S : AddSubgroup
        (ambientFixedAddSubgroup (intrinsicAbsoluteUnits K)
          (intrinsicAbstractBase K)) ↦
      S.map (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom) habs
  change ((L₁.intersection L₂).normSubgroup
      (intrinsicAbsoluteUnits K)).map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom =
    (L₁.normSubgroup (intrinsicAbsoluteUnits K) ⊔
      L₂.normSubgroup (intrinsicAbsoluteUnits K)).map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom at hmapped
  rw [AddSubgroup.map_sup] at hmapped
  rw [map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup,
    map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup,
    map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup] at hmapped
  apply (Subgroup.toAddSubgroup :
    Subgroup Kˣ ≃o AddSubgroup (Additive Kˣ)).injective
  change additiveNormSubgroup K
      (abstractFixedField K (SeparableClosure K)
        (L₁.intersection L₂).field) =
    Subgroup.toAddSubgroup
      (finiteAbelianNormSubgroup K L₁ ⊔
        finiteAbelianNormSubgroup K L₂)
  rw [(Subgroup.toAddSubgroup :
    Subgroup Kˣ ≃o AddSubgroup (Additive Kˣ)).map_sup]
  exact hmapped

/-- A native open finite-index subgroup which is open for the abstract norm
topology is the ordinary norm subgroup of a finite abelian subextension. -/
theorem exists_finiteAbelianNormSubgroup_eq_of_normOpen
    (H : OpenFiniteIndexSubgroup K)
    (hnormOpen :
      IsNormOpen (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K)
        ((H.subgroup.toAddSubgroup.map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).toAddMonoidHom :
          AddSubgroup (ambientFixedAddSubgroup (intrinsicAbsoluteUnits K)
            (intrinsicAbstractBase K))) : Set _)) :
    ∃ L, finiteAbelianNormSubgroupMap K L = H := by
  let : H.subgroup.FiniteIndex := H.finiteIndex
  let Habs : AddSubgroup
      (ambientFixedAddSubgroup (intrinsicAbsoluteUnits K)
        (intrinsicAbstractBase K)) :=
    H.subgroup.toAddSubgroup.map
      (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).toAddMonoidHom
  have hopen :
      IsNormOpen (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K)
        (Habs : Set _) := by
    simpa only [Habs] using hnormOpen
  let Hopen : FiniteAbelianSubextension.NormOpenAddSubgroup
      (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) := ⟨Habs, hopen⟩
  obtain ⟨L, hL⟩ :=
    FiniteAbelianSubextension.normSubgroupMap_surjective
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      (intrinsicFiniteAbstractBase K) Hopen
  refine ⟨L, ?_⟩
  apply OpenFiniteIndexSubgroup.ext
  have habs : L.normSubgroup (intrinsicAbsoluteUnits K) = Habs :=
    congrArg Subtype.val hL
  have hmapped := congrArg
    (fun S : AddSubgroup
        (ambientFixedAddSubgroup (intrinsicAbsoluteUnits K)
          (intrinsicAbstractBase K)) ↦
      S.map (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom) habs
  change (L.normSubgroup (intrinsicAbsoluteUnits K)).map
      (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom =
    Habs.map (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom at hmapped
  rw [map_finiteAbelianNormSubgroup_eq_additiveNormSubgroup] at hmapped
  have hcancel :
      Habs.map (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom =
        H.subgroup.toAddSubgroup := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      refine ⟨baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K) x, ⟨x, hx, rfl⟩, ?_⟩
      exact (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm_apply_apply x
  rw [hcancel] at hmapped
  apply Subgroup.ext
  intro x
  change Additive.ofMul x ∈ additiveNormSubgroup K
      (abstractFixedField K (SeparableClosure K) L.field) ↔
    Additive.ofMul x ∈ H.subgroup.toAddSubgroup
  exact Iff.of_eq (congrArg
    (fun S : AddSubgroup (Additive Kˣ) => Additive.ofMul x ∈ S) hmapped)

/-- If all native finite-index subgroups are norm-open, the ordinary
norm-subgroup order embedding is surjective. -/
theorem finiteAbelianNormSubgroupMap_surjective_of_normOpen
    (hnormOpen : ∀ (H : Subgroup Kˣ) [H.FiniteIndex],
      IsNormOpen (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K)
        ((H.toAddSubgroup.map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).toAddMonoidHom :
          AddSubgroup (ambientFixedAddSubgroup (intrinsicAbsoluteUnits K)
            (intrinsicAbstractBase K))) : Set _)) :
    Function.Surjective (finiteAbelianNormSubgroupMap K) := by
  intro H
  let : H.subgroup.FiniteIndex := H.finiteIndex
  apply exists_finiteAbelianNormSubgroup_eq_of_normOpen K H
  exact hnormOpen H.subgroup

omit [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] in
/-- A finite Galois extension whose ordinary norm subgroup is contained in
`H` witnesses that `H` is open for the abstract norm topology. -/
theorem finiteIndexSubgroup_isNormOpen_of_normSubgroup_le
    (E : Type) [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (H : Subgroup Kˣ) [H.FiniteIndex]
    (hnorm : localNormSubgroup K E ≤ H) :
    let A := intrinsicAbsoluteUnits K
    let B := intrinsicAbstractBase K
    let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
    IsNormOpen A B
      ((H.toAddSubgroup.map e.toAddMonoidHom :
        AddSubgroup (ambientFixedAddSubgroup A B)) :
        Set (ambientFixedAddSubgroup A B)) := by
  let A := intrinsicAbsoluteUnits K
  let B := intrinsicAbstractBase K
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  let i := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K E
  let R : IntermediateField K (SeparableClosure K) := AlgHom.fieldRange i
  let : FiniteDimensional K R :=
    (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional
  let : IsGalois K R := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField i)
  let L : FiniteGaloisSubextension B := {
    field := RamificationTheory.closedFixingSubgroup K (SeparableClosure K) R
    below := fixingSubgroupLeBase K (SeparableClosure K) R
    normal := inferInstance
    finite := baseFixingExtensionQuotient_finite
      K (SeparableClosure K) R }
  have hnormLe : additiveNormSubgroup K R ≤ H.toAddSubgroup := by
    intro x hx
    change Additive.toMul x ∈ localNormSubgroup K R at hx
    change Additive.toMul x ∈ H
    apply hnorm
    rw [← localNormSubgroup_fieldRange_eq K (SeparableClosure K) E i]
    exact hx
  have hmap :
      (L.normSubgroup A).map e.symm.toAddMonoidHom =
        additiveNormSubgroup K R := by
    simpa [A, B, L, R, e,
      FiniteGaloisSubextension.normSubgroup] using
      (map_finiteNormSubgroup_eq_additiveNormSubgroup
        K (SeparableClosure K) R)
  have hLE :
      L.normSubgroup A ≤ H.toAddSubgroup.map e.toAddMonoidHom := by
    intro x hx
    have hxmap : e.symm x ∈
        (L.normSubgroup A).map e.symm.toAddMonoidHom :=
      ⟨x, hx, rfl⟩
    rw [hmap] at hxmap
    exact ⟨e.symm x, hnormLe hxmap, e.apply_symm_apply x⟩
  exact (normTopology_addSubgroup_isOpen_iff A B
    (H.toAddSubgroup.map e.toAddMonoidHom)).2 ⟨L, hLE⟩

omit [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] in
/-- Package a concrete finite Galois extension in the absolute Galois model,
retaining a prescribed upper bound for its ordinary norm subgroup. -/
theorem exists_finiteGaloisExtension_normSubgroup_map_le_of_normSubgroup_le
    (E : Type) [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (J : Subgroup Kˣ)
    (hnorm : localNormSubgroup K E ≤ J) :
    ∃ T : FiniteGaloisSubextension (intrinsicAbstractBase K),
      (T.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        J.toAddSubgroup := by
  let A := intrinsicAbsoluteUnits K
  let B := intrinsicAbstractBase K
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  let i := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K E
  let R : IntermediateField K (SeparableClosure K) := AlgHom.fieldRange i
  let : FiniteDimensional K R :=
    (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional
  let : IsGalois K R := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField i)
  let T : FiniteGaloisSubextension B := {
    field := RamificationTheory.closedFixingSubgroup K (SeparableClosure K) R
    below := fixingSubgroupLeBase K (SeparableClosure K) R
    normal := inferInstance
    finite := baseFixingExtensionQuotient_finite
      K (SeparableClosure K) R }
  have hmap :
      (T.normSubgroup A).map e.symm.toAddMonoidHom =
        additiveNormSubgroup K R := by
    simpa [A, B, e, T, R, FiniteGaloisSubextension.normSubgroup] using
      (map_finiteNormSubgroup_eq_additiveNormSubgroup
        K (SeparableClosure K) R)
  refine ⟨T, ?_⟩
  intro x hx
  rw [hmap] at hx
  change Additive.toMul x ∈ J
  apply hnorm
  rw [← localNormSubgroup_fieldRange_eq K (SeparableClosure K) E i]
  exact hx

end LocalField

end LocalClassFieldTheory

end

end
