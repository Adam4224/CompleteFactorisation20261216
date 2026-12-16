-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0055
public import DZ436.P0036
public import DZ436.P0052
public import DZ436.P0034
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0097
public import DZ436.P0088
public import DZ436.P0135
public import DZ436.P0136
public import DZ436.P0143
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import DZ436.P0154

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.StandardLocalField
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# The canonical local-field package for Lubin--Tate applications

A topology-first nonarchimedean local field carries the canonical valuation
used by finite local reciprocity.  This file packages that valuation as a
`LocalField` and identifies its valuation ring and principal-unit filtration
with the pre-existing `𝒪[K]`, `principalUnits`, and `LocalFieldTheory.fieldPrincipalUnits`
interfaces.
-/

noncomputable section

open scoped ValuativeRel

namespace LubinTate

open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The canonical complete discrete valuation on `K`, together with its
finite residue field, packaged for the standard Lubin--Tate construction. -/
noncomputable def standardLocalField : LocalField K where
  toCompleteDVF := LocalFieldTheory.localCompleteDVF K
  residueFinite := by
    change Finite 𝓀[K]
    infer_instance

/-- Forgetting residue-field finiteness recovers the canonical complete-DVF
package used by finite local reciprocity. -/
@[simp]
theorem standardLocalField_toCompleteDVF :
    (standardLocalField K).toCompleteDVF =
      LocalFieldTheory.localCompleteDVF K :=
  rfl

/-- The valuation in the canonical local-field package is the valuation
attached to the given valuative relation. -/
theorem standardLocalField_valuation_eq :
    (standardLocalField K).valuation =
      ValuativeRel.valuation K := by
  unfold standardLocalField
  unfold LocalFieldTheory.localCompleteDVF
  unfold ValuationTheory.Valuations.completeDVFOfCompleteValuedField
  rfl

/-- The residue field in the canonical package has the same finite
cardinality as the topology-first residue field. -/
@[simp]
theorem standardLocalField_residueField_natCard :
    Nat.card (standardLocalField K).residueField =
      Nat.card 𝓀[K] :=
  rfl

/-- Identity on underlying field elements identifies the topology-first
integer ring with the valuation ring of the canonical package. -/
noncomputable def standardLocalFieldIntegerEquiv :
    𝒪[K] ≃+* (standardLocalField K).valuationSubring where
  toFun x := ⟨x, by
    change (standardLocalField K).valuation (x : K) ≤ 1
    rw [standardLocalField_valuation_eq]
    exact x.property⟩
  invFun x := ⟨x, by
    change ValuativeRel.valuation K (x : K) ≤ 1
    rw [← standardLocalField_valuation_eq]
    exact x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

/-- The canonical integer-ring equivalence preserves the underlying field
element. -/
@[simp]
theorem standardLocalFieldIntegerEquiv_apply_coe (x : 𝒪[K]) :
    (((standardLocalFieldIntegerEquiv K x :
      (standardLocalField K).valuationSubring)) : K) =
      (x : K) :=
  rfl

/-- The inverse canonical integer-ring equivalence preserves the underlying
field element. -/
@[simp]
theorem standardLocalFieldIntegerEquiv_symm_apply_coe
    (x : (standardLocalField K).valuationSubring) :
    ((((standardLocalFieldIntegerEquiv K).symm x : 𝒪[K])) : K) =
      (x : K) :=
  rfl

/-- The canonical integer-ring equivalence sends the maximal ideal to the
maximal ideal of the packaged valuation ring. -/
theorem standardLocalFieldIntegerEquiv_map_maximalIdeal :
    Ideal.map (standardLocalFieldIntegerEquiv K).toRingHom
        (𝓂[K] : Ideal 𝒪[K]) =
      (standardLocalField K).maximalIdeal := by
  let e := standardLocalFieldIntegerEquiv K
  change
    Ideal.map e.toRingHom (IsLocalRing.maximalIdeal 𝒪[K]) =
      IsLocalRing.maximalIdeal (standardLocalField K).valuationSubring
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change e x ∈
      IsLocalRing.maximalIdeal (standardLocalField K).valuationSubring
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro h
    have h' := h.map e.symm.toRingHom
    exact hx (by simpa using h')
  · intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    apply Ideal.mem_map_of_mem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    intro h
    exact hy (h.map e.toRingHom)

/-- The canonical integer-ring equivalence preserves every maximal-ideal
power. -/
theorem standardLocalFieldIntegerEquiv_map_maximalIdeal_pow (n : ℕ) :
    Ideal.map (standardLocalFieldIntegerEquiv K).toRingHom
        ((𝓂[K] : Ideal 𝒪[K]) ^ n) =
      (standardLocalField K).maximalIdeal ^ n := by
  rw [Ideal.map_pow,
    standardLocalFieldIntegerEquiv_map_maximalIdeal]

/-- Membership in a maximal-ideal power is reflected by the canonical
integer-ring equivalence. -/
theorem standardLocalFieldIntegerEquiv_mem_maximalIdeal_pow_iff
    (n : ℕ) (x : 𝒪[K]) :
    standardLocalFieldIntegerEquiv K x ∈
        (standardLocalField K).maximalIdeal ^ n ↔
      x ∈ (𝓂[K] : Ideal 𝒪[K]) ^ n := by
  rw [← standardLocalFieldIntegerEquiv_map_maximalIdeal_pow K n]
  constructor
  · intro hx
    rcases
        (Ideal.mem_map_iff_of_surjective
          (standardLocalFieldIntegerEquiv K).toRingHom
          (standardLocalFieldIntegerEquiv K).surjective).1 hx with
      ⟨y, hy, hey⟩
    exact (standardLocalFieldIntegerEquiv K).injective hey ▸ hy
  · exact
      Ideal.mem_map_of_mem
        (standardLocalFieldIntegerEquiv K).toRingHom

/-- The induced multiplicative equivalence between the two valuation-ring
unit groups. -/
noncomputable def standardLocalFieldIntegerUnitsEquiv :
    𝒪[K]ˣ ≃*
      (standardLocalField K).valuationSubringˣ :=
  Units.mapEquiv
    (standardLocalFieldIntegerEquiv K).toMulEquiv

/-- The induced unit equivalence preserves the underlying field element. -/
@[simp]
theorem standardLocalFieldIntegerUnitsEquiv_apply_coe (u : 𝒪[K]ˣ) :
    ((((standardLocalFieldIntegerUnitsEquiv K u :
      (standardLocalField K).valuationSubringˣ) :
        (standardLocalField K).valuationSubring)) : K) =
      (((u : 𝒪[K]ˣ) : 𝒪[K]) : K) :=
  rfl

/-- Under the canonical unit equivalence, packaged higher principal units
are exactly the topology-first principal units. -/
theorem
    standardLocalFieldIntegerUnitsEquiv_mem_higherPrincipalUnitGroup_iff
    (n : ℕ) (u : 𝒪[K]ˣ) :
    standardLocalFieldIntegerUnitsEquiv K u ∈
        higherPrincipalUnitGroup
          (standardLocalField K).toCompleteDVF n ↔
      u ∈ principalUnits K n := by
  let F := standardLocalField K
  let e := standardLocalFieldIntegerEquiv K
  rw [higherPrincipalUnitGroup.mem_iff,
    mem_principalUnits_iff]
  change
    e (u : 𝒪[K]) - 1 ∈ F.maximalIdeal ^ n ↔
      (u : 𝒪[K]) - 1 ∈ (𝓂[K] : Ideal 𝒪[K]) ^ n
  have h :=
    standardLocalFieldIntegerEquiv_mem_maximalIdeal_pow_iff
      K n ((u : 𝒪[K]) - 1)
  simpa only [e, map_sub, map_one] using h

/-- Mapping packaged higher principal units back through the canonical
integer-unit equivalence gives the topology-first principal-unit subgroup. -/
theorem standardLocalFieldHigherPrincipalUnitGroup_map_eq_principalUnits
    (n : ℕ) :
    (higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n).map
        (standardLocalFieldIntegerUnitsEquiv K).symm.toMonoidHom =
      principalUnits K n := by
  let e := standardLocalFieldIntegerUnitsEquiv K
  ext u
  constructor
  · rintro ⟨a, ha, rfl⟩
    change a ∈
      higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n at ha
    exact
      (standardLocalFieldIntegerUnitsEquiv_mem_higherPrincipalUnitGroup_iff
        K n (e.symm a)).1
        (by simpa only [e, MulEquiv.apply_symm_apply] using ha)
  · intro hu
    have heu :
        e u ∈ higherPrincipalUnitGroup
          (standardLocalField K).toCompleteDVF n :=
      (standardLocalFieldIntegerUnitsEquiv_mem_higherPrincipalUnitGroup_iff
        K n u).2 hu
    exact ⟨e u, heu, e.symm_apply_apply u⟩

/-- Inclusion of packaged valuation-ring units into field units, expressed
through the canonical integer-ring identification. -/
noncomputable def standardLocalFieldValuationUnitsToFieldUnits :
    (standardLocalField K).valuationSubringˣ →* Kˣ :=
  (integerUnitsToFieldUnits K).comp
    (standardLocalFieldIntegerUnitsEquiv K).symm.toMonoidHom

/-- The packaged valuation-unit inclusion preserves the underlying field
element. -/
@[simp]
theorem standardLocalFieldValuationUnitsToFieldUnits_apply_coe
    (u : (standardLocalField K).valuationSubringˣ) :
    ((standardLocalFieldValuationUnitsToFieldUnits K u : Kˣ) : K) =
      (((u : (standardLocalField K).valuationSubringˣ) :
        (standardLocalField K).valuationSubring) : K) :=
  rfl

/-- The packaged higher principal-unit subgroup maps exactly to the
topology-first field principal-unit subgroup. -/
theorem standardLocalFieldHigherPrincipalUnitGroup_map_eq_fieldPrincipalUnits
    (n : ℕ) :
    (higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n).map
        (standardLocalFieldValuationUnitsToFieldUnits K) =
      LocalFieldTheory.fieldPrincipalUnits K n := by
  change
    (higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n).map
        ((integerUnitsToFieldUnits K).comp
          (standardLocalFieldIntegerUnitsEquiv K).symm.toMonoidHom) =
      (principalUnits K n).map (integerUnitsToFieldUnits K)
  rw [← Subgroup.map_map,
    standardLocalFieldHigherPrincipalUnitGroup_map_eq_principalUnits]

/-- A packaged valuation-ring unit lies in `U^n` exactly when its field-unit
image lies in `LocalFieldTheory.fieldPrincipalUnits K n`. -/
theorem
    standardLocalFieldValuationUnit_mem_fieldPrincipalUnits_iff_mem_higher
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    standardLocalFieldValuationUnitsToFieldUnits K u ∈
        LocalFieldTheory.fieldPrincipalUnits K n ↔
      u ∈ higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n := by
  let e := standardLocalFieldIntegerUnitsEquiv K
  change
    integerUnitsToFieldUnits K (e.symm u) ∈
        (principalUnits K n).map (integerUnitsToFieldUnits K) ↔
      u ∈ higherPrincipalUnitGroup
        (standardLocalField K).toCompleteDVF n
  rw [Subgroup.mem_map_iff_mem
    (integerUnitsToFieldUnits_injective K)]
  simpa only [e, MulEquiv.apply_symm_apply] using
    (standardLocalFieldIntegerUnitsEquiv_mem_higherPrincipalUnitGroup_iff
      K n (e.symm u)).symm

/-- The canonical chosen uniformizer of `𝒪[K]`, transported to the
valuation ring of the standard local-field package. -/
noncomputable def standardLocalFieldUniformizer :
    (standardLocalField K).valuationSubring :=
  standardLocalFieldIntegerEquiv K
    (chosenIntegerRingUniformizer K)

/-- The transported canonical uniformizer has the expected underlying field
element. -/
@[simp]
theorem standardLocalFieldUniformizer_coe :
    ((standardLocalFieldUniformizer K :
      (standardLocalField K).valuationSubring) : K) =
      ((chosenIntegerRingUniformizer K : 𝒪[K]) : K) :=
  rfl

/-- The transported canonical prime element is a uniformizer for the
valuation in the standard local-field package. -/
theorem standardLocalFieldUniformizer_isUniformizer :
    (standardLocalField K).valuation.IsUniformizer
      (standardLocalFieldUniformizer K : K) := by
  have hirr :
      Irreducible (standardLocalFieldUniformizer K) :=
    (chosenIntegerRingUniformizer_irreducible K).map
      (standardLocalFieldIntegerEquiv K)
  exact
    Valuation.isUniformizer_of_maximalIdeal_eq_span
      (v := (standardLocalField K).valuation)
      hirr.maximalIdeal_eq

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.StandardSubgroupIndex
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# The canonical standard subgroup index

For the topology-first nonarchimedean local field `K`, the canonical
Lubin--Tate uniformizer and the `(n + 1)`-st principal units generate a
subgroup of `Kˣ` of index

`(Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n`.

The proof passes from field units to integer units, transports the latter
through the canonical packaged local-field equivalence, and then uses the
finite standard Lubin--Tate unit-parameter count.
-/

noncomputable section

open scoped ValuativeRel

namespace LubinTate

open LocalFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The canonical packaged Lubin--Tate uniformizer is the topology-first
chosen integer-ring uniformizer, viewed as a field unit. -/
@[simp]
theorem standardLubinTateCanonicalBaseUniformizerUnit_eq_integerRingUniformizerFieldUnit :
    standardLubinTateBaseUniformizerUnit
        (standardLocalFieldUniformizer_isUniformizer K) =
      integerRingUniformizerFieldUnit K := by
  apply Units.ext
  rfl

/-- The inverse of the canonical packaged Lubin--Tate uniformizer has
positive normalized additive valuation. -/
theorem standardLubinTateCanonicalBaseUniformizerUnit_inv_valuationMap :
    valuationMap K
        (Additive.ofMul
          (standardLubinTateBaseUniformizerUnit
            (standardLocalFieldUniformizer_isUniformizer K))⁻¹) =
      1 := by
  rw [valuationMap_apply,
    standardLubinTateCanonicalBaseUniformizerUnit_eq_integerRingUniformizerFieldUnit]
  exact v_inverseIntegerRingUniformizerFieldUnit K

/-- The canonical integer-unit equivalence identifies the standard finite
Lubin--Tate unit parameters with the topology-first principal-unit
quotient. -/
noncomputable def
    standardLubinTateUnitParameterEquivIntegerUnitsPrincipalQuotient
    (n : ℕ) :
    standardLubinTateUnitParameter (standardLocalField K) n ≃*
      IntegerUnitsPrincipalQuot K (n + 1) :=
  QuotientGroup.congr _ _
    (standardLocalFieldIntegerUnitsEquiv K).symm
    (standardLocalFieldHigherPrincipalUnitGroup_map_eq_principalUnits
      K (n + 1))

/-- The subgroup generated by the canonical Lubin--Tate uniformizer and
`U^(n+1)` has the expected standard finite-level index. -/
theorem standardLubinTateCanonicalUniformizerPrincipalSubgroup_index
    (n : ℕ) :
    (LocalFieldTheory.uniformizerPrincipalSubgroup K
        (standardLubinTateBaseUniformizerUnit
          (standardLocalFieldUniformizer_isUniformizer K))
        1 (n + 1)).index =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
  let pi : Kˣ :=
    standardLubinTateBaseUniformizerUnit
      (standardLocalFieldUniformizer_isUniformizer K)
  change
    (LocalFieldTheory.uniformizerPrincipalSubgroup K pi 1 (n + 1)).index =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n
  have hpi : valuationMap K (Additive.ofMul pi⁻¹) = 1 := by
    simpa only [pi] using
      standardLubinTateCanonicalBaseUniformizerUnit_inv_valuationMap K
  have hinv :
      LocalFieldTheory.uniformizerPrincipalSubgroup K pi 1 (n + 1) =
        LocalFieldTheory.uniformizerPrincipalSubgroup K pi⁻¹ 1 (n + 1) := by
    simp [LocalFieldTheory.uniformizerPrincipalSubgroup, Subgroup.zpowers_inv]
  rw [hinv, Subgroup.index_eq_card]
  calc
    Nat.card
        (Kˣ ⧸ LocalFieldTheory.uniformizerPrincipalSubgroup K pi⁻¹ 1 (n + 1)) =
        Nat.card (IntegerUnitsPrincipalQuot K (n + 1)) :=
      Nat.card_congr
        (LocalFieldTheory.uniformizerPrincipalQuotientEquivIntegerUnitsPrincipalQuotient
          K pi⁻¹ hpi (n + 1)).toEquiv
    _ =
        Nat.card
          (standardLubinTateUnitParameter (standardLocalField K) n) :=
      Nat.card_congr
        (standardLubinTateUnitParameterEquivIntegerUnitsPrincipalQuotient
          K n).symm.toEquiv
    _ = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
      simpa only [standardLocalField_residueField_natCard] using
        standardLubinTateUnitParameter_natCard
          (standardLocalField K) n

/-- A finite-index subgroup contained in another subgroup with the same
index is already equal to it.  The nonzero-index hypothesis excludes the
infinite-index convention `index = 0`. -/
theorem subgroup_eq_of_le_of_index_eq_of_ne_zero
    {G : Type*} [Group G] {H N : Subgroup G}
    (hHN : H ≤ N) (hindex : H.index = N.index)
    (hindex_ne : H.index ≠ 0) :
    H = N := by
  let _ : H.FiniteIndex := ⟨hindex_ne⟩
  apply le_antisymm hHN
  by_contra hNH
  have hne : H ≠ N := by
    intro heq
    apply hNH
    rw [heq]
  have hstrict : H < N := lt_of_le_of_ne hHN hne
  have hi := Subgroup.index_strictAnti hstrict
  rw [hindex] at hi
  exact Nat.lt_irrefl _ hi

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.StandardNormIndex
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Norm indices for standard finite Lubin--Tate levels

Finite local reciprocity identifies the cardinality of the norm quotient of a
finite abelian Galois extension with its field degree.  Applied to a standard
Lubin--Tate level over the canonical local-field package, this gives index
`(q - 1) * q ^ n`.
-/

noncomputable section

open scoped ValuativeRel

namespace LubinTate

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The norm subgroup of a standard level over the canonical local-field
package has index equal to the standard Lubin--Tate degree. -/
theorem standardLubinTateNormSubgroup_index
    {π : (standardLocalField K).valuationSubring}
    (hπ :
      (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
        (π : K))
    (n : ℕ) :
    (standardLubinTateNormSubgroup hπ n).index =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
  let F := standardLocalField K
  let E := standardLubinTateLevelField hπ n
  let : FiniteDimensional K E :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K E :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  change (localNormSubgroup K E).index = _
  calc
    (localNormSubgroup K E).index = Module.finrank K E := by
      rw [Subgroup.index_eq_card]
      exact
        LocalClassFieldTheory.card_normQuotient_eq_finrank_of_isAbelianGalois
          K E
    _ = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
      simpa only [E, F, standardLocalField_residueField_natCard] using
        standardLubinTateLevelField_finrank (F := F) hπ n

/-- The preceding index formula for the canonical chosen uniformizer of
`𝒪[K]`. -/
theorem standardLubinTateCanonicalNormSubgroup_index (n : ℕ) :
    (standardLubinTateNormSubgroup
        (standardLocalFieldUniformizer_isUniformizer K) n).index =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n :=
  standardLubinTateNormSubgroup_index K
    (standardLocalFieldUniformizer_isUniformizer K) n

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.StandardNormSubgroupExact
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The norm subgroup of a standard Lubin--Tate level

The changed-uniformizer comparison shows that every `(n + 1)`-st
principal unit is a norm from the standard level `n`.  Together with the
known norm of the chosen uniformizer, this contains the canonical standard
open subgroup in the norm subgroup.  Their independently computed,
nonzero indices are equal, so the containment is an equality.
-/

noncomputable section

open scoped ValuativeRel

namespace LubinTate

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The topology-first inclusion of packaged valuation-ring units agrees
with the inclusion used in the changed-uniformizer norm calculation. -/
@[simp]
theorem
    standardLocalFieldValuationUnitsToFieldUnits_eq_standardLubinTateUnitFactorFieldUnit
    (u : (standardLocalField K).valuationSubringˣ) :
    standardLocalFieldValuationUnitsToFieldUnits K u =
      standardLubinTateUnitFactorFieldUnit (standardLocalField K) u := by
  apply Units.ext
  simp only [
    standardLocalFieldValuationUnitsToFieldUnits_apply_coe,
    standardLubinTateUnitFactorFieldUnit_coe]

/-- Every `(n + 1)`-st field principal unit is a norm from the standard
Lubin--Tate level `n`. -/
theorem standardLubinTateFieldPrincipalUnits_le_normSubgroup
    {π : (standardLocalField K).valuationSubring}
    (hπ :
      (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
        (π : K))
    (n : ℕ) :
    LocalFieldTheory.fieldPrincipalUnits K (n + 1) ≤
      standardLubinTateNormSubgroup hπ n := by
  rw [
    ← standardLocalFieldHigherPrincipalUnitGroup_map_eq_fieldPrincipalUnits
      K (n + 1)]
  rintro x ⟨u, hu, rfl⟩
  rw [
    standardLocalFieldValuationUnitsToFieldUnits_eq_standardLubinTateUnitFactorFieldUnit]
  exact
    standardLubinTateUnitFactorFieldUnit_mem_standardNormSubgroup_of_mem_higher
      hπ u n hu

/-- The subgroup generated by the chosen uniformizer and
`U_K^(n+1)` is contained in the norm subgroup of the standard level `n`. -/
theorem standardLubinTateUniformizerPrincipalSubgroup_le_normSubgroup
    {π : (standardLocalField K).valuationSubring}
    (hπ :
      (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
        (π : K))
    (n : ℕ) :
    LocalFieldTheory.uniformizerPrincipalSubgroup K
        (standardLubinTateBaseUniformizerUnit hπ) 1 (n + 1) ≤
      standardLubinTateNormSubgroup hπ n := by
  unfold LocalFieldTheory.uniformizerPrincipalSubgroup
  apply sup_le
  · simpa only [pow_one] using
      standardLubinTateBaseUniformizerUnit_zpowers_le_normSubgroup hπ n
  · exact
      standardLubinTateFieldPrincipalUnits_le_normSubgroup K hπ n

/-- For the canonical local-field package, the norm subgroup of standard
level `n` is exactly the subgroup generated by the canonical uniformizer
and `U_K^(n+1)`. -/
theorem
    standardLubinTateCanonicalUniformizerPrincipalSubgroup_eq_normSubgroup
    (n : ℕ) :
    LocalFieldTheory.uniformizerPrincipalSubgroup K
        (standardLubinTateBaseUniformizerUnit
          (standardLocalFieldUniformizer_isUniformizer K))
        1 (n + 1) =
      standardLubinTateNormSubgroup
        (standardLocalFieldUniformizer_isUniformizer K) n := by
  apply subgroup_eq_of_le_of_index_eq_of_ne_zero
  · exact
      standardLubinTateUniformizerPrincipalSubgroup_le_normSubgroup
        K (standardLocalFieldUniformizer_isUniformizer K) n
  · rw [
      standardLubinTateCanonicalUniformizerPrincipalSubgroup_index,
      standardLubinTateCanonicalNormSubgroup_index]
  · rw [standardLubinTateCanonicalUniformizerPrincipalSubgroup_index]
    have hq : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
    exact
      Nat.ne_of_gt
        (Nat.mul_pos
          (Nat.sub_pos_of_lt hq)
          (Nat.pow_pos (Nat.zero_lt_one.trans hq)))

/-- With the normalized positive-valuation convention, the same norm
subgroup is generated by the inverse canonical uniformizer and
`U_K^(n+1)`. -/
theorem
    standardLubinTateCanonicalNormSubgroup_eq_normalizedUniformizerPrincipalSubgroup
    (n : ℕ) :
    standardLubinTateNormSubgroup
        (standardLocalFieldUniformizer_isUniformizer K) n =
      LocalFieldTheory.uniformizerPrincipalSubgroup K
        (inverseIntegerRingUniformizerFieldUnit K) 1 (n + 1) := by
  rw [
    ←
      standardLubinTateCanonicalUniformizerPrincipalSubgroup_eq_normSubgroup
        K n]
  simp only [
    LocalFieldTheory.uniformizerPrincipalSubgroup,
    standardLubinTateCanonicalBaseUniformizerUnit_eq_integerRingUniformizerFieldUnit,
    inverseIntegerRingUniformizerFieldUnit,
    pow_one,
    Subgroup.zpowers_inv]

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.PrimitiveAction
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The uniformizer norm identity: the unit action on primitive division points

The genuine truncated Lubin--Tate bracket attached to a unit power series
sends a primitive level-`n+1` point to another root of the same Eisenstein
polynomial.  This is the source of the finite-level Galois action; no
automorphism or normality is assumed here.
-/

noncomputable section


open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- On a level-one torsion point, every longer bracket only sees the
constant coefficient of the power series. -/
theorem equalCharacteristicLubinTateAmbientBracket_apply_of_levelOne_torsion
    (F : LocalField.{u, v} K)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (m : ℕ) (a : F.residueField⟦X⟧) (x : A)
    (hx : IsEqualCharacteristicLubinTateAmbientTorsion F t 1 x) :
    equalCharacteristicLubinTateAmbientBracket F ι t (m + 1) a x =
      ι (PowerSeries.coeff 0 a) * x := by
  induction m with
  | zero =>
      rw [equalCharacteristicLubinTateAmbientBracket_apply]
      simp [equalCharacteristicLubinTateAmbientPiIterate_zero]
  | succ m ih =>
      have hxm :
          IsEqualCharacteristicLubinTateAmbientTorsion F t (m + 1) x := by
        exact equalCharacteristicLubinTateAmbientPiIterate_eq_zero_of_le
          F t (Nat.succ_le_succ (Nat.zero_le m)) x hx
      rw [show m.succ + 1 = (m + 1) + 1 by omega,
        equalCharacteristicLubinTateAmbientBracket_succ_eq_of_torsion
          F ι t (m + 1) a x hxm,
        ih]

/-- Applying `e^n` after a bracket scales the level-one predecessor of any
primitive level-`n+1` point by the bracket's constant coefficient. -/
theorem equalCharacteristicLubinTateAmbientPrimitive_iterate_bracket
    (F : LocalField.{u, v} K)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (a : F.residueField⟦X⟧) (x : A)
    (hx : IsEqualCharacteristicLubinTateAmbientTorsion F t (n + 1) x) :
    equalCharacteristicLubinTateAmbientPiIterate F t n
        (equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) a x) =
      ι (PowerSeries.coeff 0 a) *
        equalCharacteristicLubinTateAmbientPiIterate F t n x := by
  rw [equalCharacteristicLubinTateAmbientPiIterate_bracket]
  apply equalCharacteristicLubinTateAmbientBracket_apply_of_levelOne_torsion
  change equalCharacteristicLubinTateAmbientPiIterate F t 1
      (equalCharacteristicLubinTateAmbientPiIterate F t n x) = 0
  rw [← equalCharacteristicLubinTateAmbientPiIterate_add]
  rw [Nat.add_comm 1 n]
  exact hx

/-- Applying `e^n` after a unit bracket scales the primitive level-one
predecessor by the unit's constant coefficient. -/
theorem chosenEqualCharacteristicLubinTatePrimitiveRoot_iterate_bracket
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧) :
    equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicSeparableUniformizer F) n
        (equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1) a
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)) =
      equalCharacteristicSeparableCoefficientHom F
          (PowerSeries.coeff 0 a) *
        equalCharacteristicLubinTateAmbientPiIterate F
          (equalCharacteristicSeparableUniformizer F) n
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) := by
  exact equalCharacteristicLubinTateAmbientPrimitive_iterate_bracket F
    (equalCharacteristicSeparableCoefficientHom F)
    (equalCharacteristicSeparableUniformizer F) n a
    (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n)

/-- The constant coefficient of a unit power series is nonzero. -/
theorem powerSeries_unit_coeff_zero_ne_zero
    {k : Type*} [Field k] (a : k⟦X⟧ˣ) :
    PowerSeries.coeff 0 (a : k⟦X⟧) ≠ 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (PowerSeries.isUnit_iff_constantCoeff.mp a.isUnit).ne_zero

/-- The ambient bracket is additive in its power-series coordinate, in
subtraction form. -/
theorem equalCharacteristicLubinTateAmbientBracket_sub
    (F : LocalField.{u, v} K)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (m : ℕ) (a b : F.residueField⟦X⟧) :
    equalCharacteristicLubinTateAmbientBracket F ι t m (a - b) =
      equalCharacteristicLubinTateAmbientBracket F ι t m a -
        equalCharacteristicLubinTateAmbientBracket F ι t m b := by
  apply AddMonoidHom.ext
  intro x
  change equalCharacteristicLubinTateAmbientBracket F ι t m (a - b) x =
    equalCharacteristicLubinTateAmbientBracket F ι t m a x -
      equalCharacteristicLubinTateAmbientBracket F ι t m b x
  rw [equalCharacteristicLubinTateAmbientBracket_apply,
    equalCharacteristicLubinTateAmbientBracket_apply,
    equalCharacteristicLubinTateAmbientBracket_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(PowerSeries.coeff (R := F.residueField) i).map_sub a b,
    ι.map_sub, sub_mul]

/-- Faithfulness of the truncated bracket on any primitive level-`n+1`
point.  This is the intrinsic Lubin--Tate statement used both before and
after passage to the completed maximal-unramified base. -/
theorem equalCharacteristicLubinTateAmbientPrimitive_bracket_eq_coeff
    (F : LocalField.{u, v} K)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (ι : F.residueField →+* A) (t : A)
    (n : ℕ) (x : A)
    (hx : IsEqualCharacteristicLubinTateAmbientTorsion F t (n + 1) x)
    (hxpred : ¬ IsEqualCharacteristicLubinTateAmbientTorsion F t n x)
    (a b : F.residueField⟦X⟧)
    (hbracket :
      equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) a x =
        equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) b x) :
    ∀ i ≤ n, PowerSeries.coeff i a = PowerSeries.coeff i b := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      let d := a - b
      have hdx :
          equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) d x = 0 := by
        change equalCharacteristicLubinTateAmbientBracket F ι t (n + 1)
          (a - b) x = 0
        rw [equalCharacteristicLubinTateAmbientBracket_sub]
        exact sub_eq_zero.mpr hbracket
      have hshift :
          equalCharacteristicLubinTateAmbientBracket F ι t (n + 1) d
              (equalCharacteristicLubinTateAmbientPiIterate F t (n - i) x) = 0 := by
        rw [← equalCharacteristicLubinTateAmbientPiIterate_bracket]
        rw [hdx, map_zero]
      have hynonzero :
          equalCharacteristicLubinTateAmbientPiIterate F t n x ≠ 0 :=
        hxpred
      rw [equalCharacteristicLubinTateAmbientBracket_apply] at hshift
      have hsum :
          (∑ j ∈ Finset.range (n + 1),
              ι (PowerSeries.coeff j d) *
                equalCharacteristicLubinTateAmbientPiIterate F t j
                  (equalCharacteristicLubinTateAmbientPiIterate F t (n - i) x)) =
            ι (PowerSeries.coeff i d) *
              equalCharacteristicLubinTateAmbientPiIterate F t n x := by
        classical
        rw [Finset.sum_eq_single i]
        · rw [← equalCharacteristicLubinTateAmbientPiIterate_add,
            Nat.add_sub_of_le hi]
        · intro j hj hji
          by_cases hji' : j < i
          · have hcoeff : PowerSeries.coeff j d = 0 := by
              change PowerSeries.coeff j (a - b) = 0
              rw [map_sub, ih j hji' (by omega), sub_self]
            rw [hcoeff, map_zero, zero_mul]
          · have hij : i < j := lt_of_le_of_ne (Nat.le_of_not_gt hji')
              (Ne.symm hji)
            have hkill :
                equalCharacteristicLubinTateAmbientPiIterate F t j
                    (equalCharacteristicLubinTateAmbientPiIterate F t (n - i) x) =
                  0 := by
              rw [← equalCharacteristicLubinTateAmbientPiIterate_add]
              apply equalCharacteristicLubinTateAmbientPiIterate_eq_zero_of_le
                F t (n := n + 1) (m := j + (n - i)) _ x hx
              omega
            rw [hkill, mul_zero]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr
            (Nat.lt_succ_iff.mpr hi))).elim
      rw [hsum] at hshift
      have hcoeffMap : ι (PowerSeries.coeff i d) = 0 :=
        (mul_eq_zero.mp hshift).resolve_right hynonzero
      have hcoeff : PowerSeries.coeff i d = 0 := by
        apply ι.injective
        simpa using hcoeffMap
      simpa [d, sub_eq_zero] using hcoeff

/-- Faithfulness on a primitive level-`n+1` point: equality of two bracket
images forces equality of all coefficients visible at that level. -/
theorem chosenEqualCharacteristicLubinTatePrimitiveRoot_bracket_eq_coeff
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a b : F.residueField⟦X⟧)
    (hbracket :
      equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1) a
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
        equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1) b
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)) :
    ∀ i ≤ n, PowerSeries.coeff i a = PowerSeries.coeff i b := by
  exact equalCharacteristicLubinTateAmbientPrimitive_bracket_eq_coeff F
    (equalCharacteristicSeparableCoefficientHom F)
    (equalCharacteristicSeparableUniformizer F) n
    (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n)
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_not_torsion_pred F n)
    a b hbracket

/-- Every unit bracket of the chosen primitive point is again a root of
the primitive division polynomial. -/
theorem equalCharacteristicLubinTatePrimitivePolynomial_isRoot_bracket
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    ((equalCharacteristicLubinTatePrimitivePolynomial F n).map
      (equalCharacteristicSeparableBaseHom F)).IsRoot
        (equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1)
          (a : F.residueField⟦X⟧)
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)) := by
  let z := equalCharacteristicLubinTateAmbientBracket F
    (equalCharacteristicSeparableCoefficientHom F)
    (equalCharacteristicSeparableUniformizer F) (n + 1)
    (a : F.residueField⟦X⟧)
    (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
  let y := equalCharacteristicLubinTateAmbientPiIterate F
    (equalCharacteristicSeparableUniformizer F) n
    (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
  let c := PowerSeries.coeff 0 (a : F.residueField⟦X⟧)
  have hc : c ≠ 0 := powerSeries_unit_coeff_zero_ne_zero a
  have hcpow : c ^ (Nat.card F.residueField - 1) = 1 := by
    let := Fintype.ofFinite F.residueField
    simpa only [Nat.card_eq_fintype_card] using
      FiniteField.pow_card_sub_one_eq_one c hc
  have hziterate :
      equalCharacteristicLubinTateAmbientPiIterate F
          (equalCharacteristicSeparableUniformizer F) n z =
        equalCharacteristicSeparableCoefficientHom F c * y := by
    simpa [z, y, c] using
      chosenEqualCharacteristicLubinTatePrimitiveRoot_iterate_bracket F n
        (a : F.residueField⟦X⟧)
  have hy := chosenEqualCharacteristicLubinTatePrimitiveRoot_equation F n
  have hzEquation :
      equalCharacteristicLubinTateAmbientPiIterate F
          (equalCharacteristicSeparableUniformizer F) n z ^
            (Nat.card F.residueField - 1) +
        equalCharacteristicSeparableUniformizer F = 0 := by
    rw [hziterate, mul_pow, ← map_pow,
      hcpow, map_one, one_mul]
    exact hy
  change Polynomial.eval
      z
      ((equalCharacteristicLubinTatePrimitivePolynomial F n).map
        (equalCharacteristicSeparableBaseHom F)) = 0
  rw [Polynomial.eval_map,
    equalCharacteristicLubinTatePrimitivePolynomial_eval₂]
  exact hzEquation

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.FiniteParameters
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The uniformizer norm identity: finite parameters for the Lubin--Tate action

A unit power series modulo its first `n+1` coefficients is represented by a
nonzero constant coefficient and `n` arbitrary further coefficients.  We use
the concrete finite parameter type `κˣ × (Fin n → κ)`, construct its genuine
power-series units, and prove that their bracket images of a primitive point
are pairwise distinct.  Its cardinality is `(q - 1) q^n`, exactly the degree
of the primitive polynomial.
-/

noncomputable section

open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The visible coefficients of a unit power series through level `n`. -/
structure equalCharacteristicLubinTateUnitParameter
    (F : LocalField.{u, v} K) (n : ℕ) where
  /-- The nonzero constant coefficient of the represented unit power series. -/
  constantUnit : F.residueFieldˣ
  /-- The coefficients in degrees `1` through `n`, indexed with degree shifted down by one. -/
  higherCoeff : Fin n → F.residueField

/-- Unit parameters agree when their constant units and higher coefficients agree. -/
@[ext]
theorem equalCharacteristicLubinTateUnitParameter_ext
    (F : LocalField.{u, v} K) (n : ℕ)
    {a b : equalCharacteristicLubinTateUnitParameter F n}
    (hconstant : a.constantUnit = b.constantUnit)
    (hhigher : a.higherCoeff = b.higherCoeff) :
    a = b := by
  cases a
  cases b
  cases hconstant
  cases hhigher
  rfl

/-- Constructor exposing the mathematical coefficient data without relying
on the implementation of the finite parameter. -/
def equalCharacteristicLubinTateUnitParameterOfCoefficients
    (F : LocalField.{u, v} K) (n : ℕ)
    (constantUnit : F.residueFieldˣ)
    (higherCoeff : Fin n → F.residueField) :
    equalCharacteristicLubinTateUnitParameter F n :=
  ⟨constantUnit, higherCoeff⟩

/-- Comparison with the elementary product of visible coefficients. -/
def equalCharacteristicLubinTateUnitParameterEquiv
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTateUnitParameter F n ≃
      F.residueFieldˣ × (Fin n → F.residueField) where
  toFun a := (a.constantUnit, a.higherCoeff)
  invFun a := equalCharacteristicLubinTateUnitParameterOfCoefficients
    F n a.1 a.2
  left_inv a := by cases a; rfl
  right_inv a := rfl

/-- The finite-level unit parameter space is finite. -/
instance equalCharacteristicLubinTateUnitParameter_finite
    (F : LocalField.{u, v} K) (n : ℕ) :
    Finite (equalCharacteristicLubinTateUnitParameter F n) :=
  Finite.of_equiv (F.residueFieldˣ × (Fin n → F.residueField))
    (equalCharacteristicLubinTateUnitParameterEquiv F n).symm

/-- The finite polynomial power series represented by a visible unit
parameter. -/
noncomputable def equalCharacteristicLubinTateUnitParameterSeries
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    F.residueField⟦X⟧ :=
  PowerSeries.mk fun i =>
    if i = 0 then (a.constantUnit : F.residueField)
    else if hi : i - 1 < n then a.higherCoeff ⟨i - 1, hi⟩ else 0

/-- The parameter series has the stored unit as its constant coefficient. -/
@[simp]
theorem equalCharacteristicLubinTateUnitParameterSeries_coeff_zero
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    PowerSeries.coeff 0
      (equalCharacteristicLubinTateUnitParameterSeries F n a) =
        a.constantUnit := by
  simp [equalCharacteristicLubinTateUnitParameterSeries]

/-- Positive coefficients of the parameter series recover the stored higher coefficients. -/
@[simp]
theorem equalCharacteristicLubinTateUnitParameterSeries_coeff_succ
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) (i : Fin n) :
    PowerSeries.coeff (i + 1)
      (equalCharacteristicLubinTateUnitParameterSeries F n a) =
        a.higherCoeff i := by
  simp [equalCharacteristicLubinTateUnitParameterSeries, i.isLt]

/-- A represented series is a unit because its constant coefficient is the
nonzero value of a residue-field unit. -/
theorem equalCharacteristicLubinTateUnitParameterSeries_isUnit
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    IsUnit (equalCharacteristicLubinTateUnitParameterSeries F n a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    equalCharacteristicLubinTateUnitParameterSeries_coeff_zero]
  exact a.constantUnit.isUnit

/-- The actual power-series unit attached to a finite parameter. -/
noncomputable def equalCharacteristicLubinTateUnitParameterUnit
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    F.residueField⟦X⟧ˣ :=
  (equalCharacteristicLubinTateUnitParameterSeries_isUnit F n a).unit

/-- The unit built from a parameter has the parameter series as its value. -/
@[simp]
theorem equalCharacteristicLubinTateUnitParameterUnit_val
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : equalCharacteristicLubinTateUnitParameter F n) :
    (equalCharacteristicLubinTateUnitParameterUnit F n a :
      F.residueField⟦X⟧) =
      equalCharacteristicLubinTateUnitParameterSeries F n a :=
  (equalCharacteristicLubinTateUnitParameterSeries_isUnit F n a).unit_spec

/-- Visible coefficient equality determines the finite parameter. -/
theorem equalCharacteristicLubinTateUnitParameter_eq_of_coeff_eq
    (F : LocalField.{u, v} K) (n : ℕ)
    (a b : equalCharacteristicLubinTateUnitParameter F n)
    (hcoeff : ∀ i ≤ n,
      PowerSeries.coeff i
          (equalCharacteristicLubinTateUnitParameterSeries F n a) =
        PowerSeries.coeff i
          (equalCharacteristicLubinTateUnitParameterSeries F n b)) :
    a = b := by
  apply equalCharacteristicLubinTateUnitParameter_ext F n
  · apply Units.ext
    simpa using hcoeff 0 (Nat.zero_le n)
  · funext i
    simpa using hcoeff (i + 1) (Nat.succ_le_iff.mpr i.isLt)

/-- The primitive-root image attached to a finite unit parameter. -/
noncomputable def equalCharacteristicLubinTateUnitParameterRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    SeparableClosure F.residueField⸨X⸩ :=
  equalCharacteristicLubinTateAmbientBracket F
    (equalCharacteristicSeparableCoefficientHom F)
    (equalCharacteristicSeparableUniformizer F) (n + 1)
    (equalCharacteristicLubinTateUnitParameterSeries F n a)
    (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)

/-- Distinct visible unit parameters give distinct primitive roots. -/
theorem equalCharacteristicLubinTateUnitParameterRoot_injective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Injective
      (equalCharacteristicLubinTateUnitParameterRoot F n) := by
  intro a b hab
  apply equalCharacteristicLubinTateUnitParameter_eq_of_coeff_eq F n a b
  exact chosenEqualCharacteristicLubinTatePrimitiveRoot_bracket_eq_coeff F n
    (equalCharacteristicLubinTateUnitParameterSeries F n a)
    (equalCharacteristicLubinTateUnitParameterSeries F n b) hab

/-- Every parameter root is a root of the primitive polynomial. -/
theorem equalCharacteristicLubinTateUnitParameterRoot_isRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    ((equalCharacteristicLubinTatePrimitivePolynomial F n).map
      (equalCharacteristicSeparableBaseHom F)).IsRoot
        (equalCharacteristicLubinTateUnitParameterRoot F n a) := by
  simpa [equalCharacteristicLubinTateUnitParameterRoot,
    equalCharacteristicLubinTateUnitParameterUnit_val] using
    equalCharacteristicLubinTatePrimitivePolynomial_isRoot_bracket F n
      (equalCharacteristicLubinTateUnitParameterUnit F n a)

/-- The finite parameter set has the expected cardinality. -/
theorem equalCharacteristicLubinTateUnitParameter_natCard
    (F : LocalField.{u, v} K) (n : ℕ) :
    Nat.card (equalCharacteristicLubinTateUnitParameter F n) =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  rw [Nat.card_congr
      (equalCharacteristicLubinTateUnitParameterEquiv F n),
    Nat.card_prod, Nat.card_units, Nat.card_fun, Nat.card_fin]

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.LevelAutomorphisms
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The uniformizer norm identity: automorphisms of equal-characteristic Lubin--Tate level fields

The explicit Lubin--Tate brackets preserve the simple level field.  Each
finite unit parameter therefore gives a root of the generator's minimal
polynomial inside that field, hence an automorphism obtained from its power
basis.  The parameter action is faithful and has as many elements as the
degree of the extension.  Comparing this lower bound with the standard upper
bound for field automorphisms proves that the level extension is Galois.

No commutativity of the automorphism group is asserted here: that requires
the multiplicative composition law for the bracket action, not merely the
root-counting argument below.
-/

noncomputable section


open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The image of the Laurent-series uniformizer belongs to every level
field. -/
theorem equalCharacteristicSeparableUniformizer_mem_lubinTateLevelField
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicSeparableUniformizer F ∈
      equalCharacteristicLubinTateLevelField F n := by
  rw [equalCharacteristicSeparableUniformizer,
    equalCharacteristicSeparableBaseHom_eq_algebraMap]
  exact (equalCharacteristicLubinTateLevelField F n).algebraMap_mem _

/-- Embedded residue-field coefficients belong to every level field. -/
theorem equalCharacteristicSeparableCoefficient_mem_lubinTateLevelField
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (c : F.residueField) :
    equalCharacteristicSeparableCoefficientHom F c ∈
      equalCharacteristicLubinTateLevelField F n := by
  rw [equalCharacteristicSeparableCoefficientHom,
    RingHom.comp_apply, equalCharacteristicSeparableBaseHom_eq_algebraMap]
  exact (equalCharacteristicLubinTateLevelField F n).algebraMap_mem _

/-- The chosen primitive point belongs to its simple level field. -/
theorem chosenEqualCharacteristicLubinTatePrimitiveRoot_mem_levelField
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    chosenEqualCharacteristicLubinTatePrimitiveRoot F n ∈
      equalCharacteristicLubinTateLevelField F n := by
  rw [equalCharacteristicLubinTateLevelField]
  exact IntermediateField.mem_adjoin_of_mem _ (Set.mem_singleton _)

/-- Every iterate of the distinguished Lubin--Tate endomorphism preserves a
level field. -/
theorem equalCharacteristicLubinTateAmbientPiIterate_mem_levelField_of_mem
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n i : ℕ) {x : SeparableClosure F.residueField⸨X⸩}
    (hx : x ∈ equalCharacteristicLubinTateLevelField F n) :
    equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicSeparableUniformizer F) i x ∈
      equalCharacteristicLubinTateLevelField F n := by
  induction i generalizing x with
  | zero => simpa using hx
  | succ i ih =>
      rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
        equalCharacteristicLubinTateAmbientPiEnd_apply]
      apply ih
      exact (equalCharacteristicLubinTateLevelField F n).add_mem
        ((equalCharacteristicLubinTateLevelField F n).toSubalgebra.pow_mem hx _)
        ((equalCharacteristicLubinTateLevelField F n).mul_mem
          (equalCharacteristicSeparableUniformizer_mem_lubinTateLevelField F n) hx)

/-- In particular, every distinguished iterate of the chosen primitive point
lies in its level field. -/
theorem chosenEqualCharacteristicLubinTatePrimitiveRoot_piIterate_mem_levelField
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n i : ℕ) :
    equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicSeparableUniformizer F) i
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) ∈
      equalCharacteristicLubinTateLevelField F n :=
  equalCharacteristicLubinTateAmbientPiIterate_mem_levelField_of_mem F n i
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_mem_levelField F n)

/-- Every truncated Lubin--Tate bracket preserves the level field. -/
theorem equalCharacteristicLubinTateAmbientBracket_mem_levelField_of_mem
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n m : ℕ) (a : F.residueField⟦X⟧)
    {x : SeparableClosure F.residueField⸨X⸩}
    (hx : x ∈ equalCharacteristicLubinTateLevelField F n) :
    equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) m a x ∈
      equalCharacteristicLubinTateLevelField F n := by
  rw [equalCharacteristicLubinTateAmbientBracket_apply]
  apply (equalCharacteristicLubinTateLevelField F n).sum_mem
  intro i hi
  exact (equalCharacteristicLubinTateLevelField F n).mul_mem
    (equalCharacteristicSeparableCoefficient_mem_lubinTateLevelField F n _)
    (equalCharacteristicLubinTateAmbientPiIterate_mem_levelField_of_mem F n i hx)

/-- The explicit root attached to a finite unit parameter lies in the simple
level field generated by the chosen primitive point. -/
theorem equalCharacteristicLubinTateUnitParameterRoot_mem_levelField
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterRoot F n a ∈
      equalCharacteristicLubinTateLevelField F n := by
  rw [equalCharacteristicLubinTateUnitParameterRoot]
  exact equalCharacteristicLubinTateAmbientBracket_mem_levelField_of_mem F n (n + 1)
    (equalCharacteristicLubinTateUnitParameterSeries F n a)
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_mem_levelField F n)

/-- The parameter root, regarded as an element of the level field. -/
noncomputable def equalCharacteristicLubinTateUnitParameterLevelRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateLevelField F n :=
  ⟨equalCharacteristicLubinTateUnitParameterRoot F n a,
    equalCharacteristicLubinTateUnitParameterRoot_mem_levelField F n a⟩

/-- States the theorem `equalCharacteristicLubinTateUnitParameterLevelRoot_coe`. -/
@[simp]
theorem equalCharacteristicLubinTateUnitParameterLevelRoot_coe
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    (equalCharacteristicLubinTateUnitParameterLevelRoot F n a :
      SeparableClosure F.residueField⸨X⸩) =
        equalCharacteristicLubinTateUnitParameterRoot F n a :=
  rfl

/-- Finite parameters remain distinct after their roots are regarded as
elements of the level field. -/
theorem equalCharacteristicLubinTateUnitParameterLevelRoot_injective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Injective
      (equalCharacteristicLubinTateUnitParameterLevelRoot F n) := by
  intro a b hab
  apply equalCharacteristicLubinTateUnitParameterRoot_injective F n
  exact congrArg Subtype.val hab

/-- The canonical power basis of the simple level extension. -/
noncomputable def equalCharacteristicLubinTateLevelPowerBasis
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    PowerBasis F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
  IntermediateField.adjoin.powerBasis
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_isIntegral F n)

/-- The minimal polynomial of the power-basis generator is the primitive
division polynomial. -/
theorem equalCharacteristicLubinTateLevelPowerBasis_minpoly
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    minpoly F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
      equalCharacteristicLubinTatePrimitivePolynomial F n := by
  change
    minpoly F.residueField⸨X⸩
      (IntermediateField.adjoin.powerBasis
        (chosenEqualCharacteristicLubinTatePrimitiveRoot_isIntegral F n)).gen =
      equalCharacteristicLubinTatePrimitivePolynomial F n
  rw [IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.minpoly_gen,
    equalCharacteristicLubinTatePrimitivePolynomial_eq_minpoly]

/-- A parameter root annihilates the minimal polynomial of the level-field
generator inside the level field itself. -/
theorem equalCharacteristicLubinTateUnitParameterLevelRoot_aeval_minpoly
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    Polynomial.aeval (equalCharacteristicLubinTateUnitParameterLevelRoot F n a)
        (minpoly F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen) = 0 := by
  rw [equalCharacteristicLubinTateLevelPowerBasis_minpoly]
  let ι : equalCharacteristicLubinTateLevelField F n →ₐ[F.residueField⸨X⸩]
      SeparableClosure F.residueField⸨X⸩ :=
    (equalCharacteristicLubinTateLevelField F n).val
  apply ι.injective
  change ι (Polynomial.aeval
    (equalCharacteristicLubinTateUnitParameterLevelRoot F n a)
    (equalCharacteristicLubinTatePrimitivePolynomial F n)) = ι 0
  rw [← Polynomial.aeval_algHom_apply (f := ι), map_zero]
  rw [Polynomial.aeval_def,
    ← equalCharacteristicSeparableBaseHom_eq_algebraMap]
  change Polynomial.eval₂
    (equalCharacteristicSeparableBaseHom F)
    (equalCharacteristicLubinTateUnitParameterRoot F n a)
    (equalCharacteristicLubinTatePrimitivePolynomial F n) = 0
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    (equalCharacteristicLubinTateUnitParameterRoot_isRoot F n a)

/-- The algebra endomorphism sending the chosen primitive generator to the
explicit root attached to a finite unit parameter. -/
noncomputable def equalCharacteristicLubinTateUnitParameterAlgHom
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateLevelField F n →ₐ[F.residueField⸨X⸩]
      equalCharacteristicLubinTateLevelField F n :=
  (equalCharacteristicLubinTateLevelPowerBasis F n).lift
    (equalCharacteristicLubinTateUnitParameterLevelRoot F n a)
    (equalCharacteristicLubinTateUnitParameterLevelRoot_aeval_minpoly F n a)

/-- States the theorem `equalCharacteristicLubinTateUnitParameterAlgHom_apply_gen`. -/
@[simp]
theorem equalCharacteristicLubinTateUnitParameterAlgHom_apply_gen
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterAlgHom F n a
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
      equalCharacteristicLubinTateUnitParameterLevelRoot F n a := by
  exact (equalCharacteristicLubinTateLevelPowerBasis F n).lift_gen _ _

/-- The finite-dimensional algebra endomorphism is automatically an
automorphism. -/
noncomputable def equalCharacteristicLubinTateUnitParameterAlgEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateLevelField F n ≃ₐ[F.residueField⸨X⸩]
      equalCharacteristicLubinTateLevelField F n := by
  letI : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  exact AlgEquiv.ofBijective
    (equalCharacteristicLubinTateUnitParameterAlgHom F n a)
    (AlgHom.bijective (equalCharacteristicLubinTateUnitParameterAlgHom F n a))

/-- States the theorem `equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_gen`. -/
@[simp]
theorem equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_gen
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterAlgEquiv F n a
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
      equalCharacteristicLubinTateUnitParameterLevelRoot F n a := by
  rw [equalCharacteristicLubinTateUnitParameterAlgEquiv,
    AlgEquiv.ofBijective_apply,
    equalCharacteristicLubinTateUnitParameterAlgHom_apply_gen]

/-- The explicit map from finite unit parameters to the finite-level Galois
group. -/
noncomputable def equalCharacteristicLubinTateUnitParameterToGal
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateUnitParameter F n →
      Gal((equalCharacteristicLubinTateLevelField F n) /
        F.residueField⸨X⸩) :=
  equalCharacteristicLubinTateUnitParameterAlgEquiv F n

/-- Faithfulness of the bracket action makes the parameter-to-automorphism
map injective. -/
theorem equalCharacteristicLubinTateUnitParameterToGal_injective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Injective
      (equalCharacteristicLubinTateUnitParameterToGal F n) := by
  intro a b hab
  apply equalCharacteristicLubinTateUnitParameterLevelRoot_injective F n
  have hgen := congrArg
    (fun σ : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩) =>
        σ (equalCharacteristicLubinTateLevelPowerBasis F n).gen) hab
  simpa [equalCharacteristicLubinTateUnitParameterToGal] using hgen

/-- Provides the instance `equalCharacteristicLubinTateLevelField_galFinite`. -/
noncomputable instance equalCharacteristicLubinTateLevelField_galFinite
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Finite (Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩)) := by
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let : Module.Free F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    Module.Free.of_divisionRing _ _
  let : Finite
      ((equalCharacteristicLubinTateLevelField F n) →ₐ[
        F.residueField⸨X⸩]
        (equalCharacteristicLubinTateLevelField F n)) :=
    Finite.algHom _ _ _
  exact Finite.algEquiv

/-- The automorphism group of a level field has cardinality equal to the
degree of the extension. -/
theorem equalCharacteristicLubinTateLevelField_natCard_gal
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Nat.card (Gal((equalCharacteristicLubinTateLevelField F n) /
        F.residueField⸨X⸩)) =
      Module.finrank F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelField F n) := by
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  apply Nat.le_antisymm
  · rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  · calc
      Module.finrank F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n) =
          Nat.card (equalCharacteristicLubinTateUnitParameter F n) := by
            rw [equalCharacteristicLubinTateLevelField_finrank,
              equalCharacteristicLubinTateUnitParameter_natCard]
      _ ≤ Nat.card (Gal((equalCharacteristicLubinTateLevelField F n) /
          F.residueField⸨X⸩)) :=
        Nat.card_le_card_of_injective
          (equalCharacteristicLubinTateUnitParameterToGal F n)
          (equalCharacteristicLubinTateUnitParameterToGal_injective F n)

/-- Every equal-characteristic Lubin--Tate level field constructed here is
Galois over the Laurent-series base. -/
theorem equalCharacteristicLubinTateLevelField_isGalois
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    IsGalois F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) := by
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  exact IsGalois.of_card_aut_eq_finrank F.residueField⸨X⸩
    (equalCharacteristicLubinTateLevelField F n)
    (equalCharacteristicLubinTateLevelField_natCard_gal F n)

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedPrimitiveAction
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: primitive division points in the completed level

The completed level used in the proof of the completed theta-intertwining theorem is the splitting field of the
base-changed primitive division polynomial.  This file records that its chosen
root is genuinely primitive of level `n + 1`: it is killed by the next
Lubin--Tate iterate, but not by the preceding one.  These statements are the
algebraic input for extending arithmetic Frobenius to the completed level.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The coefficientwise Laurent-series algebra used by the completed
unramified base.  It is kept local so importing this file does not change
global type-class search. -/
noncomputable local instance equalCharacteristicCompletedPrimitiveActionBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

/-- The coefficientwise Laurent base map into the completed level field. -/
noncomputable def equalCharacteristicCompletedLevelBaseHom
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.residueField⸨X⸩ →+*
      equalCharacteristicCompletedLevelField F n :=
  (algebraMap
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)).comp
    (algebraMap F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField))

/-- The residue-field coefficient map into the completed level. -/
noncomputable def equalCharacteristicCompletedLevelResidueHom
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.residueField →+* equalCharacteristicCompletedLevelField F n :=
  (equalCharacteristicCompletedLevelBaseHom F n).comp
    (algebraMap F.residueField F.residueField⸨X⸩)

/-- States the theorem `equalCharacteristicCompletedLevelBaseHom_uniformizer`. -/
@[simp]
theorem equalCharacteristicCompletedLevelBaseHom_uniformizer
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicCompletedLevelBaseHom F n
        (equalCharacteristicLaurentUniformizer F) =
      equalCharacteristicCompletedLevelUniformizer F n := by
  rw [equalCharacteristicCompletedLevelBaseHom, RingHom.comp_apply,
    equalCharacteristicCompletedBase_algebraMap_uniformizer]
  rfl

/-- The chosen root in the completed splitting field is killed at level
`n + 1`. -/
theorem equalCharacteristicCompletedPrimitiveRoot_torsion
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicCompletedLevelUniformizer F n) (n + 1)
      (equalCharacteristicCompletedPrimitiveRoot F n) := by
  let t := equalCharacteristicCompletedLevelUniformizer F n
  let x := equalCharacteristicCompletedPrimitiveRoot F n
  let y := equalCharacteristicLubinTateAmbientPiIterate F t n x
  have heq : y ^ (Nat.card F.residueField - 1) + t = 0 := by
    simpa only [t, x, y] using
      (equalCharacteristicCompletedPrimitiveRoot_equation F n)
  change equalCharacteristicLubinTateAmbientPiIterate F t (n + 1) x = 0
  rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
    ← equalCharacteristicLubinTateAmbientPiEnd_iterate]
  change equalCharacteristicLubinTateAmbientPiEnd F t y = 0
  rw [equalCharacteristicLubinTateAmbientPiEnd_apply]
  calc
    y ^ Nat.card F.residueField + t * y =
        y * (y ^ (Nat.card F.residueField - 1) + t) := by
      rw [mul_add, mul_comm t y, ← pow_succ']
      rw [Nat.sub_add_cancel
        (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')]
    _ = 0 := by rw [heq, mul_zero]

/-- The chosen completed root is not already killed at level `n`. -/
theorem equalCharacteristicCompletedPrimitiveRoot_not_torsion_pred
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    ¬ IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicCompletedLevelUniformizer F n) n
      (equalCharacteristicCompletedPrimitiveRoot F n) := by
  intro hpred
  have heq := equalCharacteristicCompletedPrimitiveRoot_equation F n
  rw [hpred, zero_pow, zero_add] at heq
  · have hne :
        equalCharacteristicCompletedLevelBaseHom F n
              (equalCharacteristicLaurentUniformizer F) ≠
            equalCharacteristicCompletedLevelBaseHom F n 0 :=
      (equalCharacteristicCompletedLevelBaseHom F n).injective.ne
        (equalCharacteristicLaurentUniformizer_ne_zero F)
    exact hne (by simpa using heq)
  · exact Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- In particular, the chosen completed primitive point is nonzero. -/
theorem equalCharacteristicCompletedPrimitiveRoot_ne_zero
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicCompletedPrimitiveRoot F n ≠ 0 := by
  intro hzero
  apply equalCharacteristicCompletedPrimitiveRoot_not_torsion_pred F n
  change equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicCompletedLevelUniformizer F n) n
      (equalCharacteristicCompletedPrimitiveRoot F n) = 0
  rw [hzero, map_zero]

/-- The bracket image of the completed primitive point attached to a
power-series unit. -/
noncomputable def equalCharacteristicCompletedUnitRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicCompletedLevelField F n :=
  equalCharacteristicLubinTateAmbientBracket F
    (equalCharacteristicCompletedLevelResidueHom F n)
    (equalCharacteristicCompletedLevelUniformizer F n) (n + 1)
    (a : F.residueField⟦X⟧)
    (equalCharacteristicCompletedPrimitiveRoot F n)

/-- Every unit bracket of the chosen completed point is again a root of the
completed primitive polynomial. -/
theorem equalCharacteristicCompletedUnitRoot_isRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    ((equalCharacteristicCompletedPrimitivePolynomial F n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n))).IsRoot
      (equalCharacteristicCompletedUnitRoot F n a) := by
  let z := equalCharacteristicCompletedUnitRoot F n a
  let x := equalCharacteristicCompletedPrimitiveRoot F n
  let t := equalCharacteristicCompletedLevelUniformizer F n
  let ι := equalCharacteristicCompletedLevelResidueHom F n
  let c := PowerSeries.coeff 0 (a : F.residueField⟦X⟧)
  have hc : c ≠ 0 := powerSeries_unit_coeff_zero_ne_zero a
  have hcpow : c ^ (Nat.card F.residueField - 1) = 1 := by
    let := Fintype.ofFinite F.residueField
    simpa only [Nat.card_eq_fintype_card] using
      FiniteField.pow_card_sub_one_eq_one c hc
  have hziterate :
      equalCharacteristicLubinTateAmbientPiIterate F t n z =
        ι c * equalCharacteristicLubinTateAmbientPiIterate F t n x := by
    simpa [z, x, t, ι, c, equalCharacteristicCompletedUnitRoot] using
      equalCharacteristicLubinTateAmbientPrimitive_iterate_bracket F
        (equalCharacteristicCompletedLevelResidueHom F n)
        (equalCharacteristicCompletedLevelUniformizer F n) n
        (a : F.residueField⟦X⟧)
        (equalCharacteristicCompletedPrimitiveRoot F n)
        (equalCharacteristicCompletedPrimitiveRoot_torsion F n)
  have hxEquation := equalCharacteristicCompletedPrimitiveRoot_equation F n
  have hzEquation :
      equalCharacteristicLubinTateAmbientPiIterate F t n z ^
            (Nat.card F.residueField - 1) + t = 0 := by
    rw [hziterate, mul_pow, ← map_pow, hcpow, map_one, one_mul]
    exact hxEquation
  change Polynomial.eval z
      ((equalCharacteristicCompletedPrimitivePolynomial F n).map
        (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicCompletedLevelField F n))) = 0
  unfold equalCharacteristicCompletedPrimitivePolynomial
  rw [Polynomial.eval_map, Polynomial.eval₂_map,
    equalCharacteristicLubinTatePrimitivePolynomial_eval₂]
  have ht :
      ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)).comp
          (algebraMap F.residueField⸨X⸩
            (equalCharacteristicCompletedUnramifiedField F.residueField)))
          (equalCharacteristicLaurentUniformizer F) =
        equalCharacteristicCompletedLevelUniformizer F n := by
    rw [RingHom.comp_apply,
      equalCharacteristicCompletedBase_algebraMap_uniformizer]
    rfl
  rw [ht]
  exact hzEquation

/-- A truncated bracket is a polynomial expression in its input over the
completed-unramified base. -/
theorem equalCharacteristicCompletedAmbientBracket_mem_adjoin
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n m : ℕ) (a : F.residueField⟦X⟧)
    (z : equalCharacteristicCompletedLevelField F n) :
    equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicCompletedLevelResidueHom F n)
        (equalCharacteristicCompletedLevelUniformizer F n) m a z ∈
      Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({z} : Set (equalCharacteristicCompletedLevelField F n)) := by
  let A := equalCharacteristicCompletedUnramifiedField F.residueField
  let E := equalCharacteristicCompletedLevelField F n
  let t : E := equalCharacteristicCompletedLevelUniformizer F n
  let S : Subalgebra A E := Algebra.adjoin A ({z} : Set E)
  have hz : z ∈ S := Algebra.subset_adjoin (Set.mem_singleton z)
  have ht : t ∈ S := by
    change algebraMap A E (equalCharacteristicCompletedBaseUniformizer F) ∈ S
    exact S.algebraMap_mem _
  have hcoeff (c : F.residueField) :
      equalCharacteristicCompletedLevelResidueHom F n c ∈ S := by
    rw [equalCharacteristicCompletedLevelResidueHom, RingHom.comp_apply,
      equalCharacteristicCompletedLevelBaseHom, RingHom.comp_apply]
    exact S.algebraMap_mem _
  have hiterate (i : ℕ) :
      equalCharacteristicLubinTateAmbientPiIterate F t i z ∈ S := by
    induction i with
    | zero =>
        rw [equalCharacteristicLubinTateAmbientPiIterate, pow_zero]
        exact hz
    | succ i ih =>
        rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
          ← equalCharacteristicLubinTateAmbientPiEnd_iterate,
          equalCharacteristicLubinTateAmbientPiEnd_apply]
        exact S.add_mem (S.pow_mem ih _) (S.mul_mem ht ih)
  rw [equalCharacteristicLubinTateAmbientBracket_apply]
  exact S.sum_mem fun i _ ↦ S.mul_mem (hcoeff _) (hiterate i)

/-- The image of the completed primitive point attached to a visible unit
parameter. -/
noncomputable def equalCharacteristicCompletedUnitParameterRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicCompletedLevelField F n :=
  equalCharacteristicCompletedUnitRoot F n
    (equalCharacteristicLubinTateUnitParameterUnit F n a)

/-- Distinct visible unit parameters give distinct completed primitive
points. -/
theorem equalCharacteristicCompletedUnitParameterRoot_injective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Injective (equalCharacteristicCompletedUnitParameterRoot F n) := by
  intro a b hab
  apply equalCharacteristicLubinTateUnitParameter_eq_of_coeff_eq F n a b
  exact equalCharacteristicLubinTateAmbientPrimitive_bracket_eq_coeff F
    (equalCharacteristicCompletedLevelResidueHom F n)
    (equalCharacteristicCompletedLevelUniformizer F n) n
    (equalCharacteristicCompletedPrimitiveRoot F n)
    (equalCharacteristicCompletedPrimitiveRoot_torsion F n)
    (equalCharacteristicCompletedPrimitiveRoot_not_torsion_pred F n)
    (equalCharacteristicLubinTateUnitParameterSeries F n a)
    (equalCharacteristicLubinTateUnitParameterSeries F n b) hab

/-- Every visible unit bracket of the chosen completed point is again a
root of the completed primitive polynomial. -/
theorem equalCharacteristicCompletedUnitParameterRoot_isRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    ((equalCharacteristicCompletedPrimitivePolynomial F n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n))).IsRoot
      (equalCharacteristicCompletedUnitParameterRoot F n a) := by
  simpa [equalCharacteristicCompletedUnitParameterRoot] using
    equalCharacteristicCompletedUnitRoot_isRoot F n
      (equalCharacteristicLubinTateUnitParameterUnit F n a)

/-- Base change to the completed maximal-unramified field preserves
separability of the primitive polynomial. -/
theorem equalCharacteristicCompletedPrimitivePolynomial_separable
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedPrimitivePolynomial F n).Separable := by
  unfold equalCharacteristicCompletedPrimitivePolynomial
  exact (equalCharacteristicLubinTatePrimitivePolynomial_separable F n).map

/-- A visible unit parameter, regarded as an element of the full root set
in the completed splitting field. -/
noncomputable def equalCharacteristicCompletedUnitParameterRootSet
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    (equalCharacteristicCompletedPrimitivePolynomial F n).rootSet
      (equalCharacteristicCompletedLevelField F n) :=
  ⟨equalCharacteristicCompletedUnitParameterRoot F n a,
    Polynomial.mem_rootSet.mpr
      ⟨(equalCharacteristicCompletedPrimitivePolynomial_monic F n).ne_zero,
        by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]
          exact equalCharacteristicCompletedUnitParameterRoot_isRoot F n a⟩⟩

/-- States the theorem `equalCharacteristicCompletedUnitParameterRootSet_injective`. -/
theorem equalCharacteristicCompletedUnitParameterRootSet_injective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Injective (equalCharacteristicCompletedUnitParameterRootSet F n) := by
  intro a b hab
  apply equalCharacteristicCompletedUnitParameterRoot_injective F n
  exact congrArg Subtype.val hab

/-- The completed primitive polynomial has precisely the expected number
of roots in its splitting field. -/
theorem equalCharacteristicCompletedPrimitiveRootSet_natCard
    (F : LocalField.{u, v} K) (n : ℕ) :
    Nat.card
        ((equalCharacteristicCompletedPrimitivePolynomial F n).rootSet
          (equalCharacteristicCompletedLevelField F n)) =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  rw [Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree
      (equalCharacteristicCompletedPrimitivePolynomial_separable F n)
      (equalCharacteristicCompletedPrimitivePolynomial_splits F n),
    equalCharacteristicCompletedPrimitivePolynomial_natDegree]

/-- Visible unit parameters enumerate every root after passage to the
completed maximal-unramified base. -/
theorem equalCharacteristicCompletedUnitParameterRootSet_bijective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Bijective
      (equalCharacteristicCompletedUnitParameterRootSet F n) := by
  apply (Nat.bijective_iff_injective_and_card
    (equalCharacteristicCompletedUnitParameterRootSet F n)).mpr
  exact ⟨equalCharacteristicCompletedUnitParameterRootSet_injective F n,
    (equalCharacteristicLubinTateUnitParameter_natCard F n).trans
      (equalCharacteristicCompletedPrimitiveRootSet_natCard F n).symm⟩

/-- Every parameter root is a polynomial expression in the chosen completed
primitive point, with coefficients in the completed-unramified base. -/
theorem equalCharacteristicCompletedUnitParameterRoot_mem_adjoin
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicCompletedUnitParameterRoot F n a ∈
      Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({equalCharacteristicCompletedPrimitiveRoot F n} :
          Set (equalCharacteristicCompletedLevelField F n)) := by
  let A := equalCharacteristicCompletedUnramifiedField F.residueField
  let E := equalCharacteristicCompletedLevelField F n
  let x : E := equalCharacteristicCompletedPrimitiveRoot F n
  let t : E := equalCharacteristicCompletedLevelUniformizer F n
  let S : Subalgebra A E := Algebra.adjoin A ({x} : Set E)
  have hx : x ∈ S := Algebra.subset_adjoin (Set.mem_singleton x)
  have ht : t ∈ S := by
    change algebraMap A E (equalCharacteristicCompletedBaseUniformizer F) ∈ S
    exact S.algebraMap_mem _
  have hcoeff (c : F.residueField) :
      equalCharacteristicCompletedLevelResidueHom F n c ∈ S := by
    rw [equalCharacteristicCompletedLevelResidueHom, RingHom.comp_apply,
      equalCharacteristicCompletedLevelBaseHom, RingHom.comp_apply]
    exact S.algebraMap_mem _
  have hiterate (i : ℕ) :
      equalCharacteristicLubinTateAmbientPiIterate F t i x ∈ S := by
    induction i with
    | zero =>
        rw [equalCharacteristicLubinTateAmbientPiIterate, pow_zero]
        exact hx
    | succ i ih =>
        rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
          ← equalCharacteristicLubinTateAmbientPiEnd_iterate,
          equalCharacteristicLubinTateAmbientPiEnd_apply]
        exact S.add_mem (S.pow_mem ih _) (S.mul_mem ht ih)
  change equalCharacteristicLubinTateAmbientBracket F
      (equalCharacteristicCompletedLevelResidueHom F n) t (n + 1)
      (equalCharacteristicLubinTateUnitParameterSeries F n a) x ∈ S
  rw [equalCharacteristicLubinTateAmbientBracket_apply]
  exact S.sum_mem fun i _ ↦
    S.mul_mem (hcoeff _) (hiterate i)

/-- All roots of the completed primitive polynomial lie in the field
generated by the chosen primitive point. -/
theorem equalCharacteristicCompletedPrimitiveRootSet_subset_adjoin
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    ((equalCharacteristicCompletedPrimitivePolynomial F n).rootSet
        (equalCharacteristicCompletedLevelField F n) :
      Set (equalCharacteristicCompletedLevelField F n)) ⊆
      Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({equalCharacteristicCompletedPrimitiveRoot F n} :
          Set (equalCharacteristicCompletedLevelField F n)) := by
  intro y hy
  let yroot :
      (equalCharacteristicCompletedPrimitivePolynomial F n).rootSet
        (equalCharacteristicCompletedLevelField F n) := ⟨y, hy⟩
  obtain ⟨a, ha⟩ :=
    (equalCharacteristicCompletedUnitParameterRootSet_bijective F n).surjective
      yroot
  have hay : equalCharacteristicCompletedUnitParameterRoot F n a = y :=
    congrArg Subtype.val ha
  rw [← hay]
  exact equalCharacteristicCompletedUnitParameterRoot_mem_adjoin F n a

/-- The chosen completed primitive point generates the completed splitting
field. -/
theorem equalCharacteristicCompletedPrimitiveRoot_adjoin_eq_top
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({equalCharacteristicCompletedPrimitiveRoot F n} :
          Set (equalCharacteristicCompletedLevelField F n)) = ⊤ := by
  have hall :
      Algebra.adjoin
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          ((equalCharacteristicCompletedPrimitivePolynomial F n).rootSet
            (equalCharacteristicCompletedLevelField F n) :
            Set (equalCharacteristicCompletedLevelField F n)) ≤
        Algebra.adjoin
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          ({equalCharacteristicCompletedPrimitiveRoot F n} :
            Set (equalCharacteristicCompletedLevelField F n)) :=
    Algebra.adjoin_le
      (equalCharacteristicCompletedPrimitiveRootSet_subset_adjoin F n)
  rw [equalCharacteristicCompletedPrimitivePolynomial_adjoin_rootSet] at hall
  exact top_unique hall

/-- Every unit bracket of a primitive point is again a primitive generator
of the completed level field. -/
theorem equalCharacteristicCompletedUnitRoot_adjoin_eq_top
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({equalCharacteristicCompletedUnitRoot F n a} :
          Set (equalCharacteristicCompletedLevelField F n)) = ⊤ := by
  let x := equalCharacteristicCompletedPrimitiveRoot F n
  let y := equalCharacteristicCompletedUnitRoot F n a
  let ι := equalCharacteristicCompletedLevelResidueHom F n
  let t := equalCharacteristicCompletedLevelUniformizer F n
  have hrecover :
      equalCharacteristicLubinTateAmbientBracket F ι t (n + 1)
          ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) y = x := by
    change equalCharacteristicLubinTateAmbientBracket F ι t (n + 1)
        ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
        (equalCharacteristicLubinTateAmbientBracket F ι t (n + 1)
          (a : F.residueField⟦X⟧) x) = x
    rw [← equalCharacteristicLubinTateAmbientBracket_mul_apply_of_torsion
      F ι t (n + 1)
      ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
      (a : F.residueField⟦X⟧) x
      (equalCharacteristicCompletedPrimitiveRoot_torsion F n)]
    have hmul :
        ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) *
            (↑a : F.residueField⟦X⟧) = 1 := by
      exact Units.inv_mul a
    rw [hmul]
    have hC := congrArg
      (fun f : AddMonoid.End (equalCharacteristicCompletedLevelField F n) ↦
        f x)
      (equalCharacteristicLubinTateAmbientBracket_C F ι t n
        (1 : F.residueField))
    change equalCharacteristicLubinTateAmbientBracket F ι t (n + 1)
        (PowerSeries.C 1) x =
      equalCharacteristicLubinTateAmbientCoefficientEnd F ι 1 x at hC
    simpa using hC
  have hxmem :
      x ∈ Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ({y} : Set (equalCharacteristicCompletedLevelField F n)) := by
    rw [← hrecover]
    exact equalCharacteristicCompletedAmbientBracket_mem_adjoin F n (n + 1)
      ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) y
  have hle :
      Algebra.adjoin
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          ({x} : Set (equalCharacteristicCompletedLevelField F n)) ≤
        Algebra.adjoin
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          ({y} : Set (equalCharacteristicCompletedLevelField F n)) := by
    apply Algebra.adjoin_le
    intro z hz
    simpa only [Set.mem_singleton_iff] using hz ▸ hxmem
  rw [show Algebra.adjoin
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      ({x} : Set (equalCharacteristicCompletedLevelField F n)) = ⊤ by
        simpa [x] using equalCharacteristicCompletedPrimitiveRoot_adjoin_eq_top F n]
      at hle
  exact top_unique hle

/-- The chosen completed primitive point is integral over the completed
unramified base. -/
theorem equalCharacteristicCompletedPrimitiveRoot_isIntegral
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsIntegral
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedPrimitiveRoot F n) := by
  refine ⟨equalCharacteristicCompletedPrimitivePolynomial F n,
    equalCharacteristicCompletedPrimitivePolynomial_monic F n, ?_⟩
  rw [← Polynomial.eval_map]
  exact equalCharacteristicCompletedPrimitiveRoot_isRoot F n

/-- The completed primitive polynomial is the minimal polynomial of the
chosen primitive point. -/
theorem equalCharacteristicCompletedPrimitiveRoot_minpoly
    (F : LocalField.{u, v} K) (n : ℕ) :
    minpoly (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedPrimitiveRoot F n) =
      equalCharacteristicCompletedPrimitivePolynomial F n := by
  have hroot :
      Polynomial.aeval (equalCharacteristicCompletedPrimitiveRoot F n)
          (equalCharacteristicCompletedPrimitivePolynomial F n) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact equalCharacteristicCompletedPrimitiveRoot_isRoot F n
  have hmin := minpoly.eq_of_irreducible
    (equalCharacteristicCompletedPrimitivePolynomial_irreducible F n) hroot
  rw [(equalCharacteristicCompletedPrimitivePolynomial_monic F n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

/-- The power basis generated by the completed primitive division point. -/
noncomputable def equalCharacteristicCompletedPrimitivePowerBasis
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    PowerBasis
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  PowerBasis.ofAdjoinEqTop
    (equalCharacteristicCompletedPrimitiveRoot_isIntegral F n)
    (equalCharacteristicCompletedPrimitiveRoot_adjoin_eq_top F n)

/-- States the theorem `equalCharacteristicCompletedPrimitivePowerBasis_gen`. -/
@[simp]
theorem equalCharacteristicCompletedPrimitivePowerBasis_gen
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicCompletedPrimitivePowerBasis F n).gen =
      equalCharacteristicCompletedPrimitiveRoot F n :=
  PowerBasis.ofAdjoinEqTop_gen _ _

end EqualCharacteristic
end LubinTate

end

end
