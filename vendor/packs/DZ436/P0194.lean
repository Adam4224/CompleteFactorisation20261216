-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.Order.Floor.Ring
public import DZ436.P0135
public import DZ436.P0118
public import DZ436.P0170
public import DZ436.P0115
public import DZ436.P0175
public import DZ436.P0184
public import DZ436.P0174
public import DZ436.P0169
public import DZ436.P0190
public import DZ436.P0188
public import DZ436.P0179
public import DZ436.P0076

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Filtered.Core
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Filtered local reciprocity

The principal-unit filtration transported to a finite Abelian Galois group by
the local Artin map.  Its comparison with upper ramification groups is the
filtered reciprocity theorem; this file first records the Artin side and its
conductor cutoff without assuming that comparison.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalClassFieldTheory LocalFieldTheory RamificationTheory

/-- The image of the `n`-th principal-unit group under finite Abelian local
reciprocity. -/
def artinPrincipalUnitGroup
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (n : ℕ) : Subgroup (Gal(L / K)) :=
  (LocalFieldTheory.fieldPrincipalUnits K n).map (abelianLocalArtinMonoidHom K L)

/-- The Artin images of principal units form an antitone filtration. -/
theorem artinPrincipalUnitGroup_antitone
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    {m n : ℕ} (hmn : m ≤ n) :
    artinPrincipalUnitGroup K L n ≤ artinPrincipalUnitGroup K L m :=
  Subgroup.map_mono (fieldPrincipalUnits_antitone K hmn)

/-- The Artin image of the `n`-th principal units is trivial exactly from the
conductor exponent onward. -/
theorem artinPrincipalUnitGroup_eq_bot_iff
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (n : ℕ) :
    artinPrincipalUnitGroup K L n = ⊥ ↔
      localConductorExponent K L ≤ n := by
  rw [localConductorExponent_le_iff]
  constructor
  · intro h x hx
    rw [← abelianLocalArtinMonoidHom_ker K L, MonoidHom.mem_ker]
    have hmem :
        abelianLocalArtinMonoidHom K L x ∈
          artinPrincipalUnitGroup K L n :=
      ⟨x, hx, rfl⟩
    rw [h] at hmem
    exact hmem
  · intro h
    apply le_antisymm
    · rintro y ⟨x, hx, rfl⟩
      rw [← abelianLocalArtinMonoidHom_ker K L] at h
      exact h hx
    · exact bot_le

/-- Before the conductor exponent the Artin image of principal units is
nontrivial, and only then. -/
theorem artinPrincipalUnitGroup_ne_bot_iff
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (n : ℕ) :
    artinPrincipalUnitGroup K L n ≠ ⊥ ↔
      n < localConductorExponent K L := by
  simpa only [not_le] using
    not_congr (artinPrincipalUnitGroup_eq_bot_iff K L n)

/-- Restriction along a tower of finite Abelian extensions carries the Artin
image of each principal-unit group onto the corresponding image downstairs. -/
theorem artinPrincipalUnitGroup_map_intermediateFieldRestrict
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (n : ℕ) :
    Subgroup.map
        (intermediateFieldRestrictNormalHom E F hEF)
        (artinPrincipalUnitGroup K F n) =
      artinPrincipalUnitGroup K E n := by
  unfold artinPrincipalUnitGroup
  rw [Subgroup.map_map]
  rw [abelianLocalArtinMonoidHom_restrict K E F hEF]

/-- The real-indexed step filtration obtained by applying local reciprocity
to the principal-unit filtration. -/
def artinPrincipalUnitStepGroup
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (t : ℝ) : Subgroup (Gal(L / K)) :=
  natCeilStepFiltration (artinPrincipalUnitGroup K L) t

/-- Restriction along a tower carries the real-indexed Artin principal-unit
step filtration onto the corresponding filtration downstairs. -/
theorem artinPrincipalUnitStepGroup_map_intermediateFieldRestrict
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (t : ℝ) :
    Subgroup.map
        (intermediateFieldRestrictNormalHom E F hEF)
        (artinPrincipalUnitStepGroup K F t) =
      artinPrincipalUnitStepGroup K E t := by
  exact artinPrincipalUnitGroup_map_intermediateFieldRestrict
    K E F hEF ⌈t⌉₊

/-- Filtered reciprocity at nonnegative indices descends through a finite
Abelian tower whenever the chosen upper filtrations are compatible with
restriction.  The index `-1` is outside the principal-unit comparison and is
handled separately in Hasse--Arf. -/
theorem filteredLocalReciprocity_descends
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (upperE : ℝ → Subgroup (Gal(E / K)))
    (upperF : ℝ → Subgroup (Gal(F / K)))
    (hupper : ∀ t,
      Subgroup.map
          (intermediateFieldRestrictNormalHom E F hEF)
          (upperF t) =
        upperE t)
    (hcover : ∀ t, 0 ≤ t →
      artinPrincipalUnitStepGroup K F t = upperF t)
    (t : ℝ) (ht : 0 ≤ t) :
    artinPrincipalUnitStepGroup K E t = upperE t := by
  rw [← hupper t, ← hcover t ht]
  exact (artinPrincipalUnitStepGroup_map_intermediateFieldRestrict
    K E F hEF t).symm

/-- A jump of the Artin principal-unit step filtration. -/
def IsArtinPrincipalUnitJump
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (t : ℝ) : Prop :=
  IsNatCeilStepFiltrationJump (artinPrincipalUnitGroup K L) t

/-- At an integer index, an Artin principal-unit jump is exactly a change
between two consecutive principal-unit images. -/
theorem isArtinPrincipalUnitJump_natCast_iff
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (n : ℕ) :
    IsArtinPrincipalUnitJump K L (n : ℝ) ↔
      artinPrincipalUnitGroup K L n ≠
        artinPrincipalUnitGroup K L (n + 1) := by
  exact isNatCeilStepFiltrationJump_natCast_iff
    (fun _ _ hmn => artinPrincipalUnitGroup_antitone K L hmn) n

/-- Every jump of the Artin principal-unit filtration is an integer.  The
remaining filtered-reciprocity task is to identify this filtration with the
actual upper ramification filtration. -/
theorem isArtinPrincipalUnitJump_integer
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    {t : ℝ} (ht : IsArtinPrincipalUnitJump K L t) :
    ∃ n : ℕ, t = n := by
  exact isNatCeilStepFiltrationJump_integer
    (fun _ _ hmn => artinPrincipalUnitGroup_antitone K L hmn) ht

/-- A positive conductor exponent produces a final nontrivial Artin
principal-unit jump one step before the conductor. -/
theorem exists_lastArtinPrincipalUnitJump_of_conductor_pos
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hcond : 0 < localConductorExponent K L) :
    ∃ n : ℕ,
      localConductorExponent K L = n + 1 ∧
        IsArtinPrincipalUnitJump K L (n : ℝ) := by
  obtain ⟨n, hn⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcond)
  refine ⟨n, hn, ?_⟩
  rw [isArtinPrincipalUnitJump_natCast_iff]
  have hn_ne :
      artinPrincipalUnitGroup K L n ≠ ⊥ := by
    rw [artinPrincipalUnitGroup_ne_bot_iff]
    omega
  have hsucc :
      artinPrincipalUnitGroup K L (n + 1) = ⊥ := by
    rw [artinPrincipalUnitGroup_eq_bot_iff]
    omega
  intro hsame
  apply hn_ne
  rw [hsame, hsucc]

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Filtered.Compositum
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Filtered reciprocity for a compositum

At a nonnegative ramification index, an unramified factor contributes
trivially to both the principal-unit Artin image and the upper ramification
group.  Equality on the other factor can then be recovered upstairs from the
joint injectivity of the two restriction maps.
-/

noncomputable section

namespace LocalClassFieldTheory

open RamificationTheory.LocalField
open RamificationTheory

open LocalClassFieldTheory
open LocalFieldTheory
open scoped ValuativeRel

/-- Filtered local reciprocity ascends from one factor of a compositum when
both filtrations restrict trivially to the other factor. -/
theorem filteredLocalReciprocity_of_compositum
    (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (E₁ E₂ F : IntermediateField K (SeparableClosure K))
    (hE₁ : E₁ ≤ F) (hE₂ : E₂ ≤ F)
    [FiniteDimensional K E₁] [FiniteDimensional K E₂]
    [FiniteDimensional K F]
    [IsAbelianGalois K E₁] [IsAbelianGalois K E₂]
    [IsAbelianGalois K F]
    (hsup : E₁ ⊔ E₂ = F)
    (t : ℝ)
    (hArtin₁ : artinPrincipalUnitStepGroup K E₁ t = ⊥)
    (hUpper₁ : localUpperRamificationGroup K E₁ t = ⊥)
    (hfiltered₂ :
      artinPrincipalUnitStepGroup K E₂ t =
        localUpperRamificationGroup K E₂ t) :
    artinPrincipalUnitStepGroup K F t =
      localUpperRamificationGroup K F t := by
  let r₁ := intermediateFieldRestrictNormalHom E₁ F hE₁
  let r₂ := intermediateFieldRestrictNormalHom E₂ F hE₂
  apply
    subgroup_eq_of_prod_map_injective_of_left_maps_eq_bot
      r₁ r₂
      (intermediateFieldRestrictNormalHom_prod_injective_of_sup_eq
        K E₁ E₂ F hE₁ hE₂ hsup)
  · calc
      (artinPrincipalUnitStepGroup K F t).map r₁ =
          artinPrincipalUnitStepGroup K E₁ t := by
        simpa [r₁] using
          artinPrincipalUnitStepGroup_map_intermediateFieldRestrict
            K E₁ F hE₁ t
      _ = ⊥ := hArtin₁
  · calc
      (localUpperRamificationGroup K F t).map r₁ =
          localUpperRamificationGroup K E₁ t := by
        simpa [r₁] using
          localUpperRamificationGroup_map_restrict K E₁ F hE₁ t
      _ = ⊥ := hUpper₁
  · calc
      (artinPrincipalUnitStepGroup K F t).map r₂ =
          artinPrincipalUnitStepGroup K E₂ t := by
        simpa [r₂] using
          artinPrincipalUnitStepGroup_map_intermediateFieldRestrict
            K E₂ F hE₂ t
      _ = localUpperRamificationGroup K E₂ t := hfiltered₂
      _ = (localUpperRamificationGroup K F t).map r₂ := by
        symm
        simpa [r₂] using
          localUpperRamificationGroup_map_restrict K E₂ F hE₂ t

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.StandardArtinComparison
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Standard local Artin map on equal-characteristic Lubin--Tate levels

This file compares the principal-unit filtration transported by the standard
finite local Artin map with the actual upper ramification filtration of an
explicit equal-characteristic Lubin--Tate level.

The proof uses restriction to the lower Lubin--Tate level rather than a
pointwise comparison between the standard Artin map and the explicit
power-series action.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

universe v

namespace LocalClassFieldTheory

open RamificationTheory.LocalField
open RamificationTheory
open LubinTate

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LubinTate.EqualCharacteristic
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

private theorem natCard_ker_eq_pow_sub_of_surjective
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (ψ : G →* H) (hψ : Function.Surjective ψ)
    (q m n : ℕ) (hmn : m ≤ n) (hq : 1 < q)
    (hcardG : Nat.card G = (q - 1) * q ^ n)
    (hcardH : Nat.card H = (q - 1) * q ^ m) :
    Nat.card ψ.ker = q ^ (n - m) := by
  have hindex : ψ.ker.index = Nat.card H := by
    rw [Subgroup.index_ker,
      ψ.range_eq_top_of_surjective hψ,
      Subgroup.card_top]
  have hcardKerMul :
      Nat.card ψ.ker * Nat.card H = Nat.card G := by
    rw [← hindex]
    exact Subgroup.card_mul_index ψ.ker
  rw [hcardH, hcardG] at hcardKerMul
  have hfactor_pos : 0 < (q - 1) * q ^ m := by
    exact Nat.mul_pos (Nat.sub_pos_of_lt hq) (Nat.pow_pos (by omega))
  have hpow : q ^ n = q ^ m * q ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  apply Nat.eq_of_mul_eq_mul_left hfactor_pos
  calc
    ((q - 1) * q ^ m) * Nat.card ψ.ker =
        Nat.card ψ.ker * ((q - 1) * q ^ m) := Nat.mul_comm _ _
    _ = (q - 1) * q ^ n := hcardKerMul
    _ = ((q - 1) * q ^ m) * q ^ (n - m) := by
      rw [hpow, Nat.mul_assoc]

variable {K₀ : Type} [Field K₀]

/-- On a tower of explicit levels `m + 1 ≤ n + 1`, the standard local Artin
image of `U^(m + 1)` is the kernel of restriction to level `m + 1`. -/
theorem
    equalCharacteristicLubinTateArtinPrincipalUnitsImage_eq_restrictKer
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    {m n : ℕ} (hmn : m ≤ n) :
    let B := F.residueField⸨X⸩
    let E := equalCharacteristicLubinTateLevelField F m
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B E :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F m
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    (LocalFieldTheory.fieldPrincipalUnits B (m + 1)).map
        (abelianLocalArtinMonoidHom B L) =
      (intermediateFieldRestrictNormalHom E L
        (equalCharacteristicLubinTateLevelField_mono F hmn)).ker := by
  let B := F.residueField⸨X⸩
  let E := equalCharacteristicLubinTateLevelField F m
  let L := equalCharacteristicLubinTateLevelField F n
  let pi : Bˣ := (equalCharacteristicLaurentUniformizerUnit F)⁻¹
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B E :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F m
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let hEL : E ≤ L := equalCharacteristicLubinTateLevelField_mono F hmn
  let φ := abelianLocalArtinMonoidHom B L
  let ψ := intermediateFieldRestrictNormalHom E L hEL
  have hker :
      (ψ.comp φ).ker =
        Subgroup.zpowers pi ⊔ LocalFieldTheory.fieldPrincipalUnits B (m + 1) := by
    rw [show ψ.comp φ = abelianLocalArtinMonoidHom B E by
      exact abelianLocalArtinMonoidHom_restrict B E L hEL]
    rw [abelianLocalArtinMonoidHom_ker]
    change equalCharacteristicLubinTateNormSubgroup F m =
      Subgroup.zpowers pi ⊔ LocalFieldTheory.fieldPrincipalUnits B (m + 1)
    simpa [B, pi, LocalFieldTheory.uniformizerPrincipalSubgroup] using
      equalCharacteristicLubinTateNormSubgroup_eq_uniformizerPrincipalSubgroup
        F m
  have hZ : Subgroup.zpowers pi ≤ φ.ker := by
    rw [abelianLocalArtinMonoidHom_ker]
    change Subgroup.zpowers pi ≤
      equalCharacteristicLubinTateNormSubgroup F n
    rw [
      equalCharacteristicLubinTateNormSubgroup_eq_uniformizerPrincipalSubgroup]
    simp [B, pi, LocalFieldTheory.uniformizerPrincipalSubgroup]
  exact Subgroup.map_eq_ker_of_comp_ker_eq_sup_of_left_le_ker
    φ ψ (Subgroup.zpowers pi) (LocalFieldTheory.fieldPrincipalUnits B (m + 1))
    (abelianLocalArtinMonoidHom_surjective B L) hker hZ

/-- The explicitly chosen complete-DVF upper group agrees with the canonical
local upper ramification group on the same Lubin--Tate level field. -/
theorem
    equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (t : ℝ) :
    let B := F.residueField⸨X⸩
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    equalCharacteristicLubinTateRealUpperRamificationGroup F n t =
      localUpperRamificationGroup B L t := by
  let B := F.residueField⸨X⸩
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let base := localCompleteDVF B
  let targetLocal := chosenLocalExtensionCompleteDVF B L
  let targetLT := equalCharacteristicLubinTateLevelCompleteDVF F n
  let : base.valuation.HasExtension targetLT.valuation := by
    change
      (equalCharacteristicLubinTateBaseCompleteDVF F).valuation.HasExtension
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation
    exact equalCharacteristicLubinTateLevelCompleteDVF_hasExtension F n
  let huniqLocal :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base.toDVF targetLocal.toDVF :=
    chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension B L
  let huniqLT :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base.toDVF targetLT.toDVF := by
    change
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
        (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF
    exact
      equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
        F n
  have hvaluationSubring :
      targetLocal.valuation.valuationSubring =
        targetLT.valuation.valuationSubring := by
    exact
      (_root_.Valuation.isEquiv_iff_valuationSubring
        targetLocal.valuation targetLT.valuation).1
        (chosenLocalExtensionCompleteDVF_hasUniqueValuationExtension B L
          targetLT.valuation)
  change
    upperRamificationGroupOfUniqueExtension
        (base := base.toDVF) (target := targetLT.toDVF)
        huniqLT t =
      upperRamificationGroupOfUniqueExtension
        (base := base.toDVF) (target := targetLocal.toDVF)
        huniqLocal t
  exact
    (upperRamificationGroup_eq_of_valuationSubring_eq
      huniqLocal huniqLT hvaluationSubring t).symm

/-- For `1 ≤ k ≤ n + 1`, the `k`-th upper ramification group of level
`n + 1` is the kernel of restriction to level `k`. -/
theorem
    equalCharacteristicLubinTateRealUpperRamificationGroup_eq_restrictKer
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    let B := F.residueField⸨X⸩
    let m := k - 1
    let E := equalCharacteristicLubinTateLevelField F m
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B E :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F m
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    equalCharacteristicLubinTateRealUpperRamificationGroup F n (k : ℝ) =
      (intermediateFieldRestrictNormalHom E L
        (equalCharacteristicLubinTateLevelField_mono F
          (Nat.sub_le_iff_le_add.2 hkn))).ker := by
  let B := F.residueField⸨X⸩
  let m := k - 1
  let E := equalCharacteristicLubinTateLevelField F m
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B E :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F m
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let : IsAbelianGalois B E :=
    equalCharacteristicLubinTateLevelField_isAbelianGalois F m
  let : IsAbelianGalois B L :=
    equalCharacteristicLubinTateLevelField_isAbelianGalois F n
  let hmn : m ≤ n := by
    simpa only [m] using Nat.sub_le_iff_le_add.2 hkn
  let hEL : E ≤ L := equalCharacteristicLubinTateLevelField_mono F hmn
  let ψ := intermediateFieldRestrictNormalHom E L hEL
  have hmap :
      Subgroup.map ψ
          (equalCharacteristicLubinTateRealUpperRamificationGroup
            F n (k : ℝ)) =
        equalCharacteristicLubinTateRealUpperRamificationGroup
          F m (k : ℝ) := by
    rw [
      equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup,
      equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup]
    exact localUpperRamificationGroup_map_restrict B E L hEL (k : ℝ)
  have hkm : k ≤ m + 1 := by
    dsimp only [m]
    omega
  have hcardLower :
      Nat.card
          (equalCharacteristicLubinTateRealUpperRamificationGroup
            F m (k : ℝ)) = 1 := by
    rw [
      equalCharacteristicLubinTateRealUpperRamificationGroup_natCard
        F m k hk hkm]
    have hmkeq : m + 1 = k := by
      dsimp only [m]
      omega
    rw [hmkeq, Nat.sub_self, pow_zero]
  have hLowerBot :
      equalCharacteristicLubinTateRealUpperRamificationGroup
          F m (k : ℝ) = ⊥ := by
    exact Subgroup.eq_bot_of_card_le _ (by omega)
  have hUpperLeKer :
      equalCharacteristicLubinTateRealUpperRamificationGroup
          F n (k : ℝ) ≤ ψ.ker := by
    apply (Subgroup.map_eq_bot_iff
      (equalCharacteristicLubinTateRealUpperRamificationGroup
        F n (k : ℝ))).1
    exact hmap.trans hLowerBot
  have hψ_surjective : Function.Surjective ψ := by
    intro σ
    obtain ⟨a, ha⟩ :=
      abelianLocalArtinMonoidHom_surjective B E σ
    refine ⟨abelianLocalArtinMonoidHom B L a, ?_⟩
    exact
      (DFunLike.congr_fun
        (abelianLocalArtinMonoidHom_restrict B E L hEL) a).trans ha
  let q := Nat.card F.residueField
  have hcardGalE :
      Nat.card (Gal(E / B)) = (q - 1) * q ^ m := by
    calc
      Nat.card (Gal(E / B)) =
          Module.finrank B E := by
            simpa [B, E] using
              equalCharacteristicLubinTateLevelField_natCard_gal F m
      _ = (q - 1) * q ^ m := by
            simpa [B, E, q] using
              equalCharacteristicLubinTateLevelField_finrank F m
  have hcardGalL :
      Nat.card (Gal(L / B)) = (q - 1) * q ^ n := by
    calc
      Nat.card (Gal(L / B)) =
          Module.finrank B L := by
            simpa [B, L] using
              equalCharacteristicLubinTateLevelField_natCard_gal F n
      _ = (q - 1) * q ^ n := by
            simpa [B, L, q] using
              equalCharacteristicLubinTateLevelField_finrank F n
  have hcardKer :
      Nat.card ψ.ker = q ^ (n - m) := by
    exact
      natCard_ker_eq_pow_sub_of_surjective
        ψ hψ_surjective q m n hmn
        (Finite.one_lt_card : 1 < Nat.card F.residueField)
        hcardGalL hcardGalE
  have hexponent : n - m = n + 1 - k := by
    dsimp only [m]
    omega
  have hcardUpper :
      Nat.card
          (equalCharacteristicLubinTateRealUpperRamificationGroup
            F n (k : ℝ)) =
        q ^ (n + 1 - k) := by
    simpa [q] using
      equalCharacteristicLubinTateRealUpperRamificationGroup_natCard
        F n k hk hkn
  apply Subgroup.eq_of_le_of_card_ge hUpperLeKer
  rw [hcardKer, hexponent, hcardUpper]

/-- Filtered local reciprocity for an explicit equal-characteristic
Lubin--Tate level: the standard local Artin image of `U^k` is the actual
canonical upper ramification group `G^k`. -/
theorem
    equalCharacteristicLubinTateArtinPrincipalUnitsImage_eq_localUpperRamificationGroup
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    let B := F.residueField⸨X⸩
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    (LocalFieldTheory.fieldPrincipalUnits B k).map (abelianLocalArtinMonoidHom B L) =
      localUpperRamificationGroup B L (k : ℝ) := by
  let m := k - 1
  have hmn : m ≤ n := by
    dsimp only [m]
    omega
  have hArtin :=
    equalCharacteristicLubinTateArtinPrincipalUnitsImage_eq_restrictKer
      F hmn
  have hUpper :=
    equalCharacteristicLubinTateRealUpperRamificationGroup_eq_restrictKer
      F n k hk hkn
  have hChoice :=
    equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
      F n (k : ℝ)
  simpa [m, Nat.sub_add_cancel hk] using
    hArtin.trans (hUpper.symm.trans hChoice)

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.EqualCharacteristicRealFilteredComparison
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Real filtered reciprocity on equal-characteristic Lubin--Tate levels

This file extends the integral comparison between standard local Artin images
and upper ramification groups to every nonnegative real index.  It separately
packages the zeroth and terminal cases, then combines them with the positive
ceiling-step comparison.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

namespace LocalClassFieldTheory

open RamificationTheory.LocalField
open LubinTate

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.IsNonarchimedeanLocalField
open LubinTate.EqualCharacteristic
open RamificationTheory.HilbertRamification.Higher

universe v

variable {K₀ : Type} [Field K₀]

/-- The chosen lower ramification group at index zero is the full Galois
group for an equal-characteristic Lubin--Tate level. -/
theorem
    equalCharacteristicLubinTateRealLowerRamificationGroup_zero_eq_top
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateRealLowerRamificationGroup F n 0 = ⊤ := by
  apply top_unique
  intro sigma _
  let e := equalCharacteristicLubinTateUnitParameterEquivGal F n
  let a := e.symm sigma
  have hsigma : e a = sigma := e.apply_symm_apply sigma
  rw [← hsigma]
  change
    equalCharacteristicLubinTateUnitParameterToGal F n a ∈
      equalCharacteristicLubinTateRealLowerRamificationGroup F n 0
  have hqpos :
      0 < Nat.card F.residueField :=
    Nat.zero_lt_one.trans
      (Finite.one_lt_card : 1 < Nat.card F.residueField)
  have hpow :
      1 ≤
        Nat.card F.residueField ^
          (equalCharacteristicLubinTateUnitParameterSeries F n a - 1).order.toNat :=
    Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ (Nat.ne_of_gt hqpos))
  have hm :
      equalCharacteristicLubinTateUnitParameterToGal F n a ∈
        equalCharacteristicLubinTateRealLowerRamificationGroup F n
          ((0 : ℕ) : ℝ) :=
    (mem_equalCharacteristicLubinTateRealLowerRamificationGroup_nat_iff_parameterPower
      F n 0 a).mpr (Or.inr (by exact_mod_cast hpow))
  simpa only [Nat.cast_zero] using hm

/-- The chosen upper ramification group at index zero is the full Galois
group for an equal-characteristic Lubin--Tate level. -/
theorem
    equalCharacteristicLubinTateRealUpperRamificationGroup_zero_eq_top
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateRealUpperRamificationGroup F n 0 = ⊤ := by
  calc
    equalCharacteristicLubinTateRealUpperRamificationGroup F n 0 =
        equalCharacteristicLubinTateRealLowerRamificationGroup F n 0 := by
      simpa using
        equalCharacteristicLubinTateRealUpperRamificationGroup_nat_eq_lower_pow_sub_one
          F n 0 (by omega)
    _ = ⊤ :=
      equalCharacteristicLubinTateRealLowerRamificationGroup_zero_eq_top F n

/-- The canonical local upper ramification group at index zero is full on an
equal-characteristic Lubin--Tate level. -/
theorem
    equalCharacteristicLubinTateLocalUpperRamificationGroup_zero_eq_top
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    let B := F.residueField⸨X⸩
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    localUpperRamificationGroup B L 0 = ⊤ := by
  let B := F.residueField⸨X⸩
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  calc
    localUpperRamificationGroup B L 0 =
        equalCharacteristicLubinTateRealUpperRamificationGroup F n 0 :=
      (equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
        F n 0).symm
    _ = ⊤ :=
      equalCharacteristicLubinTateRealUpperRamificationGroup_zero_eq_top F n

/-- The standard local Artin image of the full valuation-ring unit group
`U^0` is the full Galois group of an equal-characteristic Lubin--Tate level. -/
theorem
    equalCharacteristicLubinTateArtinPrincipalUnitsImage_zero_eq_top
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    let B := F.residueField⸨X⸩
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    (LocalFieldTheory.fieldPrincipalUnits B 0).map (abelianLocalArtinMonoidHom B L) = ⊤ := by
  let B := F.residueField⸨X⸩
  let L := equalCharacteristicLubinTateLevelField F n
  let pi : Bˣ := (equalCharacteristicLaurentUniformizerUnit F)⁻¹
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  have hpi :
      valuationMap B (Additive.ofMul pi) = 1 := by
    simpa only [B, pi] using
      equalCharacteristicLaurentUniformizerUnit_inv_valuationMap F
  have hpiKer :
      Subgroup.zpowers pi ≤ (abelianLocalArtinMonoidHom B L).ker := by
    rw [abelianLocalArtinMonoidHom_ker]
    change Subgroup.zpowers pi ≤
      equalCharacteristicLubinTateNormSubgroup F n
    rw [
      equalCharacteristicLubinTateNormSubgroup_eq_uniformizerPrincipalSubgroup]
    simp [B, pi, LocalFieldTheory.uniformizerPrincipalSubgroup]
  apply top_unique
  intro sigma _
  obtain ⟨x, hx⟩ :=
    abelianLocalArtinMonoidHom_surjective B L sigma
  obtain ⟨u, hdecomp⟩ :=
    exists_integerUnit_mul_uniformizer_zpow B pi hpi x
  have hpowKer :
      pi ^ valuationMap B (Additive.ofMul x) ∈
        (abelianLocalArtinMonoidHom B L).ker :=
    hpiKer (Subgroup.zpow_mem_zpowers pi _)
  have hpow :
      abelianLocalArtinMonoidHom B L
          (pi ^ valuationMap B (Additive.ofMul x)) = 1 :=
    MonoidHom.mem_ker.mp hpowKer
  refine ⟨integerUnitsToFieldUnits B u, ?_, ?_⟩
  · unfold LocalFieldTheory.fieldPrincipalUnits
    exact ⟨u, by simp, rfl⟩
  · rw [← hx, ← hdecomp, map_mul, hpow, mul_one]

/-- The zeroth Artin principal-unit group is full on an explicit
equal-characteristic Lubin--Tate level. -/
theorem
    equalCharacteristicLubinTateArtinPrincipalUnitGroup_zero_eq_top
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    let B := F.residueField⸨X⸩
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    artinPrincipalUnitGroup B L 0 = ⊤ := by
  simpa only [artinPrincipalUnitGroup] using
    equalCharacteristicLubinTateArtinPrincipalUnitsImage_zero_eq_top F n

/-- At the last visible integral upper index `n + 1`, the chosen upper group
is trivial. -/
theorem
    equalCharacteristicLubinTateRealUpperRamificationGroup_succ_eq_bot
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateRealUpperRamificationGroup
      F n ((n + 1 : ℕ) : ℝ) = ⊥ := by
  have hcard :
      Nat.card
          (equalCharacteristicLubinTateRealUpperRamificationGroup
            F n ((n + 1 : ℕ) : ℝ)) = 1 := by
    simpa using
      equalCharacteristicLubinTateRealUpperRamificationGroup_natCard
        F n (n + 1) (by omega) (by omega)
  exact Subgroup.eq_bot_of_card_le _ (by omega)

/-- At the last visible integral upper index `n + 1`, the canonical local
upper group is trivial. -/
theorem
    equalCharacteristicLubinTateLocalUpperRamificationGroup_succ_eq_bot
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    let B := F.residueField⸨X⸩
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    localUpperRamificationGroup B L ((n + 1 : ℕ) : ℝ) = ⊥ := by
  let B := F.residueField⸨X⸩
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  calc
    localUpperRamificationGroup B L ((n + 1 : ℕ) : ℝ) =
        equalCharacteristicLubinTateRealUpperRamificationGroup
          F n ((n + 1 : ℕ) : ℝ) :=
      (equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
        F n ((n + 1 : ℕ) : ℝ)).symm
    _ = ⊥ :=
      equalCharacteristicLubinTateRealUpperRamificationGroup_succ_eq_bot F n

/-- The standard Artin image of `U^(n+1)` is trivial on the level `n + 1`
extension. -/
theorem
    equalCharacteristicLubinTateArtinPrincipalUnitGroup_succ_eq_bot
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    let B := F.residueField⸨X⸩
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    artinPrincipalUnitGroup B L (n + 1) = ⊥ := by
  let B := F.residueField⸨X⸩
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  change
    (LocalFieldTheory.fieldPrincipalUnits B (n + 1)).map
        (abelianLocalArtinMonoidHom B L) = ⊥
  exact
    (equalCharacteristicLubinTateArtinPrincipalUnitsImage_eq_localUpperRamificationGroup
      F n (n + 1) (by omega) (by omega)).trans
      (equalCharacteristicLubinTateLocalUpperRamificationGroup_succ_eq_bot
        F n)

/-- Beyond the last visible level, the real Artin principal-unit step group is
trivial. -/
theorem
    equalCharacteristicLubinTateArtinPrincipalUnitStepGroup_eq_bot_of_level_lt_ceil
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (t : ℝ) (hlevel : n + 1 < ⌈t⌉₊) :
    let B := F.residueField⸨X⸩
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    artinPrincipalUnitStepGroup B L t = ⊥ := by
  let B := F.residueField⸨X⸩
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  unfold artinPrincipalUnitStepGroup RamificationTheory.natCeilStepFiltration
  apply le_antisymm
  · have hle :=
      artinPrincipalUnitGroup_antitone B L (Nat.le_of_lt hlevel)
    rw [
      equalCharacteristicLubinTateArtinPrincipalUnitGroup_succ_eq_bot
        F n] at hle
    exact hle
  · exact bot_le

/-- Beyond the last visible level, the canonical local upper ramification
group is trivial. -/
theorem
    equalCharacteristicLubinTateLocalUpperRamificationGroup_eq_bot_of_level_lt_ceil
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (t : ℝ) (hlevel : n + 1 < ⌈t⌉₊) :
    let B := F.residueField⸨X⸩
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    localUpperRamificationGroup B L t = ⊥ := by
  let B := F.residueField⸨X⸩
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  have ht :
      (((n + 1 : ℕ) : ℝ)) ≤ t := by
    have hsucc : n + 1 + 1 ≤ ⌈t⌉₊ := by
      omega
    exact (Nat.add_one_le_ceil_iff.mp hsucc).le
  apply le_antisymm
  · have hle := localUpperRamificationGroup_antitone B L ht
    rw [
      equalCharacteristicLubinTateLocalUpperRamificationGroup_succ_eq_bot
        F n] at hle
    exact hle
  · exact bot_le

/-- Real filtered local reciprocity for an explicit equal-characteristic
Lubin--Tate level: at every nonnegative real index, the standard Artin image
of the natural-ceiling principal-unit step is the canonical upper
ramification group. -/
theorem
    equalCharacteristicLubinTateArtinPrincipalUnitStepGroup_eq_localUpperRamificationGroup
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    let B := F.residueField⸨X⸩
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    artinPrincipalUnitStepGroup B L t =
      localUpperRamificationGroup B L t := by
  let B := F.residueField⸨X⸩
  let L := equalCharacteristicLubinTateLevelField F n
  let k : ℕ := ⌈t⌉₊
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  by_cases hkzero : k = 0
  · have hceilzero : ⌈t⌉₊ = 0 := by
      simpa only [k] using hkzero
    have htzero : t = 0 :=
      le_antisymm (Nat.ceil_eq_zero.mp hceilzero) ht
    subst t
    calc
      artinPrincipalUnitStepGroup B L (0 : ℝ) = ⊤ := by
        simpa [artinPrincipalUnitStepGroup,
          RamificationTheory.natCeilStepFiltration] using
          equalCharacteristicLubinTateArtinPrincipalUnitGroup_zero_eq_top
            F n
      _ = localUpperRamificationGroup B L 0 :=
        (equalCharacteristicLubinTateLocalUpperRamificationGroup_zero_eq_top
          F n).symm
  · have hk : 1 ≤ k := by
      omega
    by_cases hkn : k ≤ n + 1
    · have hLocalStep :
          localUpperRamificationGroup B L t =
            localUpperRamificationGroup B L (k : ℝ) := by
        calc
          localUpperRamificationGroup B L t =
              equalCharacteristicLubinTateRealUpperRamificationGroup F n t :=
            (equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
              F n t).symm
          _ =
              equalCharacteristicLubinTateRealUpperRamificationGroup
                F n (k : ℝ) := by
            have hstep :=
              equalCharacteristicLubinTateRealUpperRamificationGroup_eq_natCeil
                F n t
                  (by simpa only [k] using hk)
                  (by simpa only [k] using hkn)
            simpa only [k] using hstep
          _ = localUpperRamificationGroup B L (k : ℝ) :=
            equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
              F n (k : ℝ)
      change
        (LocalFieldTheory.fieldPrincipalUnits B k).map
            (abelianLocalArtinMonoidHom B L) =
          localUpperRamificationGroup B L t
      exact
        (equalCharacteristicLubinTateArtinPrincipalUnitsImage_eq_localUpperRamificationGroup
          F n k hk hkn).trans hLocalStep.symm
    · have hlevel : n + 1 < ⌈t⌉₊ := by
        dsimp only [k] at hkn
        omega
      exact
        (equalCharacteristicLubinTateArtinPrincipalUnitStepGroup_eq_bot_of_level_lt_ceil
          F n t hlevel).trans
          (equalCharacteristicLubinTateLocalUpperRamificationGroup_eq_bot_of_level_lt_ceil
            F n t hlevel).symm

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.EqualCharacteristicTransportedUpperRestriction
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Restriction kernels for transported upper ramification groups

At an integral upper index, the explicit Laurent Lubin--Tate upper group is
a restriction kernel.  The base-field transport equivalences commute with
level restriction, so the same kernel description holds for the
transported target-field algebra.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

namespace LocalClassFieldTheory

open RamificationTheory.LocalField
open LubinTate

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.IsNonarchimedeanLocalField
open LubinTate.EqualCharacteristic
open RamificationTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- For `1 ≤ k ≤ n + 1`, the `k`-th upper ramification group of the
transported level `n + 1` is the kernel of restriction to level `k`. -/
theorem
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_eq_restrictKer
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let m := k - 1
    let E := equalCharacteristicLubinTateLevelField F m
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B :=
      equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F m
    letI : Algebra B L :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : IsGalois B E :=
      equalCharacteristicLubinTateLevelField_isGalois F m
    letI : IsGalois B L :=
      equalCharacteristicLubinTateLevelField_isGalois F n
    letI : FiniteDimensional B E :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F m
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p (hKp := hKp) ϖ hϖ m
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p (hKp := hKp) ϖ hϖ n
    letI : IsGalois K E :=
      equalCharacteristicTransportedLubinTateLevel_isGalois
        K p (hKp := hKp) ϖ hϖ m
    letI : IsGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isGalois
        K p (hKp := hKp) ϖ hϖ n
    letI : FiniteDimensional K E :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p (hKp := hKp) ϖ hϖ m
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p (hKp := hKp) ϖ hϖ n
    localUpperRamificationGroup K L (k : ℝ) =
      (equalCharacteristicTransportedLubinTateRestrictNormalHom
        K p (hKp := hKp) ϖ hϖ (by omega : m ≤ n)).ker := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let hKq : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let m := k - 1
  let E := equalCharacteristicLubinTateLevelField F m
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B :=
    equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let upperB := localUpperRamificationGroup B L
  let : Algebra B E :=
    equalCharacteristicLubinTateLevelAlgebra F m
  let : Algebra B L :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let : IsGalois B E :=
    equalCharacteristicLubinTateLevelField_isGalois F m
  let : IsGalois B L :=
    equalCharacteristicLubinTateLevelField_isGalois F n
  let : FiniteDimensional B E :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F m
  have hmn : m ≤ n := by
    dsimp only [m]
    omega
  let hEL : E ≤ L :=
    equalCharacteristicLubinTateLevelField_mono F hmn
  let rB := intermediateFieldRestrictNormalHom E L hEL
  have hRestrict :
      equalCharacteristicLubinTateRealUpperRamificationGroup
          F n (k : ℝ) =
        rB.ker := by
    simpa only [m, E, L, rB, hEL] using
      equalCharacteristicLubinTateRealUpperRamificationGroup_eq_restrictKer
        F n k hk hkn
  have hSource :
      upperB (k : ℝ) = rB.ker :=
    (equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
      F n (k : ℝ)).symm.trans hRestrict
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ m
  let : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let : Module K L := Algebra.toModule
  let : IsGalois K E :=
    equalCharacteristicTransportedLubinTateLevel_isGalois
      K p ϖ hϖ m
  let : IsGalois K L :=
    equalCharacteristicTransportedLubinTateLevel_isGalois
      K p ϖ hϖ n
  let : FiniteDimensional K E :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ m
  let : FiniteDimensional K L :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ n
  let upperK := localUpperRamificationGroup K L
  let qE :=
    equalCharacteristicTransportedLubinTateGaloisEquiv
      K p ϖ hϖ m
  let qL :=
    equalCharacteristicTransportedLubinTateGaloisEquiv
      K p ϖ hϖ n
  let rK :=
    equalCharacteristicTransportedLubinTateRestrictNormalHom
      K p ϖ hϖ hmn
  have hcomm :
      rK.comp qL.toMonoidHom =
        qE.toMonoidHom.comp rB := by
    apply MonoidHom.ext
    intro σ
    exact
      equalCharacteristicTransportedLubinTateGaloisEquiv_restrict
        K p ϖ hϖ hmn σ
  have hkerMap :
      rB.ker.map qL.toMonoidHom = rK.ker :=
    (Subgroup.map_symm_eq_iff_map_eq rB.ker (e := qL)).mp <| by
      calc
        rK.ker.map qL.symm.toMonoidHom =
            (rK.comp qL.toMonoidHom).ker :=
          (MonoidHom.ker_comp_mulEquiv rK qL).symm
        _ = (qE.toMonoidHom.comp rB).ker :=
          congrArg MonoidHom.ker hcomm
        _ = rB.ker := MonoidHom.ker_mulEquiv_comp rB qE
  have hMap :
      Subgroup.map qL.toMonoidHom (upperB (k : ℝ)) =
        upperK (k : ℝ) := by
    exact
      equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_map_eq
        K p (hKp := hKp) ϖ hϖ n (k : ℝ)
  change upperK (k : ℝ) = rK.ker
  calc
    upperK (k : ℝ) =
        Subgroup.map qL.toMonoidHom (upperB (k : ℝ)) := hMap.symm
    _ = Subgroup.map qL.toMonoidHom rB.ker :=
      congrArg (Subgroup.map qL.toMonoidHom) hSource
    _ = rK.ker := hkerMap

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.EqualCharacteristicTransportedArtinComparison
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Local Artin comparison on transported Lubin--Tate levels

The exact transported norm-subgroup formula and finite-tower naturality of
the local Artin map identify the image of a target-field principal-unit
group with the kernel of restriction to the corresponding lower transported
Lubin--Tate level.  The transported upper-ramification calculation identifies
the same kernel, giving integral filtered reciprocity over the target field.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

namespace LocalClassFieldTheory

open RamificationTheory.LocalField
open LubinTate

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.IsNonarchimedeanLocalField
open LubinTate.EqualCharacteristic

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- In a tower of transported levels `m + 1 ≤ n + 1`, the target-field
local Artin image of `U^(m+1)` is the kernel of actual restriction to the
lower transported level. -/
theorem
    equalCharacteristicTransportedLubinTateArtinPrincipalUnitsImage_eq_restrictKer
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    {m n : ℕ} (hmn : m ≤ n) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    let L := equalCharacteristicLubinTateLevelField F n
    letI : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F m
    letI : Algebra B L :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ m
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K E :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ m
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsAbelianGalois K E :=
      equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
        K p ϖ hϖ m
    letI : IsAbelianGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
        K p ϖ hϖ n
    (LocalFieldTheory.fieldPrincipalUnits K (m + 1)).map
        (abelianLocalArtinMonoidHom K L) =
      (equalCharacteristicTransportedLubinTateRestrictNormalHom
        K p ϖ hϖ hmn).ker := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let L := equalCharacteristicLubinTateLevelField F n
  let : Algebra B E :=
    equalCharacteristicLubinTateLevelAlgebra F m
  let : Algebra B L :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let hEL : E ≤ L :=
    equalCharacteristicLubinTateLevelField_mono F hmn
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ m
  let : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let : FiniteDimensional K E :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ m
  let : FiniteDimensional K L :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ n
  let : IsAbelianGalois K E :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ m
  let : IsAbelianGalois K L :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ n
  let ELAlgebra : Algebra E L :=
    RingHom.toAlgebra (IntermediateField.inclusion hEL).toRingHom
  let : SMul E L :=
    @Algebra.toSMul _ _ _ _ ELAlgebra
  let : IsScalarTower K E L :=
    IsScalarTower.of_algebraMap_eq' (R := K) (S := E) (A := L) (by
      apply RingHom.ext
      intro x
      apply L.val.injective
      rfl)
  let φ := abelianLocalArtinMonoidHom K L
  let ψ :=
    equalCharacteristicTransportedLubinTateRestrictNormalHom
      K p ϖ hϖ hmn
  have hrestrict :
      ψ.comp φ = abelianLocalArtinMonoidHom K E := by
    change
      (AlgEquiv.restrictNormalHom E).comp
          (abelianLocalArtinMonoidHom K L) =
        abelianLocalArtinMonoidHom K E
    exact abelianLocalArtinMonoidHom_restrict_tower K E L
  have hker :
      (ψ.comp φ).ker =
        Subgroup.zpowers ϖ ⊔ LocalFieldTheory.fieldPrincipalUnits K (m + 1) := by
    rw [hrestrict, abelianLocalArtinMonoidHom_ker]
    change
      equalCharacteristicTransportedLubinTateNormSubgroup
          K p ϖ hϖ m =
        Subgroup.zpowers ϖ ⊔ LocalFieldTheory.fieldPrincipalUnits K (m + 1)
    simpa [LocalFieldTheory.uniformizerPrincipalSubgroup] using
      equalCharacteristicTransportedLubinTateNormSubgroup_eq_uniformizerPrincipalSubgroup
        K p ϖ hϖ m
  have hZ : Subgroup.zpowers ϖ ≤ φ.ker := by
    rw [abelianLocalArtinMonoidHom_ker]
    change
      Subgroup.zpowers ϖ ≤
        equalCharacteristicTransportedLubinTateNormSubgroup
          K p ϖ hϖ n
    rw [
      equalCharacteristicTransportedLubinTateNormSubgroup_eq_uniformizerPrincipalSubgroup]
    simp [LocalFieldTheory.uniformizerPrincipalSubgroup]
  exact Subgroup.map_eq_ker_of_comp_ker_eq_sup_of_left_le_ker
    φ ψ (Subgroup.zpowers ϖ) (LocalFieldTheory.fieldPrincipalUnits K (m + 1))
    (abelianLocalArtinMonoidHom_surjective K L) hker hZ

/-- Integral filtered local reciprocity for a transported
equal-characteristic Lubin--Tate level. -/
theorem
    equalCharacteristicTransportedLubinTateArtinPrincipalUnitsImage_eq_localUpperRamificationGroup
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let L := equalCharacteristicLubinTateLevelField F n
    letI : Algebra B L :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : CharP K p := hKp
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsAbelianGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
        K p ϖ hϖ n
    (LocalFieldTheory.fieldPrincipalUnits K k).map
        (abelianLocalArtinMonoidHom K L) =
      localUpperRamificationGroup K L (k : ℝ) := by
  let m := k - 1
  have hmn : m ≤ n := by
    dsimp only [m]
    omega
  have hArtin :=
    equalCharacteristicTransportedLubinTateArtinPrincipalUnitsImage_eq_restrictKer
      K p ϖ hϖ hmn
  have hUpper :=
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_eq_restrictKer
      K p ϖ hϖ n k hk hkn
  simpa [m, Nat.sub_add_cancel hk] using
    hArtin.trans hUpper.symm

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.EqualCharacteristicTransportedRealFilteredComparison
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Real filtered reciprocity on transported Lubin--Tate levels

The integral target-field comparison is extended to every nonnegative real
index.  The upper filtration is transported from the Laurent model, while
the zeroth and terminal Artin groups use the exact transported norm subgroup.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

namespace LocalClassFieldTheory

open RamificationTheory.LocalField
open LubinTate

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.IsNonarchimedeanLocalField
open LubinTate.EqualCharacteristic

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The target-field upper ramification group at index zero is full on a
transported Lubin--Tate level. -/
theorem
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_zero_eq_top
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B :=
      equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : Algebra B L :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    letI : IsGalois B L :=
      equalCharacteristicLubinTateLevelField_isGalois F n
    letI : CharP K p := hKp
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isGalois
        K p ϖ hϖ n
    localUpperRamificationGroup K L 0 = ⊤ := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B :=
    equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let finBL : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let upperB :=
    @localUpperRamificationGroup B L
      inferInstance inferInstance
      inferInstance finBL inferInstance
      inferInstance inferInstance inferInstance
  have hSource : upperB 0 = ⊤ := by
    simpa only [upperB, F, B, L] using
      equalCharacteristicLubinTateLocalUpperRamificationGroup_zero_eq_top
        F n
  let algBL : Algebra B L :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let : CharP K p := hKp
  let algKL : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let : Module K L := Algebra.toModule
  let galKL : IsGalois K L :=
    equalCharacteristicTransportedLubinTateLevel_isGalois
      K p ϖ hϖ n
  let finKL : FiniteDimensional K L :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ n
  let upperK :=
    @localUpperRamificationGroup K L
      inferInstance inferInstance
      algKL finKL galKL
      inferInstance inferInstance inferInstance
  let q :=
    equalCharacteristicTransportedLubinTateGaloisEquiv
      K p ϖ hϖ n
  have hMap :
      Subgroup.map q.toMonoidHom (upperB 0) = upperK 0 := by
    simpa only [upperB, upperK, q, F, B, L] using
      equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_map_eq
        K p (hKp := hKp) ϖ hϖ n 0
  change upperK 0 = ⊤
  calc
    upperK 0 = Subgroup.map q.toMonoidHom (upperB 0) := hMap.symm
    _ = _ := congrArg (Subgroup.map q.toMonoidHom) hSource
    _ = ⊤ := Subgroup.map_top_of_surjective q.toMonoidHom q.surjective

private theorem principalUnitsImage_zero_eq_top_of_uniformizer_zpowers_le_ker
    {G : Type} [Group G]
    (φ : Kˣ →* G)
    (hφ : Function.Surjective φ)
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (hϖKer :
      Subgroup.zpowers ϖ ≤
        φ.ker) :
    (LocalFieldTheory.fieldPrincipalUnits K 0).map
        φ = ⊤ := by
  apply top_unique
  intro σ _
  obtain ⟨x, hx⟩ := hφ σ
  obtain ⟨u, hdecomp⟩ :=
    exists_integerUnit_mul_uniformizer_zpow K ϖ hϖ x
  have hpowKer :
      ϖ ^ valuationMap K (Additive.ofMul x) ∈
        φ.ker :=
    hϖKer (Subgroup.zpow_mem_zpowers ϖ _)
  have hpow :
      φ (ϖ ^ valuationMap K (Additive.ofMul x)) = 1 :=
    MonoidHom.mem_ker.mp hpowKer
  refine ⟨integerUnitsToFieldUnits K u, ?_, ?_⟩
  · unfold LocalFieldTheory.fieldPrincipalUnits
    exact ⟨u, by simp, rfl⟩
  · rw [← hx, ← hdecomp, map_mul, hpow, mul_one]

/-- The target-field Artin image of the valuation-ring unit group `U^0` is
the full Galois group of a transported Lubin--Tate level. -/
theorem
    equalCharacteristicTransportedLubinTateArtinPrincipalUnitsImage_zero_eq_top
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let L := equalCharacteristicLubinTateLevelField F n
    letI : CharP K p := hKp
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsAbelianGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
        K p ϖ hϖ n
    (LocalFieldTheory.fieldPrincipalUnits K 0).map
        (abelianLocalArtinMonoidHom K L) = ⊤ := by
  let F := equalCharacteristicTargetLocalField K
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let L := equalCharacteristicLubinTateLevelField F n
  let : CharP K p := hKp
  let : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let : FiniteDimensional K L :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ n
  let : IsAbelianGalois K L :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ n
  let φ : Kˣ →* Gal(L / K) :=
    abelianLocalArtinMonoidHom K L
  have hφ : Function.Surjective φ := by
    change Function.Surjective (abelianLocalArtinMonoidHom K L)
    exact abelianLocalArtinMonoidHom_surjective K L
  have hNorm :
      Subgroup.zpowers ϖ ≤
        localNormSubgroup K L := by
    change
      Subgroup.zpowers ϖ ≤
        equalCharacteristicTransportedLubinTateNormSubgroup
          K p ϖ hϖ n
    rw [
      equalCharacteristicTransportedLubinTateNormSubgroup_eq_uniformizerPrincipalSubgroup]
    simp [LocalFieldTheory.uniformizerPrincipalSubgroup]
  have hφKer : φ.ker = localNormSubgroup K L := by
    change
      (abelianLocalArtinMonoidHom K L).ker =
        localNormSubgroup K L
    exact abelianLocalArtinMonoidHom_ker K L
  have hϖKer : Subgroup.zpowers ϖ ≤ φ.ker := by
    rw [hφKer]
    exact hNorm
  exact
    principalUnitsImage_zero_eq_top_of_uniformizer_zpowers_le_ker
      K φ hφ ϖ hϖ hϖKer

/-- The zeroth target-field Artin principal-unit group is full. -/
theorem
    equalCharacteristicTransportedLubinTateArtinPrincipalUnitGroup_zero_eq_top
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let L := equalCharacteristicLubinTateLevelField F n
    letI : CharP K p := hKp
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsAbelianGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
        K p ϖ hϖ n
    artinPrincipalUnitGroup K L 0 = ⊤ := by
  simpa only [artinPrincipalUnitGroup] using
    equalCharacteristicTransportedLubinTateArtinPrincipalUnitsImage_zero_eq_top
      K p ϖ hϖ n

/-- At the last visible integral index, the target-field upper
ramification group is trivial. -/
theorem
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_succ_eq_bot
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B :=
      equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : Algebra B L :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    letI : IsGalois B L :=
      equalCharacteristicLubinTateLevelField_isGalois F n
    letI : CharP K p := hKp
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isGalois
        K p ϖ hϖ n
    localUpperRamificationGroup K L ((n + 1 : ℕ) : ℝ) = ⊥ := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B :=
    equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let finBL : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let upperB :=
    @localUpperRamificationGroup B L
      inferInstance inferInstance
      inferInstance finBL inferInstance
      inferInstance inferInstance inferInstance
  have hSource : upperB ((n + 1 : ℕ) : ℝ) = ⊥ := by
    simpa only [upperB, F, B, L] using
      equalCharacteristicLubinTateLocalUpperRamificationGroup_succ_eq_bot
        F n
  let algBL : Algebra B L :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let : CharP K p := hKp
  let algKL : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let : Module K L := Algebra.toModule
  let galKL : IsGalois K L :=
    equalCharacteristicTransportedLubinTateLevel_isGalois
      K p ϖ hϖ n
  let finKL : FiniteDimensional K L :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ n
  let upperK :=
    @localUpperRamificationGroup K L
      inferInstance inferInstance
      algKL finKL galKL
      inferInstance inferInstance inferInstance
  let q :=
    equalCharacteristicTransportedLubinTateGaloisEquiv
      K p ϖ hϖ n
  have hMap :
      Subgroup.map q.toMonoidHom (upperB ((n + 1 : ℕ) : ℝ)) =
        upperK ((n + 1 : ℕ) : ℝ) := by
    simpa only [upperB, upperK, q, F, B, L] using
      equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_map_eq
        K p (hKp := hKp) ϖ hϖ n ((n + 1 : ℕ) : ℝ)
  change upperK ((n + 1 : ℕ) : ℝ) = ⊥
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  have hσ' :
      σ ∈ Subgroup.map q.toMonoidHom
        (upperB ((n + 1 : ℕ) : ℝ)) := by
    rw [hMap]
    exact hσ
  rcases hσ' with ⟨τ, hτ, rfl⟩
  have hτ' : τ = 1 := by
    rw [hSource] at hτ
    exact hτ
  rw [hτ', map_one]

/-- The target-field Artin principal-unit group at level `n+1` is
trivial. -/
theorem
    equalCharacteristicTransportedLubinTateArtinPrincipalUnitGroup_succ_eq_bot
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let L := equalCharacteristicLubinTateLevelField F n
    letI : Algebra B L :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : CharP K p := hKp
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsAbelianGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
        K p ϖ hϖ n
    artinPrincipalUnitGroup K L (n + 1) = ⊥ := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let L := equalCharacteristicLubinTateLevelField F n
  let : Algebra B L :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let : CharP K p := hKp
  let : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let : FiniteDimensional K L :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ n
  let : IsAbelianGalois K L :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ n
  change
    (LocalFieldTheory.fieldPrincipalUnits K (n + 1)).map
        (abelianLocalArtinMonoidHom K L) = ⊥
  exact
    (equalCharacteristicTransportedLubinTateArtinPrincipalUnitsImage_eq_localUpperRamificationGroup
      K p ϖ hϖ n (n + 1) (by omega) (by omega)).trans
      (equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_succ_eq_bot
        K p ϖ hϖ n)

/-- On the visible positive range, the target-field upper filtration is the
natural-ceiling step extension of its integral values. -/
theorem
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_eq_natCeil
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) (t : ℝ)
    (hk : 1 ≤ ⌈t⌉₊) (hkn : ⌈t⌉₊ ≤ n + 1) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let L := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B :=
      equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : Algebra B L :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : FiniteDimensional B L :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    letI : IsGalois B L :=
      equalCharacteristicLubinTateLevelField_isGalois F n
    letI : CharP K p := hKp
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isGalois
        K p ϖ hϖ n
    localUpperRamificationGroup K L t =
      localUpperRamificationGroup K L (⌈t⌉₊ : ℝ) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let L := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B :=
    equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let finBL : FiniteDimensional B L :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let upperB :=
    @localUpperRamificationGroup B L
      inferInstance inferInstance
      inferInstance finBL inferInstance
      inferInstance inferInstance inferInstance
  have hSource :
      upperB t = upperB (⌈t⌉₊ : ℝ) := by
    calc
      upperB t =
          equalCharacteristicLubinTateRealUpperRamificationGroup
            F n t := by
        simpa only [upperB, F, B, L] using
          (equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
            F n t).symm
      _ =
          equalCharacteristicLubinTateRealUpperRamificationGroup
            F n (⌈t⌉₊ : ℝ) :=
        equalCharacteristicLubinTateRealUpperRamificationGroup_eq_natCeil
          F n t hk hkn
      _ = upperB (⌈t⌉₊ : ℝ) := by
        simpa only [upperB, F, B, L] using
          equalCharacteristicLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
            F n (⌈t⌉₊ : ℝ)
  let algBL : Algebra B L :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let : CharP K p := hKp
  let algKL : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let : Module K L := Algebra.toModule
  let galKL : IsGalois K L :=
    equalCharacteristicTransportedLubinTateLevel_isGalois
      K p ϖ hϖ n
  let finKL : FiniteDimensional K L :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ n
  let upperK :=
    @localUpperRamificationGroup K L
      inferInstance inferInstance
      algKL finKL galKL
      inferInstance inferInstance inferInstance
  let q :=
    equalCharacteristicTransportedLubinTateGaloisEquiv
      K p ϖ hϖ n
  have hMap :
      Subgroup.map q.toMonoidHom (upperB t) = upperK t := by
    simpa only [upperB, upperK, q, F, B, L] using
      equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_map_eq
        K p (hKp := hKp) ϖ hϖ n t
  have hMapCeil :
      Subgroup.map q.toMonoidHom (upperB (⌈t⌉₊ : ℝ)) =
        upperK (⌈t⌉₊ : ℝ) := by
    simpa only [upperB, upperK, q, F, B, L] using
      equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_map_eq
        K p (hKp := hKp) ϖ hϖ n (⌈t⌉₊ : ℝ)
  change upperK t = upperK (⌈t⌉₊ : ℝ)
  calc
    upperK t = Subgroup.map q.toMonoidHom (upperB t) := hMap.symm
    _ = Subgroup.map q.toMonoidHom (upperB (⌈t⌉₊ : ℝ)) := by
      rw [hSource]
    _ = upperK (⌈t⌉₊ : ℝ) := hMapCeil

/-- Beyond the last visible level, the target-field Artin step group is
trivial. -/
theorem
    equalCharacteristicTransportedLubinTateArtinPrincipalUnitStepGroup_eq_bot_of_level_lt_ceil
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) (t : ℝ) (hlevel : n + 1 < ⌈t⌉₊) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let L := equalCharacteristicLubinTateLevelField F n
    letI : CharP K p := hKp
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsAbelianGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
        K p ϖ hϖ n
    artinPrincipalUnitStepGroup K L t = ⊥ := by
  let F := equalCharacteristicTargetLocalField K
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let L := equalCharacteristicLubinTateLevelField F n
  let : CharP K p := hKp
  let : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let : FiniteDimensional K L :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ n
  let : IsAbelianGalois K L :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ n
  unfold artinPrincipalUnitStepGroup
    RamificationTheory.natCeilStepFiltration
  apply le_antisymm
  · have hle :=
      artinPrincipalUnitGroup_antitone K L (Nat.le_of_lt hlevel)
    rw [
      equalCharacteristicTransportedLubinTateArtinPrincipalUnitGroup_succ_eq_bot
        K p ϖ hϖ n] at hle
    exact hle
  · exact bot_le

/-- Beyond the last visible level, the target-field upper ramification
group is trivial. -/
theorem
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_eq_bot_of_level_lt_ceil
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) (t : ℝ) (hlevel : n + 1 < ⌈t⌉₊) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let L := equalCharacteristicLubinTateLevelField F n
    letI : CharP K p := hKp
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isGalois
        K p ϖ hϖ n
    localUpperRamificationGroup K L t = ⊥ := by
  let F := equalCharacteristicTargetLocalField K
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let L := equalCharacteristicLubinTateLevelField F n
  let : CharP K p := hKp
  let : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let : FiniteDimensional K L :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ n
  let : IsGalois K L :=
    equalCharacteristicTransportedLubinTateLevel_isGalois
      K p ϖ hϖ n
  have ht : (((n + 1 : ℕ) : ℝ)) ≤ t := by
    have hsucc : n + 1 + 1 ≤ ⌈t⌉₊ := by
      omega
    exact (Nat.add_one_le_ceil_iff.mp hsucc).le
  apply le_antisymm
  · have hle := localUpperRamificationGroup_antitone K L ht
    rw [
      equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_succ_eq_bot
        K p ϖ hϖ n] at hle
    exact hle
  · exact bot_le

/-- Real filtered local reciprocity for every transported
equal-characteristic Lubin--Tate level. -/
theorem
    equalCharacteristicTransportedLubinTateArtinPrincipalUnitStepGroup_eq_localUpperRamificationGroup
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let L := equalCharacteristicLubinTateLevelField F n
    letI : CharP K p := hKp
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : FiniteDimensional K L :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p ϖ hϖ n
    letI : IsAbelianGalois K L :=
      equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
        K p ϖ hϖ n
    artinPrincipalUnitStepGroup K L t =
      localUpperRamificationGroup K L t := by
  let F := equalCharacteristicTargetLocalField K
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let L := equalCharacteristicLubinTateLevelField F n
  let k : ℕ := ⌈t⌉₊
  let : CharP K p := hKp
  let : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let : FiniteDimensional K L :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ n
  let : IsAbelianGalois K L :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ n
  by_cases hkzero : k = 0
  · have hceilzero : ⌈t⌉₊ = 0 := by
      simpa only [k] using hkzero
    have htzero : t = 0 :=
      le_antisymm (Nat.ceil_eq_zero.mp hceilzero) ht
    subst t
    calc
      artinPrincipalUnitStepGroup K L (0 : ℝ) = ⊤ := by
        simpa [artinPrincipalUnitStepGroup,
          RamificationTheory.natCeilStepFiltration] using
          equalCharacteristicTransportedLubinTateArtinPrincipalUnitGroup_zero_eq_top
            K p ϖ hϖ n
      _ = localUpperRamificationGroup K L 0 :=
        (equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_zero_eq_top
          K p ϖ hϖ n).symm
  · have hk : 1 ≤ k := by
      omega
    by_cases hkn : k ≤ n + 1
    · have hLocalStep :
          localUpperRamificationGroup K L t =
            localUpperRamificationGroup K L (k : ℝ) := by
        simpa only [k] using
          equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_eq_natCeil
            K p ϖ hϖ n t
              (by simpa only [k] using hk)
              (by simpa only [k] using hkn)
      change
        (LocalFieldTheory.fieldPrincipalUnits K k).map
            (abelianLocalArtinMonoidHom K L) =
          localUpperRamificationGroup K L t
      exact
        (equalCharacteristicTransportedLubinTateArtinPrincipalUnitsImage_eq_localUpperRamificationGroup
          K p ϖ hϖ n k hk hkn).trans hLocalStep.symm
    · have hlevel : n + 1 < ⌈t⌉₊ := by
        dsimp only [k] at hkn
        omega
      exact
        (equalCharacteristicTransportedLubinTateArtinPrincipalUnitStepGroup_eq_bot_of_level_lt_ceil
          K p ϖ hϖ n t hlevel).trans
          (equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_eq_bot_of_level_lt_ceil
            K p ϖ hϖ n t hlevel).symm

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ConjugationNaturality
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Conjugation naturality of finite local reciprocity

Two realizations of a finite Galois extension inside the fixed separable
closure are related by conjugation. This module transports that conjugation
to the actual Galois group, records the algebraic norm-residue square, and
bundles the resulting map on the topological abelianization continuously.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- Conjugation between two separable-closure realizations, transported to
the abelianization of the actual relative Galois group. -/
noncomputable def abelianizedGaloisConjugationOfEmbeddings
    (i j : L →ₐ[K] SeparableClosure K) :
    Group.Abelianization (Gal(L / K)) ≃* Group.Abelianization (Gal(L / K)) :=
  (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr.symm.trans
    ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr.trans
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr)

/-- After both realizations are identified with the actual extension, the
transported conjugation is the identity on the abelianization. -/
theorem abelianizedGaloisConjugationOfEmbeddings_eq_refl
    (i j : L →ₐ[K] SeparableClosure K) :
    abelianizedGaloisConjugationOfEmbeddings K L i j =
      MulEquiv.refl (Group.Abelianization (Gal(L / K))) := by
  apply MulEquiv.ext
  intro z
  change
    (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr
        ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr
          ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr.symm z)) =
      z
  exact
    (finiteGaloisAbstractQuotientEquivGaloisGroup_conjugation
        K L i j
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L i).abelianizationCongr.symm z)).trans
      ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        K L i).abelianizationCongr.apply_symm_apply z)

/-- Algebraic conjugation naturality for the norm-residue symbols computed
from two explicit realizations of the same finite Galois extension. -/
theorem concreteNormResidueSymbolOfEmbedding_conjugation
    (i j : L →ₐ[K] SeparableClosure K)
    (D : ClassFormation.DegreeData (Gal(SeparableClosure K / K)))
    (v : ClassFormation.ValuationData D
      (galoisAmbientUnitsRep K (SeparableClosure K)))
    (hcf : ClassFormation.SatisfiesClassFieldAxiom
      (galoisAmbientUnitsRep K (SeparableClosure K))) :
    (abelianizedGaloisConjugationOfEmbeddings K L i j).toMonoidHom.comp
        (concreteNormResidueSymbolOfEmbedding K L i D v hcf) =
      concreteNormResidueSymbolOfEmbedding K L j D v hcf := by
  rw [abelianizedGaloisConjugationOfEmbeddings_eq_refl]
  change concreteNormResidueSymbolOfEmbedding K L i D v hcf =
    concreteNormResidueSymbolOfEmbedding K L j D v hcf
  unfold concreteNormResidueSymbolOfEmbedding
  rw [concreteReciprocityEquivOfEmbedding_eq K L i j D v hcf]

section LocalAlgebraic

variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Field-facing algebraic form of the second naturality diagram for the
canonical local class formation. -/
theorem localArtinMonoidHom_conjugation
    (i j : L →ₐ[K] SeparableClosure K) :
    (abelianizedGaloisConjugationOfEmbeddings K L i j).toMonoidHom.comp
        (concreteNormResidueSymbolOfEmbedding K L i
          (localResidueDatum K) (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)) =
      concreteNormResidueSymbolOfEmbedding K L j
        (localResidueDatum K) (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K) :=
  concreteNormResidueSymbolOfEmbedding_conjugation K L i j
    (localResidueDatum K) (localHenselianValuation K)
    (separableClosureUnits_isClassFormation K)
end LocalAlgebraic


/-- The conjugation of two realizations, bundled continuously on the
topological abelianization of the finite Krull Galois group. -/
noncomputable def topologicalAbelianizationConjugationOfEmbeddings
    (i j : L →ₐ[K] SeparableClosure K) :
    TopologicalAbelianization (Gal(L / K)) ≃ₜ*
      TopologicalAbelianization (Gal(L / K)) := by
  letI : DiscreteTopology (TopologicalAbelianization (Gal(L / K))) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  let e : TopologicalAbelianization (Gal(L / K)) ≃*
      TopologicalAbelianization (Gal(L / K)) :=
    (topologicalAbelianization_finite_equiv K L).symm.trans
      ((abelianizedGaloisConjugationOfEmbeddings K L i j).trans
        (topologicalAbelianization_finite_equiv K L))
  exact
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Forgetting topology identifies the bundled conjugation with the
algebraic conjugation through the finite abelianization comparison. -/
theorem topologicalAbelianizationConjugationOfEmbeddings_toMonoidHom
    (i j : L →ₐ[K] SeparableClosure K) :
    (topologicalAbelianization_finite_equiv K L).symm.toMonoidHom.comp
        (topologicalAbelianizationConjugationOfEmbeddings K L i j).toMonoidHom =
      (abelianizedGaloisConjugationOfEmbeddings K L i j).toMonoidHom.comp
        (topologicalAbelianization_finite_equiv K L).symm.toMonoidHom := by
  ext x
  rfl

section LocalContinuous

variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The continuous local Artin map is equivariant for conjugation between
two realizations of the finite Galois extension. -/
theorem localArtinMap_conjugation
    (i j : L →ₐ[K] SeparableClosure K) :
    (ContinuousMonoidHom.toContinuousMonoidHom
        (topologicalAbelianizationConjugationOfEmbeddings K L i j)).comp
        (localArtinMap K L) =
      localArtinMap K L := by
  apply ContinuousMonoidHom.ext
  intro x
  change
    (topologicalAbelianization_finite_equiv K L)
        ((abelianizedGaloisConjugationOfEmbeddings K L i j)
          ((topologicalAbelianization_finite_equiv K L).symm
            (localArtinMap K L x))) =
      localArtinMap K L x
  rw [abelianizedGaloisConjugationOfEmbeddings_eq_refl]
  exact (topologicalAbelianization_finite_equiv K L).apply_symm_apply _

end LocalContinuous

end LocalClassFieldTheory

end

end
