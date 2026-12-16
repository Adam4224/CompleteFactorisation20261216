-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0175
public import DZ436.P0184
public import DZ436.P0156
public import DZ436.P0174
public import DZ436.P0107
public import DZ436.P0136
public import DZ436.P0088
public import DZ436.P0091
public import DZ436.P0077
public import DZ436.P0097
public import DZ436.P0169
public import DZ436.P0102
public import DZ436.P0058
public import DZ436.P0094
public import DZ436.P0127
public import DZ436.P0123
public import DZ436.P0114
public import DZ436.P0108
public import DZ436.P0161
public import DZ436.P0164
public import DZ436.P0163
public import DZ436.P0160
public import DZ436.P0154
public import DZ436.P0158
public import DZ436.P0148
public import DZ436.P0143
public import DZ436.P0165
public import DZ436.P0179
public import DZ436.P0188
public import DZ436.P0201
public import DZ436.P0151
public import DZ436.P0064
public import DZ436.P0194
public import DZ436.P0170
public import DZ436.P0115
public import DZ436.P0198
public import DZ436.P0118

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.LocalUpperRamification
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Upper ramification groups of standard Lubin--Tate levels

For the canonical `LocalField` package attached to a nonarchimedean local
field, the explicit complete-DVF valuation chosen in the standard
Lubin--Tate construction is equivalent to the valuation chosen by the local
upper-ramification API.  This identifies their upper filtrations.

The explicit Herbrand formula and the finite-level tower then identify the
integral upper group at `k` with the kernel of restriction to level `k - 1`.
-/

noncomputable section

open scoped ValuativeRel

namespace LubinTate

open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LubinTate
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.LocalField
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The explicit complete-DVF upper group on a standard Lubin--Tate level
agrees with the canonical local upper ramification group. -/
theorem
    standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
    {π : (standardLocalField K).valuationSubring}
    (hπ :
      (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
        (π : K))
    (n : ℕ) (t : ℝ) :
    let F := standardLocalField K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsGalois K L :=
      standardLubinTateLevelField_isGalois (F := F) hπ n
    standardLubinTateRealUpperRamificationGroup hπ n t =
      localUpperRamificationGroup K L t := by
  let F := standardLocalField K
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  let base := localCompleteDVF K
  let targetLocal := chosenLocalExtensionCompleteDVF K L
  let targetLT := standardLubinTateLevelCompleteDVF hπ n
  let : base.valuation.HasExtension targetLT.valuation := by
    change F.toCompleteDVF.valuation.HasExtension targetLT.valuation
    exact standardLubinTateLevelCompleteDVF_hasExtension hπ n
  let huniqLocal :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base.toDVF targetLocal.toDVF :=
    chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K L
  let huniqLT :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base.toDVF targetLT.toDVF := by
    change
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        F.toCompleteDVF.toDVF targetLT.toDVF
    exact
      standardLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
        hπ n
  have hvaluationSubring :
      targetLocal.valuation.valuationSubring =
        targetLT.valuation.valuationSubring := by
    exact
      (_root_.Valuation.isEquiv_iff_valuationSubring
        targetLocal.valuation targetLT.valuation).1
        (chosenLocalExtensionCompleteDVF_hasUniqueValuationExtension
          K L targetLT.valuation)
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

/-- For `1 ≤ k ≤ n + 1`, the `k`-th upper ramification group of the
standard level `n + 1` is the kernel of restriction to level `k`. -/
theorem standardLubinTateRealUpperRamificationGroup_eq_restrictKer
    {π : (standardLocalField K).valuationSubring}
    (hπ :
      (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
        (π : K))
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    let F := standardLocalField K
    let m := k - 1
    let E := standardLubinTateLevelField hπ m
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K E :=
      standardLubinTateLevelField_finiteDimensional hπ m
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsGalois K E :=
      standardLubinTateLevelField_isGalois (F := F) hπ m
    letI : IsGalois K L :=
      standardLubinTateLevelField_isGalois (F := F) hπ n
    let hEL : E ≤ L :=
      standardLubinTateLevelField_mono hπ (by omega)
    standardLubinTateRealUpperRamificationGroup hπ n (k : ℝ) =
      (RamificationTheory.intermediateFieldRestrictNormalHom E L hEL).ker := by
  let F := standardLocalField K
  let m := k - 1
  let E := standardLubinTateLevelField hπ m
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K E :=
    standardLubinTateLevelField_finiteDimensional hπ m
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsGalois K E :=
    standardLubinTateLevelField_isGalois (F := F) hπ m
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  let hmn : m ≤ n := by
    dsimp only [m]
    omega
  let hEL : E ≤ L := standardLubinTateLevelField_mono hπ hmn
  let ψ := RamificationTheory.intermediateFieldRestrictNormalHom E L hEL
  have hmap :
      Subgroup.map ψ
          (standardLubinTateRealUpperRamificationGroup
            hπ n (k : ℝ)) =
        standardLubinTateRealUpperRamificationGroup
          hπ m (k : ℝ) := by
    rw [
      standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
        K hπ n (k : ℝ),
      standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
        K hπ m (k : ℝ)]
    exact localUpperRamificationGroup_map_restrict K E L hEL (k : ℝ)
  have hkm : k ≤ m + 1 := by
    dsimp only [m]
    omega
  have hcardLower :
      Nat.card
          (standardLubinTateRealUpperRamificationGroup
            hπ m (k : ℝ)) = 1 := by
    rw [
      standardLubinTateRealUpperRamificationGroup_natCard
        F hπ m k hk hkm]
    have hmkeq : m + 1 = k := by
      dsimp only [m]
      omega
    rw [hmkeq, Nat.sub_self, pow_zero]
  have hLowerBot :
      standardLubinTateRealUpperRamificationGroup
          hπ m (k : ℝ) = ⊥ := by
    exact Subgroup.eq_bot_of_card_le _ (by omega)
  have hUpperLeKer :
      standardLubinTateRealUpperRamificationGroup
          hπ n (k : ℝ) ≤ ψ.ker := by
    apply (Subgroup.map_eq_bot_iff
      (standardLubinTateRealUpperRamificationGroup
        hπ n (k : ℝ))).1
    exact hmap.trans hLowerBot
  have hψ_surjective : Function.Surjective ψ := by
    let : Algebra E L :=
      RingHom.toAlgebra (IntermediateField.inclusion hEL).toRingHom
    let : IsScalarTower K E L :=
      IsScalarTower.of_algebraMap_eq' rfl
    change Function.Surjective
      (AlgEquiv.restrictNormalHom E :
        Gal(L / K) →* Gal(E / K))
    exact
      AlgEquiv.restrictNormalHom_surjective
        (F := K) (K₁ := E) (E := L)
  let q := Nat.card F.residueField
  have hcardGalE :
      Nat.card (Gal(E / K)) = (q - 1) * q ^ m := by
    calc
      Nat.card (Gal(E / K)) =
          Module.finrank K E := by
            simpa [E] using
              standardLubinTateLevelField_natCard_gal
                (F := F) hπ m
      _ = (q - 1) * q ^ m := by
            simpa [E, q] using
              standardLubinTateLevelField_finrank
                (F := F) hπ m
  have hcardGalL :
      Nat.card (Gal(L / K)) = (q - 1) * q ^ n := by
    calc
      Nat.card (Gal(L / K)) =
          Module.finrank K L := by
            simpa [L] using
              standardLubinTateLevelField_natCard_gal
                (F := F) hπ n
      _ = (q - 1) * q ^ n := by
            simpa [L, q] using
              standardLubinTateLevelField_finrank
                (F := F) hπ n
  have hindex :
      ψ.ker.index = Nat.card (Gal(E / K)) := by
    rw [Subgroup.index_ker,
      ψ.range_eq_top_of_surjective hψ_surjective,
      Subgroup.card_top]
  have hcardKerMul :
      Nat.card ψ.ker * Nat.card (Gal(E / K)) =
        Nat.card (Gal(L / K)) := by
    rw [← hindex]
    exact Subgroup.card_mul_index ψ.ker
  rw [hcardGalE, hcardGalL] at hcardKerMul
  have hfactor_pos : 0 < (q - 1) * q ^ m := by
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  have hcardKer :
      Nat.card ψ.ker = q ^ (n - m) := by
    have hpow : q ^ n = q ^ m * q ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    apply Nat.eq_of_mul_eq_mul_left hfactor_pos
    calc
      ((q - 1) * q ^ m) * Nat.card ψ.ker =
          Nat.card ψ.ker * ((q - 1) * q ^ m) := by
            exact Nat.mul_comm _ _
      _ = (q - 1) * q ^ n := hcardKerMul
      _ = ((q - 1) * q ^ m) * q ^ (n - m) := by
        rw [hpow, Nat.mul_assoc]
  have hexponent : n - m = n + 1 - k := by
    dsimp only [m]
    omega
  have hcardUpper :
      Nat.card
          (standardLubinTateRealUpperRamificationGroup
            hπ n (k : ℝ)) =
        q ^ (n + 1 - k) := by
    simpa [q] using
      standardLubinTateRealUpperRamificationGroup_natCard
        F hπ n k hk hkn
  apply Subgroup.eq_of_le_of_card_ge hUpperLeKer
  rw [hcardKer, hexponent, hcardUpper]

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.All
section


































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/































set_option autoImplicit false

/-!
# General finite-level Lubin--Tate theory

Public aggregate for the characteristic-independent standard division
polynomials, primitive torsion fields, analytic formal-module action, explicit
finite Galois parameterization, integral-closure valuation, ramification
filtrations and their Herbrand formula, level-field tower, and the norm of a
primitive uniformizer.  It also exports stability of a standard level under
a principal-unit change of its defining uniformizer.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.EqualCharacteristic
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
# Equal-characteristic existence for local class field theory

The explicit Lubin--Tate level over the Laurent-series model is transported
to an arbitrary equal-characteristic local field.  Together with an
unramified extension, it supplies a finite Galois extension whose norm
subgroup lies in any prescribed open finite-index subgroup of `Kˣ`.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open LubinTate.EqualCharacteristic

variable (K : Type) [Field K]

section LocalField

variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A transported equal-characteristic Lubin--Tate level whose norm subgroup
is contained in the prescribed uniformizer/principal-unit subgroup. -/
theorem exists_equalCharacteristicLubinTateFiniteGaloisExtension_normSubgroup_map_le
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (n : ℕ) (hn : 0 < n) :
    ∃ T : FiniteGaloisSubextension (intrinsicAbstractBase K),
      (T.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n).toAddSubgroup := by
  let F := equalCharacteristicTargetLocalField K
  let hKres : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F (n - 1)
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ (n - 1)
  let : FiniteDimensional K E :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ (n - 1)
  let : IsAbelianGalois K E :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ (n - 1)
  have hLT :
      localNormSubgroup K E ≤
        LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n := by
    simpa [equalCharacteristicTransportedLubinTateNormSubgroup, F, E] using
      (equalCharacteristicTransportedLubinTateNormSubgroup_le_of_pos
        K p ϖ hϖ n hn)
  exact
    exists_finiteGaloisExtension_normSubgroup_map_le_of_normSubgroup_le
      K E (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n) hLT

/-- The transported Lubin--Tate level retained as a named finite abelian
subextension of the fixed separable closure. -/
noncomputable def
    equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    FiniteAbelianSubextension (intrinsicAbstractBase K) := by
  let F := equalCharacteristicTargetLocalField K
  letI : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  letI : CharP K p := hKp
  letI : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
  letI : FiniteDimensional K E :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ m
  letI : IsAbelianGalois K E :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ m
  exact
    finiteAbelianAbstractExtensionOfEmbedding K E
      (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K E)

/-- The explicit transported Lubin--Tate level is base-linearly equivalent
to the concrete fixed field represented by its named finite abelian
subextension. -/
noncomputable def equalCharacteristicTransportedLubinTateFixedFieldEquiv
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
    E ≃ₐ[K]
      abstractFixedField K (SeparableClosure K)
        (equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
          K p ϖ hϖ m).field := by
  let F := equalCharacteristicTargetLocalField K
  letI : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  letI : CharP K p := hKp
  letI : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
  letI : FiniteDimensional K E :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ m
  letI : IsAbelianGalois K E :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ m
  let i := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K E
  let T :=
    equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
      K p ϖ hϖ m
  have hfixed :
      abstractFixedField K (SeparableClosure K) T.field =
        finiteGaloisFieldRangeOfEmbedding K E i := by
    change
      IntermediateField.fixedField
          (finiteGaloisFieldRangeOfEmbedding K E i).fixingSubgroup =
        finiteGaloisFieldRangeOfEmbedding K E i
    exact
      InfiniteGalois.fixedField_fixingSubgroup
        (finiteGaloisFieldRangeOfEmbedding K E i)
  rw [hfixed]
  exact finiteGaloisFieldRangeEquivOfEmbedding K E i

/-- The named transported Lubin--Tate subextension retains the concrete norm
containment at level `m + 1`. -/
theorem
    equalCharacteristicTransportedLubinTateFiniteAbelianSubextension_normSubgroup_map_le
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (m : ℕ) :
    let T :=
      equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
        K p ϖ hϖ m
    (T.normSubgroup (intrinsicAbsoluteUnits K)).map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
      (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 (m + 1)).toAddSubgroup := by
  let F := equalCharacteristicTargetLocalField K
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra K p ϖ hϖ m
  let : FiniteDimensional K E :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ m
  let : IsAbelianGalois K E :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ m
  have hLT :
      localNormSubgroup K E ≤
        LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 (m + 1) := by
    simpa [equalCharacteristicTransportedLubinTateNormSubgroup, F, E] using
      (equalCharacteristicTransportedLubinTateNormSubgroup_le_uniformizerPrincipalSubgroup
        K p ϖ hϖ m)
  let i := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K E
  let T :=
    equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
      K p ϖ hϖ m
  have hmap :
      (T.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom =
        additiveNormSubgroup K E := by
    simpa [T,
      equalCharacteristicTransportedLubinTateFiniteAbelianSubextension,
      i, F, E] using
      map_finiteAbelianAbstractExtension_normSubgroup_eq K E i
  change
    (T.normSubgroup (intrinsicAbsoluteUnits K)).map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
      (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 (m + 1)).toAddSubgroup
  rw [hmap]
  intro x hx
  change Additive.toMul x ∈ LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 (m + 1)
  apply hLT
  exact hx

/-- The transported equal-characteristic Lubin--Tate level, packaged as a
finite abelian subextension of the fixed separable closure. -/
theorem exists_equalCharacteristicLubinTateFiniteAbelianExtension_normSubgroup_map_le
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (n : ℕ) (hn : 0 < n) :
    ∃ T : FiniteAbelianSubextension (intrinsicAbstractBase K),
      (T.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n).toAddSubgroup := by
  refine
    ⟨equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
        K p ϖ hϖ (n - 1), ?_⟩
  simpa [Nat.sub_add_cancel hn] using
    (equalCharacteristicTransportedLubinTateFiniteAbelianSubextension_normSubgroup_map_le
      K p ϖ hϖ (n - 1))

/-- The named finite abelian standard compositum: its first factor is the
canonical degree-`d` unramified extension and its second factor is the
transported Lubin--Tate level indexed by `n - 1`, whose norm subgroup uses
the principal-unit level `n`. -/
noncomputable def equalCharacteristicStandardFiniteAbelianCompositum
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (d n : ℕ) (hd : 0 < d) :
    FiniteAbelianSubextension (intrinsicAbstractBase K) :=
  (localFiniteUnramifiedAbelianSubextension K d hd).compositum
    (equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
      K p ϖ hϖ (n - 1))

/-- The concrete fixed field of the named standard compositum is the
compositum of its unramified and transported Lubin--Tate fixed fields. -/
theorem equalCharacteristicStandardFiniteAbelianCompositum_fixedField_eq_sup
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (ϖ : Kˣ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (d n : ℕ) (hd : 0 < d) :
    abstractFixedField K (SeparableClosure K)
        (equalCharacteristicStandardFiniteAbelianCompositum
          K p ϖ hϖ d n hd).field =
      abstractFixedField K (SeparableClosure K)
          (localFiniteUnramifiedAbelianSubextension K d hd).field ⊔
        abstractFixedField K (SeparableClosure K)
          (equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
            K p ϖ hϖ (n - 1)).field := by
  simpa [equalCharacteristicStandardFiniteAbelianCompositum] using
    (finiteAbelianSubextension_compositum_fixedField K
      (localFiniteUnramifiedAbelianSubextension K d hd)
      (equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
        K p ϖ hϖ (n - 1)))

/-- The ordinary norm subgroup of the named standard compositum is contained
in every overgroup of `⟨ϖ^d⟩ U^n`. -/
theorem
    equalCharacteristicStandardFiniteAbelianCompositum_nativeNormSubgroup_le
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : Subgroup Kˣ)
    (ϖ : Kˣ) (d n : ℕ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (hd : 0 < d) (hn : 0 < n)
    (hstandard : LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ d n ≤ H) :
    finiteAbelianNormSubgroup K
        (equalCharacteristicStandardFiniteAbelianCompositum
          K p ϖ hϖ d n hd) ≤
      H := by
  let U := localFiniteUnramifiedAbelianSubextension K d hd
  let T :=
    equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
      K p ϖ hϖ (n - 1)
  have hUle :
      (U.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (unramifiedNormSubgroup K d).toAddSubgroup := by
    simpa [U] using
      localFiniteUnramifiedAbelianSubextension_normSubgroup_map_le
        K d hd
  have hTle :
      (T.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n).toAddSubgroup := by
    simpa [T, Nat.sub_add_cancel hn] using
      (equalCharacteristicTransportedLubinTateFiniteAbelianSubextension_normSubgroup_map_le
        K p ϖ hϖ (n - 1))
  have hP :
      (U.compositum T).normSubgroup (intrinsicAbsoluteUnits K) ≤
        H.toAddSubgroup.map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).toAddMonoidHom :=
    finiteAbelianCompositum_normSubgroup_le_of_standard
      K H ϖ d n hϖ hstandard U T hUle hTle
  simpa [equalCharacteristicStandardFiniteAbelianCompositum, U, T] using
    (finiteAbelianNormSubgroup_le_of_abstractNormSubgroup_le_map
      K (U.compositum T) H hP)

/-- The two finite abelian factors of the positive-characteristic standard
construction can be retained explicitly, together with their norm controls
and the native norm containment for their compositum. -/
theorem
    exists_equalCharacteristicStandardFiniteAbelianCompositum_nativeNormSubgroup_le
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : Subgroup Kˣ)
    (ϖ : Kˣ) (d n : ℕ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (hd : 0 < d) (hn : 0 < n)
    (hstandard : LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ d n ≤ H) :
    ∃ U T : FiniteAbelianSubextension (intrinsicAbstractBase K),
      (U.normSubgroup (intrinsicAbsoluteUnits K)).map
            (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
          (unramifiedNormSubgroup K d).toAddSubgroup ∧
        (T.normSubgroup (intrinsicAbsoluteUnits K)).map
            (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
          (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n).toAddSubgroup ∧
        finiteAbelianNormSubgroup K (U.compositum T) ≤ H := by
  obtain ⟨U, hUle⟩ :=
    exists_unramifiedFiniteAbelianExtension_normSubgroup_map_le K d hd
  obtain ⟨T, hTle⟩ :=
    exists_equalCharacteristicLubinTateFiniteAbelianExtension_normSubgroup_map_le
      K p ϖ hϖ n hn
  have hP :
      (U.compositum T).normSubgroup (intrinsicAbsoluteUnits K) ≤
        H.toAddSubgroup.map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).toAddMonoidHom :=
    finiteAbelianCompositum_normSubgroup_le_of_standard
      K H ϖ d n hϖ hstandard U T hUle hTle
  refine ⟨U, T, hUle, hTle, ?_⟩
  exact
    finiteAbelianNormSubgroup_le_of_abstractNormSubgroup_le_map
      K (U.compositum T) H hP

/-- A standard subgroup in positive characteristic is dominated by the norm
subgroup of an explicitly assembled finite abelian compositum: an unramified
factor controls the uniformizer exponent and a transported Lubin--Tate factor
controls the principal units. -/
theorem exists_equalCharacteristicStandardFiniteAbelianExtension_normSubgroup_le
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : Subgroup Kˣ)
    (ϖ : Kˣ) (d n : ℕ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (hd : 0 < d) (hn : 0 < n)
    (hstandard : LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ d n ≤ H) :
    ∃ P : FiniteAbelianSubextension (intrinsicAbstractBase K),
      P.normSubgroup (intrinsicAbsoluteUnits K) ≤
        H.toAddSubgroup.map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).toAddMonoidHom := by
  obtain ⟨U, hUle⟩ :=
    exists_unramifiedFiniteAbelianExtension_normSubgroup_map_le K d hd
  obtain ⟨T, hTle⟩ :=
    exists_equalCharacteristicLubinTateFiniteAbelianExtension_normSubgroup_map_le
      K p ϖ hϖ n hn
  refine ⟨U.compositum T, ?_⟩
  exact
    finiteAbelianCompositum_normSubgroup_le_of_standard
      K H ϖ d n hϖ hstandard U T hUle hTle

/-- Native field-facing form of the preceding construction: the represented
finite abelian fixed field has ordinary norm subgroup contained in the
prescribed standard overgroup. -/
theorem exists_equalCharacteristicStandardFiniteAbelianNativeNormSubgroup_le
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : Subgroup Kˣ)
    (ϖ : Kˣ) (d n : ℕ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (hd : 0 < d) (hn : 0 < n)
    (hstandard : LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ d n ≤ H) :
    ∃ P : FiniteAbelianSubextension (intrinsicAbstractBase K),
      finiteAbelianNormSubgroup K P ≤ H := by
  obtain ⟨P, hP⟩ :=
    exists_equalCharacteristicStandardFiniteAbelianExtension_normSubgroup_le
      K p H ϖ d n hϖ hd hn hstandard
  exact
    ⟨P,
      finiteAbelianNormSubgroup_le_of_abstractNormSubgroup_le_map
        K P H hP⟩

/-- In positive characteristic, every ordinary open finite-index subgroup of
`Kˣ` is open for the norm topology. -/
theorem openFiniteIndexSubgroup_isNormOpen_of_charP
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (H : Subgroup Kˣ) [H.FiniteIndex]
    (hH : IsOpen (H : Set Kˣ)) :
    let A := intrinsicAbsoluteUnits K
    let B := intrinsicAbstractBase K
    let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
    ClassFormation.IsNormOpen A B
      ((H.toAddSubgroup.map e.toAddMonoidHom :
        AddSubgroup (ambientFixedAddSubgroup A B)) :
        Set (ambientFixedAddSubgroup A B)) := by
  let A := intrinsicAbsoluteUnits K
  let B := intrinsicAbstractBase K
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  obtain ⟨ϖ, d, n, hϖ, hd, hn, hstandard⟩ :=
    LocalFieldTheory.exists_uniformizerPrincipalSubgroup_le_of_isOpen_finiteIndex
      K H hH
  obtain ⟨U, hUle⟩ :=
    exists_unramifiedFiniteGaloisExtension_normSubgroup_map_le K d hd
  obtain ⟨T, hTle⟩ :=
    exists_equalCharacteristicLubinTateFiniteGaloisExtension_normSubgroup_map_le
      K p ϖ hϖ n hn
  let P := U.compositum T
  have hP :
      P.normSubgroup A ≤ H.toAddSubgroup.map e.toAddMonoidHom := by
    simpa [A, B, e, P] using
      (finiteGaloisCompositum_normSubgroup_le_of_standard
        K H ϖ d n hϖ hstandard U T hUle hTle)
  exact (ClassFormation.normTopology_addSubgroup_isOpen_iff A B
    (H.toAddSubgroup.map e.toAddMonoidHom)).2 ⟨P, hP⟩

/-- In positive characteristic, every ordinary open finite-index subgroup is
the ordinary norm subgroup of a finite abelian subextension. -/
theorem finiteAbelianNormSubgroupMap_surjective_of_charP
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Surjective (finiteAbelianNormSubgroupMap K) := by
  intro H
  let : H.subgroup.FiniteIndex := H.finiteIndex
  apply exists_finiteAbelianNormSubgroup_eq_of_normOpen K H
  exact openFiniteIndexSubgroup_isNormOpen_of_charP
    K p H.subgroup H.isOpen

/-- Positive-characteristic local existence as an order isomorphism: finite
abelian subextensions correspond to ordinary open finite-index subgroups of
Kˣ with the opposite inclusion order. -/
noncomputable def finiteAbelianNormSubgroupOrderIso_of_charP
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    FiniteAbelianSubextension (intrinsicAbstractBase K) ≃o
      (OpenFiniteIndexSubgroup K)ᵒᵈ where
  toEquiv := Equiv.ofBijective (finiteAbelianNormSubgroupMap K)
    ⟨finiteAbelianNormSubgroupMap_injective K,
      finiteAbelianNormSubgroupMap_surjective_of_charP K p⟩
  map_rel_iff' := by
    intro L₁ L₂
    change finiteAbelianNormSubgroup K L₂ ≤
        finiteAbelianNormSubgroup K L₁ ↔ L₁ ≤ L₂
    exact (finiteAbelianSubextension_le_iff_normSubgroup_le K L₁ L₂).symm

/-- Underlying equivalence of positive-characteristic local existence. -/
noncomputable def finiteAbelianNormSubgroupEquiv_of_charP
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    FiniteAbelianSubextension (intrinsicAbstractBase K) ≃
      OpenFiniteIndexSubgroup K :=
  (finiteAbelianNormSubgroupOrderIso_of_charP K p).toEquiv

/-- States the theorem `finiteAbelianNormSubgroupOrderIso_of_charP_apply`. -/
@[simp]
theorem finiteAbelianNormSubgroupOrderIso_of_charP_apply
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    finiteAbelianNormSubgroupOrderIso_of_charP K p L =
      finiteAbelianNormSubgroupMap K L := by
  rfl

end LocalField

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.StandardFilteredArtinComparison
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Filtered Artin comparison for standard Lubin--Tate levels

This module records the characteristic-independent part of the filtered
Artin comparison for the canonical standard Lubin--Tate tower.

The local Artin image of a lower level's norm subgroup is the kernel of
restriction from a higher level, and powers of the chosen base uniformizer
lie in the Artin kernel.  The source theorem
`standardLubinTateCanonicalUniformizerPrincipalSubgroup_eq_normSubgroup`
identifies the canonical norm subgroup with the canonical
uniformizer-principal subgroup.  Rewriting by this equality and cancelling
the uniformizer factor gives the positive integral Artin comparison;
`standardLubinTateRealUpperRamificationGroup_eq_restrictKer` identifies the
same restriction kernel with the upper ramification group.  Concretely, the
proof composes
`standardLubinTateNormSubgroup_map_artin_eq_restrictKer`,
`standardLubinTateBaseUniformizerUnit_zpowers_le_artinKer`, and
`standardLubinTateRealUpperRamificationGroup_eq_restrictKer`, using the exact
norm formula only as the source-produced rewrite between the first two steps.

No norm-subgroup equality or containment is accepted as a theorem
hypothesis here.  The imported equality is proved from the
changed-uniformizer construction, and the zero-index comparison needs only
the independently known uniformizer norm.
-/

noncomputable section

open scoped ValuativeRel

namespace LocalClassFieldTheory

open RamificationTheory RamificationTheory.LocalField

open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.IsNonarchimedeanLocalField
open LubinTate
open RamificationTheory.HilbertRamification.Higher

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Mapping the kernel of a composite through a surjective first map gives
the kernel of the second map. -/
theorem map_composite_ker_eq_ker_of_surjective
    {A G H : Type*} [Group A] [Group G] [Group H]
    (φ : A →* G) (ψ : G →* H)
    (hφ : Function.Surjective φ) :
    (ψ.comp φ).ker.map φ = ψ.ker := by
  rw [← MonoidHom.comap_ker, Subgroup.map_comap_eq,
    φ.range_eq_top_of_surjective hφ, top_inf_eq]

/-- In a tower of standard Lubin--Tate levels, the Artin image of the lower
level norm subgroup is exactly the kernel of restriction to that level. -/
theorem standardLubinTateNormSubgroup_map_artin_eq_restrictKer
    {π : (standardLocalField K).valuationSubring}
    (hπ :
      (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
        (π : K))
    {m n : ℕ} (hmn : m ≤ n) :
    let F := standardLocalField K
    let E := standardLubinTateLevelField hπ m
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K E :=
      standardLubinTateLevelField_finiteDimensional hπ m
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K E :=
      standardLubinTateLevelField_isAbelianGalois F hπ m
    letI : IsAbelianGalois K L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    (standardLubinTateNormSubgroup hπ m).map
        (abelianLocalArtinMonoidHom K L) =
      (intermediateFieldRestrictNormalHom E L
        (standardLubinTateLevelField_mono hπ hmn)).ker := by
  let F := standardLocalField K
  let E := standardLubinTateLevelField hπ m
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K E :=
    standardLubinTateLevelField_finiteDimensional hπ m
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K E :=
    standardLubinTateLevelField_isAbelianGalois F hπ m
  let : IsAbelianGalois K L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  let hEL : E ≤ L := standardLubinTateLevelField_mono hπ hmn
  let φ := abelianLocalArtinMonoidHom K L
  let ψ := intermediateFieldRestrictNormalHom E L hEL
  have hrestrict :
      ψ.comp φ = abelianLocalArtinMonoidHom K E :=
    abelianLocalArtinMonoidHom_restrict K E L hEL
  have hker :
      (ψ.comp φ).ker = standardLubinTateNormSubgroup hπ m := by
    rw [hrestrict, abelianLocalArtinMonoidHom_ker]
    rfl
  calc
    (standardLubinTateNormSubgroup hπ m).map φ =
        (ψ.comp φ).ker.map φ := by rw [hker]
    _ = ψ.ker :=
      map_composite_ker_eq_ker_of_surjective
        φ ψ (abelianLocalArtinMonoidHom_surjective K L)

/-- Every integral power of the chosen standard base uniformizer lies in
the kernel of the standard finite Artin map. -/
theorem standardLubinTateBaseUniformizerUnit_zpowers_le_artinKer
    {π : (standardLocalField K).valuationSubring}
    (hπ :
      (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
        (π : K))
    (n : ℕ) :
    let F := standardLocalField K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    Subgroup.zpowers (standardLubinTateBaseUniformizerUnit hπ) ≤
      (abelianLocalArtinMonoidHom K L).ker := by
  let F := standardLocalField K
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  dsimp only
  rw [abelianLocalArtinMonoidHom_ker]
  change
    Subgroup.zpowers (standardLubinTateBaseUniformizerUnit hπ) ≤
      standardLubinTateNormSubgroup hπ n
  exact
    standardLubinTateBaseUniformizerUnit_zpowers_le_normSubgroup hπ n

/-- In a tower of canonical standard Lubin--Tate levels, the local Artin
image of `U_K^(m+1)` is exactly the kernel of restriction to level `m`.

The exact norm-subgroup formula supplies the composite kernel
`⟨ϖ⟩ · U_K^(m+1)`.  The uniformizer factor is already in the kernel of the
Artin map to the upper level, so only the principal-unit image remains. -/
theorem
    standardLubinTateCanonicalArtinPrincipalUnitsImage_eq_restrictKer
    {m n : ℕ} (hmn : m ≤ n) :
    let F := standardLocalField K
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let E := standardLubinTateLevelField hπ m
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K E :=
      standardLubinTateLevelField_finiteDimensional hπ m
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K E :=
      standardLubinTateLevelField_isAbelianGalois F hπ m
    letI : IsAbelianGalois K L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    (LocalFieldTheory.fieldPrincipalUnits K (m + 1)).map
        (abelianLocalArtinMonoidHom K L) =
      (intermediateFieldRestrictNormalHom E L
        (standardLubinTateLevelField_mono hπ hmn)).ker := by
  let F := standardLocalField K
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let E := standardLubinTateLevelField hπ m
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K E :=
    standardLubinTateLevelField_finiteDimensional hπ m
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K E :=
    standardLubinTateLevelField_isAbelianGalois F hπ m
  let : IsAbelianGalois K L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  let φ := abelianLocalArtinMonoidHom K L
  let Z := Subgroup.zpowers (standardLubinTateBaseUniformizerUnit hπ)
  let U := LocalFieldTheory.fieldPrincipalUnits K (m + 1)
  have hZ : Z ≤ φ.ker := by
    simpa only [Z, φ] using
      standardLubinTateBaseUniformizerUnit_zpowers_le_artinKer
        K hπ n
  have hZU :
      Z ⊔ U = standardLubinTateNormSubgroup hπ m := by
    simpa [Z, U, LocalFieldTheory.uniformizerPrincipalSubgroup] using
      standardLubinTateCanonicalUniformizerPrincipalSubgroup_eq_normSubgroup
        K m
  calc
    (LocalFieldTheory.fieldPrincipalUnits K (m + 1)).map φ =
        ⊥ ⊔ U.map φ := by simp [U]
    _ = Z.map φ ⊔ U.map φ := by
      rw [(Subgroup.map_eq_bot_iff Z).2 hZ]
    _ = (Z ⊔ U).map φ :=
      (Subgroup.map_sup Z U φ).symm
    _ = (standardLubinTateNormSubgroup hπ m).map φ := by
      rw [hZU]
    _ =
        (intermediateFieldRestrictNormalHom E L
          (standardLubinTateLevelField_mono hπ hmn)).ker := by
      simpa [F, hπ, E, L, φ] using
        standardLubinTateNormSubgroup_map_artin_eq_restrictKer
          K hπ hmn

/-- Integral filtered local reciprocity for a canonical standard
Lubin--Tate level.  At every positive visible index `k`, the Artin image of
`U_K^k` is the canonical local upper ramification group at `k`. -/
theorem
    standardLubinTateCanonicalArtinPrincipalUnitsImage_eq_localUpperRamificationGroup
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    let F := standardLocalField K
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    artinPrincipalUnitGroup K L k =
      localUpperRamificationGroup K L (k : ℝ) := by
  let F := standardLocalField K
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let L := standardLubinTateLevelField hπ n
  let m := k - 1
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  have hmn : m ≤ n := by
    dsimp only [m]
    omega
  have hArtin :=
    standardLubinTateCanonicalArtinPrincipalUnitsImage_eq_restrictKer
      K hmn
  have hUpper :=
    standardLubinTateRealUpperRamificationGroup_eq_restrictKer
      K hπ n k hk hkn
  have hLocal :=
    standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
      K hπ n (k : ℝ)
  simpa [artinPrincipalUnitGroup, m, Nat.sub_add_cancel hk] using
    hArtin.trans (hUpper.symm.trans hLocal)

/-- The canonical local upper ramification group is trivial at the first
integral index beyond the nontrivial range of standard level `n`. -/
theorem
    standardLubinTateCanonicalLocalUpperRamificationGroup_succ_eq_bot
    (n : ℕ) :
    let F := standardLocalField K
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsGalois K L :=
      standardLubinTateLevelField_isGalois (F := F) hπ n
    localUpperRamificationGroup K L ((n + 1 : ℕ) : ℝ) = ⊥ := by
  let F := standardLocalField K
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  have hcard :
      Nat.card
          (standardLubinTateRealUpperRamificationGroup
            hπ n ((n + 1 : ℕ) : ℝ)) = 1 := by
    simpa using
      standardLubinTateRealUpperRamificationGroup_natCard
        F hπ n (n + 1) (by omega) (by omega)
  have hbot :
      standardLubinTateRealUpperRamificationGroup
          hπ n ((n + 1 : ℕ) : ℝ) = ⊥ :=
    Subgroup.eq_bot_of_card_le _ (by omega)
  calc
    localUpperRamificationGroup K L ((n + 1 : ℕ) : ℝ) =
        standardLubinTateRealUpperRamificationGroup
          hπ n ((n + 1 : ℕ) : ℝ) :=
      (standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
        K hπ n ((n + 1 : ℕ) : ℝ)).symm
    _ = ⊥ := hbot

/-- The Artin image of `U_K^(n+1)` is trivial on canonical standard level
`n`. -/
theorem
    standardLubinTateCanonicalArtinPrincipalUnitGroup_succ_eq_bot
    (n : ℕ) :
    let F := standardLocalField K
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    artinPrincipalUnitGroup K L (n + 1) = ⊥ := by
  let F := standardLocalField K
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  exact
    (standardLubinTateCanonicalArtinPrincipalUnitsImage_eq_localUpperRamificationGroup
      K n (n + 1) (by omega) (by omega)).trans
      (standardLubinTateCanonicalLocalUpperRamificationGroup_succ_eq_bot
        K n)

/-- The canonical standard subgroup and the canonical standard norm
subgroup have the same index. -/
theorem
    standardLubinTateCanonicalUniformizerPrincipalSubgroup_index_eq_normSubgroup_index
    (n : ℕ) :
    (LocalFieldTheory.uniformizerPrincipalSubgroup K
        (standardLubinTateBaseUniformizerUnit
          (standardLocalFieldUniformizer_isUniformizer K))
        1 (n + 1)).index =
      (standardLubinTateNormSubgroup
        (standardLocalFieldUniformizer_isUniformizer K) n).index := by
  rw [
    standardLubinTateCanonicalUniformizerPrincipalSubgroup_index,
    standardLubinTateCanonicalNormSubgroup_index]

/-- The index of the canonical uniformizer-principal subgroup is nonzero,
so equality with a containing subgroup of the same index may be concluded
using `subgroup_eq_of_le_of_index_eq_of_ne_zero`. -/
theorem
    standardLubinTateCanonicalUniformizerPrincipalSubgroup_index_ne_zero
    (n : ℕ) :
    (LocalFieldTheory.uniformizerPrincipalSubgroup K
        (standardLubinTateBaseUniformizerUnit
          (standardLocalFieldUniformizer_isUniformizer K))
        1 (n + 1)).index ≠ 0 := by
  rw [standardLubinTateCanonicalUniformizerPrincipalSubgroup_index]
  have hq : 1 < Nat.card 𝓀[K] := by
    exact Finite.one_lt_card
  exact
    Nat.ne_of_gt
      (Nat.mul_pos
        (Nat.sub_pos_of_lt hq)
        (Nat.pow_pos (Nat.zero_lt_one.trans hq)))

omit [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] in
/-- The explicit lower ramification group of a standard Lubin--Tate level
is full at index zero. -/
theorem standardLubinTateRealLowerRamificationGroup_zero_eq_top
    (F : LocalField K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateRealLowerRamificationGroup hπ n 0 = ⊤ := by
  have hparameter :
      standardLubinTateUnitParameterSubgroup F n 0 = ⊤ := by
    apply top_unique
    intro a _ha
    rw [← standardLubinTateUnitParameterChosenRepresentative_spec F n a]
    exact
      (standardLubinTateUnitParameterClass_mem_subgroup_iff
        F n 0 (Nat.zero_le (n + 1))
        (standardLubinTateUnitParameterChosenRepresentative F n a)).2
        (by simp)
  ext σ
  obtain ⟨a, rfl⟩ :=
    standardLubinTateUnitParameterToGal_surjective F hπ n σ
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num]
  rw [mem_standardLubinTateRealLowerRamificationGroup_nat_iff_primitivePoint]
  have hmem : a ∈ standardLubinTateUnitParameterSubgroup F n 0 := by
    rw [hparameter]
    exact Subgroup.mem_top a
  have hge :=
    (standardLubinTateUnitParameterToGal_displacement_addVal_ge_iff_mem_parameterSubgroup
      F hπ n a 0 (Nat.zero_le (n + 1))).2 hmem
  constructor
  · intro _
    exact Subgroup.mem_top _
  · intro _
    simpa only [pow_zero, zero_add] using hge

omit [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] in
/-- The explicit upper ramification group of a standard Lubin--Tate level
is full at index zero. -/
theorem standardLubinTateRealUpperRamificationGroup_zero_eq_top
    (F : LocalField K) {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateRealUpperRamificationGroup hπ n 0 = ⊤ := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num]
  rw [
    standardLubinTateRealUpperRamificationGroup_nat_eq_lower_pow_sub_one
      F hπ n 0 (by omega)]
  simpa using
    standardLubinTateRealLowerRamificationGroup_zero_eq_top K F hπ n

/-- The canonical local upper ramification group of a standard
Lubin--Tate level is full at index zero. -/
theorem standardLubinTateLocalUpperRamificationGroup_zero_eq_top
    {π : (standardLocalField K).valuationSubring}
    (hπ :
      (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
        (π : K))
    (n : ℕ) :
    let F := standardLocalField K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsGalois K L :=
      standardLubinTateLevelField_isGalois (F := F) hπ n
    localUpperRamificationGroup K L 0 = ⊤ := by
  let F := standardLocalField K
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  calc
    localUpperRamificationGroup K L 0 =
        standardLubinTateRealUpperRamificationGroup hπ n 0 :=
      (standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
        K hπ n 0).symm
    _ = ⊤ :=
      standardLubinTateRealUpperRamificationGroup_zero_eq_top K F hπ n

/-- The Artin image of the full valuation-ring unit group is the full
Galois group of a canonical standard Lubin--Tate level. -/
theorem
    standardLubinTateCanonicalArtinPrincipalUnitGroup_zero_eq_top
    (n : ℕ) :
    let F := standardLocalField K
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    artinPrincipalUnitGroup K L 0 = ⊤ := by
  let F := standardLocalField K
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  let varpi : Kˣ := standardLubinTateBaseUniformizerUnit hπ
  let pi : Kˣ := varpi⁻¹
  have hpi : valuationMap K (Additive.ofMul pi) = 1 := by
    simpa only [pi, varpi] using
      standardLubinTateCanonicalBaseUniformizerUnit_inv_valuationMap K
  have hpiKer :
      Subgroup.zpowers pi ≤
        (abelianLocalArtinMonoidHom K L).ker := by
    rw [abelianLocalArtinMonoidHom_ker]
    change
      Subgroup.zpowers pi ≤
        standardLubinTateNormSubgroup hπ n
    simpa only [pi, varpi, Subgroup.zpowers_inv] using
      standardLubinTateBaseUniformizerUnit_zpowers_le_normSubgroup hπ n
  unfold artinPrincipalUnitGroup
  apply top_unique
  intro σ _hσ
  obtain ⟨x, hx⟩ :=
    abelianLocalArtinMonoidHom_surjective K L σ
  obtain ⟨u, hdecomp⟩ :=
    exists_integerUnit_mul_uniformizer_zpow K pi hpi x
  have hpowKer :
      pi ^ valuationMap K (Additive.ofMul x) ∈
        (abelianLocalArtinMonoidHom K L).ker :=
    hpiKer (Subgroup.zpow_mem_zpowers pi _)
  have hpow :
      abelianLocalArtinMonoidHom K L
          (pi ^ valuationMap K (Additive.ofMul x)) = 1 :=
    MonoidHom.mem_ker.mp hpowKer
  refine ⟨integerUnitsToFieldUnits K u, ?_, ?_⟩
  · unfold LocalFieldTheory.fieldPrincipalUnits
    exact ⟨u, by simp, rfl⟩
  · rw [← hx, ← hdecomp, map_mul, hpow, mul_one]

/-- Filtered local reciprocity holds at real index zero for the canonical
standard Lubin--Tate level. -/
theorem
    standardLubinTateCanonicalArtinPrincipalUnitStepGroup_zero_eq_localUpper
    (n : ℕ) :
    let F := standardLocalField K
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    artinPrincipalUnitStepGroup K L 0 =
      localUpperRamificationGroup K L 0 := by
  let F := standardLocalField K
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  calc
    artinPrincipalUnitStepGroup K L 0 =
        artinPrincipalUnitGroup K L 0 := by
      simp [artinPrincipalUnitStepGroup, natCeilStepFiltration]
    _ = ⊤ :=
      standardLubinTateCanonicalArtinPrincipalUnitGroup_zero_eq_top K n
    _ = localUpperRamificationGroup K L 0 :=
      (standardLubinTateLocalUpperRamificationGroup_zero_eq_top
        K hπ n).symm

/-- Beyond the last visible standard level, the real Artin
principal-unit step group is trivial. -/
theorem
    standardLubinTateCanonicalArtinPrincipalUnitStepGroup_eq_bot_of_level_lt_ceil
    (n : ℕ) (t : ℝ) (hlevel : n + 1 < ⌈t⌉₊) :
    let F := standardLocalField K
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    artinPrincipalUnitStepGroup K L t = ⊥ := by
  let F := standardLocalField K
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  unfold artinPrincipalUnitStepGroup natCeilStepFiltration
  apply le_antisymm
  · have hle :=
      artinPrincipalUnitGroup_antitone K L (Nat.le_of_lt hlevel)
    rw [
      standardLubinTateCanonicalArtinPrincipalUnitGroup_succ_eq_bot
        K n] at hle
    exact hle
  · exact bot_le

/-- Beyond the last visible standard level, the canonical local upper
ramification group is trivial. -/
theorem
    standardLubinTateCanonicalLocalUpperRamificationGroup_eq_bot_of_level_lt_ceil
    (n : ℕ) (t : ℝ) (hlevel : n + 1 < ⌈t⌉₊) :
    let F := standardLocalField K
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsGalois K L :=
      standardLubinTateLevelField_isGalois (F := F) hπ n
    localUpperRamificationGroup K L t = ⊥ := by
  let F := standardLocalField K
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  have ht : (((n + 1 : ℕ) : ℝ)) ≤ t := by
    have hsucc : n + 1 + 1 ≤ ⌈t⌉₊ := by
      omega
    exact (Nat.add_one_le_ceil_iff.mp hsucc).le
  apply le_antisymm
  · have hle := localUpperRamificationGroup_antitone K L ht
    rw [
      standardLubinTateCanonicalLocalUpperRamificationGroup_succ_eq_bot
        K n] at hle
    exact hle
  · exact bot_le

/-- Real filtered local reciprocity for every canonical standard
Lubin--Tate level.  At each nonnegative real index, the Artin image of the
natural-ceiling principal-unit step is the canonical upper ramification
group. -/
theorem
    standardLubinTateCanonicalArtinPrincipalUnitStepGroup_eq_localUpperRamificationGroup
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    let F := standardLocalField K
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K L :=
      standardLubinTateLevelField_isAbelianGalois F hπ n
    artinPrincipalUnitStepGroup K L t =
      localUpperRamificationGroup K L t := by
  let F := standardLocalField K
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let L := standardLubinTateLevelField hπ n
  let k : ℕ := ⌈t⌉₊
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  by_cases hkzero : k = 0
  · have hceilzero : ⌈t⌉₊ = 0 := by
      simpa only [k] using hkzero
    have htzero : t = 0 :=
      le_antisymm (Nat.ceil_eq_zero.mp hceilzero) ht
    subst t
    exact
      standardLubinTateCanonicalArtinPrincipalUnitStepGroup_zero_eq_localUpper
        K n
  · have hk : 1 ≤ k := by
      omega
    by_cases hkn : k ≤ n + 1
    · have hLocalStep :
          localUpperRamificationGroup K L t =
            localUpperRamificationGroup K L (k : ℝ) := by
        calc
          localUpperRamificationGroup K L t =
              standardLubinTateRealUpperRamificationGroup hπ n t :=
            (standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
              K hπ n t).symm
          _ =
              standardLubinTateRealUpperRamificationGroup
                hπ n (k : ℝ) := by
            have hstep :=
              standardLubinTateRealUpperRamificationGroup_eq_natCeil
                F hπ n t
                  (by simpa only [k] using hk)
                  (by simpa only [k] using hkn)
            simpa only [k] using hstep
          _ = localUpperRamificationGroup K L (k : ℝ) :=
            standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
              K hπ n (k : ℝ)
      change
        artinPrincipalUnitGroup K L k =
          localUpperRamificationGroup K L t
      exact
        (standardLubinTateCanonicalArtinPrincipalUnitsImage_eq_localUpperRamificationGroup
          K n k hk hkn).trans hLocalStep.symm
    · have hlevel : n + 1 < ⌈t⌉₊ := by
        dsimp only [k] at hkn
        omega
      exact
        (standardLubinTateCanonicalArtinPrincipalUnitStepGroup_eq_bot_of_level_lt_ceil
          K n t hlevel).trans
          (standardLubinTateCanonicalLocalUpperRamificationGroup_eq_bot_of_level_lt_ceil
            K n t hlevel).symm

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LubinTate.All
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Lubin--Tate theory

This is the public aggregate for Lubin--Tate theory.  It exports the formal
module foundations, the characteristic-independent standard finite-level
division fields and their lower/upper ramification formulas, and the explicit
equal-characteristic construction.  The
norm-subgroup calculation and transport used by local class field theory are
exported from `LocalClassFieldTheory.LubinTateApplication`, and the
field-facing existence theorem from
`LocalClassFieldTheory.Finite.Existence.EqualCharacteristic`.
The equal-characteristic construction is organized by its mathematical stages
below `LubinTate.EqualCharacteristic`.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.EqualCharacteristicTransportedFixedFieldComparison
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Filtered reciprocity on the named transported Lubin--Tate fixed field

The transported Lubin--Tate level used by equal-characteristic existence is
represented inside the fixed separable closure by a named finite abelian
subextension.  The canonical algebra equivalence to that fixed field
transports both the local Artin filtration and the upper ramification
filtration, so real filtered reciprocity holds on the named factor.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

namespace LocalClassFieldTheory

open RamificationTheory.LocalField
open LubinTate

open LocalClassFieldTheory
open LocalFieldTheory
open LubinTate.EqualCharacteristic

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Mapping the Artin principal-unit step group along a base-linear
equivalence gives the corresponding group on the equivalent extension. -/
theorem artinPrincipalUnitStepGroup_map_autCongr
    (L M : Type) [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsAbelianGalois K L] [IsAbelianGalois K M]
    (e : L ≃ₐ[K] M) (t : ℝ) :
    Subgroup.map (AlgEquiv.autCongr e).toMonoidHom
        (artinPrincipalUnitStepGroup K L t) =
      artinPrincipalUnitStepGroup K M t := by
  unfold artinPrincipalUnitStepGroup RamificationTheory.natCeilStepFiltration
    artinPrincipalUnitGroup
  rw [Subgroup.map_map]
  rw [abelianLocalArtinMonoidHom_autCongr K L M e]

/-- Real filtered local reciprocity for the named fixed field representing
a transported equal-characteristic Lubin--Tate level. -/
theorem
    equalCharacteristicTransportedLubinTateFixedField_filteredLocalReciprocity
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : _root_.LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul ϖ) = 1)
    (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    let F := equalCharacteristicTargetLocalField K
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ m
    let T :=
      equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
        K p ϖ hϖ m
    let M :=
      abstractFixedField K (SeparableClosure K) T.field
    letI : FiniteDimensional K M :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) T.field
          (finiteAbelianSubextension_finite_over_absoluteBase K T)
    letI : IsAbelianGalois K M :=
      finiteAbelianSubextension_fixedField_isAbelianGalois K T
    artinPrincipalUnitStepGroup K M t =
      localUpperRamificationGroup K M t := by
  let F := equalCharacteristicTargetLocalField K
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ m
  let : FiniteDimensional K E :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K p ϖ hϖ m
  let : IsAbelianGalois K E :=
    equalCharacteristicTransportedLubinTateLevel_isAbelianGalois
      K p ϖ hϖ m
  let T :=
    equalCharacteristicTransportedLubinTateFiniteAbelianSubextension
      K p ϖ hϖ m
  let M :=
    abstractFixedField K (SeparableClosure K) T.field
  let : FiniteDimensional K M :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) T.field
        (finiteAbelianSubextension_finite_over_absoluteBase K T)
  let : IsAbelianGalois K M :=
    finiteAbelianSubextension_fixedField_isAbelianGalois K T
  let e : E ≃ₐ[K] M :=
    equalCharacteristicTransportedLubinTateFixedFieldEquiv
      K p ϖ hϖ m
  let q : Gal(E / K) ≃* Gal(M / K) :=
    AlgEquiv.autCongr e
  have hArtin :
      Subgroup.map q.toMonoidHom
          (artinPrincipalUnitStepGroup K E t) =
        artinPrincipalUnitStepGroup K M t :=
    artinPrincipalUnitStepGroup_map_autCongr K E M e t
  have hUpper :
      Subgroup.map q.toMonoidHom
          (localUpperRamificationGroup K E t) =
        localUpperRamificationGroup K M t :=
    localUpperRamificationGroup_map_autCongr K E M e t
  have hExplicit :
      artinPrincipalUnitStepGroup K E t =
        localUpperRamificationGroup K E t :=
    equalCharacteristicTransportedLubinTateArtinPrincipalUnitStepGroup_eq_localUpperRamificationGroup
      K p ϖ hϖ m t ht
  calc
    artinPrincipalUnitStepGroup K M t =
        Subgroup.map q.toMonoidHom
          (artinPrincipalUnitStepGroup K E t) :=
      hArtin.symm
    _ =
        Subgroup.map q.toMonoidHom
          (localUpperRamificationGroup K E t) := by
      rw [hExplicit]
    _ = localUpperRamificationGroup K M t := hUpper

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.Classification
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Classification by open finite-index norm subgroups

Combining the mixed- and equal-characteristic existence arguments gives the
unconditional order isomorphism between finite abelian subextensions of the
fixed separable closure and open finite-index subgroups of the local
multiplicative group.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every native open finite-index subgroup of `Kˣ` is the norm subgroup of
a finite abelian subextension of the fixed separable closure. -/
theorem finiteAbelianNormSubgroupMap_surjective :
    Function.Surjective (finiteAbelianNormSubgroupMap K) := by
  classical
  by_cases hcharZero : CharZero K
  · let : CharZero K := hcharZero
    exact finiteAbelianNormSubgroupMap_surjective_of_charZero K
  · obtain ⟨p, hp, hKp⟩ := (CharP.exists' K).resolve_left hcharZero
    let : Fact p.Prime := hp
    let : CharP K p := hKp
    exact finiteAbelianNormSubgroupMap_surjective_of_charP K p

/-- **Finite local existence theorem.** Finite abelian subextensions,
ordered by field inclusion, correspond to native open finite-index subgroups
of `Kˣ` with the opposite inclusion order. -/
noncomputable def finiteAbelianNormSubgroupOrderIso :
    FiniteAbelianSubextension (intrinsicAbstractBase K) ≃o
      (OpenFiniteIndexSubgroup K)ᵒᵈ where
  toEquiv := Equiv.ofBijective (finiteAbelianNormSubgroupMap K)
    ⟨finiteAbelianNormSubgroupMap_injective K,
      finiteAbelianNormSubgroupMap_surjective K⟩
  map_rel_iff' := by
    intro L₁ L₂
    change finiteAbelianNormSubgroup K L₂ ≤
        finiteAbelianNormSubgroup K L₁ ↔ L₁ ≤ L₂
    exact (finiteAbelianSubextension_le_iff_normSubgroup_le K L₁ L₂).symm

/-- Underlying equivalence of the finite local existence order isomorphism. -/
noncomputable def finiteAbelianNormSubgroupEquiv :
    FiniteAbelianSubextension (intrinsicAbstractBase K) ≃
      OpenFiniteIndexSubgroup K :=
  (finiteAbelianNormSubgroupOrderIso K).toEquiv

/-- States the theorem `finiteAbelianNormSubgroupOrderIso_apply`. -/
@[simp]
theorem finiteAbelianNormSubgroupOrderIso_apply
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    finiteAbelianNormSubgroupOrderIso K L =
      finiteAbelianNormSubgroupMap K L :=
  rfl

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.EqualCharacteristicDominatingExtension
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Equal-characteristic dominating extensions

Every finite abelian extension of a positive-characteristic local field
embeds into the fixed field represented by a finite abelian compositum of an
unramified factor and a transported Lubin--Tate factor.  This is the
source-producing field extension used for descent of filtered reciprocity.
-/

noncomputable section

open scoped ValuativeRel

namespace LocalClassFieldTheory

open ClassFormation CyclicCohomology
open KummerTheory
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

/-- Source-producing form retaining the uniformizer, the unramified degree,
the Lubin--Tate level, and the named standard compositum. -/
theorem exists_equalCharacteristicFiniteAbelianDominatingStandardCompositum
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (ϖ : Kˣ) (d n : ℕ)
        (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
        (hd : 0 < d) (_hn : 0 < n),
      Nonempty
        (L →ₐ[K]
          abstractFixedField K (SeparableClosure K)
            (equalCharacteristicStandardFiniteAbelianCompositum
              K p ϖ hϖ d n hd).field) := by
  let ϖ := inverseIntegerRingUniformizerFieldUnit K
  have hϖ : valuationMap K (Additive.ofMul ϖ) = 1 := by
    rw [valuationMap_apply]
    exact v_inverseIntegerRingUniformizerFieldUnit K
  obtain ⟨d, n, hd, hn, hstandard⟩ :=
    exists_uniformizerPrincipalSubgroup_le_normSubgroup K L ϖ
  let P :=
    equalCharacteristicStandardFiniteAbelianCompositum
      K p ϖ hϖ d n hd
  have hP :
      finiteAbelianNormSubgroup K P ≤ localNormSubgroup K L := by
    simpa [P] using
      (equalCharacteristicStandardFiniteAbelianCompositum_nativeNormSubgroup_le
        K p (localNormSubgroup K L) ϖ d n hϖ hd hn hstandard)
  refine ⟨ϖ, d, n, hϖ, hd, hn, ?_⟩
  let E := abstractFixedField K (SeparableClosure K) P.field
  let : Finite
      ((baseField (intrinsicAbsoluteGalois K)).toSubgroup ⧸
        extensionSubgroup
          (baseField (intrinsicAbsoluteGalois K)) P.field
          (le_baseField P.field)) :=
    finiteAbelianSubextension_finite_over_absoluteBase K P
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) P.field inferInstance
  let : IsAbelianGalois K E :=
    finiteAbelianSubextension_fixedField_isAbelianGalois K P
  apply nonempty_algHom_of_normSubgroup_le K L E
  simpa [E, P, finiteAbelianNormSubgroup] using hP

/-- A finite abelian extension of an equal-characteristic local field embeds
into a finite abelian fixed field whose norm subgroup is obtained from the
standard unramified/Lubin--Tate construction. -/
theorem exists_equalCharacteristicFiniteAbelianDominatingFixedField
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ P : FiniteAbelianSubextension (intrinsicAbstractBase K),
      Nonempty
        (L →ₐ[K]
          abstractFixedField K (SeparableClosure K) P.field) := by
  obtain ⟨ϖ, d, n, hϖ, hd, _hn, hEmbed⟩ :=
    exists_equalCharacteristicFiniteAbelianDominatingStandardCompositum
      K L p
  exact
    ⟨equalCharacteristicStandardFiniteAbelianCompositum
        K p ϖ hϖ d n hd,
      hEmbed⟩

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.StandardFixedFieldComparison
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Filtered reciprocity on the named standard Lubin--Tate fixed field

The canonical standard Lubin--Tate level is retained by local existence as
a finite abelian subextension of the fixed separable closure.  Its canonical
algebra equivalence with the represented fixed field transports both the
Artin principal-unit filtration and the local upper filtration.
-/

noncomputable section

open scoped ValuativeRel

namespace LocalClassFieldTheory

open RamificationTheory.LocalField

open LocalClassFieldTheory
open LocalFieldTheory
open LubinTate

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Mapping the Artin principal-unit step group through a base-linear
equivalence gives the corresponding group on the equivalent extension. -/
theorem artinPrincipalUnitStepGroup_map_standardFixedFieldEquiv
    (L M : Type) [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsAbelianGalois K L] [IsAbelianGalois K M]
    (e : L ≃ₐ[K] M) (t : ℝ) :
    Subgroup.map (AlgEquiv.autCongr e).toMonoidHom
        (artinPrincipalUnitStepGroup K L t) =
      artinPrincipalUnitStepGroup K M t := by
  unfold artinPrincipalUnitStepGroup RamificationTheory.natCeilStepFiltration
    artinPrincipalUnitGroup
  rw [Subgroup.map_map]
  rw [abelianLocalArtinMonoidHom_autCongr K L M e]

/-- Real filtered local reciprocity for the named fixed field represented
by canonical standard Lubin--Tate level `m`. -/
theorem standardLubinTateFiniteAbelianSubextension_filteredLocalReciprocity
    (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    let T := standardLubinTateFiniteAbelianSubextension K m
    let M :=
      abstractFixedField K (SeparableClosure K) T.field
    letI : FiniteDimensional K M :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) T.field
          (finiteAbelianSubextension_finite_over_absoluteBase K T)
    letI : IsAbelianGalois K M :=
      finiteAbelianSubextension_fixedField_isAbelianGalois K T
    artinPrincipalUnitStepGroup K M t =
      localUpperRamificationGroup K M t := by
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let E := standardLubinTateLevelField hπ m
  let : FiniteDimensional K E :=
    standardLubinTateLevelField_finiteDimensional hπ m
  let : IsAbelianGalois K E :=
    standardLubinTateLevelField_isAbelianGalois
      (standardLocalField K) hπ m
  let T := standardLubinTateFiniteAbelianSubextension K m
  let M :=
    abstractFixedField K (SeparableClosure K) T.field
  let : FiniteDimensional K M :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) T.field
        (finiteAbelianSubextension_finite_over_absoluteBase K T)
  let : IsAbelianGalois K M :=
    finiteAbelianSubextension_fixedField_isAbelianGalois K T
  let e : E ≃ₐ[K] M :=
    standardLubinTateFiniteAbelianSubextensionFixedFieldEquiv K m
  let q : Gal(E / K) ≃* Gal(M / K) :=
    AlgEquiv.autCongr e
  have hArtin :
      Subgroup.map q.toMonoidHom
          (artinPrincipalUnitStepGroup K E t) =
        artinPrincipalUnitStepGroup K M t :=
    artinPrincipalUnitStepGroup_map_standardFixedFieldEquiv
      K E M e t
  have hUpper :
      Subgroup.map q.toMonoidHom
          (localUpperRamificationGroup K E t) =
        localUpperRamificationGroup K M t :=
    localUpperRamificationGroup_map_autCongr K E M e t
  have hStandard :
      artinPrincipalUnitStepGroup K E t =
        localUpperRamificationGroup K E t :=
    standardLubinTateCanonicalArtinPrincipalUnitStepGroup_eq_localUpperRamificationGroup
      K m t ht
  calc
    artinPrincipalUnitStepGroup K M t =
        Subgroup.map q.toMonoidHom
          (artinPrincipalUnitStepGroup K E t) :=
      hArtin.symm
    _ =
        Subgroup.map q.toMonoidHom
          (localUpperRamificationGroup K E t) := by
      rw [hStandard]
    _ = localUpperRamificationGroup K M t := hUpper

end LocalClassFieldTheory

end

end
