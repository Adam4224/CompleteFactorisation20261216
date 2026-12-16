-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.FieldTheory.Galois.Basic
public import DZ436.P0182
public import DZ436.P0058
public import DZ436.P0118
public import DZ436.P0064
public import DZ436.P0074
public import DZ436.P0065
public import DZ436.P0197
public import DZ436.P0113
public import DZ436.P0121
public import DZ436.P0098
public import DZ436.P0106
public import DZ436.P0135
public import DZ436.P0076
public import DZ436.P0194
public import DZ436.P0059
public import DZ436.P0068
public import DZ436.P0004
public import DZ436.P0038
public import DZ436.P0072
public import DZ436.P0011
public import DZ436.P0052
public import DZ436.P0115
public import DZ436.P0184
public import DZ436.P0067
public import DZ436.P0089
public import DZ436.P0055
public import DZ436.P0086
public import DZ436.P0078
public import DZ436.P0043
public import DZ436.P0075
public import DZ436.P0081
public import DZ436.P0084
public import DZ436.P0085
public import DZ436.P0092
public import DZ436.P0026
public import DZ436.P0100
public import DZ436.P0095
public import DZ436.P0071
public import DZ436.P0069
public import DZ436.P0032
public import DZ436.P0141
public import DZ436.P0079
public import DZ436.P0031
public import DZ436.P0104
public import DZ436.P0029
public import DZ436.P0103
public import DZ436.P0126
public import DZ436.P0030
public import DZ436.P0034
public import DZ436.P0036
public import DZ436.P0033
public import DZ436.P0183
public import DZ436.P0189
public import DZ436.P0185
public import DZ436.P0179
public import DZ436.P0151
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0132
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import DZ436.P0188

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.IntrinsicFrobeniusArtinComparison
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Intrinsic Frobenius Artin comparison

This module identifies the canonical local Artin homomorphism of an actual
finite fixed-field extension with its ambient fixed-field norm-residue symbol.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

section IntrinsicFixedFieldArtinComparison

variable
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]

local instance intrinsicFixedFieldArtin_absoluteFinite :
    Finite
      ((baseField
        Gal(SeparableClosure K / K)).toSubgroup ⧸
        extensionSubgroup
          (baseField Gal(SeparableClosure K / K))
          H.field (le_baseField H.field)) :=
  H.finite

/-- The canonical local Artin homomorphism of the actual finite fixed-field
extension agrees with the ambient fixed-field norm-residue symbol.  The proof
uses the given valuation-preserving equivalence of separable closures to
construct actual norm-class representatives. -/
theorem
    intrinsicFixedFieldLocalArtinMonoidHom_eq_abstractFixedFieldNormResidueSymbol
    (e : intrinsicFixedFieldSeparableClosureEquiv K H) :
    intrinsicFixedFieldLocalArtinMonoidHom K H J hJH =
      abstractFixedFieldNormResidueSymbol
        K (SeparableClosure K)
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K)
        H.field J hJH := by
  apply AddMonoidHom.ext
  intro a
  let aF :
      (abstractFixedField K (SeparableClosure K) H.field)ˣ :=
    Additive.toMul a
  obtain ⟨x, hnormClass, hprime⟩ :=
    exists_intrinsicFixedFieldNormClassRepresentative
      K H J hJH e aF
  have hambientSame :
      abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H.field J hJH (Additive.ofMul aF) =
        abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H.field J hJH (Additive.ofMul x) :=
    abstractFixedFieldNormResidueSymbol_eq_of_normClass_eq
      K (SeparableClosure K)
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      H.field J hJH aF x hnormClass
  change
    intrinsicFixedFieldLocalArtinMonoidHom
      K H J hJH (Additive.ofMul aF) =
      abstractFixedFieldNormResidueSymbol
        K (SeparableClosure K)
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K)
        H.field J hJH (Additive.ofMul aF)
  calc
    intrinsicFixedFieldLocalArtinMonoidHom
        K H J hJH (Additive.ofMul aF) =
        abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H.field J hJH (Additive.ofMul x) :=
      hprime.symm
    _ = abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H.field J hJH (Additive.ofMul aF) :=
      hambientSame.symm

end IntrinsicFixedFieldArtinComparison

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Core
section






































































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



































































set_option autoImplicit false

/-!
# Finite local reciprocity core

Lower acyclic aggregate for the finite reciprocity implementation.  Filtered
specializations import this module without depending on the public aggregate
that later re-exports them.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.All
section



















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
















set_option autoImplicit false

/-!
# Intrinsic fixed-field reciprocity

Aggregate for the comparison of intrinsic Frobenius and norm-residue maps in
fixed fields, including their ambient-prime and base-change transports.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Filtered.Unramified
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Artin filtrations of unramified local extensions

The Artin map kills valuation-ring units in an unramified finite extension,
so every positive principal-unit image is trivial.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalClassFieldTheory
open LocalFieldTheory
open RamificationTheory.LocalField
open RamificationTheory.HilbertRamification
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open scoped ValuativeRel

/-! ## The Artin principal-unit filtration -/

/-- Every valuation-ring unit has trivial actual abelian Artin symbol in an
unramified finite extension. -/
theorem
    abelianLocalArtinMonoidHom_integerUnits_eq_one_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (u : 𝒪[K]ˣ) :
    abelianLocalArtinMonoidHom K L
        (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits
          K u) = 1 := by
  unfold abelianLocalArtinMonoidHom
  rw [MonoidHom.comp_apply,
    localArtinMonoidHom_eq_frobenius_zpow K L,
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
    LocalFieldTheory.IsNonarchimedeanLocalField.v_integerUnitsToFieldUnits,
    zpow_zero, map_one]

/-- Every integral Artin principal-unit group of an unramified finite
abelian extension is trivial. -/
theorem artinPrincipalUnitGroup_eq_bot_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (n : ℕ) :
    artinPrincipalUnitGroup K L n = ⊥ := by
  apply le_antisymm
  · intro σ hσ
    rcases hσ with ⟨x, hx, rfl⟩
    rcases hx with ⟨u, hu, rfl⟩
    rw [
      abelianLocalArtinMonoidHom_integerUnits_eq_one_of_unramifiedValuation
        K L u]
    exact Subgroup.one_mem ⊥
  · exact bot_le

/-- The real ceiling-step Artin filtration is therefore trivial at every
index on an unramified finite abelian extension. -/
theorem artinPrincipalUnitStepGroup_eq_bot_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (t : ℝ) :
    artinPrincipalUnitStepGroup K L t = ⊥ := by
  exact
    artinPrincipalUnitGroup_eq_bot_of_unramifiedValuation
      K L ⌈t⌉₊

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Filtered.AbstractUnramified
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
# Abstract unramified fixed fields and ramification groups

This file transfers unramifiedness from the residue-degree datum on the
absolute Galois group to the concrete valuation on the corresponding finite
fixed field.  It is the bridge from the canonical abstract unramified
extensions used in finite local reciprocity to the upper ramification groups
used in the Hasse--Arf development.
-/

noncomputable section

namespace LocalClassFieldTheory

open RamificationTheory.LocalField
open LubinTate

open ClassFormation
open CyclicCohomology
open LocalClassFieldTheory
open LocalFieldTheory
open RamificationTheory
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open scoped NNReal ValuativeRel

private theorem residueFieldModule_eq_algebraModule
    (R S : Type) [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] :
    (IsLocalRing.ResidueField.instModule :
      Module (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)) =
      (Algebra.toModule :
        Module (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)) := by
  apply Module.ext'
  intro x y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
  simp [Algebra.smul_def]

private theorem residueFieldAlgebra_eq_of_isIntegral
    (R S : Type) [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)]
    [Algebra.IsIntegral R (IsLocalRing.ResidueField S)] :
    (IsLocalRing.ResidueField.instAlgebra :
      Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)) =
      (IsLocalRing.ResidueField.algebraOfIsIntegral :
        Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)) := by
  apply Algebra.algebra_ext
  intro x
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  rfl

private theorem ramificationIdx_mul_residue_finrank_eq_finrank_compatible
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] *
        @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K]) (S := 𝒪[L])) =
      Module.finrank K L := by
  have hdegree :=
    maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank_of_isIntegralClosure
      K L
  have hp : (𝓂[K] : Ideal 𝒪[K]) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (IsLocalRing.maximalIdeal.isMaximal 𝒪[K])
      (IsDiscreteValuationRing.not_isField 𝒪[K])
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp]
  rw [residueFieldModule_eq_algebraModule 𝒪[K] 𝒪[L]] at hdegree
  rw [residueFieldAlgebra_eq_of_isIntegral 𝒪[K] 𝒪[L]] at hdegree
  have hmodule :
      (IsLocalRing.ResidueField.instModule : Module 𝓀[K] 𝓀[L]) =
        (IsLocalRing.ResidueField.algebraOfIsIntegral :
          Algebra 𝓀[K] 𝓀[L]).toModule := by
    calc
      (IsLocalRing.ResidueField.instModule : Module 𝓀[K] 𝓀[L]) =
          (IsLocalRing.ResidueField.instAlgebra :
            Algebra 𝓀[K] 𝓀[L]).toModule :=
        residueFieldModule_eq_algebraModule 𝒪[K] 𝒪[L]
      _ = _ := congrArg
        (fun alg : Algebra 𝓀[K] 𝓀[L] =>
          @Algebra.toModule 𝓀[K] 𝓀[L] _ _ alg)
        (residueFieldAlgebra_eq_of_isIntegral 𝒪[K] 𝒪[L])
  rw [← hmodule] at hdegree
  exact hdegree

universe u

private theorem baseFixingExtensionSubgroup_index_eq_finrank
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E] :
    (extensionSubgroup
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
      (closedFixingSubgroup K Ω E)
      (fixingSubgroupLeBase K Ω E)).index =
        Module.finrank K E := by
  let : Finite
      ((closedFixingSubgroup K Ω
          (⊥ : IntermediateField K Ω)).toSubgroup ⧸
        extensionSubgroup
          (closedFixingSubgroup K Ω
            (⊥ : IntermediateField K Ω))
          (closedFixingSubgroup K Ω E)
          (fixingSubgroupLeBase K Ω E)) :=
    Finite.of_equiv (Gal(E / K))
      (baseFixingExtensionQuotientEquivGaloisGroup K Ω E).symm.toEquiv
  calc
    _ = Nat.card
        ((closedFixingSubgroup K Ω
            (⊥ : IntermediateField K Ω)).toSubgroup ⧸
          extensionSubgroup
            (closedFixingSubgroup K Ω
              (⊥ : IntermediateField K Ω))
            (closedFixingSubgroup K Ω E)
            (fixingSubgroupLeBase K Ω E)) :=
      Subgroup.index_eq_card _
    _ = Nat.card (Gal(E / K)) :=
      Nat.card_congr
        (baseFixingExtensionQuotientEquivGaloisGroup K Ω E).toEquiv
    _ = Module.finrank K E :=
      IsGalois.card_aut_eq_finrank K E

/-- For a field finite over the distinguished abstract base, the absolute
residue degree agrees with its relative residue degree over that base. -/
theorem finiteAbstractField_residueDegree_eq_relativeResidueDegree
    {G : Type u} [Group G] [TopologicalSpace G]
    (D : DegreeData G) (H : FiniteAbstractField G) :
    (H.residueDegree D : ℕ) =
      (H.toFiniteAbstractExtension.residueDegree D : ℕ) := by
  apply Nat.cast_injective (R := Cardinal)
  calc
    ((H.residueDegree D : ℕ) : Cardinal) =
        D.residueDegreeCardinal H.field := by
      exact
        (DegreeData.FiniteResidueAbstractField.residueDegreeCardinal_eq_coe
          (H.toFiniteResidueAbstractField D)).symm
    _ =
        (H.toFiniteAbstractExtension.toAbstractExtension
          |>.relativeResidueDegreeCardinal D) := by
      have h :=
        H.toFiniteAbstractExtension.toAbstractExtension
          |>.relativeResidueDegreeCardinal_mul_residueDegreeCardinal D
      have hbase :
          D.residueDegreeCardinal
              H.toFiniteAbstractExtension.toAbstractExtension.base = 1 := by
        change D.residueDegreeCardinal (baseField G) = 1
        exact D.residueDegreeCardinal_baseField
      rw [hbase, mul_one] at h
      exact h.symm
    _ =
        ((H.toFiniteAbstractExtension.residueDegree D : ℕ) : Cardinal) :=
      H.toFiniteAbstractExtension.relativeResidueDegreeCardinal_eq_coe D

/-- The degree of a normal finite abstract field is the ordinary degree of
its concrete fixed field in the chosen separable closure. -/
theorem finiteAbstractField_degree_eq_abstractFixedField_finrank
    (K : Type) [Field K]
    (H : FiniteAbstractField
      (Gal(SeparableClosure K / K)))
    (hnormal :
      (extensionSubgroup
        (baseField (Gal(SeparableClosure K / K))) H.field
        (le_baseField H.field)).Normal) :
    let E :=
      abstractFixedField K (SeparableClosure K) H.field
    letI : FiniteDimensional K E :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : IsGalois K E :=
      abstractFixedField_isGalois_of_base_normal K H.field hnormal
    (H.toFiniteAbstractExtension.degree : ℕ) =
      Module.finrank K E := by
  let E :=
    abstractFixedField K (SeparableClosure K) H.field
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : IsGalois K E :=
    abstractFixedField_isGalois_of_base_normal K H.field hnormal
  calc
    (H.toFiniteAbstractExtension.degree : ℕ) =
        (extensionSubgroup
          (baseField (Gal(SeparableClosure K / K))) H.field
          (le_baseField H.field)).index :=
      H.toFiniteAbstractExtension.extensionSubgroup_index_eq_degree.symm
    _ = H.field.toSubgroup.index := by
      symm
      rw [← Subgroup.relIndex_top_right]
      rfl
    _ = E.fixingSubgroup.index := by
      exact congrArg Subgroup.index
        (InfiniteGalois.fixingSubgroup_fixedField H.field).symm
    _ = Module.finrank K E :=
      (IntermediateField.finrank_eq_fixingSubgroup_index (SeparableClosure K) E).symm

/-- Abstract unramifiedness of a normal finite fixed field gives actual
unramifiedness for its canonical spectral valuation. -/
theorem abstractFixedField_isUnramifiedValuedExtension
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      (Gal(SeparableClosure K / K)))
    (hnormal :
      (extensionSubgroup
        (baseField (Gal(SeparableClosure K / K))) H.field
        (le_baseField H.field)).Normal)
    (hunramified :
      H.toFiniteAbstractExtension.IsUnramified
        (localResidueDatum K)) :
    let E :=
      abstractFixedField K (SeparableClosure K) H.field
    letI : FiniteDimensional K E :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : IsGalois K E :=
      abstractFixedField_isGalois_of_base_normal K H.field hnormal
    letI : NontriviallyNormedField K :=
      localFieldNontriviallyNormedField K
    letI : IsUltrametricDist K :=
      localFieldIsUltrametricDist K
    letI : CompleteSpace K := inferInstance
    letI : NontriviallyNormedField E :=
      finiteExtensionSpectralNormedField K E
    letI : ValuativeRel E :=
      finiteExtensionSpectralValuativeRel K E
    letI : IsNonarchimedeanLocalField E :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K E
    letI : Valuation.HasExtension
        (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
      finiteExtensionSpectralValuation_hasExtension K E
    letI : IsIntegralClosure 𝒪[E] 𝒪[K] E :=
      localCompleteDVF_integerRing_isIntegralClosure K E
    letI : Module.Finite 𝒪[K] 𝒪[E] :=
      localCompleteDVF_integerRing_moduleFinite K E
    LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      K E := by
  let E :=
    abstractFixedField K (SeparableClosure K) H.field
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : IsGalois K E :=
    abstractFixedField_isGalois_of_base_normal K H.field hnormal

  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K :=
    localFieldIsUltrametricDist K
  let : CompleteSpace K := inferInstance
  let : NontriviallyNormedField E :=
    finiteExtensionSpectralNormedField K E
  let : ValuativeRel E :=
    finiteExtensionSpectralValuativeRel K E
  let : IsNonarchimedeanLocalField E :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let : Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  let : IsIntegralClosure 𝒪[E] 𝒪[K] E :=
    localCompleteDVF_integerRing_isIntegralClosure K E
  let : Module.Finite 𝒪[K] 𝒪[E] :=
    localCompleteDVF_integerRing_moduleFinite K E

  let f : ℕ :=
    @Module.finrank 𝓀[K] 𝓀[E] _ _
      (IsLocalRing.ResidueField.instModule
        (R := 𝒪[K]) (S := 𝒪[E]))
  have hresidueDegree :
      f = Module.finrank K E := by
    calc
      f =
          (H.residueDegree (localResidueDatum K) : ℕ) :=
        (localResidueDatum_residueDegree_eq_residueFinrank K H).symm
      _ =
          (H.toFiniteAbstractExtension.residueDegree
            (localResidueDatum K) : ℕ) :=
        finiteAbstractField_residueDegree_eq_relativeResidueDegree
          (localResidueDatum K) H
      _ = (H.toFiniteAbstractExtension.degree : ℕ) :=
        H.toFiniteAbstractExtension.residueDegree_eq_degree_of_isUnramified
          (localResidueDatum K) hunramified
      _ = Module.finrank K E :=
        finiteAbstractField_degree_eq_abstractFixedField_finrank
          K H hnormal

  have hdegree' :
      (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[K] *
          f =
        Module.finrank K E :=
    ramificationIdx_mul_residue_finrank_eq_finrank_compatible K E
  have hpos : 0 < f := by
    rw [hresidueDegree]
    exact Module.finrank_pos
  apply
    LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension.mk
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[K] *
        f =
      Module.finrank K E := hdegree'
    _ = f := hresidueDegree.symm
    _ = 1 * f := (one_mul _).symm

/-- Every nonnegative upper ramification group of an abstractly unramified
normal finite fixed field is trivial. -/
theorem localUpperRamificationGroup_abstractFixedField_eq_bot
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      (Gal(SeparableClosure K / K)))
    (hnormal :
      (extensionSubgroup
        (baseField (Gal(SeparableClosure K / K))) H.field
        (le_baseField H.field)).Normal)
    (hunramified :
      H.toFiniteAbstractExtension.IsUnramified
        (localResidueDatum K))
    (t : ℝ) (ht : 0 ≤ t) :
    let E :=
      abstractFixedField K (SeparableClosure K) H.field
    letI : FiniteDimensional K E :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : IsGalois K E :=
      abstractFixedField_isGalois_of_base_normal K H.field hnormal
    localUpperRamificationGroup K E t = ⊥ := by
  let E :=
    abstractFixedField K (SeparableClosure K) H.field
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : IsGalois K E :=
    abstractFixedField_isGalois_of_base_normal K H.field hnormal

  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K :=
    localFieldIsUltrametricDist K
  let : CompleteSpace K := inferInstance
  let : NontriviallyNormedField E :=
    finiteExtensionSpectralNormedField K E
  let : ValuativeRel E :=
    finiteExtensionSpectralValuativeRel K E
  let : IsNonarchimedeanLocalField E :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let : Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  let : IsIntegralClosure 𝒪[E] 𝒪[K] E :=
    localCompleteDVF_integerRing_isIntegralClosure K E
  let : Module.Finite 𝒪[K] 𝒪[E] :=
    localCompleteDVF_integerRing_moduleFinite K E
  let :
      LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        K E :=
    abstractFixedField_isUnramifiedValuedExtension
      K H hnormal hunramified
  exact
    localUpperRamificationGroup_eq_bot_of_unramifiedValuation
      K E t ht

/-! ## The canonical degree-`d` unramified factor -/

/-- The fixed-field endpoint of the canonical degree-`d` unramified
subextension, bundled as an abstract field finite over the distinguished
base. -/
noncomputable def localFiniteUnramifiedAbstractField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    FiniteAbstractField (intrinsicAbsoluteGalois K) := by
  let U := localFiniteUnramifiedAbelianSubextension K d hd
  exact ⟨U.field,
    finiteAbelianSubextension_finite_over_absoluteBase K U⟩

/-- The preceding absolute finite-field package has the subgroup underlying
the canonical finite unramified abelian subextension. -/
@[simp]
theorem localFiniteUnramifiedAbstractField_field
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    (localFiniteUnramifiedAbstractField K d hd).field =
      (localFiniteUnramifiedAbelianSubextension K d hd).field := by
  rfl

/-- The canonical degree-`d` unramified abstract field is normal over the
distinguished base. -/
theorem localFiniteUnramifiedAbstractField_normal
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    (extensionSubgroup
      (baseField (intrinsicAbsoluteGalois K))
      (localFiniteUnramifiedAbstractField K d hd).field
    (le_baseField
        (localFiniteUnramifiedAbstractField K d hd).field)).Normal := by
  let U := localFiniteUnramifiedAbelianSubextension K d hd
  change
    (extensionSubgroup
      (baseField (intrinsicAbsoluteGalois K)) U.field
      (le_baseField U.field)).Normal
  exact finiteAbelianSubextension_normal_over_absoluteBase K U

/-- The canonical degree-`d` abstract field is unramified for the local
residue degree datum. -/
theorem localFiniteUnramifiedAbstractField_isUnramified
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    (localFiniteUnramifiedAbstractField K d hd).toFiniteAbstractExtension.IsUnramified
      (localResidueDatum K) := by
  let D := localResidueDatum K
  let Bfinite : FiniteAbstractField (intrinsicAbsoluteGalois K) :=
    intrinsicFiniteAbstractBase K
  let Bresidue := Bfinite.toFiniteResidueAbstractField D
  have h :=
    DegreeData.unramifiedExtensionOfDegree_isUnramified
      D Bresidue d hd
  have hbase :
      intrinsicAbstractBase K =
        baseField (intrinsicAbsoluteGalois K) :=
    closedFixingSubgroup_bot_eq_baseField K (SeparableClosure K)
  change
    (baseField (intrinsicAbsoluteGalois K)).toSubgroup ⊓
        D.degree.toMonoidHom.ker ≤
      (localFiniteUnramifiedAbelianSubextension K d hd).field.toSubgroup
  intro g hg
  have hgBase : g ∈ Bresidue.field := by
    change g ∈ intrinsicAbstractBase K
    rw [hbase]
    exact hg.1
  have hgField :=
    h ⟨hgBase, hg.2⟩
  simpa [D, Bfinite, Bresidue,
    localFiniteUnramifiedAbelianSubextension,
    DegreeData.finiteUnramifiedAbelianExtension,
    DegreeData.finiteUnramifiedExtension] using hgField

/-- Every nonnegative upper ramification group of the canonical degree-`d`
unramified abelian fixed field is trivial. -/
theorem localUpperRamificationGroup_finiteUnramifiedAbelianExtension_eq_bot
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) :
    let H := localFiniteUnramifiedAbstractField K d hd
    let E :=
      abstractFixedField K (SeparableClosure K) H.field
    letI : FiniteDimensional K E :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : IsGalois K E :=
      abstractFixedField_isGalois_of_base_normal K H.field
        (localFiniteUnramifiedAbstractField_normal K d hd)
    localUpperRamificationGroup K E t = ⊥ := by
  exact
    localUpperRamificationGroup_abstractFixedField_eq_bot
      K (localFiniteUnramifiedAbstractField K d hd)
        (localFiniteUnramifiedAbstractField_normal K d hd)
        (localFiniteUnramifiedAbstractField_isUnramified K d hd)
        t ht

/-- The real Artin principal-unit step filtration of the canonical
degree-`d` unramified abelian fixed field is trivial at every index. -/
theorem
    artinPrincipalUnitStepGroup_finiteUnramifiedAbelianExtension_eq_bot
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) (t : ℝ) :
    let H := localFiniteUnramifiedAbstractField K d hd
    let E :=
      abstractFixedField K (SeparableClosure K) H.field
    letI : FiniteDimensional K E :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : IsAbelianGalois K E := by
      change IsAbelianGalois K
        (abstractFixedField K (SeparableClosure K)
          (localFiniteUnramifiedAbelianSubextension K d hd).field)
      exact finiteAbelianSubextension_fixedField_isAbelianGalois K
        (localFiniteUnramifiedAbelianSubextension K d hd)
    artinPrincipalUnitStepGroup K E t = ⊥ := by
  let H := localFiniteUnramifiedAbstractField K d hd
  let E :=
    abstractFixedField K (SeparableClosure K) H.field
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : IsAbelianGalois K E := by
    change IsAbelianGalois K
      (abstractFixedField K (SeparableClosure K)
        (localFiniteUnramifiedAbelianSubextension K d hd).field)
    exact finiteAbelianSubextension_fixedField_isAbelianGalois K
      (localFiniteUnramifiedAbelianSubextension K d hd)

  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K :=
    localFieldIsUltrametricDist K
  let : CompleteSpace K := inferInstance
  let : NontriviallyNormedField E :=
    finiteExtensionSpectralNormedField K E
  let : ValuativeRel E :=
    finiteExtensionSpectralValuativeRel K E
  let : IsNonarchimedeanLocalField E :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let : Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  let :
      LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        K E :=
    abstractFixedField_isUnramifiedValuedExtension
      K H
        (localFiniteUnramifiedAbstractField_normal K d hd)
        (localFiniteUnramifiedAbstractField_isUnramified K d hd)
  exact
    artinPrincipalUnitStepGroup_eq_bot_of_unramifiedValuation
      K E t

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Filtered.InertiaUnramifiedExtension
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
/-!
# Finite local extensions fixed by inertia are unramified

A finite Galois intermediate field of a local separable closure whose fixing
subgroup contains the kernel of the residue-degree map is unramified for its
canonical spectral valuation.  The proof constructs its finite abstract field,
uses the existing abstract-to-valued unramifiedness theorem, and transports the
result along the infinite Galois correspondence.
-/

open scoped ValuativeRel

noncomputable section

namespace ClassFieldTower.Martinet.Shafarevich

open LocalClassFieldTheory LocalFieldTheory RamificationTheory ClassFormation
open CyclicCohomology
open LocalFieldTheory.IsNonarchimedeanLocalField

/- The private predicate isolates the canonical spectral instance setup for
equality transport.  The public theorem below exposes the same instances
directly, so consumers need not use this implementation predicate. -/
 def SpectrallyUnramifiedLocalIntermediateField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] : Prop := by
  letI : NontriviallyNormedField E :=
    finiteExtensionSpectralNormedField K E
  letI : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
  letI : IsNonarchimedeanLocalField E :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K E
  letI : Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  letI : Module.Finite 𝒪[K] 𝒪[E] :=
    localCompleteDVF_integerRing_moduleFinite K E
  exact IsUnramifiedValuedExtension K E

private theorem spectrallyUnramifiedLocalIntermediateField_congr
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (E F : IntermediateField K (SeparableClosure K))
    [hEfin : FiniteDimensional K E] [hFfin : FiniteDimensional K F]
    (h : E = F) :
    SpectrallyUnramifiedLocalIntermediateField K E ↔
      SpectrallyUnramifiedLocalIntermediateField K F := by
  subst F
  rfl

/-- A finite Galois local intermediate field fixed by inertia is unramified
for its canonical spectral valuation. -/
theorem localIntermediateField_isUnramified_of_inertia_le
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsGalois K E]
    (hE : MonoidHom.ker (localResidueDegree K).toMonoidHom ≤ E.fixingSubgroup) :
    letI : NontriviallyNormedField E :=
      finiteExtensionSpectralNormedField K E
    letI : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
    letI : IsNonarchimedeanLocalField E :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K E
    letI : Valuation.HasExtension
        (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
      finiteExtensionSpectralValuation_hasExtension K E
    letI : Module.Finite 𝒪[K] 𝒪[E] :=
      localCompleteDVF_integerRing_moduleFinite K E
    IsUnramifiedValuedExtension K E := by
  let H : FiniteAbstractField (Gal(SeparableClosure K / K)) :=
    { field := closedFixingSubgroup K (SeparableClosure K) E
      finite := by
        apply Nat.finite_of_card_ne_zero
        change (extensionSubgroup
          (baseField (Gal(SeparableClosure K / K)))
          (closedFixingSubgroup K (SeparableClosure K) E)
          (le_baseField _)).index ≠ 0
        have hindex : (extensionSubgroup
            (baseField (Gal(SeparableClosure K / K)))
            (closedFixingSubgroup K (SeparableClosure K) E)
            (le_baseField _)).index = E.fixingSubgroup.index := by
          symm
          rw [← Subgroup.relIndex_top_right]
          rfl
        rw [hindex, ← IntermediateField.finrank_eq_fixingSubgroup_index
          (SeparableClosure K) E]
        exact (Module.finrank_pos (R := K) (M := E)).ne' }
  have hnormal :
      (extensionSubgroup
        (baseField (Gal(SeparableClosure K / K))) H.field
        (le_baseField H.field)).Normal := by
    change (E.fixingSubgroup.subgroupOf
      (⊤ : Subgroup (Gal(SeparableClosure K / K)))).Normal
    infer_instance
  have hunramified :
      H.toFiniteAbstractExtension.IsUnramified (localResidueDatum K) := by
    change
      (baseField (Gal(SeparableClosure K / K))).toSubgroup ⊓
          (localResidueDegree K).toMonoidHom.ker ≤ E.fixingSubgroup
    exact inf_le_right.trans hE
  have h := abstractFixedField_isUnramifiedValuedExtension K H hnormal hunramified
  have hfixed : abstractFixedField K (SeparableClosure K) H.field = E :=
    InfiniteGalois.fixedField_fixingSubgroup E
  exact
    (spectrallyUnramifiedLocalIntermediateField_congr K
      (abstractFixedField K (SeparableClosure K) H.field) E
      (hEfin := abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite) hfixed).mp h

end ClassFieldTower.Martinet.Shafarevich

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.MaximalKummerNorm
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Norm group of the maximal Kummer extension

When the base field contains the `n`-th roots of unity, Kummer duality and
finite local reciprocity identify the norm subgroup of the maximal
exponent-`n` Kummer extension with the subgroup of `n`-th powers.
-/

noncomputable section

namespace LocalClassFieldTheory

open CyclicCohomology KummerTheory ClassFormation
open LocalFieldTheory.DiscreteValuationField LocalFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {Omega : Type} [Field Omega] [Algebra K Omega] [IsSepClosure K Omega]

/-- The Galois group of the maximal exponent-`n` Kummer extension is
canonically equivalent to the local power-class group. -/
noncomputable def chosenMaximalKummerGaloisEquivPowerQuotient
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Gal(kummerRadicalExtension (K := K) (Omega := Omega) n
        (KummerTheory.maximalKummerSubgroup K n).1/K) ≃*
      Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  let Delta := KummerTheory.maximalKummerSubgroup K n
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta.1
  let R := RestrictedRadicalQuotient n Delta
  let M := nthRootsSubgroup E (n : ℕ)
  letI : Finite R :=
    KummerTheory.finite_maximalRestrictedRadicalQuotient K n hnK
  have hRExponent : ∀ r : R, r ^ (n : ℕ) = 1 :=
    restrictedRadicalQuotient_pow_eq_one n Delta
  let dualR := Classical.choice (finiteNthRootsCharacterDuality
    (G := R) (K := K) (L := E) n hmu hRExponent)
  exact
    (kummerRadicalExtensionRestrictedTransposeMulEquiv
      (K := K) (Omega := Omega) n hnK hmu Delta).trans
      (dualR.trans
        (KummerTheory.maximalRestrictedRadicalQuotientEquiv K n).symm)

/-- Local reciprocity and Kummer duality identify the norm quotient of the
maximal Kummer extension with the local power-class group. -/
noncomputable def maximalKummerNormQuotientEquivPowerQuotient
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    let E := kummerRadicalExtension (K := K) (Omega := Omega) n
      (KummerTheory.maximalKummerSubgroup K n).1
    NormQuotient K E ≃* Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  let Delta := KummerTheory.maximalKummerSubgroup K n
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta.1
  letI : IsGalois K E :=
    kummerRadicalExtension_isGalois (K := K) (Omega := Omega) n Delta.1
  letI : FiniteDimensional K E :=
    KummerTheory.maximalKummerRadicalExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu
  letI : IsMulCommutative Gal(E/K) :=
    kummerRadicalExtension_isMulCommutative
      (K := K) (Omega := Omega) n hmu Delta.1
  letI : CommGroup Gal(E/K) :=
    CommGroup.mk (fun a b => IsMulCommutative.is_comm.comm a b)
  exact
    (abelianizationEquivNormQuotient K E).symm.trans
      (Group.Abelianization.equivOfComm.symm.trans
        (chosenMaximalKummerGaloisEquivPowerQuotient
          (K := K) (Omega := Omega) n hnK hmu))

/-- Every `n`-th power is a norm from the maximal exponent-`n` Kummer
extension. -/
theorem powMonoidHom_range_le_maximalKummerNormSubgroup
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    let E := kummerRadicalExtension (K := K) (Omega := Omega) n
      (KummerTheory.maximalKummerSubgroup K n).1
    (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range ≤ localNormSubgroup K E := by
  let Delta := KummerTheory.maximalKummerSubgroup K n
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta.1
  let : IsGalois K E :=
    kummerRadicalExtension_isGalois (K := K) (Omega := Omega) n Delta.1
  let : FiniteDimensional K E :=
    KummerTheory.maximalKummerRadicalExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu
  let : IsMulCommutative Gal(E/K) :=
    kummerRadicalExtension_isMulCommutative
      (K := K) (Omega := Omega) n hmu Delta.1
  let : CommGroup Gal(E/K) :=
    CommGroup.mk (fun a b => IsMulCommutative.is_comm.comm a b)
  have habExponent :
      ∀ a : Group.Abelianization (Gal(E / K)), a ^ (n : ℕ) = 1 := by
    intro a
    apply (Group.Abelianization.equivOfComm :
      Gal(E/K) ≃* Group.Abelianization (Gal(E/K))).symm.injective
    rw [map_pow, map_one]
    exact kummerRadicalExtension_galois_pow_eq_one
      (K := K) (Omega := Omega) n hmu Delta.1 _
  change (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range ≤ localNormSubgroup K E
  intro x hx
  obtain ⟨y, rfl⟩ :=
    (MonoidHom.mem_range (G := Kˣ)).1 hx
  rw [← localArtinMonoidHom_ker K E, MonoidHom.mem_ker,
    powMonoidHom_apply, map_pow]
  exact habExponent (localArtinMonoidHom K E y)

/-- If the base field contains the `n`-th roots of unity, the norm subgroup
of the maximal exponent-`n` Kummer extension is exactly `Kˣⁿ`. -/
theorem maximalKummerNormSubgroup_eq_powMonoidHom_range
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    let E := kummerRadicalExtension (K := K) (Omega := Omega) n
      (KummerTheory.maximalKummerSubgroup K n).1
    localNormSubgroup K E = (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  let Delta := KummerTheory.maximalKummerSubgroup K n
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta.1
  let P := (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range
  let N := localNormSubgroup K E
  let : IsGalois K E :=
    kummerRadicalExtension_isGalois (K := K) (Omega := Omega) n Delta.1
  let : FiniteDimensional K E :=
    KummerTheory.maximalKummerRadicalExtension_finiteDimensional
      (K := K) (Omega := Omega) n hnK hmu
  let : Finite (Kˣ ⧸ P) :=
    LocalFieldTheory.finite_nthPowerQuotient_of_natCast_ne_zero
      K (n : ℕ) hnK
  let : P.FiniteIndex := P.finiteIndex_of_finite_quotient
  have hle : P ≤ N :=
    powMonoidHom_range_le_maximalKummerNormSubgroup
      (K := K) (Omega := Omega) n hnK hmu
  let : Finite (NormQuotient K E) :=
    Finite.of_equiv (Kˣ ⧸ P)
      (maximalKummerNormQuotientEquivPowerQuotient
        (K := K) (Omega := Omega) n hnK hmu).symm.toEquiv
  have hindex : N.index = P.index := by
    change Nat.card (NormQuotient K E) =
      Nat.card (Kˣ ⧸ P)
    exact Nat.card_congr
      (maximalKummerNormQuotientEquivPowerQuotient
        (K := K) (Omega := Omega) n hnK hmu).toEquiv
  apply le_antisymm
  · by_contra hnot
    have hne : P ≠ N := by
      intro hPN
      apply hnot
      exact hPN.symm.le
    have hlt : P < N := lt_of_le_of_ne hle hne
    have hindexLt : N.index < P.index := Subgroup.index_strictAnti hlt
    rw [hindex] at hindexLt
    exact (Nat.lt_irrefl _ hindexLt)
  · exact hle

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.CyclotomicKummerDescent
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Cyclotomic descent for maximal Kummer norm subgroups

For an exponent nonzero in the base field, adjoining the roots of unity,
applying maximal Kummer theory, and descending the norm inclusion produces a
finite Galois extension whose norm subgroup is contained in `Kˣⁿ`.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped NNReal ValuativeRel
open CyclicCohomology KummerTheory ClassFormation
open LocalFieldTheory.DiscreteValuationField LocalFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- There is a finite Galois extension whose local norm subgroup is contained
in the `n`-th-power subgroup, without assuming roots of unity in the base. -/
theorem exists_finiteGalois_normSubgroup_le_powMonoidHom_range
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) :
    ∃ E : FiniteGaloisIntermediateField K (SeparableClosure K),
      localNormSubgroup K (E : IntermediateField K (SeparableClosure K)) ≤
        (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let : NeZero ((n : ℕ) : K) := ⟨hnK⟩
  let C := CyclotomicField (n : ℕ) K
  let : FiniteDimensional K C :=
    IsCyclotomicExtension.finiteDimensional {(n : ℕ)} K C
  let : IsGalois K C :=
    IsCyclotomicExtension.isGalois {(n : ℕ)} K C
  obtain ⟨zeta, hzeta⟩ :=
    (CyclotomicField.isCyclotomicExtension (n : ℕ) K).exists_isPrimitiveRoot
      (Set.mem_singleton (n : ℕ)) n.ne_zero

  let j : C →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let K1 := AlgHom.fieldRange j
  let eC : C ≃ₐ[K] K1 := AlgEquiv.ofInjectiveField j
  let : FiniteDimensional K K1 := eC.toLinearEquiv.finiteDimensional
  let : IsGalois K K1 := IsGalois.of_algEquiv eC
  have hnK1 : ((n : ℕ) : K1) ≠ 0 := by
    intro h
    apply hnK
    apply (algebraMap K K1).injective
    simpa using h
  have hmu1 : (primitiveRoots (n : ℕ) K1).Nonempty :=
    ⟨eC zeta, (mem_primitiveRoots n.pos).2
      (hzeta.map_of_injective eC.injective)⟩

  let : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  let : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let : Valued K (ValuativeRel.ValueGroupWithZero K) := inferInstance
  let : (Valued.v : Valuation K
      (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)
  let : CompleteSpace K := inferInstance

  let : NontriviallyNormedField K1 :=
    spectralNorm.nontriviallyNormedField K K1
  let : NormedSpace K K1 := spectralNorm.normedSpace K K1
  let : NormedAlgebra K K1 :=
    { (inferInstance : Algebra K K1) with
      norm_smul_le := NormedSpace.norm_smul_le }
  let : CompleteSpace K1 := spectralNorm.completeSpace K K1
  let : LocallyCompactSpace K1 :=
    LocallyCompactSpace.of_finiteDimensional_of_complete K K1
  let : IsUltrametricDist K1 :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := K) (L := K1) (x - y) (y - z)⟩
  let : Valued K1 ℝ≥0 := NormedField.toValued
  let vK1 : Valuation K1 ℝ≥0 := Valued.v
  let : vK1.IsNontrivial :=
    (inferInstance : (NormedField.valuation (K := K1)).IsNontrivial)
  let : ValuativeRel K1 := ValuativeRel.ofValuation vK1
  let : vK1.Compatible := Valuation.Compatible.ofValuation vK1
  let : ValuativeRel.IsNontrivial K1 :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vK1).2 inferInstance
  let : IsValuativeTopology K1 :=
    isValuativeTopology_of_valued_ofValuation K1 ℝ≥0
  let : IsNonarchimedeanLocalField K1 :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }

  let : IsScalarTower K K1 (SeparableClosure K) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  let : Algebra.IsSeparable K1 (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K K1 (SeparableClosure K)
  let : IsSepClosure K1 (SeparableClosure K) :=
    { sep_closed := inferInstance
      separable := inferInstance }
  let Delta := KummerTheory.maximalKummerSubgroup K1 n
  let L1 := kummerRadicalExtension
    (K := K1) (Omega := SeparableClosure K) n Delta.1
  let : IsGalois K1 L1 :=
    kummerRadicalExtension_isGalois
      (K := K1) (Omega := SeparableClosure K) n Delta.1
  let : FiniteDimensional K1 L1 :=
    KummerTheory.maximalKummerRadicalExtension_finiteDimensional
      (K := K1) (Omega := SeparableClosure K) n hnK1 hmu1
  let : Module.Free K1 L1 := Module.Free.of_divisionRing K1 L1
  have hnormK1 :
      localNormSubgroup K1 L1 = (powMonoidHom (n : ℕ) : K1ˣ →* K1ˣ).range := by
    simpa only [L1, Delta] using
      maximalKummerNormSubgroup_eq_powMonoidHom_range
        (K := K1) (Omega := SeparableClosure K) n hnK1 hmu1

  have hnormL1 :
      localNormSubgroup K L1 ≤ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
    rintro x ⟨y, rfl⟩
    have hy : normUnits K1 L1 y ∈ (powMonoidHom (n : ℕ) : K1ˣ →* K1ˣ).range := by
      rw [← hnormK1]
      exact ⟨y, rfl⟩
    rw [MonoidHom.mem_range] at hy ⊢
    obtain ⟨a, ha⟩ := hy
    refine ⟨normUnits K K1 a, ?_⟩
    calc
      normUnits K K1 a ^ (n : ℕ) =
          normUnits K K1 (a ^ (n : ℕ)) := by rw [map_pow]
      _ = normUnits K K1 (normUnits K1 L1 y) := congrArg _ ha
      _ = normUnits K L1 y := LocalFieldTheory.normUnits_tower K K1 L1 y

  let L0 := L1.restrictScalars K
  let : FiniteDimensional K L1 := FiniteDimensional.trans K K1 L1
  let eLin : L0 ≃ₗ[K] L1 :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := by intro x; ext; rfl
      right_inv := by intro x; ext; rfl
      map_add' := by intro x y; ext; rfl
      map_smul' := by intro a x; ext; rfl }
  let : FiniteDimensional K L0 := Module.Finite.equiv eLin.symm
  let eL : L1 ≃ₐ[K] L0 :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := by intro x; ext; rfl
      right_inv := by intro x; ext; rfl
      map_add' := by intro x y; ext; rfl
      map_mul' := by intro x y; ext; rfl
      commutes' := by intro x; ext; rfl }
  have hnormL0 :
      localNormSubgroup K L0 ≤ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
    rw [LocalFieldTheory.normSubgroup_algEquiv K L1 L0 eL]
    exact hnormL1

  let F := IntermediateField.normalClosure K L0 (SeparableClosure K)
  let : FiniteDimensional K F :=
    normalClosure.is_finiteDimensional K L0 (SeparableClosure K)
  let : IsGalois K F :=
    IsGalois.normalClosure K L0 (SeparableClosure K)
  let hAlgL0F : Algebra L0 F :=
    (IntermediateField.inclusion
      (IntermediateField.le_normalClosure L0)).toAlgebra
  let : SMul L0 F := Algebra.toSMul (self := hAlgL0F)
  let : Module L0 F := @Algebra.toModule L0 F _ _ hAlgL0F
  let : IsScalarTower K L0 F := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  let : FiniteDimensional L0 F := FiniteDimensional.right K L0 F

  have hnormFL0 : localNormSubgroup K F ≤ localNormSubgroup K L0 :=
    LocalFieldTheory.normSubgroup_le_of_tower K L0 F
  have hnormF : localNormSubgroup K F ≤ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
    intro x hx
    exact hnormL0 (hnormFL0 hx)

  let E : FiniteGaloisIntermediateField K (SeparableClosure K) :=
    { toIntermediateField := F
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  exact ⟨E, by simpa [E] using hnormF⟩

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.KummerNormOpen
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Kummer criteria for openness in the norm topology

Let `H ≤ Kˣ` have finite index `n`, with `n` nonzero in `K`, and suppose
that `K` contains a primitive `n`-th root of unity.  Lagrange's theorem
gives `Kˣⁿ ≤ H`; the maximal Kummer extension constructed above has norm
group exactly `Kˣⁿ`.  Hence `H`, transported to the coefficient
group, is open for the norm topology.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

variable (K : Type) [Field K]

/-- Prime-to-characteristic Kummer existence in the norm topology, with
cyclotomic descent carried out inside the fixed separable
closure. -/
theorem finiteIndexSubgroup_isNormOpen_of_natCast_ne_zero
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (H : Subgroup Kˣ) [H.FiniteIndex]
    (hnK : (H.index : K) ≠ 0) :
    let A := galoisAmbientUnitsRep K (SeparableClosure K)
    let B := closedFixingSubgroup K (SeparableClosure K)
      (⊥ : IntermediateField K (SeparableClosure K))
    let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
    IsNormOpen A B
      ((H.toAddSubgroup.map e.toAddMonoidHom :
        AddSubgroup (ambientFixedAddSubgroup A B)) :
        Set (ambientFixedAddSubgroup A B)) := by
  let A := galoisAmbientUnitsRep K (SeparableClosure K)
  let B := closedFixingSubgroup K (SeparableClosure K)
    (⊥ : IntermediateField K (SeparableClosure K))
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  have hindex : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  let n : ℕ+ := ⟨H.index, Nat.pos_of_ne_zero hindex⟩
  have hnK' : ((n : ℕ) : K) ≠ 0 := by simpa [n] using hnK
  obtain ⟨F, hnormF⟩ :=
    exists_finiteGalois_normSubgroup_le_powMonoidHom_range K n hnK'
  let E : IntermediateField K (SeparableClosure K) := F
  let : FiniteDimensional K E := F.finiteDimensional
  let : IsGalois K E := F.isGalois
  let L : FiniteGaloisSubextension B := {
    field := closedFixingSubgroup K (SeparableClosure K) E
    below := fixingSubgroupLeBase K (SeparableClosure K) E
    normal := inferInstance
    finite := baseFixingExtensionQuotient_finite
      K (SeparableClosure K) E }
  have hnormLe : additiveNormSubgroup K E ≤ H.toAddSubgroup := by
    intro x hx
    change Additive.toMul x ∈ localNormSubgroup K E at hx
    change Additive.toMul x ∈ H
    apply LocalFieldTheory.powMonoidHom_range_index_le Kˣ H
    exact hnormF hx
  have hmap :
      (L.normSubgroup A).map e.symm.toAddMonoidHom =
        additiveNormSubgroup K E := by
    simpa [A, B, L, e, FiniteGaloisSubextension.normSubgroup] using
      (map_finiteNormSubgroup_eq_additiveNormSubgroup
        K (SeparableClosure K) E)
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

/-- In characteristic zero every finite-index subgroup is norm-open. -/
theorem finiteIndexSubgroup_isNormOpen_of_charZero
    [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : Subgroup Kˣ) [H.FiniteIndex] :
    let A := galoisAmbientUnitsRep K (SeparableClosure K)
    let B := closedFixingSubgroup K (SeparableClosure K)
      (⊥ : IntermediateField K (SeparableClosure K))
    let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
    IsNormOpen A B
      ((H.toAddSubgroup.map e.toAddMonoidHom :
        AddSubgroup (ambientFixedAddSubgroup A B)) :
        Set (ambientFixedAddSubgroup A B)) := by
  apply finiteIndexSubgroup_isNormOpen_of_natCast_ne_zero K H
  have hindex : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  exact_mod_cast hindex

/-- Prime-to-characteristic Kummer existence: a finite-index subgroup becomes
norm-open once the corresponding roots of unity are in the base field. -/
theorem finiteIndexSubgroup_isNormOpen_of_primitiveRoots
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (H : Subgroup Kˣ) [H.FiniteIndex]
    (hnK : (H.index : K) ≠ 0)
    (hmu : (primitiveRoots H.index K).Nonempty) :
    let A := galoisAmbientUnitsRep K (SeparableClosure K)
    let B := closedFixingSubgroup K (SeparableClosure K)
      (⊥ : IntermediateField K (SeparableClosure K))
    let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
    IsNormOpen A B
      ((H.toAddSubgroup.map e.toAddMonoidHom :
        AddSubgroup (ambientFixedAddSubgroup A B)) :
        Set (ambientFixedAddSubgroup A B)) := by
  let A := galoisAmbientUnitsRep K (SeparableClosure K)
  let B := closedFixingSubgroup K (SeparableClosure K)
    (⊥ : IntermediateField K (SeparableClosure K))
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  have hindex : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  let n : ℕ+ := ⟨H.index, Nat.pos_of_ne_zero hindex⟩
  let Delta := KummerTheory.maximalKummerSubgroup K n
  let E := kummerRadicalExtension
    (K := K) (Omega := SeparableClosure K) n Delta.1
  have hnK' : ((n : ℕ) : K) ≠ 0 := by simpa [n] using hnK
  have hmu' : (primitiveRoots (n : ℕ) K).Nonempty := by
    simpa [n] using hmu
  let : IsGalois K E :=
    kummerRadicalExtension_isGalois
      (K := K) (Omega := SeparableClosure K) n Delta.1
  let : FiniteDimensional K E :=
    KummerTheory.maximalKummerRadicalExtension_finiteDimensional
      (K := K) (Omega := SeparableClosure K) n hnK' hmu'
  let L : FiniteGaloisSubextension B := {
    field := closedFixingSubgroup K (SeparableClosure K) E
    below := fixingSubgroupLeBase K (SeparableClosure K) E
    normal := inferInstance
    finite := baseFixingExtensionQuotient_finite
      K (SeparableClosure K) E }
  have hnormEq :
      localNormSubgroup K E = (powMonoidHom H.index : Kˣ →* Kˣ).range := by
    simpa [E, Delta, n] using
      (maximalKummerNormSubgroup_eq_powMonoidHom_range
        (K := K) (Omega := SeparableClosure K) n hnK' hmu')
  have hnormLe : additiveNormSubgroup K E ≤ H.toAddSubgroup := by
    intro x hx
    change Additive.toMul x ∈ localNormSubgroup K E at hx
    change Additive.toMul x ∈ H
    rw [hnormEq] at hx
    exact LocalFieldTheory.powMonoidHom_range_index_le Kˣ H hx
  have hmap :
      (L.normSubgroup A).map e.symm.toAddMonoidHom =
        additiveNormSubgroup K E := by
    simpa [A, B, L, e, FiniteGaloisSubextension.normSubgroup] using
      (map_finiteNormSubgroup_eq_additiveNormSubgroup
        K (SeparableClosure K) E)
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

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.LocalHilbertPairingNondegeneracy
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Nondegeneracy of the local Hilbert pairing

The maximal finite Kummer extension identifies the common kernel of the
local Hilbert-symbol characters with the subgroup of powers.  The resulting
symbol therefore descends to a nondegenerate pairing on the local power-class
group.
-/

noncomputable section

namespace LocalClassFieldTheory
namespace Kummer

open KummerTheory LocalFieldTheory

variable (K : Type) [Field K]
variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem maximalLocalKummerPairing_eq_transpose
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    let Delta := maximalKummerSubgroup K n
    let E := maximalLocalKummerExtension K n
    letI : FiniteDimensional K E :=
      maximalKummerRadicalExtension_finiteDimensional K n hnK hmu
    letI : IsAbelianGalois K E :=
      kummerRadicalExtension_isAbelianGalois
        (K := K) (Omega := SeparableClosure K) n hmu Delta.1
    let hDelta : Delta.1 ≤
        finiteKummerRadicalSubgroup (K := K) (L := E) n :=
      le_finiteKummerRadicalSubgroup_kummerRadicalExtension
        n hnK Delta.1
    maximalLocalKummerPairingRightHom K n hnK hmu a b =
      (nthRootsSubgroupEquivOfPrimitiveRoots K E n hmu).symm
        (restrictedKummerTranspose n hmu Delta hDelta
          (maximalLocalKummerNormResidueAutomorphism K n hnK hmu a)
          (maximalRestrictedRadicalQuotientEquiv K n
            (QuotientGroup.mk'
              (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range b))) := by
  rfl

/-- An element in the left kernel of every local Hilbert-symbol character
is exactly an `n`-th power. -/
theorem localHilbertSymbol_left_kernel
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) :
    (∀ b : Kˣ, localHilbertSymbol K n hnK hmu a b = 1) ↔
      a ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  let Delta := maximalKummerSubgroup K n
  let E := maximalLocalKummerExtension K n
  let P := (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range
  let hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := E) n :=
    le_finiteKummerRadicalSubgroup_kummerRadicalExtension
      n hnK Delta.1
  let : FiniteDimensional K E :=
    maximalKummerRadicalExtension_finiteDimensional K n hnK hmu
  let : IsAbelianGalois K E :=
    kummerRadicalExtension_isAbelianGalois
      (K := K) (Omega := SeparableClosure K) n hmu Delta.1
  constructor
  · intro h
    let sigma : Gal(E / K) :=
      maximalLocalKummerNormResidueAutomorphism K n hnK hmu a
    have hsigma : sigma = 1 := by
      apply
        (restrictedKummerTranspose_injective_of_adjoin
          n hmu Delta hDelta
          (kummerRadicalExtension_internalRoots_adjoin_eq_top
            (K := K) (Omega := SeparableClosure K) n Delta))
      rw [map_one]
      apply MonoidHom.ext
      intro q
      obtain ⟨q, rfl⟩ :=
        (maximalRestrictedRadicalQuotientEquiv K n).surjective q
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective P q
      let e := nthRootsSubgroupEquivOfPrimitiveRoots K E n hmu
      apply e.symm.injective
      have hpair : maximalLocalKummerPairingRightHom K n hnK hmu a b = 1 := by
        rw [maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom]
        exact h b
      have hcompare := maximalLocalKummerPairing_eq_transpose K n hnK hmu a b
      change
        maximalLocalKummerPairingRightHom K n hnK hmu a b =
          e.symm
            (restrictedKummerTranspose n hmu Delta hDelta sigma
              (maximalRestrictedRadicalQuotientEquiv K n
                (QuotientGroup.mk' P b))) at hcompare
      rw [← hcompare, hpair]
      change 1 = e.symm 1
      exact (map_one e.symm).symm
    have haNorm : a ∈ localNormSubgroup K E := by
      rw [← abelianLocalArtinMonoidHom_ker K E, MonoidHom.mem_ker]
      change sigma = 1
      exact hsigma
    have hmax := maximalKummerNormSubgroup_eq_powMonoidHom_range
      (K := K) (Omega := SeparableClosure K) n hnK hmu
    change localNormSubgroup K E = P at hmax
    rw [hmax] at haNorm
    exact haNorm
  · intro ha b
    obtain ⟨c, hc⟩ := (MonoidHom.mem_range (G := Kˣ)).1 ha
    have hca : c ^ (n : ℕ) = a := by
      simpa only [powMonoidHom_apply] using hc
    rw [← hca]
    change localHilbertSymbolHom K n hnK hmu b (c ^ (n : ℕ)) = 1
    rw [map_pow]
    apply Subtype.ext
    change (↑(localHilbertSymbol K n hnK hmu c b) : Kˣ) ^ (n : ℕ) = 1
    exact (KummerTheory.mem_nthRootsSubgroup_iff K).mp
      (localHilbertSymbol K n hnK hmu c b).property

/-- An element in the right kernel of every local Hilbert-symbol character
is exactly an `n`-th power. -/
theorem localHilbertSymbol_right_kernel
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    (∀ a : Kˣ, localHilbertSymbol K n hnK hmu a b = 1) ↔
      b ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  rw [← localHilbertSymbol_left_kernel K n hnK hmu b]
  constructor
  · intro h a
    rw [localHilbertSymbol_skew K n hnK hmu b a, h a, inv_one]
  · intro h a
    rw [localHilbertSymbol_skew K n hnK hmu a b, h a, inv_one]

 noncomputable def localHilbertRightPowerClassHom
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) :
    (Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) →*
      nthRootsSubgroup K (n : ℕ) :=
  QuotientGroup.lift
    (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range
    (maximalLocalKummerPairingRightHom K n hnK hmu a) (by
      intro b hb
      rw [MonoidHom.mem_ker]
      obtain ⟨c, rfl⟩ := (MonoidHom.mem_range (G := Kˣ)).1 hb
      rw [powMonoidHom_apply, map_pow]
      apply Subtype.ext
      change
        (↑(maximalLocalKummerPairingRightHom K n hnK hmu a c) : Kˣ) ^
          (n : ℕ) = 1
      exact (KummerTheory.mem_nthRootsSubgroup_iff K).mp
        (maximalLocalKummerPairingRightHom K n hnK hmu a c).property)

@[simp]
private theorem localHilbertRightPowerClassHom_mk
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    localHilbertRightPowerClassHom K n hnK hmu a
        (QuotientGroup.mk'
          (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range b) =
      maximalLocalKummerPairingRightHom K n hnK hmu a b :=
  rfl

 noncomputable def localHilbertPowerClassLeftHom
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Kˣ →*
      ((Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) →*
        nthRootsSubgroup K (n : ℕ)) where
  toFun a := localHilbertRightPowerClassHom K n hnK hmu a
  map_one' := by
    apply MonoidHom.ext
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective
      (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range q
    change maximalLocalKummerPairingRightHom K n hnK hmu 1 b = 1
    rw [maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom]
    exact map_one (localHilbertSymbolHom K n hnK hmu b)
  map_mul' := by
    intro a c
    apply MonoidHom.ext
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective
      (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range q
    change
      maximalLocalKummerPairingRightHom K n hnK hmu (a * c) b =
        maximalLocalKummerPairingRightHom K n hnK hmu a b *
          maximalLocalKummerPairingRightHom K n hnK hmu c b
    rw [maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom,
      maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom,
      maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom]
    exact map_mul (localHilbertSymbolHom K n hnK hmu b) a c

 theorem powMonoidHom_range_le_localHilbertPowerClassLeftHom_ker
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range ≤
      MonoidHom.ker (localHilbertPowerClassLeftHom K n hnK hmu) := by
  intro a ha
  rw [MonoidHom.mem_ker]
  obtain ⟨c, hc⟩ := (MonoidHom.mem_range (G := Kˣ)).1 ha
  have hca : c ^ (n : ℕ) = a := by
    simpa only [powMonoidHom_apply] using hc
  apply MonoidHom.ext
  intro q
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective
    (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range q
  change maximalLocalKummerPairingRightHom K n hnK hmu a b = 1
  rw [← hca, maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom]
  rw [map_pow]
  apply Subtype.ext
  change (↑(localHilbertSymbol K n hnK hmu c b) : Kˣ) ^ (n : ℕ) = 1
  exact (KummerTheory.mem_nthRootsSubgroup_iff K).mp
    (localHilbertSymbol K n hnK hmu c b).property

/-- The local Hilbert symbol descended in both variables to the local
power-class group. -/
noncomputable def localHilbertPairing
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) →*
      ((Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) →*
        nthRootsSubgroup K (n : ℕ)) :=
  QuotientGroup.lift
    (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range
    (localHilbertPowerClassLeftHom K n hnK hmu)
    (powMonoidHom_range_le_localHilbertPowerClassLeftHom_ker
      K n hnK hmu)

/-- Evaluation of the descended pairing agrees with the original local
Hilbert symbol on representatives. -/
@[simp]
theorem localHilbertPairing_apply
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    localHilbertPairing K n hnK hmu
        (QuotientGroup.mk'
          (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range a)
        (QuotientGroup.mk'
          (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range b) =
      localHilbertSymbol K n hnK hmu a b := by
  change maximalLocalKummerPairingRightHom K n hnK hmu a b =
    localHilbertSymbol K n hnK hmu a b
  exact maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom
    K n hnK hmu a b

/-- The transposed descended pairing, viewed as a homomorphism into the
character group. -/
noncomputable def localHilbertPairingFlip
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) →*
      ((Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) →*
        nthRootsSubgroup K (n : ℕ)) where
  toFun b :=
    { toFun := fun a => localHilbertPairing K n hnK hmu a b
      map_one' := by
        change localHilbertPairing K n hnK hmu 1 b = 1
        rw [map_one]
        rfl
      map_mul' := by
        intro a c
        change localHilbertPairing K n hnK hmu (a * c) b =
          localHilbertPairing K n hnK hmu a b *
            localHilbertPairing K n hnK hmu c b
        rw [map_mul]
        rfl }
  map_one' := by
    apply MonoidHom.ext
    intro a
    exact map_one (localHilbertPairing K n hnK hmu a)
  map_mul' := by
    intro b c
    apply MonoidHom.ext
    intro a
    exact map_mul (localHilbertPairing K n hnK hmu a) b c

/-- The descended local Hilbert pairing separates power classes in its
left variable. -/
theorem localHilbertPairing_injective_left
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Function.Injective (localHilbertPairing K n hnK hmu) := by
  intro q r hqr
  let P := (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective P q
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective P r
  apply (QuotientGroup.eq_iff_div_mem).2
  apply (localHilbertSymbol_left_kernel K n hnK hmu (a / c)).1
  intro b
  have hv := DFunLike.congr_fun hqr (QuotientGroup.mk' P b)
  change
    maximalLocalKummerPairingRightHom K n hnK hmu a b =
      maximalLocalKummerPairingRightHom K n hnK hmu c b at hv
  have hvSymbol :
      localHilbertSymbolHom K n hnK hmu b a =
        localHilbertSymbolHom K n hnK hmu b c := by
    change localHilbertSymbol K n hnK hmu a b =
      localHilbertSymbol K n hnK hmu c b
    exact
      (maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom
        K n hnK hmu a b).symm.trans
        (hv.trans
          (maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom
            K n hnK hmu c b))
  change localHilbertSymbolHom K n hnK hmu b (a / c) = 1
  calc
    localHilbertSymbolHom K n hnK hmu b (a / c) =
        localHilbertSymbolHom K n hnK hmu b a /
          localHilbertSymbolHom K n hnK hmu b c :=
      map_div (localHilbertSymbolHom K n hnK hmu b) a c
    _ = localHilbertSymbolHom K n hnK hmu b c /
        localHilbertSymbolHom K n hnK hmu b c :=
      congrArg
        (fun z => z / localHilbertSymbolHom K n hnK hmu b c) hvSymbol
    _ = 1 := div_self' (localHilbertSymbolHom K n hnK hmu b c)

/-- The descended local Hilbert pairing separates power classes in its
right variable. -/
theorem localHilbertPairing_injective_right
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Function.Injective (localHilbertPairingFlip K n hnK hmu) := by
  intro q r hqr
  let P := (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective P q
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective P r
  apply (QuotientGroup.eq_iff_div_mem).2
  apply (localHilbertSymbol_right_kernel K n hnK hmu (b / c)).1
  intro a
  have hv := DFunLike.congr_fun hqr (QuotientGroup.mk' P a)
  change
    localHilbertPairing K n hnK hmu
        (QuotientGroup.mk' P a) (QuotientGroup.mk' P b) =
      localHilbertPairing K n hnK hmu
        (QuotientGroup.mk' P a) (QuotientGroup.mk' P c) at hv
  change
      maximalLocalKummerPairingRightHom K n hnK hmu a b =
        maximalLocalKummerPairingRightHom K n hnK hmu a c at hv
  calc
    localHilbertSymbol K n hnK hmu a (b / c) =
        maximalLocalKummerPairingRightHom K n hnK hmu a (b / c) :=
      (maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom
        K n hnK hmu a (b / c)).symm
    _ = maximalLocalKummerPairingRightHom K n hnK hmu a b /
        maximalLocalKummerPairingRightHom K n hnK hmu a c :=
      map_div (maximalLocalKummerPairingRightHom K n hnK hmu a) b c
    _ = maximalLocalKummerPairingRightHom K n hnK hmu a c /
        maximalLocalKummerPairingRightHom K n hnK hmu a c :=
      congrArg
        (fun z =>
          z / maximalLocalKummerPairingRightHom K n hnK hmu a c) hv
    _ = 1 := div_self'
      (maximalLocalKummerPairingRightHom K n hnK hmu a c)

/-- The local Hilbert pairing on power classes is nondegenerate in both
variables. -/
theorem localHilbertPairing_nondegenerate
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (∀ a,
      (∀ b, localHilbertPairing K n hnK hmu a b = 1) → a = 1) ∧
    (∀ b,
      (∀ a, localHilbertPairing K n hnK hmu a b = 1) → b = 1) := by
  constructor
  · intro a ha
    apply localHilbertPairing_injective_left K n hnK hmu
    apply MonoidHom.ext
    intro b
    rw [ha b, map_one]
    rfl
  · intro b hb
    apply localHilbertPairing_injective_right K n hnK hmu
    apply MonoidHom.ext
    intro a
    change localHilbertPairing K n hnK hmu a b =
      localHilbertPairing K n hnK hmu a 1
    rw [hb a, map_one]

end Kummer
end LocalClassFieldTheory

end

end
