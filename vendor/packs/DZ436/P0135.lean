-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0106
public import DZ436.P0034
public import Mathlib.GroupTheory.Abelianization.Defs
public import DZ436.P0058
public import DZ436.P0076
public import DZ436.P0064
public import DZ436.P0072
public import DZ436.P0052
public import DZ436.P0069
public import DZ436.P0096
public import DZ436.P0118
public import DZ436.P0129
public import DZ436.P0124
public import DZ436.P0121
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.FieldTheory.Galois.Basic
public import DZ436.P0113

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UnramifiedReciprocity
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Unramified reciprocity

For a finite unramified Galois extension, this module composes the actual norm
quotient with its normalized valuation model, the generator-normalized
Frobenius model of the Galois group, and the canonical equivalence with the
abelianization of that cyclic group.
-/
noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

/-- The actual unramified local reciprocity equivalence with target `GaloisGroup`.
The norm-subgroup equality and the Frobenius/ZMod normalization are generated
internally from the preceding source lemmas, not passed as hypotheses. -/
noncomputable def unramifiedLocalReciprocityIsoToGaloisGroup
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    NormQuotient K L ≃* Gal(L / K) :=
  (normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L).trans
    (galoisGroupEquivZModOfUnramifiedValuationNormalized K L).symm

/-- The chosen inverse prime element
maps to the arithmetic Frobenius under the actual reciprocity equivalence. -/
@[simp]
theorem unramifiedLocalReciprocityIsoToGaloisGroup_inverseIntegerRingUniformizerFieldUnit
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    unramifiedLocalReciprocityIsoToGaloisGroup K L
        (normClass K L (inverseIntegerRingUniformizerFieldUnit K)) =
      arithmeticFrobeniusOfUnramifiedValuation K L := by
  unfold unramifiedLocalReciprocityIsoToGaloisGroup
  change (galoisGroupEquivZModOfUnramifiedValuationNormalized K L).symm
      (normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L
        (normClass K L (inverseIntegerRingUniformizerFieldUnit K))) =
    arithmeticFrobeniusOfUnramifiedValuation K L
  rw [normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk]
  rw [LocalClassFieldTheory.valuationModDegreeMulHom_apply,
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
    v_inverseIntegerRingUniformizerFieldUnit]
  simp
  rw [← galoisGroupEquivZModOfUnramifiedValuationNormalized_arithmeticFrobenius K L]
  exact (galoisGroupEquivZModOfUnramifiedValuationNormalized K L).symm_apply_apply _

/-- Power form of the unramified reciprocity calculation for the chosen inverse
prime element. -/
theorem unramifiedLocalReciprocityIsoToGaloisGroup_inverseIntegerRingUniformizerFieldUnit_zpow
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (m : Int) :
    unramifiedLocalReciprocityIsoToGaloisGroup K L
        ((normClass K L (inverseIntegerRingUniformizerFieldUnit K)) ^ m) =
      (arithmeticFrobeniusOfUnramifiedValuation K L) ^ m := by
  rw [map_zpow,
    unramifiedLocalReciprocityIsoToGaloisGroup_inverseIntegerRingUniformizerFieldUnit]

/-- The actual reciprocity equivalence to
`GaloisGroup` sends any field unit class to the corresponding power of arithmetic
Frobenius, with exponent its normalized valuation. -/
theorem unramifiedLocalReciprocityIsoToGaloisGroup_normClass
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (x : Kˣ) :
    unramifiedLocalReciprocityIsoToGaloisGroup K L (normClass K L x) =
      (arithmeticFrobeniusOfUnramifiedValuation K L) ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) := by
  unfold unramifiedLocalReciprocityIsoToGaloisGroup
  change (galoisGroupEquivZModOfUnramifiedValuationNormalized K L).symm
      (normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L
        (normClass K L x)) =
    (arithmeticFrobeniusOfUnramifiedValuation K L) ^
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x)
  rw [normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk]
  rw [LocalClassFieldTheory.valuationModDegreeMulHom_apply]
  rw [← galoisGroupEquivZModOfUnramifiedValuationNormalized_arithmeticFrobenius_zpow K L
    (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x))]
  exact (galoisGroupEquivZModOfUnramifiedValuationNormalized K L).symm_apply_apply _

/-- The actual unramified local reciprocity equivalence with abelianized target.
It composes the valuation quotient and normalized Frobenius model, then
passes to the abelianization of the
cyclic Galois group. -/
noncomputable def unramifiedLocalReciprocityIso
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    NormQuotient K L ≃* Group.Abelianization (Gal(L / K)) :=
  (unramifiedLocalReciprocityIsoToGaloisGroup K L).trans
    (galoisGroupEquivAbelianizationOfUnramifiedValuation K L)

/-- With abelianized target, the chosen
inverse prime element maps to the class of the arithmetic Frobenius. -/
@[simp]
theorem unramifiedLocalReciprocityIso_inverseIntegerRingUniformizerFieldUnit
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    unramifiedLocalReciprocityIso K L
        (normClass K L (inverseIntegerRingUniformizerFieldUnit K)) =
      Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L) := by
  unfold unramifiedLocalReciprocityIso
  change galoisGroupEquivAbelianizationOfUnramifiedValuation K L
      (unramifiedLocalReciprocityIsoToGaloisGroup K L
        (normClass K L (inverseIntegerRingUniformizerFieldUnit K))) =
    Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L)
  rw [unramifiedLocalReciprocityIsoToGaloisGroup_inverseIntegerRingUniformizerFieldUnit]
  rfl

/-- Power form of the unramified reciprocity calculation with abelianized
target. -/
theorem unramifiedLocalReciprocityIso_inverseIntegerRingUniformizerFieldUnit_zpow
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (m : Int) :
    unramifiedLocalReciprocityIso K L
        ((normClass K L (inverseIntegerRingUniformizerFieldUnit K)) ^ m) =
      (Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L)) ^ m := by
  rw [map_zpow,
    unramifiedLocalReciprocityIso_inverseIntegerRingUniformizerFieldUnit]

/-- The unramified reciprocity map
on a general field unit is the arithmetic Frobenius class raised to the
normalized valuation. -/
theorem unramifiedLocalReciprocityIso_normClass
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (x : Kˣ) :
    unramifiedLocalReciprocityIso K L (normClass K L x) =
      (Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L)) ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) := by
  unfold unramifiedLocalReciprocityIso
  change galoisGroupEquivAbelianizationOfUnramifiedValuation K L
      (unramifiedLocalReciprocityIsoToGaloisGroup K L (normClass K L x)) =
    (Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L)) ^
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x)
  rw [unramifiedLocalReciprocityIsoToGaloisGroup_normClass]
  rw [galoisGroupEquivAbelianizationOfUnramifiedValuation_apply]
  rw [map_zpow]

/-- The actual unramified Artin map induced by the certificate-free
reciprocity equivalence.  This avoids introducing `LocalReciprocityDataReal`
as an assumption package. -/
noncomputable def unramifiedLocalArtinMap
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    Kˣ →* Group.Abelianization (Gal(L / K)) :=
  (unramifiedLocalReciprocityIso K L).toMonoidHom.comp (normClass K L)

/-- States the theorem `unramifiedLocalArtinMap_apply`. -/
@[simp]
theorem unramifiedLocalArtinMap_apply
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (x : Kˣ) :
    unramifiedLocalArtinMap K L x =
      unramifiedLocalReciprocityIso K L (normClass K L x) :=
  rfl

/-- In the arithmetic-Frobenius convention,
the actual local Artin map sends `x` to the arithmetic Frobenius class raised
to `v_K(x)`. -/
theorem unramifiedLocalArtinMap_eq_frobenius_zpow
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] (x : Kˣ) :
    unramifiedLocalArtinMap K L x =
      (Group.Abelianization.of (arithmeticFrobeniusOfUnramifiedValuation K L)) ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x) := by
  rw [unramifiedLocalArtinMap_apply,
    unramifiedLocalReciprocityIso_normClass]

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UnramifiedNormalization
section















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/












set_option autoImplicit false

/-!
# Canonical unramified normalization

The canonical local norm-residue symbol is identified with the field-facing
unramified Artin map. An element of normalized valuation one maps to arithmetic
Frobenius, both algebraically and in the topological abelianization.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped IsMulCommutative ValuativeRel
open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

 abbrev unramifiedNormalizationAbsoluteGalois (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

 abbrev unramifiedNormalizationAbsoluteUnits (K : Type) [Field K] : Rep ℤ (unramifiedNormalizationAbsoluteGalois K) :=
  intrinsicAbsoluteUnits K

 abbrev unramifiedNormalizationAbstractBase (K : Type) [Field K] : ClosedSubgroup (unramifiedNormalizationAbsoluteGalois K) :=
  intrinsicAbstractBase K

 def extensionQuotientEquivOfEq
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {K L K' L' : ClosedSubgroup Γ}
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK : K = K') (hL : L = L') :
    (K.toSubgroup ⧸ extensionSubgroup K L hLK) ≃
      (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K') := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  exact Equiv.refl _

section BasePrime

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem localHenselianValuation_valuationAt_baseUnit
    (x : Kˣ) :
    (((localHenselianValuation K).valuationAt (intrinsicFiniteAbstractBase K)
      (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
        (Additive.ofMul x)) :
        (localHenselianValuation K).valueGroup) : ZHat) =
      Int.castRingHom ZHat
        (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul x)) := by
  let : Finite ((baseField (unramifiedNormalizationAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (unramifiedNormalizationAbsoluteGalois K)) (unramifiedNormalizationAbstractBase K) (le_baseField (unramifiedNormalizationAbstractBase K))) :=
    (intrinsicFiniteAbstractBase K).finite
  have h :=
    (localHenselianValuation K).residueDegree_nsmul_dividedAt
      (intrinsicFiniteAbstractBase K)
      (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
        (Additive.ofMul x))
  rw [intrinsicFiniteAbstractBase_residueDegree_eq_one K, one_nsmul] at h
  rw [(localHenselianValuation K).valuationAt_coe, h]
  change localBaseValuation K
      (normToBase (unramifiedNormalizationAbsoluteUnits K) (unramifiedNormalizationAbstractBase K)
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul x))) =
    Int.castRingHom ZHat
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul x))
  let a : ambientFixedAddSubgroup (unramifiedNormalizationAbsoluteUnits K) (baseField (unramifiedNormalizationAbsoluteGalois K)) :=
    baseFieldUnitsEquiv K (Additive.ofMul x)
  have ha :
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul x) =
        fixedFieldInclusion (unramifiedNormalizationAbsoluteUnits K) (baseField (unramifiedNormalizationAbsoluteGalois K)) (unramifiedNormalizationAbstractBase K)
          (le_baseField (unramifiedNormalizationAbstractBase K)) a := by
    apply Subtype.ext
    rfl
  rw [ha]
  let E : DegreeData.FiniteAbstractExtension (unramifiedNormalizationAbsoluteGalois K) := {
    field := unramifiedNormalizationAbstractBase K
    base := baseField (unramifiedNormalizationAbsoluteGalois K)
    below := le_baseField (unramifiedNormalizationAbstractBase K)
    finiteQuotient := inferInstance }
  change localBaseValuation K
      (relativeNorm (unramifiedNormalizationAbsoluteUnits K) (baseField (unramifiedNormalizationAbsoluteGalois K)) (unramifiedNormalizationAbstractBase K)
        (le_baseField (unramifiedNormalizationAbstractBase K))
        (fixedFieldInclusion (unramifiedNormalizationAbsoluteUnits K) (baseField (unramifiedNormalizationAbsoluteGalois K)) (unramifiedNormalizationAbstractBase K)
          (le_baseField (unramifiedNormalizationAbstractBase K)) a)) = _
  rw [relativeNorm_fixedFieldInclusion (unramifiedNormalizationAbsoluteUnits K) E]
  have hdegree :
      (E.degree : ℕ) = 1 := by
    rw [← E.relIndex_eq_degree]
    change (unramifiedNormalizationAbstractBase K).toSubgroup.relIndex (baseField (unramifiedNormalizationAbsoluteGalois K)).toSubgroup = 1
    rw [show unramifiedNormalizationAbstractBase K = baseField (unramifiedNormalizationAbsoluteGalois K) from
      closedFixingSubgroup_bot_eq_baseField K (SeparableClosure K)]
    exact Subgroup.relIndex_self (H := (baseField (unramifiedNormalizationAbsoluteGalois K)).toSubgroup)
  rw [hdegree, one_nsmul]
  exact localBaseValuation_baseFieldUnitsEquiv K (Additive.ofMul x)

/-- The concrete base-field unit represented by the canonical prime element
of the local henselian valuation. -/
noncomputable def localAbstractPrimeFieldUnit : Kˣ :=
  Additive.toMul
    ((baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
      ((localHenselianValuation K).chosenPrimeElement
        (intrinsicFiniteAbstractBase K)))

/-- The canonical abstract prime has normalized valuation one modulo every
positive integer after transport to the actual local field. -/
theorem valuationMap_localAbstractPrimeFieldUnit_mod
    (n : ℕ) (hn : 0 < n) :
    (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul (localAbstractPrimeFieldUnit K)) : ZMod n) = 1 := by
  let v := localHenselianValuation K
  let pi : ambientFixedAddSubgroup (unramifiedNormalizationAbsoluteUnits K) (unramifiedNormalizationAbstractBase K) :=
    v.chosenPrimeElement (intrinsicFiniteAbstractBase K)
  have htransport :
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul (localAbstractPrimeFieldUnit K)) =
        pi := by
    change
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          ((baseUnitsEquivGaloisAmbientFixed K
            (SeparableClosure K)).symm pi) = pi
    exact
      (baseUnitsEquivGaloisAmbientFixed K
        (SeparableClosure K)).apply_symm_apply pi
  have hvalue :=
    localHenselianValuation_valuationAt_baseUnit K
      (localAbstractPrimeFieldUnit K)
  rw [htransport, v.valuationAt_chosenPrimeElement] at hvalue
  have hvalue := hvalue.symm
  change Int.castRingHom ZHat
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        (Additive.ofMul (localAbstractPrimeFieldUnit K))) = 1 at hvalue
  have hred := congrArg (zHatReduction n hn) hvalue
  simpa only [zHatReduction_int, zHatReduction_one] using hred

end BasePrime

section UnramifiedPrimeClass

variable (K L : Type)
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K)
    (ValuativeRel.valuation L)]

 noncomputable instance normalizationIntegerRingIsIntegralClosure :
    IsIntegralClosure 𝒪[L] 𝒪[K] L :=
  localCompleteDVF_integerRing_isIntegralClosure K L

variable
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]

omit [IsUniformAddGroup L] in
/-- In the actual unramified norm quotient, the canonical abstract prime and
the chosen inverse DVR uniformizer define the same normalized generator. -/
theorem normClass_localAbstractPrimeFieldUnit_eq_uniformizer :
    normClass K L (localAbstractPrimeFieldUnit K) =
      normClass K L
        (inverseIntegerRingUniformizerFieldUnit K) := by
  apply
    (normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L).injective
  rw [normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk,
    normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk,
    valuationModDegreeMulHom_apply,
    valuationModDegreeMulHom_apply,
    valuationMap_localAbstractPrimeFieldUnit_mod K
      (Module.finrank K L) (Module.finrank_pos),
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
    v_inverseIntegerRingUniformizerFieldUnit]
  simp

/-! ## Canonical norm-residue normalization -/

omit [IsUniformAddGroup L] in
/-- The canonical norm-residue symbol sends the transported abstract prime to
the arithmetic Frobenius class. -/
theorem localArtinMonoidHom_localAbstractPrimeFieldUnit :
    localArtinMonoidHom K L (localAbstractPrimeFieldUnit K) =
      Group.Abelianization.of
        (arithmeticFrobeniusOfUnramifiedValuation K L) := by
  let i := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L
  let D := localResidueDatum K
  let v := localHenselianValuation K
  let hcf := separableClosureUnits_isClassFormation K
  let E := finiteGaloisAbstractExtensionOfEmbedding K L i
  let Kbase := intrinsicFiniteAbstractBase K
  let KR := Kbase.toFiniteResidueAbstractField D
  let hEfinite : Finite ((unramifiedNormalizationAbstractBase K).toSubgroup ⧸
      extensionSubgroup (unramifiedNormalizationAbstractBase K) E.field E.below) :=
    E.finite
  let hKbaseEfinite : Finite (Kbase.field.toSubgroup ⧸
      extensionSubgroup Kbase.field E.field E.below) := by
    exact Finite.of_equiv
      ((unramifiedNormalizationAbstractBase K).toSubgroup ⧸
        extensionSubgroup (unramifiedNormalizationAbstractBase K) E.field E.below)
      (extensionQuotientEquivOfEq
        (K := unramifiedNormalizationAbstractBase K) (L := E.field)
        (K' := Kbase.field) (L' := E.field)
        E.below E.below rfl rfl)
  let hKREfinite : Finite (KR.field.toSubgroup ⧸
      extensionSubgroup KR.field E.field E.below) := by
    exact Finite.of_equiv
      ((unramifiedNormalizationAbstractBase K).toSubgroup ⧸
        extensionSubgroup (unramifiedNormalizationAbstractBase K) E.field E.below)
      (extensionQuotientEquivOfEq
        (K := unramifiedNormalizationAbstractBase K) (L := E.field)
        (K' := KR.field) (L' := E.field)
        E.below E.below rfl rfl)
  let sigma := D.chosenUnramifiedFrobeniusLift KR E.field E.below
  let q := D.unramifiedFrobenius KR E.field E.below
  have hUnramified : E.IsUnramified D := by
    simpa only [D, E, unramifiedNormalizationAbstractBase] using
      finiteGaloisAbstractExtensionOfEmbedding_isUnramified K L i
  let S := D.frobeniusFixedField KR E.field E.below sigma
  let hSB := D.frobeniusFixedField_le
    KR E.field E.below sigma
  let hSBfinite :
      Finite ((unramifiedNormalizationAbstractBase K).toSubgroup ⧸
        extensionSubgroup (unramifiedNormalizationAbstractBase K) S hSB) :=
    D.frobeniusFixedField_finite
      KR E.field E.below sigma
  let hSabsoluteFinite :
      Finite ((baseField (unramifiedNormalizationAbsoluteGalois K)).toSubgroup ⧸
        extensionSubgroup (baseField (unramifiedNormalizationAbsoluteGalois K)) S (le_baseField S)) :=
    D.frobeniusFixedField_absoluteFinite
      Kbase E.field E.below sigma
  let Sfinite : FiniteAbstractField (unramifiedNormalizationAbsoluteGalois K) := ⟨S, hSabsoluteFinite⟩
  let pi : ambientFixedAddSubgroup (unramifiedNormalizationAbsoluteUnits K) S :=
    fixedFieldInclusion (unramifiedNormalizationAbsoluteUnits K) (unramifiedNormalizationAbstractBase K) S hSB
      (v.chosenPrimeElement Kbase)
  have hpi : v.IsPrimeElement Sfinite pi := by
    simpa only [Kbase, KR, sigma, S, hSB, Sfinite, pi] using
      v.unramifiedFrobenius_includedPrime_isPrime
        Kbase E.field E.below hUnramified
  have hnorm :
      relativeNorm (unramifiedNormalizationAbsoluteUnits K) (unramifiedNormalizationAbstractBase K) S hSB pi =
        v.chosenPrimeElement Kbase := by
    simpa only [Kbase, KR, sigma, S, hSB, pi] using
      v.unramifiedFrobenius_primeNorm
        Kbase E.field E.below hUnramified
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  let xNorm : Kˣ :=
    Additive.toMul
      (e.symm (relativeNorm (unramifiedNormalizationAbsoluteUnits K) (unramifiedNormalizationAbstractBase K) S hSB pi))
  have hxNorm :
      e (Additive.ofMul xNorm) =
        relativeNorm (unramifiedNormalizationAbsoluteUnits K) (unramifiedNormalizationAbstractBase K) S hSB pi := by
    exact e.apply_symm_apply _
  have hsymbol :=
    concreteNormResidueSymbolOfEmbedding_apply_primeNorm
      K L i D v hcf q sigma (by rfl) pi hpi xNorm hxNorm
  dsimp only [xNorm] at hsymbol
  have hx :
      Additive.toMul
          (e.symm (relativeNorm (unramifiedNormalizationAbsoluteUnits K) (unramifiedNormalizationAbstractBase K) S hSB pi)) =
        localAbstractPrimeFieldUnit K := by
    rw [hnorm]
    rfl
  change
    concreteNormResidueSymbolOfEmbedding K L i D v hcf
        (Additive.toMul
          (e.symm (relativeNorm (unramifiedNormalizationAbsoluteUnits K) (unramifiedNormalizationAbstractBase K) S hSB pi))) =
      Group.Abelianization.of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q)
    at hsymbol
  rw [hx, ← localArtinMonoidHom_eq_of_embedding K L i] at hsymbol
  have hq :
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q =
        arithmeticFrobeniusOfUnramifiedValuation K L := by
    rw [←
      finiteGaloisAbstractUnramifiedFrobenius_eq_arithmeticFrobenius
        K L i]
    rfl
  rw [hq] at hsymbol
  exact hsymbol

/-! ## Equality with the field-facing unramified reciprocity map -/

/-- On an unramified extension, the inverse of the canonical reciprocity
isomorphism is exactly the field-facing Frobenius-normalized isomorphism. -/
theorem abelianizationEquivNormQuotient_symm_eq_unramifiedLocalReciprocityIso :
    (abelianizationEquivNormQuotient K L).symm =
      unramifiedLocalReciprocityIso K L := by
  let p : NormQuotient K L :=
    normClass K L (localAbstractPrimeFieldUnit K)
  let e :=
    normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure K L
  have hep :
      e p =
        Multiplicative.ofAdd
          (1 : ZMod (Module.finrank K L)) := by
    change e
      (normClass K L (localAbstractPrimeFieldUnit K)) = _
    rw [normClass_localAbstractPrimeFieldUnit_eq_uniformizer
      K L]
    rw [normQuotientUnramifiedValuationEquivZModOfIsIntegralClosure_mk,
      valuationModDegreeMulHom_apply,
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
      v_inverseIntegerRingUniformizerFieldUnit]
    simp
  have hpowers (z : NormQuotient K L) :
      ∃ m : ℤ, p ^ m = z := by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (e z).toAdd
    refine ⟨m, ?_⟩
    apply e.injective
    rw [map_zpow, hep]
    rw [← ofAdd_zsmul]
    apply Multiplicative.ext
    simpa [zsmul_eq_mul] using hm
  have hcanonical :
      (abelianizationEquivNormQuotient K L).symm p =
        Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L) := by
    change localArtinMonoidHom K L (localAbstractPrimeFieldUnit K) = _
    exact localArtinMonoidHom_localAbstractPrimeFieldUnit K L
  have hactual :
      unramifiedLocalReciprocityIso K L p =
        Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L) := by
    change unramifiedLocalReciprocityIso K L
      (normClass K L (localAbstractPrimeFieldUnit K)) =
        _
    rw [normClass_localAbstractPrimeFieldUnit_eq_uniformizer
      K L]
    exact
      unramifiedLocalReciprocityIso_inverseIntegerRingUniformizerFieldUnit
        K L
  apply MulEquiv.ext
  intro z
  obtain ⟨m, rfl⟩ := hpowers z
  rw [map_zpow, map_zpow, hcanonical, hactual]

/-- The canonical local norm-residue symbol is the field-facing unramified
Artin map. -/
theorem localArtinMonoidHom_eq_unramifiedLocalArtinMap :
    localArtinMonoidHom K L =
      unramifiedLocalArtinMap K L := by
  apply MonoidHom.ext
  intro x
  change
    (abelianizationEquivNormQuotient K L).symm (normClass K L x) =
      unramifiedLocalReciprocityIso K L
        (normClass K L x)
  rw [abelianizationEquivNormQuotient_symm_eq_unramifiedLocalReciprocityIso K L]

/-- Frobenius normalization on the chosen inverse prime element. -/
@[simp]
theorem localArtinMonoidHom_inverseIntegerRingUniformizerFieldUnit :
    localArtinMonoidHom K L
        (inverseIntegerRingUniformizerFieldUnit K) =
      Group.Abelianization.of
        (arithmeticFrobeniusOfUnramifiedValuation K L) := by
  rw [localArtinMonoidHom_eq_unramifiedLocalArtinMap K L]
  change
    unramifiedLocalReciprocityIso K L
        (normClass K L
          (inverseIntegerRingUniformizerFieldUnit K)) =
      Group.Abelianization.of
        (arithmeticFrobeniusOfUnramifiedValuation K L)
  exact
    unramifiedLocalReciprocityIso_inverseIntegerRingUniformizerFieldUnit
      K L

/-- Full unramified Artin formula for the canonical local norm-residue symbol. -/
theorem localArtinMonoidHom_eq_frobenius_zpow (x : Kˣ) :
    localArtinMonoidHom K L x =
      (Group.Abelianization.of
        (arithmeticFrobeniusOfUnramifiedValuation K L)) ^
          LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul x) := by
  rw [localArtinMonoidHom_eq_unramifiedLocalArtinMap K L]
  exact unramifiedLocalArtinMap_eq_frobenius_zpow K L x

/-! ## Continuous Frobenius normalization -/

/-- The continuous local Artin map sends every field unit to the topological
class of arithmetic Frobenius raised to its normalized valuation. -/
theorem localArtinMap_eq_frobenius_zpow (x : Kˣ) :
    localArtinMap K L x =
      (topologicalAbelianization_finite_equiv K L
        (Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L))) ^
            LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
              (Additive.ofMul x) := by
  apply (topologicalAbelianization_finite_equiv K L).symm.injective
  rw [map_zpow,
    (topologicalAbelianization_finite_equiv K L).symm_apply_apply]
  change
    (((topologicalAbelianization_finite_equiv K L).symm.toMonoidHom.comp
      (localArtinMap K L).toMonoidHom) x) =
        (Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L)) ^
            LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
              (Additive.ofMul x)
  rw [localArtinMap_toMonoidHom,
    localArtinMonoidHom_eq_frobenius_zpow]

omit [IsUniformAddGroup L] in
/-- The transported canonical abstract prime maps to arithmetic Frobenius in
the topological abelianization. -/
@[simp]
theorem localArtinMap_localAbstractPrimeFieldUnit :
    localArtinMap K L (localAbstractPrimeFieldUnit K) =
      topologicalAbelianization_finite_equiv K L
        (Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L)) := by
  apply (topologicalAbelianization_finite_equiv K L).symm.injective
  rw [(topologicalAbelianization_finite_equiv K L).symm_apply_apply]
  change
    (((topologicalAbelianization_finite_equiv K L).symm.toMonoidHom.comp
      (localArtinMap K L).toMonoidHom) (localAbstractPrimeFieldUnit K)) =
        Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L)
  rw [localArtinMap_toMonoidHom]
  exact localArtinMonoidHom_localAbstractPrimeFieldUnit K L

/-- A chosen inverse DVR uniformizer maps to arithmetic Frobenius. -/
@[simp]
theorem localArtinMap_uniformizer :
    localArtinMap K L (inverseIntegerRingUniformizerFieldUnit K) =
      topologicalAbelianization_finite_equiv K L
        (Group.Abelianization.of
          (arithmeticFrobeniusOfUnramifiedValuation K L)) := by
  rw [localArtinMap_eq_frobenius_zpow,
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
    v_inverseIntegerRingUniformizerFieldUnit, zpow_one]

/-- Elements of normalized valuation zero lie in the kernel of the
unramified local Artin map. -/
theorem localArtinMap_eq_one_of_valuationMap_eq_zero
    (x : Kˣ)
    (hx : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul x) = 0) :
    localArtinMap K L x = 1 := by
  rw [localArtinMap_eq_frobenius_zpow, hx, zpow_zero]

/-- Every valuation-ring unit has trivial unramified Artin symbol. -/
@[simp]
theorem localArtinMap_units_unramified (u : 𝒪[K]ˣ) :
    localArtinMap K L (LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits K u) = 1 := by
  apply localArtinMap_eq_one_of_valuationMap_eq_zero K L
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply,
    LocalFieldTheory.IsNonarchimedeanLocalField.v_integerUnitsToFieldUnits]

end UnramifiedPrimeClass

section AbelianUnramifiedPrimeClass

variable (K L : Type)
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K)
    (ValuativeRel.valuation L)]
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]

/-- The canonical local Artin map for an abelian unramified extension sends
each field unit to actual arithmetic Frobenius raised to its normalized valuation. -/
theorem abelianLocalArtinMonoidHom_eq_frobenius_zpow (x : Kˣ) :
    abelianLocalArtinMonoidHom K L x =
      (arithmeticFrobeniusOfUnramifiedValuation K L) ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul x) := by
  simp only [abelianLocalArtinMonoidHom, MonoidHom.coe_comp,
    Function.comp_apply]
  rw [localArtinMonoidHom_eq_frobenius_zpow K L x, map_zpow]
  exact
    congrArg
      (fun σ : Gal(L / K) =>
        σ ^ LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul x))
      ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm_apply_apply
        (arithmeticFrobeniusOfUnramifiedValuation K L))

end AbelianUnramifiedPrimeClass

end LocalClassFieldTheory

namespace ClassFieldTheory

open scoped ValuativeRel

/-- The canonical Artin map of an abelian unramified local extension is
arithmetic Frobenius raised to the normalized valuation. -/
theorem finiteAbelianLocalArtinMap_eq_frobenius_zpow
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (x : Kˣ) :
    LocalClassFieldTheory.abelianLocalArtinMap K L x =
      (LocalFieldTheory.arithmeticFrobeniusOfUnramifiedValuation K L) ^
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul x) := by
  calc
    LocalClassFieldTheory.abelianLocalArtinMap K L x =
        LocalClassFieldTheory.abelianLocalArtinMonoidHom K L x :=
      DFunLike.congr_fun
        (LocalClassFieldTheory.abelianLocalArtinMap_toMonoidHom K L) x
    _ = _ :=
      LocalClassFieldTheory.abelianLocalArtinMonoidHom_eq_frobenius_zpow K L x

/-- Every element of normalized valuation one maps to arithmetic Frobenius;
there is no further choice of an Artin map at this finite level. -/
theorem finiteAbelianLocalArtinMap_uniformizer
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (π : Kˣ)
    (hπ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul π) = 1) :
    LocalClassFieldTheory.abelianLocalArtinMap K L π =
      LocalFieldTheory.arithmeticFrobeniusOfUnramifiedValuation K L := by
  rw [finiteAbelianLocalArtinMap_eq_frobenius_zpow K L π, hπ, zpow_one]

/-- At an inverse uniformizer, the normalized local Artin automorphism acts
on the residue field by the arithmetic `q`-power Frobenius. This states the
normalization through the reduction of integral elements, without exposing
the implementation's chosen residue-field automorphism in the conclusion. -/
theorem finiteAbelianLocalArtinMap_inverseUniformizer_residue_pow
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (π : Kˣ)
    (hπ : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul π) = 1)
    (x : 𝒪[L]) :
    ∃ z : 𝒪[L],
      (z : L) = (LocalClassFieldTheory.abelianLocalArtinMap K L π) (x : L) ∧
        IsLocalRing.residue 𝒪[L] z =
          (IsLocalRing.residue 𝒪[L] x) ^ Nat.card 𝓀[K] := by
  let σ : Gal(L / K) := LocalClassFieldTheory.abelianLocalArtinMap K L π
  let z : 𝒪[L] :=
    LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x
  refine ⟨z, ?_, ?_⟩
  · exact
      LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure_apply
        K L σ x
  · have hres :=
      (LocalFieldTheory.galoisGroupResidueFieldEquivOfIsIntegralClosure_residue
        K L σ x).symm
    change
      IsLocalRing.residue 𝒪[L] z =
        LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure K L σ
          (IsLocalRing.residue 𝒪[L] x) at hres
    rw [show σ =
      LocalFieldTheory.arithmeticFrobeniusOfUnramifiedValuation K L from
        finiteAbelianLocalArtinMap_uniformizer K L π hπ] at hres
    exact hres.trans
      (LocalFieldTheory.galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply
        K L (IsLocalRing.residue 𝒪[L] x))

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UnramifiedResidueUniqueness
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Uniqueness of arithmetic Frobenius from its residue action

For an unramified finite abelian extension, the arithmetic `q`-power action
on residues determines the Galois automorphism uniquely.  The canonical local
Artin map takes an inverse uniformizer to this automorphism.
-/

open scoped ValuativeRel

noncomputable section

namespace ClassFieldTheory

variable (K L : Type)
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K)
    (ValuativeRel.valuation L)]
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]

 noncomputable instance : IsIntegralClosure 𝒪[L] 𝒪[K] L :=
  LocalFieldTheory.localCompleteDVF_integerRing_isIntegralClosure K L

 noncomputable instance : Module.Finite 𝒪[K] 𝒪[L] :=
  LocalFieldTheory.localCompleteDVF_integerRing_moduleFinite K L

/-- The residue `q`-power action characterizes the canonical local Artin
image of an inverse uniformizer in an unramified finite abelian extension. -/
theorem finiteAbelianLocalArtinMap_inverseUniformizer_residue_pow_iff
    (π : 𝒪[K])
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K))
    (σ : L ≃ₐ[K] L) :
    (∀ x : 𝒪[L],
      ∃ z : 𝒪[L],
        (z : L) = σ (x : L) ∧
          IsLocalRing.residue 𝒪[L] z =
            (IsLocalRing.residue 𝒪[L] x) ^ Nat.card 𝓀[K]) ↔
      σ = LocalClassFieldTheory.abelianLocalArtinMap K L
        ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) := by
  let u : Kˣ := (Units.mk0 (π : K) hπ.ne_zero)⁻¹
  have hvalUnit :
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul (Units.mk0 (π : K) hπ.ne_zero)) = -1 :=
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_uniformizerFieldUnit
      K π hπ
  have hval :
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul u) = 1 := by
    calc
      _ = -LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul (Units.mk0 (π : K) hπ.ne_zero)) := by
            change
              LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
                  (-(Additive.ofMul (Units.mk0 (π : K) hπ.ne_zero))) = _
            exact
              LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_neg
                K (Additive.ofMul (Units.mk0 (π : K) hπ.ne_zero))
      _ = 1 := by rw [hvalUnit]; norm_num
  have hArtin (x : 𝒪[L]) :=
    finiteAbelianLocalArtinMap_inverseUniformizer_residue_pow K L u hval x
  constructor
  · intro hσ
    apply LocalFieldTheory.galoisGroupResidueAlgEquivHomOfIsIntegralClosure_injective_of_unramifiedValuation
      K L
    apply AlgEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨zσ, hzσ, hresσ⟩ := hσ x
    obtain ⟨za, hza, hresa⟩ := hArtin x
    have hzσ' :
        LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure
          K L σ x = zσ := by
      apply Subtype.ext
      exact (LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure_apply
        K L σ x).trans hzσ.symm
    have hza' :
        LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure
          K L (LocalClassFieldTheory.abelianLocalArtinMap K L u) x = za := by
      apply Subtype.ext
      exact (LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure_apply
        K L (LocalClassFieldTheory.abelianLocalArtinMap K L u) x).trans hza.symm
    change IsLocalRing.residue 𝒪[L]
        (LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure
          K L σ x) =
      IsLocalRing.residue 𝒪[L]
        (LocalFieldTheory.galoisGroupIntegerRingEquivOfIsIntegralClosure
          K L (LocalClassFieldTheory.abelianLocalArtinMap K L u) x)
    rw [hzσ', hza']
    exact hresσ.trans hresa.symm
  · intro hσ
    subst σ
    exact hArtin

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.UnramifiedNormalization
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
# Unramified normalization of the chosen finite-place Artin map

The chosen order-one input has normalized local valuation `-1` in the
geometric finite-place construction. Its local Artin image is therefore
inverse arithmetic Frobenius in the actual chosen completion.
-/

open scoped Classical NumberField ValuativeRel
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations LocalFieldTheory

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [hKLfinite : FiniteDimensional K L] [IsAbelianGalois K L]

/-- Arithmetic Frobenius of the actual chosen unramified local extension. -/
noncomputable def chosenFinitePlaceLocalArithmeticFrobenius
    (v : HeightOneSpectrum (𝓞 K))
    (hunram : ChosenFinitePlaceIsUnramified (K := K) (L := L) v) :
    ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v ≃ₐ[
      ChosenFinitePlaceBaseCompletion (K := K) v]
      ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v := by
  let C := ChosenFinitePlaceBaseCompletion (K := K) v
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  letI : IsGalois C E :=
    chosenFinitePlaceLocalizedIsGalois (K := K) (L := L) v
  letI : Valuation.HasExtension
      (ValuativeRel.valuation C) (ValuativeRel.valuation E) :=
    chosenFinitePlaceLocalizedValuationHasExtension (K := K) (L := L) v
  letI : IsIntegralClosure 𝒪[E] 𝒪[C] E :=
    chosenFinitePlaceLocalizedIsIntegralClosure (K := K) (L := L) v
  letI : Module.Finite 𝒪[C] 𝒪[E] :=
    chosenFinitePlaceLocalizedIntegerModuleFinite (K := K) (L := L) v
  letI : IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      C E := hunram
  exact arithmeticFrobeniusOfUnramifiedValuation C E

/-- At an unramified chosen finite place, the chosen geometric local Artin
symbol of the order-one section is inverse arithmetic Frobenius. -/
theorem chosenFinitePlaceLocalArtin_eq_arithmeticFrobenius_inv_of_unramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram : ChosenFinitePlaceIsUnramified (K := K) (L := L) v) :
    finitePlaceLocalArtinMonoidHom (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v)
        (FiniteIdeleGroup.chosenLocalOrderSection v 1) =
      (chosenFinitePlaceLocalArithmeticFrobenius
        (K := K) (L := L) v hunram)⁻¹ := by
  let w := chosenFinitePlaceExtension (L := L) v
  let C := ChosenFinitePlaceBaseCompletion (K := K) v
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let x : (v.adicCompletion K)ˣ :=
    FiniteIdeleGroup.chosenLocalOrderSection v 1
  let : Algebra C E := finitePlaceLocalArtinLocalizedAlgebra v w
  let : FiniteDimensional C E := finitePlaceLocalArtinFiniteDimensional v w
  let : IsAbelianGalois C E :=
    finitePlaceLocalArtinIsAbelianGalois v w hKLfinite
  let : ValuativeRel C := finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let : IsIntegralClosure 𝒪[E] 𝒪[C] E :=
    chosenFinitePlaceLocalizedIsIntegralClosure (K := K) (L := L) v
  let : Module.Finite 𝒪[C] 𝒪[E] :=
    chosenFinitePlaceLocalizedIntegerModuleFinite (K := K) (L := L) v
  let : IsNonarchimedeanLocalField.IsUnramifiedValuedExtension C E := hunram
  have hval :
      IsNonarchimedeanLocalField.valuationMap C
        (Additive.ofMul (finitePlaceLocalArtinInput v x)) = -1 :=
    finitePlaceLocalArtinInput_chosenLocalOrderSection_valuationMap v
  have hfrob :=
    LocalClassFieldTheory.abelianLocalArtinMonoidHom_eq_frobenius_zpow
      C E (finitePlaceLocalArtinInput v x)
  have hnorm :
      LocalClassFieldTheory.abelianLocalArtinMonoidHom C E
          (finitePlaceLocalArtinInput v x) =
        (arithmeticFrobeniusOfUnramifiedValuation C E)⁻¹ := by
    simpa only [hval, zpow_neg_one] using hfrob
  calc
    finitePlaceLocalArtinMonoidHom (K := K) (L := L) v w x =
        LocalClassFieldTheory.abelianLocalArtinMonoidHom C E
          (finitePlaceLocalArtinInput v x) := by
      rfl
    _ = (chosenFinitePlaceLocalArithmeticFrobenius
          (K := K) (L := L) v hunram)⁻¹ := by
      exact hnorm

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.All
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.SemilinearNaturality
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Semilinear naturality of finite local reciprocity

The actual finite local Artin map is natural when both the base local field
and the finite abelian extension are replaced by compatible field
equivalences.  The proof realizes the base equivalence as a degree-one
vertical extension and applies the genuine norm--restriction theorem.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory
open scoped ValuativeRel

/-- A base-field equivalence preserves the chosen valuations.  Keeping the
transported `Algebra` structure behind this opaque predicate prevents every
consumer of semilinear Artin naturality from storing a dependent `letI` in
its public theorem type. -/
def SemilinearValuationCompatible
    (K K' : Type)
    [Field K] [ValuativeRel K]
    [Field K'] [ValuativeRel K']
    (eK : K ≃+* K') : Prop :=
  letI : Algebra K K' := eK.toRingHom.toAlgebra
  (ValuativeRel.valuation K).HasExtension
    (ValuativeRel.valuation K')

/-- A certificate that an extension-field equivalence restricts to the
specified base-field equivalence.  Its generic head is cheap to expose in
public APIs even when the concrete algebra towers are large. -/
structure SemilinearBaseCompatible
    (K K' L L' : Type)
    [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L') : Prop where
  /-- The extension equivalence agrees with the base equivalence. -/
  commutes : ∀ x : K,
    eL (algebraMap K L x) =
      algebraMap K' L' (eK x)

/-- Conjugation of relative Galois groups by compatible equivalences of the
base and extension fields.  Compatibility is semilinear: `eL` restricts to
`eK` on the base field. -/
noncomputable def semilinearGaloisGroupCongr
    (K K' L L' : Type)
    [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x)) :
    Gal(L / K) ≃* Gal(L' / K') := by
  let conjugate (σ : Gal(L / K)) :
      Gal(L' / K') :=
    AlgEquiv.ofRingEquiv
      (f := eL.symm.trans (σ.toRingEquiv.trans eL))
      (fun x => by
        change
          eL (σ (eL.symm (algebraMap K' L' x))) =
            algebraMap K' L' x
        have hpre :
            eL.symm (algebraMap K' L' x) =
              algebraMap K L (eK.symm x) := by
          apply eL.injective
          rw [eL.apply_symm_apply, hcomm, eK.apply_symm_apply]
        rw [hpre, σ.commutes, hcomm, eK.apply_symm_apply])
  let unconjugate (τ : Gal(L' / K')) :
      Gal(L / K) :=
    AlgEquiv.ofRingEquiv
      (f := eL.trans (τ.toRingEquiv.trans eL.symm))
      (fun x => by
        change
          eL.symm (τ (eL (algebraMap K L x))) =
            algebraMap K L x
        rw [hcomm, τ.commutes, ← hcomm,
          eL.symm_apply_apply])
  refine
    { toFun := conjugate
      invFun := unconjugate
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro σ
    apply AlgEquiv.ext
    intro x
    simp [conjugate, unconjugate]
  · intro τ
    apply AlgEquiv.ext
    intro x
    simp [conjugate, unconjugate]
  · intro σ τ
    apply AlgEquiv.ext
    intro x
    simp [conjugate, AlgEquiv.mul_apply]

/-- Semilinear conjugation intertwines the two actions through the target
field equivalence. -/
@[simp]
theorem semilinearGaloisGroupCongr_apply_equiv
    (K K' L L' : Type)
    [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (σ : Gal(L / K)) (x : L) :
    semilinearGaloisGroupCongr K K' L L' eK eL hcomm σ (eL x) =
      eL (σ x) := by
  change eL (σ (eL.symm (eL x))) = eL (σ x)
  rw [eL.symm_apply_apply]

/-- Evaluate certified semilinear conjugation on an element of the extension
field. -/
theorem SemilinearBaseCompatible.conjugation_apply
    {K K' L L' : Type}
    [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    {eK : K ≃+* K'} {eL : L ≃+* L'}
    (h : SemilinearBaseCompatible K K' L L' eK eL)
    (sigma : Gal(L / K)) (x : L) :
    semilinearGaloisGroupCongr
        K K' L L' eK eL h.commutes sigma (eL x) =
      eL (sigma x) :=
  semilinearGaloisGroupCongr_apply_equiv
    K K' L L' eK eL h.commutes sigma x

/-- The actual finite abelian local Artin map commutes with simultaneous
semilinear equivalences of the base local field and the target extension.

The valuation-extension condition says that the local-field valuation on
`K'`, pulled back through `eK`, is the valuation on `K`.  It is the genuine
valued-field compatibility needed by norm--restriction, rather than an
assumption of the desired Artin equality. -/
theorem abelianLocalArtinMonoidHom_semilinear_conjugation
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (hExt : SemilinearValuationCompatible K K' eK) :
    (semilinearGaloisGroupCongr K K' L L' eK eL hcomm).toMonoidHom.comp
        (abelianLocalArtinMonoidHom K L) =
      (abelianLocalArtinMonoidHom K' L').comp
        (Units.map eK.toMonoidHom) := by
  let : Algebra K K' := eK.toRingHom.toAlgebra
  change
    (ValuativeRel.valuation K).HasExtension
      (ValuativeRel.valuation K') at hExt
  let : Algebra K L' :=
    ((algebraMap K' L').comp eK.toRingHom).toAlgebra
  let : Algebra L L' := eL.toRingHom.toAlgebra
  let : IsScalarTower K K' L' :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K L L' :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (hcomm x).symm)
  let eKAlg : K ≃ₐ[K] K' :=
    { eK with
      commutes' := fun _ => rfl }
  let : FiniteDimensional K K' :=
    FiniteDimensional.of_surjective
      eKAlg.toLinearMap eKAlg.surjective
  let : Algebra.IsSeparable K K' :=
    AlgEquiv.Algebra.isSeparable eKAlg
  let :
      (ValuativeRel.valuation K).HasExtension
        (ValuativeRel.valuation K') :=
    hExt
  let conjugation :=
    semilinearGaloisGroupCongr K K' L L' eK eL hcomm
  let restriction :
      Gal(L' / K') →* Gal(L / K) :=
    (AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K)
  have hrestriction (τ : Gal(L' / K')) :
      restriction τ = conjugation.symm τ := by
    apply AlgEquiv.ext
    intro x
    apply eL.injective
    calc
      eL (restriction τ x) =
          τ (eL x) := by
        exact
          AlgEquiv.restrictNormal_commutes
            ((AlgEquiv.restrictScalarsHom K) τ) L x
      _ = eL (conjugation.symm τ x) := by
        simp [conjugation, semilinearGaloisGroupCongr]
  have hnorm (a : Kˣ) :
      normUnits K K' (Units.map eK.toMonoidHom a) = a := by
    apply Units.ext
    change Algebra.norm K (eK (a : K)) = (a : K)
    have hnorm :=
      normUnits_mapEquiv
        K K K K'
        (RingEquiv.refl K) eK
        (by
          apply RingHom.ext
          intro x
          rfl)
        a
    simpa [normUnits_apply_coe, Units.coe_mapEquiv, Algebra.norm_self] using
      congrArg Units.val hnorm
  have hnaturality :=
    abelianLocalArtinMonoidHom_norm_restriction K K' L L'
  apply MonoidHom.ext
  intro a
  have hpoint :=
    DFunLike.congr_fun hnaturality
      (Units.map eK.toMonoidHom a)
  change
    restriction
        (abelianLocalArtinMonoidHom K' L'
          (Units.map eK.toMonoidHom a)) =
      abelianLocalArtinMonoidHom K L
        (normUnits K K' (Units.map eK.toMonoidHom a)) at hpoint
  rw [hrestriction, hnorm] at hpoint
  change
    conjugation (abelianLocalArtinMonoidHom K L a) =
      abelianLocalArtinMonoidHom K' L'
        (Units.map eK.toMonoidHom a)
  calc
    conjugation (abelianLocalArtinMonoidHom K L a) =
        conjugation
          (conjugation.symm
            (abelianLocalArtinMonoidHom K' L'
              (Units.map eK.toMonoidHom a))) :=
      congrArg conjugation hpoint.symm
    _ =
        abelianLocalArtinMonoidHom K' L'
          (Units.map eK.toMonoidHom a) :=
      conjugation.apply_symm_apply _

/-- Pointwise Galois-automorphism form of semilinear naturality for the
abelian local Artin map.  Concrete consumers should use this opaque generic
boundary instead of specializing `DFunLike.congr_fun` to a large dependent
local-field instance tower. -/
theorem abelianLocalArtinMonoidHom_semilinear_conjugation_apply
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) = algebraMap K' L' (eK x))
    (hExt : SemilinearValuationCompatible K K' eK)
    (u : Kˣ) :
    semilinearGaloisGroupCongr K K' L L' eK eL hcomm
        (abelianLocalArtinMonoidHom K L u) =
      abelianLocalArtinMonoidHom K' L'
        (Units.map eK.toMonoidHom u) :=
  DFunLike.congr_fun
    (abelianLocalArtinMonoidHom_semilinear_conjugation
      K K' L L' eK eL hcomm hExt) u

/-- Triviality transports backwards through a semilinear equivalence of local
Artin data.  Keeping the injectivity calculation generic prevents concrete
finite-place instance towers from entering consumer proof terms. -/
theorem abelianLocalArtinMonoidHom_eq_one_of_semilinear
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) = algebraMap K' L' (eK x))
    (hExt : SemilinearValuationCompatible K K' eK)
    (u : Kˣ)
    (htrivial :
      abelianLocalArtinMonoidHom K' L'
          (Units.map eK.toMonoidHom u) = 1) :
    abelianLocalArtinMonoidHom K L u = 1 := by
  let conjugation :=
    semilinearGaloisGroupCongr K K' L L' eK eL hcomm
  apply conjugation.injective
  calc
    conjugation (abelianLocalArtinMonoidHom K L u) =
        abelianLocalArtinMonoidHom K' L'
          (Units.map eK.toMonoidHom u) :=
      abelianLocalArtinMonoidHom_semilinear_conjugation_apply
        K K' L L' eK eL hcomm hExt u
    _ = 1 := htrivial
    _ = conjugation 1 := (map_one conjugation).symm

/-- Pointwise form of semilinear naturality for the abelian local Artin map.

This theorem keeps the equality of Galois automorphisms and its dependent
instance tower behind an opaque generic boundary.  Concrete consumers can
transport the action on one element without specializing and then reducing
the full monoid-hom equality. -/
theorem abelianLocalArtinMonoidHom_semilinear_action
    (K K' L L' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    [Field L] [Field L']
    [Algebra K L] [Algebra K' L']
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [FiniteDimensional K' L'] [IsAbelianGalois K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K,
      eL (algebraMap K L x) =
        algebraMap K' L' (eK x))
    (hExt : SemilinearValuationCompatible K K' eK)
    (u : Kˣ) (z : L) :
    eL (abelianLocalArtinMonoidHom K L u z) =
      abelianLocalArtinMonoidHom K' L'
        (Units.map eK.toMonoidHom u) (eL z) := by
  have hArtin :=
    DFunLike.congr_fun
      (abelianLocalArtinMonoidHom_semilinear_conjugation
        K K' L L' eK eL hcomm hExt) u
  calc
    eL (abelianLocalArtinMonoidHom K L u z) =
        semilinearGaloisGroupCongr
          K K' L L' eK eL hcomm
          (abelianLocalArtinMonoidHom K L u) (eL z) :=
      (semilinearGaloisGroupCongr_apply_equiv
        K K' L L' eK eL hcomm
        (abelianLocalArtinMonoidHom K L u) z).symm
    _ = abelianLocalArtinMonoidHom K' L'
          (Units.map eK.toMonoidHom u) (eL z) :=
      congrArg (fun sigma : Gal(L' / K') => sigma (eL z)) hArtin

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ValuationSemilinear
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
/-!
# The selected separable valuation under a semilinear equivalence

The base valuation certificate supplies the pullback on base elements.
Henselian uniqueness then identifies the selected valuation rings on the
separable closures; no equality of the extension valuations is assumed.
-/

noncomputable section

namespace ClassFieldTower.Martinet.Shafarevich

open LocalClassFieldTheory LocalFieldTheory

/-- Valuation-compatible base and closure equivalences preserve the selected
valuation subrings used to define local residue degree. -/
theorem localSeparableValuationSubring_comap_semilinear
    (K K' : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
    (c : K ≃+* K') (e : SeparableClosure K ≃+* SeparableClosure K')
    (he : ∀ x : K, e (algebraMap K (SeparableClosure K) x) =
      algebraMap K' (SeparableClosure K') (c x))
    (hc : SemilinearValuationCompatible K K' c) :
    localSeparableValuationSubring K =
      (localSeparableValuationSubring K').comap e.toRingHom := by
  let _ : Algebra K K' := c.toRingHom.toAlgebra
  let _ : (ValuativeRel.valuation K).HasExtension (ValuativeRel.valuation K') := hc
  let B := (localSeparableValuationSubring K').comap e.toRingHom
  let _ : (localCompleteDVF K).valuation.HasExtension B.valuation := by
    apply ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change e (algebraMap K (SeparableClosure K) x) ∈ localSeparableValuationSubring K' ↔
      x ∈ (localCompleteDVF K).valuation.valuationSubring
    rw [he, localSeparableValuationSubring_pullback]
    exact Valuation.HasExtension.val_map_le_one_iff
      (ValuativeRel.valuation K) (ValuativeRel.valuation K') x
  exact localSeparableValuationSubring_eq_of_hasExtension K B

end ClassFieldTower.Martinet.Shafarevich

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Conductor
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Conductors of finite abelian local extensions

For a finite abelian extension `L / K`, define its conductor exponent as the
least `n ≥ 0` for which the `n`-th principal-unit group of
`K` lies in the norm subgroup.  The conductor itself is the corresponding
power of the maximal ideal of the valuation ring of `K`.

The existence of this least exponent is not an extra hypothesis here.  It
follows from openness of the norm subgroup of the actual finite extension and
the principal-unit neighbourhood basis.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory

/-- The field-level principal-unit filtration is antitone in its exponent. -/
theorem fieldPrincipalUnits_antitone
    (K : Type) [Field K] [ValuativeRel K]
    {m n : ℕ} (hmn : m ≤ n) :
    LocalFieldTheory.fieldPrincipalUnits K n ≤ LocalFieldTheory.fieldPrincipalUnits K m :=
  Subgroup.map_mono (principalUnits_antitone K hmn)

/-- For an actual finite abelian local extension, some principal-unit group
is contained in its norm subgroup. This supplies the least conductor
exponent. -/
theorem exists_fieldPrincipalUnits_le_normSubgroup
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ n : ℕ, LocalFieldTheory.fieldPrincipalUnits K n ≤ localNormSubgroup K L := by
  obtain ⟨n, _hn, hle⟩ :=
    LocalFieldTheory.exists_fieldPrincipalUnits_le_of_isOpen K (localNormSubgroup K L)
      (LocalClassFieldTheory.localNormSubgroup_isOpen K L)
  exact ⟨n, hle⟩

/-- The least principal-unit depth contained in the norm subgroup of the
finite abelian extension `L / K`. -/
def localConductorExponent
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ℕ := by
  classical
  exact Nat.find (exists_fieldPrincipalUnits_le_normSubgroup K L)

/-- The principal-unit group at the conductor exponent is contained in the
norm subgroup. -/
theorem localConductorExponent_spec
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    LocalFieldTheory.fieldPrincipalUnits K (localConductorExponent K L) ≤
      localNormSubgroup K L := by
  classical
  exact Nat.find_spec (exists_fieldPrincipalUnits_le_normSubgroup K L)

/-- Minimality of the conductor exponent. -/
theorem localConductorExponent_min
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {n : ℕ} (hn : LocalFieldTheory.fieldPrincipalUnits K n ≤ localNormSubgroup K L) :
    localConductorExponent K L ≤ n := by
  classical
  exact Nat.find_min' (exists_fieldPrincipalUnits_le_normSubgroup K L) hn

/-- A depth contains the conductor depth exactly when its principal units are
already norms.  This records both the defining property and its minimality. -/
theorem localConductorExponent_le_iff
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ) :
    localConductorExponent K L ≤ n ↔
      LocalFieldTheory.fieldPrincipalUnits K n ≤ localNormSubgroup K L := by
  constructor
  · intro hn
    exact (fieldPrincipalUnits_antitone K hn).trans
      (localConductorExponent_spec K L)
  · exact localConductorExponent_min K L

/-- The conductor ideal `p_K ^ n`, where `n` is the least principal-unit
depth contained in the norm subgroup. -/
def localConductorIdeal
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Ideal 𝒪[K] :=
  𝓂[K] ^ localConductorExponent K L

/-- The conductor exponent is zero exactly when the whole unit group
`U_K = U_K^(0)` is contained in the norm subgroup. -/
theorem localConductorExponent_eq_zero_iff
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    localConductorExponent K L = 0 ↔
      LocalFieldTheory.fieldPrincipalUnits K 0 ≤ localNormSubgroup K L := by
  simpa using (localConductorExponent_le_iff K L 0)

/-- The conductor ideal is `1` exactly when its exponent is zero. -/
theorem localConductorIdeal_eq_one_iff_exponent_eq_zero
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    localConductorIdeal K L = 1 ↔ localConductorExponent K L = 0 := by
  simp [localConductorIdeal, Ideal.pow_eq_top_iff,
    (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).ne_top]

/-- The conductor-one criterion stated directly in terms of the norm subgroup
and `U_K = U_K^(0)`. -/
theorem localConductorIdeal_eq_one_iff
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    localConductorIdeal K L = 1 ↔
      LocalFieldTheory.fieldPrincipalUnits K 0 ≤ localNormSubgroup K L :=
  (localConductorIdeal_eq_one_iff_exponent_eq_zero K L).trans
    (localConductorExponent_eq_zero_iff K L)

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.UnramifiedConductor
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Conductors and unramified extensions

For an unramified finite abelian extension, normalized valuation identifies
the norm subgroup and shows that all base-field units are norms. Hence its
conductor ideal is `1`.

Conversely, conductor one identifies the norm quotient order with the residue
degree. Finite local reciprocity and the degree formula then force the
ramification index to be one.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel IsMulCommutative
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

theorem normQuotientFiniteOfIsAbelianGalois
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    Finite (NormQuotient K L) := by
  exact Finite.of_equiv Gal(L / K)
    ((Group.Abelianization.equivOfComm (H := Gal(L / K))).trans
      (abelianizationEquivNormQuotient K L)).toEquiv

/-- If every base integer unit is a norm, the actual norm quotient is the
cyclic quotient of the normalized value group by the residue degree.

This value-group comparison uses the separable norm-valuation formula for its
residue degree; no unramifiedness assumption is made here. -/
noncomputable def
    chosenNormQuotientEquivZModResidueFinrank_of_fieldPrincipalUnits_zero_le
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (hU : LocalFieldTheory.fieldPrincipalUnits K 0 ≤ localNormSubgroup K L) :
    NormQuotient K L ≃*
      Multiplicative
        (ZMod
          (@Module.finrank 𝓀[K] 𝓀[L] _ _
            (IsLocalRing.ResidueField.instModule
              (R := 𝒪[K])
              (S := 𝒪[L])))) := by
  let vK := multiplicativeIntegerValuation K
  let vL := multiplicativeIntegerValuation L
  let ϖK := Classical.choose (multiplicativeIntegerValuation_exists_uniformizer K)
  have hϖK := Classical.choose_spec (multiplicativeIntegerValuation_exists_uniformizer K)
  let ϖL := Classical.choose (multiplicativeIntegerValuation_exists_uniformizer L)
  have hϖL := Classical.choose_spec (multiplicativeIntegerValuation_exists_uniformizer L)
  have hformula :
      ∀ x : Lˣ,
        vK.val (LocalFieldTheory.normUnits K L x) =
          (@Module.finrank 𝓀[K] 𝓀[L] _ _
            (IsLocalRing.ResidueField.instModule
              (R := 𝒪[K])
              (S := 𝒪[L])) : ℤ) * vL.val x := by
    intro x
    simpa [vK, vL, multiplicativeIntegerValuation] using
      (v_normUnits_eq_residue_finrank_mul_of_isGalois K L x)
  have hzero :
      vK.zeroSubgroup ≤ LocalFieldTheory.DiscreteValuationField.fieldNormSubgroup K L := by
    intro x hx
    have hxval : valuationMap K (Additive.ofMul x) = 0 := by
      change vK.val x = 0 at hx
      simpa [vK, multiplicativeIntegerValuation,
        valuationMap_apply] using hx
    obtain ⟨u, hu⟩ :=
      (integerUnitsToFieldUnits_mem_range_iff_valuationMap_eq_zero K x).2 hxval
    have hxU : x ∈ LocalFieldTheory.fieldPrincipalUnits K 0 := by
      rw [← hu]
      exact ⟨u, by simp, rfl⟩
    have hxnorm := hU hxU
    simpa [LocalFieldTheory.DiscreteValuationField.fieldNormSubgroup,
      localNormSubgroup] using hxnorm
  have hsub : localNormSubgroup K L =
      LocalFieldTheory.DiscreteValuationField.fieldNormSubgroup K L := by
    rfl
  exact (normQuotientEquivOfSubgroupEq K L
      (LocalFieldTheory.DiscreteValuationField.fieldNormSubgroup K L) hsub).trans
    (LocalFieldTheory.DiscreteValuationField.fieldNormQuotientEquivZMod
      K L vK vL
        (@Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])))
        hformula hϖK hϖL hzero)

/-- Finite local reciprocity gives the order of the norm quotient in a finite
abelian extension: it is the field degree. -/
theorem card_normQuotient_eq_finrank_of_isAbelianGalois
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    letI : Finite (NormQuotient K L) :=
      normQuotientFiniteOfIsAbelianGalois K L
    Nat.card (NormQuotient K L) = Module.finrank K L := by
  let : Finite (NormQuotient K L) :=
    normQuotientFiniteOfIsAbelianGalois K L
  let : Finite (Group.Abelianization Gal(L / K)) :=
    Finite.of_equiv Gal(L / K)
      (Group.Abelianization.equivOfComm (H := Gal(L / K))).toEquiv
  calc
    Nat.card (NormQuotient K L) =
        Nat.card (Group.Abelianization Gal(L / K)) :=
      Nat.card_congr (abelianizationEquivNormQuotient K L).toEquiv.symm
    _ = Nat.card Gal(L / K) :=
      Nat.card_congr (Group.Abelianization.equivOfComm
        (H := Gal(L / K))).toEquiv.symm
    _ = Module.finrank K L := galoisGroup_card_eq_finrank K L

/-- In an actual finite unramified abelian extension, every base-field
integer unit lies in the field-norm subgroup. -/
theorem fieldPrincipalUnits_zero_le_normSubgroup_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    LocalFieldTheory.fieldPrincipalUnits K 0 ≤ localNormSubgroup K L := by
  rw [normSubgroup_eq_unramifiedNormSubgroup_of_isIntegralClosure K L]
  rintro x ⟨u, _hu, rfl⟩
  apply (mem_unramifiedNormSubgroup_iff K (Module.finrank K L) _).2
  rw [valuationMap_apply, v_integerUnitsToFieldUnits]
  exact dvd_zero _

/-- An unramified finite abelian extension has conductor exponent zero. -/
theorem localConductorExponent_eq_zero_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    localConductorExponent K L = 0 := by
  exact (localConductorExponent_eq_zero_iff K L).2
    (fieldPrincipalUnits_zero_le_normSubgroup_of_unramifiedValuation K L)

/-- An unramified finite abelian extension has conductor ideal `1`. -/
theorem localConductorIdeal_eq_one_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    localConductorIdeal K L = 1 := by
  exact (localConductorIdeal_eq_one_iff_exponent_eq_zero K L).2
    (localConductorExponent_eq_zero_of_unramifiedValuation K L)

/-- A finite abelian extension whose conductor ideal is `1` is unramified.

The proof compares two computations of the actual norm quotient.  Its order
is the residue degree by the norm-valuation formula and the conductor-one
unit inclusion, while finite local reciprocity gives the field degree.
Cancelling the positive residue degree gives ramification index one. -/
theorem isFiniteUnramifiedValuationExtension_of_localConductorIdeal_eq_one
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    (hcond : localConductorIdeal K L = 1) :
    LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L := by
  have hU : LocalFieldTheory.fieldPrincipalUnits K 0 ≤ localNormSubgroup K L :=
    (localConductorIdeal_eq_one_iff K L).1 hcond
  let hequiv :=
    chosenNormQuotientEquivZModResidueFinrank_of_fieldPrincipalUnits_zero_le
      K L hU
  let : Finite (NormQuotient K L) :=
    normQuotientFiniteOfIsAbelianGalois K L
  have hcardResidue :
      Nat.card (NormQuotient K L) =
        @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])) := by
    rw [Nat.card_congr hequiv.toEquiv]
    exact Nat.card_zmod
      (@Module.finrank 𝓀[K] 𝓀[L] _ _
        (IsLocalRing.ResidueField.instModule
          (R := 𝒪[K])
          (S := 𝒪[L])))
  have hcardDegree :
      Nat.card (NormQuotient K L) = Module.finrank K L :=
    card_normQuotient_eq_finrank_of_isAbelianGalois K L
  have hDegreeEqResidue :
      Module.finrank K L =
        @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])) :=
    hcardDegree.symm.trans hcardResidue
  have hdegree :=
    maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank_of_isIntegralClosure
      K L
  have hp : (𝓂[K] : Ideal 𝒪[K]) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (IsLocalRing.maximalIdeal.isMaximal 𝒪[K])
      (IsDiscreteValuationRing.not_isField 𝒪[K])
  have hdegreeNew :
      (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] *
          @Module.finrank 𝓀[K] 𝓀[L] _ _
            (IsLocalRing.ResidueField.instModule
              (R := 𝒪[K])
              (S := 𝒪[L])) =
        Module.finrank K L := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hp]
    exact hdegree
  have hfpos :
      0 < @Module.finrank 𝓀[K] 𝓀[L] _ _
        (IsLocalRing.ResidueField.instModule
          (R := 𝒪[K])
          (S := 𝒪[L])) :=
    Module.finrank_pos
  have hcancel :
      (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] *
        @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])) =
          1 * @Module.finrank 𝓀[K] 𝓀[L] _ _
            (IsLocalRing.ResidueField.instModule
              (R := 𝒪[K])
              (S := 𝒪[L])) := by
    calc
      _ = Module.finrank K L := hdegreeNew
      _ = @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])) := hDegreeEqResidue
      _ = 1 * @Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[L])) := (one_mul _).symm
  exact ⟨Nat.eq_of_mul_eq_mul_right hfpos hcancel⟩

/-- A finite abelian extension is unramified if and only if its conductor
ideal is `1`. -/
theorem isFiniteUnramifiedValuationExtension_iff_localConductorIdeal_eq_one
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L ↔
      localConductorIdeal K L = 1 := by
  constructor
  · intro hunramified
    let : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L :=
      hunramified
    exact localConductorIdeal_eq_one_of_unramifiedValuation K L
  · exact isFiniteUnramifiedValuationExtension_of_localConductorIdeal_eq_one K L

/-- A concrete finite abelian local extension is unramified exactly when
its local conductor exponent is zero. -/
theorem isUnramifiedValuedExtension_iff_localConductorExponent_eq_zero
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L ↔
      localConductorExponent K L = 0 :=
  (isFiniteUnramifiedValuationExtension_iff_localConductorIdeal_eq_one
      K L).trans
    (localConductorIdeal_eq_one_iff_exponent_eq_zero K L)

/-- Equivalently, a concrete finite abelian local extension is ramified
exactly when its local conductor exponent is nonzero. -/
theorem
    not_isUnramifiedValuedExtension_iff_localConductorExponent_ne_zero
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    ¬ IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L ↔
      localConductorExponent K L ≠ 0 :=
  not_congr
    (isUnramifiedValuedExtension_iff_localConductorExponent_eq_zero
      K L)

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.IntrinsicFrobeniusQuotientTransport
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Intrinsic Frobenius quotient transport

This module constructs the intrinsic-to-ambient quotient transport and
maps Frobenius elements before the closure comparisons.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

/-- The chosen equivalence of separable closures induces a continuous
multiplicative equivalence from the intrinsic absolute-base subgroup of the
finite fixed field to its ambient fixed subgroup. -/
noncomputable def
    intrinsicBaseContinuousEquivAmbientFixedField
    (K : Type) [Field K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (e : intrinsicFixedFieldSeparableClosureEquiv K H) :
    (intrinsicAbstractBase
      (abstractFixedField K (SeparableClosure K) H.field)).toSubgroup ≃ₜ*
      H.field.toSubgroup := by
  let F := abstractFixedField K (SeparableClosure K) H.field
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  letI : CompactSpace (intrinsicAbstractBase F).toSubgroup :=
    isCompact_iff_compactSpace.mp
      (intrinsicAbstractBase F).isClosed'.isCompact
  let ψ := intrinsicBaseEquivAmbientFixedField K H e
  have hψ : Continuous ψ :=
    intrinsicBaseEquivAmbientFixedField_continuous K H e
  exact
    { toMulEquiv := ψ
      continuous_toFun := hψ
      continuous_invFun :=
        hψ.continuous_symm_of_equiv_compact_to_t2 }

/-- Descend the continuous intrinsic-to-ambient base equivalence to the
quotients by the corresponding extension-inertia subgroups. -/
noncomputable def
    intrinsicFrobeniusQuotientContinuousEquivAmbientFixedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K),
    let E := abstractRelativeFixedField K (SeparableClosure K) hJH
    letI : FiniteDimensional K F :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : NontriviallyNormedField F :=
      finiteExtensionSpectralNormedField K F
    letI : ValuativeRel F :=
      finiteExtensionSpectralValuativeRel K F
    letI : IsNonarchimedeanLocalField F :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K F
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        K (SeparableClosure K) H.field J hJH H.finite hJfinite
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        K (SeparableClosure K) H.field J hJH hJnormal
    let i : E →ₐ[F] SeparableClosure F :=
      e.symm.toAlgHom.comp E.val
    let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
    ((intrinsicAbstractBase F).toSubgroup ⧸
        (localResidueDatum F).extensionInertiaWithin
          (intrinsicAbstractBase F) EI.field EI.below) ≃ₜ*
      (H.field.toSubgroup ⧸
        (localResidueDatum K).extensionInertiaWithin
          H.field J hJH) := by
  dsimp only
  let F := abstractFixedField K (SeparableClosure K) H.field
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  intro e
  let E := abstractRelativeFixedField K (SeparableClosure K) hJH
  letI : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  letI : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField K F
  letI : ValuativeRel F :=
    finiteExtensionSpectralValuativeRel K F
  letI : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      K (SeparableClosure K) H.field J hJH H.finite hJfinite
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      K (SeparableClosure K) H.field J hJH hJnormal
  let i : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp E.val
  let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
  let ψ := intrinsicBaseContinuousEquivAmbientFixedField K H e
  letI :
      ((localResidueDatum F).extensionInertiaWithin
        (intrinsicAbstractBase F) EI.field EI.below).Normal :=
    inferInstance
  letI :
      ((localResidueDatum K).extensionInertiaWithin
        H.field J hJH).Normal :=
    inferInstance
  exact
    LocalFieldTheory.QuotientGroup.continuousCongr
      ((localResidueDatum F).extensionInertiaWithin
        (intrinsicAbstractBase F) EI.field EI.below)
      ((localResidueDatum K).extensionInertiaWithin
        H.field J hJH)
      ψ
      (map_intrinsicExtensionInertia_eq_ambientFixedField
        K H J hJH e)

/-- The multiplicative equivalence from the intrinsic extension-inertia
quotient of a finite fixed field to the corresponding quotient inside the
ambient absolute Galois group, induced by the chosen equivalence of separable
closures. -/
noncomputable def intrinsicFrobeniusQuotientEquivAmbientFixedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K),
    let E := abstractRelativeFixedField K (SeparableClosure K) hJH
    letI : FiniteDimensional K F :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : NontriviallyNormedField F :=
      finiteExtensionSpectralNormedField K F
    letI : ValuativeRel F :=
      finiteExtensionSpectralValuativeRel K F
    letI : IsNonarchimedeanLocalField F :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K F
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        K (SeparableClosure K) H.field J hJH H.finite hJfinite
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        K (SeparableClosure K) H.field J hJH hJnormal
    let i : E →ₐ[F] SeparableClosure F :=
      e.symm.toAlgHom.comp E.val
    let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
    ((intrinsicAbstractBase F).toSubgroup ⧸
        (localResidueDatum F).extensionInertiaWithin
          (intrinsicAbstractBase F) EI.field EI.below) ≃*
      (H.field.toSubgroup ⧸
        (localResidueDatum K).extensionInertiaWithin
          H.field J hJH) := by
  dsimp only
  intro e
  exact
    (intrinsicFrobeniusQuotientContinuousEquivAmbientFixedField
      K H J hJH e).toMulEquiv

/-- The fixed-field quotient equivalence sends the class of an intrinsic
automorphism to the class of the corresponding ambient automorphism. -/
@[simp]
theorem intrinsicFrobeniusQuotientEquivAmbientFixedField_mk
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K)
      (τ : (intrinsicAbstractBase F).toSubgroup),
    intrinsicFrobeniusQuotientEquivAmbientFixedField
        K H J hJH e (QuotientGroup.mk τ) =
      QuotientGroup.mk
        (intrinsicBaseEquivAmbientFixedField K H e τ) := by
  dsimp only
  rintro e τ
  exact LocalFieldTheory.QuotientGroup.continuousCongr_mk _ _ _ _ _

/-- The intrinsic-to-ambient Frobenius quotient equivalence preserves the
normalized extension degree of every quotient class. -/
theorem
    intrinsicFrobeniusQuotientEquivAmbientFixedField_normalizedDegree
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    letI : Algebra F (SeparableClosure F) :=
      (separableClosure F (AlgebraicClosure F)).algebra
    ∀ (e : SeparableClosure F ≃ₐ[F] SeparableClosure K),
    let E := abstractRelativeFixedField K (SeparableClosure K) hJH
    letI : FiniteDimensional K F :=
      abstractFixedField_finiteDimensional
        K (SeparableClosure K) H.field H.finite
    letI : NontriviallyNormedField F :=
      finiteExtensionSpectralNormedField K F
    letI : ValuativeRel F :=
      finiteExtensionSpectralValuativeRel K F
    letI : IsNonarchimedeanLocalField F :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K F
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        K (SeparableClosure K) H.field J hJH H.finite hJfinite
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        K (SeparableClosure K) H.field J hJH hJnormal
    let i : E →ₐ[F] SeparableClosure F :=
      e.symm.toAlgHom.comp E.val
    let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
    ∀ (q :
      (intrinsicAbstractBase F).toSubgroup ⧸
        (localResidueDatum F).extensionInertiaWithin
          (intrinsicAbstractBase F) EI.field EI.below),
    let RF :=
      (intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
        (localResidueDatum F)
    let RH :=
      H.toFiniteResidueAbstractField (localResidueDatum K)
    (localResidueDatum K).extensionNormalizedDegree
        RH J hJH
        (intrinsicFrobeniusQuotientEquivAmbientFixedField
          K H J hJH e q) =
      (localResidueDatum F).extensionNormalizedDegree
        RF EI.field EI.below q := by
  dsimp only
  let F := abstractFixedField K (SeparableClosure K) H.field
  let : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  intro e
  let E := abstractRelativeFixedField K (SeparableClosure K) hJH
  let : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  let : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField K F
  let : ValuativeRel F :=
    finiteExtensionSpectralValuativeRel K F
  let : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      K (SeparableClosure K) H.field J hJH H.finite hJfinite
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      K (SeparableClosure K) H.field J hJH hJnormal
  let i : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp E.val
  let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
  intro q
  let RF :=
    (intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)
  let RH :=
    H.toFiniteResidueAbstractField (localResidueDatum K)
  refine Quotient.inductionOn' q ?_
  intro τ
  let τRF : RF.field.toSubgroup :=
    ⟨τ.1, τ.2⟩
  let ψτRH : RH.field.toSubgroup :=
    ⟨(intrinsicBaseEquivAmbientFixedField K H e τ).1,
      (intrinsicBaseEquivAmbientFixedField K H e τ).2⟩
  change
    (localResidueDatum K).normalizedDegree RH ψτRH =
      (localResidueDatum F).normalizedDegree RF τRF
  have hψτRH :
      ψτRH =
        (abstractSubgroupEquivGaloisGroup
          K (SeparableClosure K) H.field).symm
            (AlgEquiv.autCongr e τ.1) := by
    apply Subtype.ext
    exact
      intrinsicBaseEquivAmbientFixedField_apply_val
        K H e τ
  rw [hψτRH]
  exact
    (intrinsicBase_normalizedDegree_eq_ambientFixedField
      K H e τ).symm

/-- Intrinsic extension-inertia quotient classes whose normalized degree is a
strictly positive power of the canonical Frobenius degree. -/
abbrev intrinsicFixedFieldFrobeniusElements
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    (e : intrinsicFixedFieldSeparableClosureEquiv K H) :=
  let F := abstractFixedField K (SeparableClosure K) H.field
  letI : Algebra F (SeparableClosure F) :=
    (separableClosure F (AlgebraicClosure F)).algebra
  let E := abstractRelativeFixedField K (SeparableClosure K) hJH
  letI : FiniteDimensional K F :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) H.field H.finite
  letI : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField K F
  letI : ValuativeRel F :=
    finiteExtensionSpectralValuativeRel K F
  letI : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K F
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      K (SeparableClosure K) H.field J hJH H.finite hJfinite
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      K (SeparableClosure K) H.field J hJH hJnormal
  let i : E →ₐ[F] SeparableClosure F :=
    e.symm.toAlgHom.comp E.val
  let EI := finiteGaloisAbstractExtensionOfEmbedding F E i
  let RF :=
    (intrinsicFiniteAbstractBase F).toFiniteResidueAbstractField
      (localResidueDatum F)
  {q :
      (intrinsicAbstractBase F).toSubgroup ⧸
        (localResidueDatum F).extensionInertiaWithin
          (intrinsicAbstractBase F) EI.field EI.below //
    ∃ n : ℕ, 0 < n ∧
      (localResidueDatum F).extensionNormalizedDegree
          RF EI.field EI.below q =
        (Multiplicative.ofAdd (1 : ZHat)) ^ n}

/-- The ambient fixed subgroup modulo the extension-inertia subgroup attached
to the given finite Galois extension. -/
abbrev ambientFixedFieldFrobeniusQuotient
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [_hJnormal : (extensionSubgroup H.field J hJH).Normal] :=
  H.field.toSubgroup ⧸
    (localResidueDatum K).extensionInertiaWithin
      H.field J hJH

/-- The property that an ambient quotient class has normalized degree equal to
a strictly positive power of the canonical Frobenius degree. -/
abbrev ambientFixedFieldFrobeniusProperty
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    (q : ambientFixedFieldFrobeniusQuotient K H J hJH) : Prop :=
  ∃ n : ℕ, 0 < n ∧
    (localResidueDatum K).extensionNormalizedDegree
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        J hJH q =
      (Multiplicative.ofAdd (1 : ZHat)) ^ n

/-- Ambient extension-inertia quotient classes satisfying the positive
Frobenius-degree property. -/
abbrev ambientFixedFieldFrobeniusElements
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal] :=
  {q : ambientFixedFieldFrobeniusQuotient K H J hJH //
    ambientFixedFieldFrobeniusProperty K H J hJH q}

/-- Transporting an intrinsic Frobenius element to the ambient quotient
preserves its positive Frobenius-degree property. -/
theorem
    intrinsicFrobeniusElementToAmbientFixedField_property
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    (e : intrinsicFixedFieldSeparableClosureEquiv K H)
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    ambientFixedFieldFrobeniusProperty K H J hJH
      (intrinsicFrobeniusQuotientEquivAmbientFixedField
        K H J hJH e σ.1) := by
  change ∃ n : ℕ, 0 < n ∧
    (localResidueDatum K).extensionNormalizedDegree
        (H.toFiniteResidueAbstractField (localResidueDatum K))
        J hJH
        (intrinsicFrobeniusQuotientEquivAmbientFixedField
          K H J hJH e σ.1) =
      (Multiplicative.ofAdd (1 : ZHat)) ^ n
  rw [intrinsicFrobeniusQuotientEquivAmbientFixedField_normalizedDegree
    K H J hJH e σ.1]
  exact σ.2

/-- Transport an intrinsic fixed-field Frobenius element to the ambient
extension-inertia quotient, together with its positive Frobenius-degree
property. -/
noncomputable def
    intrinsicFrobeniusElementToAmbientFixedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    (e : intrinsicFixedFieldSeparableClosureEquiv K H)
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    ambientFixedFieldFrobeniusElements K H J hJH := by
  exact
    ⟨intrinsicFrobeniusQuotientEquivAmbientFixedField
        K H J hJH e σ.1,
      intrinsicFrobeniusElementToAmbientFixedField_property
        K H J hJH e σ⟩

/-- The quotient class underlying a transported intrinsic Frobenius element is
the image under the intrinsic-to-ambient quotient equivalence. -/
@[simp]
theorem intrinsicFrobeniusElementToAmbientFixedField_val
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K / K))
    (J : ClosedSubgroup Gal(SeparableClosure K / K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    (e : intrinsicFixedFieldSeparableClosureEquiv K H)
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    (intrinsicFrobeniusElementToAmbientFixedField
        K H J hJH e σ).1 =
      intrinsicFrobeniusQuotientEquivAmbientFixedField
        K H J hJH e σ.1 := by
  rfl

end LocalClassFieldTheory

end

end
