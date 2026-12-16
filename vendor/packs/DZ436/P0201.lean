-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0100
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.IntermediateField.Basic
public import DZ436.P0174
public import DZ436.P0175
public import DZ436.P0184
public import DZ436.P0179
public import DZ436.P0151
public import DZ436.P0156
public import DZ436.P0064
public import DZ436.P0198
public import DZ436.P0132
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Norm.Basic
public import DZ436.P0180
public import DZ436.P0054
public import DZ436.P0188
public import DZ436.P0118
public import DZ436.P0197
public import DZ436.P0135
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import DZ436.P0036
public import DZ436.P0115
public import DZ436.P0196
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import DZ436.P0038
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Valuation.Extension
public import DZ436.P0052

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.ShrinkSeparableClosure
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Separable closures over the small local-field representative

The existing separable closure of `K` is also a separable closure of
`Shrink.{0} K` after transporting the base-field embedding.  This gives a
compatible equivalence with Mathlib's chosen separable closure of `Shrink K`.
-/

noncomputable section

namespace LocalFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The original separable closure, regarded as an extension of the small
representative of its base field. -/
@[reducible]
noncomputable def shrinkSeparableClosureAlgebra :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    Algebra (Shrink.{0} K) (SeparableClosure K) := by
  letI : Small.{0} K := nonarchimedeanLocalField_small K
  exact ((algebraMap K (SeparableClosure K)).comp
    (Shrink.ringEquiv K).toRingHom).toAlgebra

/-- `SeparableClosure K` remains a separable closure after changing the base
field to its small representative. -/
theorem shrinkSeparableClosure_isSepClosure :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    IsSepClosure (Shrink.{0} K) (SeparableClosure K) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  have hAlg (a : Shrink.{0} K) :
      algebraMap (Shrink.{0} K) (SeparableClosure K) a =
        algebraMap K (SeparableClosure K) (Shrink.ringEquiv K a) := by
    rfl
  have hcomp :
      (algebraMap (Shrink.{0} K) (SeparableClosure K)).comp
        (Shrink.ringEquiv K).symm.toRingHom =
      (RingEquiv.refl (SeparableClosure K)).toRingHom.comp
        (algebraMap K (SeparableClosure K)) := by
    ext x
    simp [hAlg]
  exact ⟨IsSepClosure.sep_closed K,
    Algebra.IsSeparable.of_equiv_equiv
      (Shrink.ringEquiv K).symm
      (RingEquiv.refl (SeparableClosure K)) hcomp⟩

/-- An equivalence between the chosen separable closure of the small base and
the original chosen separable closure, both viewed over the small base. -/
noncomputable def shrinkSeparableClosureEquiv :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    SeparableClosure (Shrink.{0} K) ≃ₐ[Shrink.{0} K]
      SeparableClosure K := by
  letI : Small.{0} K := nonarchimedeanLocalField_small K
  letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  letI : IsSepClosure (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosure_isSepClosure K
  exact IsSepClosure.equiv (Shrink.{0} K)
    (SeparableClosure (Shrink.{0} K)) (SeparableClosure K)

end LocalFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.ShrinkIntermediateFields
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Intermediate fields under a small change of base field

The base-field equivalence `Shrink K ≃+* K` does not change the subfields of
the original separable closure.  This file records that fact as an order
isomorphism, with the actual underlying subfields unchanged.
-/

noncomputable section

namespace LocalFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- An intermediate field of the original separable closure, viewed over
the small representative of the base field. -/
def shrinkIntermediateField
    (E : IntermediateField K (SeparableClosure K)) :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    IntermediateField (Shrink.{0} K) (SeparableClosure K) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  refine E.toSubfield.toIntermediateField ?_
  intro x
  change (algebraMap K (SeparableClosure K)) (Shrink.ringEquiv K x) ∈ E
  exact E.algebraMap_mem _

/-- Undo the base-field change on an intermediate field. -/
def unshrinkIntermediateField :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    IntermediateField (Shrink.{0} K) (SeparableClosure K) →
      IntermediateField K (SeparableClosure K) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  intro F
  refine F.toSubfield.toIntermediateField ?_
  intro x
  have hx := F.algebraMap_mem ((Shrink.ringEquiv K).symm x)
  change (algebraMap K (SeparableClosure K))
    (Shrink.ringEquiv K ((Shrink.ringEquiv K).symm x)) ∈ F at hx
  simpa using hx

/-- Re-expressing an original intermediate field over `Shrink K` and back
returns the same field. -/
theorem unshrink_shrinkIntermediateField
    (E : IntermediateField K (SeparableClosure K)) :
    unshrinkIntermediateField K (shrinkIntermediateField K E) = E := by
  apply SetLike.coe_injective
  rfl

/-- Re-expressing a small-base intermediate field over `K` and back returns
the same field. -/
theorem shrink_unshrinkIntermediateField :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    ∀ F : IntermediateField (Shrink.{0} K) (SeparableClosure K),
      shrinkIntermediateField K (unshrinkIntermediateField K F) = F := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  intro F
  apply SetLike.coe_injective
  rfl

/-- Intermediate fields of the two equivalent base-field presentations are
order-isomorphic. -/
def shrinkIntermediateFieldOrderIso :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    letI : Algebra (Shrink.{0} K) (SeparableClosure K) :=
      shrinkSeparableClosureAlgebra K
    IntermediateField K (SeparableClosure K) ≃o
      IntermediateField (Shrink.{0} K) (SeparableClosure K) := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : Algebra (Shrink.{0} K) (SeparableClosure K) :=
    shrinkSeparableClosureAlgebra K
  exact {
    toEquiv := {
      toFun := shrinkIntermediateField K
      invFun := unshrinkIntermediateField K
      left_inv := unshrink_shrinkIntermediateField K
      right_inv := shrink_unshrinkIntermediateField K
    }
    map_rel_iff' := by intro E F; rfl
  }

end LocalFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.EqualCharacteristicUpperFiltration
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Equal-characteristic Lubin--Tate upper filtration

This file identifies the image of the `k`-th higher-unit subgroup under the
explicit finite-level Artin map `a ↦ [a⁻¹]` with the actual upper
ramification group `G^k`.
-/

noncomputable section

open scoped LaurentSeries PowerSeries

universe u v

namespace LocalClassFieldTheory

open RamificationTheory.LocalField
open LubinTate

open LocalFieldTheory.DiscreteValuationField
open LubinTate.EqualCharacteristic

variable {K : Type u} [Field K]

 noncomputable def artinUnitParameter
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateUnitParameter F n :=
  equalCharacteristicLubinTateUnitParameterOfCoefficients F n
    (Units.map (PowerSeries.constantCoeff (R := F.residueField)) a)
    (fun i => PowerSeries.coeff (i + 1)
      (a : F.residueField⟦X⟧))

private theorem artinUnitParameter_coeff
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : F.residueField⟦X⟧ˣ) (j : ℕ) (hj : j ≤ n) :
    PowerSeries.coeff j
        (equalCharacteristicLubinTateUnitParameterSeries F n
          (artinUnitParameter F n a)) =
      PowerSeries.coeff j (a : F.residueField⟦X⟧) := by
  cases j with
  | zero =>
      rw [equalCharacteristicLubinTateUnitParameterSeries_coeff_zero]
      change PowerSeries.constantCoeff (a : F.residueField⟦X⟧) =
        PowerSeries.coeff 0 (a : F.residueField⟦X⟧)
      exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm
  | succ j =>
      have hjn : j < n := by omega
      have hcoeff :=
        equalCharacteristicLubinTateUnitParameterSeries_coeff_succ
          F n (artinUnitParameter F n a) ⟨j, hjn⟩
      change PowerSeries.coeff (j + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n
            (artinUnitParameter F n a)) =
        (artinUnitParameter F n a).higherCoeff ⟨j, hjn⟩ at hcoeff
      rw [hcoeff]
      rfl

private theorem artinUnitParameter_reduction
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateUnitReduction F n
        (equalCharacteristicLubinTateUnitParameterUnit F n
          (artinUnitParameter F n a)) =
      equalCharacteristicLubinTateUnitReduction F n a := by
  apply Units.ext
  change equalCharacteristicLubinTateTruncatedRingMk F n
      (equalCharacteristicLubinTateUnitParameterSeries F n
        (artinUnitParameter F n a)) =
    equalCharacteristicLubinTateTruncatedRingMk F n
      (a : F.residueField⟦X⟧)
  rw [equalCharacteristicLubinTateTruncatedRingMk_eq_iff,
    Ideal.mem_span_singleton]
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro j hj
  rw [map_sub, sub_eq_zero]
  exact artinUnitParameter_coeff F n a j (Nat.lt_succ_iff.mp hj)

private theorem artinUnitToGal_eq_parameter
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateArtinUnitToGal F n a =
      equalCharacteristicLubinTateUnitParameterToGal F n
        (artinUnitParameter F n a⁻¹) := by
  let p := artinUnitParameter F n a⁻¹
  let b := equalCharacteristicLubinTateUnitParameterUnit F n p
  have hab : a * b ∈
      equalCharacteristicLubinTateHigherUnitSubgroup F n := by
    change equalCharacteristicLubinTateUnitReduction F n (a * b) = 1
    rw [map_mul]
    have hb :
        equalCharacteristicLubinTateUnitReduction F n b =
          equalCharacteristicLubinTateUnitReduction F n a⁻¹ := by
      simpa [p, b] using artinUnitParameter_reduction F n a⁻¹
    rw [hb, map_inv, mul_inv_cancel]
  have hprod :
      equalCharacteristicLubinTateArtinUnitToGal F n a *
          equalCharacteristicLubinTateArtinUnitToGal F n b = 1 := by
    rw [← map_mul]
    exact
      (equalCharacteristicLubinTateArtinUnitToGal_eq_one_iff F n
        (a * b)).2 hab
  calc
    equalCharacteristicLubinTateArtinUnitToGal F n a =
        (equalCharacteristicLubinTateArtinUnitToGal F n b)⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod
    _ = equalCharacteristicLubinTateArtinUnitToGal F n b⁻¹ := by
          exact
            (map_inv (equalCharacteristicLubinTateArtinUnitToGal F n) b).symm
    _ = equalCharacteristicLubinTateUnitParameterToGal F n p := by
          simpa [b, equalCharacteristicLubinTateUnitParameterToGal] using
            equalCharacteristicLubinTateArtinUnitToGal_parameterUnit_inv
              F n p
    _ = equalCharacteristicLubinTateUnitParameterToGal F n
          (artinUnitParameter F n a⁻¹) := by rfl

private theorem mem_span_X_pow_iff_coeff_zero
    {k : Type u} [Field k] (f : k⟦X⟧) (m : ℕ) :
    f ∈ Ideal.span ({PowerSeries.X ^ m} : Set k⟦X⟧) ↔
      ∀ j < m, PowerSeries.coeff j f = 0 := by
  rw [Ideal.mem_span_singleton]
  exact PowerSeries.X_pow_dvd_iff

theorem equalCharacteristicLubinTateArtinHigherUnitImage_eq_upper
    {K₀ : Type} [Field K₀]
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    (equalCharacteristicLubinTateHigherUnitSubgroup F (k - 1)).map
        (equalCharacteristicLubinTateArtinUnitToGal F n) =
      equalCharacteristicLubinTateRealUpperRamificationGroup F n (k : ℝ) := by
  ext σ
  constructor
  · rintro ⟨a, ha, rfl⟩
    let p := artinUnitParameter F n a⁻¹
    rw [artinUnitToGal_eq_parameter F n a]
    apply
      (mem_equalCharacteristicLubinTateRealUpperRamificationGroup_nat_iff_coeff_zero
        F n k hkn p).2
    have hainv :
        a⁻¹ ∈ equalCharacteristicLubinTateHigherUnitSubgroup F (k - 1) :=
      (equalCharacteristicLubinTateHigherUnitSubgroup F (k - 1)).inv_mem ha
    have hspan :
        ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) - 1 ∈
          Ideal.span
            ({PowerSeries.X ^ k} : Set F.residueField⟦X⟧) := by
      simpa [Nat.sub_add_cancel hk] using
        (mem_equalCharacteristicLubinTateHigherUnitSubgroup
          F (k - 1) a⁻¹).1 hainv
    have hzero :
        ∀ j < k,
          PowerSeries.coeff j
              (((a⁻¹ : F.residueField⟦X⟧ˣ) :
                F.residueField⟦X⟧) - 1) = 0 :=
      (mem_span_X_pow_iff_coeff_zero
        (((a⁻¹ : F.residueField⟦X⟧ˣ) :
          F.residueField⟦X⟧) - 1) k).1 hspan
    intro j hj
    change PowerSeries.coeff j
        (equalCharacteristicLubinTateUnitParameterSeries F n
          (artinUnitParameter F n a⁻¹) - 1) = 0
    rw [map_sub, artinUnitParameter_coeff F n a⁻¹ j (by omega)]
    simpa only [map_sub] using hzero j hj
  · intro hσ
    let p :=
      (equalCharacteristicLubinTateUnitParameterEquivGal F n).symm σ
    let a := (equalCharacteristicLubinTateUnitParameterUnit F n p)⁻¹
    have hpσ :
        equalCharacteristicLubinTateUnitParameterToGal F n p = σ := by
      change
        equalCharacteristicLubinTateUnitParameterEquivGal F n
            ((equalCharacteristicLubinTateUnitParameterEquivGal F n).symm σ) =
          σ
      exact
        (equalCharacteristicLubinTateUnitParameterEquivGal F n).apply_symm_apply σ
    have hpupper :
        equalCharacteristicLubinTateUnitParameterToGal F n p ∈
          equalCharacteristicLubinTateRealUpperRamificationGroup
            F n (k : ℝ) := by
      simpa [hpσ] using hσ
    have hpzero :
        ∀ j < k,
          PowerSeries.coeff j
              (equalCharacteristicLubinTateUnitParameterSeries F n p - 1) = 0 :=
      (mem_equalCharacteristicLubinTateRealUpperRamificationGroup_nat_iff_coeff_zero
        F n k hkn p).1 hpupper
    have hpunit :
        equalCharacteristicLubinTateUnitParameterUnit F n p ∈
          equalCharacteristicLubinTateHigherUnitSubgroup F (k - 1) := by
      apply
        (mem_equalCharacteristicLubinTateHigherUnitSubgroup
          F (k - 1)
            (equalCharacteristicLubinTateUnitParameterUnit F n p)).2
      simpa [equalCharacteristicLubinTateUnitParameterUnit_val,
        Nat.sub_add_cancel hk] using
        (mem_span_X_pow_iff_coeff_zero
          (equalCharacteristicLubinTateUnitParameterSeries F n p - 1) k).2
            hpzero
    refine ⟨a, ?_, ?_⟩
    · exact
        (equalCharacteristicLubinTateHigherUnitSubgroup F (k - 1)).inv_mem
          hpunit
    · calc
        equalCharacteristicLubinTateArtinUnitToGal F n a =
            equalCharacteristicLubinTateUnitParameterToGal F n p := by
          simpa [a, equalCharacteristicLubinTateUnitParameterToGal] using
            equalCharacteristicLubinTateArtinUnitToGal_parameterUnit_inv F n p
        _ = σ := hpσ

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.StandardLubinTate
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Standard Lubin--Tate factors for finite local existence

The canonical standard Lubin--Tate level is already an intermediate field
of the fixed separable closure.  This module retains it as a named finite
abelian subextension, identifies its represented fixed field and norm
subgroup, and combines it with the canonical unramified factor.

Unlike the earlier transported Laurent-series construction, this source is
characteristic-independent.
-/

noncomputable section

open scoped ValuativeRel

namespace LocalClassFieldTheory

open ClassFormation
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField
open LubinTate

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Canonical standard Lubin--Tate level `m`, retained as a finite abelian
subextension of the fixed local separable closure. -/
noncomputable def standardLubinTateFiniteAbelianSubextension
    (m : ℕ) :
    FiniteAbelianSubextension (intrinsicAbstractBase K) := by
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let E := standardLubinTateLevelField hπ m
  letI : FiniteDimensional K E :=
    standardLubinTateLevelField_finiteDimensional hπ m
  letI : IsAbelianGalois K E :=
    standardLubinTateLevelField_isAbelianGalois
      (standardLocalField K) hπ m
  exact
    finiteAbelianAbstractExtensionOfEmbedding K E E.val

/-- The concrete standard level is base-linearly equivalent to the fixed
field represented by its named finite abelian subextension. -/
noncomputable def standardLubinTateFiniteAbelianSubextensionFixedFieldEquiv
    (m : ℕ) :
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let E := standardLubinTateLevelField hπ m
    E ≃ₐ[K]
      abstractFixedField K (SeparableClosure K)
        (standardLubinTateFiniteAbelianSubextension K m).field := by
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let E := standardLubinTateLevelField hπ m
  letI : FiniteDimensional K E :=
    standardLubinTateLevelField_finiteDimensional hπ m
  letI : IsAbelianGalois K E :=
    standardLubinTateLevelField_isAbelianGalois
      (standardLocalField K) hπ m
  let i : E →ₐ[K] SeparableClosure K := E.val
  let T := standardLubinTateFiniteAbelianSubextension K m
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

/-- The named standard level has exactly the canonical normalized
uniformizer/principal-unit norm subgroup. -/
theorem
    standardLubinTateFiniteAbelianSubextension_normSubgroup_map_eq
    (m : ℕ) :
    let T := standardLubinTateFiniteAbelianSubextension K m
    (T.normSubgroup (intrinsicAbsoluteUnits K)).map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom =
      (LocalFieldTheory.uniformizerPrincipalSubgroup K
        (inverseIntegerRingUniformizerFieldUnit K) 1 (m + 1)).toAddSubgroup := by
  let hπ := standardLocalFieldUniformizer_isUniformizer K
  let E := standardLubinTateLevelField hπ m
  let : FiniteDimensional K E :=
    standardLubinTateLevelField_finiteDimensional hπ m
  let : IsAbelianGalois K E :=
    standardLubinTateLevelField_isAbelianGalois
      (standardLocalField K) hπ m
  let i : E →ₐ[K] SeparableClosure K := E.val
  let T := standardLubinTateFiniteAbelianSubextension K m
  calc
    (T.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom =
        CyclicCohomology.additiveNormSubgroup K E := by
      simpa [T, standardLubinTateFiniteAbelianSubextension, i, E, hπ] using
        map_finiteAbelianAbstractExtension_normSubgroup_eq K E i
    _ =
        (LocalFieldTheory.uniformizerPrincipalSubgroup K
          (inverseIntegerRingUniformizerFieldUnit K)
          1 (m + 1)).toAddSubgroup := by
      simpa [CyclicCohomology.additiveNormSubgroup, E, hπ,
        standardLubinTateNormSubgroup] using
          congrArg Subgroup.toAddSubgroup
            (standardLubinTateCanonicalNormSubgroup_eq_normalizedUniformizerPrincipalSubgroup
              K m)

/-- The characteristic-independent standard finite abelian compositum:
the canonical unramified degree-`d` factor together with standard
Lubin--Tate level `n - 1`. -/
noncomputable def standardLubinTateFiniteAbelianCompositum
    (d n : ℕ) (hd : 0 < d) :
    FiniteAbelianSubextension (intrinsicAbstractBase K) :=
  (localFiniteUnramifiedAbelianSubextension K d hd).compositum
    (standardLubinTateFiniteAbelianSubextension K (n - 1))

/-- The fixed field represented by the standard compositum is the
compositum of its unramified and Lubin--Tate fixed fields. -/
theorem standardLubinTateFiniteAbelianCompositum_fixedField_eq_sup
    (d n : ℕ) (hd : 0 < d) :
    abstractFixedField K (SeparableClosure K)
        (standardLubinTateFiniteAbelianCompositum K d n hd).field =
      abstractFixedField K (SeparableClosure K)
          (localFiniteUnramifiedAbelianSubextension K d hd).field ⊔
        abstractFixedField K (SeparableClosure K)
          (standardLubinTateFiniteAbelianSubextension K (n - 1)).field := by
  simpa [standardLubinTateFiniteAbelianCompositum] using
    (finiteAbelianSubextension_compositum_fixedField K
      (localFiniteUnramifiedAbelianSubextension K d hd)
      (standardLubinTateFiniteAbelianSubextension K (n - 1)))

/-- If an overgroup contains the canonical standard subgroup
`⟨ϖ^d⟩ U_K^n`, the ordinary norm subgroup of the standard unramified /
Lubin--Tate compositum is contained in that overgroup. -/
theorem standardLubinTateFiniteAbelianCompositum_nativeNormSubgroup_le
    (H : Subgroup Kˣ) (d n : ℕ)
    (hd : 0 < d) (hn : 0 < n)
    (hstandard :
      LocalFieldTheory.uniformizerPrincipalSubgroup K
          (inverseIntegerRingUniformizerFieldUnit K) d n ≤
        H) :
    finiteAbelianNormSubgroup K
        (standardLubinTateFiniteAbelianCompositum K d n hd) ≤
      H := by
  let ϖ := inverseIntegerRingUniformizerFieldUnit K
  let U := localFiniteUnramifiedAbelianSubextension K d hd
  let T := standardLubinTateFiniteAbelianSubextension K (n - 1)
  have hϖ : valuationMap K (Additive.ofMul ϖ) = 1 := by
    rw [valuationMap_apply]
    simpa only [ϖ] using v_inverseIntegerRingUniformizerFieldUnit K
  have hUle :
      (U.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (unramifiedNormSubgroup K d).toAddSubgroup := by
    simpa only [U] using
      localFiniteUnramifiedAbelianSubextension_normSubgroup_map_le
        K d hd
  have hTle :
      (T.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n).toAddSubgroup := by
    have hT :=
      standardLubinTateFiniteAbelianSubextension_normSubgroup_map_eq
        K (n - 1)
    simpa only [T, ϖ, Nat.sub_add_cancel hn] using hT.le
  have hP :
      (U.compositum T).normSubgroup (intrinsicAbsoluteUnits K) ≤
        H.toAddSubgroup.map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).toAddMonoidHom :=
    finiteAbelianCompositum_normSubgroup_le_of_standard
      K H ϖ d n hϖ hstandard U T hUle hTle
  simpa [standardLubinTateFiniteAbelianCompositum, U, T] using
    (finiteAbelianNormSubgroup_le_of_abstractNormSubgroup_le_map
      K (U.compositum T) H hP)

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.StandardDominatingExtension
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Characteristic-independent dominating standard extensions

Every finite abelian local extension embeds into the fixed field represented
by a compositum of a canonical unramified factor and a canonical standard
Lubin--Tate factor.  Reverse inclusion of norm subgroups supplies the
embedding.
-/

noncomputable section

open scoped ValuativeRel

namespace LocalClassFieldTheory

open ClassFormation CyclicCohomology
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

/-- Source-producing form retaining the unramified degree, positive
principal-unit level, and the named characteristic-independent standard
compositum. -/
theorem exists_finiteAbelianDominatingStandardLubinTateCompositum
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    ∃ (d n : ℕ) (hd : 0 < d) (_hn : 0 < n),
      Nonempty
        (L →ₐ[K]
          abstractFixedField K (SeparableClosure K)
            (standardLubinTateFiniteAbelianCompositum K d n hd).field) := by
  let ϖ := inverseIntegerRingUniformizerFieldUnit K
  obtain ⟨d, n, hd, hn, hstandard⟩ :=
    exists_uniformizerPrincipalSubgroup_le_normSubgroup K L ϖ
  let P := standardLubinTateFiniteAbelianCompositum K d n hd
  have hP :
      finiteAbelianNormSubgroup K P ≤ localNormSubgroup K L := by
    simpa [P, ϖ] using
      (standardLubinTateFiniteAbelianCompositum_nativeNormSubgroup_le
        K (localNormSubgroup K L) d n hd hn hstandard)
  refine ⟨d, n, hd, hn, ?_⟩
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

/-- Every finite abelian local extension embeds in a represented finite
abelian fixed field obtained from the standard unramified/Lubin--Tate
construction. -/
theorem exists_finiteAbelianDominatingStandardFixedField
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    ∃ P : FiniteAbelianSubextension (intrinsicAbstractBase K),
      Nonempty
        (L →ₐ[K]
          abstractFixedField K (SeparableClosure K) P.field) := by
  obtain ⟨d, n, hd, _hn, hEmbed⟩ :=
    exists_finiteAbelianDominatingStandardLubinTateCompositum K L
  exact
    ⟨standardLubinTateFiniteAbelianCompositum K d n hd, hEmbed⟩

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.CharacteristicZero
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Local existence theorem in characteristic zero

Kummer theory supplies a finite Galois norm subgroup inside the power
subgroup attached to any finite-index subgroup of `Kˣ`.  Consequently the
ordinary norm-subgroup order embedding is surjective, hence an order
isomorphism.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

/-- In characteristic zero, every native open finite-index subgroup of
`Kˣ` is the norm subgroup of a finite abelian extension. -/
theorem finiteAbelianNormSubgroupMap_surjective_of_charZero :
    Function.Surjective (finiteAbelianNormSubgroupMap K) := by
  apply finiteAbelianNormSubgroupMap_surjective_of_normOpen K
  intro H _hH
  have hindex : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  let n : ℕ+ := ⟨H.index, Nat.pos_of_ne_zero hindex⟩
  have hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  obtain ⟨F, hnormF⟩ :=
    exists_finiteGalois_normSubgroup_le_powMonoidHom_range K n hnK
  let E : IntermediateField K (SeparableClosure K) := F
  let : FiniteDimensional K E := F.finiteDimensional
  let : IsGalois K E := F.isGalois
  apply finiteIndexSubgroup_isNormOpen_of_normSubgroup_le K E H
  intro x hx
  have hxPower : x ∈ (powMonoidHom H.index : Kˣ →* Kˣ).range := by
    simpa [E, n] using hnormF hx
  obtain ⟨y, rfl⟩ :=
    (MonoidHom.mem_range (G := Kˣ)).1 hxPower
  exact H.pow_index_mem y

/-- Characteristic-zero local existence as an order isomorphism: finite
abelian subextensions, ordered by inclusion, correspond to native open
finite-index subgroups of `Kˣ` with the opposite inclusion order. -/
noncomputable def finiteAbelianNormSubgroupOrderIso_of_charZero :
    FiniteAbelianSubextension (intrinsicAbstractBase K) ≃o
      (OpenFiniteIndexSubgroup K)ᵒᵈ where
  toEquiv := Equiv.ofBijective (finiteAbelianNormSubgroupMap K)
    ⟨finiteAbelianNormSubgroupMap_injective K,
      finiteAbelianNormSubgroupMap_surjective_of_charZero K⟩
  map_rel_iff' := by
    intro L₁ L₂
    change finiteAbelianNormSubgroup K L₂ ≤
        finiteAbelianNormSubgroup K L₁ ↔ L₁ ≤ L₂
    exact (finiteAbelianSubextension_le_iff_normSubgroup_le K L₁ L₂).symm

/-- Underlying equivalence of the characteristic-zero local existence
order isomorphism. -/
noncomputable def finiteAbelianNormSubgroupEquiv_of_charZero :
    FiniteAbelianSubextension (intrinsicAbstractBase K) ≃
      OpenFiniteIndexSubgroup K :=
  (finiteAbelianNormSubgroupOrderIso_of_charZero K).toEquiv

/-- States the theorem `finiteAbelianNormSubgroupOrderIso_of_charZero_apply`. -/
@[simp]
theorem finiteAbelianNormSubgroupOrderIso_of_charZero_apply
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    finiteAbelianNormSubgroupOrderIso_of_charZero K L =
      finiteAbelianNormSubgroupMap K L := by
  rfl

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.CanonicalKummerNorm
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Norms from an irreducible Kummer algebra

When `X^n - a` is irreducible, the canonical algebra obtained by adjoining a
root is isomorphic to the chosen simple Kummer field.  This file transports
the algebra norm through that isomorphism.
-/

noncomputable section

namespace LocalClassFieldTheory.Kummer

/-- Algebra norms multiply across a product of finite algebras. -/
private theorem norm_prod_apply
    (K S T : Type) [Field K] [CommRing S] [CommRing T]
    [Algebra K S] [Algebra K T]
    [Module.Free K S] [Module.Finite K S]
    [Module.Free K T] [Module.Finite K T]
    (x : S × T) :
    Algebra.norm K x = Algebra.norm K x.1 * Algebra.norm K x.2 := by
  have hmul : Algebra.lmul K (S × T) x =
      (Algebra.lmul K S x.1).prodMap (Algebra.lmul K T x.2) := by
    apply LinearMap.ext
    intro z
    rcases z with ⟨s, t⟩
    rfl
  rw [Algebra.norm_apply, hmul, LinearMap.det_prodMap,
    ← Algebra.norm_apply, ← Algebra.norm_apply]

/-- If `X^n - a` is irreducible, being a norm from its canonical root algebra
is equivalent to being a norm from the chosen simple Kummer field. -/
theorem adjoinRoot_norm_iff_chosenSimpleKummerNorm_of_irreducible
    (K : Type) [Field K] (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (a b : Kˣ)
    (hirr : Irreducible
      (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K))) :
    (∃ y : (AdjoinRoot
          (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)))ˣ,
        Algebra.norm K
          (y : AdjoinRoot
            (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K))) = (b : K)) ↔
      ∃ y : (KummerTheory.chosenSimpleKummerExtension K n hnK a)ˣ,
        Algebra.norm K
          (y : KummerTheory.chosenSimpleKummerExtension K n hnK a) = (b : K) := by
  let β : SeparableClosure K := KummerTheory.chosenSimpleKummerRoot K n hnK a
  let p : Polynomial K := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
  have hβ : Polynomial.aeval β p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      β, KummerTheory.chosenSimpleKummerRoot_pow, sub_self]
  have hp : p = minpoly K β :=
    minpoly.eq_of_irreducible_of_monic hirr hβ
      (Polynomial.monic_X_pow_sub_C (a : K) n.pos.ne')
  have hβint : IsIntegral K β := by
    apply IsIntegral.of_pow n.pos
    rw [show β ^ (n : ℕ) = algebraMap K (SeparableClosure K) (a : K) from
      KummerTheory.chosenSimpleKummerRoot_pow K n hnK a]
    exact isIntegral_algebraMap
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  let e : AdjoinRoot p ≃ₐ[K] E :=
    (AdjoinRoot.algEquivOfEq K p (minpoly K β) hp).trans
      (IntermediateField.adjoinRootEquivAdjoin K hβint)
  change (∃ y : (AdjoinRoot p)ˣ, Algebra.norm K (y : AdjoinRoot p) = (b : K)) ↔
    ∃ y : Eˣ, Algebra.norm K (y : E) = (b : K)
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Units.map e.toMonoidHom y, ?_⟩
    change Algebra.norm K (e (y : AdjoinRoot p)) = (b : K)
    rw [Algebra.norm_eq_of_algEquiv e, hy]
  · rintro ⟨y, hy⟩
    refine ⟨Units.map e.symm.toMonoidHom y, ?_⟩
    change Algebra.norm K (e.symm (y : E)) = (b : K)
    rw [Algebra.norm_eq_of_algEquiv e.symm, hy]

/-- The canonical Kummer algebra separates, by the Chinese remainder theorem,
into the factor containing the chosen radical and a complementary factor.
The two factors are coprime because `n` is nonzero in the base field. -/
theorem adjoinRoot_decompose_chosenMinpoly
    (K : Type) [Field K] (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (a : Kˣ) :
    let p : Polynomial K := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
    let q : Polynomial K :=
      minpoly K (KummerTheory.chosenSimpleKummerRoot K n hnK a)
    ∃ r : Polynomial K, p = q * r ∧ IsCoprime q r ∧
      Nonempty (AdjoinRoot p ≃ₐ[K] (AdjoinRoot q × AdjoinRoot r)) := by
  let β : SeparableClosure K := KummerTheory.chosenSimpleKummerRoot K n hnK a
  let p : Polynomial K := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
  let q : Polynomial K := minpoly K β
  have hβ : Polynomial.aeval β p = 0 := by
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      β, KummerTheory.chosenSimpleKummerRoot_pow, sub_self]
  obtain ⟨r, hr⟩ := minpoly.dvd K β hβ
  have hsep : p.Separable := by
    exact Polynomial.separable_X_pow_sub_C (a : K) hnK (Units.ne_zero a)
  have hcoprime : IsCoprime q r := by
    apply Polynomial.Separable.isCoprime
    rw [← hr]
    exact hsep
  let I : Ideal (Polynomial K) := Ideal.span {q}
  let J : Ideal (Polynomial K) := Ideal.span {r}
  have hIJ : Ideal.span ({p} : Set (Polynomial K)) = I * J := by
    change Ideal.span {p} = Ideal.span {q} * Ideal.span {r}
    rw [Ideal.span_singleton_mul_span_singleton, hr]
  have hIcoprime : IsCoprime I J :=
    (Ideal.isCoprime_span_singleton_iff q r).2 hcoprime
  let eRing : AdjoinRoot p ≃+* (AdjoinRoot q × AdjoinRoot r) :=
    (Ideal.quotEquivOfEq hIJ).trans
      (Ideal.quotientMulEquivQuotientProd I J hIcoprime)
  let e : AdjoinRoot p ≃ₐ[K] (AdjoinRoot q × AdjoinRoot r) :=
    AlgEquiv.ofRingEquiv (f := eRing) (fun _ => rfl)
  exact ⟨r, hr, hcoprime, ⟨e⟩⟩

/-- The norm from the canonical Kummer algebra factors through the chosen
simple Kummer field and the complementary algebra. -/
theorem adjoinRoot_norm_decompose_chosenMinpoly
    (K : Type) [Field K] (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (a : Kˣ) :
    let p : Polynomial K := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
    let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
    ∃ (r : Polynomial K), r.Monic ∧ r ∣ p ∧
      ∃ e : AdjoinRoot p ≃ₐ[K] (E × AdjoinRoot r),
        ∀ y : AdjoinRoot p,
          Algebra.norm K y =
            Algebra.norm K (e y).1 * Algebra.norm K (e y).2 := by
  let β : SeparableClosure K := KummerTheory.chosenSimpleKummerRoot K n hnK a
  let p : Polynomial K := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
  let q : Polynomial K := minpoly K β
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  obtain ⟨r, hr, -, ⟨e₀⟩⟩ :=
    adjoinRoot_decompose_chosenMinpoly K n hnK a
  have hβint : IsIntegral K β := by
    apply IsIntegral.of_pow n.pos
    rw [show β ^ (n : ℕ) = algebraMap K (SeparableClosure K) (a : K) from
      KummerTheory.chosenSimpleKummerRoot_pow K n hnK a]
    exact isIntegral_algebraMap
  let e₁ : AdjoinRoot q ≃ₐ[K] E :=
    IntermediateField.adjoinRootEquivAdjoin K hβint
  let e : AdjoinRoot p ≃ₐ[K] (E × AdjoinRoot r) :=
    e₀.trans (AlgEquiv.prodCongr e₁ AlgEquiv.refl)
  have hpmonic : p.Monic :=
    Polynomial.monic_X_pow_sub_C (a : K) n.pos.ne'
  have hqmonic : q.Monic := minpoly.monic hβint
  have hrmonic : r.Monic := by
    apply hqmonic.of_mul_monic_left
    rw [← hr]
    exact hpmonic
  have : Module.Finite K E :=
    KummerTheory.chosenSimpleKummerExtension_finiteDimensional K n hnK a
  have : Module.Free K (AdjoinRoot r) := hrmonic.free_adjoinRoot
  have : Module.Finite K (AdjoinRoot r) := hrmonic.finite_adjoinRoot
  have hrdiv : r ∣ p := by
    refine ⟨q, ?_⟩
    exact hr.trans (mul_comm q r)
  refine ⟨r, hrmonic, hrdiv, e, ?_⟩
  intro y
  calc
    Algebra.norm K y = Algebra.norm K (e y) :=
      (Algebra.norm_eq_of_algEquiv e y).symm
    _ = Algebra.norm K (e y).1 * Algebra.norm K (e y).2 :=
      norm_prod_apply K E (AdjoinRoot r) (e y)

/-- Every `n`-th root of `a` inside the chosen simple Kummer extension
generates that extension when the base contains the `n`-th roots of unity. -/
theorem adjoin_root_eq_top_of_pow_eq
    (K : Type) [Field K] (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ)
    (γ : KummerTheory.chosenSimpleKummerExtension K n hnK a)
    (hγ : γ ^ (n : ℕ) =
      algebraMap K (KummerTheory.chosenSimpleKummerExtension K n hnK a) (a : K)) :
    IntermediateField.adjoin K {γ} = ⊤ := by
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  let β : Eˣ := KummerTheory.chosenSimpleKummerRootUnit K n hnK a
  have hγne : γ ≠ 0 := by
    intro hz
    rw [hz, zero_pow n.pos.ne'] at hγ
    exact ((map_ne_zero (algebraMap K E)).2 (Units.ne_zero a)) hγ.symm
  let γu : Eˣ := Units.mk0 γ hγne
  have hγpow : γu ^ (n : ℕ) =
      Units.map (algebraMap K E).toMonoidHom a := by
    apply Units.ext
    exact hγ
  have hβpow : β ^ (n : ℕ) =
      Units.map (algebraMap K E).toMonoidHom a :=
    KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK a
  let u : Eˣ := γu / β
  have hu : u ^ (n : ℕ) = 1 := by
    change (γu / β) ^ (n : ℕ) = 1
    rw [div_pow, hγpow, hβpow, div_self']
  obtain ⟨ζ, hζ⟩ :=
    KummerTheory.nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := E) n hmu u hu
  have hζβ : Units.map (algebraMap K E).toMonoidHom ζ * β = γu := by
    rw [hζ]
    exact div_mul_cancel γu β
  have hβζ : β =
      (Units.map (algebraMap K E).toMonoidHom ζ)⁻¹ * γu := by
    have h := congrArg
      (fun x : Eˣ => (Units.map (algebraMap K E).toMonoidHom ζ)⁻¹ * x) hζβ
    simpa only [inv_mul_cancel_left] using h
  have hβζE : (β : E) =
      ((Units.map (algebraMap K E).toMonoidHom ζ : Eˣ) : E)⁻¹ * γ := by
    have h := congrArg (fun x : Eˣ => (x : E)) hβζ
    simpa only [Units.val_mul, Units.val_inv_eq_inv_val, γu, Units.val_mk0] using h
  have hβmem : (β : E) ∈ IntermediateField.adjoin K {γ} := by
    rw [hβζE]
    have hζmem : ((Units.map (algebraMap K E).toMonoidHom ζ : Eˣ) : E) ∈
        IntermediateField.adjoin K {γ} := by
      rw [Units.coe_map]
      exact IntermediateField.algebraMap_mem _ (ζ : K)
    exact mul_mem (inv_mem hζmem)
      (IntermediateField.subset_adjoin K {γ} (Set.mem_singleton γ))
  have hle : IntermediateField.adjoin K {(β : E)} ≤
      IntermediateField.adjoin K {γ} := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hx' : x = (β : E) := Set.mem_singleton_iff.mp hx
    rw [hx']
    exact hβmem
  have htop := KummerTheory.chosenSimpleKummerExtension_adjoin_root_eq_top K n hnK a
  exact top_unique (htop ▸ hle)

/-- Every monic irreducible factor of `X^n - a` defines the same Kummer
extension, because all of its roots are scalar multiples of the chosen one. -/
theorem adjoinRoot_factor_equiv_chosenSimpleKummer
    (K : Type) [Field K] (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ)
    (f : Polynomial K) (hfmonic : f.Monic) (hfirr : Irreducible f)
    (hfp : f ∣ Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)) :
    Nonempty (AdjoinRoot f ≃ₐ[K]
      KummerTheory.chosenSimpleKummerExtension K n hnK a) := by
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  let p : Polynomial K := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
  let β : E := KummerTheory.chosenSimpleKummerRootUnit K n hnK a
  have hβpow : β ^ (n : ℕ) = algebraMap K E (a : K) := by
    simpa only [E, β, Units.val_pow_eq_pow_val, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using
      congrArg (fun u : Eˣ => (u : E))
        (KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK a)
  obtain ⟨ζ, hζ⟩ := hmu
  have hprim : IsPrimitiveRoot ζ (n : ℕ) :=
    (mem_primitiveRoots n.pos).1 hζ
  have hsplit : (p.map (algebraMap K E)).Splits := by
    dsimp only [p]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      (hprim.map_of_injective (algebraMap K E).injective) hβpow
  have hpne : p.map (algebraMap K E) ≠ 0 := by
    dsimp only [p]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    exact Polynomial.X_pow_sub_C_ne_zero n.pos _
  have hsplitf : (f.map (algebraMap K E)).Splits :=
    hsplit.of_dvd hpne (Polynomial.map_dvd (algebraMap K E) hfp)
  have hfd : (f.map (algebraMap K E)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K E).injective]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hfirr)
  let γ : E := Polynomial.rootOfSplits hsplitf hfd
  have hγf : Polynomial.aeval γ f = 0 := by
    simpa only [Polynomial.aeval_def, Polynomial.eval_map] using
      (Polynomial.eval_rootOfSplits hsplitf hfd)
  have hγp : Polynomial.aeval γ p = 0 := by
    obtain ⟨g, hg⟩ := hfp
    change Polynomial.aeval γ (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)) = 0
    rw [hg, map_mul, hγf, zero_mul]
  have hγpow : γ ^ (n : ℕ) = algebraMap K E (a : K) := by
    have h := hγp
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_eq_zero] at h
    exact h
  have hγgen : IntermediateField.adjoin K {γ} = ⊤ :=
    adjoin_root_eq_top_of_pow_eq K n hnK ⟨ζ, hζ⟩ a γ hγpow
  have hγint : IsIntegral K γ := by
    apply IsIntegral.of_pow n.pos
    rw [hγpow]
    exact isIntegral_algebraMap
  have hminpoly : f = minpoly K γ :=
    minpoly.eq_of_irreducible_of_monic hfirr hγf hfmonic
  let e : AdjoinRoot f ≃ₐ[K] E :=
    (AdjoinRoot.algEquivOfEq K f (minpoly K γ) hminpoly).trans
      ((IntermediateField.adjoinRootEquivAdjoin K hγint).trans
        ((IntermediateField.equivOfEq hγgen).trans
          IntermediateField.topEquiv))
  exact ⟨e⟩

/-- For coprime monic polynomials, the norm from an adjunction algebra is the
product of the norms from the two factors. -/
theorem adjoinRoot_norm_decompose_coprime
    (K : Type) [Field K] (q r : Polynomial K)
    (hq : q.Monic) (hr : r.Monic) (hqr : IsCoprime q r) :
    ∃ e : AdjoinRoot (q * r) ≃ₐ[K] (AdjoinRoot q × AdjoinRoot r),
      ∀ y : AdjoinRoot (q * r),
        Algebra.norm K y =
          Algebra.norm K (e y).1 * Algebra.norm K (e y).2 := by
  let I : Ideal (Polynomial K) := Ideal.span {q}
  let J : Ideal (Polynomial K) := Ideal.span {r}
  have hIJ : Ideal.span ({q * r} : Set (Polynomial K)) = I * J := by
    change Ideal.span {q * r} = Ideal.span {q} * Ideal.span {r}
    exact (Ideal.span_singleton_mul_span_singleton q r).symm
  have hIcoprime : IsCoprime I J :=
    (Ideal.isCoprime_span_singleton_iff q r).2 hqr
  let eRing : AdjoinRoot (q * r) ≃+* (AdjoinRoot q × AdjoinRoot r) :=
    (Ideal.quotEquivOfEq hIJ).trans
      (Ideal.quotientMulEquivQuotientProd I J hIcoprime)
  let e : AdjoinRoot (q * r) ≃ₐ[K] (AdjoinRoot q × AdjoinRoot r) :=
    AlgEquiv.ofRingEquiv (f := eRing) (fun _ => rfl)
  have : Module.Free K (AdjoinRoot q) := hq.free_adjoinRoot
  have : Module.Finite K (AdjoinRoot q) := hq.finite_adjoinRoot
  have : Module.Free K (AdjoinRoot r) := hr.free_adjoinRoot
  have : Module.Finite K (AdjoinRoot r) := hr.finite_adjoinRoot
  refine ⟨e, ?_⟩
  intro y
  calc
    Algebra.norm K y = Algebra.norm K (e y) :=
      (Algebra.norm_eq_of_algEquiv e y).symm
    _ = Algebra.norm K (e y).1 * Algebra.norm K (e y).2 :=
      norm_prod_apply K (AdjoinRoot q) (AdjoinRoot r) (e y)

/-- The norm of a unit from any monic factor of `X^n - a` is a norm from the
chosen simple Kummer extension. This includes reducible factors. -/
theorem adjoinRoot_factor_norm_is_chosenSimpleKummerNorm
    (K : Type) [Field K] (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ)
    (f : Polynomial K) (hfmonic : f.Monic)
    (hfp : f ∣ Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K))
    (y : (AdjoinRoot f)ˣ) :
    ∃ z : (KummerTheory.chosenSimpleKummerExtension K n hnK a)ˣ,
      Algebra.norm K (y : AdjoinRoot f) =
        Algebra.norm K
          (z : KummerTheory.chosenSimpleKummerExtension K n hnK a) := by
  let p : Polynomial K := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  have hpsep : p.Separable :=
    Polynomial.separable_X_pow_sub_C (a : K) hnK (Units.ne_zero a)
  suffices h : ∀ d : ℕ, ∀ g : Polynomial K, g.natDegree = d → g.Monic →
      g ∣ p → ∀ u : (AdjoinRoot g)ˣ,
        ∃ v : Eˣ, Algebra.norm K (u : AdjoinRoot g) = Algebra.norm K (v : E) from
    h f.natDegree f rfl hfmonic hfp y
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro g hgd hgmonic hgp u
    by_cases hd : d = 0
    · have hg1 : g = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero hgmonic (hgd.trans hd)
      subst g
      have hsub : Subsingleton (AdjoinRoot (1 : Polynomial K)) := by
        change Subsingleton ((Polynomial K) ⧸ Ideal.span {1})
        exact Ideal.Quotient.subsingleton_iff.mpr (by simp)
      have hu1 : (u : AdjoinRoot (1 : Polynomial K)) = 1 :=
        Subsingleton.elim _ _
      refine ⟨1, ?_⟩
      simp only [hu1, map_one, Units.val_one]
    · have hgpos : 0 < g.natDegree := by omega
      obtain ⟨q, hqmonic, hqirr, hqg⟩ :=
        Polynomial.exists_monic_irreducible_factor g
          (Polynomial.not_isUnit_of_natDegree_pos g hgpos)
      obtain ⟨r, hgr⟩ := hqg
      have hrmonic : r.Monic := by
        apply hqmonic.of_mul_monic_left
        rw [← hgr]
        exact hgmonic
      have hqdiv : q ∣ p := dvd_trans ⟨r, hgr⟩ hgp
      have hrdiv : r ∣ p := by
        apply dvd_trans ?_ hgp
        rw [hgr]
        exact dvd_mul_left r q
      have hgsep : g.Separable := hpsep.of_dvd hgp
      have hqr : IsCoprime q r := by
        apply Polynomial.Separable.isCoprime
        rw [← hgr]
        exact hgsep
      have hqpos : 0 < q.natDegree :=
        Polynomial.natDegree_pos_iff_degree_pos.mpr
          (Polynomial.degree_pos_of_irreducible hqirr)
      have hrlt : r.natDegree < d := by
        have hdeg : d = q.natDegree + r.natDegree := by
          calc
            d = g.natDegree := hgd.symm
            _ = (q * r).natDegree := by rw [hgr]
            _ = q.natDegree + r.natDegree :=
              Polynomial.natDegree_mul hqmonic.ne_zero hrmonic.ne_zero
        omega
      obtain ⟨eqv, hnorm⟩ :=
        adjoinRoot_norm_decompose_coprime K q r hqmonic hrmonic hqr
      let eg : AdjoinRoot g ≃ₐ[K] (AdjoinRoot q × AdjoinRoot r) :=
        (AdjoinRoot.algEquivOfEq K g (q * r) hgr).trans eqv
      let uq : (AdjoinRoot q)ˣ :=
        Units.map ((MonoidHom.fst _ _).comp eg.toMonoidHom) u
      let ur : (AdjoinRoot r)ˣ :=
        Units.map ((MonoidHom.snd _ _).comp eg.toMonoidHom) u
      obtain ⟨eq⟩ :=
        adjoinRoot_factor_equiv_chosenSimpleKummer K n hnK hmu a q
          hqmonic hqirr hqdiv
      let vq : Eˣ := Units.map eq.toMonoidHom uq
      obtain ⟨vr, hvr⟩ := ih r.natDegree hrlt r rfl hrmonic hrdiv ur
      have huq : Algebra.norm K (eg (u : AdjoinRoot g)).1 =
          Algebra.norm K (vq : E) := by
        change Algebra.norm K (eg (u : AdjoinRoot g)).1 =
          Algebra.norm K (eq (eg (u : AdjoinRoot g)).1)
        exact (Algebra.norm_eq_of_algEquiv eq _).symm
      have hur : Algebra.norm K (eg (u : AdjoinRoot g)).2 =
          Algebra.norm K (vr : E) := hvr
      refine ⟨vq * vr, ?_⟩
      calc
        Algebra.norm K (u : AdjoinRoot g) =
            Algebra.norm K (eg (u : AdjoinRoot g)).1 *
              Algebra.norm K (eg (u : AdjoinRoot g)).2 := by
          rw [show Algebra.norm K (u : AdjoinRoot g) =
            Algebra.norm K ((AdjoinRoot.algEquivOfEq K g (q * r) hgr)
              (u : AdjoinRoot g)) from
                (Algebra.norm_eq_of_algEquiv
                  (AdjoinRoot.algEquivOfEq K g (q * r) hgr) _).symm]
          exact hnorm _
        _ = Algebra.norm K (vq : E) * Algebra.norm K (vr : E) := by
          rw [huq, hur]
        _ = Algebra.norm K ((vq * vr : Eˣ) : E) := by
          simp only [Units.val_mul, map_mul]

/-- For the (possibly reducible) canonical Kummer algebra, the norm image on
units agrees with that of the chosen simple Kummer extension. -/
theorem adjoinRoot_norm_iff_chosenSimpleKummerNorm
    (K : Type) [Field K] (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    (∃ y : (AdjoinRoot
          (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)))ˣ,
        Algebra.norm K
          (y : AdjoinRoot
            (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K))) = (b : K)) ↔
      ∃ z : (KummerTheory.chosenSimpleKummerExtension K n hnK a)ˣ,
        Algebra.norm K
          (z : KummerTheory.chosenSimpleKummerExtension K n hnK a) = (b : K) := by
  let p : Polynomial K := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  obtain ⟨r, hrmonic, hrdiv, e, hnorm⟩ :=
    adjoinRoot_norm_decompose_chosenMinpoly K n hnK a
  change (∃ y : (AdjoinRoot p)ˣ, Algebra.norm K (y : AdjoinRoot p) = (b : K)) ↔
    ∃ z : Eˣ, Algebra.norm K (z : E) = (b : K)
  constructor
  · rintro ⟨y, hy⟩
    let t : (E × AdjoinRoot r)ˣ := Units.map e.toMonoidHom y
    let z : Eˣ := Units.map (MonoidHom.fst _ _) t
    let w : (AdjoinRoot r)ˣ := Units.map (MonoidHom.snd _ _) t
    obtain ⟨v, hv⟩ :=
      adjoinRoot_factor_norm_is_chosenSimpleKummerNorm K n hnK hmu a r
        hrmonic hrdiv w
    refine ⟨z * v, ?_⟩
    have hzw : Algebra.norm K (y : AdjoinRoot p) =
        Algebra.norm K (z : E) * Algebra.norm K (w : AdjoinRoot r) :=
      hnorm (y : AdjoinRoot p)
    calc
      Algebra.norm K ((z * v : Eˣ) : E) =
          Algebra.norm K (z : E) * Algebra.norm K (v : E) := by
            simp only [Units.val_mul, map_mul]
      _ = Algebra.norm K (y : AdjoinRoot p) := by rw [← hv, ← hzw]
      _ = (b : K) := hy
  · rintro ⟨z, hz⟩
    let t : (E × AdjoinRoot r)ˣ := MulEquiv.prodUnits.symm (z, 1)
    let y : (AdjoinRoot p)ˣ := Units.map e.symm.toMonoidHom t
    refine ⟨y, ?_⟩
    have het : e (y : AdjoinRoot p) = ((z : E), 1) := by
      calc
        e (y : AdjoinRoot p) = e (e.symm (t : E × AdjoinRoot r)) := rfl
        _ = (t : E × AdjoinRoot r) := e.apply_symm_apply _
        _ = ((z : E), 1) := rfl
    rw [hnorm (y : AdjoinRoot p), het]
    simpa only [map_one, mul_one] using hz

end LocalClassFieldTheory.Kummer

end

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraNormIffSimpleRadicalNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norms from a Kummer algebra and a simple radical field

The canonical algebra `K[X] / (X^n - a)` need not be a field.  When `K`
contains the `n`-th roots of unity and `n` is nonzero in `K`, its norm image
on units nevertheless agrees with the norm image of a field generated by an
`n`-th root of `a`.  One root works simultaneously for every target value.
-/

namespace ClassFieldTheory

/-- There is an `n`-th root of `a` whose simple radical extension has exactly
the same norm values on units as the possibly reducible Kummer algebra. -/
theorem kummerAlgebra_norm_iff_simpleRadicalNorm
    (K : Type) [Field K] (n : ℕ+)
    (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) :
    ∃ β : SeparableClosure K,
      β ^ (n : ℕ) = algebraMap K (SeparableClosure K) (a : K) ∧
      ∀ b : Kˣ,
        (∃ y : (KummerAlgebra K n a)ˣ,
          Algebra.norm K (y : KummerAlgebra K n a) = (b : K)) ↔
        ∃ z : (IntermediateField.adjoin K {β})ˣ,
          Algebra.norm K (z.val : IntermediateField.adjoin K {β}) = (b : K) := by
  refine ⟨KummerTheory.chosenSimpleKummerRoot K n hnK a,
    KummerTheory.chosenSimpleKummerRoot_pow K n hnK a, ?_⟩
  intro b
  exact LocalClassFieldTheory.Kummer.adjoinRoot_norm_iff_chosenSimpleKummerNorm
    K n hnK hmu a b

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.KummerExponentTower
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Divisibility of simple Kummer extensions

If `m ∣ n` and the base contains `μₘ`, an `m`-th root of `a` differs from
the `(n/m)`-th power of an `n`-th root by a base-field root of unity. Thus
the chosen simple extensions form an actual tower in the separable closure.
-/

noncomputable section

namespace LocalClassFieldTheory.Kummer

/-- A simple `m`-Kummer extension is contained in the corresponding
`n`-Kummer extension when `m ∣ n`. -/
theorem chosenSimpleKummerExtension_le_of_dvd
    (K : Type) [Field K]
    (m n : ℕ+) (hmK : ((m : ℕ) : K) ≠ 0)
    (hnK : ((n : ℕ) : K) ≠ 0)
    (hmuM : (primitiveRoots (m : ℕ) K).Nonempty)
    (hmn : (m : ℕ) ∣ (n : ℕ)) (a : Kˣ) :
    KummerTheory.chosenSimpleKummerExtension K m hmK a ≤
      KummerTheory.chosenSimpleKummerExtension K n hnK a := by
  obtain ⟨q, hq⟩ := hmn
  let Ω := SeparableClosure K
  let αm : Ω := KummerTheory.chosenSimpleKummerRoot K m hmK a
  let αn : Ω := KummerTheory.chosenSimpleKummerRoot K n hnK a
  let Em := KummerTheory.chosenSimpleKummerExtension K m hmK a
  let En := KummerTheory.chosenSimpleKummerExtension K n hnK a
  have hαm : αm ^ (m : ℕ) = algebraMap K Ω (a : K) :=
    KummerTheory.chosenSimpleKummerRoot_pow K m hmK a
  have hαn : αn ^ (n : ℕ) = algebraMap K Ω (a : K) :=
    KummerTheory.chosenSimpleKummerRoot_pow K n hnK a
  have hαmne : αm ≠ 0 := by
    intro hz
    rw [hz, zero_pow m.pos.ne'] at hαm
    exact ((map_ne_zero (algebraMap K Ω)).2 (Units.ne_zero a)) hαm.symm
  have hαnne : αn ≠ 0 := by
    intro hz
    rw [hz, zero_pow n.pos.ne'] at hαn
    exact ((map_ne_zero (algebraMap K Ω)).2 (Units.ne_zero a)) hαn.symm
  let um : Ωˣ := Units.mk0 αm hαmne
  let un : Ωˣ := Units.mk0 αn hαnne
  let ι : Kˣ →* Ωˣ := Units.map (algebraMap K Ω).toMonoidHom
  have humpow : um ^ (m : ℕ) = ι a := by
    apply Units.ext
    exact hαm
  have hunpow : un ^ (n : ℕ) = ι a := by
    apply Units.ext
    exact hαn
  have hqm : q * (m : ℕ) = (n : ℕ) := by
    rw [mul_comm, ← hq]
  let u : Ωˣ := un ^ q / um
  have hu : u ^ (m : ℕ) = 1 := by
    change (un ^ q / um) ^ (m : ℕ) = 1
    rw [div_pow, ← pow_mul, hqm, hunpow, humpow, div_self']
  obtain ⟨ζ, hζ⟩ :=
    KummerTheory.nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := Ω) m hmuM u hu
  have hζmul : ι ζ * um = un ^ q := by
    rw [hζ]
    exact div_mul_cancel (un ^ q) um
  have hum : um = (ι ζ)⁻¹ * un ^ q := by
    calc
      um = (ι ζ)⁻¹ * (ι ζ * um) := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = (ι ζ)⁻¹ * un ^ q := by rw [hζmul]
  have hαmval : αm = (algebraMap K Ω (ζ : K))⁻¹ * αn ^ q := by
    have h := congrArg Units.val hum
    dsimp only [um, un, ι] at h
    simpa only [Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.coe_map, Units.val_mk0,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using h
  have hαmmem : αm ∈ En := by
    rw [hαmval]
    have hζmem : algebraMap K Ω (ζ : K) ∈ En :=
      En.algebraMap_mem (ζ : K)
    have hαnmem : αn ∈ En :=
      IntermediateField.subset_adjoin K {αn} (Set.mem_singleton αn)
    exact mul_mem (inv_mem hζmem) (pow_mem hαnmem q)
  change IntermediateField.adjoin K {αm} ≤ En
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  have hx' : x = αm := Set.mem_singleton_iff.mp hx
  rw [hx']
  exact hαmmem

end LocalClassFieldTheory.Kummer

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.LocalHilbertExponentCompatibility
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Compatibility of local Hilbert symbols at divisible exponents

The source Hilbert symbol uses its first argument as the local Artin input
and its second as the Kummer radical. Artin restriction along the actual
simple Kummer tower makes its values compatible as the exponent varies.
-/

noncomputable section

namespace LocalClassFieldTheory.Kummer

open RamificationTheory

/-- If `m ∣ n`, the exponent-`m` Hilbert value is the `(n/m)`-th power of
the exponent-`n` value, compared as units of the base field. -/
theorem localHilbertSymbol_exponentCompatibility
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (m n : ℕ+) (hmK : ((m : ℕ) : K) ≠ 0)
    (hnK : ((n : ℕ) : K) ≠ 0)
    (hmuM : (primitiveRoots (m : ℕ) K).Nonempty)
    (hmuN : (primitiveRoots (n : ℕ) K).Nonempty)
    (hmn : (m : ℕ) ∣ (n : ℕ)) (a b : Kˣ) :
    (localHilbertSymbol K m hmK hmuM a b).1 =
      (localHilbertSymbol K n hnK hmuN a b).1 ^ ((n : ℕ) / (m : ℕ)) := by
  obtain ⟨q, hq⟩ := hmn
  have hqm : q * (m : ℕ) = (n : ℕ) := by
    rw [mul_comm, ← hq]
  have hdiv : (n : ℕ) / (m : ℕ) = q := by
    rw [hq, Nat.mul_div_cancel_left _ m.pos]
  rw [hdiv]
  let Em := KummerTheory.chosenSimpleKummerExtension K m hmK b
  let En := KummerTheory.chosenSimpleKummerExtension K n hnK b
  let hEF : Em ≤ En :=
    chosenSimpleKummerExtension_le_of_dvd K m n hmK hnK hmuM ⟨q, hq⟩ b
  let : FiniteDimensional K Em :=
    KummerTheory.chosenSimpleKummerExtension_finiteDimensional K m hmK b
  let : FiniteDimensional K En :=
    KummerTheory.chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K Em :=
    KummerTheory.chosenSimpleKummerExtension_isAbelianGalois K m hmK hmuM b
  let : IsAbelianGalois K En :=
    KummerTheory.chosenSimpleKummerExtension_isAbelianGalois K n hnK hmuN b
  let βm : Emˣ := KummerTheory.chosenSimpleKummerRootUnit K m hmK b
  let βn : Enˣ := KummerTheory.chosenSimpleKummerRootUnit K n hnK b
  let βmN : Enˣ := Units.map (IntermediateField.inclusion hEF).toMonoidHom βm
  let σm : Gal(Em/K) :=
    chosenSimpleKummerNormResidueAutomorphism K m hmK hmuM b a
  let σn : Gal(En/K) :=
    chosenSimpleKummerNormResidueAutomorphism K n hnK hmuN b a
  have hrestrict :
      intermediateFieldRestrictNormalHom Em En hEF σn = σm := by
    change intermediateFieldRestrictNormalHom Em En hEF
        (LocalClassFieldTheory.abelianLocalArtinMonoidHom K En a) =
      LocalClassFieldTheory.abelianLocalArtinMonoidHom K Em a
    exact DFunLike.congr_fun
      (LocalClassFieldTheory.abelianLocalArtinMonoidHom_restrict K Em En hEF) a
  have hβmN : βmN ^ (m : ℕ) =
      Units.map (algebraMap K En).toMonoidHom b := by
    change (Units.map (IntermediateField.inclusion hEF).toMonoidHom βm) ^
        (m : ℕ) = _
    rw [← map_pow, KummerTheory.chosenSimpleKummerRootUnit_pow]
    apply Units.ext
    rfl
  have hβnq : (βn ^ q) ^ (m : ℕ) =
      Units.map (algebraMap K En).toMonoidHom b := by
    rw [← pow_mul, hqm]
    exact KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK b
  have hratio : (βmN / βn ^ q) ^ (m : ℕ) = 1 := by
    rw [div_pow, hβmN, hβnq, div_self']
  obtain ⟨ζ, hζ⟩ :=
    KummerTheory.nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := En) m hmuM (βmN / βn ^ q) hratio
  have hrootEq :
      KummerTheory.rootQuotient (K := K) (L := En) βmN σn =
        KummerTheory.rootQuotient (K := K) (L := En) (βn ^ q) σn := by
    apply div_eq_one.mp
    rw [KummerTheory.rootQuotient_changeRoot]
    rw [← hζ]
    exact KummerTheory.rootQuotient_algebraMap_unit ζ σn
  have hrootPow :
      KummerTheory.rootQuotient (K := K) (L := En) (βn ^ q) σn =
        (KummerTheory.rootQuotient (K := K) (L := En) βn σn) ^ q := by
    apply Units.ext
    simp only [KummerTheory.rootQuotient, AlgEquiv.smul_units_def,
      Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.coe_map]
    rw [map_pow, div_pow]
  have hmval :
      Units.map (algebraMap K Em).toMonoidHom
          (localHilbertSymbol K m hmK hmuM a b).1 =
        KummerTheory.rootQuotient (K := K) (L := Em) βm σm := by
    have h := congrArg Subtype.val
      (localHilbertSymbol_map_eq_rootQuotient K m hmK hmuM a b)
    change Units.map (algebraMap K Em).toMonoidHom
        (localHilbertSymbol K m hmK hmuM a b).1 =
      KummerTheory.rootQuotient (K := K) (L := Em) βm σm at h
    exact h
  have hnval :
      Units.map (algebraMap K En).toMonoidHom
          (localHilbertSymbol K n hnK hmuN a b).1 =
        KummerTheory.rootQuotient (K := K) (L := En) βn σn := by
    have h := congrArg Subtype.val
      (localHilbertSymbol_map_eq_rootQuotient K n hnK hmuN a b)
    change Units.map (algebraMap K En).toMonoidHom
        (localHilbertSymbol K n hnK hmuN a b).1 =
      KummerTheory.rootQuotient (K := K) (L := En) βn σn at h
    exact h
  apply Units.map_injective (algebraMap K En).injective
  calc
    Units.map (algebraMap K En).toMonoidHom
        (localHilbertSymbol K m hmK hmuM a b).1 =
      Units.map (IntermediateField.inclusion hEF).toMonoidHom
        (KummerTheory.rootQuotient (K := K) (L := Em) βm σm) := by
          rw [← hmval]
          apply Units.ext
          rfl
    _ = KummerTheory.rootQuotient (K := K) (L := En) βmN σn := by
      rw [← hrestrict]
      exact (KummerTheory.rootQuotient_map_intermediateFieldInclusion
        Em En hEF βm σn).symm
    _ = KummerTheory.rootQuotient (K := K) (L := En) (βn ^ q) σn := hrootEq
    _ = (KummerTheory.rootQuotient (K := K) (L := En) βn σn) ^ q := hrootPow
    _ = Units.map (algebraMap K En).toMonoidHom
          ((localHilbertSymbol K n hnK hmuN a b).1 ^ q) := by
      rw [← hnval, ← map_pow]

end LocalClassFieldTheory.Kummer

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FiniteAbelianFamilyUnramifiedCompositum
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# An unramified factor large enough for finite Artin rigidity

For a finite abelian local extension `E`, adjoining the unramified extension
of degree divisible by `|Gal(E/K)|` produces a Galois group annihilated by
that degree. Restriction to the unramified factor sends the normalized Artin
value of a valuation-one unit to a generator. These are the two field-level
inputs to cyclic-quotient rigidity.
-/

noncomputable section

namespace LocalClassFieldTheory

open RamificationTheory LocalFieldTheory
open scoped ValuativeRel

/-- The Galois group of the compositum is annihilated by the unramified
degree when that degree is divisible by the size of the first Galois group. -/
theorem finiteAbelianUnramifiedCompositum_pow_eq_one
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (d : ℕ) (hd : 0 < d)
    (hcard : Nat.card (E ≃ₐ[K] E) ∣ d) :
    ∀ σ : Gal(↑(E ⊔ localFiniteUnramifiedField K d hd) / K),
      σ ^ d = 1 := by
  let U := localFiniteUnramifiedField K d hd
  let F := E ⊔ U
  let rE := intermediateFieldRestrictNormalHom E F le_sup_left
  let rU := intermediateFieldRestrictNormalHom U F le_sup_right
  have hUcard : Nat.card (U ≃ₐ[K] U) = d := by
    rw [IsGalois.card_aut_eq_finrank]
    exact localFiniteUnramifiedField_finrank K d hd
  have hinj : Function.Injective (rE.prod rU) :=
    intermediateFieldRestrictNormalHom_prod_injective_of_sup_eq
      K E U F le_sup_left le_sup_right rfl
  intro σ
  apply hinj
  change (rE.prod rU) (σ ^ d) = (rE.prod rU) 1
  apply Prod.ext
  · change rE (σ ^ d) = rE 1
    rw [map_pow, map_one]
    exact (orderOf_dvd_iff_pow_eq_one).mp
      ((orderOf_dvd_natCard (rE σ)).trans hcard)
  · change rU (σ ^ d) = rU 1
    rw [map_pow, map_one]
    exact (orderOf_dvd_iff_pow_eq_one).mp
      (hUcard ▸ orderOf_dvd_natCard (rU σ))

/-- Restriction of the canonical local Artin value of a valuation-one unit
generates the Galois group of the standard unramified extension. -/
theorem finiteAbelianArtin_unramifiedRestriction_zpowers_eq_top
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d)
    (F : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K F] [IsAbelianGalois K F]
    (hUF : localFiniteUnramifiedField K d hd ≤ F)
    (u : Kˣ)
    (hu : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul u) = 1) :
    Subgroup.zpowers
      (intermediateFieldRestrictNormalHom
        (localFiniteUnramifiedField K d hd) F hUF
        (abelianLocalArtinMap K F u)) = ⊤ := by
  let U := localFiniteUnramifiedField K d hd
  let rU := intermediateFieldRestrictNormalHom U F hUF
  have hrestrict : rU (abelianLocalArtinMap K F u) =
      arithmeticFrobeniusOfUnramifiedValuation K U := by
    have h := DFunLike.congr_fun
      (abelianLocalArtinMap_restrict K U F hUF) u
    change rU (abelianLocalArtinMap K F u) =
      abelianLocalArtinMap K U u at h
    exact h.trans (ClassFieldTheory.finiteAbelianLocalArtinMap_uniformizer K U u hu)
  have hUcard : Nat.card (U ≃ₐ[K] U) = d := by
    rw [IsGalois.card_aut_eq_finrank]
    exact localFiniteUnramifiedField_finrank K d hd
  apply (Subgroup.card_eq_iff_eq_top
    (Subgroup.zpowers (rU (abelianLocalArtinMap K F u)))).mp
  calc
    Nat.card (Subgroup.zpowers (rU (abelianLocalArtinMap K F u))) =
        orderOf (rU (abelianLocalArtinMap K F u)) := Nat.card_zpowers _
    _ = d := by
      rw [hrestrict]
      exact localFiniteUnramifiedField_arithmeticFrobenius_order K d hd
    _ = Nat.card (U ≃ₐ[K] U) := hUcard.symm

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.UnramifiedLubinTateDiagonal
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The unramified--Lubin--Tate diagonal field

This module is the standard-uniformizer specialization of
`LubinTateUniformizerDiagonal`.  The construction itself is carried out for
an arbitrary explicit uniformizer there; specializing it here keeps the
canonical API definitionally aligned with that reusable construction.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.IsNonarchimedeanLocalField
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open LubinTate

/-- With the canonical spectral valuation, a standard Lubin--Tate level has
residue degree one over the topology-first local base field. -/
theorem standardLubinTateLevel_spectral_inertiaDeg_eq_one
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) :
    let hπ := standardLocalFieldUniformizer_isUniformizer K
    let T := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K T :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : NontriviallyNormedField T :=
      finiteExtensionSpectralNormedField K T
    letI : ValuativeRel T :=
      finiteExtensionSpectralValuativeRel K T
    letI : IsNonarchimedeanLocalField T :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K T
    letI : Valuation.HasExtension (ValuativeRel.valuation K)
        (ValuativeRel.valuation T) :=
      finiteExtensionSpectralValuation_hasExtension K T
    letI :
        (LocalFieldTheory.localCompleteDVF K).valuation.HasExtension
          (LocalFieldTheory.localCompleteDVF T).valuation :=
      localCompleteDVFValuation_hasExtension K T
    (LocalFieldTheory.localCompleteDVF T).maximalIdeal.inertiaDeg
      (LocalFieldTheory.localCompleteDVF K).valuationSubring = 1 := by
  simpa only using lubinTateLevel_spectral_inertiaDeg_eq_one K
    (standardLocalFieldUniformizer_isUniformizer K) n

/-- The canonical degree-`d` unramified field and the standard Lubin--Tate
level have trivial intersection in the chosen separable closure. -/
theorem localFiniteUnramifiedField_inf_standardLubinTateLevelField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) (n : ℕ) :
    localFiniteUnramifiedField K d hd ⊓
        standardLubinTateLevelField
          (standardLocalFieldUniformizer_isUniformizer K) n =
      ⊥ := by
  simpa only using localFiniteUnramifiedField_inf_lubinTateLevelField K
    (standardLocalFieldUniformizer_isUniformizer K) d hd n

/-- The canonical unramified field and standard Lubin--Tate level are
linearly disjoint over the local base field. -/
theorem localFiniteUnramifiedField_linearDisjoint_standardLubinTateLevelField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (localFiniteUnramifiedField K d hd).LinearDisjoint
      (standardLubinTateLevelField
        (standardLocalFieldUniformizer_isUniformizer K) n) := by
  simpa only using
    localFiniteUnramifiedField_linearDisjoint_lubinTateLevelField K
      (standardLocalFieldUniformizer_isUniformizer K) d hd n

/-- The standard-uniformizer instance of the unramified--Lubin--Tate
diagonal compositum. -/
abbrev standardLubinTateDiagonalCompositumField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    IntermediateField K (SeparableClosure K) :=
  lubinTateUniformizerDiagonalCompositumField K
    (standardLocalFieldUniformizer_isUniformizer K) n u

/-- The standard diagonal compositum is finite over the base field. -/
theorem standardLubinTateDiagonalCompositumField_finiteDimensional
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    FiniteDimensional K
      (standardLubinTateDiagonalCompositumField K n u) := by
  simpa only using
    lubinTateUniformizerDiagonalCompositumField_finiteDimensional K
      (standardLocalFieldUniformizer_isUniformizer K) n u

/-- The standard diagonal compositum is Galois over the base field. -/
theorem standardLubinTateDiagonalCompositumField_isGalois
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    IsGalois K (standardLubinTateDiagonalCompositumField K n u) := by
  simpa only using lubinTateUniformizerDiagonalCompositumField_isGalois K
    (standardLocalFieldUniformizer_isUniformizer K) n u

/-- The standard-uniformizer diagonal automorphism, restricting to arithmetic
Frobenius on the unramified factor and inverse unit action on the level. -/
abbrev standardLubinTateDiagonalAutomorphism
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    Gal((standardLubinTateDiagonalCompositumField K n u) / K) :=
  lubinTateUniformizerDiagonalAutomorphism K
    (standardLocalFieldUniformizer_isUniformizer K) n u

/-- The field fixed by the standard-uniformizer diagonal automorphism. -/
abbrev standardLubinTateDiagonalFixedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    IntermediateField K
      (standardLubinTateDiagonalCompositumField K n u) :=
  lubinTateUniformizerDiagonalFixedField K
    (standardLocalFieldUniformizer_isUniformizer K) n u

/-- The standard diagonal fixed field has the degree of its Lubin--Tate
level; the auxiliary unramified factor disappears after taking fixed points. -/
theorem standardLubinTateDiagonalFixedField_finrank
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    Module.finrank K (standardLubinTateDiagonalFixedField K n u) =
      Module.finrank K
        (standardLubinTateLevelField
          (standardLocalFieldUniformizer_isUniformizer K) n) := by
  simpa only using lubinTateUniformizerDiagonalFixedField_finrank K
    (standardLocalFieldUniformizer_isUniformizer K) n u

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FiniteAbelianFamilySubgroupKernel
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Subgroup data of coherent finite local reciprocity families

At a fixed finite abelian stage, every Galois subgroup is the fixing subgroup
of an intermediate field. Transporting that field into the chosen separable
closure lets the common norm-kernel and tower conditions compare two Artin
families on every Galois subgroup.
-/

noncomputable section

namespace LocalClassFieldTheory

open ClassFieldTheory

/-- If two coherent families have the same norm kernels, membership in any
Galois subgroup for one family implies membership for the other. Applying
the result with the two families swapped gives equality of preimages. -/
theorem finiteAbelianArtinFamilies_subgroup_preimage_le
    (K : Type) [Field K] [TopologicalSpace K]
    (f g : (E : FiniteAbelianLocalExtension K) →
      Kˣ →ₜ* (E.1 ≃ₐ[K] E.1))
    (hfker : ∀ E : FiniteAbelianLocalExtension K,
      (f E).toMonoidHom.ker = E.normSubgroup)
    (hgker : ∀ E : FiniteAbelianLocalExtension K,
      (g E).toMonoidHom.ker = E.normSubgroup)
    (hfcoh : ∀ (E F : FiniteAbelianLocalExtension K)
      (hEF : E.1 ≤ F.1) (x : Kˣ) (y : E.1),
      IntermediateField.inclusion hEF ((f E x) y) =
        (f F x) (IntermediateField.inclusion hEF y))
    (hgcoh : ∀ (E F : FiniteAbelianLocalExtension K)
      (hEF : E.1 ≤ F.1) (x : Kˣ) (y : E.1),
      IntermediateField.inclusion hEF ((g E x) y) =
        (g F x) (IntermediateField.inclusion hEF y))
    (F : FiniteAbelianLocalExtension K)
    (S : Subgroup (F.1 ≃ₐ[K] F.1)) (x : Kˣ) :
    f F x ∈ S → g F x ∈ S := by
  let M₀ : IntermediateField K F.1 := IntermediateField.fixedField S
  let M : IntermediateField K (SeparableClosure K) := M₀.map F.1.val
  let e : M₀ ≃ₐ[K] M := IntermediateField.equivMap M₀ F.1.val
  let : FiniteDimensional K M :=
    LinearEquiv.finiteDimensional e.toLinearEquiv
  let : IsAbelianGalois K M :=
    IsAbelianGalois.of_algHom e.symm.toAlgHom
  let Mpack : FiniteAbelianLocalExtension K :=
    ⟨M, inferInstance, inferInstance⟩
  have hMF : M ≤ F.1 := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := (IntermediateField.mem_map M₀).mp hz
    exact y.property
  have heIncl (y : M₀) :
      IntermediateField.inclusion hMF (e y) = (y : F.1) := by
    apply Subtype.ext
    exact IntermediateField.coe_equivMap_apply M₀ F.1.val y
  have hFix (σ : F.1 ≃ₐ[K] F.1) :
      σ ∈ S ↔
        ∀ z : M, σ (IntermediateField.inclusion hMF z) =
          IntermediateField.inclusion hMF z := by
    rw [← IntermediateField.fixingSubgroup_fixedField S]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ z
      obtain ⟨y, rfl⟩ := e.surjective z
      rw [heIncl]
      exact hσ y y.property
    · intro hσ y hy
      let z : M₀ := ⟨y, hy⟩
      have hz := hσ (e z)
      rw [heIncl] at hz
      exact hz
  intro hσS
  have hfM : f Mpack x = 1 := by
    apply AlgEquiv.ext
    intro z
    change (f Mpack x) z = z
    apply (IntermediateField.inclusion hMF).injective
    calc
      IntermediateField.inclusion hMF ((f Mpack x) z) =
          (f F x) (IntermediateField.inclusion hMF z) :=
            hfcoh Mpack F hMF x z
      _ = IntermediateField.inclusion hMF z := (hFix (f F x)).mp hσS z
  have hnorm : x ∈ Mpack.normSubgroup := by
    rw [← hfker Mpack]
    exact hfM
  have hgM : g Mpack x = 1 := by
    have hmem : x ∈ (g Mpack).toMonoidHom.ker := by
      rw [hgker Mpack]
      exact hnorm
    exact hmem
  apply (hFix (g F x)).mpr
  intro z
  calc
    (g F x) (IntermediateField.inclusion hMF z) =
        IntermediateField.inclusion hMF ((g Mpack x) z) :=
          (hgcoh Mpack F hMF x z).symm
    _ = IntermediateField.inclusion hMF z := by rw [hgM]; rfl

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocityFamilyExt
section


















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















set_option autoImplicit false

/-!
# Uniqueness of the normalized coherent local Artin family

Norm kernels and tower compatibility alone leave an orientation ambiguity at
finite levels. Arithmetic Frobenius on unramified extensions removes it for
the entire coherent family, including ramified extensions.
-/

open scoped ValuativeRel

noncomputable section

namespace ClassFieldTheory

/-- A coherent family of finite local Artin maps is uniquely determined by
its norm kernels and its arithmetic-Frobenius normalization. The chosen
uniformizer is only used to express that normalization; the conclusion does
not depend on it. -/
theorem finiteAbelianLocalReciprocity_family_ext
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (f g : (E : FiniteAbelianLocalExtension K) →
      Kˣ →ₜ* (E.1 ≃ₐ[K] E.1))
    (hfker : ∀ E : FiniteAbelianLocalExtension K,
      (f E).toMonoidHom.ker = E.normSubgroup)
    (hgker : ∀ E : FiniteAbelianLocalExtension K,
      (g E).toMonoidHom.ker = E.normSubgroup)
    (hfcoh : ∀ (E F : FiniteAbelianLocalExtension K)
      (hEF : E.1 ≤ F.1) (x : Kˣ) (y : E.1),
      IntermediateField.inclusion hEF ((f E x) y) =
        (f F x) (IntermediateField.inclusion hEF y))
    (hgcoh : ∀ (E F : FiniteAbelianLocalExtension K)
      (hEF : E.1 ≤ F.1) (x : Kˣ) (y : E.1),
      IntermediateField.inclusion hEF ((g E x) y) =
        (g F x) (IntermediateField.inclusion hEF y))
    (hfrob : ∀ (E : FiniteAbelianLocalExtension K)
      [ValuativeRel E.1] [UniformSpace E.1] [IsUniformAddGroup E.1]
      [IsNonarchimedeanLocalField E.1]
      [Valuation.HasExtension (ValuativeRel.valuation K)
        (ValuativeRel.valuation E.1)],
      (𝓂[E.1] : Ideal 𝒪[E.1]).ramificationIdx 𝒪[K] = 1 →
      ∀ (π : 𝒪[K])
        (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K))
        (x : 𝒪[E.1]),
        ∃ z : 𝒪[E.1],
          (z : E.1) =
            (f E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹)) (x : E.1) ∧
          IsLocalRing.residue 𝒪[E.1] z =
            (IsLocalRing.residue 𝒪[E.1] x) ^ Nat.card 𝓀[K])
    (hgrob : ∀ (E : FiniteAbelianLocalExtension K)
      [ValuativeRel E.1] [UniformSpace E.1] [IsUniformAddGroup E.1]
      [IsNonarchimedeanLocalField E.1]
      [Valuation.HasExtension (ValuativeRel.valuation K)
        (ValuativeRel.valuation E.1)],
      (𝓂[E.1] : Ideal 𝒪[E.1]).ramificationIdx 𝒪[K] = 1 →
      ∀ (π : 𝒪[K])
        (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K))
        (x : 𝒪[E.1]),
        ∃ z : 𝒪[E.1],
          (z : E.1) =
            (g E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹)) (x : E.1) ∧
          IsLocalRing.residue 𝒪[E.1] z =
            (IsLocalRing.residue 𝒪[E.1] x) ^ Nat.card 𝓀[K])
    : f = g := by
  obtain ⟨π, hπ⟩ := (LocalFieldTheory.localCompleteDVF K).exists_uniformizer
  have hrestrict
      (a : (E : FiniteAbelianLocalExtension K) →
        Kˣ →ₜ* (E.1 ≃ₐ[K] E.1))
      (hcoh : ∀ (E F : FiniteAbelianLocalExtension K)
        (hEF : E.1 ≤ F.1) (x : Kˣ) (y : E.1),
        IntermediateField.inclusion hEF ((a E x) y) =
          (a F x) (IntermediateField.inclusion hEF y))
      (E F : FiniteAbelianLocalExtension K)
      (hEF : E.1 ≤ F.1) (x : Kˣ) :
      RamificationTheory.intermediateFieldRestrictNormalHom E.1 F.1 hEF
          (a F x) = a E x := by
    apply AlgEquiv.ext
    intro y
    apply Subtype.ext
    change
      E.1.val ((RamificationTheory.intermediateFieldRestrictNormalHom
        E.1 F.1 hEF (a F x)) y) = E.1.val ((a E x) y)
    calc
      E.1.val ((RamificationTheory.intermediateFieldRestrictNormalHom
          E.1 F.1 hEF (a F x)) y) =
          F.1.val ((a F x) (IntermediateField.inclusion hEF y)) :=
            RamificationTheory.intermediateFieldRestrictNormalHom_apply_val
              E.1 F.1 hEF (a F x) y
      _ = F.1.val (IntermediateField.inclusion hEF ((a E x) y)) := by
        rw [hcoh E F hEF x y]
      _ = E.1.val ((a E x) y) := rfl
  funext E
  let d : ℕ := Nat.card (E.1 ≃ₐ[K] E.1)
  have hd : 0 < d := Nat.card_pos
  let U := LocalClassFieldTheory.localFiniteUnramifiedField K d hd
  let Upack : FiniteAbelianLocalExtension K :=
    ⟨U, inferInstance, inferInstance⟩
  let Ffield := E.1 ⊔ U
  let Fpack : FiniteAbelianLocalExtension K :=
    ⟨Ffield, inferInstance, inferInstance⟩
  let rU := RamificationTheory.intermediateFieldRestrictNormalHom
    U Ffield le_sup_right
  let rE := RamificationTheory.intermediateFieldRestrictNormalHom
    E.1 Ffield le_sup_left
  let u : Kˣ := (Units.mk0 (π : K) hπ.ne_zero)⁻¹
  have huval : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul u) = 1 := by
    have hπval :=
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_uniformizerFieldUnit
        K π hπ
    change LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (-(Additive.ofMul (Units.mk0 (π : K) hπ.ne_zero))) = 1
    rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_neg]
    change -(LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul (LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerFieldUnit
        K π hπ))) = 1
    rw [hπval]
    norm_num
  have hUnram :
      (𝓂[U] : Ideal 𝒪[U]).ramificationIdx 𝒪[K] = 1 :=
    LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension.maximalIdeal_ramificationIdx_eq_one
  have hUeq : f Upack = g Upack :=
    finiteAbelianLocalReciprocity_unramified_family_ext K f g
      hfker hgker hfrob hgrob Upack hUnram π hπ
  have hfUcanonical : f Upack u =
      LocalClassFieldTheory.abelianLocalArtinMap K U u :=
    (finiteAbelianLocalArtinMap_inverseUniformizer_residue_pow_iff
      K U π hπ _).mp (hfrob Upack hUnram π hπ)
  have hcanon :=
    LocalClassFieldTheory.finiteAbelianArtin_unramifiedRestriction_zpowers_eq_top
      K d hd Ffield le_sup_right u huval
  have hfc : rU (f Fpack u) =
      rU (LocalClassFieldTheory.abelianLocalArtinMap K Ffield u) := by
    calc
      rU (f Fpack u) = f Upack u :=
        hrestrict f hfcoh Upack Fpack le_sup_right u
      _ = LocalClassFieldTheory.abelianLocalArtinMap K U u := hfUcanonical
      _ = rU (LocalClassFieldTheory.abelianLocalArtinMap K Ffield u) := by
        symm
        exact DFunLike.congr_fun
          (LocalClassFieldTheory.abelianLocalArtinMap_restrict
            K U Ffield le_sup_right) u
  have hgen : Subgroup.zpowers (rU (f Fpack u)) = ⊤ := by
    rw [hfc]
    exact hcanon
  have hUcard : Nat.card (U ≃ₐ[K] U) = d := by
    rw [IsGalois.card_aut_eq_finrank]
    exact LocalClassFieldTheory.localFiniteUnramifiedField_finrank K d hd
  have horder : orderOf (rU (f Fpack u)) = d :=
    (orderOf_eq_card_of_zpowers_eq_top hgen).trans hUcard
  have hFmon : (f Fpack).toMonoidHom = (g Fpack).toMonoidHom := by
    apply LocalClassFieldTheory.monoidHom_ext_of_cyclic_quotient_and_subgroups
      (f Fpack).toMonoidHom (g Fpack).toMonoidHom rU u
    · exact hgen
    · intro σ
      change σ ^ orderOf (rU (f Fpack u)) = 1
      rw [horder]
      exact LocalClassFieldTheory.finiteAbelianUnramifiedCompositum_pow_eq_one
        K E.1 d hd (dvd_refl d) σ
    · intro S x hx
      exact LocalClassFieldTheory.finiteAbelianArtinFamilies_subgroup_preimage_le
        K f g hfker hgker hfcoh hgcoh Fpack S x hx
    · intro x
      calc
        rU (g Fpack x) = g Upack x :=
          hrestrict g hgcoh Upack Fpack le_sup_right x
        _ = f Upack x := DFunLike.congr_fun hUeq.symm x
        _ = rU (f Fpack x) :=
          (hrestrict f hfcoh Upack Fpack le_sup_right x).symm
  have hF : f Fpack = g Fpack := by
    apply ContinuousMonoidHom.ext
    intro x
    exact DFunLike.congr_fun hFmon x
  apply ContinuousMonoidHom.ext
  intro x
  calc
    f E x = rE (f Fpack x) :=
      (hrestrict f hfcoh E Fpack le_sup_left x).symm
    _ = rE (g Fpack x) := congrArg rE (DFunLike.congr_fun hF x)
    _ = g E x := hrestrict g hgcoh E Fpack le_sup_left x

end ClassFieldTheory

end

end
