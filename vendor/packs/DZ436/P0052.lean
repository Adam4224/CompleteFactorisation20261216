-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import ValuedFieldTheory.Valuation.AbsoluteValue.Completion
public import DZ436.P0047
public import DZ436.P0025
public import DZ436.P0023
public import DZ436.P0022
public import DZ436.P0027
public import DZ436.P0017
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import DZ436.P0033
public import ValuedFieldTheory.Valuation.AbsoluteValue.Extension
public import ValuedFieldTheory.Valuation.AbsoluteValue.Nonarchimedean
public import DZ436.P0015
public import DZ436.P0021
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import DZ436.P0009
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import DZ436.P0030
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.NumberTheory.LocalField.Basic

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.Completion.DegreeNormTrace
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Compatibility of local degree, norm, and trace

The canonical decomposition of the completion tensor-product decomposition gives the sum of the local
degrees and the product/sum formulas for norm and trace.  Since the global
norm and trace lie in `K`, their Lean statements are mapped into `K_v`.
-/

noncomputable section

open scoped BigOperators TensorProduct
open ValuationTheory.Completion

namespace AlgebraicNumberTheory
namespace Valuations

universe u v

/-- Every local completion is finite-dimensional over `K_v`.  This is
derived from the completion tensor-product decomposition by projecting from its finite product. -/
theorem completionModuleFinite
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    Module.Finite vK.Completion w.1.Completion := by
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : Module.Finite vK.Completion (vK.Completion ⊗[K] L) :=
    inferInstance
  let : Module.Finite vK.Completion
      (∀ w : AbsoluteValueExtension vK L, w.1.Completion) :=
    Module.Finite.equiv (completionTensorDecomposition_left vK hvK).toLinearEquiv
  exact moduleFiniteOfPi
    (fun w : AbsoluteValueExtension vK L ↦ w.1.Completion) w

/-- the local degree, norm, and trace formulas, degree formula. -/
theorem completionDegreeNormTrace_degree
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) :
    letI := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w ↦ completionModuleFinite vK hvK w
    Module.finrank K L =
      ∑ w : AbsoluteValueExtension vK L,
        Module.finrank vK.Completion w.1.Completion := by
  let := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w ↦ completionModuleFinite vK hvK w
  exact baseChange_pi_finrank_eq_sum
    (fun w : AbsoluteValueExtension vK L ↦ w.1.Completion)
    (completionTensorDecomposition_left vK hvK)

/-- the local degree, norm, and trace formulas, norm formula, written in `K_v`. -/
theorem completionDegreeNormTrace_norm
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) (x : L) :
    letI := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w ↦ completionModuleFinite vK hvK w
    algebraMap K vK.Completion (Algebra.norm K x) =
      ∏ w : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion
          (AbsoluteValue.toCompletionAlgHom (K := K) w.1 x) := by
  let := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w ↦ completionModuleFinite vK hvK w
  simpa using baseChange_pi_norm_eq_prod
    (fun w : AbsoluteValueExtension vK L ↦ w.1.Completion)
    (completionTensorDecomposition_left vK hvK) x

/-- the local degree, norm, and trace formulas, trace formula, written in `K_v`. -/
theorem completionDegreeNormTrace_trace
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) (x : L) :
    letI := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w ↦ completionModuleFinite vK hvK w
    algebraMap K vK.Completion (Algebra.trace K L x) =
      ∑ w : AbsoluteValueExtension vK L,
        Algebra.trace vK.Completion w.1.Completion
          (AbsoluteValue.toCompletionAlgHom (K := K) w.1 x) := by
  let := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w ↦ completionModuleFinite vK hvK w
  simpa using baseChange_pi_trace_eq_sum
    (fun w : AbsoluteValueExtension vK L ↦ w.1.Completion)
    (completionTensorDecomposition_left vK hvK) x

/-- **the local degree, norm, and trace formulas.**  The degree, norm, and trace formulas obtained
simultaneously from the canonical decomposition of the completion tensor-product decomposition. -/
theorem completionDegreeNormTrace
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) :
    letI := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    letI : ∀ w : AbsoluteValueExtension vK L,
        Module.Finite vK.Completion w.1.Completion :=
      fun w ↦ completionModuleFinite vK hvK w
    (Module.finrank K L =
      ∑ w : AbsoluteValueExtension vK L,
        Module.finrank vK.Completion w.1.Completion) ∧
    (∀ x : L,
      algebraMap K vK.Completion (Algebra.norm K x) =
        ∏ w : AbsoluteValueExtension vK L,
          Algebra.norm vK.Completion
            (AbsoluteValue.toCompletionAlgHom (K := K) w.1 x)) ∧
    (∀ x : L,
      algebraMap K vK.Completion (Algebra.trace K L x) =
        ∑ w : AbsoluteValueExtension vK L,
          Algebra.trace vK.Completion w.1.Completion
            (AbsoluteValue.toCompletionAlgHom (K := K) w.1 x)) := by
  let := completionTensorDecomposition_extensionFintype (K := K) (L := L) vK hvK
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w ↦ completionModuleFinite vK hvK w
  exact ⟨completionDegreeNormTrace_degree (K := K) (L := L) vK hvK,
    fun x ↦ completionDegreeNormTrace_norm (K := K) (L := L) vK hvK x,
    fun x ↦ completionDegreeNormTrace_trace (K := K) (L := L) vK hvK x⟩

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Completion.ExtensionInvariants
section




























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

























set_option autoImplicit false

/-!
# Local degree, ramification, and residue invariants

For a finite separable extension `L / K` and a discrete nonarchimedean
absolute value `v` on `K`, this file proves the exact degree formula
`∑_{w ∣ v} e_w f_w = [L : K]`.

The proof makes explicit the two facts used implicitly in the construction: metric
completion preserves the value group and residue field, and every completed
local extension `L_w / K_v` is finite separable.  The fundamental inequality then gives
`[L_w : K_v] = e_w f_w`; summing and applying the local degree, norm, and trace formulas gives the result.
-/

noncomputable section

open scoped BigOperators

namespace AlgebraicNumberTheory.Valuations

universe u v

 theorem completionNonarchimedean
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (AbsoluteValue.completionAbsoluteValue vK) :=
  (AbsoluteValue.isNonarchimedean_iff_bounded_nat
    (AbsoluteValue.completionAbsoluteValue vK)).1
    (AbsoluteValue.completionAbsoluteValue_isNonarchimedean vK
      ((AbsoluteValue.isNonarchimedean_iff_bounded_nat vK).2 hv))

theorem mem_absoluteValueExponentialSubring_iff
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) (x : K) :
    x ∈ LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation a ha) ↔ a x ≤ 1 := by
  rw [LubinTate.Valuations.mem_exponentialValuationSubring_iff]
  by_cases hx : x = 0
  · subst x
    simp [absoluteValueExponentialValuation]
  · rw [absoluteValueExponentialValuation_apply_ne_zero a ha hx]
    rw [WithTop.coe_nonneg]
    constructor
    · intro h
      by_contra hnot
      have hone : 1 < a x := lt_of_not_ge hnot
      linarith [Real.log_pos hone]
    · intro h
      exact neg_nonneg.mpr (Real.log_nonpos (a.nonneg x) h)

theorem completionExponentialValueSubgroup_eq
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) :
    exponentialValueSubgroup
        (absoluteValueExponentialValuation
          (AbsoluteValue.completionAbsoluteValue a)
          (completionNonarchimedean a ha)) =
      exponentialValueSubgroup
        (absoluteValueExponentialValuation a ha) := by
  let aC := AbsoluteValue.completionAbsoluteValue a
  let haC := completionNonarchimedean a ha
  let v := absoluteValueExponentialValuation a ha
  let vC := absoluteValueExponentialValuation aC haC
  ext r
  constructor
  · rintro ⟨x, hx, hxr⟩
    have hrange : aC x ∈ Set.range aC := ⟨x, rfl⟩
    have hrange' : aC x ∈ Set.range a := by
      rw [← AbsoluteValue.completionAbsoluteValue_range_eq a
        ((AbsoluteValue.isNonarchimedean_iff_bounded_nat a).2 ha)]
      exact hrange
    obtain ⟨y, hy⟩ := hrange'
    have hy0 : y ≠ 0 := by
      intro hyzero
      subst y
      have : aC x = 0 := by simpa using hy.symm
      exact hx (aC.eq_zero.mp this)
    refine ⟨y, hy0, ?_⟩
    rw [absoluteValueExponentialValuation_apply_ne_zero a ha hy0]
    rw [absoluteValueExponentialValuation_apply_ne_zero aC haC hx] at hxr
    simpa [hy] using hxr
  · rintro ⟨x, hx, hxr⟩
    let xC : a.Completion := algebraMap K a.Completion x
    have hxC : xC ≠ 0 := (algebraMap K a.Completion).injective.ne hx
    refine ⟨xC, hxC, ?_⟩
    rw [absoluteValueExponentialValuation_apply_ne_zero aC haC hxC]
    rw [absoluteValueExponentialValuation_apply_ne_zero a ha hx] at hxr
    rw [show aC xC = a x by
      exact AbsoluteValue.completionAbsoluteValue_coe a x]
    exact hxr

theorem completionRamificationIndex_eq
    {K : Type u} {L : Type v} [Field K] [Field L]
    (a : AbsoluteValue K ℝ) (b : AbsoluteValue L ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hb : LubinTate.Valuations.NonarchimedeanAbsoluteValue b) :
    exponentialRamificationIndex
        (absoluteValueExponentialValuation
          (AbsoluteValue.completionAbsoluteValue a)
          (completionNonarchimedean a ha))
        (absoluteValueExponentialValuation
          (AbsoluteValue.completionAbsoluteValue b)
          (completionNonarchimedean b hb)) =
      exponentialRamificationIndex
        (absoluteValueExponentialValuation a ha)
        (absoluteValueExponentialValuation b hb) := by
  unfold exponentialRamificationIndex ExponentialValueGroupQuotient
  rw [completionExponentialValueSubgroup_eq a ha,
    completionExponentialValueSubgroup_eq b hb]

theorem mem_absoluteValueExponentialSubring_maximalIdeal_iff
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (x : LubinTate.Valuations.exponentialValuationSubring
      (absoluteValueExponentialValuation a ha)) :
    x ∈ IsLocalRing.maximalIdeal
        (LubinTate.Valuations.exponentialValuationSubring
          (absoluteValueExponentialValuation a ha)) ↔
      a (x : K) < 1 := by
  rw [← LubinTate.Valuations.exponentialMaxIdeal_eq_maximalIdeal]
  change (0 : WithTop ℝ) <
      absoluteValueExponentialValuation a ha (x : K) ↔ _
  by_cases hx : (x : K) = 0
  · simp [hx, absoluteValueExponentialValuation]
  · exact (LubinTate.Valuations.associatedAbsoluteValue_lt_one_iff
      (absoluteValueExponentialValuation_associated a ha) hx).symm

/-- The homomorphism from the exponential valuation subring of a field to that
of its completion, induced by the canonical map into the completion. -/
def completionExponentialSubringMap
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) :
    LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation a ha) →+*
      LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation
          (AbsoluteValue.completionAbsoluteValue a)
          (completionNonarchimedean a ha)) :=
  (algebraMap K a.Completion).restrict _ _ fun x hx => by
    rw [mem_absoluteValueExponentialSubring_iff] at hx ⊢
    change AbsoluteValue.completionAbsoluteValue a (algebraMap K a.Completion x) ≤ 1
    rw [AbsoluteValue.completionAbsoluteValue_coe]
    exact hx

@[simp] theorem completionExponentialSubringMap_apply
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (x : LubinTate.Valuations.exponentialValuationSubring
      (absoluteValueExponentialValuation a ha)) :
    ((completionExponentialSubringMap a ha x :
      LubinTate.Valuations.exponentialValuationSubring
        (absoluteValueExponentialValuation
          (AbsoluteValue.completionAbsoluteValue a)
          (completionNonarchimedean a ha))) : a.Completion) =
      algebraMap K a.Completion (x : K) := rfl

theorem completionExponentialSubringMap_isLocalHom
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) :
    IsLocalHom (completionExponentialSubringMap a ha) := by
  constructor
  intro x hx
  rw [LubinTate.Valuations.associatedAbsoluteValue_isUnit_iff_eq_one
    (absoluteValueExponentialValuation_associated a ha)]
  rw [LubinTate.Valuations.associatedAbsoluteValue_isUnit_iff_eq_one
    (absoluteValueExponentialValuation_associated
      (AbsoluteValue.completionAbsoluteValue a)
      (completionNonarchimedean a ha))] at hx
  change AbsoluteValue.completionAbsoluteValue a
      (algebraMap K a.Completion (x : K)) = 1 at hx
  rw [AbsoluteValue.completionAbsoluteValue_coe] at hx
  exact hx

theorem completionResidueMap_surjective
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) :
    letI : IsLocalHom (completionExponentialSubringMap a ha) :=
      completionExponentialSubringMap_isLocalHom a ha
    Function.Surjective
      (IsLocalRing.ResidueField.map (completionExponentialSubringMap a ha)) := by
  let v := absoluteValueExponentialValuation a ha
  let aC := AbsoluteValue.completionAbsoluteValue a
  let haC := completionNonarchimedean a ha
  let vC := absoluteValueExponentialValuation aC haC
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let VC := LubinTate.Valuations.exponentialValuationSubring vC
  let f : V →+* VC := completionExponentialSubringMap a ha
  let : IsLocalHom f := completionExponentialSubringMap_isLocalHom a ha
  intro z
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
  let vId : AbsoluteValueExtension a K := ⟨a, fun _ => rfl⟩
  obtain ⟨x, hx⟩ :=
    (AbsoluteValue.denseRange_toCompletion vId.1).exists_dist_lt
      (y : a.Completion) zero_lt_one
  have hclose : aC (algebraMap K a.Completion x - (y : a.Completion)) < 1 := by
    change ‖algebraMap K a.Completion x - (y : a.Completion)‖ < 1
    rw [dist_eq_norm] at hx
    change ‖(y : a.Completion) - algebraMap K a.Completion x‖ < 1 at hx
    simpa only [norm_sub_rev] using hx
  have hy_le : aC (y : a.Completion) ≤ 1 := by
    exact (mem_absoluteValueExponentialSubring_iff aC haC (y : a.Completion)).1 y.property
  have hx_leC : aC (algebraMap K a.Completion x) ≤ 1 := by
    calc
      aC (algebraMap K a.Completion x) =
          aC ((algebraMap K a.Completion x - (y : a.Completion)) + y) := by
            congr 1
            ring
      _ ≤ max (aC (algebraMap K a.Completion x - (y : a.Completion)))
          (aC (y : a.Completion)) :=
        LubinTate.Valuations.strong_triangle_of_nonarchimedean aC haC _ _
      _ ≤ 1 := max_le hclose.le hy_le
  have hx_le : a x ≤ 1 := by
    change aC (algebraMap K a.Completion x) ≤ 1 at hx_leC
    rwa [AbsoluteValue.completionAbsoluteValue_coe] at hx_leC
  let xV : V := ⟨x, (mem_absoluteValueExponentialSubring_iff a ha x).2 hx_le⟩
  refine ⟨IsLocalRing.residue V xV, ?_⟩
  rw [IsLocalRing.ResidueField.map_residue]
  rw [ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
  rw [mem_absoluteValueExponentialSubring_maximalIdeal_iff aC haC]
  exact hclose

/-- The residue-field equivalence induced by the canonical map from a
nonarchimedean valued field to its completion. -/
noncomputable def completionResidueEquiv
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a) :
    IsLocalRing.ResidueField
        (LubinTate.Valuations.exponentialValuationSubring
          (absoluteValueExponentialValuation a ha)) ≃+*
      IsLocalRing.ResidueField
        (LubinTate.Valuations.exponentialValuationSubring
          (absoluteValueExponentialValuation
            (AbsoluteValue.completionAbsoluteValue a)
            (completionNonarchimedean a ha))) := by
  letI : IsLocalHom (completionExponentialSubringMap a ha) :=
    completionExponentialSubringMap_isLocalHom a ha
  exact ValuationTheory.DiscreteValuationField.ResidueField.ringEquivOfSurjective
    (completionExponentialSubringMap a ha)
    (completionResidueMap_surjective a ha)

@[simp] theorem completionResidueEquiv_residue
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (x : LubinTate.Valuations.exponentialValuationSubring
      (absoluteValueExponentialValuation a ha)) :
    completionResidueEquiv a ha
        (IsLocalRing.residue _ x) =
      IsLocalRing.residue _ (completionExponentialSubringMap a ha x) := by
  let : IsLocalHom (completionExponentialSubringMap a ha) :=
    completionExponentialSubringMap_isLocalHom a ha
  exact IsLocalRing.ResidueField.map_residue _ _

theorem absoluteValueExtension_nonarchimedean
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (a : AbsoluteValue K ℝ) (b : AbsoluteValue L ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hExt : AbsoluteValue.Extends a b) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue b := by
  rcases ha with ⟨C, hC⟩
  refine ⟨C, fun n => ?_⟩
  simpa only [map_natCast] using (hExt (n : K)).trans_le (hC n)

theorem completionAbsoluteValue_extends_base
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (a : AbsoluteValue K ℝ) (w : AbsoluteValueExtension a L) :
    letI := AbsoluteValue.completionAlgebra a w.1 w.2
    AbsoluteValue.Extends
      (AbsoluteValue.completionAbsoluteValue a)
      (AbsoluteValue.completionAbsoluteValue w.1) := by
  let := AbsoluteValue.completionAlgebra a w.1 w.2
  intro x
  change ‖algebraMap a.Completion w.1.Completion x‖ = ‖x‖
  exact (AbsoluteValue.completionMap_isometry a w.1 w.2).norm_map_of_map_zero
    (map_zero _) x

theorem completionExponentialValuation_discrete
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hdisc : LubinTate.Valuations.DiscreteExponentialValuation
      (absoluteValueExponentialValuation a ha)) :
    LubinTate.Valuations.DiscreteExponentialValuation
      (absoluteValueExponentialValuation
        (AbsoluteValue.completionAbsoluteValue a)
        (completionNonarchimedean a ha)) := by
  let aC := AbsoluteValue.completionAbsoluteValue a
  let haC := completionNonarchimedean a ha
  let v := absoluteValueExponentialValuation a ha
  let vC := absoluteValueExponentialValuation aC haC
  rcases hdisc with ⟨s, hs, hvalues, pi, hpival⟩
  have hpi0 : pi ≠ 0 := LubinTate.Valuations.discretePrimeElement_ne_zero_of_value v hpival
  refine ⟨s, hs, ?_, algebraMap K a.Completion pi, ?_⟩
  · intro x hx
    obtain ⟨r, hxr⟩ := LubinTate.Valuations.exponentialValuation_exists_real_of_ne_zero vC hx
    have hrC : r ∈ exponentialValueSubgroup vC := ⟨x, hx, hxr⟩
    have hr : r ∈ exponentialValueSubgroup v := by
      rw [← completionExponentialValueSubgroup_eq a ha]
      exact hrC
    obtain ⟨y, hy, hyr⟩ := hr
    obtain ⟨m, hym⟩ := hvalues y hy
    refine ⟨m, ?_⟩
    exact hxr.trans (hyr.symm.trans hym)
  · have hpiC : (algebraMap K a.Completion pi) ≠ 0 :=
      (algebraMap K a.Completion).injective.ne hpi0
    rw [absoluteValueExponentialValuation_apply_ne_zero aC haC hpiC]
    rw [absoluteValueExponentialValuation_apply_ne_zero a ha hpi0] at hpival
    rw [show aC (algebraMap K a.Completion pi) = a pi by
      exact AbsoluteValue.completionAbsoluteValue_coe a pi]
    exact hpival

theorem completionExponentialSubringMap_square
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (a : AbsoluteValue K ℝ) (b : AbsoluteValue L ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hb : LubinTate.Valuations.NonarchimedeanAbsoluteValue b)
    (hExt : AbsoluteValue.Extends a b) :
    letI := AbsoluteValue.completionAlgebra a b hExt
    let v := absoluteValueExponentialValuation a ha
    let w := absoluteValueExponentialValuation b hb
    let aC := AbsoluteValue.completionAbsoluteValue a
    let bC := AbsoluteValue.completionAbsoluteValue b
    let haC := completionNonarchimedean a ha
    let hbC := completionNonarchimedean b hb
    let vC := absoluteValueExponentialValuation aC haC
    let wC := absoluteValueExponentialValuation bC hbC
    let hvw := absoluteValueExponentialValuation_extends a b ha hb hExt
    let hvwC := absoluteValueExponentialValuation_extends aC bC haC hbC
      (completionAbsoluteValue_extends_base a ⟨b, hExt⟩)
    (completionExponentialSubringMap b hb).comp (exponentialValuationRingMap v w hvw) =
      (exponentialValuationRingMap vC wC hvwC).comp
        (completionExponentialSubringMap a ha) := by
  let := AbsoluteValue.completionAlgebra a b hExt
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change (algebraMap L b.Completion) (algebraMap K L (x : K)) =
    algebraMap a.Completion b.Completion (algebraMap K a.Completion (x : K))
  exact (AbsoluteValue.completionMap_coe a b hExt (x : K)).symm

theorem completionResidueDegree_eq
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (a : AbsoluteValue K ℝ) (b : AbsoluteValue L ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hb : LubinTate.Valuations.NonarchimedeanAbsoluteValue b)
    (hExt : AbsoluteValue.Extends a b) :
    letI := AbsoluteValue.completionAlgebra a b hExt
    let v := absoluteValueExponentialValuation a ha
    let w := absoluteValueExponentialValuation b hb
    let aC := AbsoluteValue.completionAbsoluteValue a
    let bC := AbsoluteValue.completionAbsoluteValue b
    let haC := completionNonarchimedean a ha
    let hbC := completionNonarchimedean b hb
    let vC := absoluteValueExponentialValuation aC haC
    let wC := absoluteValueExponentialValuation bC hbC
    let hvw := absoluteValueExponentialValuation_extends a b ha hb hExt
    let hvwC := absoluteValueExponentialValuation_extends aC bC haC hbC
      (completionAbsoluteValue_extends_base a ⟨b, hExt⟩)
    exponentialResidueDegree v w hvw = exponentialResidueDegree vC wC hvwC := by
  let := AbsoluteValue.completionAlgebra a b hExt
  let v := absoluteValueExponentialValuation a ha
  let w := absoluteValueExponentialValuation b hb
  let aC := AbsoluteValue.completionAbsoluteValue a
  let bC := AbsoluteValue.completionAbsoluteValue b
  let haC := completionNonarchimedean a ha
  let hbC := completionNonarchimedean b hb
  let vC := absoluteValueExponentialValuation aC haC
  let wC := absoluteValueExponentialValuation bC hbC
  let hvw := absoluteValueExponentialValuation_extends a b ha hb hExt
  let hvwC := absoluteValueExponentialValuation_extends aC bC haC hbC
    (completionAbsoluteValue_extends_base a ⟨b, hExt⟩)
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let VC := LubinTate.Valuations.exponentialValuationSubring vC
  let WC := LubinTate.Valuations.exponentialValuationSubring wC
  let i := exponentialValuationRingMap v w hvw
  let iC := exponentialValuationRingMap vC wC hvwC
  let cv := completionExponentialSubringMap a ha
  let cw := completionExponentialSubringMap b hb
  let : IsLocalHom i := exponentialValuationRingMap_isLocalHom v w hvw
  let : IsLocalHom iC := exponentialValuationRingMap_isLocalHom vC wC hvwC
  let : IsLocalHom cv := completionExponentialSubringMap_isLocalHom a ha
  let : IsLocalHom cw := completionExponentialSubringMap_isLocalHom b hb
  let : Algebra V W := i.toAlgebra
  let : Algebra VC WC := iC.toAlgebra
  let ev := completionResidueEquiv a ha
  let ew := completionResidueEquiv b hb
  change Module.finrank (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) =
    Module.finrank (IsLocalRing.ResidueField VC)
      (IsLocalRing.ResidueField WC)
  apply Algebra.finrank_eq_of_equiv_equiv ev ew
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  change IsLocalRing.residue WC (iC (cv x)) =
    IsLocalRing.residue WC (cw (i x))
  have hsquare := DFunLike.congr_fun
    (completionExponentialSubringMap_square a b ha hb hExt) x
  exact congrArg (IsLocalRing.residue WC) hsquare.symm

theorem completionExtension_isSeparable
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (a : AbsoluteValue K ℝ) (ha : a.IsNontrivial)
    (w : AbsoluteValueExtension a L) :
    letI := AbsoluteValue.completionAlgebra a w.1 w.2
    Algebra.IsSeparable a.Completion w.1.Completion := by
  let pb := completionTensorDecomposition_powerBasis K L
  let α : L := pb.gen
  let hα : IsIntegral K α := pb.isIntegral_gen
  let hgen : Algebra.adjoin K ({α} : Set L) = ⊤ := pb.adjoin_gen_eq_top
  let τ := absoluteValueExtension_embeddingOfExtension a w
  let hτ := absoluteValueExtension_extension_eq_pullback_embeddingOfExtension a ha w
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra a w.1 w.2
  let : IsScalarTower K a.Completion w.1.Completion :=
    AbsoluteValue.completion_isScalarTower a w.1 w.2
  have hsepMapped :
      ((minpoly K α).map (algebraMap K a.Completion)).Separable :=
    Polynomial.Separable.map
      (Algebra.IsSeparable.isSeparable K α)
  have hdvd : minpoly a.Completion (τ α) ∣
      (minpoly K α).map (algebraMap K a.Completion) := by
    let g := completionExtensionFactor_extensionToFactor a
      (minpoly.irreducible hα) (minpoly.aeval K α) w
    have hgdvd := (completionExtensionFactor_factor_irreducible_monic_dvd_minpoly a
      (minpoly.irreducible hα) (minpoly.aeval K α) g).2.2
    rw [completionExtensionFactor_embeddingOfExtension_minpoly a α w]
    simpa [g, completionExtensionFactor_extensionToFactor] using hgdvd
  have hτα : IsSeparable a.Completion (τ α) :=
    hsepMapped.of_dvd hdvd
  let E := IntermediateField.adjoin a.Completion
    ({τ α} : Set (absoluteValueExtension_algebraicCompletionClosure a))
  have hEsep : Algebra.IsSeparable a.Completion E :=
    Iff.mpr (IntermediateField.isSeparable_adjoin_iff_isSeparable
      a.Completion (absoluteValueExtension_algebraicCompletionClosure a)) (by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      exact hτα)
  let : Algebra.IsSeparable a.Completion E := hEsep
  exact AlgEquiv.Algebra.isSeparable
    (completionExtensionFactor_completionEquivSimpleRoot
      a ha α hα hgen w τ hτ).symm

theorem completionExtensionInvariants_local_identity
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (a : AbsoluteValue K ℝ) (ha0 : a.IsNontrivial)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hdisc : LubinTate.Valuations.DiscreteExponentialValuation
      (absoluteValueExponentialValuation a ha))
    (w : AbsoluteValueExtension a L) :
    let hb := absoluteValueExtension_nonarchimedean a w.1 ha w.2
    let v := absoluteValueExponentialValuation a ha
    let wv := absoluteValueExponentialValuation w.1 hb
    let hvw := absoluteValueExponentialValuation_extends
      a w.1 ha hb w.2
    letI := AbsoluteValue.completionAlgebra a w.1 w.2
    Module.finrank a.Completion w.1.Completion =
      exponentialRamificationIndex v wv * exponentialResidueDegree v wv hvw := by
  let hb := absoluteValueExtension_nonarchimedean a w.1 ha w.2
  let v := absoluteValueExponentialValuation a ha
  let wv := absoluteValueExponentialValuation w.1 hb
  let hvw := absoluteValueExponentialValuation_extends
    a w.1 ha hb w.2
  let aC := AbsoluteValue.completionAbsoluteValue a
  let bC := AbsoluteValue.completionAbsoluteValue w.1
  let haC := completionNonarchimedean a ha
  let hbC := completionNonarchimedean w.1 hb
  let vC := absoluteValueExponentialValuation aC haC
  let wC := absoluteValueExponentialValuation bC hbC
  let := AbsoluteValue.completionAlgebra a w.1 w.2
  let hvwC := absoluteValueExponentialValuation_extends
    aC bC haC hbC (completionAbsoluteValue_extends_base a w)
  let : Module.Finite a.Completion w.1.Completion :=
    completionModuleFinite a ha0 w
  let : Algebra.IsSeparable a.Completion w.1.Completion :=
    completionExtension_isSeparable a ha0 w
  have hhensC : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring vC).valuation := by
    rw [associatedAbsoluteValue_valuationSubring_eq
      vC (Real.exp 1) aC haC
        (absoluteValueExponentialValuation_associated aC haC)]
    exact henselianValuation_of_complete aC
      ((absoluteValueCompleteness_completeSpace_withAbs_iff_complete _).1
        (AbsoluteValue.completionAbsoluteValue_complete a))
      haC
  have hlocal :=
    ramificationInvariants_fundamental_identity_of_discrete_of_separable
      vC wC hvwC (completionExponentialValuation_discrete a ha hdisc) hhensC
  calc
    Module.finrank a.Completion w.1.Completion =
        exponentialRamificationIndex vC wC * exponentialResidueDegree vC wC hvwC := hlocal
    _ = exponentialRamificationIndex v wv * exponentialResidueDegree v wv hvw := by
      rw [completionRamificationIndex_eq a w.1 ha hb,
        ← completionResidueDegree_eq a w.1 ha hb w.2]

theorem absoluteValue_isNontrivial_of_discrete
    {K : Type u} [Field K] (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hdisc : LubinTate.Valuations.DiscreteExponentialValuation
      (absoluteValueExponentialValuation a ha)) :
    a.IsNontrivial := by
  let v := absoluteValueExponentialValuation a ha
  rcases hdisc with ⟨s, hs, _hvalues, pi, hpival⟩
  have hpi0 : pi ≠ 0 := LubinTate.Valuations.discretePrimeElement_ne_zero_of_value v hpival
  refine ⟨pi, hpi0, ?_⟩
  intro hpi
  have hvpi0 : v pi = 0 := by
    rw [absoluteValueExponentialValuation_apply_ne_zero a ha hpi0,
      hpi, Real.log_one]
    norm_num
  rw [hvpi0] at hpival
  have hs0 : s = 0 := by
    apply WithTop.coe_eq_coe.mp
    simpa using hpival.symm
  exact (ne_of_gt hs) hs0

/-- **the local ramification identity.**  For a discrete valuation and a finite separable
extension, the sum of the ramification indices times residue degrees over all
extensions of the valuation is the global degree. -/
theorem completionExtensionInvariants
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (a : AbsoluteValue K ℝ)
    (ha : LubinTate.Valuations.NonarchimedeanAbsoluteValue a)
    (hdisc : LubinTate.Valuations.DiscreteExponentialValuation
      (absoluteValueExponentialValuation a ha)) :
    let ha0 := absoluteValue_isNontrivial_of_discrete a ha hdisc
    letI := completionTensorDecomposition_extensionFintype (K := K) (L := L) a ha0
    (∑ w : AbsoluteValueExtension a L,
      let hw := absoluteValueExtension_nonarchimedean a w.1 ha w.2
      let va := absoluteValueExponentialValuation a ha
      let vw := absoluteValueExponentialValuation w.1 hw
      let hvw := absoluteValueExponentialValuation_extends
        a w.1 ha hw w.2
      exponentialRamificationIndex va vw * exponentialResidueDegree va vw hvw) =
        Module.finrank K L := by
  let ha0 := absoluteValue_isNontrivial_of_discrete a ha hdisc
  let := completionTensorDecomposition_extensionFintype (K := K) (L := L) a ha0
  rw [completionDegreeNormTrace_degree (K := K) (L := L) a ha0]
  apply Finset.sum_congr rfl
  intro w _hw
  exact (completionExtensionInvariants_local_identity a ha0 ha hdisc w).symm


end AlgebraicNumberTheory.Valuations

end

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.FiniteIntegralClosure
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace ValuationTheory

/-!
# Finite integral closures over complete DVFs

This file provides record-free theorems for the integral closure
of a complete-DVF valuation ring in a finite separable field extension.
-/

noncomputable section

universe u v w

namespace DiscreteValuationField
namespace ValuedExtension

open DiscreteValuationField.Valuation

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]

/- The algebra map from the base valuation ring into the integral
closure is injective. -/
omit [FiniteDimensional K L] in
/-- The algebra map into a finite integral closure is injective. -/
theorem CanonicalIntegralClosure.algebraMap_injective
    (base : CompleteDVF.{u, v} K) :
    Function.Injective
      (algebraMap base.valuationSubring
        (integralClosure base.valuationSubring L)) := by
  intro x y hxy
  apply Subtype.ext
  apply FaithfulSMul.algebraMap_injective K L
  exact
    congrArg
      (fun z : integralClosure base.valuationSubring L => (z : L)) hxy

/- The integral closure is faithful as a module over the base valuation
ring. -/
omit [FiniteDimensional K L] in
/-- Scalar multiplication on a finite integral closure is faithful. -/
theorem CanonicalIntegralClosure.faithfulSMul
    (base : CompleteDVF.{u, v} K) :
    FaithfulSMul base.valuationSubring
      (integralClosure base.valuationSubring L) :=
  (faithfulSMul_iff_algebraMap_injective base.valuationSubring
    (integralClosure base.valuationSubring L)).mpr
    (CanonicalIntegralClosure.algebraMap_injective (K := K) (L := L) base)

/-- In a finite separable extension of a complete DVF, the actual integral
closure is complete for the ideal generated by the base maximal ideal. -/
theorem integralClosure_base_maximal_map_isAdicComplete_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    IsAdicComplete
      (base.maximalIdeal.map
        (algebraMap base.valuationSubring
          (integralClosure base.valuationSubring L)))
      (integralClosure base.valuationSubring L) := by
  let : IsNoetherianRing base.valuationSubring :=
    base_valuationSubring_isNoetherianRing (K := K) base
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsIntegrallyClosed base.valuationSubring :=
    base_valuationSubring_isIntegrallyClosed (K := K) base
  let : Module.Finite base.valuationSubring
      (integralClosure base.valuationSubring L) :=
    IsIntegralClosure.finite base.valuationSubring K L
      (integralClosure base.valuationSubring L)
  have : IsAdicComplete base.maximalIdeal base.valuationSubring :=
    base.isAdicComplete
  have hcomplete :
      IsAdicComplete base.maximalIdeal
        (integralClosure base.valuationSubring L) :=
    ValuationTheory.DiscreteValuationField.isAdicComplete_of_moduleFinite
      (I := base.maximalIdeal)
  exact
    (isAdicComplete_map_algebraMap_iff
      (I := base.maximalIdeal)
      (S := integralClosure base.valuationSubring L)).mpr hcomplete

/-- In a finite separable extension of a complete DVF, the actual integral
closure of the base valuation ring is Henselian along the ideal generated by
the base maximal ideal.

This is independent of any pre-existing `Extension` record.  It is the
source-producing input used before canonical ramification and residue
invariants have been packaged. -/
theorem integralClosure_henselianRing_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    HenselianRing (integralClosure base.valuationSubring L)
      (base.maximalIdeal.map
        (algebraMap base.valuationSubring
          (integralClosure base.valuationSubring L))) := by
  let :
      IsAdicComplete
        (base.maximalIdeal.map
          (algebraMap base.valuationSubring
            (integralClosure base.valuationSubring L)))
        (integralClosure base.valuationSubring L) :=
    integralClosure_base_maximal_map_isAdicComplete_of_finite_separable
      (K := K) (L := L) base
  infer_instance

/-- In a finite separable extension of a complete DVF, the residue fiber of the
actual integral closure over the base maximal ideal has at most one prime.

The proof combines finite Artinian residue fibers with Henselian idempotent
lifting from `integralClosure_henselianRing_of_finite_separable`. -/
theorem integralClosure_base_maximal_fiber_subsingleton_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    Subsingleton
      (PrimeSpectrum
        (base.maximalIdeal.Fiber (integralClosure base.valuationSubring L))) := by
  let B := integralClosure base.valuationSubring L
  let : IsNoetherianRing base.valuationSubring :=
    base_valuationSubring_isNoetherianRing (K := K) base
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsIntegrallyClosed base.valuationSubring :=
    base_valuationSubring_isIntegrallyClosed (K := K) base
  let : Module.Finite base.valuationSubring B :=
    IsIntegralClosure.finite base.valuationSubring K L B
  let : Algebra.QuasiFinite base.valuationSubring B := by
    infer_instance
  let : IsArtinianRing (base.maximalIdeal.Fiber B) := by
    infer_instance
  refine primeSpectrum_subsingleton_of_isArtinianRing_of_idempotents_trivial ?_
  intro e he
  let : HenselianRing B
      (base.maximalIdeal.map (algebraMap base.valuationSubring B)) :=
    integralClosure_henselianRing_of_finite_separable (K := K) (L := L) base
  let : HenselianRing B
      (RingHom.ker
        ((Algebra.TensorProduct.includeRight :
          B →ₐ[base.valuationSubring] base.maximalIdeal.Fiber B) :
          B →+* base.maximalIdeal.Fiber B)) := by
    rw [maximalIdeal_fiber_includeRight_ker_eq_maximalIdeal_map
      (R := base.valuationSubring) (S := B)]
    infer_instance
  let φ : B →+* base.maximalIdeal.Fiber B :=
    (Algebra.TensorProduct.includeRight :
      B →ₐ[base.valuationSubring] base.maximalIdeal.Fiber B)
  have hsurj : Function.Surjective φ := by
    simpa [φ] using
      (maximalIdeal_fiber_includeRight_surjective
        (R := base.valuationSubring) (S := B))
  rcases exists_idempotent_lift_of_surjective_henselianRing_ker
      φ hsurj e he with
    ⟨b, hbidem, hbmap⟩
  let : IsDomain B := by
    change IsDomain (integralClosure base.valuationSubring L)
    infer_instance
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hbidem with rfl | rfl
  · left
    rw [← hbmap]
    simp [φ]
  · right
    rw [← hbmap]
    exact (Algebra.TensorProduct.includeRight :
      B →ₐ[base.valuationSubring] base.maximalIdeal.Fiber B).map_one

/-- In a finite separable extension of a complete DVF, the actual integral
closure of the base valuation ring is local.

This is the record-free localness form of the Henselian finite-extension
frontier.  It uses the residue-fiber singleton theorem above and integral
lies-over, without assuming a chosen target
valuation ring. -/
theorem integralClosure_isLocalRing_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    IsLocalRing (integralClosure base.valuationSubring L) := by
  let B := integralClosure base.valuationSubring L
  let : Algebra.IsIntegral base.valuationSubring B := by
    change Algebra.IsIntegral base.valuationSubring
      (integralClosure base.valuationSubring L)
    infer_instance
  let : FaithfulSMul base.valuationSubring B :=
    CanonicalIntegralClosure.faithfulSMul (K := K) (L := L) base
  have hNonempty :
      Nonempty (Ideal.primesOver base.maximalIdeal B) := by
    rcases Ideal.exists_maximal_ideal_liesOver_of_isIntegral
        (S := B) base.maximalIdeal with
      ⟨P, hPmax, hPover⟩
    exact ⟨⟨P, hPmax.isPrime, hPover⟩⟩
  let : Subsingleton (PrimeSpectrum (base.maximalIdeal.Fiber B)) :=
    integralClosure_base_maximal_fiber_subsingleton_of_finite_separable
      (K := K) (L := L) base
  have hPrimeSub :
      Subsingleton (Ideal.primesOver base.maximalIdeal B) := by
    constructor
    intro P Q
    let e := PrimeSpectrum.primesOverOrderIsoFiber
      base.valuationSubring B base.maximalIdeal
    exact e.injective (Subsingleton.elim (e P) (e Q))
  rcases hNonempty with ⟨P⟩
  have hPrimesSingleton :
      Ideal.primesOver base.maximalIdeal B = {P.1} := by
    let : Subsingleton (Ideal.primesOver base.maximalIdeal B) := hPrimeSub
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨P.2, ?_⟩
    intro Q hQ
    exact congrArg Subtype.val
      (Subsingleton.elim
        (⟨Q, hQ⟩ : Ideal.primesOver base.maximalIdeal B) P)
  have hPmem : P.1 ∈ Ideal.primesOver base.maximalIdeal B := P.2
  let : Nonempty (MaximalSpectrum B) :=
    ⟨⟨P.1, Ideal.isMaximal_of_mem_primesOver hPmem⟩⟩
  have hMaxSub : Subsingleton (MaximalSpectrum B) := by
    constructor
    intro M N
    apply MaximalSpectrum.ext
    have hMcomap :
        (M.asIdeal.comap (algebraMap base.valuationSubring B)) =
          base.maximalIdeal :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (algebraMap base.valuationSubring B)
          (algebraMap_isIntegral_iff.mpr inferInstance) M.asIdeal)
    have hNcomap :
        (N.asIdeal.comap (algebraMap base.valuationSubring B)) =
          base.maximalIdeal :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
          (algebraMap base.valuationSubring B)
          (algebraMap_isIntegral_iff.mpr inferInstance) N.asIdeal)
    have hMmem :
        M.asIdeal ∈ Ideal.primesOver base.maximalIdeal B :=
      ⟨M.isMaximal.isPrime, ⟨hMcomap.symm⟩⟩
    have hNmem :
        N.asIdeal ∈ Ideal.primesOver base.maximalIdeal B :=
      ⟨N.isMaximal.isPrime, ⟨hNcomap.symm⟩⟩
    have hMeq : M.asIdeal = P.1 := by
      simpa [hPrimesSingleton] using hMmem
    have hNeq : N.asIdeal = P.1 := by
      simpa [hPrimesSingleton] using hNmem
    exact hMeq.trans hNeq.symm
  exact IsLocalRing.of_singleton_maximalSpectrum

/-- The maximal ideal of the integral closure, using the finite
separable localness theorem above. -/
noncomputable def CanonicalIntegralClosure.maximalIdeal
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    Ideal (integralClosure base.valuationSubring L) :=
  letI : IsLocalRing (integralClosure base.valuationSubring L) :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  IsLocalRing.maximalIdeal (integralClosure base.valuationSubring L)

/-- In the actual integral closure, the ideal generated by the base maximal
ideal is contained in the upstairs maximal ideal. -/
theorem integralClosure_base_maximal_map_le_maximalIdeal_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    base.maximalIdeal.map
        (algebraMap base.valuationSubring
          (integralClosure base.valuationSubring L)) ≤
      CanonicalIntegralClosure.maximalIdeal (K := K) (L := L) base := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  change
    base.maximalIdeal.map (algebraMap base.valuationSubring B) ≤
      IsLocalRing.maximalIdeal B
  let : Algebra.IsIntegral base.valuationSubring B := by
    change Algebra.IsIntegral base.valuationSubring
      (integralClosure base.valuationSubring L)
    infer_instance
  have hlocal : IsLocalHom (algebraMap base.valuationSubring B) :=
    (algebraMap_isIntegral_iff.mpr
      (show Algebra.IsIntegral base.valuationSubring B from inferInstance)
    ).isLocalHom
      (CanonicalIntegralClosure.algebraMap_injective (K := K) (L := L) base)
  exact
    ((IsLocalRing.local_hom_TFAE
      (algebraMap base.valuationSubring B)).out 1 3).mp hlocal

/- In the actual integral closure, the ideal generated by the base maximal
ideal is nonzero. -/
omit [FiniteDimensional K L] in
/-- In a finite separable extension, the image of the base maximal ideal is nonzero. -/
theorem integralClosure_base_maximal_map_ne_bot_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    base.maximalIdeal.map
      (algebraMap base.valuationSubring
        (integralClosure base.valuationSubring L)) ≠ ⊥ := by
  intro hbot
  exact base.maximalIdeal_ne_bot
    ((Ideal.map_eq_bot_iff_of_injective
      (CanonicalIntegralClosure.algebraMap_injective (K := K) (L := L) base)).1
      hbot)

/- In a finite separable extension of a complete DVF, the actual integral
closure of the base valuation ring is not a field. -/
omit [FiniteDimensional K L] in
/-- The integral closure in a nontrivial finite separable extension is not a field. -/
theorem integralClosure_not_isField_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ¬ IsField (integralClosure base.valuationSubring L) := by
  let B := integralClosure base.valuationSubring L
  let : Algebra.IsIntegral base.valuationSubring B := by
    change Algebra.IsIntegral base.valuationSubring
      (integralClosure base.valuationSubring L)
    infer_instance
  let : FaithfulSMul base.valuationSubring B :=
    CanonicalIntegralClosure.faithfulSMul (K := K) (L := L) base
  intro hB
  have hbase : IsField base.valuationSubring :=
    isField_of_isIntegral_of_isField
      (R := base.valuationSubring) (S := B)
      (FaithfulSMul.algebraMap_injective base.valuationSubring B) hB
  exact IsDiscreteValuationRing.not_isField base.valuationSubring hbase

/-- In a finite separable extension of a complete DVF, the actual integral
closure of the base valuation ring is a DVR. -/
theorem integralClosure_isDiscreteValuationRing_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    IsDiscreteValuationRing (integralClosure base.valuationSubring L) := by
  let : IsLocalRing (integralClosure base.valuationSubring L) :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsDomain (integralClosure base.valuationSubring L) := by
    infer_instance
  let : IsDedekindDomain (integralClosure base.valuationSubring L) := by
    exact integralClosure.isDedekindDomain base.valuationSubring K L
  let : IsNoetherianRing (integralClosure base.valuationSubring L) := by
    exact integralClosure.isNoetherianRing (A := base.valuationSubring) (K := K) L
  have hnot :
      ¬ IsField (integralClosure base.valuationSubring L) :=
    integralClosure_not_isField_of_finite_separable
      (K := K) (L := L) base
  exact
    ((IsDiscreteValuationRing.TFAE
      (integralClosure base.valuationSubring L) hnot).out 3 1).mp
      (show IsDedekindDomain (integralClosure base.valuationSubring L) from
        inferInstance)

/-- In the actual integral closure, the ideal generated by the base maximal
ideal is a power of the upstairs maximal ideal. -/
theorem exists_integralClosure_base_maximal_map_eq_maximalIdeal_pow
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ n : ℕ,
      base.maximalIdeal.map
          (algebraMap base.valuationSubring
            (integralClosure base.valuationSubring L)) =
        CanonicalIntegralClosure.maximalIdeal (K := K) (L := L) base ^ n := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  change
    ∃ n : ℕ,
      base.maximalIdeal.map (algebraMap base.valuationSubring B) =
        IsLocalRing.maximalIdeal B ^ n
  let : IsDomain B := by
    change IsDomain (integralClosure base.valuationSubring L)
    infer_instance
  let : IsDiscreteValuationRing B :=
    integralClosure_isDiscreteValuationRing_of_finite_separable
      (K := K) (L := L) base
  have hI :
      base.maximalIdeal.map
          (algebraMap base.valuationSubring B) ≠ ⊥ :=
    integralClosure_base_maximal_map_ne_bot_of_finite_separable
      (K := K) (L := L) base
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, hn⟩ :=
    IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hpi
  refine ⟨n, ?_⟩
  rw [hn, ← Ideal.span_singleton_pow, ← hpi.maximalIdeal_eq]

/-- In the actual integral closure, the ideal generated by the base maximal
ideal is a positive power of the upstairs maximal ideal. -/
theorem exists_integralClosure_base_maximal_map_eq_maximalIdeal_pow_pos
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ n : ℕ,
      0 < n ∧
        base.maximalIdeal.map
            (algebraMap base.valuationSubring
              (integralClosure base.valuationSubring L)) =
          CanonicalIntegralClosure.maximalIdeal (K := K) (L := L) base ^ n := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  change
    ∃ n : ℕ,
      0 < n ∧
        base.maximalIdeal.map (algebraMap base.valuationSubring B) =
          IsLocalRing.maximalIdeal B ^ n
  obtain ⟨n, hn⟩ :=
    exists_integralClosure_base_maximal_map_eq_maximalIdeal_pow
      (K := K) (L := L) base
  refine ⟨n, ?_, hn⟩
  by_contra hnot
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
  have htop :
      base.maximalIdeal.map (algebraMap base.valuationSubring B) = ⊤ := by
    simpa [hn0] using hn
  have hle :
      base.maximalIdeal.map (algebraMap base.valuationSubring B) ≤
        IsLocalRing.maximalIdeal B :=
    integralClosure_base_maximal_map_le_maximalIdeal_of_finite_separable
      (K := K) (L := L) base
  have htop_le : (⊤ : Ideal B) ≤ IsLocalRing.maximalIdeal B := by
    simpa [htop] using hle
  exact
    (IsLocalRing.maximalIdeal.isMaximal B).ne_top
      (top_le_iff.mp htop_le)

/-- In a finite separable extension of a complete DVF, the actual integral
closure is complete for its own maximal ideal. -/
theorem integralClosure_maximalIdeal_isAdicComplete_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    IsAdicComplete
      (CanonicalIntegralClosure.maximalIdeal (K := K) (L := L) base)
      (integralClosure base.valuationSubring L) := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  change IsAdicComplete (IsLocalRing.maximalIdeal B) B
  obtain ⟨n, hnpos, hn⟩ :=
    exists_integralClosure_base_maximal_map_eq_maximalIdeal_pow_pos
      (K := K) (L := L) base
  have hmap :
      IsAdicComplete
        (base.maximalIdeal.map (algebraMap base.valuationSubring B)) B :=
    integralClosure_base_maximal_map_isAdicComplete_of_finite_separable
      (K := K) (L := L) base
  let :
      IsAdicComplete ((IsLocalRing.maximalIdeal B) ^ n) B := by
    have hn' :
        base.maximalIdeal.map (algebraMap base.valuationSubring B) =
          IsLocalRing.maximalIdeal B ^ n := by
      simpa [CanonicalIntegralClosure.maximalIdeal] using hn
    simpa [hn'] using hmap
  exact
    isAdicComplete_of_isAdicComplete_pow
      (M := B) (IsLocalRing.maximalIdeal B) hnpos

/-- A packaged rank-one discrete valuation coming from the actual integral
closure, together with its valuation-subring comparison. -/
theorem exists_integralClosure_standard_rankOneDiscrete_valuation
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ ΓL : Type,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : _root_.Valuation L ΓL,
          ∃ _ : vL.IsRankOneDiscrete,
            ∃ _ : (integralClosure base.valuationSubring L) ≃+*
              vL.valuationSubring,
              True := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  let : IsDomain B := by
    change IsDomain (integralClosure base.valuationSubring L)
    infer_instance
  let : IsDiscreteValuationRing B :=
    integralClosure_isDiscreteValuationRing_of_finite_separable
      (K := K) (L := L) base
  let : IsFractionRing B L := by
    change IsFractionRing (integralClosure base.valuationSubring L) L
    exact integralClosure.isFractionRing_of_finite_extension K L
  let vL := (IsDiscreteValuationRing.maximalIdeal B).valuation L
  refine ⟨_, inferInstance, vL, inferInstance, ?_, trivial⟩
  exact IsDiscreteValuationRing.equivValuationSubring (A := B) (K := L)

/-- The actual integral closure supplies a rank-one discrete standard adic
valuation, its own maximal-ideal adic completeness, and the comparison of
that valuation ring with the actual integral closure. -/
theorem exists_integralClosure_standard_complete_valuation_data
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ ΓL : Type,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : _root_.Valuation L ΓL,
          ∃ _ : vL.IsRankOneDiscrete,
            IsAdicComplete
              (CanonicalIntegralClosure.maximalIdeal (K := K) (L := L) base)
              (integralClosure base.valuationSubring L) ∧
              ∃ _ : (integralClosure base.valuationSubring L) ≃+*
                vL.valuationSubring,
                True := by
  obtain ⟨ΓL, hΓL, vL, hvdisc, hev, _⟩ :=
    exists_integralClosure_standard_rankOneDiscrete_valuation
      (K := K) (L := L) base
  let : LinearOrderedCommGroupWithZero ΓL := hΓL
  refine ⟨ΓL, inferInstance, vL, hvdisc, ?_, hev, trivial⟩
  exact integralClosure_maximalIdeal_isAdicComplete_of_finite_separable
    (K := K) (L := L) base

/-- The actual integral closure supplies a complete-DVF target whose valuation
subring is ring-equivalent to the actual integral closure. -/
theorem exists_integralClosure_standard_completeDVF
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ target : CompleteDVF.{w, 0} L,
      (∀ z : L,
        z ∈ target.valuation.valuationSubring ↔
          z ∈ (integralClosure base.valuationSubring L).toSubring) ∧
          ∃ _ : (integralClosure base.valuationSubring L) ≃+*
            target.valuationSubring,
            True := by
  let B := integralClosure base.valuationSubring L
  let : IsLocalRing B :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  let : IsDomain B := by
    change IsDomain (integralClosure base.valuationSubring L)
    infer_instance
  let : IsDiscreteValuationRing B :=
    integralClosure_isDiscreteValuationRing_of_finite_separable
      (K := K) (L := L) base
  let : IsFractionRing B L := by
    change IsFractionRing (integralClosure base.valuationSubring L) L
    exact integralClosure.isFractionRing_of_finite_extension K L
  let vL := (IsDiscreteValuationRing.maximalIdeal B).valuation L
  let e : B ≃+* vL.valuationSubring :=
    IsDiscreteValuationRing.equivValuationSubring (A := B) (K := L)
  let : Algebra B vL.valuationSubring := e.toRingHom.toAlgebra
  let eLin : B ≃ₗ[B] vL.valuationSubring :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := by
        intro r x
        change e (r * x) = (algebraMap B vL.valuationSubring r) * e x
        simp [RingHom.algebraMap_toAlgebra] }
  have :
      IsAdicComplete (IsLocalRing.maximalIdeal B) B :=
    integralClosure_maximalIdeal_isAdicComplete_of_finite_separable
      (K := K) (L := L) base
  have hcompleteAsB :
      IsAdicComplete (IsLocalRing.maximalIdeal B) vL.valuationSubring :=
    isAdicComplete_of_linearEquiv
      (M := B) (N := vL.valuationSubring)
      (IsLocalRing.maximalIdeal B) eLin
  have hcompleteMap :
      IsAdicComplete
        ((IsLocalRing.maximalIdeal B).map
          (algebraMap B vL.valuationSubring))
        vL.valuationSubring :=
    (isAdicComplete_map_algebraMap_iff
      (I := IsLocalRing.maximalIdeal B)
      (S := vL.valuationSubring)).2 hcompleteAsB
  have hmem (x : B) :
      algebraMap B vL.valuationSubring x ∈
          IsLocalRing.maximalIdeal vL.valuationSubring ↔
        x ∈ IsLocalRing.maximalIdeal B := by
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hx hunit
      exact hx (hunit.map (algebraMap B vL.valuationSubring))
    · intro hx hunit
      apply hx
      have hpre := hunit.map e.symm.toRingHom
      simpa [RingHom.algebraMap_toAlgebra] using hpre
  have hmapMax :
      (IsLocalRing.maximalIdeal B).map
          (algebraMap B vL.valuationSubring) =
        IsLocalRing.maximalIdeal vL.valuationSubring := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact (hmem x).2 hx
    · intro y hy
      have hx :
          e.symm y ∈ IsLocalRing.maximalIdeal B := by
        apply (hmem (e.symm y)).1
        simpa [RingHom.algebraMap_toAlgebra] using hy
      have hmap :=
        Ideal.mem_map_of_mem (algebraMap B vL.valuationSubring) hx
      simpa [RingHom.algebraMap_toAlgebra] using hmap
  have hcompletev :
      IsAdicComplete
        (IsLocalRing.maximalIdeal vL.valuationSubring)
        vL.valuationSubring := by
    simpa [hmapMax] using hcompleteMap
  have hmapSub :
      Subring.map (algebraMap B L) ⊤ =
        vL.valuationSubring.toSubring :=
    IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
      (A := B) (K := L)
  have hmemStandard (z : L) :
      z ∈ vL.valuationSubring ↔ z ∈ B.toSubring := by
    constructor
    · intro hz
      have hzmap :
          z ∈ Subring.map (algebraMap B L) ⊤ := by
        simpa [hmapSub] using hz
      rcases hzmap with ⟨b, _hbtop, hb⟩
      rw [← hb]
      exact b.2
    · intro hz
      have hzmap :
          z ∈ Subring.map (algebraMap B L) ⊤ :=
        ⟨⟨z, hz⟩, trivial, rfl⟩
      simpa [hmapSub] using hzmap
  let : Valuation.IsCompleteDiscrete vL :=
    { isRankOneDiscrete := inferInstance
      isAdicComplete := hcompletev }
  let target : CompleteDVF.{w, 0} L :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      instValueGroup := inferInstance
      valuation := vL
      instCompleteDiscrete := inferInstance }
  refine ⟨target, ?_, e, trivial⟩
  intro z
  exact hmemStandard z

/-- The standard complete-DVF target supplied by the actual integral closure,
together with its valuation-extension property, integral-closure comparison,
and the fundamental ramification identity. -/
theorem exists_integralClosure_standard_fundamental_identity
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ target : CompleteDVF.{w, 0} L,
      ∃ hExt : base.valuation.HasExtension target.valuation,
        letI : base.valuation.HasExtension target.valuation := hExt
        IsIntegralClosure target.valuationSubring
          base.valuationSubring L ∧
          ValuedExtension.degree base.toDVF target.toDVF =
            ValuedExtension.ramificationIndex base.toDVF target.toDVF *
              ValuedExtension.residueDegree base.toDVF target.toDVF := by
  obtain ⟨target, hmem, _hequiv⟩ :=
    exists_integralClosure_standard_completeDVF
      (K := K) (L := L) base
  have hExt : base.valuation.HasExtension target.valuation := by
    apply _root_.Valuation.HasExtension.ofComapInteger
    ext a
    change
      algebraMap K L a ∈ target.valuation.valuationSubring ↔
        a ∈ base.valuation.valuationSubring
    rw [hmem]
    exact algebraMap_mem_integralClosure_valuationSubring_iff
      (L := L) base.valuation a
  refine ⟨target, hExt, ?_⟩
  let : base.valuation.HasExtension target.valuation := hExt
  have hIntegralClosure :
      IsIntegralClosure target.valuationSubring
        base.valuationSubring L := by
    refine
      { algebraMap_injective := ?_
        isIntegral_iff := ?_ }
    · intro x y hxy
      exact Subtype.ext hxy
    · intro z
      constructor
      · intro hz
        have hzmem :
            z ∈ (integralClosure base.valuationSubring L).toSubring := hz
        exact ⟨⟨z, (hmem z).2 hzmem⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact (hmem (y : L)).1 y.2
  refine ⟨hIntegralClosure, ?_⟩
  let :
      IsIntegralClosure target.valuationSubring
        base.valuationSubring L := hIntegralClosure
  let : IsScalarTower base.valuationSubring
      target.valuationSubring L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  exact isDefectless_of_isIntegralClosure
    (K := K) (L := L) base target

/-- In a finite separable extension of a complete DVF, the actual integral
closure of the base valuation ring is a valuation ring. -/
theorem integralClosure_valuationRing_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ValuationRing (integralClosure base.valuationSubring L) := by
  let : IsLocalRing (integralClosure base.valuationSubring L) :=
    integralClosure_isLocalRing_of_finite_separable (K := K) (L := L) base
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsDomain (integralClosure base.valuationSubring L) := by
    infer_instance
  let : IsDedekindDomain (integralClosure base.valuationSubring L) := by
    exact integralClosure.isDedekindDomain base.valuationSubring K L
  let : IsNoetherianRing (integralClosure base.valuationSubring L) := by
    exact integralClosure.isNoetherianRing (A := base.valuationSubring) (K := K) L
  exact
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
      (integralClosure base.valuationSubring L)).out 3 2).mp
      (show IsDedekindDomain (integralClosure base.valuationSubring L) from
        inferInstance)

/-- Record-free valuative dichotomy for the integral closure in a finite
separable extension of a complete DVF. -/
theorem CanonicalIntegralClosure.mem_or_inv_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∀ z : L,
      z ∈ (integralClosure base.valuationSubring L).toSubring ∨
        z⁻¹ ∈ (integralClosure base.valuationSubring L).toSubring := by
  let B := integralClosure base.valuationSubring L
  let : ValuationRing B :=
    integralClosure_valuationRing_of_finite_separable (K := K) (L := L) base
  let : IsFractionRing base.valuationSubring K :=
    base_valuationSubring_isFractionRing (K := K) base
  let : IsFractionRing B L := by
    change IsFractionRing (integralClosure base.valuationSubring L) L
    exact integralClosure.isFractionRing_of_finite_extension K L
  intro z
  rcases ValuationRing.isInteger_or_isInteger (R := B) (K := L) z with
    hz | hz
  · left
    rcases hz with ⟨y, hy⟩
    rw [← hy]
    exact y.2
  · right
    rcases hz with ⟨y, hy⟩
    rw [← hy]
    exact y.2

/-- In a finite separable extension of a complete DVF, the integral
closure itself supplies a valuation subring whose canonical valuation extends
the base valuation.

This is the record-free source used before a `CompleteDVF` target has been
chosen. -/
theorem exists_integralClosure_valuationSubring_of_finite_separable
    (base : CompleteDVF.{u, v} K)
    [Algebra.IsSeparable K L] :
    ∃ B : ValuationSubring L,
      ∃ hExt : base.valuation.HasExtension B.valuation,
        letI : base.valuation.HasExtension B.valuation := hExt
        B.toSubring = (integralClosure base.valuationSubring L).toSubring ∧
          IsIntegralClosure B base.valuationSubring L := by
  exact
    exists_integralClosure_valuationSubring_isIntegralClosure_of_forall_mem_or_inv
      (L := L) base.valuation
      (CanonicalIntegralClosure.mem_or_inv_of_finite_separable
        (K := K) (L := L) base)

end ValuedExtension
end DiscreteValuationField

end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.Valuation.ValuedAdicComplete
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

universe u v

namespace ValuationTheory

/-!
# Adic completeness of complete rank-one discrete valued fields

This file supplies the common source used in the valuation-topology and adic-completeness arguments: on a
rank-one discrete valued field with archimedean ambient value group, the
native topology of the valuation ring is its maximal-ideal adic topology.
Consequently a complete valued field has an adically complete valuation ring.
-/

noncomputable section

namespace Valuations

open DiscreteValuationField

/-- The valuation ring of a rank-one discrete valued field is a discrete
valuation ring. -/
theorem rankOneDiscreteValuationSubring_isDiscreteValuationRing
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete] :
    IsDiscreteValuationRing
      (Valued.v : Valuation K Gamma).valuationSubring := by
  let F : DVF.{u, v} K :=
    { ValueGroup := Gamma
      valuation := Valued.v }
  exact F.valuationSubring_isDiscreteValuationRing

/-- The native subtype topology on the valuation ring of a rank-one discrete
valued field is its maximal-ideal adic topology. -/
theorem rankOneDiscreteValuationSubring_isAdic
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete] :
    IsAdic
      (IsLocalRing.maximalIdeal
        (Valued.v : Valuation K Gamma).valuationSubring) := by
  let val := (Valued.v : Valuation K Gamma)
  let : IsTopologicalRing val.valuationSubring :=
    Subring.instIsTopologicalRing val.valuationSubring.toSubring
  rcases Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial val with
    ⟨pi, hpi⟩
  rw [isAdic_iff]
  constructor
  · intro n
    have h_radius_ne :
        val (((pi ^ n : val.valuationSubring) : K)) ≠ 0 := by
      change val ((pi : K) ^ n) ≠ 0
      rw [map_pow]
      exact pow_ne_zero n hpi.val_ne_zero
    have h_restrict_radius_ne :
        val.restrict (((pi ^ n : val.valuationSubring) : K)) ≠ 0 := by
      simpa using h_radius_ne
    have h_open_ball_restrict : IsOpen
        {x : K |
          val.restrict x ≤
            val.restrict (((pi ^ n : val.valuationSubring) : K))} :=
      Valued.isOpen_closedBall K h_restrict_radius_ne
    have h_open_ball : IsOpen
        {x : K |
          val x ≤ val (((pi ^ n : val.valuationSubring) : K))} := by
      simpa only [val.restrict_le_iff] using h_open_ball_restrict
    have h_preimage_open : IsOpen
        {x : val.valuationSubring |
          val (x : K) ≤ val (((pi ^ n : val.valuationSubring) : K))} :=
      h_open_ball.preimage continuous_subtype_val
    convert h_preimage_open using 1
    ext x
    exact
      (ValuationTheory.DiscreteValuationField.Valuation.mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
          (val := val) (pi := pi) hpi n)
  · intro s hs
    rcases
        (mem_nhds_subtype (val.valuationSubring : Set K)
          (0 : val.valuationSubring) s).1 hs with
      ⟨t, ht, hts⟩
    rcases (Valued.hasBasis_nhds_zero K Gamma).mem_iff.mp ht with
      ⟨gamma, _hgamma, hgamma_t⟩
    let gamma' : Gammaˣ :=
      Units.map
        (MonoidWithZeroHom.ValueGroup₀.embedding (f := (val : K →*₀ Gamma)))
        gamma
    rcases exists_pow_lt
        (Valuation.IsRankOneDiscrete.generator_lt_one val)
        gamma' with
      ⟨n, hn⟩
    refine ⟨n, ?_⟩
    intro x hx
    apply hts
    apply hgamma_t
    change val.restrict (x : K) < gamma.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hx_le :=
      (ValuationTheory.DiscreteValuationField.Valuation.mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
          (val := val) (pi := pi) hpi n).1 hx
    calc
      val (x : K) ≤ val (((pi ^ n : val.valuationSubring) : K)) := hx_le
      _ = ((Valuation.IsRankOneDiscrete.generator val) ^ n : Gamma) := by
            simp [map_pow, hpi.val]
      _ < MonoidWithZeroHom.ValueGroup₀.embedding (f := (val : K →*₀ Gamma)) gamma.1 := by
        have hn_coe := Units.val_lt_val.mp hn
        change
          ((Valuation.IsRankOneDiscrete.generator val : Gammaˣ) : Gamma) ^ n <
            MonoidWithZeroHom.ValueGroup₀.embedding
              (f := (val : K →*₀ Gamma)) gamma.1 at hn_coe
        exact hn_coe

/-- Completeness of a rank-one discrete valued field produces adic
completeness of its valuation ring; no adic-completeness assumption is
exposed. -/
theorem rankOneDiscreteValuationSubring_isAdicComplete
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K] :
    IsAdicComplete
      (IsLocalRing.maximalIdeal
        (Valued.v : Valuation K Gamma).valuationSubring)
      (Valued.v : Valuation K Gamma).valuationSubring := by
  let val := (Valued.v : Valuation K Gamma)
  let : IsUniformAddGroup val.valuationSubring :=
    val.valuationSubring.toAddSubgroup.isUniformAddGroup
  let : IsTopologicalRing val.valuationSubring :=
    Subring.instIsTopologicalRing val.valuationSubring.toSubring
  let : CompleteSpace val.valuationSubring :=
    (Valued.isClosed_valuationSubring K).completeSpace_coe
  exact rankOneDiscreteValuationSubring_isAdic.isAdicComplete_iff.2
    ⟨inferInstance, inferInstance⟩

/-- A complete rank-one discrete valued field, equipped with its distinguished
valuation, gives a `CompleteDVF` by construction. -/
noncomputable def completeDVFOfCompleteValuedField
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma] [MulArchimedean Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K] :
    CompleteDVF.{u, v} K where
  ValueGroup := Gamma
  valuation := Valued.v
  instCompleteDiscrete :=
    { isRankOneDiscrete := inferInstance
      isAdicComplete := rankOneDiscreteValuationSubring_isAdicComplete }

end Valuations
end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Complete-DVF packages for local fields and their finite extensions

The canonical complete discrete valuation on a nonarchimedean local field,
and an integral-closure valuation chosen on each finite separable extension.
-/

noncomputable section

namespace LocalFieldTheory

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open scoped ValuativeRel

universe u v y

/-! ## The canonical complete discrete valuation -/

/-- The canonical valuation of a nonarchimedean local field, packaged as a
complete discrete valuation field. -/
noncomputable def localCompleteDVF
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    CompleteDVF.{u, u} K := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let v : Valuation K (ValuativeRel.ValueGroupWithZero K) := Valued.v
  let e :=
    (OrderMonoidIso.unitsCongr
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).trans
      OrderMonoidIso.unitsWithZero
  letI : IsCyclic (ValuativeRel.ValueGroupWithZero K)ˣ :=
    e.toMulEquiv.isCyclic.mpr inferInstance
  letI : v.IsNontrivial :=
    (ValuativeRel.isNontrivial_iff_isNontrivial v).mp inferInstance
  letI : IsCyclic (MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom) :=
    Subgroup.isCyclic_of_le
      (show MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom ≤ ⊤ from le_top)
  letI : v.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' v
  exact ValuationTheory.Valuations.completeDVFOfCompleteValuedField

/-- The canonical complete-DVF packages preserve an existing extension of
the underlying valuative relations. -/
theorem localCompleteDVFValuation_hasExtension
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    (localCompleteDVF K).valuation.HasExtension
      (localCompleteDVF L).valuation := by
  apply Valuation.HasExtension.ofComapInteger
  ext x
  change
    ValuativeRel.valuation L (algebraMap K L x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
  exact
    Valuation.HasExtension.val_map_le_one_iff
      (ValuativeRel.valuation K) (ValuativeRel.valuation L) x

/-- The valuation integer ring of a finite separable local extension is the
integral closure of the base valuation integer ring. -/
theorem localCompleteDVF_integerRing_isIntegralClosure
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    IsIntegralClosure 𝒪[L] 𝒪[K] L := by
  let : (localCompleteDVF K).valuation.HasExtension
      (localCompleteDVF L).valuation :=
    localCompleteDVFValuation_hasExtension K L
  let : IsScalarTower
      (localCompleteDVF K).valuationSubring
      (localCompleteDVF L).valuationSubring L :=
    Valuation.valuationSubring_isScalarTower_of_hasExtension
      (localCompleteDVF K).valuation (localCompleteDVF L).valuation
  exact
    target_valuationSubring_isIntegralClosure_of_finite_separable
      (K := K) (L := L) (localCompleteDVF K) (localCompleteDVF L)

/-- The valuation integer ring of a finite separable local extension is a
finite module over the base valuation integer ring. -/
theorem localCompleteDVF_integerRing_moduleFinite
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    Module.Finite 𝒪[K] 𝒪[L] := by
  let : IsIntegralClosure 𝒪[L] 𝒪[K] L :=
    localCompleteDVF_integerRing_isIntegralClosure K L
  exact IsIntegralClosure.finite 𝒪[K] K L 𝒪[L]

/-! ## Chosen ramification data for an arbitrary finite local extension -/

 theorem chosenLocalExtensionCompleteDVF_exists
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ target : CompleteDVF.{0, 0} L,
      ∃ hExt : (localCompleteDVF K).valuation.HasExtension target.valuation,
        letI : (localCompleteDVF K).valuation.HasExtension target.valuation :=
          hExt
        IsIntegralClosure target.valuationSubring
          (localCompleteDVF K).valuationSubring L := by
  obtain ⟨target, hExt, hIntegralClosure, _hDefectless⟩ :=
    exists_integralClosure_standard_fundamental_identity
      (K := K) (L := L) (localCompleteDVF K)
  exact ⟨target, hExt, hIntegralClosure⟩

/-- A complete discrete valuation on an arbitrary finite separable extension
of a nonarchimedean local field, chosen from its actual integral closure. -/
noncomputable def chosenLocalExtensionCompleteDVF
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    CompleteDVF.{0, 0} L :=
  Classical.choose (chosenLocalExtensionCompleteDVF_exists K L)

/-- The chosen valuation on a finite local extension extends the canonical
valuation of its base field. -/
theorem chosenLocalExtensionCompleteDVF_hasExtension
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (localCompleteDVF K).valuation.HasExtension
      (chosenLocalExtensionCompleteDVF K L).valuation :=
  Classical.choose
    (Classical.choose_spec (chosenLocalExtensionCompleteDVF_exists K L))

/-- Supplies the valuation-extension instance for the chosen finite local
extension target. -/
noncomputable instance chosenLocalExtensionCompleteDVF.instHasExtension
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (localCompleteDVF K).valuation.HasExtension
      (chosenLocalExtensionCompleteDVF K L).valuation :=
  chosenLocalExtensionCompleteDVF_hasExtension K L

/-- The chosen valuation ring is the actual integral closure of the
canonical valuation ring of the base local field. -/
theorem chosenLocalExtensionCompleteDVF_isIntegralClosure
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    IsIntegralClosure
      (chosenLocalExtensionCompleteDVF K L).valuationSubring
      (localCompleteDVF K).valuationSubring L :=
  Classical.choose_spec
    (Classical.choose_spec (chosenLocalExtensionCompleteDVF_exists K L))

/-- The chosen valuation ring of a finite separable local extension is a
finite module over the canonical base valuation ring. -/
theorem chosenLocalExtensionCompleteDVF_valuationSubring_moduleFinite
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Module.Finite
      (localCompleteDVF K).valuationSubring
      (chosenLocalExtensionCompleteDVF K L).valuationSubring := by
  let : IsIntegralClosure
      (chosenLocalExtensionCompleteDVF K L).valuationSubring
      (localCompleteDVF K).valuationSubring L :=
    chosenLocalExtensionCompleteDVF_isIntegralClosure K L
  exact IsIntegralClosure.finite
    (localCompleteDVF K).valuationSubring K L
    (chosenLocalExtensionCompleteDVF K L).valuationSubring

/-- Completeness of the base makes the chosen valuation extension unique. -/
theorem chosenLocalExtensionCompleteDVF_hasUniqueValuationExtension
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ValuedExtension.HasUniqueValuationExtension.{0, 0, 0, 0, y}
      (base := localCompleteDVF K)
      (target := chosenLocalExtensionCompleteDVF K L) :=
  hasUniqueValuationExtension_of_finite_separable
    (localCompleteDVF K) (chosenLocalExtensionCompleteDVF K L)

end LocalFieldTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormalizedIntegerValuation
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The normalized integer valuation of a local field

The Kummer branch of the local existence theorem uses power-class index
formulas stated for valuations with value group
`WithZero (Multiplicative ℤ)`.  A nonarchimedean local field carries its
canonical valuation in an intrinsic value group.  This file transports that
valuation to the integer model and proves that completeness and the finite
residue field are preserved.
-/

noncomputable section

namespace LocalFieldTheory

open scoped ValuativeRel

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The canonical local valuation, normalized to the value group
`WithZero (Multiplicative ℤ)`. -/
noncomputable def localIntegerValuation :
    _root_.Valuation K (WithZero (Multiplicative ℤ)) :=
  _root_.Valuation.map
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
    (ValuativeRel.valuation K)

/-- The integer-valued valuation applies the canonical value-group isomorphism. -/
@[simp]
theorem localIntegerValuation_apply (x : K) :
    localIntegerValuation K x =
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (ValuativeRel.valuation K x) :=
  rfl

/-- The valuation in the canonical complete-DVF package is the original local valuation. -/
theorem localCompleteDVF_valuation_eq :
    (localCompleteDVF K).valuation = ValuativeRel.valuation K := by
  unfold localCompleteDVF
  unfold ValuationTheory.Valuations.completeDVFOfCompleteValuedField
  rfl

/-- A finite separable local extension is finite over the actual canonical
valuation integer ring.  This transports the finite-module theorem for the
complete-DVF packages along the equality of their valuations. -/
theorem integerRing_moduleFinite_of_finite_separable
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    Module.Finite
      (ValuativeRel.valuation K).integer
      (ValuativeRel.valuation L).integer := by
  let :
      (localCompleteDVF K).valuation.HasExtension
        (localCompleteDVF L).valuation :=
    localCompleteDVFValuation_hasExtension K L
  let :
      IsScalarTower (localCompleteDVF K).valuationSubring
        (localCompleteDVF L).valuationSubring L :=
    IsScalarTower.of_algebraMap_eq' rfl
  let :
      Module.Finite (localCompleteDVF K).valuationSubring
        (localCompleteDVF L).valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      (localCompleteDVF K) (localCompleteDVF L)
  have hK :
      (ValuativeRel.valuation K).integer =
        ((localCompleteDVF K).valuation.valuationSubring).toSubring := by
    ext x
    change
      (ValuativeRel.valuation K) x ≤ 1 ↔
        (localCompleteDVF K).valuation x ≤ 1
    rw [localCompleteDVF_valuation_eq]
    rfl
  have hL :
      (ValuativeRel.valuation L).integer =
        ((localCompleteDVF L).valuation.valuationSubring).toSubring := by
    ext x
    change
      (ValuativeRel.valuation L) x ≤ 1 ↔
        (localCompleteDVF L).valuation x ≤ 1
    rw [localCompleteDVF_valuation_eq]
    rfl
  let eK :
      (localCompleteDVF K).valuationSubring ≃+*
        (ValuativeRel.valuation K).integer :=
    RingEquiv.subringCongr hK.symm
  let eL :
      (localCompleteDVF L).valuationSubring ≃+*
        (ValuativeRel.valuation L).integer :=
    RingEquiv.subringCongr hL.symm
  refine Module.Finite.of_equiv_equiv eK eL ?_
  ext x
  rfl

/-- Normalizing the value group does not change the valuation ring. -/
theorem localIntegerValuation_valuationSubring_eq :
    (localIntegerValuation K).valuationSubring =
      (localCompleteDVF K).valuation.valuationSubring := by
  rw [localCompleteDVF_valuation_eq]
  ext x
  change
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
  simpa only [map_one] using
    (map_le_map_iff
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
      (a := ValuativeRel.valuation K x) (b := 1))

/-- The normalized integer valuation is onto. -/
theorem localIntegerValuation_surjective :
    Function.Surjective (localIntegerValuation K) := by
  intro gamma
  obtain ⟨x, hx⟩ :=
    ValuativeRel.valuation_surjective
      ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm gamma)
  refine ⟨x, ?_⟩
  simp [localIntegerValuation, hx]

/-- Identity on field elements gives the valuation-ring equivalence attached
to the normalization of the value group. -/
noncomputable def localIntegerValuationSubringEquiv :
    (localIntegerValuation K).valuationSubring ≃+*
      (localCompleteDVF K).valuationSubring where
  toFun := fun x => ⟨x, by
    change (localCompleteDVF K).valuation (x : K) ≤ 1
    rw [localCompleteDVF_valuation_eq]
    have hx :
        IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
            (ValuativeRel.valuation K (x : K)) ≤
          IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K 1 := by
      have hxmem := x.property
      change localIntegerValuation K (x : K) ≤ 1 at hxmem
      rw [localIntegerValuation_apply] at hxmem
      simpa only [map_one] using hxmem
    exact
      (map_le_map_iff
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).mp hx⟩
  invFun := fun x => ⟨x, by
    have hx : ValuativeRel.valuation K (x : K) ≤ 1 := by
      have hxmem := x.property
      change (localCompleteDVF K).valuation (x : K) ≤ 1 at hxmem
      rw [localCompleteDVF_valuation_eq] at hxmem
      exact hxmem
    change
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K (x : K)) ≤ 1
    simpa only [localIntegerValuation, _root_.Valuation.map_apply,
      map_one] using
      (map_le_map_iff
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).mpr hx⟩
  left_inv := fun x => by ext; rfl
  right_inv := fun x => by ext; rfl
  map_mul' := fun x y => by ext; rfl
  map_add' := fun x y => by ext; rfl

/-- The valuation-subring equivalence preserves the underlying element of `K`. -/
@[simp]
theorem localIntegerValuationSubringEquiv_apply_coe
    (x : (localIntegerValuation K).valuationSubring) :
    ((localIntegerValuationSubringEquiv K x :
      (localCompleteDVF K).valuationSubring) : K) = x := by
  rfl

/-- The valuation-subring equivalence preserves membership in the maximal ideal. -/
theorem localIntegerValuationSubringEquiv_mem_maximalIdeal_iff
    (x : (localIntegerValuation K).valuationSubring) :
    localIntegerValuationSubringEquiv K x ∈
        IsLocalRing.maximalIdeal (localCompleteDVF K).valuationSubring ↔
      x ∈ IsLocalRing.maximalIdeal
        (localIntegerValuation K).valuationSubring := by
  rw [_root_.Valuation.mem_maximalIdeal_iff,
    _root_.Valuation.mem_maximalIdeal_iff]
  change
    ValuativeRel.valuation K (x : K) < 1 ↔
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (ValuativeRel.valuation K (x : K)) < 1
  simpa only [map_one] using
    (map_lt_map_iff
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
      (a := ValuativeRel.valuation K (x : K)) (b := 1)).symm

/-- The valuation-subring equivalence maps the integer maximal ideal onto the canonical one. -/
@[simp]
theorem localIntegerValuationSubringEquiv_map_maximalIdeal :
    (IsLocalRing.maximalIdeal
        (localIntegerValuation K).valuationSubring).map
      (localIntegerValuationSubringEquiv K :
        (localIntegerValuation K).valuationSubring →+*
          (localCompleteDVF K).valuationSubring) =
      IsLocalRing.maximalIdeal (localCompleteDVF K).valuationSubring := by
  let e := localIntegerValuationSubringEquiv K
  ext y
  rw [Ideal.mem_map_iff_of_surjective (e :
    (localIntegerValuation K).valuationSubring →+*
      (localCompleteDVF K).valuationSubring) e.surjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact
      (localIntegerValuationSubringEquiv_mem_maximalIdeal_iff K x).2 hx
  · intro hy
    refine ⟨e.symm y, ?_, by simp [e]⟩
    exact
      (localIntegerValuationSubringEquiv_mem_maximalIdeal_iff K
        (e.symm y)).1 (by simpa [e] using hy)

/-- The normalized valuation is a complete discrete valuation. -/
noncomputable instance localIntegerValuation_isCompleteDiscrete :
    ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete
      (localIntegerValuation K) where
  isRankOneDiscrete := by
    let v := localIntegerValuation K
    have : v.IsNontrivial := by
      obtain ⟨x, hx⟩ :=
        localIntegerValuation_surjective K (WithZero.exp (-1 : ℤ))
      refine ⟨⟨x, ?_, ?_⟩⟩
      · rw [hx]
        simp
      · rw [hx]
        change WithZero.exp (-1 : ℤ) ≠ WithZero.exp (0 : ℤ)
        simp
    have : IsCyclic (MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom) :=
      Subgroup.isCyclic_of_le
        (show MonoidWithZeroHom.valueGroup v.toMonoidWithZeroHom ≤ ⊤ from le_top)
    exact _root_.Valuation.IsRankOneDiscrete.mk' v
  isAdicComplete := by
    let e := localIntegerValuationSubringEquiv K
    let : IsAdicComplete
        (IsLocalRing.maximalIdeal (localCompleteDVF K).valuationSubring)
        (localCompleteDVF K).valuationSubring :=
      (localCompleteDVF K).isAdicComplete
    have hcomplete :
        IsAdicComplete
          ((IsLocalRing.maximalIdeal
            (localCompleteDVF K).valuationSubring).map
              (e.symm : (localCompleteDVF K).valuationSubring →+*
                (localIntegerValuation K).valuationSubring))
          (localIntegerValuation K).valuationSubring :=
      ValuationTheory.DiscreteValuationField.isAdicComplete_map_ringEquiv
        (I := IsLocalRing.maximalIdeal
          (localCompleteDVF K).valuationSubring) e.symm
    have hmap :
        (IsLocalRing.maximalIdeal
          (localCompleteDVF K).valuationSubring).map
            (e.symm : (localCompleteDVF K).valuationSubring →+*
              (localIntegerValuation K).valuationSubring) =
          IsLocalRing.maximalIdeal
            (localIntegerValuation K).valuationSubring := by
      ext x
      rw [Ideal.mem_map_iff_of_surjective
        (e.symm : (localCompleteDVF K).valuationSubring →+*
          (localIntegerValuation K).valuationSubring) e.symm.surjective]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact
          (localIntegerValuationSubringEquiv_mem_maximalIdeal_iff K
            (e.symm y)).1 (by simpa [e] using hy)
      · intro hx
        refine ⟨e x, ?_, by simp [e]⟩
        exact
          (localIntegerValuationSubringEquiv_mem_maximalIdeal_iff K x).2 hx
    simpa [hmap] using hcomplete

/-- The normalized valuation has the same finite residue field as the
canonical local valuation. -/
noncomputable instance localIntegerValuation_residueFinite :
    Finite
      (IsLocalRing.ResidueField
        (localIntegerValuation K).valuationSubring) := by
  have hfinite : Finite (localCompleteDVF K).residueField := by
    change Finite 𝓀[K]
    infer_instance
  let e := localIntegerValuationSubringEquiv K
  exact Finite.of_equiv (localCompleteDVF K).residueField
    (IsLocalRing.ResidueField.mapEquiv e).symm.toEquiv

end LocalFieldTheory

end

end
