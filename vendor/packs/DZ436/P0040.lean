-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import DZ436.P0025
public import DZ436.P0023
public import DZ436.P0022
public import DZ436.P0027
public import DZ436.P0017
public import ValuedFieldTheory.Valuation.AbsoluteValue.Completion
public import DZ436.P0033
public import ValuedFieldTheory.Valuation.AbsoluteValue.Extension
public import ValuedFieldTheory.Valuation.AbsoluteValue.Nonarchimedean
public import DZ436.P0015
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.FieldTheory.Separable

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.Completion.AbsoluteValueExtensions
section






























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



























set_option autoImplicit false

/-!
# Extension of valuations to finite field extensions

The setup uses nontrivial real-valued absolute values throughout.  For an
absolute value `v` on `K`, we use mathlib's completion `v.Completion` and its
concrete algebraic closure.  The absolute value `bar v` on that algebraic
closure is produced by the unique-extension unique extension theorem, not supplied as an
extra hypothesis.
-/

noncomputable section

open scoped Topology

namespace AlgebraicNumberTheory
namespace Valuations

universe u v

/-- Absolute values on `L` which extend `v` pointwise.  This is the common
index type for the valuation-extension theorem and the factor correspondence in the extension-factor correspondence. -/
abbrev AbsoluteValueExtension
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (L : Type v) [Field L] [Algebra K L] :=
  {w : AbsoluteValue L ℝ // AbsoluteValue.Extends vK w}

/-- An exact extension of a nontrivial absolute value is nontrivial. -/
theorem AbsoluteValueExtension.isNontrivial
    {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    {vK : AbsoluteValue K ℝ}
    (u : AbsoluteValueExtension vK L)
    (hvK : vK.IsNontrivial) :
    u.1.IsNontrivial := by
  rcases hvK with ⟨a, ha, hva⟩
  refine
    ⟨algebraMap K L a,
      (map_ne_zero (algebraMap K L)).2 ha, ?_⟩
  simpa only [u.2 a] using hva

/-- The concrete algebraic closure `\bar K_v` used in the valuation-extension theorem. -/
abbrev absoluteValueExtension_algebraicCompletionClosure
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ) :=
  AlgebraicClosure vK.Completion

/-- The unique extension `\bar v` of the completion absolute value to
`\bar K_v`. -/
noncomputable def absoluteValueExtension_algebraicClosureAbsoluteValue
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial) :
    AbsoluteValue (absoluteValueExtension_algebraicCompletionClosure vK) ℝ :=
  (AbsoluteValue.uniqueAlgebraicExtension
    (AbsoluteValue.completionAbsoluteValue vK)
    (AbsoluteValue.completionAbsoluteValue_complete vK)
    (AbsoluteValue.completionAbsoluteValue_isNontrivial vK hvK)).extension

@[simp]
theorem absoluteValueExtension_algebraicClosureAbsoluteValue_algebraMap
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial) (x : vK.Completion) :
    absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK
        (algebraMap vK.Completion
          (absoluteValueExtension_algebraicCompletionClosure vK) x) =
      AbsoluteValue.completionAbsoluteValue vK x := by
  exact
    (AbsoluteValue.uniqueAlgebraicExtension
      (AbsoluteValue.completionAbsoluteValue vK)
      (AbsoluteValue.completionAbsoluteValue_complete vK)
      (AbsoluteValue.completionAbsoluteValue_isNontrivial vK hvK)).isExtension x


/-- A `K_v`-embedding of the algebraic localization into `\bar K_v`. -/
noncomputable def absoluteValueExtension_localizationEmbedding
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalization vK w.1 w.2 →ₐ[vK.Completion]
      absoluteValueExtension_algebraicCompletionClosure vK := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  letI : Algebra.IsAlgebraic vK.Completion
      (AbsoluteValue.algebraicLocalization vK w.1 w.2) :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.1 w.2
  letI : Module.IsTorsionFree vK.Completion
      (AbsoluteValue.algebraicLocalization vK w.1 w.2) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (algebraMap vK.Completion
        (AbsoluteValue.algebraicLocalization vK w.1 w.2)).injective
  letI : Module.IsTorsionFree vK.Completion
      (absoluteValueExtension_algebraicCompletionClosure vK) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (algebraMap vK.Completion
        (absoluteValueExtension_algebraicCompletionClosure vK)).injective
  exact IsAlgClosed.lift

/-- The localization absolute value is the pullback of `\bar v` along the
chosen localization embedding. -/
theorem absoluteValueExtension_localizationAbsoluteValue_eq_pullback
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2 =
      (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).comp
        (absoluteValueExtension_localizationEmbedding vK w).injective := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let : Algebra.IsAlgebraic vK.Completion
      (AbsoluteValue.algebraicLocalization vK w.1 w.2) :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.1 w.2
  let R := AbsoluteValue.uniqueAlgebraicExtension
    (K := vK.Completion) (L := AbsoluteValue.algebraicLocalization vK w.1 w.2)
    (AbsoluteValue.completionAbsoluteValue vK)
    (AbsoluteValue.completionAbsoluteValue_complete vK)
    (AbsoluteValue.completionAbsoluteValue_isNontrivial vK hvK)
  have hleft : AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2 = R.extension :=
    R.unique _ (AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2)
  have hright :
      (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).comp
          (absoluteValueExtension_localizationEmbedding vK w).injective = R.extension := by
    apply R.unique
    intro x
    change absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK
      (absoluteValueExtension_localizationEmbedding vK w
        (algebraMap vK.Completion (AbsoluteValue.algebraicLocalization vK w.1 w.2) x)) = _
    rw [(absoluteValueExtension_localizationEmbedding vK w).commutes]
    exact absoluteValueExtension_algebraicClosureAbsoluteValue_algebraMap vK hvK x
  exact hleft.trans hright.symm

/-- Pull `\bar v` back along a `K`-embedding of `L` into `\bar K_v`. -/
noncomputable def absoluteValueExtension_pullback
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK) :
    AbsoluteValue L ℝ :=
  (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).comp tau.injective

/-- Every pullback along a `K`-embedding is an exact extension of `v`. -/
theorem absoluteValueExtension_pullback_extends
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK) :
    AbsoluteValue.Extends vK (absoluteValueExtension_pullback vK hvK tau) := by
  intro x
  change absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK
    (tau (algebraMap K L x)) = vK x
  rw [tau.commutes,
    IsScalarTower.algebraMap_apply K vK.Completion
      (absoluteValueExtension_algebraicCompletionClosure vK),
    absoluteValueExtension_algebraicClosureAbsoluteValue_algebraMap]
  exact AbsoluteValue.completionAbsoluteValue_coe vK x

/-- Extend an exact nontrivial absolute value through an algebraic
tower to an algebraically closed overfield.

The construction pulls the canonical absolute value on the algebraic
closure of the completion back along an actual embedding of the
overfield.  Unlike the finite normal-closure specialization, this
statement does not impose a finite-dimensional hypothesis. -/
noncomputable def AbsoluteValueExtension.extendToAlgebraicallyClosed
    {K : Type u} {L : Type v} {Ω : Type*}
    [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω]
    [IsScalarTower K L Ω]
    [Algebra.IsAlgebraic L Ω] [IsAlgClosed Ω]
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (u : AbsoluteValueExtension vK L) :
    AbsoluteValueExtension vK Ω := by
  let τ :
      Ω →ₐ[L]
        absoluteValueExtension_algebraicCompletionClosure u.1 :=
    IsAlgClosed.lift
  let wΩ : AbsoluteValue Ω ℝ :=
    absoluteValueExtension_pullback
      u.1 (u.isNontrivial hvK) τ
  have hwΩ :
      AbsoluteValue.Extends u.1 wΩ :=
    absoluteValueExtension_pullback_extends
      u.1 (u.isNontrivial hvK) τ
  exact
    { val := wΩ
      property := by
        intro x
        rw [IsScalarTower.algebraMap_apply K L Ω,
          hwΩ, u.2] }

/-- The extension to an algebraically closed overfield restricts to
the original exact absolute value on the intermediate field. -/
@[simp]
theorem AbsoluteValueExtension.extendToAlgebraicallyClosed_algebraMap
    {K : Type u} {L : Type v} {Ω : Type*}
    [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra L Ω] [Algebra K Ω]
    [IsScalarTower K L Ω]
    [Algebra.IsAlgebraic L Ω] [IsAlgClosed Ω]
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (u : AbsoluteValueExtension vK L)
    (x : L) :
    (u.extendToAlgebraicallyClosed vK hvK :
        AbsoluteValueExtension vK Ω).1
        (algebraMap L Ω x) =
      u.1 x := by
  change
    absoluteValueExtension_pullback
        u.1 (u.isNontrivial hvK) IsAlgClosed.lift
        (algebraMap L Ω x) =
      u.1 x
  exact
    absoluteValueExtension_pullback_extends
      u.1 (u.isNontrivial hvK) IsAlgClosed.lift x

/-- The `K`-embedding attached to an exact extension `w | v`. -/
noncomputable def absoluteValueExtension_embeddingOfExtension
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L) :
    L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  let phi := absoluteValueExtension_localizationEmbedding vK w
  refine
    { __ := phi.toRingHom.comp (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2)
      commutes' := ?_ }
  intro x
  change phi (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
    (algebraMap K L x)) = algebraMap K
      (absoluteValueExtension_algebraicCompletionClosure vK) x
  rw [AbsoluteValue.toAlgebraicLocalization_algebraMap,
    phi.commutes]
  rfl

@[simp]
theorem absoluteValueExtension_embeddingOfExtension_apply
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L)
    (x : L) :
    absoluteValueExtension_embeddingOfExtension vK w x =
      absoluteValueExtension_localizationEmbedding vK w
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) :=
  rfl

/-- The canonical embedding attached to `w` pulls `\bar v` back to `w`.
This is the witness equality used in the valuation-extension theorem(i). -/
theorem absoluteValueExtension_extension_eq_pullback_embeddingOfExtension
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    w.1 = absoluteValueExtension_pullback vK hvK
      (absoluteValueExtension_embeddingOfExtension vK w) := by
  ext x
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  have h := congrArg
    (fun a : AbsoluteValue (AbsoluteValue.algebraicLocalization vK w.1 w.2) ℝ =>
      a (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x))
    (absoluteValueExtension_localizationAbsoluteValue_eq_pullback vK hvK w)
  calc
    w.1 x = AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) :=
      (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 x).symm
    _ = absoluteValueExtension_pullback vK hvK
        (absoluteValueExtension_embeddingOfExtension vK w) x := by
      change AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) =
        (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).comp
          (absoluteValueExtension_localizationEmbedding vK w).injective
          (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x)
      exact h

/-- Clause (i) of the valuation-extension theorem: every exact extension of `v` to an algebraic extension
`L / K` is the pullback of `\bar v` along a `K`-embedding into `\bar K_v`. -/
theorem absoluteValueExtension_extension_exists_embedding
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    ∃ tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK,
      w.1 = absoluteValueExtension_pullback vK hvK tau := by
  exact ⟨absoluteValueExtension_embeddingOfExtension vK w,
    absoluteValueExtension_extension_eq_pullback_embeddingOfExtension vK hvK w⟩

/-- Conjugacy of two `K`-embeddings over the completion `K_v`. -/
def AbsoluteValueExtensionConjugateOverCompletion
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ)
    (tau tau' : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK) : Prop :=
  ∃ sigma : absoluteValueExtension_algebraicCompletionClosure vK ≃ₐ[vK.Completion]
      absoluteValueExtension_algebraicCompletionClosure vK,
    ∀ x : L, tau' x = sigma (tau x)

/-- The unique extension `\bar v` is invariant under every automorphism over
`K_v`. -/
theorem absoluteValueExtension_algebraicClosureAbsoluteValue_algEquiv
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (sigma : absoluteValueExtension_algebraicCompletionClosure vK
      ≃ₐ[vK.Completion] absoluteValueExtension_algebraicCompletionClosure vK)
    (x : absoluteValueExtension_algebraicCompletionClosure vK) :
    absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK (sigma x) =
      absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK x := by
  let R := AbsoluteValue.uniqueAlgebraicExtension
    (K := vK.Completion)
    (L := absoluteValueExtension_algebraicCompletionClosure vK)
    (AbsoluteValue.completionAbsoluteValue vK)
    (AbsoluteValue.completionAbsoluteValue_complete vK)
    (AbsoluteValue.completionAbsoluteValue_isNontrivial vK hvK)
  let a : AbsoluteValue (absoluteValueExtension_algebraicCompletionClosure vK) ℝ :=
    (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).comp
      (f := sigma.toRingHom) sigma.injective
  have ha : a = absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK := by
    change a = R.extension
    apply R.unique
    intro y
    change absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK
      (sigma (algebraMap vK.Completion
        (absoluteValueExtension_algebraicCompletionClosure vK) y)) = _
    rw [sigma.commutes]
    exact absoluteValueExtension_algebraicClosureAbsoluteValue_algebraMap vK hvK y
  exact congrArg (fun b : AbsoluteValue _ ℝ => b x) ha

/-- Conjugate embeddings induce the same extension of `v`. -/
theorem absoluteValueExtension_pullback_eq_of_conjugate
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    {tau tau' : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK}
    (hconj : AbsoluteValueExtensionConjugateOverCompletion vK tau tau') :
    absoluteValueExtension_pullback vK hvK tau =
      absoluteValueExtension_pullback vK hvK tau' := by
  rcases hconj with ⟨sigma, hsigma⟩
  ext x
  change absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK (tau x) =
    absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK (tau' x)
  rw [hsigma x, absoluteValueExtension_algebraicClosureAbsoluteValue_algEquiv]

/-- The dense embedding of `\bar K_v` into its metric completion. -/
noncomputable def absoluteValueExtension_algebraicClosureToCompletionRingHom
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial) :
    absoluteValueExtension_algebraicCompletionClosure vK →+*
      (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).Completion :=
  AbsoluteValue.toCompletion (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK)

@[simp]
theorem absoluteValueExtension_algebraicClosureToCompletionRingHom_apply
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (x : absoluteValueExtension_algebraicCompletionClosure vK) :
    absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK x =
      ((WithAbs.equiv
        (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK)).symm x :
          (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).Completion) :=
  AbsoluteValue.toCompletion_apply _ x

/-- The `K_v`-algebra structure on the completion of `\bar K_v` induced by
the dense algebraic closure. -/
@[implicit_reducible]
noncomputable def absoluteValueExtension_algebraicClosureCompletionAlgebra
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial) :
    Algebra vK.Completion
      (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).Completion :=
  ((absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK).comp
    (algebraMap vK.Completion
      (absoluteValueExtension_algebraicCompletionClosure vK))).toAlgebra

/-- The dense algebraic-closure map as a `K_v`-algebra homomorphism. -/
noncomputable def absoluteValueExtension_algebraicClosureToCompletionAlgHom
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial) :
    letI := absoluteValueExtension_algebraicClosureCompletionAlgebra vK hvK
    absoluteValueExtension_algebraicCompletionClosure vK →ₐ[vK.Completion]
      (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).Completion := by
  letI := absoluteValueExtension_algebraicClosureCompletionAlgebra vK hvK
  exact
    { __ := absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK
      commutes' _ := rfl }

/-- A valuation-preserving `K`-embedding `tau` extends isometrically from
`L` to a map between metric completions. -/
noncomputable def absoluteValueExtension_embeddingToAlgebraicClosureCompletionRingHom
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK) :
    WithAbs w.1 →+*
      (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).Completion :=
  (absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK).comp
    (tau.toRingHom.comp (WithAbs.equiv w.1).toRingHom)

theorem absoluteValueExtension_embeddingToAlgebraicClosureCompletion_norm
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK)
    (htau : w.1 = absoluteValueExtension_pullback vK hvK tau)
    (x : WithAbs w.1) :
    ‖absoluteValueExtension_embeddingToAlgebraicClosureCompletionRingHom
        vK hvK w tau x‖ = ‖x‖ := by
  change ‖absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK
    (tau (WithAbs.equiv w.1 x))‖ = ‖x‖
  rw [absoluteValueExtension_algebraicClosureToCompletionRingHom_apply,
    AbsoluteValue.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs]
  have h := congrArg (fun a : AbsoluteValue L ℝ =>
    a (WithAbs.equiv w.1 x)) htau
  exact h.symm

/-- The isometry on the dense field underlying the preceding completion
map. -/
theorem absoluteValueExtension_embeddingToAlgebraicClosureCompletion_isometry
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK)
    (htau : w.1 = absoluteValueExtension_pullback vK hvK tau) :
    Isometry (absoluteValueExtension_embeddingToAlgebraicClosureCompletionRingHom
      vK hvK w tau) :=
  AddMonoidHomClass.isometry_of_norm _
    (absoluteValueExtension_embeddingToAlgebraicClosureCompletion_norm
      vK hvK w tau htau)

/-- Extension of `tau` to the completion `L_w`. -/
noncomputable def absoluteValueExtension_embeddingCompletionMap
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK)
    (htau : w.1 = absoluteValueExtension_pullback vK hvK tau) :
    w.1.Completion →+*
      (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).Completion :=
  (UniformSpace.Completion.extensionHom
    (absoluteValueExtension_embeddingToAlgebraicClosureCompletionRingHom
      vK hvK w tau)
    (absoluteValueExtension_embeddingToAlgebraicClosureCompletion_isometry
      vK hvK w tau htau).continuous).comp AbsoluteValue.Completion.toCompletion

@[simp]
theorem absoluteValueExtension_embeddingCompletionMap_coe
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK)
    (htau : w.1 = absoluteValueExtension_pullback vK hvK tau)
    (x : WithAbs w.1) :
    absoluteValueExtension_embeddingCompletionMap vK hvK w tau htau
        (x : w.1.Completion) =
      absoluteValueExtension_embeddingToAlgebraicClosureCompletionRingHom
        vK hvK w tau x := by
  rw [absoluteValueExtension_embeddingCompletionMap, RingHom.comp_apply,
    AbsoluteValue.Completion.toCompletion_coe]
  exact UniformSpace.Completion.extensionHom_coe
    (absoluteValueExtension_embeddingToAlgebraicClosureCompletionRingHom
      vK hvK w tau)
    (absoluteValueExtension_embeddingToAlgebraicClosureCompletion_isometry
      vK hvK w tau htau).continuous x

/-- The extended completion map is still an isometry. -/
theorem absoluteValueExtension_embeddingCompletionMap_isometry
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK)
    (htau : w.1 = absoluteValueExtension_pullback vK hvK tau) :
    Isometry (absoluteValueExtension_embeddingCompletionMap vK hvK w tau htau) :=
  (absoluteValueExtension_embeddingToAlgebraicClosureCompletion_isometry
    vK hvK w tau htau).completion_extension.comp
      (AbsoluteValue.Completion.isometry_toCompletion w.1)

/-- The map `K_v → \widehat{\bar K_v}` through the dense algebraic closure
is an isometry. -/
theorem absoluteValueExtension_completionToAlgebraicClosureCompletion_isometry
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial) :
    Isometry ((absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK).comp
      (algebraMap vK.Completion
        (absoluteValueExtension_algebraicCompletionClosure vK))) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  change ‖absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK
    (algebraMap vK.Completion
      (absoluteValueExtension_algebraicCompletionClosure vK) x)‖ = ‖x‖
  rw [absoluteValueExtension_algebraicClosureToCompletionRingHom_apply,
    AbsoluteValue.Completion.norm_coe]
  change absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK
    (algebraMap vK.Completion
      (absoluteValueExtension_algebraicCompletionClosure vK) x) = ‖x‖
  rw [absoluteValueExtension_algebraicClosureAbsoluteValue_algebraMap]
  rfl

/-- On `K_v`, the completion extension of `tau` agrees with the canonical
map through `\bar K_v`.  Equality on the dense copy of `K` is extended by
continuity. -/
theorem absoluteValueExtension_embeddingCompletionMap_completionMap
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK)
    (htau : w.1 = absoluteValueExtension_pullback vK hvK tau)
    (x : vK.Completion) :
    absoluteValueExtension_embeddingCompletionMap vK hvK w tau htau
        (AbsoluteValue.completionMap vK w.1 w.2 x) =
      absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK
        (algebraMap vK.Completion
          (absoluteValueExtension_algebraicCompletionClosure vK) x) := by
  let f := (absoluteValueExtension_embeddingCompletionMap vK hvK w tau htau).comp
    (AbsoluteValue.completionMap vK w.1 w.2)
  let g := (absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK).comp
    (algebraMap vK.Completion
      (absoluteValueExtension_algebraicCompletionClosure vK))
  change f x = g x
  refine AbsoluteValue.Completion.induction_on x ?_ ?_
  · exact isClosed_eq
      ((absoluteValueExtension_embeddingCompletionMap_isometry
          vK hvK w tau htau).continuous.comp
        (AbsoluteValue.completionMap_isometry vK w.1 w.2).continuous)
      (absoluteValueExtension_completionToAlgebraicClosureCompletion_isometry
        vK hvK).continuous
  · intro a
    have ha : (a : vK.Completion) = algebraMap K vK.Completion (WithAbs.equiv vK a) := by
      rw [← AbsoluteValue.toCompletion_eq_algebraMap vK,
        AbsoluteValue.toCompletion_apply, RingEquiv.symm_apply_apply]
    rw [ha]
    dsimp [f, g]
    change absoluteValueExtension_embeddingCompletionMap vK hvK w tau htau
        (AbsoluteValue.completionMap vK w.1 w.2
          (algebraMap K vK.Completion (WithAbs.equiv vK a))) =
      absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK
        (algebraMap vK.Completion
          (absoluteValueExtension_algebraicCompletionClosure vK)
          (algebraMap K vK.Completion (WithAbs.equiv vK a)))
    rw [AbsoluteValue.completionMap_coe, AbsoluteValue.toCompletion_apply,
      absoluteValueExtension_embeddingCompletionMap_coe]
    change absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK
        (tau (algebraMap K L (WithAbs.equiv vK a))) =
      absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK
        (algebraMap vK.Completion
          (absoluteValueExtension_algebraicCompletionClosure vK)
            (algebraMap K vK.Completion (WithAbs.equiv vK a)))
    congr 1
    rw [tau.commutes,
      IsScalarTower.algebraMap_apply K vK.Completion
        (absoluteValueExtension_algebraicCompletionClosure vK)]

/-- The completion extension of `tau`, bundled over `K_v`. -/
noncomputable def absoluteValueExtension_embeddingCompletionAlgHom
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK)
    (htau : w.1 = absoluteValueExtension_pullback vK hvK tau) :
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    letI := absoluteValueExtension_algebraicClosureCompletionAlgebra vK hvK
    w.1.Completion →ₐ[vK.Completion]
      (absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK).Completion := by
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  letI := absoluteValueExtension_algebraicClosureCompletionAlgebra vK hvK
  exact
    { __ := absoluteValueExtension_embeddingCompletionMap vK hvK w tau htau
      commutes' x :=
        absoluteValueExtension_embeddingCompletionMap_completionMap
          vK hvK w tau htau x }

/-- The image of the localization under the completed embedding lies in the
dense algebraic closure inside its completion. -/
theorem absoluteValueExtension_embeddingCompletionAlgHom_mem_range
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK)
    (htau : w.1 = absoluteValueExtension_pullback vK hvK tau)
    (z : AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    letI := absoluteValueExtension_algebraicClosureCompletionAlgebra vK hvK
    absoluteValueExtension_embeddingCompletionAlgHom vK hvK w tau htau (z : w.1.Completion)
      ∈ (absoluteValueExtension_algebraicClosureToCompletionAlgHom vK hvK).range := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let := absoluteValueExtension_algebraicClosureCompletionAlgebra vK hvK
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let F := absoluteValueExtension_embeddingCompletionAlgHom vK hvK w tau htau
  let j := absoluteValueExtension_algebraicClosureToCompletionAlgHom vK hvK
  change F (z : w.1.Completion) ∈ j.range
  refine IntermediateField.adjoin_induction
    (F := vK.Completion) (s := Set.range (AbsoluteValue.toCompletion w.1))
    (motive := fun x _ => F x ∈ j.range) ?_ ?_ ?_ ?_ ?_ z.property
  · intro x hx
    rcases hx with ⟨y, rfl⟩
    refine ⟨tau y, ?_⟩
    symm
    change absoluteValueExtension_embeddingCompletionMap vK hvK w tau htau
      (AbsoluteValue.toCompletion w.1 y) =
        absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK (tau y)
    rw [AbsoluteValue.toCompletion_apply, absoluteValueExtension_embeddingCompletionMap_coe]
    rfl
  · intro x
    refine ⟨algebraMap vK.Completion
      (absoluteValueExtension_algebraicCompletionClosure vK) x, ?_⟩
    exact (absoluteValueExtension_embeddingCompletionMap_completionMap
      vK hvK w tau htau x).symm
  · intro x y _ _ hx hy
    simpa only [map_add] using j.range.add_mem hx hy
  · intro x _ hx
    rcases hx with ⟨a, ha⟩
    refine ⟨a⁻¹, ?_⟩
    simpa only [map_inv₀] using congrArg Inv.inv ha
  · intro x y _ _ hx hy
    simpa only [map_mul] using j.range.mul_mem hx hy

/-- A valuation-preserving embedding `tau : L → \bar K_v` extends to a
`K_v`-embedding of the common localization.  The construction first extends
to metric completions and then factors through the actual dense copy of
`\bar K_v`; no completeness of the algebraic closure is assumed. -/
noncomputable def absoluteValueExtension_localizationEmbeddingOfPullback
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK)
    (htau : w.1 = absoluteValueExtension_pullback vK hvK tau) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalization vK w.1 w.2 →ₐ[vK.Completion]
      absoluteValueExtension_algebraicCompletionClosure vK := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  letI := absoluteValueExtension_algebraicClosureCompletionAlgebra vK hvK
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let F := absoluteValueExtension_embeddingCompletionAlgHom vK hvK w tau htau
  let j := absoluteValueExtension_algebraicClosureToCompletionAlgHom vK hvK
  let f : E →ₐ[vK.Completion] j.range :=
    (F.comp E.val).codRestrict j.range
      (absoluteValueExtension_embeddingCompletionAlgHom_mem_range
        vK hvK w tau htau)
  exact (AlgEquiv.ofInjectiveField j).symm.toAlgHom.comp f

/-- The extended localization embedding restricts to the original `tau` on
the dense copy of `L`. -/
theorem absoluteValueExtension_localizationEmbeddingOfPullback_toLocalization
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK)
    (htau : w.1 = absoluteValueExtension_pullback vK hvK tau)
    (x : L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    absoluteValueExtension_localizationEmbeddingOfPullback vK hvK w tau htau
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) = tau x := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let := absoluteValueExtension_algebraicClosureCompletionAlgebra vK hvK
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let F := absoluteValueExtension_embeddingCompletionAlgHom vK hvK w tau htau
  let j := absoluteValueExtension_algebraicClosureToCompletionAlgHom vK hvK
  apply j.injective
  change j ((AlgEquiv.ofInjectiveField j).symm
      ⟨F (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x),
        absoluteValueExtension_embeddingCompletionAlgHom_mem_range
          vK hvK w tau htau _⟩) = j (tau x)
  rw [show j ((AlgEquiv.ofInjectiveField j).symm
      ⟨F (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x),
        absoluteValueExtension_embeddingCompletionAlgHom_mem_range
          vK hvK w tau htau _⟩) =
      F (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x) by
        exact congrArg Subtype.val
          ((AlgEquiv.ofInjectiveField j).apply_symm_apply _)]
  change absoluteValueExtension_embeddingCompletionMap vK hvK w tau htau
      (AbsoluteValue.toCompletion w.1 x) =
    absoluteValueExtension_algebraicClosureToCompletionRingHom vK hvK (tau x)
  rw [AbsoluteValue.toCompletion_apply, absoluteValueExtension_embeddingCompletionMap_coe]
  rfl

/-- Two embeddings of an algebraic extension into an algebraic closure are
conjugate by an automorphism of that algebraic closure.  The algebra structure
on the closure over `E` is induced by the first embedding. -/
theorem absoluteValueExtension_algHom_conjugate_in_algClosure
    {F E A : Type*} [Field F] [Field E] [Field A]
    [Algebra F E] [Algebra F A] [Algebra.IsAlgebraic F E]
    [IsAlgClosure F A]
    (phi phi' : E →ₐ[F] A) :
    ∃ sigma : A ≃ₐ[F] A, ∀ x : E, sigma (phi x) = phi' x := by
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  let : Algebra E A := phi.toRingHom.toAlgebra
  let : IsScalarTower F E A :=
    IsScalarTower.of_algebraMap_eq' phi.comp_algebraMap.symm
  let : Algebra.IsAlgebraic E A :=
    Algebra.IsAlgebraic.tower_top (K := F) E
  obtain ⟨psi, hpsi⟩ :=
    IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := F) (L := E) (M := A) (E := A) phi'
  let sigma : A ≃ₐ[F] A := AlgEquiv.ofBijective psi
    (Algebra.IsAlgebraic.algHom_bijective psi)
  refine ⟨sigma, fun x => ?_⟩
  have hx := DFunLike.congr_fun hpsi x
  change psi (phi x) = phi' x
  change psi (algebraMap E A x) = phi' x at hx
  rw [RingHom.algebraMap_toAlgebra] at hx
  have hphi : phi.toRingHom x = phi x :=
    congrFun (AlgHom.coe_toRingHom phi) x
  rw [hphi] at hx
  exact hx

/-- The difficult direction of clause (ii) of the valuation-extension theorem: equality of pullback absolute
values forces conjugacy over `K_v`. -/
theorem absoluteValueExtension_conjugate_of_pullback_eq
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    {tau tau' : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK}
    (h : absoluteValueExtension_pullback vK hvK tau =
      absoluteValueExtension_pullback vK hvK tau') :
    AbsoluteValueExtensionConjugateOverCompletion vK tau tau' := by
  let w : AbsoluteValueExtension vK L :=
    ⟨absoluteValueExtension_pullback vK hvK tau,
      absoluteValueExtension_pullback_extends vK hvK tau⟩
  have htau : w.1 = absoluteValueExtension_pullback vK hvK tau := rfl
  have htau' : w.1 = absoluteValueExtension_pullback vK hvK tau' := h
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let phi := absoluteValueExtension_localizationEmbeddingOfPullback
    vK hvK w tau htau
  let phi' := absoluteValueExtension_localizationEmbeddingOfPullback
    vK hvK w tau' htau'
  let : Algebra.IsAlgebraic vK.Completion
      (AbsoluteValue.algebraicLocalization vK w.1 w.2) :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.1 w.2
  obtain ⟨sigma, hsigma⟩ :=
    absoluteValueExtension_algHom_conjugate_in_algClosure phi phi'
  refine ⟨sigma, fun x => ?_⟩
  rw [← absoluteValueExtension_localizationEmbeddingOfPullback_toLocalization
      vK hvK w tau htau x,
    ← absoluteValueExtension_localizationEmbeddingOfPullback_toLocalization
      vK hvK w tau' htau' x]
  exact (hsigma (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x)).symm

/-- Clause (ii) of the valuation-extension theorem: two embeddings induce the same extension exactly when
they are conjugate by an automorphism over the completion `K_v`. -/
theorem absoluteValueExtension_pullback_eq_iff_conjugate
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (tau tau' : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK) :
    absoluteValueExtension_pullback vK hvK tau =
        absoluteValueExtension_pullback vK hvK tau' ↔
      AbsoluteValueExtensionConjugateOverCompletion vK tau tau' := by
  constructor
  · exact absoluteValueExtension_conjugate_of_pullback_eq vK hvK
  · exact absoluteValueExtension_pullback_eq_of_conjugate vK hvK

/-- The valuation-extension theorem, with its two clauses packaged together.
The only global side condition is that the base absolute value is
nontrivial. -/
theorem absoluteValueExtension_extension_theorem
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial) :
    (∀ w : AbsoluteValueExtension vK L,
      ∃ tau : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK,
        w.1 = absoluteValueExtension_pullback vK hvK tau) ∧
    (∀ tau tau' : L →ₐ[K] absoluteValueExtension_algebraicCompletionClosure vK,
      absoluteValueExtension_pullback vK hvK tau =
          absoluteValueExtension_pullback vK hvK tau' ↔
        AbsoluteValueExtensionConjugateOverCompletion vK tau tau') := by
  exact ⟨absoluteValueExtension_extension_exists_embedding vK hvK,
    absoluteValueExtension_pullback_eq_iff_conjugate vK hvK⟩

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.AbsoluteValueConjugacy
section



























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
























set_option autoImplicit false

/-!
# Valuation conjugacy

For a possibly infinite Galois extension `L/K`, the Galois group acts
transitively on the extensions to `L` of a nontrivial absolute value of `K`.
-/

noncomputable section

universe u v

namespace AlgebraicNumberTheory
namespace Valuations

/-- Pull an absolute value back by a field automorphism.  This is the canonical
right action `w ↦ w ∘ σ`. -/
def absoluteValueConjugate
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) : AbsoluteValue L ℝ :=
  w.comp (f := σ.toRingEquiv.toRingHom) σ.injective

@[simp] theorem absoluteValueConjugate_apply
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (w : AbsoluteValue L ℝ) (σ : L ≃ₐ[K] L) (x : L) :
    absoluteValueConjugate w σ x = w (σ x) :=
  rfl

/-- Conjugating an extension by a ground-field automorphism gives another
exact extension of the same base absolute value. -/
theorem absoluteValueConjugate_extends
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) :
    AbsoluteValue.Extends vK (absoluteValueConjugate w.1 σ) := by
  intro x
  rw [absoluteValueConjugate_apply, σ.commutes, w.2 x]

/-- The conjugated extension as an element of the exact-extension type. -/
def absoluteValueExtensionConjugate
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L) : AbsoluteValueExtension vK L :=
  ⟨absoluteValueConjugate w.1 σ,
    absoluteValueConjugate_extends vK w σ⟩

/-- Equivalent exact extensions of a nontrivial base absolute value are equal.
Thus `AbsoluteValueExtension vK L` is a faithful normalized model for the
absolute-value classes lying over the class of `vK`. -/
theorem equivalent_exactExtensions_eq
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w w' : AbsoluteValueExtension vK L)
    (h : LubinTate.Valuations.EquivalentAbsoluteValues w.1 w'.1) :
    w = w' := by
  rcases (LubinTate.Valuations.equivalentAbsoluteValues_iff_exists_rpow_eq w.1 w'.1).mp h with
    ⟨s, hs, hpow⟩
  rcases hvK with ⟨a, ha, hva⟩
  have hbase : vK a ^ s = vK a := by
    have hpoint := congrFun hpow (algebraMap K L a)
    simpa [w.2 a, w'.2 a] using hpoint
  have hs_one : s = 1 :=
    (Real.rpow_right_inj (vK.pos ha) hva).mp (by simpa using hbase)
  apply Subtype.ext
  ext x
  have hpoint := congrFun hpow x
  simpa [hs_one] using hpoint

/-- Normality descent for the embeddings supplied by the valuation-extension theorem: two exact
extensions differ by an actual `K`-automorphism of `L`, not merely by an
automorphism of the ambient algebraic closure. -/
theorem absoluteValueConjugacy_exists_conjugatingAlgEquiv
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w w' : AbsoluteValueExtension vK L) :
    ∃ σ : L ≃ₐ[K] L, w'.1 = absoluteValueConjugate w.1 σ := by
  let A := absoluteValueExtension_algebraicCompletionClosure vK
  let τ : L →ₐ[K] A := absoluteValueExtension_embeddingOfExtension vK w
  let τ' : L →ₐ[K] A := absoluteValueExtension_embeddingOfExtension vK w'
  let : Algebra L A := τ.toRingHom.toAlgebra
  let : IsScalarTower K L A :=
    IsScalarTower.of_algebraMap_eq' τ.comp_algebraMap.symm
  let σ : L ≃ₐ[K] L := Normal.algHomEquivAut K A L τ'
  refine ⟨σ, ?_⟩
  rw [absoluteValueExtension_extension_eq_pullback_embeddingOfExtension vK hvK w',
    absoluteValueExtension_extension_eq_pullback_embeddingOfExtension vK hvK w]
  ext x
  change
    absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK (τ' x) =
      absoluteValueExtension_algebraicClosureAbsoluteValue vK hvK (τ (σ x))
  congr 1
  simpa [σ, τ, AlgHom.restrictNormal', RingHom.algebraMap_toAlgebra] using
    (τ'.restrictNormal_commutes L x).symm

/-- The valuation-conjugacy theorem: the Galois group acts transitively
on the exact extensions of a nontrivial valuation.  This statement covers
finite and infinite Galois extensions and both archimedean and
nonarchimedean absolute values. -/
theorem absoluteValueConjugacy
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w w' : AbsoluteValueExtension vK L) :
    ∃ σ : L ≃ₐ[K] L,
      w' = absoluteValueExtensionConjugate vK w σ := by
  rcases absoluteValueConjugacy_exists_conjugatingAlgEquiv vK hvK w w' with
    ⟨σ, hσ⟩
  exact ⟨σ, Subtype.ext hσ⟩

/-- Class-level form of the valuation-conjugacy theorem.  The exact-representative equality
above in particular gives equality of the corresponding absolute value
classes. -/
theorem absoluteValueConjugacy_valuationClass
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w w' : AbsoluteValueExtension vK L) :
    ∃ σ : L ≃ₐ[K] L,
      LubinTate.Valuations.EquivalentAbsoluteValues w'.1
        (absoluteValueExtensionConjugate vK w σ).1 := by
  rcases absoluteValueConjugacy vK hvK w w' with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  rw [← hσ]
  exact LubinTate.Valuations.equivalentAbsoluteValues_refl w'.1

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Completion.FiniteLocalization
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Finite localizations inside metric completions

For a finite extension `L / K`, the localization `L K_v` inside
the metric completion `L_w` is already all of `L_w`.  The proof uses no
separability: the image of `K_v ⊗_K L` is finite-dimensional and closed,
but contains the dense copy of `L`.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

universe u v

open scoped TensorProduct

/-- The nontriviality convention supplies the corresponding
nontrivially normed field structure on `K_v`. -/
@[reducible] noncomputable def absoluteValueExtension_completionNontriviallyNormedField
    {K : Type u} [Field K] (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial) :
    NontriviallyNormedField vK.Completion :=
  NontriviallyNormedField.ofNormNeOne (by
    rcases AbsoluteValue.completionAbsoluteValue_isNontrivial vK hvK with
      ⟨x, hx0, hx1⟩
    exact ⟨x, hx0, hx1⟩)

/-- The completion `L_w` is a normed algebra over `K_v`: its scalar map is
the isometric completion map supplied by the valuation-extension theorem. -/
@[reducible] noncomputable def absoluteValueExtension_completionNormedAlgebra
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L) :
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    NormedAlgebra vK.Completion w.1.Completion := by
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  refine
    { __ := AbsoluteValue.completionAlgebra vK w.1 w.2
      norm_smul_le := fun r x ↦ ?_ }
  rw [Algebra.smul_def, norm_mul,
    AbsoluteValue.completionAlgebra_algebraMap]
  rw [(AbsoluteValue.completionMap_isometry vK w.1 w.2).norm_map_of_map_zero
    (map_zero (AbsoluteValue.completionMap vK w.1 w.2))]

/-- Multiplication gives the canonical map `K_v ⊗_K L → L_w`. -/
noncomputable def absoluteValueExtension_localizationTensorHom
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L) :
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    vK.Completion ⊗[K] L →ₐ[vK.Completion] w.1.Completion := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  letI : IsScalarTower K vK.Completion w.1.Completion :=
    AbsoluteValue.completion_isScalarTower vK w.1 w.2
  exact Algebra.TensorProduct.lift
    (Algebra.ofId vK.Completion w.1.Completion)
    (AbsoluteValue.toCompletionAlgHom (K := K) w.1)
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem absoluteValueExtension_localizationTensorHom_tmul
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (w : AbsoluteValueExtension vK L)
    (b : vK.Completion) (a : L) :
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    absoluteValueExtension_localizationTensorHom vK w (b ⊗ₜ[K] a) =
      algebraMap vK.Completion w.1.Completion b *
        AbsoluteValue.toCompletionAlgHom (K := K) w.1 a := by
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  rfl

/-- For a finite extension, the canonical map `K_v ⊗_K L → L_w` is
surjective. -/
theorem absoluteValueExtension_localizationTensorHom_surjective
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    Function.Surjective (absoluteValueExtension_localizationTensorHom vK w) := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField vK hvK
  let : NormedAlgebra vK.Completion w.1.Completion :=
    absoluteValueExtension_completionNormedAlgebra vK w
  let : Module.Finite vK.Completion (vK.Completion ⊗[K] L) :=
    inferInstance
  let f := absoluteValueExtension_localizationTensorHom vK w
  let : Module.Finite vK.Completion f.toLinearMap.range :=
    Module.Finite.range f.toLinearMap
  have hrangeClosed : IsClosed (f.toLinearMap.range : Set w.1.Completion) :=
    Submodule.closed_of_finiteDimensional
      (𝕜 := vK.Completion) f.toLinearMap.range
  have hdense : DenseRange
      (AbsoluteValue.toCompletion w.1) :=
    AbsoluteValue.denseRange_toCompletion w.1
  have hrange : Set.range
      (AbsoluteValue.toCompletion w.1) ⊆
      (f.toLinearMap.range : Set w.1.Completion) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨1 ⊗ₜ[K] x, ?_⟩
    change f (1 ⊗ₜ[K] x) = _
    rw [absoluteValueExtension_localizationTensorHom_tmul]
    simp [AbsoluteValue.toCompletionAlgHom]
  change Function.Surjective f.toLinearMap
  rw [← f.toLinearMap.range_eq_top]
  apply top_unique
  intro x _
  have hx : x ∈ closure
      (Set.range (AbsoluteValue.toCompletion w.1)) := by
    rw [hdense.closure_range]
    trivial
  exact closure_minimal hrange hrangeClosed hx

/-- For a finite extension, the localization `L K_v` inside the
metric completion is the whole completion `L_w`. -/
theorem absoluteValueExtension_finiteLocalization_eq_top
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalization vK w.1 w.2 = ⊤ := by
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  apply top_unique
  intro y _
  obtain ⟨z, rfl⟩ :=
    absoluteValueExtension_localizationTensorHom_surjective vK hvK w y
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
      rw [absoluteValueExtension_localizationTensorHom_tmul]
      exact E.mul_mem (E.algebraMap_mem b)
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x).property
  | add x y hx hy =>
      simpa only [map_add] using E.add_mem (hx trivial) (hy trivial)

end Valuations
end AlgebraicNumberTheory

namespace AlgebraicNumberTheory
namespace Valuations

universe u v

open scoped TensorProduct

/-- The algebraic localization of an extension inside the completion selected
by an extended absolute value. -/
abbrev LocalizedCompletion
    {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK L) :=
  AbsoluteValue.algebraicLocalization vK w.1 w.2

variable {K : Type u} {L : Type v}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The algebraic localization of a finite extension is finite-dimensional
over the completed base field. -/
theorem localizedCompletionModuleFinite
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    Module.Finite vK.Completion
      (AbsoluteValue.algebraicLocalization vK w.1 w.2) := by
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let : Module.Finite vK.Completion
      (vK.Completion ⊗[K] L) :=
    inferInstance
  let f :=
    absoluteValueExtension_localizationTensorHom vK w
  let : Module.Finite vK.Completion
      w.1.Completion :=
    Module.Finite.of_surjective f.toLinearMap
      (absoluteValueExtension_localizationTensorHom_surjective
        vK hvK w)
  exact FiniteDimensional.of_injective
    (AbsoluteValue.algebraicLocalization vK w.1 w.2).val.toLinearMap
    (AbsoluteValue.algebraicLocalization vK w.1 w.2).val.injective

/-- In finite degree the algebraic localization is canonically the whole
metric completion. -/
noncomputable def localizedCompletionEquivCompletion
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    AbsoluteValue.algebraicLocalization vK w.1 w.2 ≃ₐ[vK.Completion]
      w.1.Completion := by
  letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI := AbsoluteValue.completionAlgebra vK w.1 w.2
  exact
    (IntermediateField.equivOfEq
      (absoluteValueExtension_finiteLocalization_eq_top vK hvK w)).trans
      IntermediateField.topEquiv

@[simp]
theorem localizedCompletionEquivCompletion_coe
    (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    (x : AbsoluteValue.algebraicLocalization vK w.1 w.2) :
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    localizedCompletionEquivCompletion vK hvK w x =
      (x : w.1.Completion) :=
  rfl

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Completion.CanonicalTensorMap
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The canonical tensor map to all completions

For every exact extension `w | v`, multiplication in `L_w` gives the map
`K_v ⊗_K L → L_w`.  Taking all components produces the canonical map
which occurs in the tensor-product decomposition over a completion.  This construction is
independent of the factorisation argument later used to prove bijectivity.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

universe u v

open scoped TensorProduct

/-- The product of the component maps `K_v ⊗_K L → L_w`. -/
noncomputable def completionTensorMap_leftCanonicalHom
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) :
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    vK.Completion ⊗[K] L →ₐ[vK.Completion]
      ∀ w : AbsoluteValueExtension vK L, w.1.Completion := by
  letI : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  exact AlgHom.pi fun w ↦
    absoluteValueExtension_localizationTensorHom vK w

@[simp]
theorem completionTensorMap_leftCanonicalHom_tmul_apply
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (b : vK.Completion) (a : L)
    (w : AbsoluteValueExtension vK L) :
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    completionTensorMap_leftCanonicalHom vK (b ⊗ₜ[K] a) w =
      algebraMap vK.Completion w.1.Completion b *
        AbsoluteValue.toCompletionAlgHom (K := K) w.1 a := by
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  exact absoluteValueExtension_localizationTensorHom_tmul vK w b a

/-- The canonical `K_v`-algebra map in the chosen tensor-factor order
`L ⊗_K K_v`. -/
noncomputable def completionTensorMap_canonicalHom
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) :
    letI := Algebra.TensorProduct.rightAlgebra
      (R := K) (A := L) (B := vK.Completion)
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    L ⊗[K] vK.Completion →ₐ[vK.Completion]
      ∀ w : AbsoluteValueExtension vK L, w.1.Completion := by
  letI := Algebra.TensorProduct.rightAlgebra
    (R := K) (A := L) (B := vK.Completion)
  letI : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  let e := Algebra.TensorProduct.comm K L vK.Completion
  let h : vK.Completion ⊗[K] L →ₐ[vK.Completion]
      ∀ w : AbsoluteValueExtension vK L, w.1.Completion :=
    completionTensorMap_leftCanonicalHom vK
  exact
    { toRingHom := h.toRingHom.comp e.toRingEquiv.toRingHom
      commutes' := fun b ↦ by
        change h (e (algebraMap vK.Completion
          (L ⊗[K] vK.Completion) b)) = _
        rw [Algebra.TensorProduct.right_algebraMap_apply,
          Algebra.TensorProduct.comm_tmul]
        exact h.commutes b }

@[simp]
theorem completionTensorMap_canonicalHom_tmul_apply
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (vK : AbsoluteValue K ℝ) (a : L) (b : vK.Completion)
    (w : AbsoluteValueExtension vK L) :
    letI := Algebra.TensorProduct.rightAlgebra
      (R := K) (A := L) (B := vK.Completion)
    letI : ∀ w : AbsoluteValueExtension vK L,
        Algebra vK.Completion w.1.Completion :=
      fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
    completionTensorMap_canonicalHom vK (a ⊗ₜ[K] b) w =
      AbsoluteValue.toCompletionAlgHom (K := K) w.1 a *
        algebraMap vK.Completion w.1.Completion b := by
  let := Algebra.TensorProduct.rightAlgebra
    (R := K) (A := L) (B := vK.Completion)
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w ↦ AbsoluteValue.completionAlgebra vK w.1 w.2
  simp only [completionTensorMap_canonicalHom]
  change completionTensorMap_leftCanonicalHom (L := L) vK
      (Algebra.TensorProduct.comm K L vK.Completion (a ⊗ₜ[K] b)) w = _
  rw [Algebra.TensorProduct.comm_tmul,
    completionTensorMap_leftCanonicalHom_tmul_apply, mul_comm]

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Completion.Padic
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The `p`-adic completion used in the global cyclotomic argument

the completion construction constructs localizations using the absolute-value completion
`v.Completion`, whereas the local Kronecker--Weber local cyclotomic theorem is stated
over mathlib's concrete field `ℚ_[p]`.  For the rational `p`-adic absolute
value these are canonically isomorphic.  This file packages that comparison
without adding any hypothesis to the global theorem.
-/

noncomputable section

namespace AlgebraicNumberTheory.Valuations


variable (p : ℕ) [Fact p.Prime]

/-- The rational `p`-adic absolute value is nontrivial. -/
theorem padicAbsoluteValue_isNontrivial :
    (Rat.AbsoluteValue.padic p).IsNontrivial := by
  refine ⟨(p : ℚ), by exact_mod_cast (Fact.out : p.Prime).ne_zero, ?_⟩
  apply ne_of_lt
  change ((padicNorm p p : ℚ) : ℝ) < 1
  exact_mod_cast (padicNorm.padicNorm_p_lt_one_of_prime (p := p))

/-- The dense isometric embedding of rational numbers, equipped with their
`p`-adic absolute value, into the concrete field `ℚ_[p]`. -/
noncomputable def padicAbsoluteValueBaseMap :
    WithAbs (Rat.AbsoluteValue.padic p) →+* ℚ_[p] :=
  (Rat.castHom ℚ_[p]).comp
    (WithAbs.equiv (Rat.AbsoluteValue.padic p)).toRingHom

/-- The dense rational embedding preserves the `p`-adic norm. -/
theorem padicAbsoluteValueBaseMap_norm
    (x : WithAbs (Rat.AbsoluteValue.padic p)) :
    ‖padicAbsoluteValueBaseMap p x‖ = ‖x‖ := by
  change ‖((WithAbs.equiv (Rat.AbsoluteValue.padic p) x : ℚ) : ℚ_[p])‖ =
    Rat.AbsoluteValue.padic p (WithAbs.equiv (Rat.AbsoluteValue.padic p) x)
  rw [Padic.eq_padicNorm]
  rfl

/-- The preceding rational embedding is an isometry. -/
theorem padicAbsoluteValueBaseMap_isometry :
    Isometry (padicAbsoluteValueBaseMap p) :=
  AddMonoidHomClass.isometry_of_norm _
    (padicAbsoluteValueBaseMap_norm p)

/-- The canonical ring homomorphism from the absolute-value completion of
`ℚ` at `p` to the concrete `p`-adic field. -/
noncomputable def padicAbsoluteValueCompletionRingHom :
    (Rat.AbsoluteValue.padic p).Completion →+* ℚ_[p] :=
  (UniformSpace.Completion.extensionHom
    (padicAbsoluteValueBaseMap p)
    (padicAbsoluteValueBaseMap_isometry p).continuous).comp AbsoluteValue.Completion.toCompletion

/-- On the dense rational subring, the completed map agrees with the original
`p`-adic embedding. -/
@[simp]
theorem padicAbsoluteValueCompletionRingHom_coe
    (x : WithAbs (Rat.AbsoluteValue.padic p)) :
    padicAbsoluteValueCompletionRingHom p
        (x : (Rat.AbsoluteValue.padic p).Completion) =
      padicAbsoluteValueBaseMap p x := by
  rw [padicAbsoluteValueCompletionRingHom, RingHom.comp_apply,
    AbsoluteValue.Completion.toCompletion_coe]
  exact UniformSpace.Completion.extensionHom_coe
    (padicAbsoluteValueBaseMap p)
    (padicAbsoluteValueBaseMap_isometry p).continuous x

/-- The completed map remains an isometry. -/
theorem padicAbsoluteValueCompletionRingHom_isometry :
    Isometry (padicAbsoluteValueCompletionRingHom p) :=
  (padicAbsoluteValueBaseMap_isometry p).completion_extension.comp
    (AbsoluteValue.Completion.isometry_toCompletion (Rat.AbsoluteValue.padic p))

/-- The completed map is surjective because its closed range contains the
dense copy of `ℚ` in `ℚ_[p]`. -/
theorem padicAbsoluteValueCompletionRingHom_surjective :
    Function.Surjective (padicAbsoluteValueCompletionRingHom p) := by
  let f := padicAbsoluteValueCompletionRingHom p
  have hrangeClosed : IsClosed (Set.range f) :=
    (padicAbsoluteValueCompletionRingHom_isometry p).isClosedEmbedding.isClosed_range
  have hdense : DenseRange ((↑) : ℚ → ℚ_[p]) :=
    Padic.denseRange_ratCast p
  have hrange : Set.range ((↑) : ℚ → ℚ_[p]) ⊆ Set.range f := by
    rintro _ ⟨q, rfl⟩
    let q' : WithAbs (Rat.AbsoluteValue.padic p) :=
      (WithAbs.equiv (Rat.AbsoluteValue.padic p)).symm q
    refine ⟨(q' : (Rat.AbsoluteValue.padic p).Completion), ?_⟩
    change padicAbsoluteValueCompletionRingHom p
        (q' : (Rat.AbsoluteValue.padic p).Completion) = (q : ℚ_[p])
    rw [padicAbsoluteValueCompletionRingHom_coe]
    rfl
  intro x
  have hx : x ∈ closure (Set.range ((↑) : ℚ → ℚ_[p])) := by
    rw [hdense.closure_range]
    trivial
  exact closure_minimal hrange hrangeClosed hx

/-- The absolute-value completion of `ℚ` at `p` is the concrete `p`-adic
field. -/
noncomputable def padicAbsoluteValueCompletionRingEquiv :
    (Rat.AbsoluteValue.padic p).Completion ≃+* ℚ_[p] :=
  RingEquiv.ofBijective (padicAbsoluteValueCompletionRingHom p)
    ⟨(padicAbsoluteValueCompletionRingHom_isometry p).injective,
      padicAbsoluteValueCompletionRingHom_surjective p⟩

/-- The rational algebra structure induced by the canonical map into the completion. -/
noncomputable instance padicAbsoluteValueCompletionAlgebra :
    Algebra ℚ (Rat.AbsoluteValue.padic p).Completion :=
  (AbsoluteValue.toCompletion (Rat.AbsoluteValue.padic p)).toAlgebra

/-- The same comparison as a `ℚ`-algebra equivalence, in the form needed
to transport the global cyclotomic local extension to the local cyclotomic theorem. -/
noncomputable def padicAbsoluteValueCompletionAlgEquiv :
    (Rat.AbsoluteValue.padic p).Completion ≃ₐ[ℚ] ℚ_[p] where
  __ := padicAbsoluteValueCompletionRingEquiv p
  commutes' q := by
    change padicAbsoluteValueCompletionRingHom p
      (AbsoluteValue.toCompletion (Rat.AbsoluteValue.padic p) q) = (q : ℚ_[p])
    rw [AbsoluteValue.toCompletion_apply, padicAbsoluteValueCompletionRingHom_coe]
    rfl

/-- On the dense rational subring, the completion algebra equivalence agrees
with the original `p`-adic embedding. -/
@[simp]
theorem padicAbsoluteValueCompletionAlgEquiv_coe
    (x : WithAbs (Rat.AbsoluteValue.padic p)) :
    padicAbsoluteValueCompletionAlgEquiv p
        (x : (Rat.AbsoluteValue.padic p).Completion) =
      padicAbsoluteValueBaseMap p x :=
  padicAbsoluteValueCompletionRingHom_coe p x

end AlgebraicNumberTheory.Valuations

end

end

-- Begin source: ValuedFieldTheory.Valuation.Completion.PolynomialFactors
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Irreducible factors as conjugacy classes of roots

This file records the algebraic source lemma underlying
the extension-factor correspondence.  Multiplicities are deliberately discarded: extensions of a
valuation correspond to the *distinct* irreducible factors over the
completion.
-/

noncomputable section

open Polynomial
open UniqueFactorizationMonoid

namespace ValuationTheory
namespace Completion

universe u v

/-- The canonical monic normalization of polynomial factors over a field.
The normalization instances for an arbitrary field require a decidable
equality; this definition installs the classical one internally instead of
exposing it as an assumption of the extension-factor correspondence. -/
noncomputable def polynomialNormalizedFactors
    {F : Type u} [Field F] (p : F[X]) : Multiset F[X] := by
  letI : DecidableEq F := Classical.decEq F
  letI : NormalizationMonoid F := inferInstance
  letI : NormalizationMonoid F[X] := Polynomial.instNormalizationMonoid
  exact normalizedFactors p

/-- The finite set underlying `polynomialNormalizedFactors`, with repeated
factors removed. -/
noncomputable def polynomialDistinctNormalizedFactors
    {F : Type u} [Field F] (p : F[X]) : Finset F[X] := by
  classical
  exact (polynomialNormalizedFactors p).toFinset

/-- Associated polynomials have the same multiset of normalized irreducible factors. -/
theorem polynomialNormalizedFactors_eq_of_associated
    {F : Type u} [Field F] {p q : F[X]} (h : Associated p q) :
    polynomialNormalizedFactors p = polynomialNormalizedFactors q := by
  classical
  dsimp [polynomialNormalizedFactors]
  exact h.normalizedFactors_eq

/-- Associated polynomials have the same set of distinct normalized factors. -/
theorem polynomialDistinctNormalizedFactors_eq_of_associated
    {F : Type u} [Field F] {p q : F[X]} (h : Associated p q) :
    polynomialDistinctNormalizedFactors p =
      polynomialDistinctNormalizedFactors q := by
  classical
  dsimp [polynomialDistinctNormalizedFactors]
  rw [polynomialNormalizedFactors_eq_of_associated h]

/-- The distinct normalized irreducible factors of a nonzero polynomial.
Using `toFinset` removes the multiplicities retained by `normalizedFactors`.
-/
abbrev DistinctNormalizedFactors
    {F : Type u} [Field F] (p : F[X]) :=
  {g : F[X] // g ∈ polynomialDistinctNormalizedFactors p}

/-- The roots in `E` of a polynomial over the base field `F`. -/
abbrev PolynomialRootsIn
    {F : Type u} [Field F] (E : Type v) [Field E] [Algebra F E]
    (p : F[X]) :=
  {x : E // x ∈ p.rootSet E}

/-- Send a root to its monic minimal polynomial over the base field. -/
def rootMinpoly
    {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    (p : F[X]) : PolynomialRootsIn E p → F[X] :=
  fun x => minpoly F (x : E)

/-- Equality of the minimal polynomials of two roots.  Over a normal closure,
this is equivalently conjugacy under the absolute Galois group. -/
abbrev rootMinpolySetoid
    {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    (p : F[X]) : Setoid (PolynomialRootsIn E p) :=
  Setoid.ker (rootMinpoly p)

/-- The minimal polynomial of a root occurs among the normalized factors of the polynomial. -/
theorem rootMinpoly_mem_normalizedFactors
    {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] {p : F[X]} (hp : p ≠ 0)
    (x : PolynomialRootsIn E p) :
    rootMinpoly p x ∈ polynomialDistinctNormalizedFactors p := by
  classical
  dsimp [polynomialDistinctNormalizedFactors, polynomialNormalizedFactors]
  rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hp]
  have hxint : IsIntegral F (x : E) :=
    (Algebra.IsAlgebraic.isAlgebraic (x : E)).isIntegral
  refine ⟨minpoly.irreducible hxint, minpoly.monic hxint, ?_⟩
  exact minpoly.dvd F (x : E) (Polynomial.mem_rootSet.mp x.2).2

/-- Minimal polynomials of roots exhaust the distinct normalized factors. -/
theorem range_rootMinpoly_eq_distinctNormalizedFactors
    {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] [IsAlgClosed E]
    {p : F[X]} (hp : p ≠ 0) :
    Set.range (rootMinpoly p : PolynomialRootsIn E p → F[X]) =
      {g : F[X] | g ∈ polynomialDistinctNormalizedFactors p} := by
  classical
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact rootMinpoly_mem_normalizedFactors hp x
  · intro hg
    have hg' : g ∈ normalizedFactors p := by
      simpa only [polynomialDistinctNormalizedFactors,
        polynomialNormalizedFactors, Multiset.mem_toFinset, Set.mem_ofPred_eq] using hg
    obtain ⟨hgirred, hgmonic, hgdvd⟩ :=
      (Polynomial.mem_normalizedFactors_iff hp).mp hg'
    have hgdegree : g.degree ≠ 0 :=
      (degree_pos_of_irreducible hgirred).ne'
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero E g hgdegree
    have hxp : Polynomial.aeval x p = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hgdvd hx
    have hxroot : x ∈ p.rootSet E := by
      rw [Polynomial.mem_rootSet]
      exact ⟨hp, hxp⟩
    refine ⟨⟨x, hxroot⟩, ?_⟩
    exact (minpoly.eq_of_irreducible_of_monic hgirred hx hgmonic).symm

/-- Conjugacy classes of roots of `p` are in canonical bijection with the
distinct normalized irreducible factors of `p`. -/
noncomputable def rootClassesEquivDistinctNormalizedFactors
    {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] [IsAlgClosed E]
    {p : F[X]} (hp : p ≠ 0) :
    Quotient (rootMinpolySetoid (E := E) p) ≃
      DistinctNormalizedFactors p :=
  (Setoid.quotientKerEquivRange (rootMinpoly p)).trans
    (Set.equivOfEq (range_rootMinpoly_eq_distinctNormalizedFactors hp))

/-- Two roots are equivalent precisely when they are conjugate roots. -/
theorem rootMinpolySetoid_rel_iff_isConjRoot
    {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    {p : F[X]} (x y : PolynomialRootsIn E p) :
    (rootMinpolySetoid p).r x y ↔ IsConjRoot F (x : E) (y : E) :=
  Iff.rfl

/-- Minimal-polynomial equivalence of roots agrees with the Galois orbit relation. -/
theorem rootMinpolySetoid_rel_iff_orbitRel
    {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    [Normal F E] {p : F[X]} (x y : PolynomialRootsIn E p) :
    (rootMinpolySetoid p).r x y ↔
      MulAction.orbitRel Gal(E / F) E (x : E) (y : E) := by
  exact isConjRoot_iff_orbitRel

/-- For a simple finite extension `L = K(α)`, `K`-embeddings into an
extension of `K'` are the roots, in that extension, of the minimal polynomial
of `α` after base change from `K` to `K'`. -/
noncomputable def simpleEmbeddingsEquivMappedMinpolyRoots
    {K : Type u} {L : Type v} {K' E : Type*}
    [Field K] [Field L] [Field K'] [Field E]
    [Algebra K L] [Algebra K K'] [Algebra K E] [Algebra K' E]
    [IsScalarTower K K' E]
    (α : L) (hα : IsIntegral K α)
    (hgen : Algebra.adjoin K ({α} : Set L) = ⊤) :
    (L →ₐ[K] E) ≃
      PolynomialRootsIn E
        ((minpoly K α).map (algebraMap K K')) := by
  let pb : PowerBasis K L := PowerBasis.ofAdjoinEqTop hα hgen
  let p : K'[X] := (minpoly K α).map (algebraMap K K')
  have hpbgen : pb.gen = α := by simp [pb]
  have hp : p ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K K').injective).2
      (minpoly.ne_zero hα)
  have hroot (τ : L →ₐ[K] E) : τ α ∈ p.rootSet E := by
    rw [Polynomial.mem_rootSet]
    refine ⟨hp, ?_⟩
    change Polynomial.aeval (τ α)
      ((minpoly K α).map (algebraMap K K')) = 0
    rw [aeval_map_algebraMap]
    rw [aeval_algHom_apply τ α (minpoly K α), minpoly.aeval, map_zero]
  have hbaseRoot (x : PolynomialRootsIn E p) :
      Polynomial.aeval (x : E) (minpoly K pb.gen) = 0 := by
    rw [hpbgen]
    exact (Polynomial.aeval_map_algebraMap K' (x : E) (minpoly K α)).symm.trans
      (Polynomial.mem_rootSet.mp x.2).2
  let toRoot : (L →ₐ[K] E) → PolynomialRootsIn E p :=
    fun τ => ⟨τ α, hroot τ⟩
  let fromRoot : PolynomialRootsIn E p → (L →ₐ[K] E) :=
    fun x => pb.lift (x : E) (hbaseRoot x)
  refine
    { toFun := toRoot
      invFun := fromRoot
      left_inv := ?_
      right_inv := ?_ }
  · intro τ
    apply pb.algHom_ext
    change pb.lift (τ α) _ pb.gen = τ pb.gen
    rw [pb.lift_gen, hpbgen]
  · intro x
    apply Subtype.ext
    change pb.lift (x : E) _ α = x
    calc
      pb.lift (x : E) _ α = pb.lift (x : E) _ pb.gen :=
        congrArg (pb.lift (x : E) (hbaseRoot x)) hpbgen.symm
      _ = x := pb.lift_gen (x : E) (hbaseRoot x)

end Completion
end ValuationTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Completion.SeparablePolynomialFactors
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Distinct factors of a separable polynomial

A separable monic polynomial is the product of its distinct normalized
irreducible factors, and those factors are pairwise coprime.  These are the
factorization facts used in the Chinese-remainder proof of tensor-product decomposition.
-/

noncomputable section

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace ValuationTheory
namespace Completion

universe u

/-- A monic separable polynomial is the product of its distinct normalized
irreducible factors. -/
theorem separable_monic_eq_prod_distinctNormalizedFactors
    {F : Type u} [Field F] (p : F[X])
    (hpmonic : p.Monic) (hpsep : p.Separable) :
    p = ∏ g : DistinctNormalizedFactors p, (g.1 : F[X]) := by
  classical
  let : NormalizationMonoid F := inferInstance
  let : NormalizationMonoid F[X] := Polynomial.instNormalizationMonoid
  have hp0 : p ≠ 0 := hpmonic.ne_zero
  have hnodup : (normalizedFactors p).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hp0).1 hpsep.squarefree
  have hprod : (normalizedFactors p).prod = p := by
    simpa [hpmonic.leadingCoeff] using
      (Polynomial.leadingCoeff_mul_prod_normalizedFactors p)
  calc
    p = (normalizedFactors p).prod := hprod.symm
    _ = ∏ g : DistinctNormalizedFactors p, (g.1 : F[X]) := by
      change (normalizedFactors p).prod =
        ∏ g : {g : F[X] // g ∈ (normalizedFactors p).toFinset}, g.1
      rw [Finset.univ_eq_attach,
        Finset.prod_attach (f := fun x : F[X] ↦ x)]
      change (normalizedFactors p).prod =
        ((normalizedFactors p).toFinset.1.map id).prod
      rw [Multiset.toFinset_val, hnodup.dedup, Multiset.map_id]

/-- Distinct normalized irreducible factors are pairwise coprime. -/
theorem distinctNormalizedFactors_pairwise_coprime
    {F : Type u} [Field F] (p : F[X]) :
    ∀ i j : DistinctNormalizedFactors p, i ≠ j →
      IsCoprime (i.1 : F[X]) j.1 := by
  classical
  let : NormalizationMonoid F := inferInstance
  let : NormalizationMonoid F[X] := Polynomial.instNormalizationMonoid
  intro i j hij
  have hnorm : polynomialNormalizedFactors p = normalizedFactors p := by
    rfl
  have hi : i.1 ∈ normalizedFactors p := by
    rw [← hnorm]
    exact Multiset.mem_toFinset.mp i.2
  have hj : j.1 ∈ normalizedFactors p := by
    rw [← hnorm]
    exact Multiset.mem_toFinset.mp j.2
  rcases (prime_of_normalized_factor i.1 hi).irreducible.isCoprime_or_dvd j.1 with h | h
  · exact h
  · exfalso
    apply hij
    apply Subtype.ext
    exact normalizedFactors_eq_of_dvd p i.1 hi j.1 hj h

end Completion
end ValuationTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.NonmonicReduction
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# the nonmonic reduction branch

This file extracts the Newton--Vieta part of the converse Hensel argument
from the unique-extension criterion.  No uniqueness of valuation extensions is used here: once
all conjugate roots have the same value, a primitive irreducible polynomial
with nonunit leading coefficient has constant reduction.
-/

noncomputable section

open Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

universe u

/-- If the roots of a primitive irreducible polynomial all have the same
value in a splitting field, then the nonunit-leading-coefficient branch has
constant reduction. -/
theorem primitive_irreducible_reduction_natDegree_zero_of_leadingCoeff_nonunit_of_roots_eq
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (B : ValuationSubring L)
    [V.valuation.HasExtension B.valuation]
    (Q : Polynomial V) (hQprim : Q.IsPrimitive)
    (hQirr : Irreducible (Q.map V.subtype))
    [IsSplittingField K L (Q.map V.subtype)]
    (hlead : ¬ IsUnit Q.leadingCoeff)
    (hrootsEq : ∀ {a b : L},
      a ∈ ((Q.map V.subtype).map (algebraMap K L)).roots →
      b ∈ ((Q.map V.subtype).map (algebraMap K L)).roots →
      B.valuation a = B.valuation b) :
    (Q.map (IsLocalRing.residue V)).natDegree = 0 := by
  let p : Polynomial K := Q.map V.subtype
  let F : Polynomial L := p.map (algebraMap K L)
  let roots : Multiset L := F.roots
  have hsplit : F.Splits := by
    change (p.map (algebraMap K L)).Splits
    exact IsSplittingField.splits L p
  have hFnat : F.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective p
  have hcardpos : 0 < roots.card := by
    rw [← hsplit.natDegree_eq_card_roots, hFnat]
    exact hQirr.natDegree_pos
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp hcardpos
  have hall : ∀ β ∈ roots, B.valuation β = B.valuation α := by
    intro β hβ
    exact hrootsEq hβ hα
  have hconst : IsUnit (Q.coeff 0) := by
    by_contra hconst
    exact
      (DiscreteValuationField.not_all_roots_same_valuation_of_primitive_irreducible_endpoints_nonunit
        V B hQprim hQirr hsplit hlead hconst hα) hall
  have hconstBase : V.valuation (Q.coeff 0 : K) = 1 :=
    (V.valuation_eq_one_iff (Q.coeff 0)).mp hconst
  have hconstTarget :
      B.valuation (algebraMap K L (Q.coeff 0 : K)) = 1 :=
    (Valuation.HasExtension.val_map_eq_one_iff
      V.valuation B.valuation (Q.coeff 0 : K)).mpr hconstBase
  have hleadMax : Q.leadingCoeff ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal Q.leadingCoeff).mpr hlead
  have hleadBase : V.valuation (Q.leadingCoeff : K) < 1 :=
    (V.valuation_lt_one_iff Q.leadingCoeff).mp hleadMax
  have hleadTarget :
      B.valuation (algebraMap K L (Q.leadingCoeff : K)) < 1 :=
    (Valuation.HasExtension.val_map_lt_one_iff
      V.valuation B.valuation (Q.leadingCoeff : K)).mpr hleadBase
  have hinjVK : Function.Injective (algebraMap V K) := by
    intro x y hxy
    exact Subtype.ext hxy
  have halgVK (x : V) : algebraMap V K x = (x : K) := rfl
  have hleadF :
      F.leadingCoeff = algebraMap K L (Q.leadingCoeff : K) := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K L).injective]
    change algebraMap K L ((Q.map V.subtype).leadingCoeff) = _
    rw [Polynomial.leadingCoeff_map_of_injective V.subtype_injective]
    rfl
  have hcoeffFactor (j : ℕ) :
      algebraMap K L (Q.coeff j : K) =
        algebraMap K L (Q.leadingCoeff : K) *
          ((roots.map (fun x =>
            Polynomial.X - Polynomial.C x)).prod).coeff j := by
    have hcoeffSplit := congrArg (fun q : Polynomial L => q.coeff j)
      hsplit.eq_prod_roots
    simp only [Polynomial.coeff_C_mul] at hcoeffSplit
    rw [hleadF] at hcoeffSplit
    simpa [roots, F, p, Polynomial.coeff_map, halgVK] using hcoeffSplit
  let t : B.ValueGroup := B.valuation α
  have hroots : ∀ β ∈ roots, B.valuation β = t := by
    intro β hβ
    exact hall β hβ
  have hconstFactor :
      B.valuation (algebraMap K L (Q.coeff 0 : K)) =
        B.valuation (algebraMap K L (Q.leadingCoeff : K)) *
          t ^ roots.card := by
    calc
      B.valuation (algebraMap K L (Q.coeff 0 : K)) =
          B.valuation (F.coeff 0) := by
        simp [F, p, Polynomial.coeff_map]
      _ = B.valuation
          (((-1) ^ F.natDegree) * F.leadingCoeff * roots.prod) := by
        rw [hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots]
      _ = B.valuation (algebraMap K L (Q.leadingCoeff : K)) *
          B.valuation roots.prod := by
        rw [B.valuation.map_mul, B.valuation.map_mul]
        rw [hleadF]
        simp
      _ = B.valuation (algebraMap K L (Q.leadingCoeff : K)) *
          t ^ roots.card := by
        rw [DiscreteValuationField.valuation_multiset_prod_eq_pow_card_of_eq
          B.valuation t roots hroots]
  have ht : 1 < t := by
    by_contra hnot
    have htle : t ≤ 1 := not_lt.mp hnot
    have hpow : t ^ roots.card ≤ 1 := pow_le_one₀ (bot_le : 0 ≤ t) htle
    have hlt :
        B.valuation (algebraMap K L (Q.leadingCoeff : K)) *
            t ^ roots.card < 1 := by
      exact mul_lt_one_of_lt_of_le hleadTarget hpow
    rw [← hconstFactor, hconstTarget] at hlt
    exact lt_irrefl 1 hlt
  have hleadTargetPos :
      0 < B.valuation (algebraMap K L (Q.leadingCoeff : K)) := by
    apply (Valuation.pos_iff B.valuation).2
    intro hzero
    have hzeroK : (Q.leadingCoeff : K) = 0 := by
      apply (algebraMap K L).injective
      simpa using hzero
    have hzeroV : Q.leadingCoeff = 0 := V.subtype_injective hzeroK
    exact Q.leadingCoeff_ne_zero.mpr hQprim.ne_zero hzeroV
  have hpositiveCoeff (j : ℕ) (hj : 0 < j) :
      V.valuation (Q.coeff j : K) < 1 := by
    have hprod :=
      DiscreteValuationField.valuation_coeff_prod_X_sub_C_lt_coeff_zero_of_one_lt
        B.valuation roots (fun β hβ => by rw [hroots β hβ]; exact ht) j hj
    have htarget :
        B.valuation (algebraMap K L (Q.coeff j : K)) <
          B.valuation (algebraMap K L (Q.coeff 0 : K)) := by
      rw [hcoeffFactor j, hcoeffFactor 0,
        B.valuation.map_mul, B.valuation.map_mul]
      exact mul_lt_mul_of_pos_left hprod hleadTargetPos
    have htargetOne :
        B.valuation (algebraMap K L (Q.coeff j : K)) < 1 := by
      rwa [hconstTarget] at htarget
    exact
      (Valuation.HasExtension.val_map_lt_one_iff
        V.valuation B.valuation (Q.coeff j : K)).mp htargetOne
  apply Polynomial.eq_C_coeff_zero_iff_natDegree_eq_zero.mp
  ext j
  cases j with
  | zero => simp
  | succ j =>
      rw [Polynomial.coeff_map]
      simp only [Polynomial.coeff_C, Nat.succ_ne_zero, ite_false]
      exact (IsLocalRing.residue_eq_zero_iff (Q.coeff (j + 1))).2
        ((V.valuation_lt_one_iff (Q.coeff (j + 1))).mpr
          (hpositiveCoeff (j + 1) (Nat.succ_pos j)))

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.ValuationExtensionCriterion
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# the factor-lifting criterion

Artin's monic coprime-factor lifting criterion implies the exact primitive
factorization form of Hensel's lemma from the primitive factorization definition.
-/

noncomputable section

open Polynomial

namespace DiscreteValuationField
open ValuationTheory.DiscreteValuationField

universe u

/-- The unit-leading-coefficient branch of the factor-lifting criterion.  Normalize the
ground-field irreducible polynomial to be monic, then normalize both residual
factors without changing their product or coprimality. -/
theorem MonicResidualCoprimeFactorLifting.leadingCoeff_unit_branch
    {K : Type u} [Field K] {V : ValuationSubring K}
    (hlift : MonicResidualCoprimeFactorLifting V)
    {Q : Polynomial V} (hQprim : Q.IsPrimitive)
    (hQirr : Irreducible (Q.map V.subtype))
    (hlead : IsUnit Q.leadingCoeff) :
    let qbar := Q.map (IsLocalRing.residue V)
    qbar.natDegree = Q.natDegree ∧
      ∀ a b : Polynomial (IsLocalRing.ResidueField V),
        qbar = a * b → IsCoprime a b →
          a.natDegree = 0 ∨ b.natDegree = 0 := by
  let qbar : Polynomial (IsLocalRing.ResidueField V) :=
    Q.map (IsLocalRing.residue V)
  have hdegree : qbar.natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff
      (IsLocalRing.residue V) hlead
  refine ⟨hdegree, ?_⟩
  intro a b hfactor hcoprime
  let u : Vˣ := hlead.unit
  let F : Polynomial V := Polynomial.C ((u⁻¹ : Vˣ) : V) * Q
  have hu : (u : V) = Q.leadingCoeff := hlead.unit_spec
  have hFmonic : F.Monic := by
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    change (((u⁻¹ : Vˣ) : V) * Q.leadingCoeff) = 1
    rw [← hu]
    simp
  have hscalarUnitK : IsUnit (((u⁻¹ : Vˣ) : V) : K) := by
    exact isUnit_iff_ne_zero.mpr
      (V.subtype_injective.ne (Units.ne_zero (u⁻¹ : Vˣ)))
  have hCunitK :
      IsUnit (Polynomial.C (((u⁻¹ : Vˣ) : V) : K)) :=
    Polynomial.isUnit_C.mpr hscalarUnitK
  have hFmap :
      F.map V.subtype =
        Polynomial.C (((u⁻¹ : Vˣ) : V) : K) * Q.map V.subtype := by
    dsimp [F]
    rw [Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hFirr : Irreducible (F.map V.subtype) := by
    have hassoc : Associated (F.map V.subtype) (Q.map V.subtype) := by
      rw [hFmap]
      exact associated_unit_mul_left _ _ hCunitK
    exact hassoc.symm.irreducible hQirr
  let c : IsLocalRing.ResidueField V :=
    IsLocalRing.residue V (((u⁻¹ : Vˣ) : V))
  have hcunit : IsUnit c :=
    (IsLocalRing.residue V).isUnit_map (Units.isUnit (u⁻¹ : Vˣ))
  have hCunit : IsUnit (Polynomial.C c) :=
    Polynomial.isUnit_C.mpr hcunit
  let a' : Polynomial (IsLocalRing.ResidueField V) := Polynomial.C c * a
  have hfactor' : F.map (IsLocalRing.residue V) = a' * b := by
    dsimp [F, a', c]
    rw [Polynomial.map_mul, Polynomial.map_C, hfactor]
    ring
  have hcoprime' : IsCoprime a' b :=
    (isCoprime_mul_unit_left_left hCunit a b).2 hcoprime
  have hqbar0 : qbar ≠ 0 :=
    residue_ne_zero_of_isPrimitive_valuationSubring V hQprim
  have hab0 : a ≠ 0 ∧ b ≠ 0 := by
    have hab : a * b ≠ 0 := by
      rw [← hfactor]
      exact hqbar0
    exact ⟨left_ne_zero_of_mul hab, right_ne_zero_of_mul hab⟩
  have ha'0 : a' ≠ 0 := by
    dsimp [a']
    exact mul_ne_zero hCunit.ne_zero hab0.1
  have ha'lead0 : a'.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr ha'0
  have hleadProduct : a'.leadingCoeff * b.leadingCoeff = 1 := by
    have hproductMonic : (a' * b).Monic := by
      rw [← hfactor']
      exact hFmonic.map (IsLocalRing.residue V)
    simpa only [Polynomial.Monic, Polynomial.leadingCoeff_mul] using hproductMonic
  let A : Polynomial (IsLocalRing.ResidueField V) :=
    Polynomial.C a'.leadingCoeff⁻¹ * a'
  let B : Polynomial (IsLocalRing.ResidueField V) :=
    Polynomial.C a'.leadingCoeff * b
  have hAmonic : A.Monic := by
    dsimp [A]
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    exact inv_mul_cancel₀ ha'lead0
  have hBmonic : B.Monic := by
    dsimp [B]
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    exact hleadProduct
  have hfactorAB : F.map (IsLocalRing.residue V) = A * B := by
    rw [hfactor']
    dsimp [A, B]
    rw [show
      (Polynomial.C a'.leadingCoeff⁻¹ * a') *
          (Polynomial.C a'.leadingCoeff * b) =
        (Polynomial.C a'.leadingCoeff⁻¹ *
          Polynomial.C a'.leadingCoeff) * (a' * b) by ring]
    rw [← Polynomial.C_mul, inv_mul_cancel₀ ha'lead0]
    simp
  have hCinvUnit : IsUnit (Polynomial.C a'.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (inv_ne_zero ha'lead0))
  have hCleadUnit : IsUnit (Polynomial.C a'.leadingCoeff) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha'lead0)
  have hcoprimeAB : IsCoprime A B := by
    dsimp [A, B]
    exact
      (isCoprime_mul_units_left hCinvUnit hCleadUnit a' b).2 hcoprime'
  have hdegrees : A.natDegree = 0 ∨ B.natDegree = 0 :=
    hlift.irreducible_monic_reduction_coprime_factor_degree_zero
      hFmonic hFirr hAmonic hBmonic hfactorAB hcoprimeAB
  have hAdegree : A.natDegree = a'.natDegree := by
    dsimp [A]
    rw [Polynomial.natDegree_mul hCinvUnit.ne_zero ha'0,
      Polynomial.natDegree_C, Nat.zero_add]
  have hBdegree : B.natDegree = b.natDegree := by
    dsimp [B]
    rw [Polynomial.natDegree_mul hCleadUnit.ne_zero hab0.2,
      Polynomial.natDegree_C, Nat.zero_add]
  have ha'degree : a'.natDegree = a.natDegree := by
    dsimp [a']
    rw [Polynomial.natDegree_mul hCunit.ne_zero hab0.1,
      Polynomial.natDegree_C, Nat.zero_add]
  exact hdegrees.elim
    (fun hA ↦ Or.inl (ha'degree.symm.trans (hAdegree.symm.trans hA)))
    (fun hB ↦ Or.inr (hBdegree.symm.trans hB))

/-- the factor-lifting criterion's irreducible-factor input.  Exact monic lifting forces a
primitive irreducible polynomial to have either full-degree or constant
reduction, and the reduction has no coprime splitting into two nonconstant
factors. -/
theorem primitiveIrreducibleReductionProperty_of_monicResidualCoprimeFactorLifting
    {K : Type u} [Field K] (V : ValuationSubring K)
    (hlift : MonicResidualCoprimeFactorLifting V) :
    PrimitiveIrreducibleReductionProperty V := by
  intro Q hQprim hQirr
  let qbar : Polynomial (IsLocalRing.ResidueField V) :=
    Q.map (IsLocalRing.residue V)
  have hqbar0 : qbar ≠ 0 :=
    residue_ne_zero_of_isPrimitive_valuationSubring V hQprim
  by_cases hlead : IsUnit Q.leadingCoeff
  · have hbranch := hlift.leadingCoeff_unit_branch hQprim hQirr hlead
    exact ⟨Or.inr hbranch.1, hbranch.2⟩
  · let L : Type u := (Q.map V.subtype).SplittingField
    obtain ⟨B, _hB, _hlocal, _hpullback, hExt⟩ :=
      ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring_with_hasExtension
        (L := L) V.valuation
    let : V.valuation.HasExtension B.valuation := hExt
    let : Normal K L :=
      Normal.of_isSplittingField (Q.map V.subtype)
    have hsplit :
        ((Q.map V.subtype).map (algebraMap K L)).Splits :=
      IsSplittingField.splits L (Q.map V.subtype)
    have hrootsEq : ∀ {a b : L},
        a ∈ ((Q.map V.subtype).map (algebraMap K L)).roots →
        b ∈ ((Q.map V.subtype).map (algebraMap K L)).roots →
        B.valuation a = B.valuation b := by
      intro a b ha hb
      exact hlift.irreducible_roots_same_valuation B hQirr hsplit ha hb
    have hdegree : qbar.natDegree = 0 :=
      AlgebraicNumberTheory.Valuations.primitive_irreducible_reduction_natDegree_zero_of_leadingCoeff_nonunit_of_roots_eq
        V B Q hQprim hQirr hlead hrootsEq
    refine ⟨Or.inl hdegree, ?_⟩
    intro a b hfactor _hcoprime
    have hab : a * b ≠ 0 := by
      rw [← hfactor]
      exact hqbar0
    have hmulDegree :=
      Polynomial.natDegree_mul (left_ne_zero_of_mul hab)
        (right_ne_zero_of_mul hab)
    have hsum : a.natDegree + b.natDegree = 0 := by
      rw [← hmulDegree, ← hfactor, hdegree]
    exact Or.inl (Nat.eq_zero_of_add_eq_zero_right hsum)

/-- the factor-lifting criterion: monic coprime-factor lifting is sufficient for
Hensel's lemma in the exact primitive factorization form of the primitive factorization definition. -/
theorem henselianValuationExtension
    {K : Type u} [Field K] (V : ValuationSubring K)
    (hlift : MonicResidualCoprimeFactorLifting V) :
    HenselFactorizationProperty V :=
  henselFactorization_of_primitiveIrreducibleReductionProperty V
    (primitiveIrreducibleReductionProperty_of_monicResidualCoprimeFactorLifting
      V hlift)

/-- Exact criterion form of the factor-lifting criterion.  The reverse implication is the
monic specialization of the primitive factorization definition. -/
theorem henselianValuationExtension_iff
    {K : Type u} [Field K] (V : ValuationSubring K) :
    MonicResidualCoprimeFactorLifting V ↔ HenselFactorizationProperty V :=
  ⟨henselianValuationExtension V,
    monicResidualCoprimeFactorLifting_of_henselFactorization⟩

end DiscreteValuationField

end

end
