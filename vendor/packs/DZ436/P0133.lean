-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0021
public import Mathlib.RingTheory.DedekindDomain.Different
public import DZ436.P0115
public import DZ436.P0128
public import DZ436.P0079
public import DZ436.P0013
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import DZ436.P0090

@[expose] public section

-- Begin source: ValuedFieldTheory.Ramification.Different
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Different and codifferent for valued finite extensions

This file specializes mathlib's Dedekind-domain different ideal to complete
DVF valuation rings.  The ideal itself remains mathlib's `differentIdeal`; the
extra API here connects it to the chosen valuation rings, the codifferent, and
the local unramified criterion.
-/

noncomputable section

universe u v w x

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace RamificationTheory
namespace DiscreteValuationField

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

/-- The codifferent submodule of the valuation ring extension, i.e. the
trace-dual of the target valuation ring. -/
noncomputable def codifferentSubmodule
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    Submodule target.valuationSubring L :=
  Submodule.traceDual base.valuationSubring K
    (1 : Submodule target.valuationSubring L)

omit [FiniteDimensional K L] in
/-- Trace-dual membership written directly as a trace integrality condition. -/
theorem mem_codifferentSubmodule_iff_trace_mul_integral
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    {z : L} :
    z ∈ (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target) ↔
      ∀ a ∈ (1 : Submodule target.valuationSubring L),
        IsIntegral base.valuationSubring (Algebra.trace K L (z * a)) := by
  change
    z ∈ Submodule.traceDual base.valuationSubring K
        (1 : Submodule target.valuationSubring L) ↔
      ∀ a ∈ (1 : Submodule target.valuationSubring L),
        IsIntegral base.valuationSubring (Algebra.trace K L (z * a))
  rw [Submodule.mem_traceDual_iff_isIntegral]
  simp [Algebra.traceForm_apply]

omit [FiniteDimensional K L] in
/-- The trace-dual operation is antitone.  This is the general filtration
transfer lemma used to move between ideal/submodule levels and trace bounds. -/
theorem traceDual_antitone
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    {I J : Submodule target.valuationSubring L} (hIJ : I ≤ J) :
    Submodule.traceDual base.valuationSubring K J ≤
      Submodule.traceDual base.valuationSubring K I := by
  intro z hz
  rw [Submodule.mem_traceDual] at hz ⊢
  intro a ha
  exact hz a (hIJ ha)

omit [FiniteDimensional K L] in
/-- Elements of the codifferent pair integrally with every integral element
under the trace form. -/
theorem trace_mul_mem_integer_range_of_mem_codifferent
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    {z a : L} (hz : z ∈ (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target))
    (ha : a ∈ (1 : Submodule target.valuationSubring L)) :
    Algebra.trace K L (z * a) ∈
      (algebraMap base.valuationSubring K).range := by
  change
    z ∈ Submodule.traceDual base.valuationSubring K
      (1 : Submodule target.valuationSubring L) at hz
  have htrace := (Submodule.mem_traceDual.mp hz) a ha
  simpa [Algebra.traceForm_apply] using htrace

/-- The different ideal with the torsion-free certificate supplied by finite
separability of complete-DVF extensions. -/
noncomputable def differentIdealOfFiniteSeparable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    Ideal target.valuationSubring :=
  @differentIdeal base.valuationSubring target.valuationSubring
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      (K := K) (L := L) (base := base) (target := target))

/-- The finite-separable different ideal agrees with mathlib's `differentIdeal`
whenever a torsion-free instance is already in scope. -/
theorem differentIdealOfFiniteSeparable_eq_differentIdeal
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring] :
    (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) =
      differentIdeal base.valuationSubring target.valuationSubring := by
  simp [differentIdealOfFiniteSeparable]

/-- Finite-separable trace-dual membership written directly as a trace
integrality condition. -/
theorem mem_codifferentSubmodule_iff_trace_mul_integral_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    {z : L} :
    z ∈ (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target) ↔
      ∀ a ∈ (1 : Submodule target.valuationSubring L),
        IsIntegral base.valuationSubring (Algebra.trace K L (z * a)) := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.mem_codifferentSubmodule_iff_trace_mul_integral base target)

/-- The local different/codifferent relation in finite separable complete-DVF
extensions, using the finite-separable different ideal. -/
theorem coeSubmodule_differentIdealOfFiniteSeparable_eq_one_div_codifferent
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    IsLocalization.coeSubmodule L (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) =
      1 / (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target) := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      (K := K) (L := L) (base := base) (target := target)
  change
    IsLocalization.coeSubmodule L
        (differentIdeal base.valuationSubring target.valuationSubring) =
      1 / Submodule.traceDual base.valuationSubring K
        (1 : Submodule target.valuationSubring L)
  exact _root_.coeSubmodule_differentIdeal
    base.valuationSubring K target.valuationSubring

omit [FiniteDimensional K L] in
/-- The different ideal is nonzero for finite separable torsion-free valuation
ring extensions. -/
theorem differentIdeal_ne_bot
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Algebra.IsSeparable
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring)] :
    differentIdeal base.valuationSubring target.valuationSubring ≠ ⊥ := by
  exact _root_.differentIdeal_ne_bot

omit [FiniteDimensional K L] in
/-- The fraction-field extension attached to a finite separable complete-DVF
extension is separable.  This is kept private to prevent typeclass search from
trying the very general `FractionRing.liftAlgebra` instance globally. -/
private theorem fractionRing_isSeparable_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring] :
    letI : FaithfulSMul base.valuationSubring target.valuationSubring :=
      Module.IsTorsionFree.to_faithfulSMul
    letI : FaithfulSMul base.valuationSubring
        (FractionRing target.valuationSubring) := inferInstance
    letI : Algebra (FractionRing base.valuationSubring)
        (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
    Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := by
  let : FaithfulSMul base.valuationSubring target.valuationSubring :=
    Module.IsTorsionFree.to_faithfulSMul
  let : FaithfulSMul base.valuationSubring
      (FractionRing target.valuationSubring) := inferInstance
  let fracAlgebra : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : SMul (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    @Algebra.toSMul _ _ _ _ fracAlgebra
  let : IsScalarTower base.valuationSubring
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    FractionRing.isScalarTower_liftAlgebra _ _
  have H : RingHom.comp
      (algebraMap (FractionRing base.valuationSubring)
        (FractionRing target.valuationSubring))
      (FractionRing.algEquiv base.valuationSubring K).symm.toRingEquiv =
        RingHom.comp
          (FractionRing.algEquiv target.valuationSubring L).symm.toRingEquiv
          (algebraMap K L) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors base.valuationSubring)
    ext a
    simp only [RingHom.coe_comp, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Function.comp_apply,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply
      base.valuationSubring target.valuationSubring L,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  exact Algebra.IsSeparable.of_equiv_equiv _ _ H

/-- The finite-separable different ideal is nonzero without separately
providing the module-finiteness, torsion-free, or fraction-field separability
certificates. -/
theorem differentIdealOfFiniteSeparable_ne_bot
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) ≠ ⊥ := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdeal_ne_bot base target)

/-- The local different/codifferent relation specialized to the valuation
rings. -/
theorem coeSubmodule_differentIdeal_eq_one_div_codifferent
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring] :
    IsLocalization.coeSubmodule L
        (differentIdeal base.valuationSubring target.valuationSubring) =
      1 / (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target) := by
  change
    IsLocalization.coeSubmodule L
        (differentIdeal base.valuationSubring target.valuationSubring) =
      1 / Submodule.traceDual base.valuationSubring K
        (1 : Submodule target.valuationSubring L)
  exact _root_.coeSubmodule_differentIdeal
    base.valuationSubring K target.valuationSubring

/-- Discriminant control for the codifferent: if a `K`-basis of `L` is
integral over the base valuation ring, then multiplying an element of the
codifferent by the discriminant and an integral element gives an integral
element. -/
theorem isIntegral_discriminant_mul_of_mem_codifferent
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    {b : Module.Basis ι K L} (hb : ∀ i, IsIntegral base.valuationSubring (b i))
    {a z : L} (ha : a ∈ (1 : Submodule target.valuationSubring L))
    (hz : z ∈ (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target)) :
    IsIntegral base.valuationSubring
      (Algebra.discr K b • a * z) := by
  exact _root_.isIntegral_discr_mul_of_mem_traceDual
    (A := base.valuationSubring) (K := K)
    (B := target.valuationSubring) (I := (1 : Submodule target.valuationSubring L))
    hb ha hz

/-- Finite-separable discriminant control for the codifferent. -/
theorem isIntegral_discriminant_mul_of_mem_codifferent_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    {ι : Type*} [DecidableEq ι] [Fintype ι]
    {b : Module.Basis ι K L} (hb : ∀ i, IsIntegral base.valuationSubring (b i))
    {a z : L} (ha : a ∈ (1 : Submodule target.valuationSubring L))
    (hz : z ∈ (RamificationTheory.DiscreteValuationField.ValuedExtension.codifferentSubmodule base target)) :
    IsIntegral base.valuationSubring
      (Algebra.discr K b • a * z) := by
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.isIntegral_discriminant_mul_of_mem_codifferent base target) hb ha hz

/-- Finite-separable version of the different/unramified criterion, using
`differentIdealOfFiniteSeparable` to avoid separate torsion-free and
fraction-field separability certificates. -/
theorem maximalIdeal_not_dvd_differentIdealOfFiniteSeparable_iff_isUnramifiedAt
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ¬ target.maximalIdeal ∣ (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) ↔
      Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact _root_.not_dvd_differentIdeal_iff

/-- Finite-separable version of the ramified/different divisibility criterion,
using `differentIdealOfFiniteSeparable`. -/
theorem maximalIdeal_dvd_differentIdealOfFiniteSeparable_iff_not_isUnramifiedAt
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    target.maximalIdeal ∣ (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) ↔
      ¬ Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact _root_.dvd_differentIdeal_iff

omit [FiniteDimensional K L] in
/-- In a local valuation-ring extension, the different is a unit exactly when
the extension is unramified at the target maximal ideal. -/
theorem isUnit_differentIdeal_iff_isUnramifiedAt
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Algebra.IsSeparable
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring)] :
    IsUnit (differentIdeal base.valuationSubring target.valuationSubring) ↔
      Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  constructor
  · intro hunit
    have htop :
        differentIdeal base.valuationSubring target.valuationSubring = ⊤ :=
      Ideal.isUnit_iff.mp hunit
    have hnot :
        ¬ target.maximalIdeal ∣
          differentIdeal base.valuationSubring target.valuationSubring := by
      intro hdvd
      have hle :
          differentIdeal base.valuationSubring target.valuationSubring ≤
            target.maximalIdeal :=
        Ideal.dvd_iff_le.mp hdvd
      rw [htop] at hle
      have hproper : target.maximalIdeal ≠ ⊤ :=
        (IsLocalRing.maximalIdeal.isMaximal target.valuationSubring).ne_top
      exact hproper (eq_top_iff.mpr hle)
    exact (_root_.not_dvd_differentIdeal_iff).1 hnot
  · intro hunram
    have hnot :
        ¬ target.maximalIdeal ∣
          differentIdeal base.valuationSubring target.valuationSubring :=
    (_root_.not_dvd_differentIdeal_iff).2 hunram
    rw [Ideal.isUnit_iff]
    by_contra hne
    have hle :
        differentIdeal base.valuationSubring target.valuationSubring ≤
          target.maximalIdeal :=
      IsLocalRing.le_maximalIdeal hne
    exact hnot (Ideal.dvd_iff_le.mpr hle)

/-- Finite-separable version of the local unit criterion for the different. -/
theorem isUnit_differentIdealOfFiniteSeparable_iff_isUnramifiedAt
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    IsUnit (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) ↔
      Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.isUnit_differentIdeal_iff_isUnramifiedAt base target)

omit [FiniteDimensional K L] in
/-- States the theorem `differentIdeal_eq_top_iff_isUnramifiedAt`. -/
theorem differentIdeal_eq_top_iff_isUnramifiedAt
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Algebra.IsSeparable
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring)] :
    differentIdeal base.valuationSubring target.valuationSubring = ⊤ ↔
      Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  rw [← Ideal.isUnit_iff]
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.isUnit_differentIdeal_iff_isUnramifiedAt base target)

/-- Finite-separable version of the top/different criterion for
unramifiedness. -/
theorem differentIdealOfFiniteSeparable_eq_top_iff_isUnramifiedAt
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) = ⊤ ↔
      Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdeal_eq_top_iff_isUnramifiedAt base target)

/-- The monogenic different formula: conductor times different is generated by
the derivative of the minimal polynomial.  This is the Dedekind-domain formula
used in Eisenstein computations. -/
theorem conductor_mul_differentIdeal_eq_span_derivative
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    (z : target.valuationSubring)
    (hz : Algebra.adjoin K {(algebraMap target.valuationSubring L) z} = ⊤) :
    conductor base.valuationSubring z *
        differentIdeal base.valuationSubring target.valuationSubring =
      Ideal.span
        {Polynomial.aeval z
          (Polynomial.derivative (minpoly base.valuationSubring z))} := by
  exact _root_.conductor_mul_differentIdeal
    base.valuationSubring K L z hz

/-- In a monogenic finite separable extension, the derivative of the minimal
polynomial belongs to the different. -/
theorem aeval_derivative_mem_differentIdeal
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [IsIntegralClosure target.valuationSubring base.valuationSubring L]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    (z : target.valuationSubring)
    (hz : Algebra.adjoin K {(algebraMap target.valuationSubring L) z} = ⊤) :
    Polynomial.aeval z
        (Polynomial.derivative (minpoly base.valuationSubring z)) ∈
      differentIdeal base.valuationSubring target.valuationSubring := by
  exact _root_.aeval_derivative_mem_differentIdeal
    base.valuationSubring K L z hz

/-- Monogenic different formula in finite separable complete-DVF extensions,
using the finite-separable different ideal. -/
theorem conductor_mul_differentIdealOfFiniteSeparable_eq_span_derivative
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (z : target.valuationSubring)
    (hz : Algebra.adjoin K {(algebraMap target.valuationSubring L) z} = ⊤) :
    conductor base.valuationSubring z * (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) =
      Ideal.span
        {Polynomial.aeval z
          (Polynomial.derivative (minpoly base.valuationSubring z))} := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      (K := K) (L := L) (base := base) (target := target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.conductor_mul_differentIdeal_eq_span_derivative base target) z hz

/-- In a monogenic finite separable complete-DVF extension, the derivative of
the minimal polynomial belongs to the finite-separable different ideal. -/
theorem aeval_derivative_mem_differentIdealOfFiniteSeparable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (z : target.valuationSubring)
    (hz : Algebra.adjoin K {(algebraMap target.valuationSubring L) z} = ⊤) :
    Polynomial.aeval z
        (Polynomial.derivative (minpoly base.valuationSubring z)) ∈
      (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      (K := K) (L := L) (base := base) (target := target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.aeval_derivative_mem_differentIdeal base target) z hz

/-- A monogenic finite separable complete-DVF extension is unramified when
an integral equation for its generator has unit derivative.  The equation
need not be the minimal polynomial: integrally closed divisibility transfers
the unit condition to the derivative of the minimal polynomial, which then
generates the different. -/
theorem isUnramifiedAt_of_aeval_derivative_isUnit
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (z : target.valuationSubring)
    (hz : Algebra.adjoin K {(algebraMap target.valuationSubring L) z} = ⊤)
    (P : Polynomial base.valuationSubring)
    (hP : Polynomial.aeval z P = 0)
    (hPderiv :
      IsUnit (Polynomial.aeval z (Polynomial.derivative P))) :
    Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  let : IsIntegralClosure target.valuationSubring
      base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable
      base target
  let : Module.IsTorsionFree base.valuationSubring
      target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      (K := K) (L := L) (base := base) (target := target)
  obtain ⟨Q, hQ⟩ :=
    minpoly.isIntegrallyClosed_dvd
      (IsIntegralClosure.isIntegral base.valuationSubring L z) hP
  have hderiv :
      Polynomial.aeval z (Polynomial.derivative P) =
        Polynomial.aeval z
            (Polynomial.derivative
              (minpoly base.valuationSubring z)) *
          Polynomial.aeval z Q := by
    rw [hQ, Polynomial.derivative_mul]
    simp
  have hminpolyDeriv :
      IsUnit
        (Polynomial.aeval z
          (Polynomial.derivative
            (minpoly base.valuationSubring z))) := by
    apply isUnit_of_mul_isUnit_left
    rw [← hderiv]
    exact hPderiv
  apply
    (differentIdealOfFiniteSeparable_eq_top_iff_isUnramifiedAt
      base target).1
  apply
    (differentIdealOfFiniteSeparable base target).eq_top_of_isUnit_mem
      (aeval_derivative_mem_differentIdealOfFiniteSeparable
        base target z hz)
  exact hminpolyDeriv

omit [FiniteDimensional K L] in
/-- Dedekind's different lower bound: if the image of the base maximal ideal is
divisible by `P^e`, then `P^(e-1)` divides the different.  For Eisenstein
extensions this is the standard source of the derivative/different exponent
bound. -/
theorem maximalIdeal_pow_sub_one_dvd_differentIdeal
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Algebra.IsSeparable
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring)]
    (e : ℕ)
    (hpow :
      target.maximalIdeal ^ e ∣
        Ideal.map (algebraMap base.valuationSubring target.valuationSubring)
          base.maximalIdeal) :
    target.maximalIdeal ^ (e - 1) ∣
      differentIdeal base.valuationSubring target.valuationSubring := by
  exact _root_.pow_sub_one_dvd_differentIdeal
    (A := base.valuationSubring) (B := target.valuationSubring)
    (P := target.maximalIdeal) (e := e) base.maximalIdeal_ne_bot hpow

/-- Finite-separable different lower bound, using
`differentIdealOfFiniteSeparable`. -/
theorem maximalIdeal_pow_sub_one_dvd_differentIdealOfFiniteSeparable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (e : ℕ)
    (hpow :
      target.maximalIdeal ^ e ∣
        Ideal.map (algebraMap base.valuationSubring target.valuationSubring)
          base.maximalIdeal) :
    target.maximalIdeal ^ (e - 1) ∣ (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact (RamificationTheory.DiscreteValuationField.ValuedExtension.maximalIdeal_pow_sub_one_dvd_differentIdeal base target) e hpow

/-- Finite-separable different lower bound at the canonical
ramification index: `P^(e - 1)` divides the finite-separable different.  This
uses mathlib's defining containment for `Ideal.ramificationIdx`, so callers do
not have to supply the divisibility hypothesis separately. -/
theorem maximalIdeal_pow_ramificationIndex_sub_one_dvd_differentIdealOfFiniteSeparable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    target.maximalIdeal ^ (ramificationIndex base.toDVF target.toDVF - 1) ∣
      (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) := by
  refine
    (RamificationTheory.DiscreteValuationField.ValuedExtension.maximalIdeal_pow_sub_one_dvd_differentIdealOfFiniteSeparable base target)
      (ramificationIndex base.toDVF target.toDVF) ?_
  rw [ramificationIndex]
  exact Ideal.dvd_iff_le.mpr
    (Ideal.le_pow_ramificationIdx'
      (p := base.maximalIdeal) (P := target.maximalIdeal))

/-- If the canonical ramification index is nontrivial, the target
maximal ideal divides the finite-separable different. -/
theorem maximalIdeal_dvd_differentIdealOfFiniteSeparable_of_one_lt_ramificationIndex
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (he : 1 < ramificationIndex base.toDVF target.toDVF) :
    target.maximalIdeal ∣ (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) := by
  have hlower :
      target.maximalIdeal ^ (ramificationIndex base.toDVF target.toDVF - 1) ∣
        (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.maximalIdeal_pow_ramificationIndex_sub_one_dvd_differentIdealOfFiniteSeparable base target)
  have hpos : 0 < ramificationIndex base.toDVF target.toDVF - 1 := Nat.sub_pos_of_lt he
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨n, hn⟩
  have hdivPow :
      target.maximalIdeal ∣
        target.maximalIdeal ^ (ramificationIndex base.toDVF target.toDVF - 1) := by
    rw [hn, pow_succ]
    exact dvd_mul_left target.maximalIdeal (target.maximalIdeal ^ n)
  exact dvd_trans hdivPow hlower

/-- A finite separable extension with nontrivial ramification index is
ramified at the target maximal ideal. -/
theorem not_isUnramifiedAt_of_one_lt_ramificationIndex_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (he : 1 < ramificationIndex base.toDVF target.toDVF) :
    ¬ Algebra.IsUnramifiedAt base.valuationSubring target.maximalIdeal := by
  exact
    ((RamificationTheory.DiscreteValuationField.ValuedExtension.maximalIdeal_dvd_differentIdealOfFiniteSeparable_iff_not_isUnramifiedAt base target)).1
      ((RamificationTheory.DiscreteValuationField.ValuedExtension.maximalIdeal_dvd_differentIdealOfFiniteSeparable_of_one_lt_ramificationIndex base target) he)

section Tower

variable {M : Type*} [Field M]
variable [Algebra K M] [Algebra M L]
variable [FiniteDimensional K M] [FiniteDimensional M L]
variable {middle : CompleteDVF M}
variable [base.valuation.HasExtension middle.valuation]
variable [middle.valuation.HasExtension target.valuation]

omit [FiniteDimensional K L] [FiniteDimensional K M]
    [FiniteDimensional M L] in
/-- Transitivity of the different ideal in a tower of valuation-ring
extensions. -/
theorem differentIdeal_tower
    [IsScalarTower base.valuationSubring middle.valuationSubring target.valuationSubring]
    [Module.Finite base.valuationSubring middle.valuationSubring]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Module.Finite middle.valuationSubring target.valuationSubring]
    [Module.IsTorsionFree base.valuationSubring middle.valuationSubring]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [Module.IsTorsionFree middle.valuationSubring target.valuationSubring]
    [Algebra.IsSeparable
      (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring)] :
    differentIdeal base.valuationSubring target.valuationSubring =
      differentIdeal middle.valuationSubring target.valuationSubring *
        Ideal.map (algebraMap middle.valuationSubring target.valuationSubring)
          (differentIdeal base.valuationSubring middle.valuationSubring) := by
  exact _root_.differentIdeal_eq_differentIdeal_mul_differentIdeal
    base.valuationSubring middle.valuationSubring target.valuationSubring

/-- Finite-separable tower formula for the different, using the
finite-separable different ideals on all three steps. -/
theorem differentIdealOfFiniteSeparable_tower
    [IsScalarTower K M L]
    [Algebra.IsSeparable K M] [Algebra.IsSeparable M L]
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring middle.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring middle.valuationSubring M]
    [IsScalarTower middle.valuationSubring target.valuationSubring L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base target) =
      (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable middle target) *
        Ideal.map (algebraMap middle.valuationSubring target.valuationSubring)
          (RamificationTheory.DiscreteValuationField.ValuedExtension.differentIdealOfFiniteSeparable base middle) := by
  unfold differentIdealOfFiniteSeparable
  let : IsIntegralClosure middle.valuationSubring base.valuationSubring M :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base middle
  let : IsIntegralClosure target.valuationSubring middle.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable middle target
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L :=
    target_valuationSubring_isIntegralClosure_of_finite_separable base target
  let : Module.Finite base.valuationSubring middle.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base middle
  let : Module.Finite middle.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable middle target
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring middle.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base middle
  let : Module.IsTorsionFree middle.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable middle target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : Algebra (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) := FractionRing.liftAlgebra _ _
  let : Algebra.IsSeparable (FractionRing base.valuationSubring)
      (FractionRing target.valuationSubring) :=
    (RamificationTheory.DiscreteValuationField.ValuedExtension.fractionRing_isSeparable_of_finite_separable base target)
  exact differentIdeal_tower base target

end Tower

end ValuedExtension
end DiscreteValuationField
end RamificationTheory

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.RamificationDepth
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# General-DVF ramification numbers as a nonarchimedean depth
-/

noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher


variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]

/-- The additive valuation of the target DVR is invariant under the
valuation-ring action supplied by unique extension. -/
theorem addVal_valuationSubringAutOfUniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) (a : target.valuationSubring) :
    IsDiscreteValuationRing.addVal target.valuationSubring
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a) =
      IsDiscreteValuationRing.addVal target.valuationSubring a :=
  IsDiscreteValuationRing.addVal_ringEquiv
    (valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq sigma) a

/-- Product displacement identity for the unique-extension action. -/
theorem valuationSubringAutOfUniqueExtension_mul_sub_eq
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (a : target.valuationSubring) (sigma tau : Gal(L/K)) :
    valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq (sigma * tau) a - a =
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq tau a - a) +
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a - a) := by
  rw [valuationSubringAutOfUniqueExtension_mul_apply, map_sub]
  ring

/-- States the theorem `ramificationNumberOfUniqueExtension_mul_ge_min`. -/
theorem ramificationNumberOfUniqueExtension_mul_ge_min
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (a : target.valuationSubring) (sigma tau : Gal(L/K)) :
    min
        (ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a sigma)
        (ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a tau) ≤
      ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a (sigma * tau) := by
  simp only [ramificationNumberOfUniqueExtension]
  rw [valuationSubringAutOfUniqueExtension_mul_sub_eq
    (base := base) (target := target) huniq]
  rw [← addVal_valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq sigma
    (valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq tau a - a)]
  simpa [min_comm] using
    (IsDiscreteValuationRing.addVal_add
      (R := target.valuationSubring)
      (a := valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq tau a - a))
      (b := valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma a - a))

/-- States the theorem `ramificationNumberOfUniqueExtension_mul_eq_min_of_ne`. -/
theorem ramificationNumberOfUniqueExtension_mul_eq_min_of_ne
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (a : target.valuationSubring) {sigma tau : Gal(L/K)}
    (hne : ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a sigma ≠
        ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a tau) :
    ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a (sigma * tau) =
      min
        (ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a sigma)
        (ramificationNumberOfUniqueExtension
          (base := base) (target := target) huniq a tau) := by
  change IsDiscreteValuationRing.addVal target.valuationSubring
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq (sigma * tau) a - a) = _
  rw [valuationSubringAutOfUniqueExtension_mul_sub_eq
    (base := base) (target := target) huniq]
  have hdistinct :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma
              (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq tau a - a)) ≠
        IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma a - a) := by
    rw [addVal_valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq]
    exact fun h => hne h.symm
  rw [(IsDiscreteValuationRing.addVal target.valuationSubring).map_add_of_distinct_val
    hdistinct]
  rw [addVal_valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq]
  exact min_comm _ _

/-- States the theorem `ramificationNumberOfUniqueExtension_eq_top_iff`. -/
theorem ramificationNumberOfUniqueExtension_eq_top_iff
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {a : target.valuationSubring}
    (ha : Algebra.adjoin base.valuationSubring
      ({a} : Set target.valuationSubring) = ⊤)
    (sigma : Gal(L/K)) :
    ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a sigma = ⊤ ↔ sigma = 1 := by
  constructor
  · intro htop
    have hafix : valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma a = a := by
      have hzero : valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a - a = 0 :=
        (IsDiscreteValuationRing.addVal_eq_top_iff).1 htop
      exact sub_eq_zero.mp hzero
    have hfix : ∀ b : target.valuationSubring,
        valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma b = b := by
      have heq :
          (valuationSubringAlgEquivOfUniqueExtension
            (base := base) (target := target) huniq sigma).toAlgHom =
            AlgHom.id base.valuationSubring target.valuationSubring := by
        apply AlgHom.ext_of_adjoin_eq_top ha
        intro b hb
        simpa only [Set.mem_singleton_iff] using hb ▸ hafix
      intro b
      exact DFunLike.congr_fun heq b
    apply AlgEquiv.ext
    intro y
    let : IsFractionRing target.valuationSubring L :=
      target.valuationSubring_isFractionRing
    obtain ⟨b, c, _hc, hy⟩ :=
      IsFractionRing.div_surjective (A := target.valuationSubring) y
    have hsigmab : sigma (b : L) = (b : L) :=
      congrArg Subtype.val (hfix b)
    have hsigmac : sigma (c : L) = (c : L) :=
      congrArg Subtype.val (hfix c)
    rw [← hy]
    change sigma ((b : L) / (c : L)) = (b : L) / (c : L)
    rw [map_div₀, hsigmab, hsigmac]
  · rintro rfl
    exact ramificationNumberOfUniqueExtension_one
      (base := base) (target := target) huniq a

/-- States the theorem `ramificationNumberOfUniqueExtension_conj`. -/
theorem ramificationNumberOfUniqueExtension_conj
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {a : target.valuationSubring}
    (ha : Algebra.adjoin base.valuationSubring
      ({a} : Set target.valuationSubring) = ⊤)
    (sigma tau : Gal(L/K)) :
    ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a (tau * sigma * tau⁻¹) =
      ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a sigma := by
  let b := valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq tau⁻¹ a
  have hb : Algebra.adjoin base.valuationSubring
      ({b} : Set target.valuationSubring) = ⊤ := by
    let e := (valuationSubringAlgEquivOfUniqueExtension
      (base := base) (target := target) huniq tau⁻¹).toAlgHom
    have hmap :
        (Algebra.adjoin base.valuationSubring
          ({a} : Set target.valuationSubring)).map e =
        Algebra.adjoin base.valuationSubring
          ({b} : Set target.valuationSubring) := by
      simp [b, e, valuationSubringAlgEquivOfUniqueExtension]
    rw [← hmap, ha, Algebra.map_top]
    change e.range = ⊤
    apply (AlgHom.range_eq_top e).2
    exact (valuationSubringAlgEquivOfUniqueExtension
      (base := base) (target := target) huniq tau⁻¹).surjective
  calc
    ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a (tau * sigma * tau⁻¹) =
        IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq tau
              (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq sigma b - b)) := by
          simp [ramificationNumberOfUniqueExtension, b,
            valuationSubringAutOfUniqueExtension_mul_apply, map_sub]
    _ = ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq b sigma := by
      rw [addVal_valuationSubringAutOfUniqueExtension]
      rfl
    _ = ramificationNumberOfUniqueExtension
        (base := base) (target := target) huniq a sigma :=
      ramificationNumberOfUniqueExtension_eq_of_adjoin_eq_top
        (base := base) (target := target) huniq hb ha sigma

variable [FiniteDimensional K L] [IsGalois K L]
variable [Algebra.IsSeparable base.residueField target.residueField]

/-- The canonical ramification number is a nonarchimedean depth under
the general DVF standing hypotheses. -/
def ramificationNumberDepthOfUniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target) :
    RamificationTheory.DiscreteValuationField.HerbrandGroupTheory.NonarchimedeanDepth Gal(L/K) where
  depth := intrinsicRamificationNumberOfUniqueExtension
    (base := base) (target := target) huniq
  depth_eq_top_iff := by
    intro sigma
    exact ramificationNumberOfUniqueExtension_eq_top_iff
      (base := base) (target := target) huniq
      (chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top
        (base := base) (target := target) huniq) sigma
  depth_mul_ge_min := ramificationNumberOfUniqueExtension_mul_ge_min
    (base := base) (target := target) huniq
      (chosenRamificationGeneratorOfUniqueExtension
        (base := base) (target := target) huniq)
  depth_mul_eq_min_of_ne := ramificationNumberOfUniqueExtension_mul_eq_min_of_ne
    (base := base) (target := target) huniq
      (chosenRamificationGeneratorOfUniqueExtension
        (base := base) (target := target) huniq)
  depth_conj := fun gamma sigma => ramificationNumberOfUniqueExtension_conj
    (base := base) (target := target) huniq
      (chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top
        (base := base) (target := target) huniq) sigma gamma

/-- States the theorem `ramificationNumberDepthOfUniqueExtension_depth`. -/
@[simp] theorem ramificationNumberDepthOfUniqueExtension_depth
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) :
    (ramificationNumberDepthOfUniqueExtension
      (base := base) (target := target) huniq).depth sigma =
      intrinsicRamificationNumberOfUniqueExtension
        (base := base) (target := target) huniq sigma :=
  rfl

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.ValuationKrasner
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# A valuation-theoretic finite Galois form of Krasner's argument

For a finite Galois extension with a uniquely extended discrete valuation,
suppose `b` is closer to an integral element `a` than any nontrivial
automorphic displacement of `a`.  Then every automorphism fixing `b` also
fixes `a`.

This is the stabilizer step in Krasner's lemma.  Stating it directly for the
finite Galois overfield avoids introducing a second normed-field topology:
invariance of the normalized additive valuation and its ultrametric
inequality are sufficient.
-/

noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher

open ValuationTheory.DiscreteValuationField

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : DVF.{u, v} K} {target : DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]

/-- If `σ` fixes `b`, and `a-b` is strictly deeper than the displacement
`σ(a)-a` whenever that displacement is nonzero, then `σ` fixes `a`.

The proof is the elementary Krasner contradiction

`v(σ(a)-a) ≥ min(v(σ(a)-b), v(b-a)) = v(a-b)`.
-/
theorem valuationSubringAutOfUniqueExtension_eq_of_fixed_of_close
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base target)
    (σ : Gal(L/K)) (a b : target.valuationSubring)
    (hfix :
      valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ b = b)
    (hclose :
      valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ a ≠ a →
        IsDiscreteValuationRing.addVal target.valuationSubring
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - a) <
          IsDiscreteValuationRing.addVal target.valuationSubring
            (a - b)) :
    valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq σ a = a := by
  by_contra hne
  have hfirst :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - b) =
        IsDiscreteValuationRing.addVal target.valuationSubring
          (a - b) := by
    calc
      IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - b) =
        IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ (a - b)) := by
              apply congrArg
                (IsDiscreteValuationRing.addVal
                  target.valuationSubring)
              rw [map_sub, hfix]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (a - b) :=
        addVal_valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq σ (a - b)
  have hsecond :
      IsDiscreteValuationRing.addVal target.valuationSubring (b - a) =
        IsDiscreteValuationRing.addVal target.valuationSubring (a - b) := by
    have hneg : b - a = -(a - b) := by ring
    rw [hneg,
      (IsDiscreteValuationRing.addVal target.valuationSubring).map_neg]
  have hultra :=
    IsDiscreteValuationRing.addVal_add
      (R := target.valuationSubring)
      (a :=
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ a - b)
      (b := b - a)
  have hle :
      IsDiscreteValuationRing.addVal target.valuationSubring (a - b) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ a - a) := by
    have hsum :
        (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - b) +
            (b - a) =
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - a := by
      ring
    simpa [hfirst, hsecond, hsum] using hultra
  exact (not_le_of_gt (hclose hne)) hle

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.ValuationRestriction
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Compatibility of valuation-ring actions with Galois restriction

For a normal field tower `M / L / K` with uniquely extended discrete
valuations, the valuation-ring action of an automorphism of `M / K` on an
element coming from `L` is the image of the valuation-ring action of its
restriction to `L / K`.
-/

noncomputable section

universe u v w x y z

namespace RamificationTheory.HilbertRamification
namespace Higher

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} {L : Type w} {M : Type y}
variable [Field K] [Field L] [Field M]
variable [Algebra K L] [Algebra K M] [Algebra L M]
variable [IsScalarTower K L M] [Normal K L]
variable {base : DVF.{u, v} K}
variable {middle : DVF.{w, x} L}
variable {target : DVF.{y, z} M}
variable [base.valuation.HasExtension middle.valuation]
variable [middle.valuation.HasExtension target.valuation]
variable [base.valuation.HasExtension target.valuation]

/-- Acting on an integral element from a normal intermediate field and then
viewing it in the top valuation ring agrees with first restricting the
Galois automorphism and acting in the intermediate valuation ring. -/
theorem
    valuationSubringAutOfUniqueExtension_integerMap_restrictNormal
    (hmiddle :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base middle)
    (htarget :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base target)
    (σ : Gal(M / K)) (a : middle.valuationSubring) :
    valuationSubringAutOfUniqueExtension
          (base := base) (target := target) htarget σ
          (integerMap middle target a) =
      integerMap middle target
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := middle) hmiddle
          (σ.restrictNormal L) a) := by
  apply Subtype.ext
  change
    σ (algebraMap L M (a : L)) =
      algebraMap L M ((σ.restrictNormal L) (a : L))
  exact (AlgEquiv.restrictNormal_commutes σ L (a : L)).symm

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.FixedFieldRamificationIndex
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The ramification index of an actual fixed field over a general DVF

For `M = L ^ H`, this file defines `e(L/M)` from the literal inclusion
`O_M = O_L ∩ M → O_L`.  The definition and its comparison with the zeroth
depth subgroup require no completeness or Henselian hypothesis.
-/

noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher

open scoped Pointwise

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]
variable [FiniteDimensional K L] [IsGalois K L]

/-- The ramification index of `L/(L ^ H)`, formed from the literal inclusion
of the restricted fixed-field valuation ring into the top valuation ring. -/
def fixedFieldRamificationIndex
    (H : Subgroup Gal(L/K)) : ℕ := by
  let B := fixedFieldValuationSubringDVF (K := K) (target := target) H
  let O := target.valuationSubring
  let j := fixedFieldValuationSubringDVFToTarget
    (K := K) (target := target) H
  letI : Algebra B O := j.toAlgebra
  exact Ideal.ramificationIdx' (IsLocalRing.maximalIdeal B)
    target.maximalIdeal

/-- The image of the fixed-field maximal ideal is the power of the top
maximal ideal indexed by the literal ramification index. -/
theorem map_fixedField_maximalIdeal_eq_pow_ramificationIndex
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] :
    Ideal.map
        (fixedFieldValuationSubringDVFToTarget
          (K := K) (target := target) H)
        (IsLocalRing.maximalIdeal
          (fixedFieldValuationSubringDVF (K := K) (target := target) H)) =
      target.maximalIdeal ^
        fixedFieldRamificationIndex
          (target := target) H := by
  let B := fixedFieldValuationSubringDVF (K := K) (target := target) H
  let j := fixedFieldValuationSubringDVFToTarget
    (K := K) (target := target) H
  let : Algebra B target.valuationSubring := j.toAlgebra
  let p := IsLocalRing.maximalIdeal B
  let P := target.maximalIdeal
  let : IsDiscreteValuationRing B :=
    fixedFieldValuationSubringDVF_isDiscreteValuationRing
      (base := base) (target := target) huniq H
  have hj : Function.Injective j :=
    fixedFieldValuationSubringDVFToTarget_injective
      (K := K) (target := target) H
  have hp0 : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field B
  have hmap0 : Ideal.map j p ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hj).not.mpr hp0
  obtain ⟨pi, hpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  obtain ⟨m, hm⟩ :=
    IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hmap0 hpi
  have hmapPow : Ideal.map j p = P ^ m := by
    rw [hm, show P = IsLocalRing.maximalIdeal target.valuationSubring from rfl,
      hpi.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hnot : ¬ Ideal.map j p ≤ P ^ (m + 1) := by
    rw [hmapPow]
    exact not_le_of_gt
      (Ideal.pow_succ_lt_pow
        (IsDiscreteValuationRing.not_a_field target.valuationSubring) m)
  have hjalg : algebraMap B target.valuationSubring = j := rfl
  have he : Ideal.ramificationIdx' p P = m :=
    Ideal.ramificationIdx'_spec
      (by rw [hjalg]; exact hmapPow.le)
      (by rw [hjalg]; exact hnot)
  change Ideal.map j p = P ^ Ideal.ramificationIdx' p P
  rw [he]
  exact hmapPow

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem isUnit_fixedFieldValuationSubringDVFToTarget_iff
    (H : Subgroup Gal(L/K))
    (a : fixedFieldValuationSubringDVF (K := K) (target := target) H) :
    IsUnit
        (fixedFieldValuationSubringDVFToTarget
          (K := K) (target := target) H a) ↔
      IsUnit a := by
  let M := fixedFieldDVF (K := K) H
  let B := fixedFieldValuationSubringDVF (K := K) (target := target) H
  let j := fixedFieldValuationSubringDVFToTarget
    (K := K) (target := target) H
  constructor
  · intro ha
    have haTop :
        algebraMap M L (a : M) ≠ 0 ∧
          (algebraMap M L (a : M))⁻¹ ∈
            target.valuation.valuationSubring := by
      simpa [M, j] using
        (Submonoid.isUnit_iff_and
          (S := target.valuation.valuationSubring) (a := j a)).mp ha
    rw [Submonoid.isUnit_iff_and (S := B) (a := a)]
    refine ⟨?_, ?_⟩
    · intro ha0
      apply haTop.1
      rw [ha0, map_zero]
    · change algebraMap M L ((a : M)⁻¹) ∈
        target.valuation.valuationSubring
      rw [map_inv₀]
      exact haTop.2
  · intro ha
    exact ha.map j

/-- States the theorem `fixedFieldRamificationIndex_ne_zero`. -/
theorem fixedFieldRamificationIndex_ne_zero
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] :
    fixedFieldRamificationIndex
        (target := target) H ≠ 0 := by
  let B := fixedFieldValuationSubringDVF (K := K) (target := target) H
  let j := fixedFieldValuationSubringDVFToTarget
    (K := K) (target := target) H
  let : IsDiscreteValuationRing B :=
    fixedFieldValuationSubringDVF_isDiscreteValuationRing
      (base := base) (target := target) huniq H
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hspan :
      Ideal.span ({j pi} : Set target.valuationSubring) =
        target.maximalIdeal ^
          fixedFieldRamificationIndex
            (target := target) H := by
    calc
      Ideal.span ({j pi} : Set target.valuationSubring) =
          Ideal.map j (Ideal.span ({pi} : Set B)) := by
            rw [Ideal.map_span, Set.image_singleton]
      _ = Ideal.map j (IsLocalRing.maximalIdeal B) := by
            rw [hpi.maximalIdeal_eq]
      _ = target.maximalIdeal ^
          fixedFieldRamificationIndex
            (target := target) H :=
        map_fixedField_maximalIdeal_eq_pow_ramificationIndex
          (base := base) (target := target) huniq H
  intro he
  have hjpi : IsUnit (j pi) := by
    rw [← Ideal.span_singleton_eq_top]
    simpa [he] using hspan
  have hpiUnit : IsUnit pi :=
    (isUnit_fixedFieldValuationSubringDVFToTarget_iff
      (K := K) (target := target) H pi).mp hjpi
  exact hpi.not_isUnit hpiUnit

/-- The normalized additive valuation on the top valuation ring restricts
to the ramification index times the normalized additive valuation on the
literal fixed-field valuation ring. -/
theorem addVal_fixedFieldValuationSubringToTarget_eq_ramificationIndex_nsmul
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal]
    (a : fixedFieldValuationSubringDVF (K := K) (target := target) H) :
    IsDiscreteValuationRing.addVal target.valuationSubring
        (fixedFieldValuationSubringDVFToTarget
          (K := K) (target := target) H a) =
      fixedFieldRamificationIndex
          (target := target) H •
        (@IsDiscreteValuationRing.addVal
          (fixedFieldValuationSubringDVF (K := K) (target := target) H)
          inferInstance inferInstance
          (fixedFieldValuationSubringDVF_isDiscreteValuationRing
            (base := base) (target := target) huniq H)) a := by
  let B := fixedFieldValuationSubringDVF (K := K) (target := target) H
  let j := fixedFieldValuationSubringDVFToTarget
    (K := K) (target := target) H
  let e := fixedFieldRamificationIndex
    (target := target) H
  let : IsDiscreteValuationRing B :=
    fixedFieldValuationSubringDVF_isDiscreteValuationRing
      (base := base) (target := target) huniq H
  have he_ne : e ≠ 0 :=
    fixedFieldRamificationIndex_ne_zero
      (base := base) (target := target) huniq H
  by_cases ha : a = 0
  · subst a
    have he_coe_ne : (e : ℕ∞) ≠ 0 := by
      exact_mod_cast he_ne
    rw [map_zero, IsDiscreteValuationRing.addVal_zero,
      IsDiscreteValuationRing.addVal_zero, nsmul_eq_mul, ENat.mul_top he_coe_ne]
  obtain ⟨pi, hpi⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨varpi, hvarpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  obtain ⟨n, u, ha_decomp⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hpi
  have hspan :
      Ideal.span ({j pi} : Set target.valuationSubring) =
        Ideal.span ({varpi ^ e} : Set target.valuationSubring) := by
    calc
      Ideal.span ({j pi} : Set target.valuationSubring) =
          Ideal.map j (Ideal.span ({pi} : Set B)) := by
            rw [Ideal.map_span, Set.image_singleton]
      _ = Ideal.map j (IsLocalRing.maximalIdeal B) := by
            rw [hpi.maximalIdeal_eq]
      _ = target.maximalIdeal ^ e :=
        map_fixedField_maximalIdeal_eq_pow_ramificationIndex
          (base := base) (target := target) huniq H
      _ = Ideal.span ({varpi ^ e} : Set target.valuationSubring) := by
            rw [show target.maximalIdeal =
                IsLocalRing.maximalIdeal target.valuationSubring from rfl,
              hvarpi.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hmap_uniformizer :
      IsDiscreteValuationRing.addVal target.valuationSubring (j pi) =
        (e : ℕ∞) := by
    calc
      IsDiscreteValuationRing.addVal target.valuationSubring (j pi) =
          IsDiscreteValuationRing.addVal target.valuationSubring
            (varpi ^ e) :=
        (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).2
          (Ideal.span_singleton_eq_span_singleton.mp hspan)
      _ = (e : ℕ∞) := hvarpi.addVal_pow e
  rw [ha_decomp, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_pow, hmap_uniformizer,
    IsDiscreteValuationRing.addVal_def
      ((u : B) * pi ^ n) u hpi n rfl]
  have hmap_unit :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (u : B)) = 0 := by
    exact IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
      ((u.isUnit : IsUnit (u : B)).map j)
  rw [hmap_unit, zero_add]
  simp [e, nsmul_eq_mul, mul_comm]

omit [FiniteDimensional K L] [IsGalois K L] in
 noncomputable def fixedFieldTopValuationSubringActionHomDVF
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) :
    H →* (target.valuationSubring ≃+* target.valuationSubring) where
  toFun tau := valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq (tau : Gal(L/K))
  map_one' := by
    ext a
    simp
  map_mul' sigma tau := by
    ext a
    simp

 noncomputable def fixedFieldInertiaSubgroupDVF
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) : Subgroup H := by
  letI : MulSemiringAction H target.valuationSubring :=
    MulSemiringAction.compHom (R := target.valuationSubring)
      (fixedFieldTopValuationSubringActionHomDVF
        (base := base) (target := target) huniq H)
  exact target.maximalIdeal.toAddSubgroup.inertia H

variable [Algebra.IsSeparable base.residueField target.residueField]

/-- The zeroth subgroup cut out by the canonical general-DVF depth is the
inertia subgroup for the action of H on the top valuation ring. -/
private theorem depthLowerFiltration_zero_eq_fixedFieldInertiaSubgroupDVF
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] :
    ((ramificationNumberDepthOfUniqueExtension
        (base := base) (target := target) huniq).depthLowerFiltration H).lower 0 =
      fixedFieldInertiaSubgroupDVF
        (base := base) (target := target) huniq H := by
  let : MulSemiringAction H target.valuationSubring :=
    MulSemiringAction.compHom (R := target.valuationSubring)
      (fixedFieldTopValuationSubringActionHomDVF
        (base := base) (target := target) huniq H)
  change
    ((ramificationNumberDepthOfUniqueExtension
        (base := base) (target := target) huniq).depthLowerFiltration H).lower 0 =
      target.maximalIdeal.toAddSubgroup.inertia H
  ext tau
  rw [RamificationTheory.DiscreteValuationField.HerbrandGroupTheory.NonarchimedeanDepth.depthLowerFiltration_lower,
    RamificationTheory.DiscreteValuationField.HerbrandGroupTheory.NonarchimedeanDepth.mem_depthLowerSubgroup_iff]
  change
    (1 : ℕ∞) ≤ intrinsicRamificationNumberOfUniqueExtension
        (base := base) (target := target) huniq (tau : Gal(L/K)) ↔
      ∀ a : target.valuationSubring,
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq (tau : Gal(L/K)) a - a ∈
          target.maximalIdeal
  simpa using
    ((mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
        (base := base) (target := target) huniq 0 (tau : Gal(L/K))).symm.trans
      (mem_lowerRamificationGroup_nat_iff
        (base := base) (target := target) huniq 0 (tau : Gal(L/K))))

/-- Computes a decomposition-group stabilizer from inertia and residue degree
when the induced residue extension is separable. -/
private theorem card_stabilizer_eq_inertia_mul_inertiaDeg
    {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]
    (p : Ideal R) [p.IsPrime] [p.IsMaximal]
    (P : Ideal S) [P.LiesOver p] [P.IsPrime] [P.IsMaximal]
    [Algebra.IsSeparable (R ⧸ p) (S ⧸ P)] :
    Nat.card (MulAction.stabilizer G P) =
      Nat.card (Ideal.inertia G P) * P.inertiaDeg R := by
  let := Localization.AtPrime.algebraOfLiesOver p P
  let : Algebra.IsSeparable p.ResidueField P.ResidueField :=
    Algebra.isSeparable_residueField_iff.mpr
      (inferInstance : Algebra.IsSeparable (R ⧸ p) (S ⧸ P))
  have heq :
      (algebraMap (S ⧸ P) P.ResidueField).comp
          (algebraMap (R ⧸ p) (S ⧸ P)) =
        (algebraMap p.ResidueField P.ResidueField).comp
          (algebraMap (R ⧸ p) p.ResidueField) := by
    ext
    simp [← IsScalarTower.algebraMap_apply]
  let :=
    ((algebraMap (S ⧸ P) P.ResidueField).comp
      (algebraMap (R ⧸ p) (S ⧸ P))).toAlgebra
  have : IsScalarTower (R ⧸ p) (S ⧸ P) P.ResidueField :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower (R ⧸ p) p.ResidueField P.ResidueField :=
    .of_algebraMap_eq' heq
  have : IsGalois p.ResidueField P.ResidueField :=
    { __ := Ideal.IsFractionRing.normal
        G p P p.ResidueField P.ResidueField }
  have : Module.Finite p.ResidueField P.ResidueField :=
    Ideal.IsFractionRing.finite_of_isInvariant
      G p P p.ResidueField P.ResidueField
  have hindex :
      Subgroup.index (Ideal.inertia (MulAction.stabilizer G P) P) =
        Nat.card Gal(P.ResidueField / p.ResidueField) :=
    Nat.card_congr
      (IsFractionRing.stabilizerQuotientInertiaEquiv
        G p P p.ResidueField P.ResidueField).toEquiv
  have hsubgroup :
      (Ideal.inertia G P).subgroupOf (MulAction.stabilizer G P) =
        Ideal.inertia (MulAction.stabilizer G P) P :=
    AddSubgroup.subgroupOf_inertia P.toAddSubgroup
      (MulAction.stabilizer G P)
  have hcardInertia :
      Nat.card (Ideal.inertia (MulAction.stabilizer G P) P) =
        Nat.card (Ideal.inertia G P) := by
    rw [← hsubgroup]
    exact Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe
        (Ideal.inertia_le_stabilizer (M := G) P)).toEquiv
  rw [Ideal.inertiaDeg_eq p P,
    ← IsGalois.card_aut_eq_finrank p.ResidueField P.ResidueField,
    ← hindex]
  calc
    Nat.card (MulAction.stabilizer G P) =
        Nat.card (Ideal.inertia (MulAction.stabilizer G P) P) *
          Subgroup.index (Ideal.inertia (MulAction.stabilizer G P) P) := by
      exact
        (Ideal.inertia
          (MulAction.stabilizer G P) P).card_mul_index.symm
    _ = Nat.card (Ideal.inertia G P) *
          Subgroup.index (Ideal.inertia (MulAction.stabilizer G P) P) := by
      rw [hcardInertia]

/-- Identifies the finite inertia cardinality with the ramification index
without assuming that the base residue field is perfect. -/
private theorem card_inertia_eq_ramificationIdxIn
    {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]
    [IsDomain R] [IsDomain S] [Module.Finite R S] [Module.Flat R S]
    (p : Ideal R) (P : Ideal S) [P.LiesOver p]
    [p.IsPrime] [p.IsMaximal] [P.IsPrime] [P.IsMaximal]
    [Algebra.IsSeparable (R ⧸ p) (S ⧸ P)] :
    Nat.card (Ideal.inertia G P) =
      Ideal.ramificationIdxIn p S := by
  have hstabilizer :=
    card_stabilizer_eq_inertia_mul_inertiaDeg
      (G := G) p P
  have hinertia :
      (p.primesOver S).ncard * Nat.card (Ideal.inertia G P) *
          P.inertiaDeg R =
        Nat.card G := by
    rw [mul_assoc, ← hstabilizer,
      ← Algebra.IsInvariant.orbit_eq_primesOver R S G p P]
    simpa only [Nat.card_prod,
      Nat.card_coe_set_eq] using
      Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G P)
  rw [← Ideal.inertiaDegIn_eq_inertiaDeg p P G] at hinertia
  have htotal :
      (p.primesOver S).ncard *
          (Ideal.ramificationIdxIn p S * Ideal.inertiaDegIn p S) =
        Nat.card G := by
    exact
      Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G
  have hmul :
      (p.primesOver S).ncard *
          (Nat.card (Ideal.inertia G P) * Ideal.inertiaDegIn p S) =
        (p.primesOver S).ncard *
          (Ideal.ramificationIdxIn p S * Ideal.inertiaDegIn p S) := by
    rw [← mul_assoc, hinertia, htotal]
  have hprimeCount : (p.primesOver S).ncard ≠ 0 := by
    grind [Nat.card_pos]
  have hinertiaDegree : Ideal.inertiaDegIn p S ≠ 0 :=
    Ideal.inertiaDegIn_ne_zero G
  have hcancelPrime :=
    Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero hprimeCount) hmul
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero hinertiaDegree) hcancelPrime

/-- The literal ramification index of L/(L^H) is the cardinality of the
zeroth subgroup induced on H by the canonical general-DVF depth. -/
theorem fixedFieldRamificationIndex_eq_card_depthLowerFiltration_zero
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal] :
    fixedFieldRamificationIndex
        (target := target) H =
      Nat.card
        (((ramificationNumberDepthOfUniqueExtension
          (base := base) (target := target) huniq).depthLowerFiltration H).lower 0) := by
  let M := fixedFieldDVF (K := K) H
  let B := fixedFieldValuationSubringDVF (K := K) (target := target) H
  let O := target.valuationSubring
  let j := fixedFieldValuationSubringDVFToTarget
    (K := K) (target := target) H
  let p := IsLocalRing.maximalIdeal B
  let P := target.maximalIdeal
  let : IsDiscreteValuationRing B :=
    fixedFieldValuationSubringDVF_isDiscreteValuationRing
      (base := base) (target := target) huniq H
  let algBM : Algebra B M := B.subtype.toAlgebra
  let : IsFractionRing B M := by
    apply
      isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective
    · intro z
      rcases B.mem_or_inv_mem z with hz | hz
      · exact ⟨⟨z, hz⟩, Or.inl rfl⟩
      · exact ⟨⟨z⁻¹, hz⟩, Or.inr rfl⟩
    · intro a b hab
      exact Subtype.ext hab
  let : Algebra B O := j.toAlgebra
  let algBL : Algebra B L :=
    ((algebraMap O L).comp j).toAlgebra
  let : IsScalarTower B O L := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rfl
  let : IsScalarTower B M L := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rfl
  let : IsScalarTower base.valuationSubring B L := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    rfl
  let : IsScalarTower base.valuationSubring B O := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    apply Subtype.ext
    rfl
  let : Algebra.IsIntegral base.valuationSubring O :=
    target_valuationSubring_isIntegral_of_uniqueExtension
      (base := base) (target := target) huniq
  let : Algebra.IsIntegral base.valuationSubring B :=
    fixedFieldValuationSubringDVF_isIntegral
      (base := base) (target := target) huniq H
  let : Algebra.IsIntegral B O :=
    Algebra.IsIntegral.tower_top base.valuationSubring
  let : IsIntegralClosure O B L := by
    let : IsIntegralClosure O base.valuationSubring L :=
      target_valuationSubring_isIntegralClosure_of_uniqueExtension
        (base := base) (target := target) huniq
    exact IsIntegralClosure.tower_top
      (R := base.valuationSubring) (A := B) (B := L) (C := O)
  let : Module.Finite base.valuationSubring O :=
    target_valuationSubring_moduleFinite_of_uniqueExtension
      (base := base) (target := target) huniq
  let : Module.Finite B O :=
    Module.Finite.of_restrictScalars_finite base.valuationSubring B O
  let : FaithfulSMul B L :=
    FaithfulSMul.of_field_isFractionRing B L M L
  let : Module.IsTorsionFree B L :=
    FaithfulSMul.to_isTorsionFree (R := B) (A := L)
  let : Module.IsTorsionFree B O :=
    IsIntegralClosure.isTorsionFree B L
  let : IsLocalHom (algebraMap B O) := by
    refine ⟨?_⟩
    intro a ha
    exact
      (isUnit_fixedFieldValuationSubringDVFToTarget_iff
        (K := K) (target := target) H a).mp ha
  let : IsLocalHom (algebraMap base.valuationSubring B) := by
    apply (algebraMap_isIntegral_iff.mpr
      (show Algebra.IsIntegral base.valuationSubring B from inferInstance)).isLocalHom
    intro a b hab
    apply Subtype.ext
    apply (algebraMap K M).injective
    exact congrArg Subtype.val hab
  let : MulSemiringAction H O :=
    MulSemiringAction.compHom (R := O)
      (fixedFieldTopValuationSubringActionHomDVF
        (base := base) (target := target) huniq H)
  let : SMulDistribClass H O L :=
    { smul_distrib_smul := by
        intro tau a y
        change (tau : Gal(L/K)) ((a : L) * y) =
          ((tau : Gal(L/K)) (a : L)) * (tau : Gal(L/K)) y
        rw [map_mul] }
  let : IsGaloisGroup H M L := by
    change IsGaloisGroup H
      (FixedPoints.intermediateField H : IntermediateField K L) L
    infer_instance
  let : IsGaloisGroup H B O :=
    IsGaloisGroup.of_isFractionRing H B O M L
  let : P.LiesOver p := inferInstance
  let : Algebra.IsSeparable (IsLocalRing.ResidueField B)
      target.residueField :=
    Algebra.isSeparable_tower_top_of_isSeparable
      base.residueField (IsLocalRing.ResidueField B) target.residueField
  let : Algebra.IsSeparable (B ⧸ p) (O ⧸ P) := by
    change Algebra.IsSeparable (IsLocalRing.ResidueField B)
      target.residueField
    infer_instance
  have hp0 : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field B
  rw [depthLowerFiltration_zero_eq_fixedFieldInertiaSubgroupDVF
    (base := base) (target := target) huniq H]
  change
    Ideal.ramificationIdx' p P =
      Nat.card (P.toAddSubgroup.inertia H)
  symm
  calc
    Nat.card (P.toAddSubgroup.inertia H) =
        Ideal.ramificationIdxIn p O :=
      card_inertia_eq_ramificationIdxIn
        (G := H) p P
    _ = P.ramificationIdx B :=
      Ideal.ramificationIdxIn_eq_ramificationIdx p P H
    _ = Ideal.ramificationIdx' p P :=
      (Ideal.ramificationIdx'_eq_ramificationIdx p P hp0).symm

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.GaloisStabilizer
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# A finite-Galois stabilizer criterion for simple subfields

In a finite Galois extension, if every automorphism fixing `b` also fixes
`a`, then the simple field generated by `a` is contained in the simple field
generated by `b`.
-/

noncomputable section

open scoped IntermediateField

universe u v

namespace RamificationTheory.HilbertRamification
namespace Higher

variable {K : Type u} {M : Type v}
variable [Field K] [Field M] [Algebra K M]

/-- A pointwise stabilizer inclusion gives the reverse inclusion between
the corresponding simple intermediate fields. -/
theorem adjoin_le_adjoin_of_forall_fixed_imp_fixed
    [FiniteDimensional K M] [IsGalois K M]
    (a b : M)
    (hfixed :
      ∀ σ : Gal(M / K), σ b = b → σ a = a) :
    K⟮a⟯ ≤ K⟮b⟯ := by
  rw [← IsGalois.fixedField_fixingSubgroup K⟮b⟯,
    IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  refine
    (IntermediateField.mem_fixedField_iff K⟮b⟯.fixingSubgroup a).2 ?_
  intro σ hσ
  exact hfixed σ
    (hσ ⟨b, IntermediateField.mem_adjoin_simple_self K b⟩)

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.CompositumUnramified
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Unramifiedness in a compositum

This file contains reusable criteria for proving that a prime in a number
field compositum is unramified from the inertia groups of its two factors.
-/

noncomputable section

namespace HilbertRamification.Dedekind

open NumberField
open scoped NumberField

attribute [local instance] Ideal.Quotient.field

/-- If two normal intermediate fields generate a number-field extension
and the inertia of a prime restricts trivially to both, then the original
inertia group is trivial.  The base field is arbitrary; in particular this
applies to the Kummer composita used in the global existence theorem. -/
theorem inertiaGroup_eq_bot_of_restrictNormal_of_sup_eq_top
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (A B : IntermediateField K M) [Normal K A] [Normal K B]
    (Q : Ideal (𝓞 M))
    (hsup : A ⊔ B = ⊤)
    (hIA :
      inertiaGroup (Q.under (𝓞 A)) Gal(A/K) = ⊥)
    (hIB :
      inertiaGroup (Q.under (𝓞 B)) Gal(B/K) = ⊥) :
    inertiaGroup Q Gal(M/K) = ⊥ := by
  let rA : Gal(M/K) →* Gal(A/K) :=
    AlgEquiv.restrictNormalHom A
  let rB : Gal(M/K) →* Gal(B/K) :=
    AlgEquiv.restrictNormalHom B
  apply le_antisymm
  · intro σ hσ
    have hσA :
        rA σ ∈ inertiaGroup (Q.under (𝓞 A)) Gal(A/K) := by
      rw [mem_inertiaGroup_iff]
      intro x
      change algebraMap (𝓞 A) (𝓞 M) (rA σ • x - x) ∈ Q
      rw [map_sub]
      have hcompat :
          algebraMap (𝓞 A) (𝓞 M) (rA σ • x) =
            σ • algebraMap (𝓞 A) (𝓞 M) x := by
        apply RingOfIntegers.coe_injective
        change algebraMap A M (σ.restrictNormal A x.1) =
          σ (algebraMap A M x.1)
        exact AlgEquiv.restrictNormal_commutes σ A x.1
      rw [hcompat]
      exact (mem_inertiaGroup_iff.mp hσ)
        (algebraMap (𝓞 A) (𝓞 M) x)
    have hσB :
        rB σ ∈ inertiaGroup (Q.under (𝓞 B)) Gal(B/K) := by
      rw [mem_inertiaGroup_iff]
      intro x
      change algebraMap (𝓞 B) (𝓞 M) (rB σ • x - x) ∈ Q
      rw [map_sub]
      have hcompat :
          algebraMap (𝓞 B) (𝓞 M) (rB σ • x) =
            σ • algebraMap (𝓞 B) (𝓞 M) x := by
        apply RingOfIntegers.coe_injective
        change algebraMap B M (σ.restrictNormal B x.1) =
          σ (algebraMap B M x.1)
        exact AlgEquiv.restrictNormal_commutes σ B x.1
      rw [hcompat]
      exact (mem_inertiaGroup_iff.mp hσ)
        (algebraMap (𝓞 B) (𝓞 M) x)
    have hAone : rA σ = 1 := by
      rw [← Subgroup.mem_bot, ← hIA]
      exact hσA
    have hBone : rB σ = 1 := by
      rw [← Subgroup.mem_bot, ← hIB]
      exact hσB
    have hmemA : σ ∈ A.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      calc
        σ x = algebraMap A M ((rA σ) ⟨x, hx⟩) := by
          change σ x =
            algebraMap A M ((σ.restrictNormal A) ⟨x, hx⟩)
          exact (AlgEquiv.restrictNormal_commutes σ A ⟨x, hx⟩).symm
        _ = algebraMap A M ((1 : Gal(A/K)) ⟨x, hx⟩) :=
          congrArg (fun τ : Gal(A/K) ↦ algebraMap A M (τ ⟨x, hx⟩)) hAone
        _ = x := rfl
    have hmemB : σ ∈ B.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      calc
        σ x = algebraMap B M ((rB σ) ⟨x, hx⟩) := by
          change σ x =
            algebraMap B M ((σ.restrictNormal B) ⟨x, hx⟩)
          exact (AlgEquiv.restrictNormal_commutes σ B ⟨x, hx⟩).symm
        _ = algebraMap B M ((1 : Gal(B/K)) ⟨x, hx⟩) :=
          congrArg (fun τ : Gal(B/K) ↦ algebraMap B M (τ ⟨x, hx⟩)) hBone
        _ = x := rfl
    have hmem : σ ∈ (A ⊔ B).fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_sup]
      exact ⟨hmemA, hmemB⟩
    simpa [hsup] using hmem
  · exact bot_le

/-- If a finite family of normal simple intermediate fields generates a
finite Galois number-field extension and the inertia at a prime restricts
trivially to every member of the family, then the inertia of the full
extension is trivial.  This is the finite-radical form of the compositum
argument used for the full `S`-unit Kummer extension. -/
theorem inertiaGroup_eq_bot_of_finset_adjoin_eq_top
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (T : Finset M)
    (Q : Ideal (𝓞 M))
    (hnormal :
      ∀ x : M, x ∈ T →
        Normal K (IntermediateField.adjoin K {x}))
    (hI :
      ∀ (x : M) (_ : x ∈ T),
        inertiaGroup
            (Q.under
              (𝓞 (IntermediateField.adjoin K {x})))
            Gal((IntermediateField.adjoin K {x})/K) =
          ⊥)
    (hadjoin :
      IntermediateField.adjoin K (T : Set M) = ⊤) :
    inertiaGroup Q Gal(M/K) = ⊥ := by
  apply le_antisymm
  · intro sigma hsigma
    have hfix :
        ∀ x : M, x ∈ T → sigma x = x := by
      intro x hx
      let B : IntermediateField K M :=
        IntermediateField.adjoin K {x}
      let : Normal K B := hnormal x hx
      let rB : Gal(M/K) →* Gal(B/K) :=
        AlgEquiv.restrictNormalHom B
      have hsigmaB :
          rB sigma ∈
            inertiaGroup (Q.under (𝓞 B)) Gal(B/K) := by
        rw [mem_inertiaGroup_iff]
        intro y
        change
          algebraMap (𝓞 B) (𝓞 M)
              (rB sigma • y - y) ∈ Q
        rw [map_sub]
        have hcompat :
            algebraMap (𝓞 B) (𝓞 M) (rB sigma • y) =
              sigma • algebraMap (𝓞 B) (𝓞 M) y := by
          apply RingOfIntegers.coe_injective
          change
            algebraMap B M
                (sigma.restrictNormal B y.1) =
              sigma (algebraMap B M y.1)
          exact
            AlgEquiv.restrictNormal_commutes sigma B y.1
        rw [hcompat]
        exact
          (mem_inertiaGroup_iff.mp hsigma)
            (algebraMap (𝓞 B) (𝓞 M) y)
      have hsigmaBone : rB sigma = 1 := by
        rw [← Subgroup.mem_bot, ← hI x hx]
        exact hsigmaB
      have hxB : x ∈ B :=
        IntermediateField.subset_adjoin K {x}
          (Set.mem_singleton x)
      calc
        sigma x =
            algebraMap B M
              ((rB sigma) ⟨x, hxB⟩) := by
          change
            sigma x =
              algebraMap B M
                (sigma.restrictNormal B ⟨x, hxB⟩)
          exact
            (AlgEquiv.restrictNormal_commutes
              sigma B ⟨x, hxB⟩).symm
        _ =
            algebraMap B M
              ((1 : Gal(B/K)) ⟨x, hxB⟩) :=
          congrArg
            (fun tau : Gal(B/K) =>
              algebraMap B M (tau ⟨x, hxB⟩))
            hsigmaBone
        _ = x := rfl
    have hmem :
        sigma ∈
          (IntermediateField.adjoin K
            (T : Set M)).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
          exact hfix x hx
      | algebraMap a =>
          exact sigma.commutes a
      | add x y hx hy ihx ihy =>
          rw [map_add, ihx, ihy]
      | inv x hx ihx =>
          rw [map_inv₀, ihx]
      | mul x y hx hy ihx ihy =>
          rw [map_mul, ihx, ihy]
    simpa [hadjoin] using hmem
  · exact bot_le

/-- For a finite Galois extension of number fields, ramification index
one at a prime forces the corresponding inertia group to be trivial.
The residue extension is separable because the residue field of a number
field is finite. -/
theorem inertiaGroup_eq_bot_of_ramificationIdx_eq_one
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (p : Ideal (𝓞 K)) (P : Ideal (𝓞 M))
    [p.IsPrime] [P.IsPrime] [P.IsMaximal] [P.LiesOver p]
    (hp0 : p ≠ ⊥)
    (he : P.ramificationIdx (𝓞 K) = 1) :
    inertiaGroup P Gal(M/K) = ⊥ := by
  let : p.IsMaximal :=
    (inferInstance : p.IsPrime).isMaximal hp0
  let : Finite ((𝓞 K) ⧸ p) :=
    Ideal.finiteQuotientOfFreeOfNeBot p hp0
  let : PerfectField ((𝓞 K) ⧸ p) :=
    PerfectField.ofFinite
  let : Algebra.IsSeparable
      ((𝓞 K) ⧸ p) ((𝓞 M) ⧸ P) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  rw [← Subgroup.card_eq_one,
    inertia_card_eq_ramificationIdx
      (A := 𝓞 K) (B := 𝓞 M) p P Gal(M/K) hp0]
  exact he

/-- Algebraic unramifiedness at a prime of a finite Galois number-field
extension forces the corresponding inertia group to be trivial. -/
theorem inertiaGroup_eq_bot_of_isUnramifiedAt
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.IsMaximal]
    (hunram : Algebra.IsUnramifiedAt (𝓞 K) P) :
    inertiaGroup P Gal(M/K) = ⊥ := by
  let p : Ideal (𝓞 K) := P.under (𝓞 K)
  let : p.IsPrime := inferInstance
  let : P.LiesOver p := ⟨rfl⟩
  have hP0 : P ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := P) inferInstance (RingOfIntegers.not_isField M)
  have hp0 : p ≠ ⊥ :=
    Ideal.under_ne_bot (𝓞 K) hP0
  let : Algebra.IsUnramifiedAt (𝓞 K) P := hunram
  apply inertiaGroup_eq_bot_of_ramificationIdx_eq_one
    (K := K) (M := M) p P hp0
  exact Ideal.ramificationIdx_eq_one P (𝓞 K)

/-- Trivial inertia at a prime of a finite Galois number-field
extension gives algebraic unramifiedness at that prime. -/
theorem isUnramifiedAt_of_inertiaGroup_eq_bot
    {K M : Type*}
    [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.IsMaximal]
    (hI : inertiaGroup P Gal(M/K) = ⊥) :
    Algebra.IsUnramifiedAt (𝓞 K) P := by
  let p : Ideal (𝓞 K) := P.under (𝓞 K)
  let : p.IsPrime := inferInstance
  let : P.LiesOver p := ⟨rfl⟩
  have hP0 : P ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := P) inferInstance (RingOfIntegers.not_isField M)
  have hp0 : p ≠ ⊥ :=
    Ideal.under_ne_bot (𝓞 K) hP0
  let : p.IsMaximal :=
    (inferInstance : p.IsPrime).isMaximal hp0
  let : Finite ((𝓞 K) ⧸ p) :=
    Ideal.finiteQuotientOfFreeOfNeBot p hp0
  let : PerfectField ((𝓞 K) ⧸ p) :=
    PerfectField.ofFinite
  let : Algebra.IsSeparable
      ((𝓞 K) ⧸ p) ((𝓞 M) ⧸ P) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have he :
      P.ramificationIdx (𝓞 K) = 1 := by
    rw [← inertia_card_eq_ramificationIdx
      (A := 𝓞 K) (B := 𝓞 M)
      p P Gal(M/K) hp0, hI]
    simp
  exact Ideal.ramificationIdx_eq_one_iff.mp he

/-- In the rational-base case, ramification index one forces the
corresponding inertia group to be trivial. -/
theorem inertiaGroup_eq_bot_of_ramificationIdx_eq_one_int
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Ideal ℤ) (P : Ideal (𝓞 K))
    [p.IsPrime] [P.IsPrime] [P.IsMaximal] [P.LiesOver p]
    (hp0 : p ≠ ⊥)
    (he : P.ramificationIdx ℤ = 1) :
    inertiaGroup P Gal(K/ℚ) = ⊥ := by
  let : p.IsMaximal :=
    (inferInstance : p.IsPrime).isMaximal hp0
  let : Finite (ℤ ⧸ p) :=
    Ideal.finiteQuotientOfFreeOfNeBot p hp0
  let : PerfectField (ℤ ⧸ p) := PerfectField.ofFinite
  let : Algebra.IsSeparable (ℤ ⧸ p) ((𝓞 K) ⧸ P) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  rw [← Subgroup.card_eq_one,
    inertia_card_eq_ramificationIdx
      (A := ℤ) (B := 𝓞 K) p P Gal(K/ℚ) hp0]
  exact he

/-- Trivial rational inertia gives unramifiedness at the chosen finite
prime. -/
theorem isUnramifiedAt_int_of_inertiaGroup_eq_bot
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.IsMaximal]
    (hI : inertiaGroup P Gal(K/ℚ) = ⊥) :
    Algebra.IsUnramifiedAt ℤ P := by
  let p : Ideal ℤ := P.under ℤ
  let : p.IsPrime := inferInstance
  let : P.LiesOver p := ⟨rfl⟩
  have hP0 : P ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := P) inferInstance (RingOfIntegers.not_isField K)
  have hp0 : p ≠ ⊥ := Ideal.under_ne_bot ℤ hP0
  let : p.IsMaximal :=
    (inferInstance : p.IsPrime).isMaximal hp0
  let : Finite (ℤ ⧸ p) :=
    Ideal.finiteQuotientOfFreeOfNeBot p hp0
  let : PerfectField (ℤ ⧸ p) := PerfectField.ofFinite
  let : Algebra.IsSeparable (ℤ ⧸ p) ((𝓞 K) ⧸ P) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have he :
      P.ramificationIdx ℤ = 1 := by
    rw [← inertia_card_eq_ramificationIdx
      (A := ℤ) (B := 𝓞 K) p P Gal(K/ℚ) hp0, hI]
    simp
  exact Ideal.ramificationIdx_eq_one_iff.mp he

end HilbertRamification.Dedekind

end

end
