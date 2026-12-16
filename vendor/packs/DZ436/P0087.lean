-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0083
public import DZ436.P0058
public import DZ436.P0059
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Group.Submonoid.Units
public import DZ436.P0042

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.FinitePlaceCompletion
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Finite-place completion maps for relative tensor factors

This module compares the absolute-value and adic-completion models at finite
places and records how the resulting maps preserve norms and integrality.
-/

open scoped NumberField TensorProduct NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- The canonical dense map from the absolute-value model at a finite
place to mathlib's adic-completion model, universe-polymorphic in the
number field. -/
noncomputable def relativeFinitePlaceCompletionBaseMap
    (w : HeightOneSpectrum (𝓞 K)) :
    WithAbs (NumberField.HeightOneSpectrum.adicAbv K w) →+*
      w.adicCompletion K :=
  (FinitePlace.embedding w).comp
    (WithAbs.equiv
      (NumberField.HeightOneSpectrum.adicAbv K w)).toRingHom

/-- These lemmas record the canonical map and equivalence interfaces for the finite-place model. -/

@[simp]
theorem relativeFinitePlaceCompletionBaseMap_apply
    (w : HeightOneSpectrum (𝓞 K))
    (x : WithAbs
      (NumberField.HeightOneSpectrum.adicAbv K w)) :
    relativeFinitePlaceCompletionBaseMap w x =
      FinitePlace.embedding w
        (WithAbs.equiv
          (NumberField.HeightOneSpectrum.adicAbv K w) x) :=
  rfl

/-- The canonical finite-place map preserves norms. -/
theorem relativeFinitePlaceCompletionBaseMap_norm
    (w : HeightOneSpectrum (𝓞 K))
    (x : WithAbs
      (NumberField.HeightOneSpectrum.adicAbv K w)) :
    ‖relativeFinitePlaceCompletionBaseMap w x‖ = ‖x‖ := by
  rw [relativeFinitePlaceCompletionBaseMap_apply,
    FinitePlace.norm_embedding]
  rfl

/-- The canonical finite-place map is an isometry. -/
theorem relativeFinitePlaceCompletionBaseMap_isometry
    (w : HeightOneSpectrum (𝓞 K)) :
    Isometry (relativeFinitePlaceCompletionBaseMap w) :=
  AddMonoidHomClass.isometry_of_norm _
    (relativeFinitePlaceCompletionBaseMap_norm w)

/-- Extension of the preceding dense map to the completion. -/
noncomputable def relativeFinitePlaceCompletionRingHom
    (w : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K w).Completion →+*
      w.adicCompletion K :=
  (UniformSpace.Completion.extensionHom
    (relativeFinitePlaceCompletionBaseMap w)
    (relativeFinitePlaceCompletionBaseMap_isometry w).continuous).comp
      AbsoluteValue.Completion.toCompletion

/-- Coercion, isometry, and surjectivity facts for the canonical ring homomorphism. -/

@[simp]
theorem relativeFinitePlaceCompletionRingHom_coe
    (w : HeightOneSpectrum (𝓞 K))
    (x : WithAbs
      (NumberField.HeightOneSpectrum.adicAbv K w)) :
    relativeFinitePlaceCompletionRingHom w
        (x :
          (NumberField.HeightOneSpectrum.adicAbv K w).Completion) =
      relativeFinitePlaceCompletionBaseMap w x := by
  rw [relativeFinitePlaceCompletionRingHom, RingHom.comp_apply,
    AbsoluteValue.Completion.toCompletion_coe]
  exact UniformSpace.Completion.extensionHom_coe
    (relativeFinitePlaceCompletionBaseMap w)
    (relativeFinitePlaceCompletionBaseMap_isometry w).continuous x

/-- The canonical finite-place ring homomorphism is an isometry. -/
theorem relativeFinitePlaceCompletionRingHom_isometry
    (w : HeightOneSpectrum (𝓞 K)) :
    Isometry (relativeFinitePlaceCompletionRingHom w) :=
  (relativeFinitePlaceCompletionBaseMap_isometry w).completion_extension.comp
    (AbsoluteValue.Completion.isometry_toCompletion (NumberField.HeightOneSpectrum.adicAbv K w))

/-- The canonical finite-place ring homomorphism is surjective. -/
theorem relativeFinitePlaceCompletionRingHom_surjective
    (w : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective
      (relativeFinitePlaceCompletionRingHom w) := by
  let f := relativeFinitePlaceCompletionRingHom w
  have hrangeClosed : IsClosed (Set.range f) :=
    (relativeFinitePlaceCompletionRingHom_isometry w).isClosedEmbedding.isClosed_range
  have hdense :
      DenseRange (algebraMap K (w.adicCompletion K)) :=
    w.denseRange_algebraMap K
  have hrange :
      Set.range (algebraMap K (w.adicCompletion K)) ⊆
        Set.range f := by
    rintro _ ⟨x, rfl⟩
    let x' : WithAbs
        (NumberField.HeightOneSpectrum.adicAbv K w) :=
      (WithAbs.equiv
        (NumberField.HeightOneSpectrum.adicAbv K w)).symm x
    refine
      ⟨(x' :
          (NumberField.HeightOneSpectrum.adicAbv K w).Completion),
        ?_⟩
    rw [relativeFinitePlaceCompletionRingHom_coe]
    rfl
  intro x
  have hx :
      x ∈ closure
        (Set.range (algebraMap K (w.adicCompletion K))) := by
    rw [hdense.closure_range]
    trivial
  exact closure_minimal hrange hrangeClosed hx

/-- Canonical ring equivalence between the two models of `K_w`. -/
noncomputable def relativeFinitePlaceCompletionRingEquiv
    (w : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K w).Completion ≃+*
      w.adicCompletion K :=
  RingEquiv.ofBijective
    (relativeFinitePlaceCompletionRingHom w)
    ⟨(relativeFinitePlaceCompletionRingHom_isometry w).injective,
      relativeFinitePlaceCompletionRingHom_surjective w⟩

/-- The same comparison as a `K`-algebra equivalence. -/
noncomputable def relativeFinitePlaceCompletionAlgEquiv
    (w : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K w).Completion ≃ₐ[K]
      w.adicCompletion K where
  __ := relativeFinitePlaceCompletionRingEquiv w
  commutes' x := by
    change relativeFinitePlaceCompletionRingHom w
        (AbsoluteValue.toCompletion (NumberField.HeightOneSpectrum.adicAbv K w) x) =
      algebraMap K (w.adicCompletion K) x
    rw [AbsoluteValue.toCompletion_apply, relativeFinitePlaceCompletionRingHom_coe]
    rfl

/-- Base change in the first tensor factor, now without a universe
restriction. -/
noncomputable def relativeFinitePlaceLocalTensorAlgEquiv
    (w : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K w).Completion ⊗[K] L
        ≃ₐ[K]
      w.adicCompletion K ⊗[K] L :=
  Algebra.TensorProduct.congr
    (relativeFinitePlaceCompletionAlgEquiv w)
    (AlgEquiv.refl : L ≃ₐ[K] L)

/-- Membership in the concrete finite-place valuation ring implies the
usual norm bound. -/
theorem norm_le_one_of_mem_adicCompletionIntegers
    (w : HeightOneSpectrum (𝓞 K))
    {x : w.adicCompletion K}
    (hx : x ∈ w.adicCompletionIntegers K) :
    ‖x‖ ≤ 1 := by
  rw [FinitePlace.norm_def]
  exact_mod_cast
    (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).2 hx

/-- The concrete adic completion integers are exactly the elements of
norm at most one. -/
theorem mem_adicCompletionIntegers_of_norm_le_one
    (w : HeightOneSpectrum (𝓞 K))
    {x : w.adicCompletion K}
    (hx : ‖x‖ ≤ 1) :
    x ∈ w.adicCompletionIntegers K := by
  rw [FinitePlace.norm_def] at hx
  exact_mod_cast
    (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).1 hx

/-- The inverse of the universe-polymorphic completion comparison is
also an isometry. -/
theorem relativeFinitePlaceCompletionAlgEquiv_symm_norm
    (w : HeightOneSpectrum (𝓞 K))
    (x : w.adicCompletion K) :
    ‖(relativeFinitePlaceCompletionAlgEquiv w).symm x‖ =
      ‖x‖ := by
  let y :=
    (relativeFinitePlaceCompletionAlgEquiv w).symm x
  have h :=
    (relativeFinitePlaceCompletionRingHom_isometry w).norm_map_of_map_zero
      (map_zero
        (relativeFinitePlaceCompletionRingHom w)) y
  have hy :
      relativeFinitePlaceCompletionRingHom w y = x := by
    change
      relativeFinitePlaceCompletionAlgEquiv w y = x
    exact
      (relativeFinitePlaceCompletionAlgEquiv w).apply_symm_apply x
  rw [hy] at h
  exact h.symm

/-- Cramer's rule over an integrally closed base: coordinates are
integral once the trace matrix, the trace vector, and the inverse
discriminant are integral. -/
theorem basis_coord_isIntegral_of_integral_traces
    {R A B ι : Type*}
    [CommRing R] [Field A] [CommRing B]
    [Algebra R A] [Algebra A B]
    [Fintype ι] [DecidableEq ι]
    [Module.Free A B] [Module.Finite A B]
    (b : Module.Basis ι A B)
    {x : B}
    (hM : ∀ j k, IsIntegral R
      (Algebra.trace A B (b j * b k)))
    (ht : ∀ j, IsIntegral R
      (Algebra.trace A B (x * b j)))
    (hdiscInv : IsIntegral R (Algebra.discr A b)⁻¹)
    (hdiscne : Algebra.discr A b ≠ 0)
    (i : ι) :
    IsIntegral R (b.equivFun x i) := by
  let M : Matrix ι ι A := Algebra.traceMatrix A b
  let c : ι → A := b.equivFun x
  let t : ι → A := fun j => Algebra.trace A B (x * b j)
  have hM' : ∀ j k, IsIntegral R (M j k) := by
    intro j k
    exact hM j k
  have ht' : ∀ j, IsIntegral R (t j) := by
    intro j
    exact ht j
  have hcramer : IsIntegral R (M.cramer t i) := by
    rw [Matrix.cramer_apply]
    apply IsIntegral.det
    intro j k
    by_cases hki : k = i
    · simpa [Matrix.updateCol_apply, hki] using ht' j
    · simpa [Matrix.updateCol_apply, hki] using hM' j k
  have hmul : M.mulVec c = t :=
    Algebra.traceMatrix_of_basis_mulVec b x
  have hcramerEq : M.det • c = M.cramer t := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hmul,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcoord :
      Algebra.discr A b * c i = M.cramer t i := by
    have hi := congrFun hcramerEq i
    simpa [M, Algebra.discr_def, Pi.smul_apply] using hi
  have hcEq :
      c i = (Algebra.discr A b)⁻¹ * M.cramer t i := by
    rw [← hcoord, ← mul_assoc, inv_mul_cancel₀ hdiscne, one_mul]
  change IsIntegral R (c i)
  rw [hcEq]
  exact hdiscInv.mul hcramer

omit [NumberField L] in
/-- The trace matrix of the tensor-product basis is obtained from the
original trace matrix by scalar extension. -/
theorem trace_tensorProduct_basis_mul
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K L)
    (A : Type*) [Field A] [Algebra K A]
    (i j : ι) :
    Algebra.trace A (A ⊗[K] L)
        ((Algebra.TensorProduct.basis A b i) *
          (Algebra.TensorProduct.basis A b j)) =
      algebraMap K A (Algebra.trace K L (b i * b j)) := by
  simp only [Algebra.TensorProduct.basis_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  change LinearMap.trace A (A ⊗[K] L)
      (Algebra.lmul A (A ⊗[K] L) (1 ⊗ₜ[K] (b i * b j))) =
    _
  rw [← Algebra.baseChange_lmul]
  exact LinearMap.trace_baseChange (Algebra.lmul K L (b i * b j)) A

omit [NumberField L] in
/-- Discriminants of tensor-product bases commute with scalar
extension. -/
theorem discr_tensorProduct_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L)
    (A : Type*) [Field A] [Algebra K A] :
    Algebra.discr A (Algebra.TensorProduct.basis A b) =
      algebraMap K A (Algebra.discr K b) := by
  rw [Algebra.discr_def, Algebra.discr_def]
  rw [(algebraMap K A).map_det]
  congr 1
  ext i j
  exact trace_tensorProduct_basis_mul b A i j

omit [NumberField K] [NumberField L] in
/-- Trace in the canonical local tensor algebra preserves integrality
when all completed-field components are integral. -/
theorem isIntegral_trace_tensor_of_components
    [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ)
    (hvK : IsNonarchimedean (vK : K → ℝ))
    (hvK0 : vK.IsNontrivial)
    (x : vK.Completion ⊗[K] L)
    (hx : ∀ w : AbsoluteValueExtension vK L,
      completionTensorDecomposition_left
          (K := K) (L := L) vK hvK0 x w ∈
        absoluteValueCompletionIntegers w.1
          (absoluteValueExtension_isNonarchimedean vK hvK w)) :
    IsIntegral (absoluteValueCompletionIntegers vK hvK)
      (Algebra.trace vK.Completion
        (vK.Completion ⊗[K] L) x) := by
  classical
  let : Fintype (AbsoluteValueExtension vK L) :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK0
  let : ∀ w : AbsoluteValueExtension vK L,
      Algebra vK.Completion w.1.Completion :=
    fun w => AbsoluteValue.completionAlgebra vK w.1 w.2
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion w.1.Completion :=
    fun w => completionModuleFinite vK hvK0 w
  let : ∀ w : AbsoluteValueExtension vK L,
      Module.Free vK.Completion w.1.Completion :=
    fun w => Module.Free.of_divisionRing
      vK.Completion w.1.Completion
  let y :
      ∀ w : AbsoluteValueExtension vK L, w.1.Completion :=
    completionTensorDecomposition_left
      (K := K) (L := L) vK hvK0 x
  have hy :
      ∀ w : AbsoluteValueExtension vK L,
        IsIntegral (absoluteValueCompletionIntegers vK hvK) (y w) := by
    intro w
    exact isIntegral_over_baseCompletionIntegers_of_mem
      (K := K) (L := L) vK hvK hvK0 w (hx w)
  have hsum :
      IsIntegral (absoluteValueCompletionIntegers vK hvK)
        (∑ w : AbsoluteValueExtension vK L,
          Algebra.trace vK.Completion w.1.Completion (y w)) := by
    apply IsIntegral.sum
    intro w _
    exact Algebra.isIntegral_trace (hy w)
  rw [← ValuationTheory.Completion.algebra_trace_pi_apply
    (fun w : AbsoluteValueExtension vK L => w.1.Completion) y] at hsum
  rw [Algebra.trace_eq_of_algEquiv
    (completionTensorDecomposition_left
      (K := K) (L := L) vK hvK0) x] at hsum
  exact hsum

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.LocalTensorDecomposition
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Integral comparison for local tensor decompositions

This module identifies integrality and units in a finite-place tensor factor
with the corresponding componentwise conditions in the completions above that
place.
-/

open scoped NumberField TensorProduct NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

section LocalTensorDecompositionIntegralComparison

/-- The component of the concrete finite tensor factor in a completion
above `w`, obtained from the canonical local tensor equivalence. -/
noncomputable def finitePlaceLocalTensorDecompositionComponent
    (w : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K w) L)
    (x : w.adicCompletion K ⊗[K] L) :
    wL.1.Completion := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K w
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial w
  letI : ∀ u : AbsoluteValueExtension vK L,
      Algebra vK.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra vK u.1 u.2
  exact
    completionTensorDecomposition_left
      (K := K) (L := L) vK hvK
      ((relativeFinitePlaceLocalTensorAlgEquiv
        (K := K) (L := L) w).symm x) wL

/-- Integrality in the actual product of completion valuation rings
on the local tensor-product side. -/
def RelativeLocalTensorDecompositionIntegralAt
    (w : HeightOneSpectrum (𝓞 K))
    (x : w.adicCompletion K ⊗[K] L) : Prop :=
  ∀ wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K w) L,
    finitePlaceLocalTensorDecompositionComponent
        (K := K) (L := L) w wL x ∈
      absoluteValueCompletionIntegers wL.1
        (absoluteValueExtension_isNonarchimedean
          (NumberField.HeightOneSpectrum.adicAbv K w)
          (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
            K w) wL)

/-- A tensor unit is valuation-integral when every completion
component of it and of its inverse is in the corresponding valuation
ring. -/
def RelativeLocalTensorDecompositionIntegralUnitAt
    (w : HeightOneSpectrum (𝓞 K))
    (x : (w.adicCompletion K ⊗[K] L)ˣ) : Prop :=
  RelativeLocalTensorDecompositionIntegralAt
      (K := K) (L := L) w
      (x : w.adicCompletion K ⊗[K] L) ∧
    RelativeLocalTensorDecompositionIntegralAt
      (K := K) (L := L) w
      ((x⁻¹ : (w.adicCompletion K ⊗[K] L)ˣ) :
        w.adicCompletion K ⊗[K] L)

/-- The discriminant of the globally integral scaled relative basis,
viewed as an algebraic integer of the base field. -/
noncomputable def scaledRelativeBasisDiscriminantInteger :
    𝓞 K :=
  ⟨Algebra.discr K
      (scaledRelativeExtensionBasis (K := K) (L := L)),
    Algebra.discr_isIntegral K fun i =>
      scaledRelativeExtensionBasis_isIntegral
        (K := K) (L := L) i⟩

/-- Coercion and nonvanishing properties of the discriminant control element. -/

@[simp]
theorem scaledRelativeBasisDiscriminantInteger_coe :
    (scaledRelativeBasisDiscriminantInteger
        (K := K) (L := L) : K) =
      Algebra.discr K
        (scaledRelativeExtensionBasis (K := K) (L := L)) :=
  rfl

/-- The discriminant control integer is nonzero. -/
theorem scaledRelativeBasisDiscriminantInteger_ne_zero :
    scaledRelativeBasisDiscriminantInteger
      (K := K) (L := L) ≠ 0 := by
  intro h
  apply Algebra.discr_not_zero_of_basis K
    (scaledRelativeExtensionBasis (K := K) (L := L))
  exact congrArg (fun x : 𝓞 K => (x : K)) h

/-- The principal discriminant ideal of the scaled relative basis. -/
noncomputable def scaledRelativeBasisDiscriminantIdeal :
    Ideal (𝓞 K) :=
  Ideal.span
    ({(scaledRelativeBasisDiscriminantInteger (K := K) (L := L))} : Set (𝓞 K))

/-- The discriminant control ideal is nontrivial. -/
theorem scaledRelativeBasisDiscriminantIdeal_ne_bot :
    scaledRelativeBasisDiscriminantIdeal
      (K := K) (L := L) ≠ ⊥ := by
  rw [scaledRelativeBasisDiscriminantIdeal,
    ne_eq, Ideal.span_singleton_eq_bot]
  exact scaledRelativeBasisDiscriminantInteger_ne_zero
    (K := K) (L := L)

/-- Finite set of places at which the scaled relative basis has
nonunit discriminant. -/
noncomputable def scaledRelativeBasisDiscriminantBadPlaces :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors
    (scaledRelativeBasisDiscriminantIdeal_ne_bot
      (K := K) (L := L))).toFinset

/-- Membership in the discriminant bad-place set is ideal membership. -/

@[simp]
theorem mem_scaledRelativeBasisDiscriminantBadPlaces_iff
    (w : HeightOneSpectrum (𝓞 K)) :
    w ∈ scaledRelativeBasisDiscriminantBadPlaces
        (K := K) (L := L) ↔
      w.asIdeal ∣
        scaledRelativeBasisDiscriminantIdeal
          (K := K) (L := L) :=
  Set.Finite.mem_toFinset
    (Ideal.finite_factors
      (scaledRelativeBasisDiscriminantIdeal_ne_bot
        (K := K) (L := L)))

/-- Outside the discriminant bad places, the control integer avoids the prime. -/
theorem scaledRelativeBasisDiscriminantInteger_not_mem_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ scaledRelativeBasisDiscriminantBadPlaces
      (K := K) (L := L)) :
    scaledRelativeBasisDiscriminantInteger
        (K := K) (L := L) ∉ w.asIdeal := by
  intro hmem
  apply hw
  rw [mem_scaledRelativeBasisDiscriminantBadPlaces_iff,
    scaledRelativeBasisDiscriminantIdeal,
    Ideal.dvd_span_singleton]
  exact hmem

/-- Outside the discriminant bad places, its adic absolute value is one. -/
theorem adicAbv_scaledRelativeBasisDiscriminant_eq_one_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ scaledRelativeBasisDiscriminantBadPlaces
      (K := K) (L := L)) :
    NumberField.HeightOneSpectrum.adicAbv K w
        (Algebra.discr K
          (scaledRelativeExtensionBasis (K := K) (L := L))) = 1 := by
  have hnorm :
      ‖FinitePlace.embedding (K := K) w
        (scaledRelativeBasisDiscriminantInteger
          (K := K) (L := L))‖ = 1 :=
    (FinitePlace.norm_eq_one_iff_notMem
      (R := 𝓞 K) K w
      (scaledRelativeBasisDiscriminantInteger
        (K := K) (L := L))).2
      (scaledRelativeBasisDiscriminantInteger_not_mem_of_notMem
        (K := K) (L := L) w hw)
  exact (FinitePlace.norm_embedding w
    (scaledRelativeBasisDiscriminantInteger (K := K) (L := L) : K)).symm.trans hnorm

/-- The finite set controlling both the integral lattice and the
inverse discriminant needed for the Cramer-rule converse. -/
noncomputable def integralTensorComparisonBadPlaces :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact
    integralTensorBadPlaces (K := K) (L := L) ∪
      scaledRelativeBasisDiscriminantBadPlaces
        (K := K) (L := L)

/-- Membership in the combined comparison bad-place set is componentwise. -/

@[simp]
theorem mem_integralTensorComparisonBadPlaces_iff
    (w : HeightOneSpectrum (𝓞 K)) :
    w ∈ integralTensorComparisonBadPlaces
        (K := K) (L := L) ↔
      w ∈ integralTensorBadPlaces (K := K) (L := L) ∨
        w ∈ scaledRelativeBasisDiscriminantBadPlaces
          (K := K) (L := L) := by
  simp [integralTensorComparisonBadPlaces]

omit [NumberField L] in
/-- The local tensor-decomposition component of a pure tensor has the expected value. -/
@[simp]
theorem finitePlaceLocalTensorDecompositionComponent_tmul
    (w : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K w) L)
    (a : w.adicCompletion K) (b : L) :
    finitePlaceLocalTensorDecompositionComponent
        (K := K) (L := L) w wL (a ⊗ₜ[K] b) =
      AbsoluteValue.completionMap
          (NumberField.HeightOneSpectrum.adicAbv K w)
          wL.1 wL.2
          ((relativeFinitePlaceCompletionAlgEquiv w).symm a) *
        AbsoluteValue.toCompletion wL.1 b := by
  simp [finitePlaceLocalTensorDecompositionComponent,
    relativeFinitePlaceLocalTensorAlgEquiv,
    completionTensorDecomposition_left_tmul_apply,
    AbsoluteValue.toCompletionAlgHom]

omit [NumberField L] [FiniteDimensional K L] in
/-- A coefficient in the concrete base valuation ring maps to the
valuation ring of every completion above it. -/
theorem finitePlaceLocalTensorDecomposition_coefficient_mem_integers
    (w : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K w) L)
    (c : w.adicCompletionIntegers K) :
    AbsoluteValue.completionMap
        (NumberField.HeightOneSpectrum.adicAbv K w)
        wL.1 wL.2
        ((relativeFinitePlaceCompletionAlgEquiv w).symm
          (c : w.adicCompletion K)) ∈
      absoluteValueCompletionIntegers wL.1
        (absoluteValueExtension_isNonarchimedean
          (NumberField.HeightOneSpectrum.adicAbv K w)
          (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
            K w) wL) := by
  rw [mem_absoluteValueCompletionIntegers_iff]
  calc
    ‖AbsoluteValue.completionMap
        (NumberField.HeightOneSpectrum.adicAbv K w)
        wL.1 wL.2
        ((relativeFinitePlaceCompletionAlgEquiv w).symm
          (c : w.adicCompletion K))‖ =
      ‖(relativeFinitePlaceCompletionAlgEquiv w).symm
          (c : w.adicCompletion K)‖ :=
        (AbsoluteValue.completionMap_isometry
          (NumberField.HeightOneSpectrum.adicAbv K w)
          wL.1 wL.2).norm_map_of_map_zero
            (map_zero
              (AbsoluteValue.completionMap
                (NumberField.HeightOneSpectrum.adicAbv K w)
                wL.1 wL.2)) _
    _ = ‖(c : w.adicCompletion K)‖ :=
      relativeFinitePlaceCompletionAlgEquiv_symm_norm
        (K := K) w (c : w.adicCompletion K)
    _ ≤ 1 :=
      norm_le_one_of_mem_adicCompletionIntegers
        (K := K) w c.property

/-- Away from the bad set, every chosen relative basis vector maps to
the valuation ring in each local completion factor. -/
theorem finitePlaceLocalTensorDecomposition_basis_mem_integers_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorBadPlaces
      (K := K) (L := L))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K w) L)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    AbsoluteValue.toCompletion wL.1
        (relativeExtensionBasis
          (K := K) (L := L) i) ∈
      absoluteValueCompletionIntegers wL.1
        (absoluteValueExtension_isNonarchimedean
          (NumberField.HeightOneSpectrum.adicAbv K w)
          (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
            K w) wL) := by
  rw [mem_absoluteValueCompletionIntegers_iff]
  simpa [AbsoluteValue.toCompletion_apply,
    AbsoluteValue.Completion.norm_coe] using
      relativeExtensionBasis_absoluteValue_le_one_of_notMem
        (K := K) (L := L) w hw wL i

/-- The chosen-basis integral lattice maps into the actual product of
completion valuation rings under the local tensor decomposition, away from the finite
bad set. -/
theorem relativeBasisIntegralAt_imp_localTensorDecompositionIntegral_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorBadPlaces
      (K := K) (L := L))
    {x : w.adicCompletion K ⊗[K] L}
    (hx : RelativeBasisIntegralAt
      (K := K) (L := L) w x) :
    RelativeLocalTensorDecompositionIntegralAt
      (K := K) (L := L) w x := by
  obtain ⟨c, rfl⟩ := hx
  intro wL
  have hsum :
      finitePlaceLocalTensorDecompositionComponent
          (K := K) (L := L) w wL
          (∑ i : RelativeAdeleBasisIndex
              (K := K) (L := L),
            ((c i : w.adicCompletionIntegers K) :
                w.adicCompletion K) ⊗ₜ[K]
              relativeExtensionBasis
                (K := K) (L := L) i) =
        ∑ i : RelativeAdeleBasisIndex
            (K := K) (L := L),
          finitePlaceLocalTensorDecompositionComponent
            (K := K) (L := L) w wL
            (((c i : w.adicCompletionIntegers K) :
                w.adicCompletion K) ⊗ₜ[K]
              relativeExtensionBasis
                (K := K) (L := L) i) := by
    simp [finitePlaceLocalTensorDecompositionComponent]
  rw [hsum]
  apply Subring.sum_mem
  intro i hi
  rw [finitePlaceLocalTensorDecompositionComponent_tmul]
  apply
    (absoluteValueCompletionIntegers wL.1
      (absoluteValueExtension_isNonarchimedean
        (NumberField.HeightOneSpectrum.adicAbv K w)
        (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
          K w) wL)).mul_mem
  · exact
      finitePlaceLocalTensorDecomposition_coefficient_mem_integers
        (K := K) (L := L) w wL (c i)
  · exact
      finitePlaceLocalTensorDecomposition_basis_mem_integers_of_notMem
        (K := K) (L := L) w hw wL i

/-- Consequently, basis integrality of a tensor unit and its inverse
is genuine integrality in every local tensor factor. -/
theorem relativeBasisIntegralUnitAt_imp_localTensorDecompositionIntegralUnit_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorBadPlaces
      (K := K) (L := L))
    {x : (w.adicCompletion K ⊗[K] L)ˣ}
    (hx : RelativeBasisIntegralUnitAt
      (K := K) (L := L) w x) :
    RelativeLocalTensorDecompositionIntegralUnitAt
      (K := K) (L := L) w x :=
  ⟨relativeBasisIntegralAt_imp_localTensorDecompositionIntegral_of_notMem
      (K := K) (L := L) w hw hx.1,
    relativeBasisIntegralAt_imp_localTensorDecompositionIntegral_of_notMem
      (K := K) (L := L) w hw hx.2⟩

/-- Local tensor integrality forces the coordinates in the
base-changed scaled basis to be integral.  The proof takes traces
componentwise and recovers the coordinates by Cramer's rule. -/
theorem scaledRelativeTensorCoordinates_isIntegral_of_localTensorDecompositionIntegral
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ scaledRelativeBasisDiscriminantBadPlaces
      (K := K) (L := L))
    {x : w.adicCompletion K ⊗[K] L}
    (hx : RelativeLocalTensorDecompositionIntegralAt
      (K := K) (L := L) w x) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K w
    let xA :=
      (relativeFinitePlaceLocalTensorAlgEquiv
        (K := K) (L := L) w).symm x
    let bA :=
      Algebra.TensorProduct.basis vK.Completion
        (scaledRelativeExtensionBasis (K := K) (L := L))
    ∀ i, IsIntegral (absoluteValueCompletionIntegers vK
        (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K w))
      (bA.equivFun xA i) := by
  classical
  let vK := NumberField.HeightOneSpectrum.adicAbv K w
  let hvK : IsNonarchimedean (vK : K → ℝ) :=
    NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K w
  let hvK0 : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial w
  let : Fintype (AbsoluteValueExtension vK L) :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK0
  let : ∀ wL : AbsoluteValueExtension vK L,
      Algebra vK.Completion wL.1.Completion :=
    fun wL => AbsoluteValue.completionAlgebra vK wL.1 wL.2
  let : ∀ wL : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion wL.1.Completion :=
    fun wL => completionModuleFinite vK hvK0 wL
  let : ∀ wL : AbsoluteValueExtension vK L,
      Module.Free vK.Completion wL.1.Completion :=
    fun wL => Module.Free.of_divisionRing
      vK.Completion wL.1.Completion
  let xA : vK.Completion ⊗[K] L :=
    (relativeFinitePlaceLocalTensorAlgEquiv
      (K := K) (L := L) w).symm x
  let bA :=
    Algebra.TensorProduct.basis vK.Completion
      (scaledRelativeExtensionBasis (K := K) (L := L))
  have hxA :
      ∀ wL : AbsoluteValueExtension vK L,
        completionTensorDecomposition_left
            (K := K) (L := L) vK hvK0 xA wL ∈
          absoluteValueCompletionIntegers wL.1
            (absoluteValueExtension_isNonarchimedean vK hvK wL) := by
    intro wL
    simpa [xA, vK, hvK, hvK0,
      finitePlaceLocalTensorDecompositionComponent] using hx wL
  have hbA :
      ∀ (i : RelativeAdeleBasisIndex (K := K) (L := L))
        (wL : AbsoluteValueExtension vK L),
        completionTensorDecomposition_left
            (K := K) (L := L) vK hvK0 (bA i) wL ∈
          absoluteValueCompletionIntegers wL.1
            (absoluteValueExtension_isNonarchimedean vK hvK wL) := by
    intro i wL
    have hbAi :
        bA i =
          1 ⊗ₜ[K]
            scaledRelativeExtensionBasis (K := K) (L := L) i := by
      simp [bA, Algebra.TensorProduct.basis_apply]
    rw [hbAi]
    rw [completionTensorDecomposition_left_tmul_apply]
    simp only [map_one, one_mul]
    rw [mem_absoluteValueCompletionIntegers_iff]
    simpa [AbsoluteValue.toCompletionAlgHom,
      AbsoluteValue.toCompletion_apply,
      AbsoluteValue.Completion.norm_coe] using
        scaledRelativeExtensionBasis_absoluteValue_le_one
          (K := K) (L := L) vK hvK wL i
  have hM :
      ∀ i j : RelativeAdeleBasisIndex (K := K) (L := L),
        IsIntegral (absoluteValueCompletionIntegers vK hvK)
          (Algebra.trace vK.Completion
            (vK.Completion ⊗[K] L) (bA i * bA j)) := by
    intro i j
    apply isIntegral_trace_tensor_of_components
      (K := K) (L := L) vK hvK hvK0
    intro wL
    rw [map_mul, Pi.mul_apply]
    change _ ∈
      (absoluteValueCompletionIntegers wL.1
        (absoluteValueExtension_isNonarchimedean
          vK hvK wL)).toSubring
    exact
      (absoluteValueCompletionIntegers wL.1
        (absoluteValueExtension_isNonarchimedean
          vK hvK wL)).toSubring.mul_mem (hbA i wL) (hbA j wL)
  have ht :
      ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
        IsIntegral (absoluteValueCompletionIntegers vK hvK)
          (Algebra.trace vK.Completion
            (vK.Completion ⊗[K] L) (xA * bA i)) := by
    intro i
    apply isIntegral_trace_tensor_of_components
      (K := K) (L := L) vK hvK hvK0
    intro wL
    rw [map_mul, Pi.mul_apply]
    change _ ∈
      (absoluteValueCompletionIntegers wL.1
        (absoluteValueExtension_isNonarchimedean
          vK hvK wL)).toSubring
    exact
      (absoluteValueCompletionIntegers wL.1
        (absoluteValueExtension_isNonarchimedean
          vK hvK wL)).toSubring.mul_mem (hxA wL) (hbA i wL)
  have hdiscInv :
      IsIntegral (absoluteValueCompletionIntegers vK hvK)
        (Algebra.discr vK.Completion bA)⁻¹ := by
    rw [discr_tensorProduct_basis]
    apply (IsIntegrallyClosedIn.isIntegral_iff).2
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [mem_absoluteValueCompletionIntegers_iff]
    have hdabs :=
      adicAbv_scaledRelativeBasisDiscriminant_eq_one_of_notMem
        (K := K) (L := L) w hw
    have hdnorm :
        ‖algebraMap K vK.Completion
          (Algebra.discr K
            (scaledRelativeExtensionBasis (K := K) (L := L)))‖ = 1 := by
      calc
        ‖algebraMap K vK.Completion
            (Algebra.discr K
              (scaledRelativeExtensionBasis (K := K) (L := L)))‖ =
            vK (Algebra.discr K
              (scaledRelativeExtensionBasis (K := K) (L := L))) := by
              exact AbsoluteValue.completionAbsoluteValue_coe _ _
        _ = 1 := hdabs
    change AbsoluteValue.completionAbsoluteValue vK
      ((algebraMap K vK.Completion
        (Algebra.discr K
          (scaledRelativeExtensionBasis (K := K) (L := L))))⁻¹) ≤ 1
    rw [map_inv₀]
    change
      ‖algebraMap K vK.Completion
        (Algebra.discr K
          (scaledRelativeExtensionBasis (K := K) (L := L)))‖⁻¹ ≤ 1
    rw [hdnorm, inv_one]
  have hdiscne :
      Algebra.discr vK.Completion bA ≠ 0 := by
    rw [discr_tensorProduct_basis]
    exact (algebraMap K vK.Completion).injective.ne
      (Algebra.discr_not_zero_of_basis K
        (scaledRelativeExtensionBasis (K := K) (L := L)))
  change ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
    IsIntegral (absoluteValueCompletionIntegers vK hvK)
      (bA.equivFun xA i)
  intro i
  exact basis_coord_isIntegral_of_integral_traces
    bA hM ht hdiscInv hdiscne i

/-- The concrete tensor comparison sends a scaled-basis summand to
the corresponding original-basis summand, with the global scale
absorbed into its coefficient. -/
theorem relativeFinitePlaceLocalTensorAlgEquiv_scaled_basis_smul
    (w : HeightOneSpectrum (𝓞 K))
    (a :
      (NumberField.HeightOneSpectrum.adicAbv K w).Completion)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    relativeFinitePlaceLocalTensorAlgEquiv
        (K := K) (L := L) w
        (a •
          Algebra.TensorProduct.basis
            (NumberField.HeightOneSpectrum.adicAbv K w).Completion
            (scaledRelativeExtensionBasis (K := K) (L := L)) i) =
      relativeFinitePlaceCompletionAlgEquiv w
          (a * algebraMap K
            (NumberField.HeightOneSpectrum.adicAbv K w).Completion
            (relativeBasisIntegralScaleInK
              (K := K) (L := L))) ⊗ₜ[K]
        relativeExtensionBasis (K := K) (L := L) i := by
  simp [relativeFinitePlaceLocalTensorAlgEquiv,
    Algebra.TensorProduct.basis_apply,
    scaledRelativeExtensionBasis_apply,
    Algebra.smul_def, mul_comm]
  simpa [Algebra.smul_def] using
    (TensorProduct.smul_tmul
      (relativeBasisIntegralScaleInK (K := K) (L := L))
      (relativeFinitePlaceCompletionAlgEquiv w a)
      (relativeExtensionBasis (K := K) (L := L) i)).symm

/-- Outside the lattice and discriminant bad places, integrality of
all local tensor components implies integrality in the original
relative basis. -/
theorem localTensorDecompositionIntegral_imp_relativeBasisIntegralAt_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorComparisonBadPlaces
      (K := K) (L := L))
    {x : w.adicCompletion K ⊗[K] L}
    (hx : RelativeLocalTensorDecompositionIntegralAt
      (K := K) (L := L) w x) :
    RelativeBasisIntegralAt (K := K) (L := L) w x := by
  classical
  have hwdisc :
      w ∉ scaledRelativeBasisDiscriminantBadPlaces
        (K := K) (L := L) := by
    intro hw'
    exact hw (by
      simp [integralTensorComparisonBadPlaces, hw'])
  let vK := NumberField.HeightOneSpectrum.adicAbv K w
  let hvK : IsNonarchimedean (vK : K → ℝ) :=
    NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K w
  let xA : vK.Completion ⊗[K] L :=
    (relativeFinitePlaceLocalTensorAlgEquiv
      (K := K) (L := L) w).symm x
  let bA :=
    Algebra.TensorProduct.basis vK.Completion
      (scaledRelativeExtensionBasis (K := K) (L := L))
  have hscaled :
      ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
        IsIntegral (absoluteValueCompletionIntegers vK hvK)
          (bA.equivFun xA i) := by
    simpa [vK, hvK, xA, bA] using
      scaledRelativeTensorCoordinates_isIntegral_of_localTensorDecompositionIntegral
        (K := K) (L := L) w hwdisc hx
  have hscaledNorm :
      ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
        ‖bA.equivFun xA i‖ ≤ 1 := by
    intro i
    obtain ⟨ci, hci⟩ :=
      (IsIntegrallyClosedIn.isIntegral_iff).1 (hscaled i)
    rw [← hci]
    exact ci.property
  have hscaleIntegral :
      IsIntegral ℤ
        (relativeBasisIntegralScaleInK
          (K := K) (L := L)) := by
    change IsIntegral ℤ
      (algebraMap ℤ K
        (chosenRelativeBasisIntegralScale (K := K) (L := L)))
    exact isIntegral_algebraMap
  have hscaleAbs :
      vK (relativeBasisIntegralScaleInK
        (K := K) (L := L)) ≤ 1 :=
    absoluteValue_le_one_of_isIntegral vK hvK hscaleIntegral
  have hscaleNorm :
      ‖algebraMap K vK.Completion
        (relativeBasisIntegralScaleInK
          (K := K) (L := L))‖ ≤ 1 := by
    calc
      ‖algebraMap K vK.Completion
          (relativeBasisIntegralScaleInK
            (K := K) (L := L))‖ =
          vK (relativeBasisIntegralScaleInK
            (K := K) (L := L)) :=
        AbsoluteValue.completionAbsoluteValue_coe _ _
      _ ≤ 1 := hscaleAbs
  let cA :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        vK.Completion :=
    fun i =>
      bA.equivFun xA i *
        algebraMap K vK.Completion
          (relativeBasisIntegralScaleInK
            (K := K) (L := L))
  have hcANorm :
      ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
        ‖cA i‖ ≤ 1 := by
    intro i
    change ‖bA.equivFun xA i *
      algebraMap K vK.Completion
        (relativeBasisIntegralScaleInK
          (K := K) (L := L))‖ ≤ 1
    rw [norm_mul]
    calc
      ‖bA.equivFun xA i‖ *
          ‖algebraMap K vK.Completion
            (relativeBasisIntegralScaleInK
              (K := K) (L := L))‖ ≤
          1 * 1 :=
        mul_le_mul (hscaledNorm i) hscaleNorm
          (norm_nonneg _) (by positivity)
      _ = 1 := one_mul 1
  have hmapNorm (y : vK.Completion) :
      ‖relativeFinitePlaceCompletionAlgEquiv w y‖ = ‖y‖ := by
    change ‖relativeFinitePlaceCompletionRingHom w y‖ = ‖y‖
    exact
      (relativeFinitePlaceCompletionRingHom_isometry w).norm_map_of_map_zero
        (map_zero (relativeFinitePlaceCompletionRingHom w)) y
  let c :
      RelativeAdeleBasisIndex (K := K) (L := L) →
        w.adicCompletionIntegers K :=
    fun i =>
      ⟨relativeFinitePlaceCompletionAlgEquiv w (cA i),
        mem_adicCompletionIntegers_of_norm_le_one w
          (by rw [hmapNorm]; exact hcANorm i)⟩
  refine ⟨c, ?_⟩
  let e :=
    relativeFinitePlaceLocalTensorAlgEquiv
      (K := K) (L := L) w
  calc
    x = e xA := (e.apply_symm_apply x).symm
    _ = e (∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        (bA.equivFun xA i) • bA i) :=
      congrArg e (bA.sum_repr xA).symm
    _ = ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        e ((bA.equivFun xA i) • bA i) := by
      rw [map_sum]
    _ = ∑ i : RelativeAdeleBasisIndex (K := K) (L := L),
        ((c i : w.adicCompletionIntegers K) :
            w.adicCompletion K) ⊗ₜ[K]
          relativeExtensionBasis (K := K) (L := L) i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [relativeFinitePlaceLocalTensorAlgEquiv_scaled_basis_smul]

/-- The same converse for tensor units, applied to the unit and its
inverse. -/
theorem localTensorDecompositionIntegralUnit_imp_relativeBasisIntegralUnitAt_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorComparisonBadPlaces
      (K := K) (L := L))
    {x : (w.adicCompletion K ⊗[K] L)ˣ}
    (hx : RelativeLocalTensorDecompositionIntegralUnitAt
      (K := K) (L := L) w x) :
    RelativeBasisIntegralUnitAt (K := K) (L := L) w x :=
  ⟨localTensorDecompositionIntegral_imp_relativeBasisIntegralAt_of_notMem
      (K := K) (L := L) w hw hx.1,
    localTensorDecompositionIntegral_imp_relativeBasisIntegralAt_of_notMem
      (K := K) (L := L) w hw hx.2⟩

/-- Away from one explicit finite bad set, basis integrality is
equivalent to integrality in every local tensor factor. -/
theorem relativeBasisIntegralAt_iff_localTensorDecompositionIntegral_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorComparisonBadPlaces
      (K := K) (L := L))
    {x : w.adicCompletion K ⊗[K] L} :
    RelativeBasisIntegralAt (K := K) (L := L) w x ↔
      RelativeLocalTensorDecompositionIntegralAt (K := K) (L := L) w x := by
  have hwold : w ∉ integralTensorBadPlaces (K := K) (L := L) := by
    intro hw'
    exact hw (by
      simp [integralTensorComparisonBadPlaces, hw'])
  exact
    ⟨relativeBasisIntegralAt_imp_localTensorDecompositionIntegral_of_notMem
        (K := K) (L := L) w hwold,
      localTensorDecompositionIntegral_imp_relativeBasisIntegralAt_of_notMem
        (K := K) (L := L) w hw⟩

/-- Unit version of the local tensor integral comparison. -/
theorem relativeBasisIntegralUnitAt_iff_localTensorDecompositionIntegralUnit_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorComparisonBadPlaces
      (K := K) (L := L))
    {x : (w.adicCompletion K ⊗[K] L)ˣ} :
    RelativeBasisIntegralUnitAt (K := K) (L := L) w x ↔
      RelativeLocalTensorDecompositionIntegralUnitAt (K := K) (L := L) w x := by
  have hwold : w ∉ integralTensorBadPlaces (K := K) (L := L) := by
    intro hw'
    exact hw (by
      simp [integralTensorComparisonBadPlaces, hw'])
  exact
    ⟨relativeBasisIntegralUnitAt_imp_localTensorDecompositionIntegralUnit_of_notMem
        (K := K) (L := L) w hwold,
      localTensorDecompositionIntegralUnit_imp_relativeBasisIntegralUnitAt_of_notMem
        (K := K) (L := L) w hw⟩

end LocalTensorDecompositionIntegralComparison

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.IdeleSupport
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Finite support for integral relative ideles

This module combines coefficient support with the exceptional places of the
local tensor decomposition, producing one finite set that controls integrality
of a relative idele and its inverse.
-/

open scoped NumberField TensorProduct NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- The single finite support controlling both coefficient integrality
of a relative idele and the integral compatibility of the local tensor decomposition. -/
noncomputable def relativeIdeleLocalTensorDecompositionSupport
    (z : RelativeIdeleGroup K L) :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact
    relativeIdeleCoefficientSupport
        (K := K) (L := L) z ∪
      integralTensorBadPlaces
        (K := K) (L := L)

/-- The support is exposed through this membership characterization. -/

@[simp]
theorem mem_relativeIdeleLocalTensorDecompositionSupport_iff
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K)) :
    w ∈ relativeIdeleLocalTensorDecompositionSupport
        (K := K) (L := L) z ↔
      w ∈ relativeIdeleCoefficientSupport
          (K := K) (L := L) z ∨
        w ∈ integralTensorBadPlaces
          (K := K) (L := L) := by
  simp [relativeIdeleLocalTensorDecompositionSupport]

/-- Outside one explicit finite support, the actual finite component of
a relative idele and its inverse are units in every valuation-ring
factor of the local tensor decomposition. -/
theorem relativeIdele_finiteComponent_localTensorDecompositionIntegralUnit_of_notMem
    (z : RelativeIdeleGroup K L)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ relativeIdeleLocalTensorDecompositionSupport
      (K := K) (L := L) z) :
    RelativeLocalTensorDecompositionIntegralUnitAt
      (K := K) (L := L) w
      (RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w z) := by
  have hsep :
      w ∉ relativeIdeleCoefficientSupport
          (K := K) (L := L) z ∧
        w ∉ integralTensorBadPlaces
          (K := K) (L := L) := by
    simpa [relativeIdeleLocalTensorDecompositionSupport] using hw
  exact
    relativeBasisIntegralUnitAt_imp_localTensorDecompositionIntegralUnit_of_notMem
      (K := K) (L := L) w hsep.2
      (relativeIdele_finiteComponent_basisIntegralUnit_of_notMem
        (K := K) (L := L) z w hsep.1)

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.Localization
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Localization of the relative integral lattice

Away from the finite exceptional set, this module compares the localized
integer lattice with the integral closure and derives coordinatewise
integrality after localization.
-/

open scoped NumberField TensorProduct NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- Uniform local denominator statement: outside the bad set a
denominator avoiding the prime carries every algebraic integer into
the scaled lattice. -/
theorem exists_notMem_smul_mem_scaledRelativeIntegerLattice
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorBadPlaces
      (K := K) (L := L))
    (x : 𝓞 L) :
    ∃ d : 𝓞 K, d ∉ w.asIdeal ∧
      d • x ∈
        scaledRelativeIntegerLattice
          (K := K) (L := L) :=
  ⟨scaledRelativeIntegerLatticeAnnihilator
      (K := K) (L := L),
    scaledRelativeIntegerLatticeAnnihilator_not_mem_of_notMem
      (K := K) (L := L) w hw,
    scaledRelativeIntegerLatticeAnnihilator_smul_mem
      (K := K) (L := L) x⟩

/-- The local ring of `K` at a finite place. -/
abbrev RelativeBaseIntegerLocalization
    (w : HeightOneSpectrum (𝓞 K)) :=
  Localization.AtPrime w.asIdeal

/-- The localization of `𝓞 L` above the same finite place of `K`. -/
abbrev RelativeExtensionIntegerLocalization
    (w : HeightOneSpectrum (𝓞 K)) :=
  Localization
    (Algebra.algebraMapSubmonoid
      (𝓞 L) w.asIdeal.primeCompl)

/-- The canonical localization map, regarded as an `𝓞 K`-linear map. -/
noncomputable def relativeIntegerLocalizationLinearMap
    (w : HeightOneSpectrum (𝓞 K)) :
    𝓞 L →ₗ[𝓞 K]
      RelativeExtensionIntegerLocalization
        (K := K) (L := L) w :=
  (IsScalarTower.toAlgHom
    (𝓞 K) (𝓞 L)
    (RelativeExtensionIntegerLocalization
      (K := K) (L := L) w)).toLinearMap

/-- The span of the scaled integral relative basis after localization
at a finite place of `K`. -/
noncomputable def localizedScaledRelativeIntegerLattice
    (w : HeightOneSpectrum (𝓞 K)) :
    Submodule
      (RelativeBaseIntegerLocalization (K := K) w)
      (RelativeExtensionIntegerLocalization
        (K := K) (L := L) w) :=
  Submodule.span
    (RelativeBaseIntegerLocalization (K := K) w)
    (Set.range fun i :
      RelativeAdeleBasisIndex (K := K) (L := L) =>
        algebraMap (𝓞 L)
          (RelativeExtensionIntegerLocalization
            (K := K) (L := L) w)
          (scaledRelativeExtensionInteger
            (K := K) (L := L) i))

/-- Every element of the global scaled lattice maps into its localized
span. -/
theorem relativeIntegerLocalizationLinearMap_mem_localizedLattice
    (w : HeightOneSpectrum (𝓞 K))
    {x : 𝓞 L}
    (hx : x ∈
      scaledRelativeIntegerLattice
        (K := K) (L := L)) :
    relativeIntegerLocalizationLinearMap
        (K := K) (L := L) w x ∈
      localizedScaledRelativeIntegerLattice
        (K := K) (L := L) w := by
  rw [scaledRelativeIntegerLattice] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  · rw [map_zero]
    exact
      Submodule.zero_mem
        (localizedScaledRelativeIntegerLattice
          (K := K) (L := L) w)
  · intro y z _ _ hy hz
    simpa using
      (Submodule.add_mem
        (localizedScaledRelativeIntegerLattice
          (K := K) (L := L) w) hy hz)
  · intro a y _ hy
    have hsmul :=
      (localizedScaledRelativeIntegerLattice
        (K := K) (L := L) w).smul_mem
        (algebraMap (𝓞 K)
          (RelativeBaseIntegerLocalization (K := K) w) a) hy
    simpa [relativeIntegerLocalizationLinearMap] using hsmul

/-- Away from the finite bad set, every algebraic integer of `L` maps
into the span of the scaled relative integral basis. -/
theorem algebraMap_mem_localizedScaledRelativeIntegerLattice_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorBadPlaces
      (K := K) (L := L))
    (x : 𝓞 L) :
    algebraMap (𝓞 L)
        (RelativeExtensionIntegerLocalization
          (K := K) (L := L) w) x ∈
      localizedScaledRelativeIntegerLattice
        (K := K) (L := L) w := by
  let d : 𝓞 K :=
    scaledRelativeIntegerLatticeAnnihilator
      (K := K) (L := L)
  have hd : d ∉ w.asIdeal := by
    exact
      scaledRelativeIntegerLatticeAnnihilator_not_mem_of_notMem
        (K := K) (L := L) w hw
  let ds : w.asIdeal.primeCompl := ⟨d, hd⟩
  let hdu :
      IsUnit
        (algebraMap (𝓞 K)
          (RelativeBaseIntegerLocalization (K := K) w) d) :=
    IsLocalization.map_units
      (RelativeBaseIntegerLocalization (K := K) w) ds
  let du :
      (RelativeBaseIntegerLocalization (K := K) w)ˣ :=
    hdu.unit
  have hdx :
      d • x ∈
        scaledRelativeIntegerLattice
          (K := K) (L := L) :=
    scaledRelativeIntegerLatticeAnnihilator_smul_mem
      (K := K) (L := L) x
  have hmap :=
    relativeIntegerLocalizationLinearMap_mem_localizedLattice
      (K := K) (L := L) w hdx
  have hdu_spec :
      (du :
        RelativeBaseIntegerLocalization (K := K) w) =
        algebraMap (𝓞 K)
          (RelativeBaseIntegerLocalization (K := K) w) d := by
    exact hdu.unit_spec
  have hmap' :
      (du :
          RelativeBaseIntegerLocalization (K := K) w) •
        algebraMap (𝓞 L)
          (RelativeExtensionIntegerLocalization
            (K := K) (L := L) w) x ∈
        localizedScaledRelativeIntegerLattice
          (K := K) (L := L) w := by
    simpa [relativeIntegerLocalizationLinearMap, hdu_spec] using hmap
  have hinv :=
    (localizedScaledRelativeIntegerLattice
      (K := K) (L := L) w).smul_mem
      (↑(du⁻¹) :
        RelativeBaseIntegerLocalization (K := K) w) hmap'
  simpa [← smul_smul] using hinv

/-- Outside the explicitly constructed finite set of bad places, the
localized scaled lattice is the whole localization of `𝓞 L`. -/
theorem localizedScaledRelativeIntegerLattice_eq_top_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorBadPlaces
      (K := K) (L := L)) :
    localizedScaledRelativeIntegerLattice
        (K := K) (L := L) w = ⊤ := by
  apply top_unique
  have htop :
      Submodule.span
          (RelativeBaseIntegerLocalization (K := K) w)
          (algebraMap (𝓞 L)
            (RelativeExtensionIntegerLocalization
              (K := K) (L := L) w) ''
            (Set.univ : Set (𝓞 L))) =
        ⊤ :=
    span_eq_top_localization_localization
      (RelativeBaseIntegerLocalization (K := K) w)
      w.asIdeal.primeCompl
      (RelativeExtensionIntegerLocalization
        (K := K) (L := L) w)
      (by simp)
  rw [← htop]
  refine Submodule.span_le.2 ?_
  rintro y ⟨x, -, rfl⟩
  exact
    algebraMap_mem_localizedScaledRelativeIntegerLattice_of_notMem
      (K := K) (L := L) w hw x

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralLocalFactor
section















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/












set_option autoImplicit false

/-!
# Integral finite local factors of the relative idele group

For a finite place `w` of the base field, the canonical local tensor decomposition identifies
`K_w ⊗_K L` with the product of the completions of `L` above `w`.
This file packages each projection as an actual ring homomorphism and
defines the subgroup of tensor units whose value and inverse are integral
in every completion factor.  Thus the integrality predicate used for the
restricted product is closed under all group operations for structural,
rather than coordinate-dependent, reasons.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section


open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- The projection of the finite local tensor algebra to one completion
factor in the canonical local tensor decomposition, as a ring homomorphism. -/
noncomputable def finitePlaceLocalTensorDecompositionComponentRingHom
    (w : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L) :
    (w.adicCompletion K ⊗[K] L) →+* wL.1.Completion := by
  let vK := HeightOneSpectrum.adicAbv K w
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial w
  letI : ∀ u : AbsoluteValueExtension vK L,
      Algebra vK.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra vK u.1 u.2
  exact
    (Pi.evalRingHom
      (fun u : AbsoluteValueExtension vK L =>
        u.1.Completion) wL).comp
      ((completionTensorDecomposition_left
        (K := K) (L := L) vK hvK).toRingEquiv.toRingHom.comp
        (relativeFinitePlaceLocalTensorAlgEquiv
          (K := K) (L := L) w).symm.toRingEquiv.toRingHom)

omit [NumberField L] in
/-- The ring-homomorphism packaging evaluates to the original
relative-tensor component map. -/
@[simp]
theorem finitePlaceLocalTensorDecompositionComponentRingHom_apply
    (w : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x : w.adicCompletion K ⊗[K] L) :
    finitePlaceLocalTensorDecompositionComponentRingHom
        (K := K) (L := L) w wL x =
      finitePlaceLocalTensorDecompositionComponent
        (K := K) (L := L) w wL x :=
  rfl

omit [NumberField L] in
/-- Every relative-tensor component map sends zero to zero. -/
@[simp]
theorem finitePlaceLocalTensorDecompositionComponent_zero
    (w : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L) :
    finitePlaceLocalTensorDecompositionComponent
        (K := K) (L := L) w wL 0 = 0 := by
  simpa only [finitePlaceLocalTensorDecompositionComponentRingHom_apply] using
    (finitePlaceLocalTensorDecompositionComponentRingHom
      (K := K) (L := L) w wL).map_zero

omit [NumberField L] in
/-- Relative-tensor component maps preserve addition. -/
@[simp]
theorem finitePlaceLocalTensorDecompositionComponent_add
    (w : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x y : w.adicCompletion K ⊗[K] L) :
    finitePlaceLocalTensorDecompositionComponent
        (K := K) (L := L) w wL (x + y) =
      finitePlaceLocalTensorDecompositionComponent
          (K := K) (L := L) w wL x +
        finitePlaceLocalTensorDecompositionComponent
          (K := K) (L := L) w wL y := by
  simpa only [finitePlaceLocalTensorDecompositionComponentRingHom_apply] using
    (finitePlaceLocalTensorDecompositionComponentRingHom
      (K := K) (L := L) w wL).map_add x y

/-- The corresponding component homomorphism on units. -/
noncomputable def finitePlaceLocalTensorDecompositionUnitsComponent
    (w : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L) :
    (w.adicCompletion K ⊗[K] L)ˣ →*
      wL.1.Completionˣ :=
  Units.map
    (finitePlaceLocalTensorDecompositionComponentRingHom
      (K := K) (L := L) w wL)

/-- The canonical local tensor decomposition on the complete group of units of the finite local
tensor algebra. -/
noncomputable def finitePlaceLocalTensorDecompositionUnitsEquiv
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.adicCompletion K ⊗[K] L)ˣ ≃*
      ∀ wL : AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K w) L,
        wL.1.Completionˣ := by
  let vK := HeightOneSpectrum.adicAbv K w
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial w
  letI : ∀ u : AbsoluteValueExtension vK L,
      Algebra vK.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra vK u.1 u.2
  exact
    (Units.mapEquiv
      (((relativeFinitePlaceLocalTensorAlgEquiv
            (K := K) (L := L) w).symm.toRingEquiv.trans
          (completionTensorDecomposition_left
            (K := K) (L := L) vK hvK).toRingEquiv).toMulEquiv)).trans
      MulEquiv.piUnits

omit [NumberField L] in
/-- The product equivalence on units evaluates componentwise through the
corresponding unit homomorphism. -/
@[simp]
theorem finitePlaceLocalTensorDecompositionUnitsEquiv_apply
    (w : HeightOneSpectrum (𝓞 K))
    (x : (w.adicCompletion K ⊗[K] L)ˣ)
    (wL : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L) :
    finitePlaceLocalTensorDecompositionUnitsEquiv
        (K := K) (L := L) w x wL =
      finitePlaceLocalTensorDecompositionUnitsComponent
        (K := K) (L := L) w wL x :=
  rfl

omit [NumberField L] in
/-- Coercing a unit component to the completion agrees with applying the
underlying tensor component map. -/
@[simp]
theorem finitePlaceLocalTensorDecompositionUnitsComponent_coe
    (w : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (x : (w.adicCompletion K ⊗[K] L)ˣ) :
    ((finitePlaceLocalTensorDecompositionUnitsComponent
        (K := K) (L := L) w wL x :
          wL.1.Completionˣ) :
        wL.1.Completion) =
      finitePlaceLocalTensorDecompositionComponent
        (K := K) (L := L) w wL
        (x : w.adicCompletion K ⊗[K] L) :=
  rfl

omit [NumberField K] [NumberField L]
    [FiniteDimensional K L] in
/-- The completion equivalence induced by conjugation preserves the
norm exactly. -/
theorem conjugateExtensionCompletionRingEquiv_norm_eq
    (vK : AbsoluteValue K ℝ)
    (wL : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (x :
      (absoluteValueExtensionConjugate
        vK wL σ).1.Completion) :
    ‖conjugateExtensionCompletionRingEquiv vK wL σ x‖ =
      ‖x‖ := by
  let y : (absoluteValueConjugate wL.1 σ).Completion := x
  change ‖conjugateCompletionRingEquiv wL.1 σ y‖ = ‖y‖
  let f := (conjugateWithAbsRingEquiv wL.1 σ).toRingHom
  let h := conjugateWithAbsRingEquiv_isometry wL.1 σ
  rw [conjugateCompletionRingEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply,
    AbsoluteValue.Completion.equiv_apply, AbsoluteValue.Completion.equiv_symm_apply,
    UniformSpace.Completion.mapRingEquiv_apply, AbsoluteValue.Completion.norm_ofCompletion]
  exact ((UniformSpace.Completion.isometry_mapRingHom h).norm_map_of_map_zero
    (map_zero (UniformSpace.Completion.mapRingHom f h.continuous))
    (AbsoluteValue.Completion.toCompletion y)).trans (AbsoluteValue.Completion.norm_toCompletion y)

omit [NumberField K] [NumberField L]
    [FiniteDimensional K L] in
/-- The conjugate-completion equivalence identifies the two valuation
rings. -/
theorem
    conjugateExtensionCompletionRingEquiv_mem_integers_iff
    (vK : AbsoluteValue K ℝ)
    (hvK : IsNonarchimedean (vK : K → ℝ))
    (wL : AbsoluteValueExtension vK L)
    (σ : L ≃ₐ[K] L)
    (x :
      (absoluteValueExtensionConjugate
        vK wL σ).1.Completion) :
    conjugateExtensionCompletionRingEquiv vK wL σ x ∈
        absoluteValueCompletionIntegers wL.1
          (absoluteValueExtension_isNonarchimedean
            vK hvK wL) ↔
      x ∈
        absoluteValueCompletionIntegers
          (absoluteValueExtensionConjugate
            vK wL σ).1
          (absoluteValueExtension_isNonarchimedean
            vK hvK
            (absoluteValueExtensionConjugate
              vK wL σ)) := by
  rw [mem_absoluteValueCompletionIntegers_iff,
    mem_absoluteValueCompletionIntegers_iff,
    conjugateExtensionCompletionRingEquiv_norm_eq]

omit [NumberField L] in
/-- Galois conjugation sends the component at `wL` to the component at
the conjugate extension, transported by the canonical completion
isometry. -/
theorem finitePlaceLocalTensorDecompositionComponent_scalarTensorConjugation
    (w : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K w) L)
    (σ : L ≃ₐ[K] L)
    (x : w.adicCompletion K ⊗[K] L) :
    finitePlaceLocalTensorDecompositionComponent
        (K := K) (L := L) w wL
        (scalarTensorConjugation
          (K := K) (L := L)
          (A := w.adicCompletion K) σ x) =
      conjugateExtensionCompletionRingEquiv
        (HeightOneSpectrum.adicAbv K w) wL σ
        (finitePlaceLocalTensorDecompositionComponent
          (K := K) (L := L) w
          (absoluteValueExtensionConjugate
            (HeightOneSpectrum.adicAbv K w) wL σ) x) := by
  let vK := HeightOneSpectrum.adicAbv K w
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial w
  let : ∀ u : AbsoluteValueExtension vK L,
      Algebra vK.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra vK u.1 u.2
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      rw [map_add, finitePlaceLocalTensorDecompositionComponent_add,
        finitePlaceLocalTensorDecompositionComponent_add, map_add, hx, hy]
  | tmul a b =>
      rw [scalarTensorConjugation_tmul,
        finitePlaceLocalTensorDecompositionComponent_tmul,
        finitePlaceLocalTensorDecompositionComponent_tmul,
        map_mul]
      change
        algebraMap vK.Completion wL.1.Completion
              ((relativeFinitePlaceCompletionAlgEquiv
                (K := K) w).symm a) *
            AbsoluteValue.toCompletion wL.1 (σ b) =
          conjugateExtensionCompletionRingEquiv vK wL σ
                (algebraMap vK.Completion
                  (absoluteValueExtensionConjugate
                    vK wL σ).1.Completion
                  ((relativeFinitePlaceCompletionAlgEquiv
                    (K := K) w).symm a)) *
            conjugateExtensionCompletionRingEquiv vK wL σ
              (AbsoluteValue.toCompletion
                (absoluteValueExtensionConjugate
                  vK wL σ).1 b)
      rw [conjugateExtensionCompletionRingEquiv_algebraMap,
        conjugateExtensionCompletionRingEquiv_toCompletion]

omit [NumberField L] in
/-- Valuation-ring integrality of a tensor element is preserved by
Galois conjugation. -/
theorem relativeLocalTensorDecompositionIntegralAt_scalarTensorConjugation
    (w : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    {x : w.adicCompletion K ⊗[K] L}
    (hx : RelativeLocalTensorDecompositionIntegralAt
      (K := K) (L := L) w x) :
    RelativeLocalTensorDecompositionIntegralAt
      (K := K) (L := L) w
      (scalarTensorConjugation
        (K := K) (L := L)
        (A := w.adicCompletion K) σ x) := by
  intro wL
  rw [finitePlaceLocalTensorDecompositionComponent_scalarTensorConjugation]
  exact
    (conjugateExtensionCompletionRingEquiv_mem_integers_iff
      (K := K) (L := L)
      (vK := HeightOneSpectrum.adicAbv K w)
      (hvK :=
        HeightOneSpectrum.isNonarchimedean_adicAbv K w)
      (wL := wL) (σ := σ) _).2
      (hx
        (absoluteValueExtensionConjugate
          (HeightOneSpectrum.adicAbv K w) wL σ))

omit [NumberField L] in
/-- The integral tensor-unit condition is stable under the natural
Galois action. -/
theorem relativeLocalTensorDecompositionIntegralUnitAt_smul
    (w : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (x : (w.adicCompletion K ⊗[K] L)ˣ)
    (hx : RelativeLocalTensorDecompositionIntegralUnitAt
      (K := K) (L := L) w x) :
    letI := scalarTensorUnitsAction
      (K := K) (L := L)
      (A := w.adicCompletion K)
    RelativeLocalTensorDecompositionIntegralUnitAt
      (K := K) (L := L) w (σ • x) := by
  let := scalarTensorUnitsAction
    (K := K) (L := L)
    (A := w.adicCompletion K)
  constructor
  · change
      RelativeLocalTensorDecompositionIntegralAt
        (K := K) (L := L) w
        (↑(σ • x) :
          w.adicCompletion K ⊗[K] L)
    rw [scalarTensorUnitsAction_coe]
    exact
      relativeLocalTensorDecompositionIntegralAt_scalarTensorConjugation
        (K := K) (L := L) w σ hx.1
  · change
      RelativeLocalTensorDecompositionIntegralAt
        (K := K) (L := L) w
        (↑((σ • x)⁻¹) :
          w.adicCompletion K ⊗[K] L)
    rw [← smul_inv', scalarTensorUnitsAction_coe]
    exact
      relativeLocalTensorDecompositionIntegralAt_scalarTensorConjugation
        (K := K) (L := L) w σ hx.2

omit [NumberField L] in
/-- Integrality of a tensor unit is exactly membership of every
relative-tensor component in the unit subgroup of its valuation ring. -/
theorem relativeLocalTensorDecompositionIntegralUnitAt_iff
    (w : HeightOneSpectrum (𝓞 K))
    (x : (w.adicCompletion K ⊗[K] L)ˣ) :
    RelativeLocalTensorDecompositionIntegralUnitAt
        (K := K) (L := L) w x ↔
      ∀ wL : AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K w) L,
        finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) w wL x ∈
          (absoluteValueCompletionIntegers wL.1
            (absoluteValueExtension_isNonarchimedean
              (HeightOneSpectrum.adicAbv K w)
              (HeightOneSpectrum.isNonarchimedean_adicAbv K w)
              wL)).units := by
  constructor
  · rintro ⟨hx, hxinv⟩ wL
    exact ⟨hx wL, by
      change
        finitePlaceLocalTensorDecompositionComponent
            (K := K) (L := L) w wL
            (↑(x⁻¹) :
              w.adicCompletion K ⊗[K] L) ∈
          absoluteValueCompletionIntegers wL.1
            (absoluteValueExtension_isNonarchimedean
              (HeightOneSpectrum.adicAbv K w)
              (HeightOneSpectrum.isNonarchimedean_adicAbv K w)
              wL)
      exact hxinv wL⟩
  · intro hx
    constructor
    · intro wL
      exact (hx wL).1
    · intro wL
      exact (hx wL).2

/-- The actual integral-unit subgroup in a finite local tensor factor. -/
noncomputable def relativeLocalTensorDecompositionIntegralUnitSubgroup
    (w : HeightOneSpectrum (𝓞 K)) :
    Subgroup (w.adicCompletion K ⊗[K] L)ˣ :=
  Subgroup.comap
    (MonoidHom.pi
      (fun wL : AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K w) L =>
        finitePlaceLocalTensorDecompositionUnitsComponent
          (K := K) (L := L) w wL))
    (Subgroup.pi Set.univ fun wL =>
      (absoluteValueCompletionIntegers wL.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K w)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K w)
          wL)).units)

/-- The product of the actual valuation-ring unit groups in all
completion factors above a finite base place. -/
abbrev FinitePlaceLocalTensorDecompositionIntegralUnitProduct
    (w : HeightOneSpectrum (𝓞 K)) :=
  Subgroup.pi Set.univ fun
      wL : AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K w) L =>
    (absoluteValueCompletionIntegers wL.1
      (absoluteValueExtension_isNonarchimedean
        (HeightOneSpectrum.adicAbv K w)
        (HeightOneSpectrum.isNonarchimedean_adicAbv K w)
        wL)).units

/-- A product subgroup is the product of its component subgroup types. -/
@[implicit_reducible]
noncomputable def
    finitePlaceLocalTensorDecompositionIntegralUnitProductEquivPi
    (w : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceLocalTensorDecompositionIntegralUnitProduct
        (K := K) (L := L) w ≃*
      ∀ wL : AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K w) L,
        (absoluteValueCompletionIntegers wL.1
          (absoluteValueExtension_isNonarchimedean
            (HeightOneSpectrum.adicAbv K w)
            (HeightOneSpectrum.isNonarchimedean_adicAbv K w)
            wL)).units where
  toFun x wL :=
    ⟨x.1 wL, x.2 wL (Set.mem_univ wL)⟩
  invFun x :=
    ⟨fun wL => x wL, by
      intro wL hwL
      exact (x wL).2⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    funext wL
    apply Subtype.ext
    rfl
  map_mul' x y := by
    funext wL
    apply Subtype.ext
    rfl

/-- Replace each valuation-ring unit subgroup by the intrinsic unit
group of the valuation ring. -/
noncomputable def
    finitePlaceLocalTensorDecompositionIntegralUnitProductEquivPiUnits
    (w : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceLocalTensorDecompositionIntegralUnitProduct
        (K := K) (L := L) w ≃*
      ∀ wL : AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K w) L,
        (absoluteValueCompletionIntegers wL.1
          (absoluteValueExtension_isNonarchimedean
            (HeightOneSpectrum.adicAbv K w)
            (HeightOneSpectrum.isNonarchimedean_adicAbv K w)
            wL))ˣ :=
  (finitePlaceLocalTensorDecompositionIntegralUnitProductEquivPi
    (K := K) (L := L) w).trans
      (MulEquiv.piCongrRight fun wL =>
        (absoluteValueCompletionIntegers wL.1
          (absoluteValueExtension_isNonarchimedean
            (HeightOneSpectrum.adicAbv K w)
            (HeightOneSpectrum.isNonarchimedean_adicAbv K w)
            wL)).unitsEquivUnitsType)

omit [NumberField L] in
/-- Membership in the integral tensor-unit subgroup is exactly the
pointwise valuation-ring integrality condition. -/
@[simp]
theorem mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff
    (w : HeightOneSpectrum (𝓞 K))
    (x : (w.adicCompletion K ⊗[K] L)ˣ) :
    x ∈ relativeLocalTensorDecompositionIntegralUnitSubgroup
        (K := K) (L := L) w ↔
      RelativeLocalTensorDecompositionIntegralUnitAt
        (K := K) (L := L) w x := by
  rw [relativeLocalTensorDecompositionIntegralUnitAt_iff]
  simp only [relativeLocalTensorDecompositionIntegralUnitSubgroup,
    Subgroup.mem_comap, MonoidHom.pi_apply, Subgroup.mem_pi,
    Set.mem_univ, forall_const]

/-- The restricted Galois action on the integral tensor-unit
subgroup. -/
@[implicit_reducible]
noncomputable def
    relativeLocalTensorDecompositionIntegralUnitSubgroupAction
    (w : HeightOneSpectrum (𝓞 K)) :
    MulDistribMulAction
      (L ≃ₐ[K] L)
      (relativeLocalTensorDecompositionIntegralUnitSubgroup
        (K := K) (L := L) w) := by
  letI := scalarTensorUnitsAction
    (K := K) (L := L)
    (A := w.adicCompletion K)
  exact
    { smul := fun σ x =>
        ⟨σ • (x :
            (w.adicCompletion K ⊗[K] L)ˣ),
          by
            rw [mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff]
            have hx :
                RelativeLocalTensorDecompositionIntegralUnitAt
                  (K := K) (L := L) w
                  (x : (w.adicCompletion K ⊗[K] L)ˣ) :=
              (mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff
                (K := K) (L := L) w x).1 x.property
            exact
              relativeLocalTensorDecompositionIntegralUnitAt_smul
                (K := K) (L := L) w σ x hx⟩
      one_smul := by
        intro x
        apply Subtype.ext
        change
          (1 : L ≃ₐ[K] L) •
              (x : (w.adicCompletion K ⊗[K] L)ˣ) =
            (x : (w.adicCompletion K ⊗[K] L)ˣ)
        exact one_smul (L ≃ₐ[K] L) _
      mul_smul := by
        intro σ τ x
        apply Subtype.ext
        exact mul_smul σ τ
          (x : (w.adicCompletion K ⊗[K] L)ˣ)
      smul_one := by
        intro σ
        apply Subtype.ext
        change
          σ • (1 : (w.adicCompletion K ⊗[K] L)ˣ) = 1
        exact smul_one σ
      smul_mul := by
        intro σ x y
        apply Subtype.ext
        exact smul_mul' σ
          (x : (w.adicCompletion K ⊗[K] L)ˣ)
          (y : (w.adicCompletion K ⊗[K] L)ˣ) }

omit [NumberField L] in
@[simp]
theorem
    relativeLocalTensorDecompositionIntegralUnitSubgroupAction_coe
    (w : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (x : relativeLocalTensorDecompositionIntegralUnitSubgroup
      (K := K) (L := L) w) :
    letI :=
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w
    ((σ • x :
        relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w) :
      (w.adicCompletion K ⊗[K] L)ˣ) =
      letI := scalarTensorUnitsAction
        (K := K) (L := L)
        (A := w.adicCompletion K)
      σ •
        (x : (w.adicCompletion K ⊗[K] L)ˣ) :=
  rfl

/-- The integral local tensor-unit subgroup is exactly the product of
the valuation-ring unit groups occurring in the canonical local tensor decomposition. -/
noncomputable def
    relativeLocalTensorDecompositionIntegralUnitSubgroupEquivProduct
    (w : HeightOneSpectrum (𝓞 K)) :
    relativeLocalTensorDecompositionIntegralUnitSubgroup
        (K := K) (L := L) w ≃*
      FinitePlaceLocalTensorDecompositionIntegralUnitProduct
        (K := K) (L := L) w where
  toFun x := ⟨finitePlaceLocalTensorDecompositionUnitsEquiv
      (K := K) (L := L) w x, by
    have hx := x.property
    rw [mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff,
      relativeLocalTensorDecompositionIntegralUnitAt_iff] at hx
    rw [Subgroup.mem_pi]
    intro wL hwL
    simpa only [finitePlaceLocalTensorDecompositionUnitsEquiv_apply] using
      (hx wL)⟩
  invFun y := ⟨(finitePlaceLocalTensorDecompositionUnitsEquiv
      (K := K) (L := L) w).symm y, by
    rw [mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff,
      relativeLocalTensorDecompositionIntegralUnitAt_iff]
    intro wL
    have hy :
        finitePlaceLocalTensorDecompositionUnitsEquiv
            (K := K) (L := L) w
            ((finitePlaceLocalTensorDecompositionUnitsEquiv
              (K := K) (L := L) w).symm y) wL ∈
          (absoluteValueCompletionIntegers wL.1
            (absoluteValueExtension_isNonarchimedean
              (HeightOneSpectrum.adicAbv K w)
              (HeightOneSpectrum.isNonarchimedean_adicAbv K w)
              wL)).units := by
      rw [(finitePlaceLocalTensorDecompositionUnitsEquiv
        (K := K) (L := L) w).apply_symm_apply]
      exact y.property wL (Set.mem_univ wL)
    simpa only [finitePlaceLocalTensorDecompositionUnitsEquiv_apply] using hy⟩
  left_inv x := by
    apply Subtype.ext
    exact
      (finitePlaceLocalTensorDecompositionUnitsEquiv
        (K := K) (L := L) w).symm_apply_apply x
  right_inv y := by
    apply Subtype.ext
    exact
      (finitePlaceLocalTensorDecompositionUnitsEquiv
        (K := K) (L := L) w).apply_symm_apply y
  map_mul' x y := by
    apply Subtype.ext
    exact
      (finitePlaceLocalTensorDecompositionUnitsEquiv
        (K := K) (L := L) w).map_mul x y

/-- Final local form: the integral tensor units are the product of the
intrinsic unit groups of all completion valuation rings above `w`. -/
noncomputable def
    relativeLocalTensorDecompositionIntegralUnitSubgroupEquivPiUnits
    (w : HeightOneSpectrum (𝓞 K)) :
    relativeLocalTensorDecompositionIntegralUnitSubgroup
        (K := K) (L := L) w ≃*
      ∀ wL : AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K w) L,
        (absoluteValueCompletionIntegers wL.1
          (absoluteValueExtension_isNonarchimedean
            (HeightOneSpectrum.adicAbv K w)
            (HeightOneSpectrum.isNonarchimedean_adicAbv K w)
            wL))ˣ :=
  (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivProduct
    (K := K) (L := L) w).trans
      (finitePlaceLocalTensorDecompositionIntegralUnitProductEquivPiUnits
        (K := K) (L := L) w)

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.SPlaces
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Finite-place support for relative ideles

This file packages a restricted-product assertion for relative ideles. At
every finite place outside a finite
set, a relative idele belongs to the actual product of valuation-ring
unit groups supplied by the completion decomposition. The resulting supported
subgroups are stable under the Galois action and exhaust the full
relative idele group.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

open CyclicCohomology


open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Relative ideles that are integral units in every local tensor
factor outside the finite set `S`. -/
noncomputable def relativeIdeleLocalTensorDecompositionSupportedSubgroup
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (RelativeIdeleGroup K L) :=
  ⨅ w : HeightOneSpectrum (𝓞 K),
    ⨅ (_ : w ∉ S),
      (relativeLocalTensorDecompositionIntegralUnitSubgroup
        (K := K) (L := L) w).comap
        (RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w)

omit [NumberField L] [IsGalois K L] in
/-- Membership in the supported relative-idele subgroup is exactly
valuation-ring integrality at every finite place outside `S`. -/
@[simp]
theorem mem_relativeIdeleLocalTensorDecompositionSupportedSubgroup_iff
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (z : RelativeIdeleGroup K L) :
    z ∈ relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S ↔
      ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
        RelativeLocalTensorDecompositionIntegralUnitAt
          (K := K) (L := L) w
          (RelativeIdeleGroup.finiteComponent
            (K := K) (L := L) w z) := by
  simp only [relativeIdeleLocalTensorDecompositionSupportedSubgroup,
    Subgroup.mem_iInf, Subgroup.mem_comap,
    mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff]

omit [NumberField L] [IsGalois K L] in
/-- Enlarging the exceptional set enlarges the supported subgroup. -/
theorem relativeIdeleLocalTensorDecompositionSupportedSubgroup_mono
    {S T : Finset (HeightOneSpectrum (𝓞 K))}
    (hST : S ⊆ T) :
    relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S ≤
      relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) T := by
  intro z hz
  rw [mem_relativeIdeleLocalTensorDecompositionSupportedSubgroup_iff] at hz ⊢
  intro w hw
  exact hz w (fun hws => hw (hST hws))

omit [IsGalois K L] in
/-- The explicit coefficient-and-lattice support of a relative idele
is an exceptional set witnessing restricted-product integrality. -/
theorem relativeIdele_mem_localTensorDecompositionSupportedSubgroup
    (z : RelativeIdeleGroup K L) :
    z ∈ relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L)
        (relativeIdeleLocalTensorDecompositionSupport
          (K := K) (L := L) z) := by
  rw [mem_relativeIdeleLocalTensorDecompositionSupportedSubgroup_iff]
  intro w hw
  exact
    relativeIdele_finiteComponent_localTensorDecompositionIntegralUnit_of_notMem
      (K := K) (L := L) z w hw

omit [IsGalois K L] in
/-- The finite-support subgroups exhaust the complete relative idele
group. -/
theorem iSup_relativeIdeleLocalTensorDecompositionSupportedSubgroup_eq_top :
    ⨆ S : Finset (HeightOneSpectrum (𝓞 K)),
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S =
      (⊤ : Subgroup (RelativeIdeleGroup K L)) := by
  apply top_unique
  intro z hz
  exact
    (le_iSup
      (fun S : Finset (HeightOneSpectrum (𝓞 K)) =>
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S)
      (relativeIdeleLocalTensorDecompositionSupport
        (K := K) (L := L) z))
      (relativeIdele_mem_localTensorDecompositionSupportedSubgroup
        (K := K) (L := L) z)

/-- The finite local factors of a relative `S`-idele: unrestricted
tensor units on `S`, and actual local tensor integral units away
from `S`. -/
abbrev RelativeFiniteSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∈ S},
      (w.1.adicCompletion K ⊗[K] L)ˣ) ×
    (∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
      relativeLocalTensorDecompositionIntegralUnitSubgroup
        (K := K) (L := L) w.1)

/-- The complete local-factor model attached to a finite support. -/
abbrev RelativeIdeleSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (∀ w : InfinitePlace K, (w.Completion ⊗[K] L)ˣ) ×
    RelativeFiniteSPlaceFactors (K := K) (L := L) S

/-- The same local-factor model after applying the local tensor decomposition at
every finite place. -/
abbrev RelativeIdeleSPlaceLocalTensorDecompositionFactors
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (∀ w : InfinitePlace K, (w.Completion ⊗[K] L)ˣ) ×
    ((∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∈ S},
        ∀ wL : AbsoluteValueExtension
            (HeightOneSpectrum.adicAbv K w.1) L,
          wL.1.Completionˣ) ×
      (∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
        ∀ wL : AbsoluteValueExtension
            (HeightOneSpectrum.adicAbv K w.1) L,
          (absoluteValueCompletionIntegers wL.1
            (absoluteValueExtension_isNonarchimedean
              (HeightOneSpectrum.adicAbv K w.1)
              (HeightOneSpectrum.isNonarchimedean_adicAbv
                K w.1) wL))ˣ))

/-- The componentwise local tensor decomposition identifies the finite tensor-unit
factors with products of the actual completion unit groups, retaining
valuation-ring units away from `S`. -/
noncomputable def
    relativeIdeleSPlaceFactorsEquivLocalTensorDecomposition
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    RelativeIdeleSPlaceFactors (K := K) (L := L) S ≃*
      RelativeIdeleSPlaceLocalTensorDecompositionFactors
        (K := K) (L := L) S :=
  (MulEquiv.refl
    (∀ w : InfinitePlace K,
      (w.Completion ⊗[K] L)ˣ)).prodCongr
    ((MulEquiv.piCongrRight fun w :
        {w : HeightOneSpectrum (𝓞 K) // w ∈ S} =>
      finitePlaceLocalTensorDecompositionUnitsEquiv
        (K := K) (L := L) w.1).prodCongr
      (MulEquiv.piCongrRight fun w :
          {w : HeightOneSpectrum (𝓞 K) // w ∉ S} =>
        relativeLocalTensorDecompositionIntegralUnitSubgroupEquivPiUnits
          (K := K) (L := L) w.1))

omit [NumberField L] [IsGalois K L] in
/-- Membership in the chosen basis lattice is exactly the coefficient
integrality needed by the restricted local-product model. -/
theorem relativeBasisIntegralAt_repr_mem
    (w : HeightOneSpectrum (𝓞 K))
    (x : w.adicCompletion K ⊗[K] L)
    (hx : RelativeBasisIntegralAt
      (K := K) (L := L) w x)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    (Algebra.TensorProduct.basis
        (w.adicCompletion K)
        (relativeExtensionBasis
          (K := K) (L := L))).repr x i ∈
      w.adicCompletionIntegers K := by
  classical
  rcases hx with ⟨c, rfl⟩
  simp
  rw [Finset.sum_eq_single i]
  · simpa only [Finsupp.single_eq_same] using (c i).property
  · intro j _ hji
    simp [hji]
  · simp

/-- Extract all local factors from an integrally supported
relative idele. -/
noncomputable def relativeIdeleSupportedComponents
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S →*
      RelativeIdeleSPlaceFactors (K := K) (L := L) S where
  toFun z :=
    ⟨fun w =>
        RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w z,
      ⟨fun w =>
          RelativeIdeleGroup.finiteComponent
            (K := K) (L := L) w.1 z,
        fun w =>
          ⟨RelativeIdeleGroup.finiteComponent
              (K := K) (L := L) w.1 z,
            (mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff
              (K := K) (L := L) w.1 _).2
              ((mem_relativeIdeleLocalTensorDecompositionSupportedSubgroup_iff
                (K := K) (L := L) S z).1 z.property
                w.1 w.2)⟩⟩⟩
  map_one' := by
    apply Prod.ext
    · funext w
      exact
        map_one
          (RelativeIdeleGroup.infiniteComponent
            (K := K) (L := L) w)
    · apply Prod.ext
      · funext w
        exact
          map_one
            (RelativeIdeleGroup.finiteComponent
              (K := K) (L := L) w.1)
      · funext w
        apply Subtype.ext
        exact
          map_one
            (RelativeIdeleGroup.finiteComponent
              (K := K) (L := L) w.1)
  map_mul' x y := by
    apply Prod.ext
    · funext w
      exact
        map_mul
          (RelativeIdeleGroup.infiniteComponent
            (K := K) (L := L) w)
          (x : RelativeIdeleGroup K L)
          (y : RelativeIdeleGroup K L)
    · apply Prod.ext
      · funext w
        exact
          map_mul
            (RelativeIdeleGroup.finiteComponent
              (K := K) (L := L) w.1)
            (x : RelativeIdeleGroup K L)
            (y : RelativeIdeleGroup K L)
      · funext w
        apply Subtype.ext
        exact
          map_mul
            (RelativeIdeleGroup.finiteComponent
              (K := K) (L := L) w.1)
            (x : RelativeIdeleGroup K L)
            (y : RelativeIdeleGroup K L)

omit [NumberField L] [IsGalois K L] in
/-- The infinite component of the displayed supported-factor map is the
original infinite component of the relative idele. -/
@[simp]
theorem relativeIdeleSupportedComponents_infinite
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (z : relativeIdeleLocalTensorDecompositionSupportedSubgroup
      (K := K) (L := L) S)
    (w : InfinitePlace K) :
    (relativeIdeleSupportedComponents
      (K := K) (L := L) S z).1 w =
      RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w z :=
  rfl

omit [NumberField L] [IsGalois K L] in
/-- At a finite place in `S`, the displayed supported-factor map is the
unrestricted finite component. -/
@[simp]
theorem relativeIdeleSupportedComponents_inside
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (z : relativeIdeleLocalTensorDecompositionSupportedSubgroup
      (K := K) (L := L) S)
    (w : {w : HeightOneSpectrum (𝓞 K) // w ∈ S}) :
    (relativeIdeleSupportedComponents
      (K := K) (L := L) S z).2.1 w =
      RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w.1 z :=
  rfl

omit [NumberField L] [IsGalois K L] in
/-- Outside `S`, coercing the integral factor back to tensor units recovers
the original finite component. -/
@[simp]
theorem relativeIdeleSupportedComponents_outside_coe
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (z : relativeIdeleLocalTensorDecompositionSupportedSubgroup
      (K := K) (L := L) S)
    (w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S}) :
    ((relativeIdeleSupportedComponents
        (K := K) (L := L) S z).2.2 w :
      (w.1.adicCompletion K ⊗[K] L)ˣ) =
      RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w.1 z :=
  rfl

omit [NumberField L] [IsGalois K L] in
/-- All local components determine a supported relative idele. -/
theorem relativeIdeleSupportedComponents_injective
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective
      (relativeIdeleSupportedComponents
        (K := K) (L := L) S) := by
  intro x y hxy
  apply Subtype.ext
  apply relativeIdeleLocalComponents_injective
  apply Prod.ext
  · funext w
    exact congrArg (fun q => q.1 w) hxy
  · funext w
    by_cases hw : w ∈ S
    · exact
        congrArg
          (fun q => q.2.1
            (⟨w, hw⟩ :
              {w : HeightOneSpectrum (𝓞 K) // w ∈ S}))
          hxy
    · exact
        congrArg Subtype.val
          (congrArg
            (fun q => q.2.2
              (⟨w, hw⟩ :
                {w : HeightOneSpectrum (𝓞 K) // w ∉ S}))
            hxy)

/-- Assemble the complete `S`-place factor family as restricted local
idele data.  Away from `S` and the finite discriminant set, the converse
part of the local tensor decomposition supplies the required coefficient integrality. -/
noncomputable def relativeLocalIdeleDataOfSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : RelativeIdeleSPlaceFactors (K := K) (L := L) S) :
    RelativeLocalIdeleData (K := K) (L := L) := by
  classical
  let f :
      ∀ w : HeightOneSpectrum (𝓞 K),
        (w.adicCompletion K ⊗[K] L)ˣ :=
    fun w =>
      if hw : w ∈ S then
        x.2.1 ⟨w, hw⟩
      else
        (x.2.2 ⟨w, hw⟩ :
          (w.adicCompletion K ⊗[K] L)ˣ)
  refine
    { infinite := x.1
      finite := f
      eventually_integral := ?_
      eventually_inverse_integral := ?_ }
  · intro i
    refine
      (S ∪ integralTensorComparisonBadPlaces
        (K := K) (L := L)).eventually_cofinite_notMem.mono ?_
    intro w hw
    have hwS : w ∉ S := by
      intro h
      exact hw (Finset.mem_union_left _ h)
    have hwBad :
        w ∉ integralTensorComparisonBadPlaces
          (K := K) (L := L) := by
      intro h
      exact hw (Finset.mem_union_right _ h)
    have hProp :
        RelativeLocalTensorDecompositionIntegralUnitAt
          (K := K) (L := L) w (f w) := by
      rw [show f w =
        (x.2.2 ⟨w, hwS⟩ :
          (w.adicCompletion K ⊗[K] L)ˣ) by
        simp [f, hwS]]
      exact
        (mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff
          (K := K) (L := L) w _).1
          (x.2.2 ⟨w, hwS⟩).property
    have hBasis :
        RelativeBasisIntegralUnitAt
          (K := K) (L := L) w (f w) :=
      localTensorDecompositionIntegralUnit_imp_relativeBasisIntegralUnitAt_of_notMem
        (K := K) (L := L) w hwBad hProp
    exact
      relativeBasisIntegralAt_repr_mem
        (K := K) (L := L) w (f w : _)
        hBasis.1 i
  · intro i
    refine
      (S ∪ integralTensorComparisonBadPlaces
        (K := K) (L := L)).eventually_cofinite_notMem.mono ?_
    intro w hw
    have hwS : w ∉ S := by
      intro h
      exact hw (Finset.mem_union_left _ h)
    have hwBad :
        w ∉ integralTensorComparisonBadPlaces
          (K := K) (L := L) := by
      intro h
      exact hw (Finset.mem_union_right _ h)
    have hProp :
        RelativeLocalTensorDecompositionIntegralUnitAt
          (K := K) (L := L) w (f w) := by
      rw [show f w =
        (x.2.2 ⟨w, hwS⟩ :
          (w.adicCompletion K ⊗[K] L)ˣ) by
        simp [f, hwS]]
      exact
        (mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff
          (K := K) (L := L) w _).1
          (x.2.2 ⟨w, hwS⟩).property
    have hBasis :
        RelativeBasisIntegralUnitAt
          (K := K) (L := L) w (f w) :=
      localTensorDecompositionIntegralUnit_imp_relativeBasisIntegralUnitAt_of_notMem
        (K := K) (L := L) w hwBad hProp
    exact
      relativeBasisIntegralAt_repr_mem
        (K := K) (L := L) w
        (((f w)⁻¹ : (w.adicCompletion K ⊗[K] L)ˣ) :
          w.adicCompletion K ⊗[K] L)
        hBasis.2 i

omit [IsGalois K L] in
/-- The assembled local-idele data has the prescribed infinite component. -/
@[simp]
theorem relativeLocalIdeleDataOfSPlaceFactors_infinite
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : RelativeIdeleSPlaceFactors (K := K) (L := L) S)
    (w : InfinitePlace K) :
    (relativeLocalIdeleDataOfSPlaceFactors
      (K := K) (L := L) S x).infinite w = x.1 w :=
  rfl

omit [IsGalois K L] in
/-- At a finite place in `S`, the assembled local-idele data has the
prescribed unrestricted component. -/
@[simp]
theorem relativeLocalIdeleDataOfSPlaceFactors_finite_inside
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : RelativeIdeleSPlaceFactors (K := K) (L := L) S)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∈ S) :
    (relativeLocalIdeleDataOfSPlaceFactors
      (K := K) (L := L) S x).finite w =
        x.2.1 ⟨w, hw⟩ := by
  simp [relativeLocalIdeleDataOfSPlaceFactors, hw]

omit [IsGalois K L] in
/-- At a finite place outside `S`, the assembled local-idele data is the
coercion of the prescribed integral component. -/
@[simp]
theorem relativeLocalIdeleDataOfSPlaceFactors_finite_outside
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : RelativeIdeleSPlaceFactors (K := K) (L := L) S)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ S) :
    (relativeLocalIdeleDataOfSPlaceFactors
      (K := K) (L := L) S x).finite w =
        (x.2.2 ⟨w, hw⟩ :
          (w.adicCompletion K ⊗[K] L)ˣ) := by
  simp [relativeLocalIdeleDataOfSPlaceFactors, hw]

/-- Assemble prescribed local factors into the actual supported
relative idele. -/
noncomputable def relativeIdeleOfSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : RelativeIdeleSPlaceFactors (K := K) (L := L) S) :
    relativeIdeleLocalTensorDecompositionSupportedSubgroup
      (K := K) (L := L) S := by
  refine
    ⟨relativeIdeleOfLocalData
        (K := K) (L := L)
        (relativeLocalIdeleDataOfSPlaceFactors
          (K := K) (L := L) S x), ?_⟩
  rw [mem_relativeIdeleLocalTensorDecompositionSupportedSubgroup_iff]
  intro w hw
  rw [relativeIdeleOfLocalData_finiteComponent,
    relativeLocalIdeleDataOfSPlaceFactors_finite_outside
      (K := K) (L := L) S x w hw]
  exact
    (mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff
      (K := K) (L := L) w _).1
      (x.2.2 ⟨w, hw⟩).property

omit [IsGalois K L] in
/-- The relative idele assembled from displayed `S`-place factors has the
prescribed infinite component. -/
@[simp]
theorem relativeIdeleOfSPlaceFactors_infiniteComponent
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : RelativeIdeleSPlaceFactors (K := K) (L := L) S)
    (w : InfinitePlace K) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (relativeIdeleOfSPlaceFactors
          (K := K) (L := L) S x) =
      x.1 w := by
  rw [relativeIdeleOfSPlaceFactors,
    relativeIdeleOfLocalData_infiniteComponent]
  rfl

omit [IsGalois K L] in
/-- At a finite place in `S`, the assembled relative idele has the
prescribed unrestricted component. -/
@[simp]
theorem relativeIdeleOfSPlaceFactors_finiteComponent_inside
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : RelativeIdeleSPlaceFactors (K := K) (L := L) S)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∈ S) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (relativeIdeleOfSPlaceFactors
          (K := K) (L := L) S x) =
      x.2.1 ⟨w, hw⟩ := by
  rw [relativeIdeleOfSPlaceFactors,
    relativeIdeleOfLocalData_finiteComponent,
    relativeLocalIdeleDataOfSPlaceFactors_finite_inside
      (K := K) (L := L) S x w hw]

omit [IsGalois K L] in
/-- At a finite place outside `S`, the assembled relative idele has the
coercion of the prescribed integral component. -/
@[simp]
theorem relativeIdeleOfSPlaceFactors_finiteComponent_outside
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : RelativeIdeleSPlaceFactors (K := K) (L := L) S)
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ S) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (relativeIdeleOfSPlaceFactors
          (K := K) (L := L) S x) =
      (x.2.2 ⟨w, hw⟩ :
        (w.adicCompletion K ⊗[K] L)ˣ) := by
  rw [relativeIdeleOfSPlaceFactors,
    relativeIdeleOfLocalData_finiteComponent,
    relativeLocalIdeleDataOfSPlaceFactors_finite_outside
      (K := K) (L := L) S x w hw]

omit [IsGalois K L] in
/-- Every complete family of local factors is realized by a supported
relative idele. -/
theorem relativeIdeleSupportedComponents_surjective
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (relativeIdeleSupportedComponents
        (K := K) (L := L) S) := by
  intro x
  refine
    ⟨relativeIdeleOfSPlaceFactors
        (K := K) (L := L) S x, ?_⟩
  apply Prod.ext
  · funext w
    exact
      relativeIdeleOfSPlaceFactors_infiniteComponent
        (K := K) (L := L) S x w
  · apply Prod.ext
    · funext w
      exact
        relativeIdeleOfSPlaceFactors_finiteComponent_inside
          (K := K) (L := L) S x w.1 w.2
    · funext w
      apply Subtype.ext
      exact
        relativeIdeleOfSPlaceFactors_finiteComponent_outside
          (K := K) (L := L) S x w.1 w.2

/-- The exact relative finite-support decomposition:

`I_{L/K}^S` is the product of all archimedean tensor-unit factors,
the unrestricted finite tensor-unit factors over `S`, and the genuine
valuation-ring unit factors away from `S`. -/
noncomputable def relativeIdeleSupportedEquivSPlaceFactors
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S ≃*
      RelativeIdeleSPlaceFactors (K := K) (L := L) S :=
  MulEquiv.ofBijective
    (relativeIdeleSupportedComponents
      (K := K) (L := L) S)
    ⟨relativeIdeleSupportedComponents_injective
        (K := K) (L := L) S,
      relativeIdeleSupportedComponents_surjective
        (K := K) (L := L) S⟩

/-- The natural Galois action restricts to every finite-support
subgroup. -/
@[reducible]
noncomputable def
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction
      (L ≃ₐ[K] L)
      (relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S) := by
  letI :=
    relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
  exact
    { smul := fun σ z =>
        ⟨σ • (z : RelativeIdeleGroup K L), by
          rw [mem_relativeIdeleLocalTensorDecompositionSupportedSubgroup_iff]
          intro w hw
          let :=
            scalarTensorUnitsAction
              (K := K) (L := L)
              (A := w.adicCompletion K)
          rw [RelativeIdeleGroup.finiteComponent_smul]
          exact
            relativeLocalTensorDecompositionIntegralUnitAt_smul
              (K := K) (L := L) w σ
              (RelativeIdeleGroup.finiteComponent
                (K := K) (L := L) w z)
              ((mem_relativeIdeleLocalTensorDecompositionSupportedSubgroup_iff
                (K := K) (L := L) S z).1 z.property w hw)⟩
      one_smul := by
        intro z
        apply Subtype.ext
        change
          (1 : L ≃ₐ[K] L) •
              (z : RelativeIdeleGroup K L) =
            (z : RelativeIdeleGroup K L)
        exact one_smul (L ≃ₐ[K] L) _
      mul_smul := by
        intro σ τ z
        apply Subtype.ext
        exact
          mul_smul σ τ
            (z : RelativeIdeleGroup K L)
      smul_one := by
        intro σ
        apply Subtype.ext
        change
          σ • (1 : RelativeIdeleGroup K L) = 1
        exact smul_one σ
      smul_mul := by
        intro σ x y
        apply Subtype.ext
        exact
          smul_mul' σ
            (x : RelativeIdeleGroup K L)
            (y : RelativeIdeleGroup K L) }

omit [NumberField L] [IsGalois K L] in
/-- Coercing the supported-subgroup action to the relative idele group
recovers the ambient Galois action. -/
@[simp]
theorem
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction_coe
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (z : relativeIdeleLocalTensorDecompositionSupportedSubgroup
      (K := K) (L := L) S) :
    letI :=
      relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
        (K := K) (L := L) S
    ((σ • z :
        relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S) :
      RelativeIdeleGroup K L) =
      letI :=
        relativeIdeleRestrictedMulDistribMulAction
          (K := K) (L := L)
      σ • (z : RelativeIdeleGroup K L) :=
  rfl

/-- Coordinatewise Galois action on the complete local-factor model. -/
@[reducible]
noncomputable def relativeIdeleSPlaceFactorsAction
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction
      (L ≃ₐ[K] L)
      (RelativeIdeleSPlaceFactors
        (K := K) (L := L) S) := by
  letI : ∀ w : InfinitePlace K,
      MulDistribMulAction
        (L ≃ₐ[K] L) (w.Completion ⊗[K] L)ˣ :=
    fun w =>
      scalarTensorUnitsAction
        (K := K) (L := L) (A := w.Completion)
  letI : MulDistribMulAction
      (L ≃ₐ[K] L)
      (∀ w : InfinitePlace K,
        (w.Completion ⊗[K] L)ˣ) :=
    piMulDistribMulAction
      (L ≃ₐ[K] L)
      (fun w : InfinitePlace K =>
        (w.Completion ⊗[K] L)ˣ)
  letI : ∀ w :
      {w : HeightOneSpectrum (𝓞 K) // w ∈ S},
      MulDistribMulAction
        (L ≃ₐ[K] L)
        (w.1.adicCompletion K ⊗[K] L)ˣ :=
    fun w =>
      scalarTensorUnitsAction
        (K := K) (L := L)
        (A := w.1.adicCompletion K)
  letI : MulDistribMulAction
      (L ≃ₐ[K] L)
      (∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∈ S},
        (w.1.adicCompletion K ⊗[K] L)ˣ) :=
    piMulDistribMulAction
      (L ≃ₐ[K] L)
      (fun w :
        {w : HeightOneSpectrum (𝓞 K) // w ∈ S} =>
          (w.1.adicCompletion K ⊗[K] L)ˣ)
  letI : ∀ w :
      {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
      MulDistribMulAction
        (L ≃ₐ[K] L)
        (relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w.1) :=
    fun w =>
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w.1
  letI : MulDistribMulAction
      (L ≃ₐ[K] L)
      (∀ w : {w : HeightOneSpectrum (𝓞 K) // w ∉ S},
        relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w.1) :=
    piMulDistribMulAction
      (L ≃ₐ[K] L)
      (fun w :
        {w : HeightOneSpectrum (𝓞 K) // w ∉ S} =>
          relativeLocalTensorDecompositionIntegralUnitSubgroup
            (K := K) (L := L) w.1)
  exact inferInstance

omit [NumberField L] [IsGalois K L] in
set_option synthInstance.maxHeartbeats 100000 in
/-- The complete local-component map is equivariant. -/
theorem relativeIdeleSupportedComponents_smul
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (z : relativeIdeleLocalTensorDecompositionSupportedSubgroup
      (K := K) (L := L) S) :
    letI :=
      relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
        (K := K) (L := L) S
    letI :=
      relativeIdeleSPlaceFactorsAction
        (K := K) (L := L) S
    relativeIdeleSupportedComponents
        (K := K) (L := L) S (σ • z) =
      σ • relativeIdeleSupportedComponents
        (K := K) (L := L) S z := by
  let :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  let :=
    relativeIdeleSPlaceFactorsAction
      (K := K) (L := L) S
  apply Prod.ext
  · funext w
    let :=
      scalarTensorUnitsAction
        (K := K) (L := L) (A := w.Completion)
    exact
      RelativeIdeleGroup.infiniteComponent_smul
        (K := K) (L := L) w σ z
  · apply Prod.ext
    · funext w
      let :=
        scalarTensorUnitsAction
          (K := K) (L := L)
          (A := w.1.adicCompletion K)
      exact
        RelativeIdeleGroup.finiteComponent_smul
          (K := K) (L := L) w.1 σ z
    · funext w
      apply Subtype.ext
      let :=
        scalarTensorUnitsAction
          (K := K) (L := L)
          (A := w.1.adicCompletion K)
      exact
        RelativeIdeleGroup.finiteComponent_smul
          (K := K) (L := L) w.1 σ z

end

end
