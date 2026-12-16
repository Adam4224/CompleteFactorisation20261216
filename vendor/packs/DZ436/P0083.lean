-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0080
public import DZ436.P0063
public import DZ436.P0076
public import DZ436.P0047
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.LocalComponent
public import DZ436.P0003
public import DZ436.P0073
public import DZ436.P0040
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import DZ436.P0065
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.Support
public import DZ436.P0027
public import DZ436.P0033
public import DZ436.P0023
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import DZ436.P0059
public import DZ436.P0058

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormApproximation.FinitePlaces
section

















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/














set_option autoImplicit false

/-!
# Weak approximation for actual local norm quotients

For a finite Galois extension `L / K` and a finite set `S` of finite
places of `K`, this file chooses an actual extension of every `v ∈ S`,
forms the corresponding algebraic localization `L_w / K_v`, and
transports its local norm subgroup to mathlib's concrete adic
completion.  These transported norm subgroups are open.  Multiplicative
weak approximation therefore gives a surjection

`Kˣ → ∏ v ∈ S, K_vˣ / N(L_wˣ)`.

All choices are made from the extension theorem for absolute values;
none of the local conclusions is included as input data.
-/

open scoped NumberField Classical NNReal
open NumberField IsDedekindDomain

noncomputable section

open LocalClassFieldTheory


open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The canonical dense embedding used to compare the absolute-value
completion at `v` with the concrete adic completion. -/
noncomputable def finitePlaceCompletionBaseMap
    (v : HeightOneSpectrum (𝓞 K)) :
    WithAbs (NumberField.HeightOneSpectrum.adicAbv K v) →+*
      v.adicCompletion K :=
  (FinitePlace.embedding v).comp
    (WithAbs.equiv
      (NumberField.HeightOneSpectrum.adicAbv K v)).toRingHom

@[simp]
theorem finitePlaceCompletionBaseMap_apply
    (v : HeightOneSpectrum (𝓞 K))
    (x : WithAbs
      (NumberField.HeightOneSpectrum.adicAbv K v)) :
    finitePlaceCompletionBaseMap v x =
      FinitePlace.embedding v
        (WithAbs.equiv
          (NumberField.HeightOneSpectrum.adicAbv K v) x) :=
  rfl

theorem finitePlaceCompletionBaseMap_norm
    (v : HeightOneSpectrum (𝓞 K))
    (x : WithAbs
      (NumberField.HeightOneSpectrum.adicAbv K v)) :
    ‖finitePlaceCompletionBaseMap v x‖ = ‖x‖ := by
  rw [finitePlaceCompletionBaseMap_apply,
    FinitePlace.norm_embedding]
  rfl

/-- The base embedding is an isometry. -/
theorem finitePlaceCompletionBaseMap_isometry
    (v : HeightOneSpectrum (𝓞 K)) :
    Isometry (finitePlaceCompletionBaseMap v) :=
  AddMonoidHomClass.isometry_of_norm _
    (finitePlaceCompletionBaseMap_norm v)

/-- Extension of the base embedding to the absolute-value completion. -/
noncomputable def finitePlaceCompletionRingHom
    (v : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K v).Completion →+*
      v.adicCompletion K :=
  (UniformSpace.Completion.extensionHom
    (finitePlaceCompletionBaseMap v)
    (finitePlaceCompletionBaseMap_isometry v).continuous).comp AbsoluteValue.Completion.toCompletion

@[simp]
theorem finitePlaceCompletionRingHom_coe
    (v : HeightOneSpectrum (𝓞 K))
    (x : WithAbs
      (NumberField.HeightOneSpectrum.adicAbv K v)) :
    finitePlaceCompletionRingHom v
        (x :
          (NumberField.HeightOneSpectrum.adicAbv K v).Completion) =
      finitePlaceCompletionBaseMap v x := by
  rw [finitePlaceCompletionRingHom, RingHom.comp_apply, AbsoluteValue.Completion.toCompletion_coe]
  exact UniformSpace.Completion.extensionHom_coe
    (finitePlaceCompletionBaseMap v)
    (finitePlaceCompletionBaseMap_isometry v).continuous x

theorem finitePlaceCompletionRingHom_isometry
    (v : HeightOneSpectrum (𝓞 K)) :
    Isometry (finitePlaceCompletionRingHom v) :=
  (finitePlaceCompletionBaseMap_isometry v).completion_extension.comp
    (AbsoluteValue.Completion.isometry_toCompletion (NumberField.HeightOneSpectrum.adicAbv K v))

/-- The completed comparison map is onto the concrete adic
completion. -/
theorem finitePlaceCompletionRingHom_surjective
    (v : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective (finitePlaceCompletionRingHom v) := by
  let f := finitePlaceCompletionRingHom v
  have hrangeClosed : IsClosed (Set.range f) :=
    (finitePlaceCompletionRingHom_isometry v).isClosedEmbedding.isClosed_range
  have hdense :
      DenseRange (algebraMap K (v.adicCompletion K)) :=
    v.denseRange_algebraMap K
  have hrange :
      Set.range (algebraMap K (v.adicCompletion K)) ⊆
        Set.range f := by
    rintro _ ⟨x, rfl⟩
    let x' : WithAbs
        (NumberField.HeightOneSpectrum.adicAbv K v) :=
      (WithAbs.equiv
        (NumberField.HeightOneSpectrum.adicAbv K v)).symm x
    refine
      ⟨(x' :
          (NumberField.HeightOneSpectrum.adicAbv K v).Completion),
        ?_⟩
    rw [finitePlaceCompletionRingHom_coe]
    rfl
  intro x
  have hx :
      x ∈ closure
        (Set.range (algebraMap K (v.adicCompletion K))) := by
    rw [hdense.closure_range]
    trivial
  exact closure_minimal hrange hrangeClosed hx

/-- The two concrete models of `K_v` are canonically isomorphic. -/
noncomputable def finitePlaceCompletionRingEquiv
    (v : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K v).Completion ≃+*
      v.adicCompletion K :=
  RingEquiv.ofBijective (finitePlaceCompletionRingHom v)
    ⟨(finitePlaceCompletionRingHom_isometry v).injective,
      finitePlaceCompletionRingHom_surjective v⟩

/-- The preceding ring equivalence, with its native topologies. -/
noncomputable def finitePlaceCompletionContinuousMulEquiv
    (v : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K v).Completion ≃ₜ*
      v.adicCompletion K where
  __ := (finitePlaceCompletionRingEquiv v).toMulEquiv
  continuous_toFun :=
    (finitePlaceCompletionRingHom_isometry v).continuous
  continuous_invFun :=
    ((finitePlaceCompletionRingHom_isometry v).right_inv
      (finitePlaceCompletionRingEquiv v).right_inv).continuous

/-- The induced topological multiplicative equivalence on unit
groups. -/
noncomputable def finitePlaceCompletionUnitsContinuousMulEquiv
    (v : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ ≃ₜ*
      (v.adicCompletion K)ˣ :=
  Units.mapContinuousMulEquiv
    (finitePlaceCompletionContinuousMulEquiv v)

/-- The chosen extension of the `v`-adic absolute value to `L`.
The embedding is supplied by algebraic closedness of the completion's
algebraic closure. -/
noncomputable def chosenFinitePlaceExtension
    (v : HeightOneSpectrum (𝓞 K)) :
    AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L :=
  pullbackAbsoluteValueExtension
    (NumberField.HeightOneSpectrum.adicAbv K v)
    (RayClass.adicAbv_isNontrivial v)
    IsAlgClosed.lift

/-- The chosen actual localization `L_w` above the finite place `v`. -/
abbrev ChosenFinitePlaceLocalizedCompletion
    (v : HeightOneSpectrum (𝓞 K)) :=
  LocalizedCompletion
    (NumberField.HeightOneSpectrum.adicAbv K v)
    (chosenFinitePlaceExtension (L := L) v)

/-- The concrete local norm subgroup at `v`.  It is first formed in the
absolute-value completion model and then transported to the adic
completion used by the idele library. -/
noncomputable def chosenFinitePlaceLocalNormSubgroup
    (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup (v.adicCompletion K)ˣ := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  letI hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := LocalizedCompletion vK w
  let e :
      vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  exact
    (localNormSubgroup vK.Completion E).map
      e.toMonoidHom

/-- The local norm subgroup transported to the actual finite idele
coordinate is open. -/
theorem chosenFinitePlaceLocalNormSubgroup_isOpen
    (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen
      (chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v :
        Set (v.adicCompletion K)ˣ) := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let := localizedCompletionGlobalAlgebra vK w
  let := localizedCompletionIsScalarTower vK w
  let E := LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    localizedCompletionModuleFinite vK hvK w
  let : IsGalois vK.Completion E :=
    HilbertRamification.algebraicLocalization_isGalois vK w
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField
      vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v)
  let : IsUltrametricDist vK.Completion :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (AbsoluteValue.completionAbsoluteValue_isNonarchimedean
        vK
        (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
          K v))
  let : Valued vK.Completion ℝ≥0 :=
    NormedField.toValued
  let vC : Valuation vK.Completion ℝ≥0 := Valued.v
  let : vC.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation
        (K := vK.Completion)).IsNontrivial)
  let : ValuativeRel vK.Completion :=
    ValuativeRel.ofValuation vC
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vC).2
      inferInstance
  let : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  let : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let e :
      vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  have hN :
      IsOpen
        (localNormSubgroup vK.Completion E :
          Set vK.Completionˣ) :=
    LocalClassFieldTheory.localNormSubgroup_isOpen
      vK.Completion E
  change IsOpen
    (e '' (localNormSubgroup vK.Completion E :
      Set vK.Completionˣ))
  exact e.isOpenMap _ hN

/-- The actual local norm quotient in the concrete finite-place
completion used by ideles. -/
abbrev ChosenFinitePlaceNormQuotient
    (v : HeightOneSpectrum (𝓞 K)) :=
  (v.adicCompletion K)ˣ ⧸
    chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v

/-- The same local quotient in the absolute-value completion and
`LocalizedCompletion` model used by local class field theory. -/
noncomputable def ChosenFinitePlaceIntrinsicNormQuotient
    (v : HeightOneSpectrum (𝓞 K)) : Type := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  exact
    NormQuotient vK.Completion
      (LocalizedCompletion vK w)

noncomputable instance
    chosenFinitePlaceIntrinsicNormQuotientCommGroup
    (v : HeightOneSpectrum (𝓞 K)) :
    CommGroup
      (ChosenFinitePlaceIntrinsicNormQuotient
        (K := K) (L := L) v) := by
  unfold ChosenFinitePlaceIntrinsicNormQuotient
  infer_instance

/-- Comparison between the intrinsic local-class-field norm quotient
and the concrete quotient occurring in the finite idele coordinate. -/
noncomputable def chosenFinitePlaceNormQuotientEquiv
    (v : HeightOneSpectrum (𝓞 K)) :
    ChosenFinitePlaceIntrinsicNormQuotient
        (K := K) (L := L) v ≃*
      ChosenFinitePlaceNormQuotient
        (K := K) (L := L) v := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := LocalizedCompletion vK w
  let e :
      vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  let N := localNormSubgroup vK.Completion E
  have heq :
      N.map e.toMonoidHom =
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v :=
    rfl
  exact
    (normQuotientConcreteEquiv vK.Completion E).trans
      (QuotientGroup.congr N
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v)
        e heq)

omit [FiniteDimensional K L] in
@[simp]
theorem chosenFinitePlaceNormQuotientEquiv_normClass
    (v : HeightOneSpectrum (𝓞 K))
    (x :
      (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ) :
    let vK :=
      NumberField.HeightOneSpectrum.adicAbv K v
    let w := chosenFinitePlaceExtension (L := L) v
    let hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    let : SMul K w.1.Completion := hK.toSMul
    let : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    chosenFinitePlaceNormQuotientEquiv
        (K := K) (L := L) v
        (normClass vK.Completion
          (LocalizedCompletion vK w) x) =
      QuotientGroup.mk'
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v)
        (finitePlaceCompletionUnitsContinuousMulEquiv v x) := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  rfl

/-- Product comparison over a finite set of places. -/
noncomputable def chosenFinitePlaceNormQuotientFamilyEquiv
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (∀ v : ↥S,
        ChosenFinitePlaceIntrinsicNormQuotient
          (K := K) (L := L) v.1) ≃*
      (∀ v : ↥S,
        ChosenFinitePlaceNormQuotient
          (K := K) (L := L) v.1) :=
  MulEquiv.piCongrRight fun v ↦
    chosenFinitePlaceNormQuotientEquiv
      (K := K) (L := L) v.1

/-- The diagonal map from global units to the chosen finite family of
actual local norm quotients. -/
noncomputable def principalLocalNormQuotientMap
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Kˣ →*
      (∀ v : ↥S,
        ChosenFinitePlaceNormQuotient
          (K := K) (L := L) v.1) :=
  IdeleGroup.principalLocalQuotientMap S
    (fun v ↦ chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v.1)

omit [FiniteDimensional K L] in
@[simp]
theorem principalLocalNormQuotientMap_apply
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Kˣ) (v : ↥S) :
    principalLocalNormQuotientMap
        (K := K) (L := L) S x v =
      QuotientGroup.mk'
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v.1)
        ((IdeleGroup.principalIdele K x).2 v.1) :=
  rfl

/-- Actual multiplicative local norm approximation: every prescribed
finite family of classes modulo `N(L_wˣ)` is represented by one global
element of `Kˣ`. -/
theorem principalLocalNormQuotientMap_surjective
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (principalLocalNormQuotientMap
        (K := K) (L := L) S) :=
  IdeleGroup.principalLocalQuotientMap_surjective
    S
    (fun v ↦ chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v.1)
    (fun v ↦
      chosenFinitePlaceLocalNormSubgroup_isOpen
        (K := K) (L := L) v.1)

/-- The same diagonal approximation map with target written directly as
a product of `LocalFieldTheory.NormQuotient`s. -/
noncomputable def principalIntrinsicLocalNormQuotientMap
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Kˣ →*
      (∀ v : ↥S,
        ChosenFinitePlaceIntrinsicNormQuotient
          (K := K) (L := L) v.1) :=
  (chosenFinitePlaceNormQuotientFamilyEquiv
    (K := K) (L := L) S).symm.toMonoidHom.comp
      (principalLocalNormQuotientMap
        (K := K) (L := L) S)

/-- Surjectivity in the intrinsic `NormQuotient` model. -/
theorem principalIntrinsicLocalNormQuotientMap_surjective
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (principalIntrinsicLocalNormQuotientMap
        (K := K) (L := L) S) := by
  intro q
  let E :=
    chosenFinitePlaceNormQuotientFamilyEquiv
      (K := K) (L := L) S
  obtain ⟨x, hx⟩ :=
    principalLocalNormQuotientMap_surjective
      (K := K) (L := L) S (E q)
  refine ⟨x, ?_⟩
  change E.symm
      (principalLocalNormQuotientMap
        (K := K) (L := L) S x) = q
  rw [hx, E.symm_apply_apply]

omit [FiniteDimensional K L] in
/-- Kernel membership has the expected simultaneous local-norm
description. -/
theorem mem_ker_principalLocalNormQuotientMap_iff
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : Kˣ) :
    x ∈
        (principalLocalNormQuotientMap
          (K := K) (L := L) S).ker ↔
      ∀ v : ↥S,
        (IdeleGroup.principalIdele K x).2 v.1 ∈
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v.1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx v
    exact
      (QuotientGroup.eq_one_iff _).mp
        (congrFun hx v)
  · intro hx
    funext v
    exact
      (QuotientGroup.eq_one_iff _).mpr
        (hx v)

omit [FiniteDimensional K L] in
/-- The kernel is the intersection of the pullbacks of the actual local
norm subgroups. -/
theorem principalLocalNormQuotientMap_ker
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (principalLocalNormQuotientMap
      (K := K) (L := L) S).ker =
      ⨅ v : ↥S,
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v.1).comap
          ((IdeleGroup.finiteComponent v.1).comp
            (IdeleGroup.principalIdele K)) := by
  ext x
  rw [mem_ker_principalLocalNormQuotientMap_iff]
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  rfl

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.FinitePlaceTensorNorm
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Tensor norm images at actual finite places

This file specializes the local tensor norm calculation to a height-one
prime of a number field.  The canonical comparison

`(K, |·|_v)^∧ ≃ K_v`

identifies the determinant norm on
`(K, |·|_v)^∧ ⊗[K] L` with the determinant norm on the concrete tensor
factor `K_v ⊗[K] L` used by relative ideles.  Consequently its image is
the chosen open local norm subgroup from `LocalNormApproximation`.

The finite component of every global relative-idele norm therefore lies
in that subgroup, and its corresponding local quotient class is one.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

open LocalClassFieldTheory


open AlgebraicNumberTheory.Valuations
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The canonical completion comparison as a `K`-algebra
equivalence. -/
noncomputable def finitePlaceCompletionAlgEquiv
    (v : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K v).Completion ≃ₐ[K]
      v.adicCompletion K where
  __ := finitePlaceCompletionRingEquiv v
  commutes' x := by
    change finitePlaceCompletionRingHom v
        (AbsoluteValue.toCompletion (NumberField.HeightOneSpectrum.adicAbv K v) x) =
      algebraMap K (v.adicCompletion K) x
    rw [AbsoluteValue.toCompletion_apply, finitePlaceCompletionRingHom_coe]
    rfl

/-- Base change of the first tensor factor gives the concrete tensor
algebra at `v`. -/
noncomputable def finitePlaceLocalTensorAlgEquiv
    (v : HeightOneSpectrum (𝓞 K)) :
    LocalTensorAlgebra (L := L)
        (NumberField.HeightOneSpectrum.adicAbv K v) ≃ₐ[K]
      v.adicCompletion K ⊗[K] L :=
  Algebra.TensorProduct.congr
    (finitePlaceCompletionAlgEquiv v)
    (AlgEquiv.refl : L ≃ₐ[K] L)

/-- The induced equivalence on tensor-algebra unit groups. -/
noncomputable def finitePlaceLocalTensorUnitsEquiv
    (v : HeightOneSpectrum (𝓞 K)) :
    (LocalTensorAlgebra (L := L)
      (NumberField.HeightOneSpectrum.adicAbv K v))ˣ ≃*
      (v.adicCompletion K ⊗[K] L)ˣ :=
  Units.mapEquiv
    (finitePlaceLocalTensorAlgEquiv
      (K := K) (L := L) v).toMulEquiv

omit [NumberField L] [IsGalois K L] in
/-- The completed-base comparison intertwines the two determinant norm
maps. -/
theorem finitePlaceLocalTensorNorm_commutes
    (v : HeightOneSpectrum (𝓞 K))
    (z :
      (LocalTensorAlgebra (L := L)
        (NumberField.HeightOneSpectrum.adicAbv K v))ˣ) :
    finitePlaceCompletionUnitsContinuousMulEquiv v
        (localTensorDetNorm
          (K := K) (L := L)
          (NumberField.HeightOneSpectrum.adicAbv K v) z) =
      _root_.localTensorNorm
        (K := K) (L := L) v
        (finitePlaceLocalTensorUnitsEquiv
          (K := K) (L := L) v z) := by
  apply Units.ext
  exact
    _root_.map_norm_tensorProduct_baseChange
      (K := K) (L := L)
      (finitePlaceCompletionAlgEquiv v).toAlgHom
      (z : LocalTensorAlgebra (L := L)
        (NumberField.HeightOneSpectrum.adicAbv K v))

omit [NumberField L] [IsGalois K L] in
/-- Before choosing a localization, the concrete determinant-norm
image is the transport of the absolute-value tensor norm image. -/
theorem finitePlaceLocalTensorNorm_range_eq_transport
    (v : HeightOneSpectrum (𝓞 K)) :
    (_root_.localTensorNorm
        (K := K) (L := L) v).range =
      (localTensorNormSubgroup
        (K := K) (L := L)
        (NumberField.HeightOneSpectrum.adicAbv K v)).map
          (finitePlaceCompletionUnitsContinuousMulEquiv
            v).toMonoidHom := by
  let T :=
    finitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v
  let e :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  ext x
  constructor
  · rintro ⟨z, hz⟩
    refine
      ⟨localTensorDetNorm
          (K := K) (L := L)
          (NumberField.HeightOneSpectrum.adicAbv K v)
          (T.symm z),
        ⟨T.symm z, rfl⟩, ?_⟩
    calc
      e
          (localTensorDetNorm
            (K := K) (L := L)
            (NumberField.HeightOneSpectrum.adicAbv K v)
            (T.symm z)) =
          _root_.localTensorNorm
            (K := K) (L := L) v
            (T (T.symm z)) :=
        finitePlaceLocalTensorNorm_commutes
          (K := K) (L := L) v (T.symm z)
      _ =
          _root_.localTensorNorm
            (K := K) (L := L) v z := by
        rw [T.apply_symm_apply]
      _ = x := hz
  · rintro ⟨y, ⟨z, hz⟩, hy⟩
    refine ⟨T z, ?_⟩
    calc
      _root_.localTensorNorm
          (K := K) (L := L) v (T z) =
          e
            (localTensorDetNorm
              (K := K) (L := L)
              (NumberField.HeightOneSpectrum.adicAbv K v) z) :=
        (finitePlaceLocalTensorNorm_commutes
          (K := K) (L := L) v z).symm
      _ = e y := congrArg e hz
      _ = x := hy

omit [NumberField L] in
/-- **Actual finite-place tensor norm image.**  The image of the
determinant norm on `K_v ⊗[K] L` is exactly the chosen local field-norm
subgroup in the concrete finite idele coordinate. -/
theorem finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
    (v : HeightOneSpectrum (𝓞 K)) :
    (_root_.localTensorNorm
        (K := K) (L := L) v).range =
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := LocalizedCompletion vK w
  let : Module.Finite vK.Completion E :=
    localizedCompletionModuleFinite vK hvK w
  rw [finitePlaceLocalTensorNorm_range_eq_transport
    (K := K) (L := L) v]
  change
    (localTensorNormSubgroup
      (K := K) (L := L) vK).map
        (finitePlaceCompletionUnitsContinuousMulEquiv
          v).toMonoidHom =
      (localNormSubgroup vK.Completion E).map
        (finitePlaceCompletionUnitsContinuousMulEquiv
          v).toMonoidHom
  rw [localTensorNormSubgroup_eq_localNormSubgroup
    (K := K) (L := L) vK w hvK]

omit [NumberField L] in
/-- The quotient projection whose kernel is the finite-place tensor
norm image. -/
noncomputable def finitePlaceTensorNormClass
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →*
      ChosenFinitePlaceNormQuotient
        (K := K) (L := L) v :=
  QuotientGroup.mk'
    (chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)

omit [NumberField L] in
/-- A concrete local class is trivial exactly when its representative
is a determinant norm from `K_v ⊗[K] L`. -/
theorem finitePlaceTensorNormClass_eq_one_iff
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    finitePlaceTensorNormClass
        (K := K) (L := L) v x = 1 ↔
      ∃ z : (v.adicCompletion K ⊗[K] L)ˣ,
        _root_.localTensorNorm
          (K := K) (L := L) v z = x := by
  change
    QuotientGroup.mk'
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v) x = 1 ↔ _
  constructor
  · intro hx
    have hxmem :
        x ∈ chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v :=
      (QuotientGroup.eq_one_iff
        (N := chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v)
        (x := x)).mp hx
    rw [← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
      (K := K) (L := L) v] at hxmem
    exact hxmem
  · intro hx
    apply
      (QuotientGroup.eq_one_iff
        (N := chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v)
        (x := x)).mpr
    rw [← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
      (K := K) (L := L) v]
    exact hx

omit [NumberField L] in
/-- The kernel of the concrete quotient projection is precisely the
finite-place determinant norm image. -/
theorem finitePlaceTensorNormClass_ker
    (v : HeightOneSpectrum (𝓞 K)) :
    (finitePlaceTensorNormClass
      (K := K) (L := L) v).ker =
      (_root_.localTensorNorm
        (K := K) (L := L) v).range := by
  ext x
  rw [MonoidHom.mem_ker,
    finitePlaceTensorNormClass_eq_one_iff
      (K := K) (L := L) v]
  rfl

omit [NumberField L] in
/-- Every finite component of a global relative-idele norm lies in the
chosen local norm subgroup. -/
theorem relativeIdeleNorm_finiteComponent_mem_chosenLocalNormSubgroup
    (v : HeightOneSpectrum (𝓞 K))
    (a : RelativeIdeleGroup K L) :
    IdeleGroup.finiteComponent v
        (RelativeIdeleGroup.norm K L a) ∈
      chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v := by
  rw [← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
    (K := K) (L := L) v]
  exact
    ⟨RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) v a,
      (RelativeIdeleGroup.finiteComponent_norm
        (K := K) (L := L) v a).symm⟩

omit [NumberField L] in
/-- Hence the local tensor-norm class of every finite component of a
global relative-idele norm is trivial. -/
@[simp]
theorem finitePlaceTensorNormClass_relativeIdeleNorm
    (v : HeightOneSpectrum (𝓞 K))
    (a : RelativeIdeleGroup K L) :
    finitePlaceTensorNormClass
        (K := K) (L := L) v
        (IdeleGroup.finiteComponent v
          (RelativeIdeleGroup.norm K L a)) = 1 := by
  rw [finitePlaceTensorNormClass_eq_one_iff
    (K := K) (L := L) v]
  exact
    ⟨RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) v a,
      (RelativeIdeleGroup.finiteComponent_norm
        (K := K) (L := L) v a).symm⟩

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.FinitePlace
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Decomposition groups and complete splitting at finite places

For a finite Galois extension of number fields `L / K`, this file
attaches an actual decomposition subgroup to every finite place of
`K`.  The extension of the adic absolute value is the one constructed
in `LocalNormApproximation`; no place above `v` is supplied as an
additional hypothesis.

The stabilizer is identified with the automorphism group of the algebraic
localization. The finite-localization theorem supplies finite dimensionality,
so the order of
the decomposition group is exactly the local degree.  Consequently
complete splitting is equivalent both to cardinality one and to local
degree one.
-/

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The actual decomposition subgroup at the chosen extension of the
finite place `v`. -/
noncomputable def finitePlaceDecompositionGroup
    (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup (L ≃ₐ[K] L) :=
  absoluteValueDecompositionGroup K
    (chosenFinitePlaceExtension (L := L) v).1

/-- A finite place splits completely when its chosen decomposition
subgroup is trivial.  Conjugacy of extensions makes this independent
of the chosen extension, but the chosen representative gives a
concrete subgroup for subsequent constructions. -/
def FinitePlaceSplitsCompletely
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  finitePlaceDecompositionGroup
    (K := K) (L := L) v = ⊥

omit [FiniteDimensional K L] in
/-- Membership in the finite-place decomposition group is exactly
stabilization of the chosen extension of the absolute value. -/
@[simp]
theorem mem_finitePlaceDecompositionGroup_iff
    (v : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L) :
    σ ∈ finitePlaceDecompositionGroup
        (K := K) (L := L) v ↔
      absoluteValueExtensionConjugate
          (NumberField.HeightOneSpectrum.adicAbv K v)
          (chosenFinitePlaceExtension (L := L) v) σ =
        chosenFinitePlaceExtension (L := L) v := by
  exact
    mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v)
      (chosenFinitePlaceExtension (L := L) v) σ

/-- The local degree at `v`, defined using the actual algebraic
localization selected above. -/
noncomputable def finitePlaceLocalDegree
    (v : HeightOneSpectrum (𝓞 K)) : ℕ := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  letI hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  letI : SMul K w.1.Completion := hK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  exact
    Module.finrank vK.Completion
      (LocalizedCompletion vK w)

/-- The decomposition-group localization equivalence together with the finite-localization theorem
the finite-localization theorem: the order of the decomposition group equals the local
degree. -/
theorem finitePlaceDecompositionGroup_card_eq_localDegree
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card
        (finitePlaceDecompositionGroup
          (K := K) (L := L) v) =
      finitePlaceLocalDegree
        (K := K) (L := L) v := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let :=
    localizedCompletionGlobalAlgebra vK w
  let :=
    localizedCompletionIsScalarTower vK w
  let E :=
    LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    localizedCompletionModuleFinite vK hvK w
  let : IsGalois vK.Completion E :=
    HilbertRamification.algebraicLocalization_isGalois vK w
  calc
    Nat.card
        (finitePlaceDecompositionGroup
          (K := K) (L := L) v) =
        Nat.card
          (E ≃ₐ[vK.Completion] E) :=
      Nat.card_congr
        (decompositionGroupEquivAlgebraicLocalizationAut
          vK hvK w).toEquiv
    _ = Module.finrank vK.Completion E :=
      IsGalois.card_aut_eq_finrank
        vK.Completion E
    _ = finitePlaceLocalDegree
        (K := K) (L := L) v := rfl

omit [FiniteDimensional K L] in
/-- A finite place splits completely exactly when its decomposition
group has one element. -/
theorem finitePlaceSplitsCompletely_iff_card_eq_one
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceSplitsCompletely
        (K := K) (L := L) v ↔
      Nat.card
          (finitePlaceDecompositionGroup
            (K := K) (L := L) v) = 1 := by
  unfold FinitePlaceSplitsCompletely
  exact
    (finitePlaceDecompositionGroup
      (K := K) (L := L) v).eq_bot_iff_card

/-- Complete splitting is equivalent to local degree one. -/
theorem finitePlaceSplitsCompletely_iff_localDegree_eq_one
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceSplitsCompletely
        (K := K) (L := L) v ↔
      finitePlaceLocalDegree
          (K := K) (L := L) v = 1 := by
  rw [finitePlaceSplitsCompletely_iff_card_eq_one,
    finitePlaceDecompositionGroup_card_eq_localDegree]

omit [FiniteDimensional K L] in
/-- A finite place fails to split completely exactly when its
decomposition group contains a nonidentity automorphism. -/
theorem finitePlace_not_splitsCompletely_iff_exists_nontrivial_stabilizer
    (v : HeightOneSpectrum (𝓞 K)) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v ↔
      ∃ σ : L ≃ₐ[K] L,
        absoluteValueExtensionConjugate
            (NumberField.HeightOneSpectrum.adicAbv K v)
            (chosenFinitePlaceExtension (L := L) v) σ =
          chosenFinitePlaceExtension (L := L) v ∧
        σ ≠ 1 := by
  constructor
  · intro hsplit
    have hne :
        finitePlaceDecompositionGroup
            (K := K) (L := L) v ≠ ⊥ :=
      hsplit
    obtain ⟨σ, hσ⟩ :=
      Subgroup.ne_bot_iff_exists_ne_one.mp hne
    refine
      ⟨σ.1,
        (mem_finitePlaceDecompositionGroup_iff
          (K := K) (L := L) v σ.1).mp σ.2,
        ?_⟩
    intro hσOne
    apply hσ
    apply Subtype.ext
    exact hσOne
  · rintro ⟨σ, hσ, hσOne⟩ hsplit
    have hmem :
        σ ∈ finitePlaceDecompositionGroup
          (K := K) (L := L) v :=
      (mem_finitePlaceDecompositionGroup_iff
        (K := K) (L := L) v σ).mpr hσ
    have hbot : σ ∈
        (⊥ : Subgroup (L ≃ₐ[K] L)) := by
      rw [← hsplit]
      exact hmem
    exact hσOne (Subgroup.mem_bot.mp hbot)

/-- Nonsplitting is equivalently strict positivity above one of the
decomposition-group order. -/
theorem finitePlace_not_splitsCompletely_iff_one_lt_card
    (v : HeightOneSpectrum (𝓞 K)) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v ↔
      1 < Nat.card
          (finitePlaceDecompositionGroup
            (K := K) (L := L) v) := by
  unfold FinitePlaceSplitsCompletely
  exact
    (finitePlaceDecompositionGroup
      (K := K) (L := L) v).one_lt_card_iff_ne_bot.symm

/-- Nonsplitting is equivalently local degree greater than one. -/
theorem finitePlace_not_splitsCompletely_iff_one_lt_localDegree
    (v : HeightOneSpectrum (𝓞 K)) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v ↔
      1 < finitePlaceLocalDegree
          (K := K) (L := L) v := by
  rw [finitePlace_not_splitsCompletely_iff_one_lt_card,
    finitePlaceDecompositionGroup_card_eq_localDegree]

/-- In a nontrivial finite Galois extension, a place whose
decomposition group is the whole Galois group cannot split
completely. This bridges the cyclic prime-power criterion, where
"nonsplit" means full decomposition group, and the normal-closure criterion. -/
theorem finitePlace_not_splitsCompletely_of_decompositionGroup_eq_top
    (hdegree : 1 < Module.finrank K L)
    (v : HeightOneSpectrum (𝓞 K))
    (hfull :
      finitePlaceDecompositionGroup
          (K := K) (L := L) v = ⊤) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  intro hsplit
  have htopbot :
      (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ := by
    rw [← hfull]
    exact hsplit
  have hcard : Nat.card (L ≃ₐ[K] L) = 1 := by
    have h :=
      congrArg
        (fun H : Subgroup (L ≃ₐ[K] L) => Nat.card H)
        htopbot
    simpa using h
  rw [IsGalois.card_aut_eq_finrank] at hcard
  omega

section IntermediateField

variable {M : Type}
    [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]

omit [NumberField K] [FiniteDimensional K L] [IsGalois K L] in
/-- Complete splitting of a valuation over `K` remains complete
after enlarging the base to an intermediate field `M`.

This is the subgroup-intersection criterion,
combined with injectivity of scalar restriction. -/
theorem absoluteValueDecompositionGroup_eq_bot_over_intermediate
    (w : AbsoluteValue L ℝ)
    (hsplit :
      absoluteValueDecompositionGroup K w = ⊥) :
    absoluteValueDecompositionGroup M w = ⊥ := by
  apply
    ((absoluteValueDecompositionGroup M w).map_eq_bot_iff_of_injective
      (decompositionGroupRestriction_restrictAutomorphismScalars_injective
        (K := K) (M := M) (L := L))).mp
  rw [decompositionGroupRestriction_absoluteValueDecompositionGroup_range_eq_inf
      (K := K) (M := M) w]
  simp [hsplit]

end IntermediateField

section Quotient

/-- The image of the finite-place decomposition subgroup in a group
quotient.  In the Galois correspondence this is the decomposition
group in the corresponding intermediate extension. -/
noncomputable def finitePlaceDecompositionGroupInQuotient
    (v : HeightOneSpectrum (𝓞 K))
    (P : Subgroup (L ≃ₐ[K] L))
    [P.Normal] :
    Subgroup ((L ≃ₐ[K] L) ⧸ P) :=
  (finitePlaceDecompositionGroup
    (K := K) (L := L) v).map
      (QuotientGroup.mk' P)

omit [FiniteDimensional K L] in
/-- The quotient decomposition group is trivial exactly when the
original decomposition group is contained in the quotient kernel. -/
theorem finitePlaceDecompositionGroupInQuotient_eq_bot_iff
    (v : HeightOneSpectrum (𝓞 K))
    (P : Subgroup (L ≃ₐ[K] L))
    [P.Normal] :
    finitePlaceDecompositionGroupInQuotient
        (K := K) (L := L) v P = ⊥ ↔
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≤ P := by
  rw [finitePlaceDecompositionGroupInQuotient,
    Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']

/-- In a cyclic extension of prime-power degree, every proper
finite-place decomposition group is contained in a normal subgroup
of index `p`; the resulting order-`p` quotient has trivial
decomposition image.  This is the group/prime bridge used in
the cyclic prime-power splitting argument. -/
theorem finitePlace_exists_index_prime_quotient_of_decompositionGroup_ne_top
    [IsCyclic (L ≃ₐ[K] L)]
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hproper :
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≠ ⊤) :
    ∃ P : Subgroup (L ≃ₐ[K] L),
      finitePlaceDecompositionGroup
          (K := K) (L := L) v ≤ P ∧
      P.index = p ∧
      P.Normal ∧
      Nat.card ((L ≃ₐ[K] L) ⧸ P) = p ∧
      finitePlaceDecompositionGroupInQuotient
          (K := K) (L := L) v P = ⊥ := by
  obtain
      ⟨P, hDP, hPindex, hPnormal, hPquotient⟩ :=
    cyclic_exists_normal_index_prime_supergroup
      hp hexponent hcard
      (finitePlaceDecompositionGroup
        (K := K) (L := L) v)
      hproper
  refine
    ⟨P, hDP, hPindex, hPnormal,
      hPquotient, ?_⟩
  exact
    (finitePlaceDecompositionGroupInQuotient_eq_bot_iff
      (K := K) (L := L) v P).mpr hDP

end Quotient

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormApproximation.InfinitePlaces
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Archimedean norm approximation

This file supplies the archimedean source used in the norm-approximation
argument. At a real place the positive units have
an `n`-th root, while at a complex place every unit has one.  Consequently
the standard positive subgroup is contained in the determinant-norm image
of every scalar extension of positive degree.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

open LocalClassFieldTheory

universe u v

section ArchimedeanNorm

variable {K : Type u} [Field K] [NumberField K]

omit [NumberField K] in
/-- Every element of the archimedean positive subgroup has an `n`-th
root for `n > 0`.  At complex places the positivity condition is
vacuous and algebraic closedness supplies the root. -/
theorem exists_infinitePositiveSubgroup_nthRoot
    (v : InfinitePlace K)
    (n : ℕ) (hn : 0 < n)
    (x : v.Completionˣ)
    (hx : x ∈ RayClass.infinitePositiveSubgroup v) :
    ∃ y : v.Completionˣ, y ^ n = x := by
  by_cases hv : v.IsReal
  · let e : v.Completion ≃+* ℝ :=
      InfinitePlace.Completion.ringEquivRealOfIsReal hv
    let eu : v.Completionˣ ≃* ℝˣ :=
      Units.mapEquiv e.toMulEquiv
    have hxpos : 0 < ((eu x : ℝˣ) : ℝ) := by
      exact
        ((RayClass.mem_infinitePositiveSubgroup_iff v x).mp hx) hv
    let yr : ℝ :=
      ((eu x : ℝˣ) : ℝ) ^ ((n : ℝ)⁻¹)
    have hyrpow :
        yr ^ n = ((eu x : ℝˣ) : ℝ) := by
      exact Real.rpow_inv_natCast_pow hxpos.le hn.ne'
    have hyrne : yr ≠ 0 := by
      intro hyr
      rw [hyr, zero_pow hn.ne'] at hyrpow
      exact (eu x).ne_zero hyrpow.symm
    let yu : ℝˣ := Units.mk0 yr hyrne
    refine ⟨eu.symm yu, ?_⟩
    apply eu.injective
    simp only [map_pow, eu.apply_symm_apply]
    apply Units.ext
    exact hyrpow
  · have hvc : v.IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.mp hv
    let e : v.Completion ≃+* ℂ :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc
    let eu : v.Completionˣ ≃* ℂˣ :=
      Units.mapEquiv e.toMulEquiv
    obtain ⟨z, hz⟩ :=
      IsAlgClosed.exists_pow_nat_eq
        ((eu x : ℂˣ) : ℂ) hn
    have hz0 : z ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow hn.ne'] at hz
      exact (eu x).ne_zero hz.symm
    let zu : ℂˣ := Units.mk0 z hz0
    refine ⟨eu.symm zu, ?_⟩
    apply eu.injective
    simp only [map_pow, eu.apply_symm_apply]
    apply Units.ext
    exact hz

variable {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L]

/-- Determinant norm on the actual tensor factor used by the infinite
component of the relative adele ring. -/
def infiniteTensorDetNorm
    (v : InfinitePlace K) :
    (v.Completion ⊗[K] L)ˣ →* v.Completionˣ :=
  Units.map (Algebra.norm v.Completion)

/-- Image of the determinant norm on an infinite tensor factor. -/
def infiniteTensorNormSubgroup
    (v : InfinitePlace K) :
    Subgroup v.Completionˣ :=
  (infiniteTensorDetNorm (K := K) (L := L) v).range

/-- The positive subgroup at an infinite place lies in the determinant
norm image of the corresponding local tensor algebra. -/
theorem infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
    (v : InfinitePlace K) :
    RayClass.infinitePositiveSubgroup v ≤
      infiniteTensorNormSubgroup (K := K) (L := L) v := by
  intro x hx
  let n := Module.finrank K L
  have hn : 0 < n :=
    Module.finrank_pos
  obtain ⟨y, hy⟩ :=
    exists_infinitePositiveSubgroup_nthRoot
      v n hn x hx
  let z : (v.Completion ⊗[K] L)ˣ :=
    Units.map
      (algebraMap v.Completion
        (v.Completion ⊗[K] L)).toMonoidHom y
  refine ⟨z, ?_⟩
  apply Units.ext
  change
    Algebra.norm v.Completion
        (algebraMap v.Completion
          (v.Completion ⊗[K] L)
          (y : v.Completion)) =
      (x : v.Completion)
  rw [Algebra.norm_algebraMap,
    Module.finrank_baseChange]
  exact congrArg Units.val hy

end ArchimedeanNorm

variable {K : Type} [Field K] [NumberField K]
variable {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L]

/-- Complete splitting at a finite place makes the chosen local norm
subgroup the whole multiplicative group. -/
theorem chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
    [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v = ⊤ := by
  apply top_unique
  intro x _
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
      vK hvK w
  have hdegree :
      Module.finrank vK.Completion E = 1 := by
    simpa [finitePlaceLocalDegree, vK, w, E] using
      (finitePlaceSplitsCompletely_iff_localDegree_eq_one
        (K := K) (L := L) v).mp hsplit
  let e :
      vK.Completionˣ ≃ₜ* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  change x ∈
    (localNormSubgroup vK.Completion E).map e.toMonoidHom
  refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  refine
    ⟨LocalFieldTheory.IsNonarchimedeanLocalField.mapBaseUnitsToExtensionUnits
        vK.Completion E (e.symm x), ?_⟩
  change
    LocalFieldTheory.normUnits
        vK.Completion E
        (LocalFieldTheory.IsNonarchimedeanLocalField.mapBaseUnitsToExtensionUnits
          vK.Completion E (e.symm x)) =
      e.symm x
  simpa [hdegree] using
    (LocalFieldTheory.IsNonarchimedeanLocalField.normUnits_algebraMap_base
      (K := vK.Completion) (L := E) (e.symm x))

/-- Simultaneous weak approximation into the concrete finite local norm
subgroups and into the archimedean tensor-norm images. -/
theorem exists_principal_quotient_mem_localNormSubgroups
    [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : IdeleGroup K) :
    ∃ x : Kˣ,
      (∀ v : ↥S,
        IdeleGroup.finiteComponent v.1 a *
            (IdeleGroup.finiteComponent v.1
              (IdeleGroup.principalIdele K x))⁻¹ ∈
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v.1) ∧
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a *
            (IdeleGroup.infiniteComponent w
              (IdeleGroup.principalIdele K x))⁻¹ ∈
          infiniteTensorNormSubgroup
            (K := K) (L := L) w) := by
  obtain ⟨x, hfinite, hinfinite⟩ :=
    IdeleGroup.exists_principal_quotient_mem_openAllLocalSubgroups_finset
      S a
      (fun v =>
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v.1)
      (fun w => RayClass.infinitePositiveSubgroup w)
      (fun v =>
        chosenFinitePlaceLocalNormSubgroup_isOpen
          (K := K) (L := L) v.1)
      (fun w => RayClass.isOpen_infinitePositiveSubgroup w)
  refine ⟨x, hfinite, ?_⟩
  intro w
  exact
    infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
      (K := K) (L := L) w (hinfinite w)

set_option maxHeartbeats 500000 in
/-- If all finite places outside a finite set split completely, one
principal correction makes a given idele a determinant norm locally at
every finite and infinite place. -/
theorem exists_principal_quotient_locallyNormEverywhere_of_splitsOutside
    [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hsplit :
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        FinitePlaceSplitsCompletely
          (K := K) (L := L) v)
    (a : IdeleGroup K) :
    ∃ x : Kˣ,
      (∀ v : HeightOneSpectrum (𝓞 K),
        IdeleGroup.finiteComponent v a *
            (IdeleGroup.finiteComponent v
              (IdeleGroup.principalIdele K x))⁻¹ ∈
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v) ∧
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a *
            (IdeleGroup.infiniteComponent w
              (IdeleGroup.principalIdele K x))⁻¹ ∈
          infiniteTensorNormSubgroup
            (K := K) (L := L) w) := by
  obtain ⟨x, hfinite, hinfinite⟩ :=
    exists_principal_quotient_mem_localNormSubgroups
      (K := K) (L := L) S a
  refine ⟨x, ?_, hinfinite⟩
  intro v
  by_cases hv : v ∈ S
  · exact hfinite ⟨v, hv⟩
  · rw [
      chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
        (K := K) (L := L) v (hsplit v hv)]
    exact Subgroup.mem_top _

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormApproximation.All
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-! # Norm approximation at finite and infinite places -/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.InfinitePlaceTensorNorm
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The norm image of an archimedean tensor factor

For a finite Galois extension `L / K`, the determinant-norm image on
`K_v ⊗[K] L` is the field-norm subgroup of any completion of `L` above
the infinite place `v`.  This is the archimedean counterpart of the
finite-place tensor-norm comparison.
-/

open scoped NumberField TensorProduct NumberField.LiesOver
open NumberField

noncomputable section

open LocalClassFieldTheory

open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]

/-- The determinant-norm image on the actual archimedean tensor factor
is the field-norm subgroup of any completion above the base place. -/
theorem infiniteTensorNormSubgroup_eq_localNormSubgroup
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let : w.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
    infiniteTensorNormSubgroup (K := K) (L := L) v =
      localNormSubgroup v.Completion w.Completion := by
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  let hNativeAlgebra : Algebra v.Completion w.Completion := inferInstance
  have hNativeMap (y : v.Completion) :
      algebraMap v.Completion w.Completion y = AbsoluteValue.Completion.map v.1 w.1 y :=
    AbsoluteValue.Completion.algebraMap_apply_of_liesOver v.1 w.1 y
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  let : SMul K u.1.Completion :=
    hL.toSMul
  let : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  letI hExtensionAlgebra : Algebra v.1.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 w.1
      (infinitePlaceAbsoluteValueExtension v w hw).2
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion v.1 u
  let : Module.Finite v.1.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
      v.1 v.isNontrivial u
  let eVField :
      v.Completion ≃+* v.1.Completion :=
    (infinitePlaceCompletionAlgEquiv
      (K := K) v).toRingEquiv
  let eWField :
      w.Completion ≃+* w.1.Completion :=
    (infinitePlaceCompletionAlgEquiv
      (K := L) w).toRingEquiv
  let eVUnits :
      v.Completionˣ ≃* v.1.Completionˣ :=
    Units.mapEquiv eVField.toMulEquiv
  let eTensorUnits :
      (v.Completion ⊗[K] L)ˣ ≃*
        (LocalTensorAlgebra (L := L) v.1)ˣ :=
    infinitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v
  have hTensorNorm
      (z : (v.Completion ⊗[K] L)ˣ) :
      eVUnits
          (infiniteTensorDetNorm
            (K := K) (L := L) v z) =
        localTensorDetNorm
          (K := K) (L := L) v.1
          (eTensorUnits z) := by
    apply Units.ext
    change
      eVField
          (Algebra.norm v.Completion
            (z : v.Completion ⊗[K] L)) =
        Algebra.norm v.1.Completion
          (infinitePlaceLocalTensorAlgEquiv
            (K := K) (L := L) v
            (z : v.Completion ⊗[K] L))
    exact
      _root_.map_norm_tensorProduct_baseChange
        (K := K) (L := L)
        (infinitePlaceCompletionAlgEquiv
          (K := K) v).toAlgHom
        (z : v.Completion ⊗[K] L)
  have hTensorTransport :
      infiniteTensorNormSubgroup
          (K := K) (L := L) v =
        (localTensorNormSubgroup
          (K := K) (L := L) v.1).map
            eVUnits.symm.toMonoidHom := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine
        ⟨localTensorDetNorm
            (K := K) (L := L) v.1
            (eTensorUnits z),
          ⟨eTensorUnits z, rfl⟩, ?_⟩
      apply eVUnits.injective
      change
        eVUnits
            (eVUnits.symm
              (localTensorDetNorm
                (K := K) (L := L) v.1
                (eTensorUnits z))) =
          eVUnits
            (infiniteTensorDetNorm
              (K := K) (L := L) v z)
      rw [eVUnits.apply_symm_apply]
      exact (hTensorNorm z).symm
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨eTensorUnits.symm z, ?_⟩
      apply eVUnits.injective
      change
        eVUnits
            (infiniteTensorDetNorm
              (K := K) (L := L) v
              (eTensorUnits.symm z)) =
          eVUnits
            (eVUnits.symm
              (localTensorDetNorm
                (K := K) (L := L) v.1 z))
      rw [hTensorNorm, eTensorUnits.apply_symm_apply,
        eVUnits.apply_symm_apply]
  let eLocalized :
      E ≃ₐ[v.1.Completion] w.1.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      v.1 v.isNontrivial u
  let eBase :
      v.1.Completion ≃+* v.Completion :=
    eVField.symm
  let eExtension :
      E ≃+* w.Completion :=
    eLocalized.toRingEquiv.trans eWField.symm
  have hLocalized (x : v.1.Completion) :
      eLocalized (algebraMap v.1.Completion E x) = AbsoluteValue.completionMap v.1 w.1 u.2 x :=
    eLocalized.commutes x
  letI : Algebra v.Completion w.Completion := hNativeAlgebra
  have hCompatible :
      RingHom.comp
          (algebraMap v.Completion w.Completion)
          eBase =
        RingHom.comp eExtension
          (algebraMap v.1.Completion E) := by
    apply RingHom.ext
    intro x
    change algebraMap v.Completion w.Completion (eVField.symm x) =
      eWField.symm (eLocalized (algebraMap v.1.Completion E x))
    rw [hLocalized, hNativeMap]
    apply eWField.injective
    rw [eWField.apply_symm_apply]
    have h := DFunLike.congr_fun
      (infinitePlaceCompletionAlgEquiv_algebraMap (K := K) (L := L) v w hw) (eVField.symm x)
    change AbsoluteValue.completionMap v.1 w.1 u.2 (eVField (eVField.symm x)) =
      eWField (AbsoluteValue.Completion.map v.1 w.1 (eVField.symm x)) at h
    rw [eVField.apply_symm_apply] at h
    exact h.symm
  have hNormTransport :
      (localNormSubgroup
          v.1.Completion E).map
            eVUnits.symm.toMonoidHom =
        localNormSubgroup
          v.Completion w.Completion := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine
        ⟨Units.mapEquiv
            eExtension.toMulEquiv z, ?_⟩
      simpa [eBase, eVUnits] using
        (normUnits_map_ringEquiv
          eBase eExtension hCompatible z).symm
    · rintro ⟨z, rfl⟩
      refine
        ⟨normUnits v.1.Completion E
            ((Units.mapEquiv
              eExtension.toMulEquiv).symm z),
          ⟨(Units.mapEquiv
              eExtension.toMulEquiv).symm z, rfl⟩,
          ?_⟩
      have hTransport :=
        normUnits_map_ringEquiv
          eBase eExtension hCompatible
          ((Units.mapEquiv
            eExtension.toMulEquiv).symm z)
      rw [(Units.mapEquiv
        eExtension.toMulEquiv).apply_symm_apply] at hTransport
      simpa [eBase, eVUnits] using hTransport
  rw [hTensorTransport,
    localTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v.1 u v.isNontrivial]
  exact hNormTransport

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.AbsoluteValue
section



















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
















set_option autoImplicit false

/-!
# Integral lattices for the relative tensor basis

This file continues the finite-support construction for relative tensor
decompositions.  A single nonzero integer is chosen which carries every
vector of the fixed `K`-basis of `L` into `𝓞 L`.  Their
`𝓞 K`-span is a full lattice in `𝓞 L`.

The quotient of `𝓞 L` by this lattice is then proved directly to be a
finite torsion `𝓞 K`-module.  A nonzero element of its annihilator
therefore gives an actual finite set of bad height-one primes.  Outside
that set the scaled lattice generates the localization of `𝓞 L` over
the local ring of `K`.

Finally, a universe-polymorphic comparison between the absolute-value
and adic models of `K_v` carries this result through the canonical local tensor decomposition.
Away from the same bad set, the chosen basis-integral lattice maps into
the product of the completion valuation rings; applying the statement
to a unit and its inverse gives the actual product of local integer
unit groups needed in the finite-support decomposition.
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

/-- A nonarchimedean real absolute value, regarded as a valuation with
values in the nonnegative reals. -/
noncomputable def realAbsoluteValueValuation
    {F : Type*} [Field F]
    (vF : AbsoluteValue F ℝ)
    (hvF : IsNonarchimedean (vF : F → ℝ)) :
    Valuation F NNReal where
  toFun x := ⟨vF x, vF.nonneg x⟩
  map_one' := by
    ext
    exact vF.map_one
  map_zero' := by
    ext
    exact vF.map_zero
  map_mul' x y := by
    ext
    exact vF.map_mul x y
  map_add_le_max' x y := by
    change vF (x + y) ≤ max (vF x) (vF y)
    exact hvF x y

/-- The following two lemmas expose the valuation-subring interface used by later modules. -/

@[simp]
theorem realAbsoluteValueValuation_apply
    {F : Type*} [Field F]
    (vF : AbsoluteValue F ℝ)
    (hvF : IsNonarchimedean (vF : F → ℝ))
    (x : F) :
    ((realAbsoluteValueValuation vF hvF x : NNReal) : ℝ) =
      vF x :=
  rfl

/-- Every extension of a nonarchimedean absolute value is again
nonarchimedean.  For algebraic extensions this follows already from
the bounded-natural-number criterion and the extension identity. -/
theorem absoluteValueExtension_isNonarchimedean
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (vF : AbsoluteValue F ℝ)
    (hvF : IsNonarchimedean (vF : F → ℝ))
    (w : AbsoluteValueExtension vF E) :
    IsNonarchimedean (w.1 : E → ℝ) := by
  rw [AbsoluteValue.isNonarchimedean_iff_bounded_nat]
  refine ⟨1, ?_⟩
  intro n
  calc
    w.1 (n : E) =
        w.1 (algebraMap F E (n : F)) := by simp
    _ = vF (n : F) := w.2 (n : F)
    _ ≤ 1 :=
      hvF.apply_natCast_le_one (map_zero_le vF 1) (map_one vF)

/-- An element integral over `ℤ` lies in the valuation subring of
every nonarchimedean real absolute value. -/
theorem absoluteValue_le_one_of_isIntegral
    {F : Type*} [Field F]
    (vF : AbsoluteValue F ℝ)
    (hvF : IsNonarchimedean (vF : F → ℝ))
    {x : F} (hx : IsIntegral ℤ x) :
    vF x ≤ 1 := by
  let ν : Valuation F NNReal :=
    realAbsoluteValueValuation vF hvF
  let V : ValuationSubring F := ν.valuationSubring
  let : IsIntegrallyClosedIn V F :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn F).1
      inferInstance
  let : IsScalarTower ℤ V F :=
    IsScalarTower.of_algebraMap_eq fun n => by
      simp
  have hxV : IsIntegral V x :=
    hx.tower_top
  obtain ⟨y, hy⟩ :=
    (IsIntegrallyClosedIn.isIntegral_iff).1 hxV
  have hν : x ∈ V := by
    rw [← hy, ValuationSubring.algebraMap_apply]
    exact y.property
  change
    realAbsoluteValueValuation vF hvF x ≤ 1 at hν
  exact_mod_cast hν

/-- The valuation ring in the completion of a nonarchimedean
real-absolute-valued field. -/
noncomputable def absoluteValueCompletionIntegers
    {F : Type*} [Field F]
    (vF : AbsoluteValue F ℝ)
    (hvF : IsNonarchimedean (vF : F → ℝ)) :
    ValuationSubring vF.Completion :=
  (realAbsoluteValueValuation
    (AbsoluteValue.completionAbsoluteValue vF)
    (AbsoluteValue.completionAbsoluteValue_isNonarchimedean
      vF hvF)).valuationSubring

/-- Membership in the absolute-value completion integers is the valuation bound. -/
@[simp]
theorem mem_absoluteValueCompletionIntegers_iff
    {F : Type*} [Field F]
    (vF : AbsoluteValue F ℝ)
    (hvF : IsNonarchimedean (vF : F → ℝ))
    (x : vF.Completion) :
    x ∈ absoluteValueCompletionIntegers vF hvF ↔
      ‖x‖ ≤ 1 :=
  Iff.rfl

omit [NumberField K] [NumberField L] in
/-- An element of an extension-completion valuation ring is integral
over the valuation ring in the base completion.  This is the
integral-closure characterization for complete henselian valued
fields, expressed in the absolute-value completion model used by
the canonical local tensor decomposition. -/
theorem isIntegral_over_baseCompletionIntegers_of_mem
    [Algebra.IsSeparable K L]
    (vK : AbsoluteValue K ℝ)
    (hvK : IsNonarchimedean (vK : K → ℝ))
    (hvK0 : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK L)
    {x : w.1.Completion}
    (hx : x ∈ absoluteValueCompletionIntegers w.1
      (absoluteValueExtension_isNonarchimedean vK hvK w)) :
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    IsIntegral (absoluteValueCompletionIntegers vK hvK) x := by
  let hw : IsNonarchimedean (w.1 : L → ℝ) :=
    absoluteValueExtension_isNonarchimedean vK hvK w
  let aC := AbsoluteValue.completionAbsoluteValue vK
  let bC := AbsoluteValue.completionAbsoluteValue w.1
  let haC : LubinTate.Valuations.NonarchimedeanAbsoluteValue aC :=
    (AbsoluteValue.isNonarchimedean_iff_bounded_nat aC).1
      (AbsoluteValue.completionAbsoluteValue_isNonarchimedean vK hvK)
  let hbC : LubinTate.Valuations.NonarchimedeanAbsoluteValue bC :=
    (AbsoluteValue.isNonarchimedean_iff_bounded_nat bC).1
      (AbsoluteValue.completionAbsoluteValue_isNonarchimedean w.1 hw)
  let va :=
    absoluteValueExponentialValuation aC haC
  let vb :=
    absoluteValueExponentialValuation bC hbC
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let : Module.Finite vK.Completion w.1.Completion :=
    completionModuleFinite vK hvK0 w
  let : Algebra.IsAlgebraic vK.Completion w.1.Completion :=
    Algebra.IsAlgebraic.of_finite vK.Completion w.1.Completion
  have hVaAbs :
      LubinTate.Valuations.exponentialValuationSubringAsValuationSubring va =
        absoluteValueValuationSubring aC haC :=
    associatedAbsoluteValue_valuationSubring_eq
      va (Real.exp 1) aC haC
        (absoluteValueExponentialValuation_associated aC haC)
  have hVbAbs :
      LubinTate.Valuations.exponentialValuationSubringAsValuationSubring vb =
        absoluteValueValuationSubring bC hbC :=
    associatedAbsoluteValue_valuationSubring_eq
      vb (Real.exp 1) bC hbC
        (absoluteValueExponentialValuation_associated bC hbC)
  have hVa :
      LubinTate.Valuations.exponentialValuationSubringAsValuationSubring va =
        absoluteValueCompletionIntegers vK hvK := by
    rw [hVaAbs]
    ext y
    rw [mem_absoluteValueValuationSubring_iff,
      mem_absoluteValueCompletionIntegers_iff]
    rfl
  have hVb :
      LubinTate.Valuations.exponentialValuationSubringAsValuationSubring vb =
        absoluteValueCompletionIntegers w.1 hw := by
    rw [hVbAbs]
    ext y
    rw [mem_absoluteValueValuationSubring_iff,
      mem_absoluteValueCompletionIntegers_iff]
    rfl
  have hhensAbs :
      ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
        (absoluteValueValuationSubring aC haC).valuation :=
    henselianValuation_of_complete aC
      ((absoluteValueCompleteness_completeSpace_withAbs_iff_complete aC).1
        (AbsoluteValue.completionAbsoluteValue_complete vK))
      haC
  have hhens :
      ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
        (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring
          va).valuation := by
    rw [hVaAbs]
    exact hhensAbs
  have hExt :
      ∀ y : vK.Completion,
        bC (algebraMap vK.Completion w.1.Completion y) = aC y :=
    AbsoluteValue.completionAbsoluteValue_extends vK w.1 w.2
  have hclosure :=
    exponentialValuationSubring_eq_integralClosure_of_henselian
      va vb
      (absoluteValueExponentialValuation_extends
        aC bC haC hbC hExt)
      hhens
  rw [hVa, hVb] at hclosure
  rw [← mem_integralClosure_iff]
  change x ∈
    (integralClosure
      (absoluteValueCompletionIntegers vK hvK) w.1.Completion).toSubring
  rw [← hclosure]
  exact hx

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.FinitePlaceTensorBlock
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finite-place tensor factors as induced local blocks

This file is the finite-place counterpart of
`InfinitePlaceTensorBlock`.  It compares the concrete completion
`K_v` used by the idele restricted product with the absolute-value
completion used by the canonical local tensor decomposition, and records equivariance for
conjugation on the second tensor factor.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

open LocalClassFieldTheory


open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
/-- Base change from the absolute-value completion to the concrete
adic completion commutes with conjugation on `L`. -/
theorem finitePlaceLocalTensorAlgEquiv_conjugation
    (v : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (z :
      LocalTensorAlgebra (L := L)
        (HeightOneSpectrum.adicAbv K v)) :
    finitePlaceLocalTensorAlgEquiv
        (K := K) (L := L) v
        (localTensorConjugation
          (K := K) (L := L)
          (HeightOneSpectrum.adicAbv K v) σ z) =
      scalarTensorConjugation
        (K := K) (L := L)
        (A := v.adicCompletion K) σ
        (finitePlaceLocalTensorAlgEquiv
          (K := K) (L := L) v z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp [hx, hy]

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
/-- The finite-completion comparison on tensor units is equivariant. -/
theorem finitePlaceLocalTensorUnitsEquiv_smul
    (v : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (z :
      (LocalTensorAlgebra (L := L)
        (HeightOneSpectrum.adicAbv K v))ˣ) :
    letI :=
      localTensorUnitsAction
        (K := K) (L := L)
        (HeightOneSpectrum.adicAbv K v)
    letI :=
      scalarTensorUnitsAction
        (K := K) (L := L)
        (A := v.adicCompletion K)
    finitePlaceLocalTensorUnitsEquiv
        (K := K) (L := L) v (σ • z) =
      σ • finitePlaceLocalTensorUnitsEquiv
        (K := K) (L := L) v z := by
  let :=
    localTensorUnitsAction
      (K := K) (L := L)
      (HeightOneSpectrum.adicAbv K v)
  let :=
    scalarTensorUnitsAction
      (K := K) (L := L)
      (A := v.adicCompletion K)
  apply Units.ext
  exact finitePlaceLocalTensorAlgEquiv_conjugation
    (K := K) (L := L) v σ
      (z :
        LocalTensorAlgebra (L := L)
          (HeightOneSpectrum.adicAbv K v))

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
/-- Equivariance of the inverse finite-completion comparison. -/
theorem finitePlaceLocalTensorUnitsEquiv_symm_smul
    (v : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    letI :=
      localTensorUnitsAction
        (K := K) (L := L)
        (HeightOneSpectrum.adicAbv K v)
    letI :=
      scalarTensorUnitsAction
        (K := K) (L := L)
        (A := v.adicCompletion K)
    (finitePlaceLocalTensorUnitsEquiv
        (K := K) (L := L) v).symm (σ • z) =
      σ •
        (finitePlaceLocalTensorUnitsEquiv
          (K := K) (L := L) v).symm z := by
  let :=
    localTensorUnitsAction
      (K := K) (L := L)
      (HeightOneSpectrum.adicAbv K v)
  let :=
    scalarTensorUnitsAction
      (K := K) (L := L)
      (A := v.adicCompletion K)
  apply
    (finitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v).injective
  rw [MulEquiv.apply_symm_apply,
    finitePlaceLocalTensorUnitsEquiv_smul,
    MulEquiv.apply_symm_apply]

/-- The local tensor decomposition for the concrete finite component type used by relative
ideles. -/
noncomputable def finitePlaceTensorUnitsEquivLocalPlaceBlock
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    letI :=
      decompositionGroupLocalUnitsAction
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v) w
    letI hK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI :=
      AbsoluteValue.completionAlgebra
        (HeightOneSpectrum.adicAbv K v) w.1 w.2
    letI : ∀ w' : AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v) L,
      Algebra
        (HeightOneSpectrum.adicAbv K v).Completion
        w'.1.Completion :=
      fun w' =>
        AbsoluteValue.completionAlgebra
          (HeightOneSpectrum.adicAbv K v)
          w'.1 w'.2
    (v.adicCompletion K ⊗[K] L)ˣ ≃*
      LocalPlaceBlock
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v) w :=
  (finitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v).symm.trans
    (localTensorUnitsEquivLocalPlaceBlock
      (HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v) w)

section Equivariance

variable
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L)

local instance finitePlaceDecompositionGroupAction :
    MulDistribMulAction
      (absoluteValueDecompositionGroup K w.1)
      (AlgebraicNumberTheory.Valuations.LocalizedCompletion
        (HeightOneSpectrum.adicAbv K v) w)ˣ :=
  decompositionGroupLocalUnitsAction
    (HeightOneSpectrum.adicAbv K v)
    (RayClass.adicAbv_isNontrivial v) w

local instance finitePlaceExtensionCompletionAlgebra :
    Algebra K w.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra (K := K) w.1

local instance finitePlaceExtensionCompletionSMul :
    SMul K w.1.Completion :=
  (finitePlaceExtensionCompletionAlgebra v w).toSMul

local instance finitePlaceLocalizedCompletionAlgebra :
    Algebra
      (HeightOneSpectrum.adicAbv K v).Completion
      w.1.Completion :=
  AbsoluteValue.completionAlgebra
    (HeightOneSpectrum.adicAbv K v) w.1 w.2

local instance finitePlaceAllCompletionAlgebra
    (w' : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    Algebra
      (HeightOneSpectrum.adicAbv K v).Completion
      w'.1.Completion :=
  AbsoluteValue.completionAlgebra
    (HeightOneSpectrum.adicAbv K v) w'.1 w'.2

local instance finitePlaceScalarTensorUnitsAction :
    MulDistribMulAction
      (L ≃ₐ[K] L)
      (v.adicCompletion K ⊗[K] L)ˣ :=
  scalarTensorUnitsAction
    (K := K) (L := L) (A := v.adicCompletion K)

local instance finitePlaceLocalTensorUnitsAction :
    MulDistribMulAction
      (L ≃ₐ[K] L)
      (LocalTensorAlgebra (L := L)
        (HeightOneSpectrum.adicAbv K v))ˣ :=
  localTensorUnitsAction
    (K := K) (L := L)
    (HeightOneSpectrum.adicAbv K v)

omit [NumberField L] in
/-- The concrete finite-place local tensor decomposition is equivariant for the
full global Galois action. -/
theorem finitePlaceTensorUnitsEquivLocalPlaceBlock_smul
    (σ : L ≃ₐ[K] L)
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    finitePlaceTensorUnitsEquivLocalPlaceBlock
        (K := K) (L := L) v w (σ • z) =
      σ •
        finitePlaceTensorUnitsEquivLocalPlaceBlock
          (K := K) (L := L) v w z := by
  have hsource :
      (finitePlaceLocalTensorUnitsEquiv
          (K := K) (L := L) v).symm (σ • z) =
        σ •
          (finitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) v).symm z :=
    finitePlaceLocalTensorUnitsEquiv_symm_smul
      (K := K) (L := L) v σ z
  calc
    finitePlaceTensorUnitsEquivLocalPlaceBlock
        (K := K) (L := L) v w (σ • z) =
      localTensorUnitsEquivLocalPlaceBlock
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v) w
        (σ •
          (finitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) v).symm z) :=
      congrArg
        (localTensorUnitsEquivLocalPlaceBlock
          (HeightOneSpectrum.adicAbv K v)
          (RayClass.adicAbv_isNontrivial v) w)
        hsource
    _ =
      σ •
        finitePlaceTensorUnitsEquivLocalPlaceBlock
          (K := K) (L := L) v w z :=
      localTensorUnitsEquivLocalPlaceBlock_smul
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v) w σ
        ((finitePlaceLocalTensorUnitsEquiv
          (K := K) (L := L) v).symm z)

end Equivariance

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.Lattice
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Integral lattices in relative tensor coordinates

This module chooses a common integral scale for a field basis, constructs the
associated integer lattice, and isolates the finite set of primes where its
local integrality properties can fail.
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

/-- One common nonzero integer scales every vector of the chosen
`K`-basis into the ring of integers of `L`. -/
theorem exists_integral_relativeBasis_scale :
    ∃ d : ℤ, d ≠ 0 ∧
      ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
        IsIntegral ℤ
          (d • relativeExtensionBasis
            (K := K) (L := L) i) := by
  classical
  let : Algebra.IsAlgebraic ℤ L :=
    (IsFractionRing.isAlgebraic_iff' ℤ (𝓞 L) L).mp
      inferInstance
  let s : Finset L :=
    Finset.univ.image fun i :
      RelativeAdeleBasisIndex (K := K) (L := L) =>
        relativeExtensionBasis (K := K) (L := L) i
  obtain ⟨d, hd, hint⟩ :=
    Algebra.IsAlgebraic.exists_integral_multiples ℤ s
  refine ⟨d, hd, ?_⟩
  intro i
  exact
    hint
      (relativeExtensionBasis (K := K) (L := L) i)
      (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ i, rfl⟩)

/-- The chosen common integral scale. -/
noncomputable def chosenRelativeBasisIntegralScale : ℤ :=
  Classical.choose
    (exists_integral_relativeBasis_scale
      (K := K) (L := L))

/-- The chosen integral scale is nonzero. -/
theorem chosenRelativeBasisIntegralScale_ne_zero :
    chosenRelativeBasisIntegralScale (K := K) (L := L) ≠ 0 :=
  (Classical.choose_spec
    (exists_integral_relativeBasis_scale
      (K := K) (L := L))).1

/-- The chosen integral scale is integral in the base field. -/
theorem chosenRelativeBasisIntegralScale_isIntegral
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    IsIntegral ℤ
      (chosenRelativeBasisIntegralScale (K := K) (L := L) •
        relativeExtensionBasis (K := K) (L := L) i) :=
  (Classical.choose_spec
    (exists_integral_relativeBasis_scale
      (K := K) (L := L))).2 i

/-- The integral scale viewed in the base field. -/
noncomputable def relativeBasisIntegralScaleInK : K :=
  algebraMap ℤ K
    (chosenRelativeBasisIntegralScale (K := K) (L := L))

/-- The base-field coercion of the chosen integral scale is nonzero. -/
theorem relativeBasisIntegralScaleInK_ne_zero :
    relativeBasisIntegralScaleInK (K := K) (L := L) ≠ 0 := by
  intro h
  have hc :
      (chosenRelativeBasisIntegralScale
        (K := K) (L := L) : K) =
        ((0 : ℤ) : K) := by
    simpa [relativeBasisIntegralScaleInK] using h
  exact
    chosenRelativeBasisIntegralScale_ne_zero
      (K := K) (L := L)
      (Int.cast_injective hc)

/-- The integral scale as a unit of `K`. -/
noncomputable def relativeBasisIntegralScaleUnit : Kˣ :=
  Units.mk0
    (relativeBasisIntegralScaleInK (K := K) (L := L))
    (relativeBasisIntegralScaleInK_ne_zero
      (K := K) (L := L))

/-- The chosen basis after multiplying every vector by the common
integral scale. -/
noncomputable def scaledRelativeExtensionBasis :
    Module.Basis
      (RelativeAdeleBasisIndex (K := K) (L := L)) K L :=
  (relativeExtensionBasis (K := K) (L := L)).unitsSMul
    fun _ => relativeBasisIntegralScaleUnit
      (K := K) (L := L)

/-- Evaluation and integrality properties of the scaled relative basis. -/

@[simp]
theorem scaledRelativeExtensionBasis_apply
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    scaledRelativeExtensionBasis (K := K) (L := L) i =
      relativeBasisIntegralScaleInK
          (K := K) (L := L) •
        relativeExtensionBasis (K := K) (L := L) i := by
  rw [scaledRelativeExtensionBasis,
    Module.Basis.unitsSMul_apply]
  rfl

/-- Every vector of the scaled relative basis is integral. -/
theorem scaledRelativeExtensionBasis_isIntegral
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    IsIntegral ℤ
      (scaledRelativeExtensionBasis
        (K := K) (L := L) i) := by
  simpa [scaledRelativeExtensionBasis_apply,
    relativeBasisIntegralScaleInK, Algebra.smul_def] using
      chosenRelativeBasisIntegralScale_isIntegral
        (K := K) (L := L) i

/-- Every scaled basis vector belongs to the valuation ring of every
nonarchimedean extension of an absolute value of `K`. -/
theorem scaledRelativeExtensionBasis_absoluteValue_le_one
    (vK : AbsoluteValue K ℝ)
    (hvK : IsNonarchimedean (vK : K → ℝ))
    (wL : AbsoluteValueExtension vK L)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    wL.1
      (scaledRelativeExtensionBasis
        (K := K) (L := L) i) ≤ 1 :=
  absoluteValue_le_one_of_isIntegral
    wL.1
    (absoluteValueExtension_isNonarchimedean
      vK hvK wL)
    (scaledRelativeExtensionBasis_isIntegral
      (K := K) (L := L) i)

/-- The scaled basis vector as an actual element of `𝓞 L`. -/
noncomputable def scaledRelativeExtensionInteger
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    𝓞 L :=
  ⟨scaledRelativeExtensionBasis (K := K) (L := L) i,
    scaledRelativeExtensionBasis_isIntegral
      (K := K) (L := L) i⟩

/-- The named scaled integer is the corresponding scaled basis vector. -/

@[simp]
theorem scaledRelativeExtensionInteger_coe
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    (scaledRelativeExtensionInteger
        (K := K) (L := L) i : L) =
      scaledRelativeExtensionBasis (K := K) (L := L) i :=
  rfl

/-- The `𝓞 K`-lattice in `𝓞 L` generated by the scaled basis. -/
noncomputable def scaledRelativeIntegerLattice :
    Submodule (𝓞 K) (𝓞 L) :=
  Submodule.span (𝓞 K)
    (Set.range
      (scaledRelativeExtensionInteger
        (K := K) (L := L)))

/-- The same scaled lattice, viewed inside the field `L`. -/
noncomputable def scaledRelativeFieldLattice :
    Submodule (𝓞 K) L :=
  Submodule.span (𝓞 K)
    (Set.range
      (scaledRelativeExtensionBasis
        (K := K) (L := L)))

/-- The canonical `𝓞 K`-linear inclusion `𝓞 L → L`. -/
noncomputable def ringOfIntegersToFieldLinearMap :
    𝓞 L →ₗ[𝓞 K] L :=
  (IsScalarTower.toAlgHom (𝓞 K) (𝓞 L) L).toLinearMap

/-- Mapping the integral lattice into `L` gives the field-valued
lattice spanned by the scaled basis. -/
theorem scaledRelativeIntegerLattice_map_toField :
    (scaledRelativeIntegerLattice
      (K := K) (L := L)).map
        (ringOfIntegersToFieldLinearMap
          (K := K) (L := L)) =
      scaledRelativeFieldLattice
        (K := K) (L := L) := by
  rw [scaledRelativeIntegerLattice,
    scaledRelativeFieldLattice,
    Submodule.map_span]
  congr 1
  exact
    (Set.range_comp
      (ringOfIntegersToFieldLinearMap (K := K) (L := L))
      (scaledRelativeExtensionInteger (K := K) (L := L))).symm

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
/-- The inclusion `𝓞 L → L` used above is injective. -/
theorem ringOfIntegersToFieldLinearMap_injective :
    Function.Injective
      (ringOfIntegersToFieldLinearMap
        (K := K) (L := L)) := by
  intro x y h
  exact NumberField.RingOfIntegers.ext h

/-- Every algebraic integer becomes a member of the scaled lattice
after multiplication by some non-zero-divisor of `𝓞 K`.  This is the
direct denominator-clearing statement behind torsion of the lattice
quotient. -/
theorem exists_nonZeroDivisor_smul_mem_scaledRelativeIntegerLattice
    (x : 𝓞 L) :
    ∃ d : nonZeroDivisors (𝓞 K),
      (d : 𝓞 K) • x ∈
        scaledRelativeIntegerLattice
          (K := K) (L := L) := by
  let s : Set L :=
    Set.range
      (scaledRelativeExtensionBasis
        (K := K) (L := L))
  have hx :
      (x : L) ∈ Submodule.span K s := by
    change
      (x : L) ∈
        Submodule.span K
          (Set.range
            (scaledRelativeExtensionBasis
              (K := K) (L := L)))
    rw [(scaledRelativeExtensionBasis
      (K := K) (L := L)).span_eq]
    exact Submodule.mem_top
  obtain ⟨d, hd⟩ :=
    multiple_mem_span_of_mem_localization_span
      (nonZeroDivisors (𝓞 K)) K s (x : L) hx
  refine ⟨d, ?_⟩
  have hdmap :
      d • (x : L) ∈
        (scaledRelativeIntegerLattice
          (K := K) (L := L)).map
            (ringOfIntegersToFieldLinearMap
              (K := K) (L := L)) := by
    rw [scaledRelativeIntegerLattice_map_toField
      (K := K) (L := L)]
    exact hd
  obtain ⟨y, hy, hyx⟩ := hdmap
  have hyx' : y = (d : 𝓞 K) • x := by
    apply ringOfIntegersToFieldLinearMap_injective
      (K := K) (L := L)
    simpa [ringOfIntegersToFieldLinearMap,
      Submonoid.smul_def] using hyx
  rw [← hyx']
  exact hy

/-- The finite quotient measuring the index of the scaled basis
lattice in `𝓞 L`. -/
abbrev ScaledRelativeIntegerLatticeQuotient :=
  (𝓞 L) ⧸
    scaledRelativeIntegerLattice
      (K := K) (L := L)

/-- The lattice quotient is finitely generated over `𝓞 K`. -/
noncomputable instance
    scaledRelativeIntegerLatticeQuotientFinite :
    Module.Finite (𝓞 K)
      (ScaledRelativeIntegerLatticeQuotient
        (K := K) (L := L)) :=
  Module.Finite.quotient (𝓞 K)
    (scaledRelativeIntegerLattice
      (K := K) (L := L))

/-- The lattice quotient is torsion. -/
theorem scaledRelativeIntegerLatticeQuotient_isTorsion :
    Module.IsTorsion (𝓞 K)
      (ScaledRelativeIntegerLatticeQuotient
        (K := K) (L := L)) := by
  intro q
  refine
    Submodule.Quotient.induction_on
      (p := scaledRelativeIntegerLattice
        (K := K) (L := L)) q ?_
  intro x
  obtain ⟨d, hd⟩ :=
    exists_nonZeroDivisor_smul_mem_scaledRelativeIntegerLattice
      (K := K) (L := L) x
  refine ⟨d, ?_⟩
  rw [Submonoid.smul_def,
    ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]
  exact hd

/-- A chosen nonzero element of the annihilator of the finite lattice
quotient. -/
noncomputable def chosenScaledRelativeIntegerLatticeAnnihilatorData :
    { r : 𝓞 K //
      r ∈
          (⊤ : Submodule (𝓞 K)
            (ScaledRelativeIntegerLatticeQuotient
              (K := K) (L := L))).annihilator ∧
        r ∈ nonZeroDivisors (𝓞 K) } := by
  let h :=
    Submodule.annihilator_top_inter_nonZeroDivisors
      (scaledRelativeIntegerLatticeQuotient_isTorsion
        (K := K) (L := L))
  exact
    ⟨Classical.choose h,
      (Classical.choose_spec h).1,
      (Classical.choose_spec h).2⟩

/-- The chosen annihilator element in `𝓞 K`. -/
noncomputable def scaledRelativeIntegerLatticeAnnihilator :
    𝓞 K :=
  (chosenScaledRelativeIntegerLatticeAnnihilatorData
    (K := K) (L := L) : 𝓞 K)

/-- The selected annihilator element lies in the annihilator ideal. -/
theorem scaledRelativeIntegerLatticeAnnihilator_mem :
    scaledRelativeIntegerLatticeAnnihilator
        (K := K) (L := L) ∈
      (⊤ : Submodule (𝓞 K)
        (ScaledRelativeIntegerLatticeQuotient
          (K := K) (L := L))).annihilator :=
  (chosenScaledRelativeIntegerLatticeAnnihilatorData
    (K := K) (L := L)).2.1

/-- The selected annihilator element is nonzero. -/
theorem scaledRelativeIntegerLatticeAnnihilator_ne_zero :
    scaledRelativeIntegerLatticeAnnihilator
      (K := K) (L := L) ≠ 0 :=
  nonZeroDivisors.ne_zero
    (chosenScaledRelativeIntegerLatticeAnnihilatorData
      (K := K) (L := L)).2.2

/-- The chosen annihilator uniformly carries all of `𝓞 L` into the
scaled basis lattice. -/
theorem scaledRelativeIntegerLatticeAnnihilator_smul_mem
    (x : 𝓞 L) :
    scaledRelativeIntegerLatticeAnnihilator
          (K := K) (L := L) • x ∈
      scaledRelativeIntegerLattice
        (K := K) (L := L) := by
  have hkill :
      scaledRelativeIntegerLatticeAnnihilator
          (K := K) (L := L) •
          Submodule.Quotient.mk x = 0 :=
    Submodule.mem_annihilator.mp
      (scaledRelativeIntegerLatticeAnnihilator_mem
        (K := K) (L := L))
      (Submodule.Quotient.mk x) Submodule.mem_top
  rw [← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero] at hkill
  exact hkill

/-- The original integral scaling factor, now viewed in `𝓞 K`. -/
noncomputable def relativeBasisIntegralScaleInRingOfIntegers :
    𝓞 K :=
  algebraMap ℤ (𝓞 K)
    (chosenRelativeBasisIntegralScale (K := K) (L := L))

/-- The integral scale remains nonzero in the ring of integers. -/
theorem relativeBasisIntegralScaleInRingOfIntegers_ne_zero :
    relativeBasisIntegralScaleInRingOfIntegers
      (K := K) (L := L) ≠ 0 := by
  intro h
  have hc :
      (chosenRelativeBasisIntegralScale
        (K := K) (L := L) : 𝓞 K) =
        ((0 : ℤ) : 𝓞 K) := by
    simpa [relativeBasisIntegralScaleInRingOfIntegers] using h
  exact
    chosenRelativeBasisIntegralScale_ne_zero
      (K := K) (L := L)
      (Int.cast_injective hc)

/-- One nonzero element controlling both the initial basis scaling and
the finite index of the resulting lattice. -/
noncomputable def integralTensorControlElement :
    𝓞 K :=
  relativeBasisIntegralScaleInRingOfIntegers
      (K := K) (L := L) *
    scaledRelativeIntegerLatticeAnnihilator
      (K := K) (L := L)

/-- The tensor control element is nonzero. -/
theorem integralTensorControlElement_ne_zero :
    integralTensorControlElement
      (K := K) (L := L) ≠ 0 :=
  mul_ne_zero
    (relativeBasisIntegralScaleInRingOfIntegers_ne_zero
      (K := K) (L := L))
    (scaledRelativeIntegerLatticeAnnihilator_ne_zero
      (K := K) (L := L))

/-- The nonzero principal ideal defining the bad primes. -/
noncomputable def integralTensorControlIdeal :
    Ideal (𝓞 K) :=
  Ideal.span
    ({(integralTensorControlElement (K := K) (L := L))} : Set (𝓞 K))

/-- The tensor control ideal is nontrivial. -/
theorem integralTensorControlIdeal_ne_bot :
    integralTensorControlIdeal
      (K := K) (L := L) ≠ ⊥ := by
  rw [integralTensorControlIdeal,
    ne_eq, Ideal.span_singleton_eq_bot]
  exact integralTensorControlElement_ne_zero
    (K := K) (L := L)

/-- The actual finite set of primes at which either the basis scaling
or the lattice index can fail to be invertible. -/
noncomputable def integralTensorBadPlaces :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors
    (integralTensorControlIdeal_ne_bot
      (K := K) (L := L))).toFinset

/-- Membership in the finite bad-place set is ideal membership. -/

@[simp]
theorem mem_integralTensorBadPlaces_iff
    (w : HeightOneSpectrum (𝓞 K)) :
    w ∈ integralTensorBadPlaces
        (K := K) (L := L) ↔
      w.asIdeal ∣
        integralTensorControlIdeal
          (K := K) (L := L) :=
  Set.Finite.mem_toFinset
    (Ideal.finite_factors
      (integralTensorControlIdeal_ne_bot
        (K := K) (L := L)))

/-- Outside the bad set the common control element is not in the
corresponding height-one prime. -/
theorem integralTensorControlElement_not_mem_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorBadPlaces
      (K := K) (L := L)) :
    integralTensorControlElement
        (K := K) (L := L) ∉ w.asIdeal := by
  intro hmem
  apply hw
  rw [mem_integralTensorBadPlaces_iff,
    integralTensorControlIdeal,
    Ideal.dvd_span_singleton]
  exact hmem

/-- The annihilator alone is invertible away from the bad set. -/
theorem scaledRelativeIntegerLatticeAnnihilator_not_mem_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorBadPlaces
      (K := K) (L := L)) :
    scaledRelativeIntegerLatticeAnnihilator
        (K := K) (L := L) ∉ w.asIdeal := by
  intro hmem
  exact
    integralTensorControlElement_not_mem_of_notMem
      (K := K) (L := L) w hw
      (w.asIdeal.mul_mem_left
        (relativeBasisIntegralScaleInRingOfIntegers
          (K := K) (L := L)) hmem)

/-- The initial integer scale is also invertible away from the bad
set. -/
theorem relativeBasisIntegralScale_not_mem_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorBadPlaces
      (K := K) (L := L)) :
    relativeBasisIntegralScaleInRingOfIntegers
        (K := K) (L := L) ∉ w.asIdeal := by
  intro hmem
  exact
    integralTensorControlElement_not_mem_of_notMem
      (K := K) (L := L) w hw
      (w.asIdeal.mul_mem_right
        (scaledRelativeIntegerLatticeAnnihilator
          (K := K) (L := L)) hmem)

/-- Away from the bad set, the original (unscaled) relative basis is
integral for every extension of the corresponding finite absolute
value to `L`. -/
theorem relativeExtensionBasis_absoluteValue_le_one_of_notMem
    (w : HeightOneSpectrum (𝓞 K))
    (hw : w ∉ integralTensorBadPlaces
      (K := K) (L := L))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K w) L)
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    wL.1
      (relativeExtensionBasis
        (K := K) (L := L) i) ≤ 1 := by
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K w
  have hdnot :
      relativeBasisIntegralScaleInRingOfIntegers
          (K := K) (L := L) ∉ w.asIdeal :=
    relativeBasisIntegralScale_not_mem_of_notMem
      (K := K) (L := L) w hw
  have hnorm :
      ‖FinitePlace.embedding w
        (algebraMap (𝓞 K) K
          (relativeBasisIntegralScaleInRingOfIntegers
            (K := K) (L := L)))‖ = 1 :=
    (FinitePlace.norm_eq_one_iff_notMem
      (R := 𝓞 K) K w
      (relativeBasisIntegralScaleInRingOfIntegers
        (K := K) (L := L))).2 hdnot
  have hvscaleInteger :
      vK
        (algebraMap (𝓞 K) K
          (relativeBasisIntegralScaleInRingOfIntegers
            (K := K) (L := L))) = 1 := by
    simpa [vK, FinitePlace.norm_embedding] using hnorm
  have hscaleField :
      relativeBasisIntegralScaleInK
          (K := K) (L := L) =
        algebraMap (𝓞 K) K
          (relativeBasisIntegralScaleInRingOfIntegers
            (K := K) (L := L)) := by
    simp [relativeBasisIntegralScaleInK,
      relativeBasisIntegralScaleInRingOfIntegers]
  have hvscale :
      vK
        (relativeBasisIntegralScaleInK
          (K := K) (L := L)) = 1 := by
    rw [hscaleField]
    exact hvscaleInteger
  have hwscale :
      wL.1
        (algebraMap K L
          (relativeBasisIntegralScaleInK
            (K := K) (L := L))) = 1 := by
    rw [wL.2]
    exact hvscale
  have hscaled :=
    scaledRelativeExtensionBasis_absoluteValue_le_one
      (K := K) (L := L) vK
      (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv
        K w) wL i
  rw [scaledRelativeExtensionBasis_apply,
    Algebra.smul_def, map_mul, hwscale, one_mul] at hscaled
  exact hscaled

end

end
