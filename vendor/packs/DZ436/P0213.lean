-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0062
public import DZ436.P0130
public import DZ436.P0210
public import DZ436.P0195
public import DZ436.P0116
public import DZ436.P0204
public import DZ436.P0162
public import DZ436.P0205
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import DZ436.P0187
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.All
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsUnramifiedOutsideModulus
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import ClassFieldTheory.AlgebraicNumberTheory.Ramification.FiniteRamifiedPrimes
public import DZ436.P0181
public import DZ436.P0153
public import DZ436.P0157
public import DZ436.P0207
public import DZ436.P0155
public import DZ436.P0212
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianReciprocityData
public import DZ436.P0171

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfiniteGlobalArtinSurjectivity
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
# Surjectivity of the infinite global Artin homomorphism

The absolute idele norm is split, up to inversion, by an idele supported at
one infinite place.  Its local component is positive, so every finite global
Artin homomorphism, and hence the infinite global Artin homomorphism, kills
it.  Multiplication by this section therefore replaces any idele by a
norm-one idele without changing its Artin symbol.
-/

open scoped Classical IsMulCommutative NNReal NumberField Topology
open NumberField IsDedekindDomain
open NumberField.Units.dirichletUnitTheorem

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable {K : Type} [Field K] [NumberField K]

/-- Compatibility name for the positive archimedean section. -/
noncomputable def numberFieldPositiveArchimedeanIdele
    (K : Type) [Field K] [NumberField K] :
    ℝ≥0ˣ →* IdeleGroup K :=
  IdeleGroup.positiveArchimedeanSection K

/-- Compatibility evaluation of the finite components of the positive
archimedean section. -/
@[simp]
theorem numberFieldPositiveArchimedeanIdele_finiteComponent
    (r : ℝ≥0ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup.finiteComponent v
        (numberFieldPositiveArchimedeanIdele K r) =
      1 :=
  IdeleGroup.positiveArchimedeanSection_finiteComponent r v

/-- Compatibility form of positivity at every infinite component. -/
theorem numberFieldPositiveArchimedeanIdele_infiniteComponent_mem_positive
    (r : ℝ≥0ˣ) (v : InfinitePlace K) :
    IdeleGroup.infiniteComponent v
        (numberFieldPositiveArchimedeanIdele K r) ∈
      RayClass.infinitePositiveSubgroup v :=
  IdeleGroup.positiveArchimedeanSection_infiniteComponent_mem_positive r v

/-- Compatibility form of the absolute-norm evaluation. -/
@[simp]
theorem numberFieldPositiveArchimedeanIdele_absoluteNorm
    (r : ℝ≥0ˣ) :
    IdeleGroup.absoluteNorm
        (numberFieldPositiveArchimedeanIdele K r) =
      r⁻¹ :=
  IdeleGroup.positiveArchimedeanSection_absoluteNorm r

private theorem globalArtinMonoidHom_positiveArchimedeanSection
    {L : Type}
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (r : ℝ≥0ˣ) :
    globalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.positiveArchimedeanSection K r) =
      1 := by
  rw [globalArtinMonoidHom_apply]
  have hinfinite :
      (∏ v : InfinitePlace K,
        chosenInfinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.infiniteComponent v
            (IdeleGroup.positiveArchimedeanSection K r))) =
        1 := by
    apply Finset.prod_eq_one
    intro v _
    apply
      (chosenInfinitePlaceArtinMonoidHom_eq_one_iff_infiniteTensorNorm
        (K := K) (L := L) v _).2
    exact
      (infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
        (K := K) (L := L) v)
        (IdeleGroup.positiveArchimedeanSection_infiniteComponent_mem_positive
          r v)
  have hfinite :
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v
            (IdeleGroup.positiveArchimedeanSection K r))) =
        1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    rw [IdeleGroup.positiveArchimedeanSection_finiteComponent,
      map_one]
  rw [hinfinite, hfinite, mul_one]

private theorem continuousMulEquivToLimit_infiniteGlobalArtinMonoidHom_apply'
    {K Ω : Type}
    [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) :
    InfiniteGalois.continuousMulEquivToLimit K Ω
        (infiniteGlobalArtinMonoidHom K Ω a) =
      infiniteGlobalArtinToLimit K Ω a := by
  exact
    (InfiniteGalois.continuousMulEquivToLimit K Ω).apply_symm_apply _

/-- The infinite global Artin homomorphism kills the positive archimedean
section over every number field. -/
@[simp]
theorem infiniteGlobalArtinMonoidHom_positiveArchimedeanSection
    (K Ω : Type)
    [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (r : ℝ≥0ˣ) :
    infiniteGlobalArtinMonoidHom K Ω
        (IdeleGroup.positiveArchimedeanSection K r) =
      1 := by
  let
      (E : FiniteGaloisIntermediateField K Ω) :
      NumberField E :=
    NumberField.of_module_finite K E
  let
      (E : FiniteGaloisIntermediateField K Ω) :
      IsAbelianGalois K E :=
    IsAbelianGalois.of_algHom E.toIntermediateField.val
  apply
    (InfiniteGalois.continuousMulEquivToLimit K Ω).injective
  rw [
    continuousMulEquivToLimit_infiniteGlobalArtinMonoidHom_apply',
    map_one]
  apply Subtype.ext
  funext E
  exact
    globalArtinMonoidHom_positiveArchimedeanSection
      (K := K) (L := E.unop) r

/-- Compatibility form of the Artin evaluation on the positive archimedean
section. -/
@[simp]
theorem infiniteGlobalArtinMonoidHom_numberFieldPositiveArchimedeanIdele
    (K Ω : Type)
    [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (r : ℝ≥0ˣ) :
    infiniteGlobalArtinMonoidHom K Ω
        (numberFieldPositiveArchimedeanIdele K r) =
      1 :=
  infiniteGlobalArtinMonoidHom_positiveArchimedeanSection K Ω r

/-- Every idele has the same infinite global Artin symbol as a norm-one
idele. -/
theorem exists_normOneIdele_same_infiniteGlobalArtin
    (K Ω : Type)
    [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    (a : IdeleGroup K) :
    ∃ b : IdeleGroup.normOneSubgroup (K := K),
      infiniteGlobalArtinMonoidHom K Ω b =
        infiniteGlobalArtinMonoidHom K Ω a := by
  refine
    ⟨IdeleGroup.positiveArchimedeanNormOneCorrection K a, ?_⟩
  rw [IdeleGroup.positiveArchimedeanNormOneCorrection_coe,
    map_mul,
    infiniteGlobalArtinMonoidHom_positiveArchimedeanSection,
    mul_one]

private theorem
    infiniteGlobalIdeleClassArtinContinuousMonoidHom_normOne_denseRange
    (K Ω : Type)
    [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω] :
    DenseRange
      (fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
        infiniteGlobalIdeleClassArtinContinuousMonoidHom
          (K := K) (Ω := Ω) (c : IdeleClassGroup K)) := by
  apply
    (infiniteGlobalIdeleClassArtinContinuousMonoidHom_denseRange
      (K := K) (Ω := Ω)).mono
  rintro σ ⟨c, rfl⟩
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) c
  obtain ⟨b, hb⟩ :=
    exists_normOneIdele_same_infiniteGlobalArtin K Ω a
  let d : IdeleClassGroup.normOneSubgroup (K := K) :=
    ⟨QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (b : IdeleGroup K),
      (IdeleClassGroup.mk_mem_normOneSubgroup_iff
        (b : IdeleGroup K)).2 b.2⟩
  refine ⟨d, ?_⟩
  change
    infiniteGlobalIdeleClassArtinMonoidHom
        (K := K) (Ω := Ω)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (b : IdeleGroup K)) =
      infiniteGlobalIdeleClassArtinMonoidHom
        (K := K) (Ω := Ω)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a)
  rw [infiniteGlobalIdeleClassArtinMonoidHom_mk,
    infiniteGlobalIdeleClassArtinMonoidHom_mk]
  exact hb

private theorem
    infiniteGlobalIdeleClassArtinContinuousMonoidHom_normOne_surjective
    (K Ω : Type)
    [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω] :
    Function.Surjective
      (fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
        infiniteGlobalIdeleClassArtinContinuousMonoidHom
          (K := K) (Ω := Ω) (c : IdeleClassGroup K)) := by
  let f :=
    fun c : IdeleClassGroup.normOneSubgroup (K := K) =>
      infiniteGlobalIdeleClassArtinContinuousMonoidHom
        (K := K) (Ω := Ω) (c : IdeleClassGroup K)
  have hf : Continuous f := by
    exact
      (infiniteGlobalIdeleClassArtinContinuousMonoidHom
        (K := K) (Ω := Ω)).continuous_toFun.comp
          continuous_subtype_val
  have hclosed : IsClosed (Set.range f) :=
    (isCompact_range hf).isClosed
  have hdense : DenseRange f := by
    simpa only [f] using
      (infiniteGlobalIdeleClassArtinContinuousMonoidHom_normOne_denseRange
        K Ω)
  intro σ
  have hσ : σ ∈ closure (Set.range f) := by
    rw [hdense.closure_range]
    trivial
  rwa [hclosed.closure_eq] at hσ

/-- The infinite global Artin homomorphism on idele classes is surjective. -/
theorem infiniteGlobalIdeleClassArtinContinuousMonoidHom_surjective
    (K Ω : Type)
    [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω] :
    Function.Surjective
      (infiniteGlobalIdeleClassArtinContinuousMonoidHom
        (K := K) (Ω := Ω)) := by
  intro σ
  obtain ⟨c, hc⟩ :=
    infiniteGlobalIdeleClassArtinContinuousMonoidHom_normOne_surjective
      K Ω σ
  exact ⟨(c : IdeleClassGroup K), hc⟩

/-- The infinite global Artin homomorphism is surjective. -/
theorem infiniteGlobalArtinMonoidHom_surjective
    (K Ω : Type)
    [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω] :
    Function.Surjective
      (infiniteGlobalArtinMonoidHom K Ω) := by
  intro σ
  obtain ⟨c, hc⟩ :=
    infiniteGlobalIdeleClassArtinContinuousMonoidHom_surjective
      K Ω σ
  obtain ⟨a, ha⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K) c
  refine ⟨a, ?_⟩
  calc
    infiniteGlobalArtinMonoidHom K Ω a =
        infiniteGlobalIdeleClassArtinContinuousMonoidHom
          (K := K) (Ω := Ω)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a) :=
      (infiniteGlobalIdeleClassArtinMonoidHom_mk
        (K := K) (Ω := Ω) a).symm
    _ = infiniteGlobalIdeleClassArtinContinuousMonoidHom
          (K := K) (Ω := Ω) c := by rw [ha]
    _ = σ := hc

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.MaximalAbelianGlobalArtin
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
# Global Artin map for the maximal abelian extension

This module specializes the continuous infinite global Artin map to the
maximal abelian subextension of the separable closure.  It also exposes the
idele-representative evaluation and its finite Galois projections.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable (K : Type) [Field K] [NumberField K]

/-- The continuous global Artin homomorphism from the idele class group to
the Galois group of the maximal abelian extension. -/
noncomputable def maximalAbelianGlobalArtin :
    IdeleClassGroup K →ₜ* Gal(maximalAbelianExtension K / K) :=
  infiniteGlobalIdeleClassArtinContinuousMonoidHom
    (K := K) (Ω := maximalAbelianExtension K)

/-- Evaluation of the maximal abelian global Artin map on an idele
representative recovers the infinite global Artin map. -/
@[simp]
theorem maximalAbelianGlobalArtin_mk (a : IdeleGroup K) :
    maximalAbelianGlobalArtin K
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a) =
      infiniteGlobalArtinMonoidHom K (maximalAbelianExtension K) a :=
  infiniteGlobalIdeleClassArtinMonoidHom_mk
    (K := K) (Ω := maximalAbelianExtension K) a

/-- Projection of the maximal abelian global Artin map at an idele
representative to a finite Galois intermediate field agrees with the finite
global Artin map. -/
@[simp]
theorem maximalAbelianGlobalArtin_finiteProjection
    (a : IdeleGroup K)
    (E : FiniteGaloisIntermediateField K (maximalAbelianExtension K)) :
    letI : NumberField E := NumberField.of_module_finite K E
    AlgEquiv.restrictNormalHom E
        (maximalAbelianGlobalArtin K
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a)) =
      globalArtinMonoidHom (K := K) (L := E) a := by
  let : NumberField E := NumberField.of_module_finite K E
  rw [maximalAbelianGlobalArtin_mk]
  exact
    restrictNormalHom_infiniteGlobalArtinMonoidHom
      K (maximalAbelianExtension K) a E

/-- The maximal abelian global Artin homomorphism is surjective. -/
theorem maximalAbelianGlobalArtin_surjective :
    Function.Surjective (maximalAbelianGlobalArtin K) :=
  infiniteGlobalIdeleClassArtinContinuousMonoidHom_surjective
    K (maximalAbelianExtension K)

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.MaximalAbelianKernel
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
# The kernel of maximal abelian global reciprocity

This module identifies the kernel of the maximal abelian global Artin map
with the identity component of the idele class group.  It then descends the
map to the component quotient.

The separation argument is intrinsic to the compact totally disconnected
component quotient.  A separating open normal subgroup is pulled back to a
closed finite-index idele-class subgroup, whose selected finite class field
supplies the detecting finite Galois coordinate.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open GlobalClassFields

variable (K : Type) [Field K] [NumberField K]

/-- A class outside the identity component is excluded by a closed
finite-index subgroup which contains the identity component. -/
theorem exists_closedFiniteIndexSubgroup_not_mem_of_not_mem_identityComponent
    (c : IdeleClassGroup K)
    (hc : c ∉ ideleClassIdentityComponent K) :
    ∃ H : Subgroup (IdeleClassGroup K),
      IsClosed (H : Set (IdeleClassGroup K)) ∧
        H.FiniteIndex ∧
          ideleClassIdentityComponent K ≤ H ∧ c ∉ H := by
  let C := ideleClassIdentityComponent K
  let q : IdeleClassGroup K →* ideleClassComponentQuotient K :=
    QuotientGroup.mk' C
  have hqc : q c ≠ 1 := by
    intro h
    exact hc ((QuotientGroup.eq_one_iff c).mp h)
  let U : Set (ideleClassComponentQuotient K) := {q c}ᶜ
  have hUopen : IsOpen U := isClosed_singleton.isOpen_compl
  have hUone : (1 : ideleClassComponentQuotient K) ∈ U := by
    simpa [U, eq_comm] using hqc
  obtain ⟨V, hVU⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      hUopen hUone
  let H : Subgroup (IdeleClassGroup K) :=
    (V : Subgroup (ideleClassComponentQuotient K)).comap q
  have hHopen : IsOpen (H : Set (IdeleClassGroup K)) := by
    change IsOpen (q ⁻¹' (V : Set (ideleClassComponentQuotient K)))
    exact V.isOpen.preimage QuotientGroup.continuous_mk
  have hHclosed : IsClosed (H : Set (IdeleClassGroup K)) :=
    Subgroup.isClosed_of_isOpen H hHopen
  have hVfinite :
      (V : Subgroup (ideleClassComponentQuotient K)).FiniteIndex :=
    V.toOpenSubgroup.finiteIndex_of_finite_quotient
  have hHfinite : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff]
    rw [show H.index =
        (V : Subgroup (ideleClassComponentQuotient K)).index by
      simpa only [H] using
        (V : Subgroup (ideleClassComponentQuotient K)).index_comap_of_surjective
          (QuotientGroup.mk'_surjective C)]
    exact hVfinite.index_ne_zero
  have hCH : C ≤ H := by
    intro x hx
    change q x ∈ V
    have hqx : q x = 1 :=
      (QuotientGroup.eq_one_iff x).2 hx
    rw [hqx]
    change (1 : ideleClassComponentQuotient K) ∈ V.toOpenSubgroup
    exact V.toOpenSubgroup.one_mem
  have hcH : c ∉ H := by
    intro hcH
    have hqcV : q c ∈ V := hcH
    have : q c ∈ ({q c} : Set (ideleClassComponentQuotient K))ᶜ :=
      hVU hqcV
    exact this (by simp)
  exact ⟨H, hHclosed, hHfinite, hCH, hcH⟩

/-- Replacing a finite abelian extension by its selected finite layer in the
maximal abelian extension preserves its idele-class norm range. -/
theorem finiteAbelianExtensionInMaximalAbelianExtension_ideleClassNorm_range
    (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    let E := finiteAbelianExtensionInMaximalAbelianExtension K L
    letI : NumberField E := NumberField.of_module_finite K E
    (_root_.ideleClassNorm K E).range =
      (_root_.ideleClassNorm K L).range := by
  let E := finiteAbelianExtensionInMaximalAbelianExtension K L
  let e : L ≃ₐ[K] E :=
    finiteAbelianExtensionEquivInMaximalAbelianExtension K L
  let hE : NumberField E := NumberField.of_module_finite K E
  let : NumberField E := hE
  have htransport :=
    ordinaryIdeleClassNorm_range_map_congrOfAlgEquiv
      (K := K) (K' := K) (L := L) (L' := E)
      (AlgEquiv.refl : K ≃ₐ[ℚ] K)
      (e.restrictScalars ℚ)
      (fun x => e.commutes x)
  calc
    (_root_.ideleClassNorm K E).range =
        (_root_.ideleClassNorm K L).range.map
          (ideleClassCongr
            (AlgEquiv.refl : K ≃ₐ[ℚ] K)).toMonoidHom :=
      htransport.symm
    _ = (_root_.ideleClassNorm K L).range := by
      ext c
      constructor
      · rintro ⟨d, hd, rfl⟩
        simpa using hd
      · intro hc
        exact ⟨c, hc, by simp⟩

/-- The kernel of the maximal abelian global Artin map is exactly the
identity component of the idele class group. -/
@[simp]
theorem maximalAbelianGlobalArtin_ker :
    (maximalAbelianGlobalArtin K).ker =
      ideleClassIdentityComponent K := by
  apply le_antisymm
  · intro c hc
    change (maximalAbelianGlobalArtin K).toMonoidHom c = 1 at hc
    by_contra hcIdentity
    obtain ⟨H, hHclosed, hHfinite, _, hcH⟩ :=
      exists_closedFiniteIndexSubgroup_not_mem_of_not_mem_identityComponent
        K c hcIdentity
    let : H.FiniteIndex := hHfinite
    let L := closedFiniteIndexClassField (K := K) H hHclosed
    let : NumberField L := NumberField.of_module_finite K L
    let E := finiteAbelianExtensionInMaximalAbelianExtension K L
    let : NumberField E := NumberField.of_module_finite K E
    have hNormE : (_root_.ideleClassNorm K E).range = H := by
      calc
        (_root_.ideleClassNorm K E).range =
            (_root_.ideleClassNorm K L).range :=
          finiteAbelianExtensionInMaximalAbelianExtension_ideleClassNorm_range
            K L
        _ = H :=
          closedFiniteIndexClassField_ideleClassNorm_range
            (K := K) H hHclosed
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (IdeleGroup.principalSubgroup K) c
    have hFiniteArtin :
        globalIdeleClassArtinMonoidHom
            (K := K) (L := E)
            (QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K) a) = 1 := by
      rw [globalIdeleClassArtinMonoidHom_mk,
        ← maximalAbelianGlobalArtin_finiteProjection K a E]
      change
        (AlgEquiv.restrictNormalHom
          (F := K) (K₁ := maximalAbelianExtension K) E)
            ((maximalAbelianGlobalArtin K).toMonoidHom
              (QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K) a)) = 1
      calc
        _ = (AlgEquiv.restrictNormalHom
              (F := K) (K₁ := maximalAbelianExtension K) E) 1 :=
          congrArg
            (AlgEquiv.restrictNormalHom
              (F := K) (K₁ := maximalAbelianExtension K) E) hc
        _ = 1 := map_one _
    have hNormMem :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a ∈
          (_root_.ideleClassNorm K E).range :=
      (globalIdeleClassArtinMonoidHom_eq_one_iff
        (K := K) (L := E) _).mp hFiniteArtin
    rw [hNormE] at hNormMem
    exact hcH hNormMem
  · exact
      ideleClassIdentityComponent_le_ker K
        (maximalAbelianGlobalArtin K)

/-- Maximal abelian reciprocity identifies the component quotient of the
idele class group with the maximal abelian Galois group. -/
noncomputable def ideleClassComponentQuotientEquivMaximalAbelianGalois :
    ideleClassComponentQuotient K ≃ₜ*
      Gal(maximalAbelianExtension K / K) := by
  let e : ideleClassComponentQuotient K ≃*
      Gal(maximalAbelianExtension K / K) :=
    QuotientGroup.liftEquiv
      (ideleClassIdentityComponent K)
      (maximalAbelianGlobalArtin_surjective K)
      (maximalAbelianGlobalArtin_ker K).symm
  have heContinuous : Continuous e := by
    apply
      (QuotientGroup.isQuotientMap_mk
        (ideleClassIdentityComponent K)).continuous_iff.mpr
    refine
      (maximalAbelianGlobalArtin K).continuous_toFun.congr
        (fun c => ?_)
    exact
      (QuotientGroup.liftEquiv_coe
        (ideleClassIdentityComponent K)
        (maximalAbelianGlobalArtin_surjective K)
        (maximalAbelianGlobalArtin_ker K).symm c).symm
  let h := heContinuous.homeoOfEquivCompactToT2
  exact
    { toMulEquiv := e
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }

/-- Evaluation of component-quotient reciprocity on an idele class is the
maximal abelian global Artin map. -/
@[simp]
theorem ideleClassComponentQuotientEquivMaximalAbelianGalois_mk
    (c : IdeleClassGroup K) :
    ideleClassComponentQuotientEquivMaximalAbelianGalois K
        (QuotientGroup.mk'
          (ideleClassIdentityComponent K) c) =
      maximalAbelianGlobalArtin K c := by
  change
    QuotientGroup.liftEquiv
        (ideleClassIdentityComponent K)
        (maximalAbelianGlobalArtin_surjective K)
        (maximalAbelianGlobalArtin_ker K).symm
        (QuotientGroup.mk'
          (ideleClassIdentityComponent K) c) =
      maximalAbelianGlobalArtin K c
  exact QuotientGroup.liftEquiv_coe _ _ _ _

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.InfiniteAbelianClassFieldCorrespondence
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Infinite abelian class-field correspondence

Maximal abelian reciprocity transports closed subgroups of the idele-class
component quotient to closed subgroups of the maximal abelian Galois group.
Composing this transport with the infinite Galois correspondence gives the
order-reversing infinite abelian class-field correspondence.
-/

open scoped Classical NumberField

noncomputable section

namespace ClosedSubgroup

variable {G H : Type*}
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

/-- Transport a closed subgroup along a continuous multiplicative
equivalence. -/
noncomputable def mapContinuousMulEquiv
    (e : G ≃ₜ* H) (S : ClosedSubgroup G) : ClosedSubgroup H where
  toSubgroup := e.toMulEquiv.mapSubgroup S.toSubgroup
  isClosed' := by
    change IsClosed (e '' (S : Set G))
    exact e.toHomeomorph.isClosedMap (S : Set G) S.isClosed'

/-- A continuous multiplicative equivalence induces an order equivalence on
closed subgroups. -/
noncomputable def orderIsoMapContinuousMulEquiv
    (e : G ≃ₜ* H) : ClosedSubgroup G ≃o ClosedSubgroup H where
  toFun := mapContinuousMulEquiv e
  invFun := mapContinuousMulEquiv e.symm
  left_inv S := by
    apply ClosedSubgroup.toSubgroup_injective
    change
      e.symm.toMulEquiv.mapSubgroup
          (e.toMulEquiv.mapSubgroup S.toSubgroup) =
        S.toSubgroup
    exact e.toMulEquiv.mapSubgroup.left_inv S.toSubgroup
  right_inv T := by
    apply ClosedSubgroup.toSubgroup_injective
    change
      e.toMulEquiv.mapSubgroup
          (e.symm.toMulEquiv.mapSubgroup T.toSubgroup) =
        T.toSubgroup
    exact e.toMulEquiv.mapSubgroup.right_inv T.toSubgroup
  map_rel_iff' {S T} := by
    change
      e.toMulEquiv.mapSubgroup S.toSubgroup ≤
          e.toMulEquiv.mapSubgroup T.toSubgroup ↔
        S.toSubgroup ≤ T.toSubgroup
    exact e.toMulEquiv.mapSubgroup.le_iff_le

/-- The order-dual form of closed-subgroup transport. -/
noncomputable def orderDualIsoMapContinuousMulEquiv
    (e : G ≃ₜ* H) :
    (ClosedSubgroup G)ᵒᵈ ≃o (ClosedSubgroup H)ᵒᵈ where
  toFun S := OrderDual.toDual
    (mapContinuousMulEquiv e (OrderDual.ofDual S))
  invFun T := OrderDual.toDual
    (mapContinuousMulEquiv e.symm (OrderDual.ofDual T))
  left_inv S := by
    exact congrArg OrderDual.toDual
      ((orderIsoMapContinuousMulEquiv e).left_inv (OrderDual.ofDual S))
  right_inv T := by
    exact congrArg OrderDual.toDual
      ((orderIsoMapContinuousMulEquiv e).right_inv (OrderDual.ofDual T))
  map_rel_iff' {S T} := by
    change
      mapContinuousMulEquiv e (OrderDual.ofDual T) ≤
          mapContinuousMulEquiv e (OrderDual.ofDual S) ↔
        OrderDual.ofDual T ≤ OrderDual.ofDual S
    exact (orderIsoMapContinuousMulEquiv e).le_iff_le

@[simp]
theorem coe_mapContinuousMulEquiv
    (e : G ≃ₜ* H) (S : ClosedSubgroup G) :
    (mapContinuousMulEquiv e S : Set H) = e '' (S : Set G) := by
  change
    (↑(Subgroup.map e.toMonoidHom S.toSubgroup) : Set H) =
      e.toMonoidHom '' (S : Set G)
  exact Subgroup.coe_map e.toMonoidHom S.toSubgroup

end ClosedSubgroup

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable (K : Type) [Field K] [NumberField K]

/-- The infinite abelian class-field correspondence.  The order dual in the
domain records that larger closed idele-class subgroups correspond to smaller
intermediate fields. -/
noncomputable def infiniteAbelianClassFieldCorrespondence :
    (ClosedSubgroup (ideleClassComponentQuotient K))ᵒᵈ ≃o
      IntermediateField K (maximalAbelianExtension K) :=
  (ClosedSubgroup.orderDualIsoMapContinuousMulEquiv
      (ideleClassComponentQuotientEquivMaximalAbelianGalois K)).trans
    (InfiniteGalois.IntermediateFieldEquivClosedSubgroup
      (k := K) (K := maximalAbelianExtension K)).symm

/-- Forward evaluation is the fixed field of the transported closed
idele-class subgroup. -/
@[simp]
theorem infiniteAbelianClassFieldCorrespondence_apply
    (H : ClosedSubgroup (ideleClassComponentQuotient K)) :
    infiniteAbelianClassFieldCorrespondence K (OrderDual.toDual H) =
      IntermediateField.fixedField
        (ClosedSubgroup.mapContinuousMulEquiv
          (ideleClassComponentQuotientEquivMaximalAbelianGalois K) H) :=
  rfl

/-- The inverse correspondence is the fixing subgroup transported back to
the idele-class component quotient. -/
@[simp]
theorem infiniteAbelianClassFieldCorrespondence_symm_apply
    (L : IntermediateField K (maximalAbelianExtension K)) :
    (infiniteAbelianClassFieldCorrespondence K).symm L =
      OrderDual.toDual
        (ClosedSubgroup.mapContinuousMulEquiv
          (ideleClassComponentQuotientEquivMaximalAbelianGalois K).symm
          { toSubgroup := L.fixingSubgroup
            isClosed' := InfiniteGalois.fixingSubgroup_isClosed L }) :=
  rfl

/-- The fixing subgroup of the field corresponding to `H` is exactly the
transport of `H` by maximal abelian reciprocity. -/
theorem infiniteAbelianClassFieldCorrespondence_fixingSubgroup
    (H : ClosedSubgroup (ideleClassComponentQuotient K)) :
    (infiniteAbelianClassFieldCorrespondence K
        (OrderDual.toDual H)).fixingSubgroup =
      (ClosedSubgroup.mapContinuousMulEquiv
        (ideleClassComponentQuotientEquivMaximalAbelianGalois K) H).toSubgroup := by
  rw [infiniteAbelianClassFieldCorrespondence_apply]
  exact InfiniteGalois.fixingSubgroup_fixedField _

/-- A field in the infinite abelian correspondence is finite over the base
exactly when the corresponding closed idele-class subgroup is open. -/
theorem infiniteAbelianClassFieldCorrespondence_finite_iff_open
    (H : ClosedSubgroup (ideleClassComponentQuotient K)) :
    FiniteDimensional K
        (infiniteAbelianClassFieldCorrespondence K
          (OrderDual.toDual H)) ↔
      IsOpen (H : Set (ideleClassComponentQuotient K)) := by
  let L :=
    infiniteAbelianClassFieldCorrespondence K (OrderDual.toDual H)
  let e := ideleClassComponentQuotientEquivMaximalAbelianGalois K
  let T := ClosedSubgroup.mapContinuousMulEquiv e H
  have hfix : L.fixingSubgroup = T.toSubgroup := by
    simpa only [L, T, e] using
      infiniteAbelianClassFieldCorrespondence_fixingSubgroup K H
  calc
    FiniteDimensional K L ↔
        IsOpen (L.fixingSubgroup : Set
          Gal(maximalAbelianExtension K / K)) :=
      (InfiniteGalois.isOpen_iff_finite L).symm
    _ ↔ IsOpen (T : Set Gal(maximalAbelianExtension K / K)) := by
      rw [hfix]
      change
        IsOpen (T : Set Gal(maximalAbelianExtension K / K)) ↔
          IsOpen (T : Set Gal(maximalAbelianExtension K / K))
      exact Iff.rfl
    _ ↔ IsOpen (H : Set (ideleClassComponentQuotient K)) := by
      change
        IsOpen (e '' (H : Set (ideleClassComponentQuotient K))) ↔
          IsOpen (H : Set (ideleClassComponentQuotient K))
      exact e.toHomeomorph.isOpen_image

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.HilbertFamilyAlgEquiv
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
# Hilbert-pairing families under equivalences of number fields

A number-field equivalence permutes finite places and identifies the
corresponding adic completions. The local pairings and their finite factors
can therefore be transported without changing their normalization.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- A primitive root in the number field remains primitive in every finite
adic completion. -/
theorem primitiveRoots_nonempty_adicCompletion
    (F : Type u) [Field F] [NumberField F]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (v : HeightOneSpectrum (𝓞 F)) :
    (primitiveRoots (n : ℕ) (v.adicCompletion F)).Nonempty := by
  obtain ⟨ζ, hζ⟩ := hmu
  exact ⟨algebraMap F (v.adicCompletion F) ζ,
    (mem_primitiveRoots n.pos).2
      (((mem_primitiveRoots n.pos).1 hζ).map_of_injective
        (algebraMap F (v.adicCompletion F)).injective)⟩

/-- Transport a global family through the finite-place and adic-completion
equivalences induced by an equivalence of number fields. -/
def globalHilbertPairingFamilyCongr
    {F : Type u} {G : Type v}
    [Field F] [NumberField F] [Field G] [NumberField G]
    (e : F ≃ₐ[ℚ] G) (n : ℕ+)
    (hmuF : (primitiveRoots (n : ℕ) F).Nonempty)
    (BF : GlobalHilbertPairingFamily F n) :
    GlobalHilbertPairingFamily G n := fun W =>
  hilbertPairingOfRingEquiv
    (finitePlaceAdicCompletionCongrEquiv e W) n
    (primitiveRoots_nonempty_adicCompletion F n hmuF
      ((finitePlaceCongr e).symm W))
    (BF ((finitePlaceCongr e).symm W))

/-- Local Hilbert-pairing laws survive transport of the global family. -/
theorem globalHilbertPairingFamilyCongr_isLocallyHilbert
    {F : Type u} {G : Type v}
    [Field F] [NumberField F] [Field G] [NumberField G]
    (e : F ≃ₐ[ℚ] G) (n : ℕ+)
    (hmuF : (primitiveRoots (n : ℕ) F).Nonempty)
    (BF : GlobalHilbertPairingFamily F n)
    (hBF : GlobalHilbertPairingFamily.IsLocallyHilbert F BF) :
    GlobalHilbertPairingFamily.IsLocallyHilbert G
      (globalHilbertPairingFamilyCongr e n hmuF BF) := by
  intro W
  exact hilbertPairingOfRingEquiv_isLocalHilbertPairing
    (finitePlaceAdicCompletionCongrEquiv e W) n
    (primitiveRoots_nonempty_adicCompletion F n hmuF
      ((finitePlaceCongr e).symm W))
    (BF ((finitePlaceCongr e).symm W))
    (hBF ((finitePlaceCongr e).symm W))

/-- At corresponding places, finite factors of the transported family are
related by the equivalence of global roots of unity. -/
theorem globalHilbertPairingFamilyCongr_finiteFactor
    {F : Type u} {G : Type v}
    [Field F] [NumberField F] [Field G] [NumberField G]
    (e : F ≃ₐ[ℚ] G) (n : ℕ+)
    (hmuF : (primitiveRoots (n : ℕ) F).Nonempty)
    (hmuG : (primitiveRoots (n : ℕ) G).Nonempty)
    (BF : GlobalHilbertPairingFamily F n)
    (W : HeightOneSpectrum (𝓞 G)) (a b : Fˣ) :
    rootsOfUnityEquivOfRingEquiv e.toRingEquiv n hmuF
        (GlobalHilbertPairingFamily.finiteFactor F BF hmuF
          ((finitePlaceCongr e).symm W) a b) =
      GlobalHilbertPairingFamily.finiteFactor G
        (globalHilbertPairingFamilyCongr e n hmuF BF) hmuG W
        (Units.mapEquiv e.toRingEquiv.toMulEquiv a)
        (Units.mapEquiv e.toRingEquiv.toMulEquiv b) := by
  let w := (finitePlaceCongr e).symm W
  let : Algebra F G := e.toRingHom.toAlgebra
  have hKM : finitePlaceBelow (K := F) W = w := by
    apply HeightOneSpectrum.ext
    rfl
  have hcomm (x : F) :
      finitePlaceAdicCompletionCongrEquiv e W
          (algebraMap F (w.adicCompletion F) x) =
        algebraMap G (W.adicCompletion G) (e x) := by
    change finitePlaceAdicCompletionMap F G w ⟨W, hKM⟩
        (x : w.adicCompletion F) =
      algebraMap G (W.adicCompletion G) (e x)
    rw [finitePlaceAdicCompletionMap_coe]
    rfl
  exact globalHilbertPairingFamily_finiteFactor_congr
    e.toRingEquiv n hmuF hmuG w W
    (finitePlaceAdicCompletionCongrEquiv e W) hcomm
    (primitiveRoots_nonempty_adicCompletion F n hmuF w)
    BF (globalHilbertPairingFamilyCongr e n hmuF BF) rfl a b

/-- Finite support of global evaluations is invariant under an equivalence
of number fields. -/
theorem globalHilbertPairingFamilyCongr_hasFiniteSupport
    {F : Type u} {G : Type v}
    [Field F] [NumberField F] [Field G] [NumberField G]
    (e : F ≃ₐ[ℚ] G) (n : ℕ+)
    (hmuF : (primitiveRoots (n : ℕ) F).Nonempty)
    (hmuG : (primitiveRoots (n : ℕ) G).Nonempty)
    (BF : GlobalHilbertPairingFamily F n)
    (hBF : GlobalHilbertPairingFamily.HasFiniteSupport F BF hmuF) :
    GlobalHilbertPairingFamily.HasFiniteSupport G
      (globalHilbertPairingFamilyCongr e n hmuF BF) hmuG := by
  let eu : Fˣ ≃* Gˣ := Units.mapEquiv e.toRingEquiv.toMulEquiv
  let er : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) G :=
    rootsOfUnityEquivOfRingEquiv e.toRingEquiv n hmuF
  intro a b
  have hsource : Function.HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 F) =>
        er (GlobalHilbertPairingFamily.finiteFactor F BF hmuF v
          (eu.symm a) (eu.symm b))) :=
    Function.HasFiniteMulSupport.fun_comp
      (hBF (eu.symm a) (eu.symm b)) (map_one er)
  have hreindex := Function.HasFiniteMulSupport.fun_comp_of_injective
    (finitePlaceCongr e).symm.injective hsource
  convert hreindex using 1
  funext W
  have hfactor := globalHilbertPairingFamilyCongr_finiteFactor
    e n hmuF hmuG BF W (eu.symm a) (eu.symm b)
  change er (GlobalHilbertPairingFamily.finiteFactor F BF hmuF
      ((finitePlaceCongr e).symm W) (eu.symm a) (eu.symm b)) =
    GlobalHilbertPairingFamily.finiteFactor G
      (globalHilbertPairingFamilyCongr e n hmuF BF) hmuG W
      (eu (eu.symm a)) (eu (eu.symm b)) at hfactor
  rw [eu.apply_symm_apply, eu.apply_symm_apply] at hfactor
  exact hfactor.symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.HilbertProductFormulaAlgEquiv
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
# Transport of the Hilbert product formula

The product formula is invariant under a number-field equivalence. The
finite product is reindexed by the induced equivalence of finite places,
and the ordinary infinite product by the equivalence of infinite places.
-/

open scoped BigOperators NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The Hilbert product formula survives transport of the local-pairing
family across a number-field equivalence. -/
theorem globalHilbertPairingFamilyCongr_productFormula
    {F : Type u} {G : Type v}
    [Field F] [NumberField F] [Field G] [NumberField G]
    (e : F ≃ₐ[ℚ] G) (n : ℕ+)
    (hmuF : (primitiveRoots (n : ℕ) F).Nonempty)
    (hmuG : (primitiveRoots (n : ℕ) G).Nonempty)
    (BF : GlobalHilbertPairingFamily F n)
    (hBF : ∀ a b : Fˣ,
      (∏ v : InfinitePlace F,
          globalInfinitePlaceHilbertSymbol F n v a b) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 F),
          GlobalHilbertPairingFamily.finiteFactor F BF hmuF v a b = 1) :
    ∀ a b : Gˣ,
      (∏ W : InfinitePlace G,
          globalInfinitePlaceHilbertSymbol G n W a b) *
        ∏ᶠ W : HeightOneSpectrum (𝓞 G),
          GlobalHilbertPairingFamily.finiteFactor G
            (globalHilbertPairingFamilyCongr e n hmuF BF) hmuG W a b = 1 := by
  let eu : Fˣ ≃* Gˣ := Units.mapEquiv e.toRingEquiv.toMulEquiv
  let er : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) G :=
    rootsOfUnityEquivOfRingEquiv e.toRingEquiv n hmuF
  let eFin := finitePlaceCongr e
  let eInf := infinitePlaceEquivOfRingEquiv e.toRingEquiv
  intro a b
  let a₀ : Fˣ := eu.symm a
  let b₀ : Fˣ := eu.symm b
  let fInf : InfinitePlace F → rootsOfUnity (n : ℕ) F :=
    fun v => globalInfinitePlaceHilbertSymbol F n v a₀ b₀
  let fFin : HeightOneSpectrum (𝓞 F) → rootsOfUnity (n : ℕ) F :=
    fun v => GlobalHilbertPairingFamily.finiteFactor F BF hmuF v a₀ b₀
  have hInf (W : InfinitePlace G) :
      globalInfinitePlaceHilbertSymbol G n W a b =
        er (fInf (eInf.symm W)) := by
    have h := globalInfinitePlaceHilbertSymbol_congr
      e.toRingEquiv n hmuF W a₀ b₀
    change er (fInf (eInf.symm W)) =
      globalInfinitePlaceHilbertSymbol G n W
        (eu a₀) (eu b₀) at h
    rw [eu.apply_symm_apply, eu.apply_symm_apply] at h
    exact h.symm
  have hFin (W : HeightOneSpectrum (𝓞 G)) :
      GlobalHilbertPairingFamily.finiteFactor G
          (globalHilbertPairingFamilyCongr e n hmuF BF) hmuG W a b =
        er (fFin (eFin.symm W)) := by
    have h := globalHilbertPairingFamilyCongr_finiteFactor
      e n hmuF hmuG BF W a₀ b₀
    change er (fFin (eFin.symm W)) =
      GlobalHilbertPairingFamily.finiteFactor G
        (globalHilbertPairingFamilyCongr e n hmuF BF) hmuG W
        (eu a₀) (eu b₀) at h
    rw [eu.apply_symm_apply, eu.apply_symm_apply] at h
    exact h.symm
  have hInfProd :
      (∏ W : InfinitePlace G,
        globalInfinitePlaceHilbertSymbol G n W a b) =
      er (∏ v : InfinitePlace F, fInf v) := by
    calc
      _ = ∏ W : InfinitePlace G, er (fInf (eInf.symm W)) := by
        apply Fintype.prod_congr
        intro W
        exact hInf W
      _ = er (∏ W : InfinitePlace G, fInf (eInf.symm W)) :=
        (map_prod er _ _).symm
      _ = er (∏ v : InfinitePlace F, fInf v) := by
        rw [Equiv.prod_comp eInf.symm fInf]
  have hFinProd :
      (∏ᶠ W : HeightOneSpectrum (𝓞 G),
        GlobalHilbertPairingFamily.finiteFactor G
          (globalHilbertPairingFamilyCongr e n hmuF BF) hmuG W a b) =
      er (∏ᶠ v : HeightOneSpectrum (𝓞 F), fFin v) := by
    calc
      _ = ∏ᶠ W : HeightOneSpectrum (𝓞 G), er (fFin (eFin.symm W)) :=
        finprod_congr hFin
      _ = er (∏ᶠ W : HeightOneSpectrum (𝓞 G), fFin (eFin.symm W)) :=
        (MulEquiv.map_finprod er _).symm
      _ = er (∏ᶠ v : HeightOneSpectrum (𝓞 F), fFin v) := by
        rw [finprod_comp_equiv eFin.symm]
  calc
    _ = er (∏ v : InfinitePlace F, fInf v) *
          er (∏ᶠ v : HeightOneSpectrum (𝓞 F), fFin v) := by
            rw [hInfProd, hFinProd]
    _ = er ((∏ v : InfinitePlace F, fInf v) *
          ∏ᶠ v : HeightOneSpectrum (𝓞 F), fFin v) :=
      (map_mul er _ _).symm
    _ = er 1 := congrArg er (hBF a₀ b₀)
    _ = 1 := map_one er

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticClassFieldCorrespondence
section















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/












set_option autoImplicit false

/-!
# Arithmetic topological class-field correspondence

For a closed finite-index subgroup `H ≤ C_K`, the selected actual
class field has norm range exactly `H`.  This module records the
canonical arithmetic reciprocity homeomorphism
`Gal(L/K) ≃ₜ* C_K/H`, so both the field and the topological group map
are fixed rather than merely asserted to exist.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

/-- Fix the commutative idèle-class instance path used by every quotient in
this module, so the norm quotient and the literal quotient share one normality
construction during elaboration. -/
local instance
    arithmeticClassFieldCorrespondenceIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

 noncomputable def
    arithmeticClosedFiniteIndexClassFieldReciprocityData
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    {e : Gal((closedFiniteIndexClassField
            (K := K) H hclosed) / K) ≃ₜ*
          IdeleClassGroup K ⧸ H //
      ∀ c : IdeleClassGroup K,
        e (arithmeticGlobalNormResidueMonoidHom K
            (closedFiniteIndexClassField
              (K := K) H hclosed) c) =
          QuotientGroup.mk' H c} := by
  letI : DiscreteTopology
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K
          (closedFiniteIndexClassField
            (K := K) H hclosed)).range) :=
    ideleClassNormQuotient_discreteTopology K
      (closedFiniteIndexClassField
        (K := K) H hclosed)
  letI : DiscreteTopology
      (IdeleClassGroup K ⧸ H) :=
    QuotientGroup.discreteTopology
      (Subgroup.isOpen_of_isClosed_of_finiteIndex H hclosed)
  let quotientTransport :
      (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K
            (closedFiniteIndexClassField
              (K := K) H hclosed)).range) ≃ₜ*
        IdeleClassGroup K ⧸ H :=
    { QuotientGroup.quotientMulEquivOfEq
        (closedFiniteIndexClassField_ideleClassNorm_range
          (K := K) H hclosed) with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  refine
    ⟨(arithmeticGlobalReciprocityContinuousMulEquiv
        K (closedFiniteIndexClassField
          (K := K) H hclosed)).trans quotientTransport, ?_⟩
  intro c
  calc
    ((arithmeticGlobalReciprocityContinuousMulEquiv
        K (closedFiniteIndexClassField
          (K := K) H hclosed)).trans quotientTransport)
          (arithmeticGlobalNormResidueMonoidHom K
            (closedFiniteIndexClassField
              (K := K) H hclosed) c) =
        quotientTransport
          (arithmeticGlobalReciprocityContinuousMulEquiv K
            (closedFiniteIndexClassField
              (K := K) H hclosed)
            (arithmeticGlobalNormResidueMonoidHom K
              (closedFiniteIndexClassField
                (K := K) H hclosed) c)) := rfl
    _ = quotientTransport
          (QuotientGroup.mk'
            (_root_.ideleClassNorm K
              (closedFiniteIndexClassField
                (K := K) H hclosed)).range c) :=
      congrArg quotientTransport
        (arithmeticGlobalReciprocityContinuousMulEquiv_globalNormResidue
          K (closedFiniteIndexClassField
            (K := K) H hclosed) c)
    _ = QuotientGroup.mk' H c :=
      QuotientGroup.quotientMulEquivOfEq_mk
        (closedFiniteIndexClassField_ideleClassNorm_range
          (K := K) H hclosed) c

/-- Arithmetic global reciprocity for the actual class field selected
by a closed finite-index idèle-class subgroup. -/
noncomputable def
    arithmeticClosedFiniteIndexClassFieldGaloisContinuousMulEquivNormQuotient
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Gal((closedFiniteIndexClassField
          (K := K) H hclosed) / K) ≃ₜ*
      IdeleClassGroup K ⧸ H :=
  (arithmeticClosedFiniteIndexClassFieldReciprocityData
    (K := K) H hclosed).1

/-- The arithmetic norm-residue symbol of an idèle class maps to its
literal class modulo the defining subgroup. -/
@[simp]
theorem
    arithmeticClosedFiniteIndexClassFieldGaloisContinuousMulEquivNormQuotient_globalNormResidue
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (c : IdeleClassGroup K) :
    arithmeticClosedFiniteIndexClassFieldGaloisContinuousMulEquivNormQuotient
        (K := K) H hclosed
        (arithmeticGlobalNormResidueMonoidHom K
          (closedFiniteIndexClassField
            (K := K) H hclosed) c) =
      QuotientGroup.mk' H c := by
  exact
    (arithmeticClosedFiniteIndexClassFieldReciprocityData
      (K := K) H hclosed).2 c

/-- The inverse correspondence sends a represented class modulo `H`
to its actual arithmetic global norm-residue automorphism. -/
@[simp]
theorem
    arithmeticClosedFiniteIndexClassFieldGaloisContinuousMulEquivNormQuotient_symm_mk
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (c : IdeleClassGroup K) :
    (arithmeticClosedFiniteIndexClassFieldGaloisContinuousMulEquivNormQuotient
      (K := K) H hclosed).symm
        (QuotientGroup.mk' H c) =
      arithmeticGlobalNormResidueMonoidHom K
        (closedFiniteIndexClassField
          (K := K) H hclosed) c := by
  let d :=
    arithmeticClosedFiniteIndexClassFieldReciprocityData
      (K := K) H hclosed
  change
    d.1.symm (QuotientGroup.mk' H c) =
      arithmeticGlobalNormResidueMonoidHom K
        (closedFiniteIndexClassField
          (K := K) H hclosed) c
  exact d.1.symm_apply_eq.mpr (d.2 c).symm

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.MathlibGlobalReciprocity
section




















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

















set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain

/-!
# Global class field theory implementation

This is the implementation layer for the reader-facing global CFT module.
It collects the existing finite reciprocity, maximal abelian reciprocity,
class-field existence, and infinite correspondence modules without adding
parallel names or existence wrappers.
-/

noncomputable section

namespace ClassFieldTheory.GlobalClassFieldComparison

/-- The idèle class group is commutative.  Keeping this witness public
stabilizes normal-subgroup arguments in exported quotient statements. -/
theorem ideleClassGroupIsMulCommutative
    (K : Type) [Field K] [NumberField K] :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance 2000] ideleClassGroupIsMulCommutative

/-- The ramified finite primes form a finite set.  Adding every real place
produces a public modulus outside which a number-field extension is
unramified, independently of any Artin-map construction. -/
theorem exists_unramifiedOutsideModulus
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    ∃ m : RayClassModulus K, IsUnramifiedOutsideModulus K L m := by
  classical
  let T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
    {v | ∃ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      w.asIdeal.LiesOver v.asIdeal ∧
        ¬ Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal}
  have hT : T.Finite :=
    AlgebraicNumberTheory.Ramification.finite_ramified_base_heightOne_primes
      (𝓞 K) (𝓞 L)
  let S := hT.toFinset
  let f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v => if v ∈ S then 1 else 0
  have hf : ∀ v, f v ≠ 0 → v ∈ S := by
    intro v hv
    by_contra hnot
    exact hv (by simp [f, hnot])
  let m : RayClassModulus K :=
    { finitePart := Finsupp.onFinset S f hf
      infinitePart := Finset.univ }
  refine ⟨m, ?_⟩
  constructor
  · intro v hv Q hQ hlie
    by_contra hram
    have hQne : Q ≠ ⊥ := by
      intro hbot
      have hunder := hlie.over
      rw [hbot, Ideal.under_bot] at hunder
      exact v.ne_bot hunder
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
      ⟨Q, hQ, hQne⟩
    have hvT : v ∈ T := ⟨w, hlie, hram⟩
    have hvS : v ∈ S := hT.mem_toFinset.mpr hvT
    apply hv
    apply Finsupp.mem_support_iff.mpr
    change (Finsupp.onFinset S f hf) v ≠ 0
    rw [Finsupp.onFinset_apply]
    simpa only [f, hvS, ite_true] using (one_ne_zero : (1 : ℕ) ≠ 0)
  · intro v hv hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- The public narrow modulus whose finite part is the actual norm conductor. -/
noncomputable def normConductorRayClassModulus
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] : RayClassModulus K := by
  classical
  exact
    { finitePart :=
        GlobalClassFieldTheory.GlobalClassFields.ideleClassNormNarrowFiniteConductor
          (K := K) (L := L)
      infinitePart := Finset.univ }

/-- The public norm-conductor modulus is the original narrow modulus. -/
theorem normConductorRayClassModulus_original
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] :
    rayClassModulusToOriginal K (normConductorRayClassModulus K L) =
      RayClass.Modulus.narrowOfFinite
        (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormNarrowFiniteConductor
          (K := K) (L := L)) := by
  classical
  apply RayClass.Modulus.ext
  · rfl
  · rfl

/-- The actual narrow finite norm conductor, together with every real place,
is a public modulus outside which a finite abelian extension is unramified. -/
theorem normConductorRayClassModulus_unramifiedOutside
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] :
    IsUnramifiedOutsideModulus K L (normConductorRayClassModulus K L) := by
  classical
  have hs :=
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_narrowFiniteConductor_support_eq_ramifiedBaseFinitePlaces
      (K := K) (L := L)
  constructor
  · intro v hv Q hQ hlie
    by_contra hram
    have hQne : Q ≠ ⊥ := by
      intro hbot
      have hunder := hlie.over
      rw [hbot, Ideal.under_bot] at hunder
      exact v.ne_bot hunder
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
      ⟨Q, hQ, hQne⟩
    have hvram : v ∈ _root_.ramifiedBaseFinitePlaces (K := K) (L := L) := by
      rw [_root_.mem_ramifiedBaseFinitePlaces_iff]
      exact ⟨w, hlie, hram⟩
    apply hv
    change v ∈
      (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)).support
    rw [hs]
    exact hvram
  · intro v hv hnot
    change (⟨v, hv⟩ : RayClassRealPlace K) ∉ Finset.univ at hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- The norm conductor yields a public modulus outside which the extension
is unramified. -/
theorem unramifiedOutside_normConductorModulus
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] :
    ∃ m : RayClassModulus K,
      m.finitePart =
        GlobalClassFieldTheory.GlobalClassFields.ideleClassNormNarrowFiniteConductor
          (K := K) (L := L) ∧
        IsUnramifiedOutsideModulus K L m := by
  refine ⟨normConductorRayClassModulus K L, ?_,
    normConductorRayClassModulus_unramifiedOutside K L⟩
  rfl

/-- The public norm-conductor modulus is a defining modulus for the actual
idèle-class norm subgroup. -/
 theorem normConductorRayClassModulus_isDefining
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] :
    RayClass.Modulus.congruenceSubgroup
        (rayClassModulusToOriginal K (normConductorRayClassModulus K L)) ≤
      (_root_.ideleClassNorm K L).range := by
  rw [normConductorRayClassModulus_original K L]
  exact GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_narrowFiniteConductor_isDefiningModulus
    (K := K) (L := L)

/-- Arithmetic global reciprocity, descended to the public ray class group
at the actual narrow norm conductor. -/
noncomputable def normConductorArtin
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] :
    RayClassGroup (normConductorRayClassModulus K L) →* (L ≃ₐ[K] L) := by
  let m := normConductorRayClassModulus K L
  let m' := rayClassModulusToOriginal K m
  have hm : RayClass.Modulus.congruenceSubgroup m' ≤
      (_root_.ideleClassNorm K L).range := by
    exact normConductorRayClassModulus_isDefining K L
  exact (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv
      K L).toMulEquiv.toMonoidHom.comp
    ((GlobalClassFieldTheory.IdealClassFieldTheory.idealRayClassArtinMap
      m' ((_root_.ideleClassNorm K L).range) hm).comp
        (rayClassGroupEquivOriginal K m).toMonoidHom)

/-- The conductor ray-class Artin map is onto the finite abelian Galois group. -/
theorem normConductorArtin_surjective
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] :
    Function.Surjective (normConductorArtin K L) := by
  unfold normConductorArtin
  exact (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv
    K L).surjective.comp
      ((GlobalClassFieldTheory.IdealClassFieldTheory.idealRayClassArtinMap_surjective
        (rayClassModulusToOriginal K (normConductorRayClassModulus K L))
        ((_root_.ideleClassNorm K L).range)
        (normConductorRayClassModulus_isDefining K L)).comp
        (rayClassGroupEquivOriginal K (normConductorRayClassModulus K L)).surjective)

/-- At a prime away from the norm conductor, the public Artin map agrees
with the arithmetic prime Artin element of the original idèle theory. -/
theorem normConductorArtin_prime
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ (normConductorRayClassModulus K L).finitePart.support) :
    normConductorArtin K L
        (rayClassOfFinitePrime (normConductorRayClassModulus K L) v hv) =
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v := by
  let m := normConductorRayClassModulus K L
  let m' := rayClassModulusToOriginal K m
  have hm : RayClass.Modulus.congruenceSubgroup m' ≤
      (_root_.ideleClassNorm K L).range := by
    exact normConductorRayClassModulus_isDefining K L
  have hv' : v ∉ m'.finitePart.support := hv
  change
    (GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv K L)
      (GlobalClassFieldTheory.IdealClassFieldTheory.idealRayClassArtinMap
        m' ((_root_.ideleClassNorm K L).range) hm
        (rayClassGroupEquivOriginal K m (rayClassOfFinitePrime m v hv))) = _
  rw [rayClassGroupEquivOriginal_prime K m v hv]
  change GlobalClassFieldTheory.IdealClassFieldTheory.arithmeticIdealArtinGaloisMap
      (K := K) (L := L) m' hm
      (RayClass.primeToModulusIdeal m' v hv') = _
  exact GlobalClassFieldTheory.IdealClassFieldTheory.arithmeticIdealArtinGaloisMap_primeIdeal_eq_arithmeticFinitePlacePrimeArtin
    (K := K) (L := L) m' hm v hv'

/-- The class field selected from a closed finite-index idèle-class subgroup
has exactly that subgroup as its norm group. -/
theorem classFieldExistence_normSubgroup
    (K : Type) [Field K] [NumberField K]
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (_root_.ideleClassNorm K
        (GlobalClassFieldTheory.GlobalClassFields.closedFiniteIndexClassField
          (K := K) H hclosed)).range = H :=
  GlobalClassFieldTheory.GlobalClassFields.closedFiniteIndexClassField_ideleClassNorm_range
    H hclosed

/-- The degree of the selected class field is the index of its defining
idèle-class subgroup. -/
theorem classFieldExistence_degree
    (K : Type) [Field K] [NumberField K]
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Module.finrank K
        (GlobalClassFieldTheory.GlobalClassFields.closedFiniteIndexClassField
          (K := K) H hclosed) = H.index :=
  GlobalClassFieldTheory.GlobalClassFields.closedFiniteIndexClassField_finrank_eq_index
    H hclosed

/-- The implemented arithmetic norm-residue isomorphism proves finite
abelian global reciprocity in quotient form. -/
theorem finiteAbelianGlobalReciprocity
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    Nonempty
      ((IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range) ≃ₜ*
        (L ≃ₐ[K] L)) := by
  exact
    ⟨GlobalClassFieldTheory.Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv K L⟩

/-- Maximal abelian reciprocity after quotienting by the identity
component. -/
theorem maximalAbelianGlobalReciprocity
    (K : Type) [Field K] [NumberField K] :
    Nonempty
      (ideleClassComponentQuotient K ≃ₜ*
        (maximalAbelianExtension K ≃ₐ[K] maximalAbelianExtension K)) := by
  exact
    ⟨GlobalClassFieldTheory.Reciprocity.ideleClassComponentQuotientEquivMaximalAbelianGalois K⟩

end ClassFieldTheory.GlobalClassFieldComparison

end

end

-- Begin source: ClassFieldTheory.Theorems.GlobalClassFieldTheory.FiniteAbelianGlobalReciprocity
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finite abelian global reciprocity

For a finite abelian extension `L/K`, global reciprocity supplies a modulus
and a surjective Artin map from its ray class group to `Gal(L/K)`.  The
extension is unramified away from that modulus, and prime classes are sent to
Mathlib's arithmetic Frobenius elements.

The statement is ideal-theoretic; its proof transports the existing idelic
reciprocity construction through the ray class comparison.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

/-- A finite abelian extension admits a Frobenius-normalized finite Artin map
through a ray class group. -/
theorem finiteAbelianGlobalReciprocity
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] :
    Nonempty (FiniteAbelianReciprocityData K L) := by
  let m := GlobalClassFieldComparison.normConductorRayClassModulus K L
  let hram : IsUnramifiedOutsideModulus K L m :=
    GlobalClassFieldComparison.normConductorRayClassModulus_unramifiedOutside K L
  refine ⟨{
    modulus := m
    unramifiedOutsideModulus := hram
    artin := GlobalClassFieldComparison.normConductorArtin K L
    artin_surjective := GlobalClassFieldComparison.normConductorArtin_surjective K L
    artin_frobenius := ?_
  }⟩
  intro v hv w hw
  calc
    GlobalClassFieldComparison.normConductorArtin K L (rayClassOfFinitePrime m v hv) =
        GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v :=
      GlobalClassFieldComparison.normConductorArtin_prime K L v hv
    _ = arithmeticFrobeniusAt (K := K) w :=
      GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
        (K := K) (L := L) v w hw (hram.1 v hv w.asIdeal inferInstance hw)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.PublicIdealArtinKernelComparison
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Comparing the public and ideal-theoretic Artin kernels

The public finite ray-class Artin map is normalized on all primes away from
its modulus.  Frobenius rigidity identifies its kernel with the genuine
idèle-class norm kernel.  We then compare that kernel with the established
ideal-theoretic Artin map on the same ray modulus.
-/

open scoped Classical NumberField IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory.GlobalClassFieldComparison

private theorem finiteAbelianReciprocity_primeArtin_eq_original
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ D.modulus.finitePart.support) :
    D.artin (rayClassOfFinitePrime D.modulus v hv) =
      GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v := by
  let w₀ := _root_.chosenFinitePlaceExtension (L := L) v
  let w := _root_.finitePlaceExtensionCentre (K := K) (L := L) v w₀
  have hw : w.asIdeal.LiesOver v.asIdeal :=
    _root_.finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w₀
  have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    (D.unramifiedOutsideModulus.1 v hv) w.asIdeal inferInstance hw
  calc
    D.artin (rayClassOfFinitePrime D.modulus v hv) =
        arithmeticFrobeniusAt (K := K) w :=
      D.artin_frobenius v hv w hw
    _ = GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v :=
      (arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
        (K := K) (L := L) v w hw hunram).symm

private theorem finiteAbelianReciprocity_originalPrimeNormalization
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L) :
    let m := rayClassModulusToOriginal K D.modulus
    let e := rayClassGroupEquivOriginalIdele K D.modulus
    let a : RayClass.RayClassGroup m →* (L ≃ₐ[K] L) :=
      D.artin.comp e.symm.toMonoidHom
    ∀ (v : HeightOneSpectrum (𝓞 K))
      (_hv : v ∉ m.finitePart.support),
      a (QuotientGroup.mk' m.congruenceSubgroup
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v))) =
        GlobalClassFieldTheory.GlobalClassFields.arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v := by
  intro m e a v hv
  have hvm : v ∉ D.modulus.finitePart.support := hv
  change D.artin (e.symm (QuotientGroup.mk' m.congruenceSubgroup
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
      (IdeleGroup.finitePrimeIdele v)))) = _
  rw [← rayClassGroupEquivOriginalIdele_prime K D.modulus v hvm]
  simpa only [e, MulEquiv.symm_apply_apply] using
    finiteAbelianReciprocity_primeArtin_eq_original K L D v hvm

/-- The modulus of public finite abelian reciprocity data defines the
extension's genuine idèle-class norm subgroup.  This follows from prime
normalization, rather than being an additional field of the data. -/
theorem finiteAbelianReciprocity_modulus_isDefining
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L) :
    (rayClassModulusToOriginal K D.modulus).congruenceSubgroup ≤
      (_root_.ideleClassNorm K L).range := by
  let m := rayClassModulusToOriginal K D.modulus
  let e := rayClassGroupEquivOriginalIdele K D.modulus
  let a : RayClass.RayClassGroup m →* (L ≃ₐ[K] L) :=
    D.artin.comp e.symm.toMonoidHom
  have hprime := finiteAbelianReciprocity_originalPrimeNormalization K L D
  have hnorm :=
    GlobalClassFieldTheory.GlobalClassFields.rayModulus_normSubgroup_eq_artinKer_preimage
      m a hprime
  intro x hx
  rw [hnorm]
  change a (QuotientGroup.mk' m.congruenceSubgroup x) = 1
  have hmk : QuotientGroup.mk' m.congruenceSubgroup x = 1 := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hx
  rw [hmk, map_one]

/-- On a fractional ideal prime to the modulus, the public Artin map is
trivial exactly when the original ideal Artin map is trivial. -/
theorem publicArtinKer_iff_idealArtinKernel
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L)
    (I : rayClassPrimeToIdeals D.modulus) :
    (QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo D.modulus) I) ∈
        D.artin.ker ↔
      I ∈ GlobalClassFieldTheory.IdealClassFieldTheory.idealArtinKernel
        (rayClassModulusToOriginal K D.modulus)
        (_root_.ideleClassNorm K L).range
        (finiteAbelianReciprocity_modulus_isDefining K L D) := by
  let : IsMulCommutative (IdeleClassGroup K) :=
    ⟨⟨fun x y => mul_comm x y⟩⟩
  let : ((_root_.ideleClassNorm K L).range).Normal :=
    Subgroup.normal_of_isMulCommutative _
  let m := rayClassModulusToOriginal K D.modulus
  let G := RayClass.primeToModulusIdeals m
  let hComm : IsMulCommutative G :=
    IsMulCommutative.of_comm (fun x y => Subtype.ext (mul_comm x.1 y.1))
  let M : Subgroup G := rayPrincipalIdealSubgroupInPrimeTo D.modulus
  let N : Subgroup G := RayClass.principalRayIdealSubgroup m
  let hMN : M = N := rayPrincipalIdealSubgroup_eq K D.modulus
  let hM : M.Normal :=
    @Subgroup.normal_of_isMulCommutative G _ hComm M
  let hN : N.Normal :=
    @Subgroup.normal_of_isMulCommutative G _ hComm N
  let e := rayClassGroupEquivOriginalIdele K D.modulus
  let a : RayClass.RayClassGroup m →* (L ≃ₐ[K] L) :=
    D.artin.comp e.symm.toMonoidHom
  have hprime := finiteAbelianReciprocity_originalPrimeNormalization K L D
  have hnorm :=
    GlobalClassFieldTheory.GlobalClassFields.rayModulus_normSubgroup_eq_artinKer_preimage
      m a hprime
  let q : RayClass.RayClassGroup m :=
    (RayClass.rayClassGroupEquivIdealRayClassGroup m).symm
      (QuotientGroup.mk'
        (RayClass.principalRayIdealSubgroup m) I)
  have he : e (QuotientGroup.mk'
      (rayPrincipalIdealSubgroupInPrimeTo D.modulus) I) = q := by
    change (rayClassGroupEquivOriginal K D.modulus).trans
      (RayClass.rayClassGroupEquivIdealRayClassGroup m).symm
        (QuotientGroup.mk'
          (rayPrincipalIdealSubgroupInPrimeTo D.modulus) I) = q
    rw [MulEquiv.trans_apply]
    change (RayClass.rayClassGroupEquivIdealRayClassGroup m).symm
      ((rayClassGroupEquivOriginal K D.modulus)
        (QuotientGroup.mk'
          (rayPrincipalIdealSubgroupInPrimeTo D.modulus) I)) = q
    have hideal : (rayClassGroupEquivOriginal K D.modulus)
        (QuotientGroup.mk'
          (rayPrincipalIdealSubgroupInPrimeTo D.modulus) I) =
        QuotientGroup.mk'
          (RayClass.principalRayIdealSubgroup m) I := by
      change (@QuotientGroup.quotientMulEquivOfEq G _ M N
        hM hN hMN) (QuotientGroup.mk' M I) =
          QuotientGroup.mk' N I
      rfl
    rw [hideal]
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective m.congruenceSubgroup q
  have hArtin : D.artin (QuotientGroup.mk'
      (rayPrincipalIdealSubgroupInPrimeTo D.modulus) I) = 1 ↔
      x ∈ (_root_.ideleClassNorm K L).range := by
    rw [hnorm]
    change _ ↔ a (QuotientGroup.mk' m.congruenceSubgroup x) = 1
    rw [hx, ← he]
    change _ ↔ D.artin
      (e.symm (e (QuotientGroup.mk'
        (rayPrincipalIdealSubgroupInPrimeTo D.modulus) I))) = 1
    rw [e.symm_apply_apply]
  have hIdealArtin :
      GlobalClassFieldTheory.IdealClassFieldTheory.idealArtinMap m
        (_root_.ideleClassNorm K L).range
        (finiteAbelianReciprocity_modulus_isDefining K L D) I =
      QuotientGroup.mk' (_root_.ideleClassNorm K L).range x := by
    change GlobalClassFieldTheory.IdealClassFieldTheory.rayClassToNormQuotient
      m (_root_.ideleClassNorm K L).range
      (finiteAbelianReciprocity_modulus_isDefining K L D) q = _
    rw [← hx]
    rfl
  change D.artin (QuotientGroup.mk'
      (rayPrincipalIdealSubgroupInPrimeTo D.modulus) I) = 1 ↔
    GlobalClassFieldTheory.IdealClassFieldTheory.idealArtinMap m
      (_root_.ideleClassNorm K L).range
      (finiteAbelianReciprocity_modulus_isDefining K L D) I = 1
  rw [hIdealArtin]
  exact hArtin.trans (QuotientGroup.eq_one_iff x).symm

end ClassFieldTheory.GlobalClassFieldComparison

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.PublicIdealNormArtinKernel
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Ideal norms lie in the normalized Artin kernel

The forward inclusion of the ideal-theoretic norm-kernel formula follows
prime by prime.  The reverse inclusion needs a separate approximation
argument and is not asserted here.
-/

open scoped Classical NumberField IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory.GlobalClassFieldComparison

private theorem publicIdealNormDomain_eq_source
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (m : RayClassModulus K) :
    rayClassPrimeToIdealNormDomain K L m =
      RayClass.primeToModulusIdeals
        (RayClass.idealNormLiftedModulus (K := K) (L := L)
          (rayClassModulusToOriginal K m)) := by
  apply Subgroup.ext
  intro I
  change (∀ W, fractionalIdealNormPrimeBelow K L W ∈
      m.finitePart.support →
        FractionalIdeal.count L W
          (I : FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = 0) ↔
    (∀ W, W ∈ (RayClass.idealNormLiftedModulus
      (K := K) (L := L) (rayClassModulusToOriginal K m)).finitePart.support →
        FractionalIdeal.count L W
          (I : FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = 0)
  have hbelow (W : HeightOneSpectrum (𝓞 L)) :
      fractionalIdealNormPrimeBelow K L W =
        _root_.finitePlaceBelow (K := K) W := by
    ext
    rfl
  constructor
  · intro h W hW
    apply h W
    rw [hbelow]
    exact (RayClass.mem_idealNormLiftedModulus_support_iff
      (K := K) (L := L) (rayClassModulusToOriginal K m) W).mp hW
  · intro h W hW
    apply h W
    rw [RayClass.mem_idealNormLiftedModulus_support_iff, ← hbelow]
    exact hW

private theorem fractionalIdealNorm_prime
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (W : HeightOneSpectrum (𝓞 L)) :
    fractionalIdealNorm K L (finitePrimeFractionalIdeal W) =
      finitePrimeFractionalIdeal (fractionalIdealNormPrimeBelow K L W) ^
        (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) := by
  apply NumberFieldFractionalIdealGroup.ext_count
  intro v
  rw [fractionalIdealNorm_count]
  have hcount : NumberFieldFractionalIdealGroup.countVector
      (finitePrimeFractionalIdeal W) = Finsupp.single W 1 := by
    ext V
    rw [NumberFieldFractionalIdealGroup.countVector_apply]
    change FractionalIdeal.count L V
      (W.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = _
    classical
    simp only [FractionalIdeal.count_maximal, Finsupp.single_apply]
  rw [hcount]
  change (Finsupp.single W (1 : ℤ)).sum
      (fun U n => if fractionalIdealNormPrimeBelow K L U = v then
        (U.asIdeal.inertiaDeg (𝓞 K) : ℤ) * n else 0) =
      FractionalIdeal.count K v
        ((finitePrimeFractionalIdeal (fractionalIdealNormPrimeBelow K L W) ^
          (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) :
          NumberFieldFractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  rw [Finsupp.sum_single_index]
  · rw [Units.val_zpow_eq_zpow_val, FractionalIdeal.count_zpow]
    change (if fractionalIdealNormPrimeBelow K L W = v then
      (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) * 1 else 0) =
      (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
        FractionalIdeal.count K v
          ((fractionalIdealNormPrimeBelow K L W).asIdeal :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    classical
    rw [FractionalIdeal.count_maximal]
    split_ifs with h
    · simp only [mul_one]
    · simp only [mul_zero]
  · split_ifs <;> simp only [mul_zero]

/-- Every ideal norm prime to a modulus is killed by the Frobenius-normalized
Artin map. This is the forward half of the ideal-theoretic norm-kernel
formula, with no idèle norm substituted for an ideal norm. -/
theorem idealNormImage_le_finiteAbelianReciprocityArtinKer
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L) :
    rayClassIdealNormImage K L D.modulus ≤ D.artin.ker := by
  let mL := RayClass.idealNormLiftedModulus (K := K) (L := L)
    (rayClassModulusToOriginal K D.modulus)
  have hdomain := publicIdealNormDomain_eq_source K L D.modulus
  let ι : RayClass.primeToModulusIdeals mL →*
      rayClassPrimeToIdealNormDomain K L D.modulus := by
    let h : RayClass.primeToModulusIdeals mL ≤
        rayClassPrimeToIdealNormDomain K L D.modulus := by
      rw [hdomain]
    exact Subgroup.inclusion h
  have hι : Function.Surjective ι := by
    intro I
    refine ⟨⟨I, ?_⟩, ?_⟩
    · rw [← hdomain]
      exact I.property
    · exact Subtype.ext rfl
  have hzero : D.artin.comp (rayClassIdealNorm K L D.modulus |>.comp ι) =
      1 := by
    apply RayClass.primeToModulusIdeals_hom_ext mL
    intro W hW
    let v := fractionalIdealNormPrimeBelow K L W
    have hv : v ∉ D.modulus.finitePart.support := by
      intro hv
      have hbelow : v = _root_.finitePlaceBelow (K := K) W := by
        ext
        rfl
      apply hW
      rw [RayClass.mem_idealNormLiftedModulus_support_iff, ← hbelow]
      exact hv
    have hw : W.asIdeal.LiesOver v.asIdeal := by
      change W.asIdeal.LiesOver (W.asIdeal.under (𝓞 K))
      infer_instance
    have hunram : Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal :=
      (D.unramifiedOutsideModulus.1 v hv) W.asIdeal inferInstance hw
    have horder := GlobalClassFieldComparison.orderOf_arithmeticFrobeniusAt_eq_inertiaDegree
      v W hw hunram
    change D.artin (rayClassIdealNorm K L D.modulus
      (ι (RayClass.primeToModulusIdeal mL W hW))) = 1
    have hprime : (ι (RayClass.primeToModulusIdeal mL W hW) :
        NumberFieldFractionalIdealGroup L) = finitePrimeFractionalIdeal W := rfl
    change D.artin (QuotientGroup.mk'
      (rayPrincipalIdealSubgroupInPrimeTo D.modulus)
      (rayClassPrimeToIdealNorm K L D.modulus
        (ι (RayClass.primeToModulusIdeal mL W hW)))) = 1
    have hnorm :
        (rayClassPrimeToIdealNorm K L D.modulus
          (ι (RayClass.primeToModulusIdeal mL W hW)) :
          NumberFieldFractionalIdealGroup K) =
        finitePrimeFractionalIdeal v ^
          (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) := by
      change fractionalIdealNorm K L
        (ι (RayClass.primeToModulusIdeal mL W hW) :
          NumberFieldFractionalIdealGroup L) = _
      rw [hprime]
      exact fractionalIdealNorm_prime K L W
    have hclass : QuotientGroup.mk'
        (rayPrincipalIdealSubgroupInPrimeTo D.modulus)
        (rayClassPrimeToIdealNorm K L D.modulus
          (ι (RayClass.primeToModulusIdeal mL W hW))) =
        rayClassOfFinitePrime D.modulus v hv ^
          (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) := by
      let p : rayClassPrimeToIdeals D.modulus :=
        ⟨finitePrimeFractionalIdeal v, by
          intro w hw
          exact FractionalIdeal.count_maximal_coprime K w
            (fun h => hv (h ▸ hw))⟩
      have hp : QuotientGroup.mk'
          (rayPrincipalIdealSubgroupInPrimeTo D.modulus) p =
          rayClassOfFinitePrime D.modulus v hv := rfl
      calc
        _ = QuotientGroup.mk'
              (rayPrincipalIdealSubgroupInPrimeTo D.modulus)
              (p ^ (W.asIdeal.inertiaDeg (𝓞 K) : ℤ)) := by
            congr 1
            apply Subtype.ext
            exact hnorm
        _ = (QuotientGroup.mk'
              (rayPrincipalIdealSubgroupInPrimeTo D.modulus) p) ^
              (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) :=
            map_zpow
              (QuotientGroup.mk'
                (rayPrincipalIdealSubgroupInPrimeTo D.modulus))
              p (W.asIdeal.inertiaDeg (𝓞 K) : ℤ)
        _ = _ := by rw [hp]
    rw [hclass, map_zpow, D.artin_frobenius v hv W hw]
    rw [← horder]
    simp only [zpow_natCast, pow_orderOf_eq_one]
  intro x hx
  obtain ⟨I, rfl⟩ := hx
  obtain ⟨J, hJ⟩ := hι I
  rw [← hJ]
  change D.artin ((rayClassIdealNorm K L D.modulus |>.comp ι) J) = 1
  exact DFunLike.congr_fun hzero J

end ClassFieldTheory.GlobalClassFieldComparison

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassIdealNormImageLeArtinKer
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Ideal norms are killed by the ray-class Artin map

This is the forward direction of the ideal-theoretic norm-kernel formula.
The subgroup is formed from actual fractional-ideal norms, not from idèle
norms. Equality requires the separate reverse approximation theorem.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

/-- For finite abelian reciprocity data, the image of genuine ideal norms
in the ray class group lies in the normalized Artin kernel. -/
theorem rayClassIdealNormImage_le_artinKer
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (D : FiniteAbelianReciprocityData K L) :
    rayClassIdealNormImage K L D.modulus ≤ D.artin.ker :=
  GlobalClassFieldComparison.idealNormImage_le_finiteAbelianReciprocityArtinKer K L D

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Algebraic.All
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Algebraic reciprocity for a closed finite-index class field

This facade exports the underlying multiplicative equivalence of the already
compiled topological reciprocity provider and its evaluation formula.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.All
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Reciprocity for a closed finite-index class field

This facade exports the degree formula and the topological and algebraic
reciprocity equivalences after their command-sized leaves have elaborated.
Keeping the expensive equivalence constructions in separate compiled leaves
prevents downstream ray-class-field consumers from rebuilding the entire
reciprocity layer as one declaration block.
-/

end
