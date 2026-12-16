-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0058
public import DZ436.P0123
public import DZ436.P0104
public import DZ436.P0079
public import DZ436.P0069
public import DZ436.P0055
public import DZ436.P0017
public import DZ436.P0021
public import DZ436.P0114
public import DZ436.P0072
public import DZ436.P0052
public import DZ436.P0103
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Frobenius

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardCompositum
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The finite standard/changed compositum in the completed p-adic level

The completed level contains two finite abelian extensions of `ℚ_[p]`:

* the image of the ordinary standard multiplicative Lubin--Tate level;
* the fixed field of the inverse-unit completed Frobenius lift, identified
  with the changed-uniformizer level.

Their compositum is therefore a genuine finite abelian extension.  The
inverse of the Frobenius lift preserves this compositum, fixes the changed
factor, and acts on the standard factor by the direct unit parameter.  This
is the finite automorphism which the changed-uniformizer norm calculation
will identify with the actual local Artin symbol.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

/-- The copy of the ordinary standard multiplicative level inside the
completed level. -/
def padicCompletedStandardLevelField
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IntermediateField ℚ_[p] (padicCompletedLevelField p n) :=
  (padicStandardLevelEmbedding p n).fieldRange

/-- The ordinary standard level is equivalent to its image in the completed
level. -/
noncomputable def padicStandardLevelEquivCompletedStandardLevelField
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ≃ₐ[ℚ_[p]]
        padicCompletedStandardLevelField p n :=
  AlgEquiv.ofInjectiveField (padicStandardLevelEmbedding p n)

noncomputable instance
    padicCompletedStandardLevelField_finiteDimensional
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    FiniteDimensional ℚ_[p]
      (padicCompletedStandardLevelField p n) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let : FiniteDimensional ℚ_[p]
      (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let e := padicStandardLevelEquivCompletedStandardLevelField p n
  exact e.toLinearEquiv.finiteDimensional

noncomputable instance
    padicCompletedStandardLevelField_isAbelianGalois
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsAbelianGalois ℚ_[p]
      (padicCompletedStandardLevelField p n) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let : IsAbelianGalois ℚ_[p] (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_isAbelianGalois (padicLocalField p)
      (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n
  exact IsAbelianGalois.of_algHom
    (padicStandardLevelEquivCompletedStandardLevelField p n).symm.toAlgHom

noncomputable instance
    padicCompletedChangedUniformizerFixedField_finiteDimensional
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    FiniteDimensional ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let : FiniteDimensional ℚ_[p]
      (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let e := padicChangedUniformizerLevelEquivCompletedFixedField p u n
  exact e.toLinearEquiv.finiteDimensional

noncomputable instance
    padicCompletedChangedUniformizerFixedField_isAbelianGalois
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsAbelianGalois ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) :=
  IsAbelianGalois.of_algHom
    (padicChangedUniformizerLevelEquivCompletedFixedField p u n).symm.toAlgHom

/-- The finite compositum of the standard level and the actual
changed-uniformizer fixed field inside the completed level. -/
def padicCompletedStandardChangedCompositum
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IntermediateField ℚ_[p] (padicCompletedLevelField p n) :=
  padicCompletedStandardLevelField p n ⊔
    padicCompletedChangedUniformizerFixedField p u n

noncomputable instance
    padicCompletedStandardChangedCompositum_finiteDimensional
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    FiniteDimensional ℚ_[p]
      (padicCompletedStandardChangedCompositum p u n) :=
  IntermediateField.finiteDimensional_sup
    (padicCompletedStandardLevelField p n)
    (padicCompletedChangedUniformizerFixedField p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_isAbelianGalois
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsAbelianGalois ℚ_[p]
      (padicCompletedStandardChangedCompositum p u n) :=
  AlgebraicNumberTheory.isAbelianGalois_sup ℚ_[p]
    (padicCompletedStandardLevelField p n)
    (padicCompletedChangedUniformizerFixedField p u n)

noncomputable instance
    padicCompletedStandardChangedCompositum_changedFieldAlgebra
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Algebra (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n) :=
  (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra

instance padicCompletedStandardChangedCompositum_changedFieldScalarTower
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsScalarTower ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The standard/changed compositum is also abelian Galois over its
changed-uniformizer factor.  Relative automorphisms embed faithfully into
the already commutative Galois group over `ℚ_p`. -/
noncomputable instance
    padicCompletedStandardChangedCompositum_relative_isAbelianGalois
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsAbelianGalois
      (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n) :=
  IsAbelianGalois.tower_top ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)
    (padicCompletedStandardChangedCompositum p u n)

/-- The standard finite level embedded into the finite standard/changed
compositum. -/
noncomputable def padicStandardLevelToCompletedChangedCompositum
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      →ₐ[ℚ_[p]]
        padicCompletedStandardChangedCompositum p u n :=
  (padicStandardLevelEmbedding p n).codRestrict
    (padicCompletedStandardChangedCompositum p u n).toSubalgebra
    (fun x =>
      (show padicCompletedStandardLevelField p n ≤
          padicCompletedStandardChangedCompositum p u n from le_sup_left)
      (show padicStandardLevelEmbedding p n x ∈
          padicCompletedStandardLevelField p n from
        ⟨x, rfl⟩))

/-- The changed fixed field included into the finite standard/changed
compositum. -/
noncomputable def
    padicCompletedChangedFixedFieldToStandardChangedCompositum
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedChangedUniformizerFixedField p u n
      →ₐ[ℚ_[p]]
        padicCompletedStandardChangedCompositum p u n :=
  IntermediateField.inclusion le_sup_right

/-- The inverse-unit Frobenius inverse carries the standard completed copy
to itself. -/
theorem
    padicCompletedChangedUniformizerFrobenius_symm_map_standard_le
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicCompletedStandardLevelField p n).map
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv
          p u n).symm.toAlgHom ≤
      padicCompletedStandardLevelField p n := by
  rw [IntermediateField.map_le_iff_le_comap]
  intro x hx
  change
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm x ∈
      padicCompletedStandardLevelField p n
  change x ∈ (padicStandardLevelEmbedding p n).fieldRange at hx
  change
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm x ∈
      (padicStandardLevelEmbedding p n).fieldRange
  rw [AlgHom.mem_fieldRange] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  refine
    ⟨standardLubinTateUnitParameterAlgEquiv
        (padicLocalField p)
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
        (standardLubinTateUnitParameterClass
          (padicLocalField p) n u) y, ?_⟩
  exact
    (padicCompletedInverseUnitFrobeniusLiftEquiv_standardLevelEmbedding
      p n u y).symm

/-- Every element of the changed fixed field is fixed by the inverse of its
defining Frobenius lift. -/
theorem
    padicCompletedChangedUniformizerFrobenius_symm_fixed
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : padicCompletedChangedUniformizerFixedField p u n) :
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm
      (x : padicCompletedLevelField p n) =
        x := by
  have hxFixed :
      padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n
          (x : padicCompletedLevelField p n) =
        x := by
    have hxmem := x.property
    change
      (x : padicCompletedLevelField p n) ∈
        IntermediateField.fixedField
          (padicCompletedChangedUniformizerFrobeniusSubgroup p u n)
      at hxmem
    rw [IntermediateField.mem_fixedField_iff] at hxmem
    exact hxmem
      (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n)
      (Subgroup.mem_zpowers
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n))
  calc
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm
        (x : padicCompletedLevelField p n) =
      (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n x) := by
          rw [hxFixed]
    _ = x :=
      (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm_apply_apply x

/-- The inverse defining Frobenius carries the changed fixed field to
itself. -/
theorem
    padicCompletedChangedUniformizerFrobenius_symm_map_fixedField_le
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicCompletedChangedUniformizerFixedField p u n).map
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv
          p u n).symm.toAlgHom ≤
      padicCompletedChangedUniformizerFixedField p u n := by
  rw [IntermediateField.map_le_iff_le_comap]
  intro x hx
  change
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm x ∈
      padicCompletedChangedUniformizerFixedField p u n
  have hfixed :=
    padicCompletedChangedUniformizerFrobenius_symm_fixed p u n
      ⟨x, hx⟩
  rw [hfixed]
  exact hx

/-- The inverse defining Frobenius preserves the finite standard/changed
compositum. -/
theorem
    padicCompletedChangedUniformizerFrobenius_symm_map_compositum_le
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicCompletedStandardChangedCompositum p u n).map
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv
          p u n).symm.toAlgHom ≤
      padicCompletedStandardChangedCompositum p u n := by
  rw [padicCompletedStandardChangedCompositum,
    IntermediateField.map_sup]
  exact sup_le_sup
    (padicCompletedChangedUniformizerFrobenius_symm_map_standard_le
      p u n)
    (padicCompletedChangedUniformizerFrobenius_symm_map_fixedField_le
      p u n)

/-- The inverse defining Frobenius restricted to the genuine finite
standard/changed compositum. -/
noncomputable def padicCompletedChangedUniformizerArtinCandidateAlgHom
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedStandardChangedCompositum p u n
      →ₐ[ℚ_[p]]
        padicCompletedStandardChangedCompositum p u n :=
  (((padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n).symm.toAlgHom).comp
        (padicCompletedStandardChangedCompositum p u n).val).codRestrict
    (padicCompletedStandardChangedCompositum p u n).toSubalgebra
    (fun x => by
      apply
        padicCompletedChangedUniformizerFrobenius_symm_map_compositum_le
          p u n
      rw [IntermediateField.mem_map]
      exact ⟨x, x.property, rfl⟩)

/-- The finite Artin candidate is an automorphism. -/
noncomputable def padicCompletedChangedUniformizerArtinCandidate
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedStandardChangedCompositum p u n
      ≃ₐ[ℚ_[p]]
        padicCompletedStandardChangedCompositum p u n := by
  let f :=
    padicCompletedChangedUniformizerArtinCandidateAlgHom p u n
  apply AlgEquiv.ofBijective f
  refine ⟨f.injective, ?_⟩
  exact
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) rfl).mp f.injective

/-- On the standard factor, the finite Artin candidate is the direct
unit-parameter automorphism. -/
@[simp]
theorem
    padicCompletedChangedUniformizerArtinCandidate_standardLevel
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x :
      standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) :
    padicCompletedChangedUniformizerArtinCandidate p u n
        (padicStandardLevelToCompletedChangedCompositum p u n x) =
      padicStandardLevelToCompletedChangedCompositum p u n
        (standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) x) := by
  apply Subtype.ext
  exact
    padicCompletedInverseUnitFrobeniusLiftEquiv_standardLevelEmbedding
      p n u x

/-- On the changed factor, the finite Artin candidate is the identity. -/
@[simp]
theorem
    padicCompletedChangedUniformizerArtinCandidate_fixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : padicCompletedChangedUniformizerFixedField p u n) :
    padicCompletedChangedUniformizerArtinCandidate p u n
        (padicCompletedChangedFixedFieldToStandardChangedCompositum
          p u n x) =
      padicCompletedChangedFixedFieldToStandardChangedCompositum
        p u n x := by
  apply Subtype.ext
  exact
    padicCompletedChangedUniformizerFrobenius_symm_fixed p u n x

/-- The finite Artin candidate as an automorphism over the changed fixed
field that it fixes pointwise. -/
noncomputable def
    padicCompletedChangedUniformizerRelativeArtinCandidate
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedStandardChangedCompositum p u n
      ≃ₐ[padicCompletedChangedUniformizerFixedField p u n]
        padicCompletedStandardChangedCompositum p u n where
  __ := (padicCompletedChangedUniformizerArtinCandidate p u n).toRingEquiv
  commutes' x :=
    padicCompletedChangedUniformizerArtinCandidate_fixedField
      p u n x

/-- Forgetting the changed-field scalar structure recovers the original
finite candidate. -/
@[simp]
theorem padicCompletedChangedUniformizerRelativeArtinCandidate_apply
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : padicCompletedStandardChangedCompositum p u n) :
    padicCompletedChangedUniformizerRelativeArtinCandidate p u n x =
      padicCompletedChangedUniformizerArtinCandidate p u n x :=
  rfl

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardFixedField
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Fixed field of the finite changed-uniformizer Artin candidate

Inside the finite standard/changed compositum, the cyclic subgroup generated
by the inverse completed Frobenius has fixed field exactly the changed
Lubin--Tate factor.  Thus the automorphisms over the changed factor are
precisely the powers of the finite Artin candidate.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

/-- The changed fixed field, now regarded as an intermediate field of the
finite standard/changed compositum. -/
def padicCompletedChangedFieldInStandardChangedCompositum
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IntermediateField ℚ_[p]
      (padicCompletedStandardChangedCompositum p u n) :=
  (padicCompletedChangedUniformizerFixedField p u n).restrict
    (show
      padicCompletedChangedUniformizerFixedField p u n ≤
        padicCompletedStandardChangedCompositum p u n from
      le_sup_right)

/-- The fixed field of the cyclic finite Artin candidate is the actual
changed-uniformizer factor. -/
theorem
    padicCompletedChangedUniformizerArtinCandidate_fixedField_eq_changed
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IntermediateField.fixedField
        (Subgroup.zpowers
          (padicCompletedChangedUniformizerArtinCandidate p u n)) =
      padicCompletedChangedFieldInStandardChangedCompositum p u n := by
  let E := padicCompletedLevelField p n
  let T := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let δ :=
    padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n
  let τ :=
    padicCompletedChangedUniformizerArtinCandidate p u n
  apply le_antisymm
  · intro x hx
    have hτ :
        τ x = x := by
      exact
        (IntermediateField.mem_fixedField_iff
          (H := Subgroup.zpowers τ) x).1 hx τ
          (Subgroup.mem_zpowers τ)
    have hτAmbient :
        δ.symm (x : E) = (x : E) := by
      have hcoe := congrArg (fun z : M => (z : E)) hτ
      change δ.symm (x : E) = (x : E) at hcoe
      exact hcoe
    have hδAmbient :
        δ (x : E) = (x : E) := by
      have h := congrArg δ hτAmbient
      simpa only [δ, AlgEquiv.apply_symm_apply] using h.symm
    rw [padicCompletedChangedFieldInStandardChangedCompositum,
      IntermediateField.mem_restrict]
    change
      (x : E) ∈ IntermediateField.fixedField
        (padicCompletedChangedUniformizerFrobeniusSubgroup p u n)
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    have hfixed :
        (x : E) ∈ MulAction.fixedBy E δ := by
      rw [MulAction.mem_fixedBy]
      exact hδAmbient
    exact MulAction.mem_fixedBy_zpow hfixed j
  · intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    have hxT : (x : E) ∈ T := by
      simpa only [padicCompletedChangedFieldInStandardChangedCompositum,
        IntermediateField.mem_restrict] using hx
    let y : T := ⟨(x : E), hxT⟩
    have hτ :
        τ x = x := by
      have hy :=
        padicCompletedChangedUniformizerArtinCandidate_fixedField
          p u n y
      apply Subtype.ext
      exact congrArg
        (fun z : M => (z : E)) hy
    have hfixed :
        x ∈ MulAction.fixedBy M τ := by
      rw [MulAction.mem_fixedBy]
      exact hτ
    exact MulAction.mem_fixedBy_zpow hfixed j

/-- The relative Galois group of the finite standard/changed compositum over
the changed factor is cyclic and generated by the finite Artin candidate. -/
theorem
    padicCompletedChangedUniformizerArtinCandidate_zpowers_eq_fixingSubgroup
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Subgroup.zpowers
        (padicCompletedChangedUniformizerArtinCandidate p u n) =
      (padicCompletedChangedFieldInStandardChangedCompositum
        p u n).fixingSubgroup := by
  let τ :=
    padicCompletedChangedUniformizerArtinCandidate p u n
  calc
    Subgroup.zpowers τ =
        (IntermediateField.fixedField
          (Subgroup.zpowers τ)).fixingSubgroup :=
      (IntermediateField.fixingSubgroup_fixedField
        (Subgroup.zpowers τ)).symm
    _ =
        (padicCompletedChangedFieldInStandardChangedCompositum
          p u n).fixingSubgroup := by
      rw [
        padicCompletedChangedUniformizerArtinCandidate_fixedField_eq_changed]

/-- Over the changed field itself, the relative finite Artin candidate
generates the full relative Galois group. -/
theorem
    padicCompletedChangedUniformizerRelativeArtinCandidate_zpowers_eq_top
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Subgroup.zpowers
        (padicCompletedChangedUniformizerRelativeArtinCandidate p u n) =
      ⊤ := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let Dinside :=
    padicCompletedChangedFieldInStandardChangedCompositum p u n
  let τ :=
    padicCompletedChangedUniformizerRelativeArtinCandidate p u n
  let σ :=
    padicCompletedChangedUniformizerArtinCandidate p u n
  let forget : Gal(M / D) →* Gal(M / ℚ_[p]) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  apply top_unique
  intro g _
  have hfix : forget g ∈ Dinside.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    have hzD :
        (((z : M) : padicCompletedLevelField p n)) ∈ D := by
      simpa only [Dinside,
        padicCompletedChangedFieldInStandardChangedCompositum,
        IntermediateField.mem_restrict] using hz
    let x : D :=
      ⟨((z : M) :
          padicCompletedLevelField p n), hzD⟩
    have hx : algebraMap D M x = z := by
      apply Subtype.ext
      rfl
    change g z = z
    rw [← hx]
    exact g.commutes x
  have hpower : forget g ∈ Subgroup.zpowers σ := by
    rw [
      padicCompletedChangedUniformizerArtinCandidate_zpowers_eq_fixingSubgroup]
    exact hfix
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hpower
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨j, ?_⟩
  apply AlgEquiv.restrictScalars_injective ℚ_[p]
  change forget (τ ^ j) = forget g
  rw [map_zpow]
  change σ ^ j = forget g
  exact hj

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardUnramified
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# The completed standard/changed compositum is unramified over the changed field

The genuine changed-uniformizer theta point is a uniformizer of the ambient
completed Lubin--Tate level.  Uniqueness of finite separable extensions of
the p-adic valuation transports this fact to both the changed fixed field and
the finite standard/changed compositum.  Since the same element is a
uniformizer on both sides, their relative ramification index is one.
-/

noncomputable section

namespace LubinTate

open scoped ValuativeRel

open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

/-- The changed prime element is a uniformizer both in the changed fixed
field and in the finite standard/changed compositum, when both finite fields
carry their canonical p-adic spectral valuations. -/
theorem
    padicCompletedChangedUniformizerPrimeElement_isUniformizer_in_changedField_and_compositum
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    let M := padicCompletedStandardChangedCompositum p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    let : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    (localCompleteDVF D).valuation.IsUniformizer
        (padicCompletedChangedUniformizerPrimeElement p u n : D) ∧
      (localCompleteDVF M).valuation.IsUniformizer
        (algebraMap D M
          (padicCompletedChangedUniformizerPrimeElement p u n)) := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let A := padicCompletedUnramifiedField p
  let E := padicCompletedLevelField p n
  let padicBase := (padicLocalField p).toCompleteDVF
  let canonicalBase := localCompleteDVF ℚ_[p]
  let coefficient := padicCompletedUnramifiedCompleteDVF p
  let ambient := padicCompletedLevelCompleteDVF p n
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation D) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] D
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] M
  let :
      canonicalBase.valuation.HasExtension
        (localCompleteDVF D).valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] D
  let :
      canonicalBase.valuation.HasExtension
        (localCompleteDVF M).valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] M
  let : padicBase.valuation.HasExtension coefficient.valuation :=
    padicCompletedUnramifiedValuation_hasExtension p
  let : coefficient.valuation.HasExtension ambient.valuation :=
    padicCompletedLevelCompleteDVF_hasExtension p n
  let : padicBase.valuation.HasExtension ambient.valuation :=
    ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
      padicBase.valuation coefficient.valuation
      ambient.valuation
  let : canonicalBase.valuation.HasExtension ambient.valuation :=
    localCompleteDVFValuation_hasExtension_of_padicLocalField
      p ambient.valuation
  let inclusionD : D →+* E := D.val.toRingHom
  have inclusionD_comp :
      inclusionD.comp (algebraMap ℚ_[p] D) =
        algebraMap ℚ_[p] E := by
    ext x
    exact D.val.commutes x
  let :
      canonicalBase.valuation.HasExtension
        (ambient.valuation.comap inclusionD) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusionD inclusionD_comp
  let inclusionM : M →+* E := M.val.toRingHom
  have inclusionM_comp :
      inclusionM.comp (algebraMap ℚ_[p] M) =
        algebraMap ℚ_[p] E := by
    ext x
    exact M.val.commutes x
  let :
      canonicalBase.valuation.HasExtension
        (ambient.valuation.comap inclusionM) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusionM inclusionM_comp
  have hthetaAmbient :
      ambient.valuation.IsUniformizer
        (((padicChangedUniformizerThetaValue p u n :
          ambient.valuationSubring) : E)) :=
    padicChangedUniformizerThetaValue_isUniformizer p u n
  have hthetaD :
      (localCompleteDVF D).valuation.IsUniformizer
        (padicCompletedChangedUniformizerPrimeElement p u n : D) := by
    apply
      isUniformizer_of_ambient_image_isUniformizer
        canonicalBase (localCompleteDVF D) ambient inclusionD
    change
      ambient.valuation.IsUniformizer
        (((padicChangedUniformizerThetaValue p u n :
          ambient.valuationSubring) : E))
    exact hthetaAmbient
  have hthetaM :
      (localCompleteDVF M).valuation.IsUniformizer
        (algebraMap D M
          (padicCompletedChangedUniformizerPrimeElement p u n)) := by
    apply
      isUniformizer_of_ambient_image_isUniformizer
        canonicalBase (localCompleteDVF M) ambient inclusionM
    change
      ambient.valuation.IsUniformizer
        (((padicChangedUniformizerThetaValue p u n :
          ambient.valuationSubring) : E))
    exact hthetaAmbient
  exact ⟨hthetaD, hthetaM⟩

/-- The finite standard/changed compositum has relative ramification index
one over the changed fixed field. -/
theorem
    padicCompletedStandardChangedCompositum_ramificationIndex_eq_one
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    let M := padicCompletedStandardChangedCompositum p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    let : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    let :
        Valuation.HasExtension (ValuativeRel.valuation D)
          (ValuativeRel.valuation M) :=
      finiteExtensionSpectralValuation_hasExtension_of_tower ℚ_[p] D M
    let :
        (localCompleteDVF D).valuation.HasExtension
          (localCompleteDVF M).valuation :=
      localCompleteDVFValuation_hasExtension D M
    ramificationIndex (localCompleteDVF D).toDVF
      (localCompleteDVF M).toDVF = 1 := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation D)
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension_of_tower ℚ_[p] D M
  let :
      (localCompleteDVF D).valuation.HasExtension
        (localCompleteDVF M).valuation :=
    localCompleteDVFValuation_hasExtension D M
  let base := localCompleteDVF D
  let target := localCompleteDVF M
  obtain ⟨hthetaD, hthetaM⟩ :=
    padicCompletedChangedUniformizerPrimeElement_isUniformizer_in_changedField_and_compositum
      p u n
  let thetaInteger : base.valuationSubring :=
    ⟨padicCompletedChangedUniformizerPrimeElement p u n,
      hthetaD.val_lt_one.le⟩
  have hthetaMap :
      target.valuation.IsUniformizer
        (((integerMap base.toDVF target.toDVF thetaInteger :
          target.valuationSubring) : M)) := by
    rw [integerMap_apply]
    exact hthetaM
  exact
    LocalFieldTheory.DiscreteValuationField.ValuedExtension.ramificationIndex_eq_one_of_integerMap_uniformizer
      base target thetaInteger
      (by simpa only [thetaInteger] using hthetaD)
      hthetaMap

/-- With the canonical p-adic spectral valuations, the finite
standard/changed compositum is an unramified valued extension of the changed
fixed field. -/
theorem
    padicCompletedStandardChangedCompositum_isUnramifiedValuedExtension
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    let M := padicCompletedStandardChangedCompositum p u n
    let : FiniteDimensional D M :=
      FiniteDimensional.right ℚ_[p] D M
    let : Algebra.IsSeparable D M :=
      Algebra.isSeparable_tower_top_of_isSeparable
        (F := ℚ_[p]) (L := D) (E := M)
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    let : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    let :
        Valuation.HasExtension (ValuativeRel.valuation D)
          (ValuativeRel.valuation M) :=
      finiteExtensionSpectralValuation_hasExtension_of_tower ℚ_[p] D M
    let :
        (localCompleteDVF D).valuation.HasExtension
          (localCompleteDVF M).valuation :=
      localCompleteDVFValuation_hasExtension D M
    let :
        IsScalarTower (localCompleteDVF D).valuationSubring
          (localCompleteDVF M).valuationSubring M :=
      IsScalarTower.of_algebraMap_eq' rfl
    let :
        Module.Finite (ValuativeRel.valuation D).integer
          (ValuativeRel.valuation M).integer := by
      change
        Module.Finite (localCompleteDVF D).valuationSubring
          (localCompleteDVF M).valuationSubring
      exact
        ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
          (localCompleteDVF D) (localCompleteDVF M)
    LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      D M := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let : FiniteDimensional D M :=
    FiniteDimensional.right ℚ_[p] D M
  let : Algebra.IsSeparable D M :=
    Algebra.isSeparable_tower_top_of_isSeparable
      (F := ℚ_[p]) (L := D) (E := M)
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation D)
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension_of_tower ℚ_[p] D M
  let :
      (localCompleteDVF D).valuation.HasExtension
        (localCompleteDVF M).valuation :=
    localCompleteDVFValuation_hasExtension D M
  let :
      IsScalarTower (localCompleteDVF D).valuationSubring
        (localCompleteDVF M).valuationSubring M :=
    IsScalarTower.of_algebraMap_eq' rfl
  let :
      Module.Finite (ValuativeRel.valuation D).integer
        (ValuativeRel.valuation M).integer := by
    change
      Module.Finite (localCompleteDVF D).valuationSubring
        (localCompleteDVF M).valuationSubring
    exact
      ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
        (localCompleteDVF D) (localCompleteDVF M)
  let base := localCompleteDVF D
  let target := localCompleteDVF M
  let :
      Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      base target
  have hramification :
      ramificationIndex base.toDVF target.toDVF = 1 :=
    padicCompletedStandardChangedCompositum_ramificationIndex_eq_one
      p u n
  exact {
    maximalIdeal_ramificationIdx_eq_one := by
      change target.maximalIdeal.ramificationIdx base.valuationSubring = 1
      have hbaseMaximal_ne :
          (base.maximalIdeal : Ideal base.valuationSubring) ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField
          (IsLocalRing.maximalIdeal.isMaximal base.valuationSubring)
          (IsDiscreteValuationRing.not_isField base.valuationSubring)
      rw [← Ideal.ramificationIdx'_eq_ramificationIdx
        base.maximalIdeal target.maximalIdeal hbaseMaximal_ne]
      exact hramification
  }

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardResidue
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Residue embedding for the completed standard/changed compositum

The finite standard/changed compositum is realized inside the completed
Lubin--Tate level.  Uniqueness of the finite extension of the p-adic
valuation therefore gives a canonical injection from its residue field into
the residue field of the ambient completed level.

This injection is the faithful comparison map used to identify the finite
relative Artin candidate with inverse arithmetic Frobenius.
-/

noncomputable section

namespace LubinTate

open scoped ValuativeRel

open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

/-- The actual finite changed-uniformizer Lubin--Tate level is totally
ramified, hence its residue field is still `𝔽_p`. -/
theorem padicChangedUniformizerLevelResidueField_card
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let hπ :=
      standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u
    Nat.card
        (standardLubinTateLevelCompleteDVF hπ n).residueField =
      p := by
  let F := padicLocalField p
  have h₀ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      h₀ u
  let base := F.toCompleteDVF
  let target := standardLubinTateLevelCompleteDVF hπ n
  let d := degree base.toDVF target.toDVF
  let f := residueDegree base.toDVF target.toDVF
  have hbaseCard : Nat.card base.residueField = p := by
    change Nat.card (padicCompleteDVF p).residueField = p
    exact padicCompleteDVF_residueField_card p
  have hd : 0 < d := by
    rw [show d =
        Module.finrank ℚ_[p]
          (standardLubinTateLevelField hπ n) by
      rfl,
      standardLubinTateLevelField_finrank hπ n,
      hbaseCard]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      (Nat.pow_pos (Fact.out : p.Prime).pos)
  have hf : f = 1 := by
    have hfund :=
      standardLubinTateLevelCompleteDVF_fundamentalIdentity hπ n
    rw [standardLubinTateLevel_ramificationIndex_eq_degree hπ n]
      at hfund
    apply Nat.eq_of_mul_eq_mul_left hd
    simpa only [mul_one, d, f] using hfund.symm
  let : FiniteDimensional base.residueField target.residueField :=
    residueField_finiteDimensional_of_moduleFinite base target
  have hfinrank :
      f = Module.finrank base.residueField target.residueField := by
    exact residueDegree_eq_finrank_quotient base target
  calc
    Nat.card target.residueField =
        Nat.card base.residueField ^
          Module.finrank base.residueField target.residueField :=
      Module.natCard_eq_pow_finrank
    _ = Nat.card base.residueField ^ f := by
      rw [← hfinrank]
    _ = p := by rw [hf, pow_one, hbaseCard]

/-- The completed changed-uniformizer fixed field has residue field
cardinality `p`.  The proof transports the residue field in both directions
along the genuine equivalence with the finite changed Lubin--Tate level and
uses uniqueness of finite extensions of the p-adic valuation. -/
theorem padicCompletedChangedUniformizerFixedField_residueField_card
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    letI : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    Nat.card (localCompleteDVF D).residueField = p := by
  let F := padicLocalField p
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let L := standardLubinTateLevelField hπ n
  let D := padicCompletedChangedUniformizerFixedField p u n
  let padicBase := F.toCompleteDVF
  let targetL := standardLubinTateLevelCompleteDVF hπ n
  let e : L ≃ₐ[ℚ_[p]] D :=
    padicChangedUniformizerLevelEquivCompletedFixedField p u n
  let : FiniteDimensional ℚ_[p] L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois ℚ_[p] L :=
    standardLubinTateLevelField_isAbelianGalois F hπ n
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let targetD := localCompleteDVF D
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation D) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] D
  let :
      (localCompleteDVF ℚ_[p]).valuation.HasExtension
        targetD.valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] D
  let : padicBase.valuation.HasExtension targetD.valuation :=
    padicLocalFieldValuation_hasExtension_of_localCompleteDVF
      p targetD.valuation
  let inclusionLD : L →+* D := e.toRingHom
  have inclusionLD_comp :
      inclusionLD.comp (algebraMap ℚ_[p] L) =
        algebraMap ℚ_[p] D := by
    apply RingHom.ext
    intro x
    exact e.commutes x
  let :
      padicBase.valuation.HasExtension
        (targetD.valuation.comap inclusionLD) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusionLD inclusionLD_comp
  have hEquivLD :
      targetL.valuation.IsEquiv
        (targetD.valuation.comap inclusionLD) :=
    valuation_isEquiv_of_finite_separable
      padicBase targetL (targetD.valuation.comap inclusionLD)
  let residueLD : targetL.residueField →+* targetD.residueField :=
    residueFieldMapOfIsEquivComap
      targetL.valuation targetD.valuation inclusionLD hEquivLD
  let inclusionDL : D →+* L := e.symm.toRingHom
  have inclusionDL_comp :
      inclusionDL.comp (algebraMap ℚ_[p] D) =
        algebraMap ℚ_[p] L := by
    apply RingHom.ext
    intro x
    exact e.symm.commutes x
  let :
      padicBase.valuation.HasExtension
        (targetL.valuation.comap inclusionDL) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusionDL inclusionDL_comp
  have hEquivDL :
      targetD.valuation.IsEquiv
        (targetL.valuation.comap inclusionDL) :=
    valuation_isEquiv_of_finite_separable
      padicBase targetD (targetL.valuation.comap inclusionDL)
  let residueDL : targetD.residueField →+* targetL.residueField :=
    residueFieldMapOfIsEquivComap
      targetD.valuation targetL.valuation inclusionDL hEquivDL
  let : FiniteDimensional padicBase.residueField targetL.residueField :=
    residueField_finiteDimensional_of_moduleFinite
      padicBase targetL
  let : Finite padicBase.residueField := by
    change Finite (padicCompleteDVF p).residueField
    exact padicCompleteDVF_residueField_finite p
  let : Finite targetL.residueField :=
    Module.finite_of_finite padicBase.residueField
  let : Finite targetD.residueField := by
    change Finite 𝓀[D]
    infer_instance
  have hLD :
      Nat.card targetL.residueField ≤ Nat.card targetD.residueField :=
    Nat.card_le_card_of_injective residueLD residueLD.injective
  have hDL :
      Nat.card targetD.residueField ≤ Nat.card targetL.residueField :=
    Nat.card_le_card_of_injective residueDL residueDL.injective
  calc
    Nat.card targetD.residueField =
        Nat.card targetL.residueField :=
      le_antisymm hDL hLD
    _ = p :=
      padicChangedUniformizerLevelResidueField_card p u n

/-- Relative residue arithmetic Frobenius for the finite
standard/changed compositum is the `p`-power map. -/
theorem
    padicCompletedStandardChangedCompositum_residueArithmeticFrobenius_apply
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    let M := padicCompletedStandardChangedCompositum p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    letI : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    let :
        Valuation.HasExtension (ValuativeRel.valuation D)
          (ValuativeRel.valuation M) :=
      finiteExtensionSpectralValuation_hasExtension_of_tower
        ℚ_[p] D M
    ∀ x : IsLocalRing.ResidueField
        (localCompleteDVF M).valuation.valuationSubring,
      residueExtensionArithmeticFrobeniusOfValuationExtension
          D M x =
        x ^ p := by
  dsimp only
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation D)
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension_of_tower
      ℚ_[p] D M
  have hM :
      IsLocalRing.ResidueField
          (localCompleteDVF M).valuation.valuationSubring =
        𝓀[M] := by
    rw [localCompleteDVF_valuation_eq M]
    rfl
  have hD :
      IsLocalRing.ResidueField
          (localCompleteDVF D).valuation.valuationSubring =
        𝓀[D] := by
    rw [localCompleteDVF_valuation_eq D]
    rfl
  have hcard :=
    padicCompletedChangedUniformizerFixedField_residueField_card p u n
  dsimp only at hcard
  have hcardRaw : Nat.card 𝓀[D] = p := by
    rw [← hD]
    exact hcard
  cases hM
  cases hD
  intro x
  exact
    (residueExtensionArithmeticFrobeniusOfValuationExtension_apply D M
      (show 𝓀[M] from x)).trans
      (congrArg (fun k : ℕ => (show 𝓀[M] from x) ^ k) hcardRaw)

/-- The residue field of the completed changed-uniformizer fixed field embeds
into the residue field of the ambient completed Lubin--Tate level. -/
noncomputable def padicCompletedChangedFieldResidueEmbedding
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    letI : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    IsLocalRing.ResidueField
        (localCompleteDVF D).valuationSubring →+*
      IsLocalRing.ResidueField
        (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let E := padicCompletedLevelField p n
  let padicBase := (padicLocalField p).toCompleteDVF
  let canonicalBase := localCompleteDVF ℚ_[p]
  let coefficient := padicCompletedUnramifiedCompleteDVF p
  let ambient := padicCompletedLevelCompleteDVF p n
  letI : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  letI : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation D) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] D
  let :
      canonicalBase.valuation.HasExtension
        (localCompleteDVF D).valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] D
  let : padicBase.valuation.HasExtension coefficient.valuation :=
    padicCompletedUnramifiedValuation_hasExtension p
  let : coefficient.valuation.HasExtension ambient.valuation :=
    padicCompletedLevelCompleteDVF_hasExtension p n
  let : padicBase.valuation.HasExtension ambient.valuation :=
    ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
      padicBase.valuation coefficient.valuation
      ambient.valuation
  let :
      canonicalBase.valuation.HasExtension ambient.valuation :=
    localCompleteDVFValuation_hasExtension_of_padicLocalField
      p ambient.valuation
  let inclusion : D →+* E := D.val.toRingHom
  have inclusion_comp :
      inclusion.comp (algebraMap ℚ_[p] D) =
        algebraMap ℚ_[p] E := by
    ext x
    exact D.val.commutes x
  let :
      canonicalBase.valuation.HasExtension
        (ambient.valuation.comap inclusion) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusion inclusion_comp
  have hEquiv :
      (localCompleteDVF D).valuation.IsEquiv
        (ambient.valuation.comap inclusion) :=
    valuation_isEquiv_of_finite_separable
      canonicalBase (localCompleteDVF D)
        (ambient.valuation.comap inclusion)
  exact
    residueFieldMapOfIsEquivComap
      (localCompleteDVF D).valuation ambient.valuation
      inclusion hEquiv

/-- The residue field of the finite standard/changed compositum embeds into
the residue field of the ambient completed Lubin--Tate level. -/
noncomputable def
    padicCompletedStandardChangedCompositumResidueEmbedding
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let M := padicCompletedStandardChangedCompositum p u n
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    IsLocalRing.ResidueField
        (localCompleteDVF M).valuationSubring →+*
      IsLocalRing.ResidueField
        (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let M := padicCompletedStandardChangedCompositum p u n
  let E := padicCompletedLevelField p n
  let padicBase := (padicLocalField p).toCompleteDVF
  let canonicalBase := localCompleteDVF ℚ_[p]
  let coefficient := padicCompletedUnramifiedCompleteDVF p
  let ambient := padicCompletedLevelCompleteDVF p n
  letI : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  letI : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] M
  let :
      canonicalBase.valuation.HasExtension
        (localCompleteDVF M).valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] M
  let : padicBase.valuation.HasExtension coefficient.valuation :=
    padicCompletedUnramifiedValuation_hasExtension p
  let : coefficient.valuation.HasExtension ambient.valuation :=
    padicCompletedLevelCompleteDVF_hasExtension p n
  let : padicBase.valuation.HasExtension ambient.valuation :=
    ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
      padicBase.valuation coefficient.valuation
      ambient.valuation
  let :
      canonicalBase.valuation.HasExtension ambient.valuation :=
    localCompleteDVFValuation_hasExtension_of_padicLocalField
      p ambient.valuation
  let inclusion : M →+* E := M.val.toRingHom
  have inclusion_comp :
      inclusion.comp (algebraMap ℚ_[p] M) =
        algebraMap ℚ_[p] E := by
    ext x
    exact M.val.commutes x
  let :
      canonicalBase.valuation.HasExtension
        (ambient.valuation.comap inclusion) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusion inclusion_comp
  have hEquiv :
      (localCompleteDVF M).valuation.IsEquiv
        (ambient.valuation.comap inclusion) :=
    valuation_isEquiv_of_finite_separable
      canonicalBase (localCompleteDVF M)
        (ambient.valuation.comap inclusion)
  exact
    residueFieldMapOfIsEquivComap
      (localCompleteDVF M).valuation ambient.valuation
      inclusion hEquiv

/-- The ambient residue comparison for the finite standard/changed
compositum is injective. -/
theorem
    padicCompletedStandardChangedCompositumResidueEmbedding_injective
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Function.Injective
      (padicCompletedStandardChangedCompositumResidueEmbedding
        p u n) :=
  (padicCompletedStandardChangedCompositumResidueEmbedding
    p u n).injective

/-- The finite standard/changed compositum is finite-dimensional over its
changed-uniformizer fixed subfield. -/
noncomputable instance
    padicCompletedStandardChangedCompositum_finiteDimensional_over_changedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    FiniteDimensional
      (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n) :=
  FiniteDimensional.right ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)
    (padicCompletedStandardChangedCompositum p u n)

/-- The finite standard/changed compositum is Galois over its changed fixed
subfield. -/
noncomputable instance
    padicCompletedStandardChangedCompositum_isGalois_over_changedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsGalois
      (padicCompletedChangedUniformizerFixedField p u n)
      (padicCompletedStandardChangedCompositum p u n) :=
  IsGalois.tower_top_of_isGalois ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)
    (padicCompletedStandardChangedCompositum p u n)

/-- The changed fixed field carries its canonical finite-extension spectral
norm. -/
noncomputable instance
    padicCompletedChangedUniformizerFixedField_nontriviallyNormedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    NontriviallyNormedField
      (padicCompletedChangedUniformizerFixedField p u n) :=
  finiteExtensionSpectralNormedField ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)

/-- The standard/changed compositum carries its canonical finite-extension
spectral norm. -/
noncomputable instance
    padicCompletedStandardChangedCompositum_nontriviallyNormedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    NontriviallyNormedField
      (padicCompletedStandardChangedCompositum p u n) :=
  finiteExtensionSpectralNormedField ℚ_[p]
    (padicCompletedStandardChangedCompositum p u n)

/-- The changed fixed field has the canonical valuative relation induced by
its finite p-adic spectral norm. -/
noncomputable instance
    padicCompletedChangedUniformizerFixedField_valuativeRel
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    ValuativeRel
      (padicCompletedChangedUniformizerFixedField p u n) :=
  finiteExtensionSpectralValuativeRel ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)

/-- The standard/changed compositum has the canonical valuative relation
induced by its finite p-adic spectral norm. -/
noncomputable instance
    padicCompletedStandardChangedCompositum_valuativeRel
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    ValuativeRel
      (padicCompletedStandardChangedCompositum p u n) :=
  finiteExtensionSpectralValuativeRel ℚ_[p]
    (padicCompletedStandardChangedCompositum p u n)

/-- The changed fixed field is a nonarchimedean local field for its canonical
finite p-adic spectral topology. -/
noncomputable instance
    padicCompletedChangedUniformizerFixedField_isNonarchimedeanLocalField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsNonarchimedeanLocalField
      (padicCompletedChangedUniformizerFixedField p u n) :=
  finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)

/-- The standard/changed compositum is a nonarchimedean local field for its
canonical finite p-adic spectral topology. -/
noncomputable instance
    padicCompletedStandardChangedCompositum_isNonarchimedeanLocalField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsNonarchimedeanLocalField
      (padicCompletedStandardChangedCompositum p u n) :=
  finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p]
    (padicCompletedStandardChangedCompositum p u n)

/-- The canonical spectral valuation of the standard/changed compositum
extends that of the changed fixed field. -/
noncomputable instance
    padicCompletedStandardChangedCompositum_valuation_hasExtension
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Valuation.HasExtension
      (ValuativeRel.valuation
        (padicCompletedChangedUniformizerFixedField p u n))
      (ValuativeRel.valuation
        (padicCompletedStandardChangedCompositum p u n)) :=
  finiteExtensionSpectralValuation_hasExtension_of_tower ℚ_[p]
    (padicCompletedChangedUniformizerFixedField p u n)
    (padicCompletedStandardChangedCompositum p u n)

/-- The canonical complete-DVF valuation of the standard/changed compositum
extends the one on the changed fixed field. -/
noncomputable instance
    padicCompletedStandardChangedCompositum_localCompleteDVFValuation_hasExtension
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (localCompleteDVF
      (padicCompletedChangedUniformizerFixedField p u n)).valuation.HasExtension
      (localCompleteDVF
        (padicCompletedStandardChangedCompositum p u n)).valuation :=
  localCompleteDVFValuation_hasExtension
    (padicCompletedChangedUniformizerFixedField p u n)
    (padicCompletedStandardChangedCompositum p u n)

/-- The canonical valuation ring of the standard/changed compositum is the
integral closure of that of the changed fixed field. -/
noncomputable instance
    padicCompletedStandardChangedCompositum_valuationSubring_isIntegralClosure
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsIntegralClosure
      (localCompleteDVF
        (padicCompletedStandardChangedCompositum p u n)).valuationSubring
      (localCompleteDVF
        (padicCompletedChangedUniformizerFixedField p u n)).valuationSubring
      (padicCompletedStandardChangedCompositum p u n) :=
  target_valuationSubring_isIntegralClosure_of_finite_separable
    (localCompleteDVF
      (padicCompletedChangedUniformizerFixedField p u n))
    (localCompleteDVF
      (padicCompletedStandardChangedCompositum p u n))

/-- The actual valuative integer ring of the standard/changed compositum is
the integral closure of the actual valuative integer ring of the changed
fixed field. -/
noncomputable instance
    padicCompletedStandardChangedCompositum_integerRing_isIntegralClosure
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsIntegralClosure
      𝒪[padicCompletedStandardChangedCompositum p u n]
      𝒪[padicCompletedChangedUniformizerFixedField p u n]
      (padicCompletedStandardChangedCompositum p u n) := by
  have h :=
    padicCompletedStandardChangedCompositum_valuationSubring_isIntegralClosure
      p u n
  change IsIntegralClosure
    (localCompleteDVF
      (padicCompletedStandardChangedCompositum p u n)).valuation.valuationSubring
    (localCompleteDVF
      (padicCompletedChangedUniformizerFixedField p u n)).valuation.valuationSubring
    (padicCompletedStandardChangedCompositum p u n) at h
  rw [localCompleteDVF_valuation_eq,
    localCompleteDVF_valuation_eq] at h
  exact h

/-- Under the ambient residue embedding, the residue action of the finite
relative Artin candidate is the residue action of inverse completed
Frobenius. -/
theorem
    padicCompletedStandardChangedCompositumResidueEmbedding_artinCandidate
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (a : IsLocalRing.ResidueField
      (localCompleteDVF
        (padicCompletedStandardChangedCompositum p u n)).valuationSubring) :
    padicCompletedStandardChangedCompositumResidueEmbedding p u n
        (galoisGroupResidueFieldEquivOfIsIntegralClosure
          (padicCompletedChangedUniformizerFixedField p u n)
          (padicCompletedStandardChangedCompositum p u n)
          (padicCompletedChangedUniformizerRelativeArtinCandidate
            p u n) a) =
      IsLocalRing.ResidueField.mapEquiv
          (padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹).symm
        (padicCompletedStandardChangedCompositumResidueEmbedding
          p u n a) := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let E := padicCompletedLevelField p n
  let padicBase := (padicLocalField p).toCompleteDVF
  let canonicalBase := localCompleteDVF ℚ_[p]
  let coefficient := padicCompletedUnramifiedCompleteDVF p
  let ambient := padicCompletedLevelCompleteDVF p n
  let :
      Valuation.HasExtension (ValuativeRel.valuation ℚ_[p])
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] M
  let :
      canonicalBase.valuation.HasExtension
        (localCompleteDVF M).valuation :=
    localCompleteDVFValuation_hasExtension ℚ_[p] M
  let : padicBase.valuation.HasExtension coefficient.valuation :=
    padicCompletedUnramifiedValuation_hasExtension p
  let : coefficient.valuation.HasExtension ambient.valuation :=
    padicCompletedLevelCompleteDVF_hasExtension p n
  let : padicBase.valuation.HasExtension ambient.valuation :=
    ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
      padicBase.valuation coefficient.valuation
      ambient.valuation
  let :
      canonicalBase.valuation.HasExtension ambient.valuation :=
    localCompleteDVFValuation_hasExtension_of_padicLocalField
      p ambient.valuation
  let inclusion : M →+* E := M.val.toRingHom
  have inclusion_comp :
      inclusion.comp (algebraMap ℚ_[p] M) =
        algebraMap ℚ_[p] E := by
    ext x
    exact M.val.commutes x
  let :
      canonicalBase.valuation.HasExtension
        (ambient.valuation.comap inclusion) :=
    hasExtension_comap_of_algebraMap_compatible
      inclusion inclusion_comp
  have hEquiv :
      (localCompleteDVF M).valuation.IsEquiv
        (ambient.valuation.comap inclusion) :=
    valuation_isEquiv_of_finite_separable
      canonicalBase (localCompleteDVF M)
        (ambient.valuation.comap inclusion)
  let τ :=
    padicCompletedChangedUniformizerRelativeArtinCandidate p u n
  let σM :
      (localCompleteDVF M).valuationSubring ≃+*
        (localCompleteDVF M).valuationSubring :=
    galoisGroupIntegerRingEquivOfIsIntegralClosure D M τ
  let σE :
      ambient.valuationSubring ≃+* ambient.valuationSubring :=
    (padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹).symm
  have hcompat :
      ∀ b : (localCompleteDVF M).valuationSubring,
        valuationSubringMapOfIsEquivComap
            (localCompleteDVF M).valuation ambient.valuation
            inclusion hEquiv (σM b) =
          σE
            (valuationSubringMapOfIsEquivComap
              (localCompleteDVF M).valuation ambient.valuation
              inclusion hEquiv b) := by
    intro b
    apply Subtype.ext
    change
      M.val (τ (b : M)) =
        (padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹).symm
          (M.val (b : M))
    rfl
  change
    residueFieldMapOfIsEquivComap
        (localCompleteDVF M).valuation ambient.valuation
        inclusion hEquiv
        (IsLocalRing.ResidueField.mapEquiv σM a) =
      IsLocalRing.ResidueField.mapEquiv σE
        (residueFieldMapOfIsEquivComap
          (localCompleteDVF M).valuation ambient.valuation
          inclusion hEquiv a)
  exact
    residueFieldMapOfIsEquivComap_mapEquiv
      (localCompleteDVF M).valuation ambient.valuation
      inclusion hEquiv σM σE hcompat a

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardFrobenius
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Frobenius orientation in the completed standard/changed compositum

The finite standard/changed compositum is unramified over the completed
changed-uniformizer fixed field.  Its explicit relative Artin candidate is
the restriction of inverse completed coefficient Frobenius.

Both automorphisms can be compared faithfully on residue fields.  Completed
coefficient Frobenius and relative residue arithmetic Frobenius are the same
`p`-power map, so the explicit candidate is the inverse of the actual
arithmetic Frobenius of the finite unramified extension.
-/

noncomputable section

namespace LubinTate

open scoped ValuativeRel

open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

/-- The explicit changed-uniformizer relative Artin candidate is the
inverse of the actual arithmetic Frobenius of the unramified finite
standard/changed compositum. -/
theorem
    padicCompletedChangedUniformizerRelativeArtinCandidate_eq_inverseArithmeticFrobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let D := padicCompletedChangedUniformizerFixedField p u n
    let M := padicCompletedStandardChangedCompositum p u n
    let : FiniteDimensional D M :=
      FiniteDimensional.right ℚ_[p] D M
    let : IsGalois D M :=
      IsGalois.tower_top_of_isGalois ℚ_[p] D M
    letI : NontriviallyNormedField D :=
      finiteExtensionSpectralNormedField ℚ_[p] D
    letI : ValuativeRel D :=
      finiteExtensionSpectralValuativeRel ℚ_[p] D
    let : IsNonarchimedeanLocalField D :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField ℚ_[p] M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel ℚ_[p] M
    let : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
    let :
        Valuation.HasExtension (ValuativeRel.valuation D)
          (ValuativeRel.valuation M) :=
      finiteExtensionSpectralValuation_hasExtension_of_tower
        ℚ_[p] D M
    let :
        Module.Finite
          (ValuativeRel.valuation D).integer
          (ValuativeRel.valuation M).integer :=
      integerRing_moduleFinite_of_finite_separable D M
    let :
        IsIntegralClosure
          (ValuativeRel.valuation M).integer
          (ValuativeRel.valuation D).integer M :=
      padicCompletedStandardChangedCompositum_integerRing_isIntegralClosure
        p u n
    let :
        IsNonarchimedeanLocalField.IsUnramifiedValuedExtension D M :=
      padicCompletedStandardChangedCompositum_isUnramifiedValuedExtension
        p u n
    padicCompletedChangedUniformizerRelativeArtinCandidate p u n =
      (arithmeticFrobeniusOfUnramifiedValuation D M)⁻¹ := by
  let D := padicCompletedChangedUniformizerFixedField p u n
  let M := padicCompletedStandardChangedCompositum p u n
  let : FiniteDimensional D M :=
    FiniteDimensional.right ℚ_[p] D M
  let : IsGalois D M :=
    IsGalois.tower_top_of_isGalois ℚ_[p] D M
  let : NontriviallyNormedField D :=
    finiteExtensionSpectralNormedField ℚ_[p] D
  let : ValuativeRel D :=
    finiteExtensionSpectralValuativeRel ℚ_[p] D
  let : IsNonarchimedeanLocalField D :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] D
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField ℚ_[p] M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel ℚ_[p] M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] M
  let :
      Valuation.HasExtension (ValuativeRel.valuation D)
        (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension_of_tower
      ℚ_[p] D M
  let :
      Module.Finite
        (ValuativeRel.valuation D).integer
        (ValuativeRel.valuation M).integer :=
    integerRing_moduleFinite_of_finite_separable D M
  let :
      IsIntegralClosure
        (ValuativeRel.valuation M).integer
        (ValuativeRel.valuation D).integer M :=
    padicCompletedStandardChangedCompositum_integerRing_isIntegralClosure
      p u n
  let :
      IsNonarchimedeanLocalField.IsUnramifiedValuedExtension D M :=
    padicCompletedStandardChangedCompositum_isUnramifiedValuedExtension
      p u n
  have hM :
      IsLocalRing.ResidueField
          (localCompleteDVF M).valuation.valuationSubring =
        𝓀[M] := by
    rw [localCompleteDVF_valuation_eq M]
    rfl
  have hD :
      IsLocalRing.ResidueField
          (localCompleteDVF D).valuation.valuationSubring =
        𝓀[D] := by
    rw [localCompleteDVF_valuation_eq D]
    rfl
  cases hM
  cases hD
  apply
    galoisGroupResidueAlgEquivHomOfIsIntegralClosure_injective_of_unramifiedValuation
      D M
  calc
    galoisGroupResidueAlgEquivHomOfIsIntegralClosure D M
        (padicCompletedChangedUniformizerRelativeArtinCandidate p u n) =
      (residueExtensionArithmeticFrobeniusOfValuationExtension D M)⁻¹ := by
        apply AlgEquiv.ext
        intro a
        rw [galoisGroupResidueAlgEquivHomOfIsIntegralClosure_apply D M]
        let embedding :=
          padicCompletedStandardChangedCompositumResidueEmbedding p u n
        let completedFrobenius :=
          IsLocalRing.ResidueField.mapEquiv
            (padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹)
        let x :
            IsLocalRing.ResidueField
              (localCompleteDVF M).valuation.valuationSubring :=
          (residueExtensionArithmeticFrobeniusOfValuationExtension D M)⁻¹ a
        apply embedding.injective
        change
          embedding
              (galoisGroupResidueFieldEquivOfIsIntegralClosure
                D M
                (padicCompletedChangedUniformizerRelativeArtinCandidate
                  p u n) a) =
            embedding x
        rw [show
          embedding
              (galoisGroupResidueFieldEquivOfIsIntegralClosure
                D M
                (padicCompletedChangedUniformizerRelativeArtinCandidate
                  p u n) a) =
            IsLocalRing.ResidueField.mapEquiv
                (padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹).symm
              (embedding a) by
            simpa only [localCompleteDVF_valuation_eq] using
              padicCompletedStandardChangedCompositumResidueEmbedding_artinCandidate
                p u n a]
        apply completedFrobenius.symm_apply_eq.2
        symm
        calc
          completedFrobenius (embedding x) = embedding x ^ p := by
            exact
              padicCompletedUnitFrobeniusIntegerEquiv_residue_apply_eq_pow
                p n u⁻¹ (embedding x)
          _ = embedding (x ^ p) := (embedding.map_pow x p).symm
          _ =
              embedding
                (residueExtensionArithmeticFrobeniusOfValuationExtension D M x) := by
            congr 1
            exact
              (padicCompletedStandardChangedCompositum_residueArithmeticFrobenius_apply
                p u n x).symm
          _ = embedding a := by
            exact congrArg embedding
              ((residueExtensionArithmeticFrobeniusOfValuationExtension
                D M).apply_symm_apply a)
    _ =
        (galoisGroupResidueAlgEquivHomOfIsIntegralClosure D M
          (arithmeticFrobeniusOfUnramifiedValuation D M))⁻¹ := by
      apply congrArg (fun σ => σ⁻¹)
      simpa only [galoisGroupResidueAlgEquivHomOfIsIntegralClosure_apply] using
        (galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius D M).symm

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Existence.LaurentModel
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Equal-characteristic Laurent-series model

For the positive-characteristic branch of the existence theorem, the local-field classification
identifies a local field with a Laurent-series field over its residue field.
The earlier complete-DVR development constructs the coefficient section and proves that Laurent
series evaluation is onto.  Here we package that concrete evaluation as the
actual field equivalence needed by the Lubin--Tate construction; no existence
or norm-subgroup statement is assumed.
-/

noncomputable section

open scoped PowerSeries LaurentSeries

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The Laurent-series parameter `T`, written through the localization map
from power series so its later transport to the local field is definitional. -/
noncomputable def equalCharacteristicLaurentUniformizer
    (F : LocalField.{u, v} K) : F.residueField⸨X⸩ :=
  algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
    (PowerSeries.X : F.residueField⟦X⟧)

/-- In equal characteristic, Laurent-series evaluation at a chosen
uniformizer is a field equivalence onto the local field. -/
noncomputable def equalCharacteristicLaurentRingEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {pi : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) :
    F.residueField⸨X⸩ ≃+* K := by
  let f := CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F
  let n : ℕ+ :=
    ⟨f, Module.finrank_pos⟩
  let eval : F.residueField⸨X⸩ →+* K :=
    CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom
      (F := F.toCompleteDVF) F.residueCharacteristic (n := n)
      (by
        simpa [f, n] using
          CompleteDVF.higherPrincipalUnitGroup.residueField_card_eq_residueCharacteristic_pow_iwasawaResidueRank F)
      pi hpi
  exact RingEquiv.ofBijective eval
    ⟨RingHom.injective eval,
      CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom_surjective
        (F := F.toCompleteDVF) F.residueCharacteristic (n := n)
        (by
          simpa [f, n] using
            CompleteDVF.higherPrincipalUnitGroup.residueField_card_eq_residueCharacteristic_pow_iwasawaResidueRank F)
        pi hpi⟩

/-- States the theorem `equalCharacteristicLaurentRingEquiv_apply`. -/
@[simp]
theorem equalCharacteristicLaurentRingEquiv_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {pi : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K))
    (x : F.residueField⸨X⸩) :
    equalCharacteristicLaurentRingEquiv F hpi x =
      CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom
        (F := F.toCompleteDVF) F.residueCharacteristic
        (n :=
          ⟨CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F,
            Module.finrank_pos⟩)
        (by
          simpa using
            CompleteDVF.higherPrincipalUnitGroup.residueField_card_eq_residueCharacteristic_pow_iwasawaResidueRank F)
        pi hpi x := by
  rfl

/-- States the theorem `equalCharacteristicLaurentRingEquiv_algebraMap_C`. -/
@[simp]
theorem equalCharacteristicLaurentRingEquiv_algebraMap_C
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {pi : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K))
    (a : F.residueField) :
    equalCharacteristicLaurentRingEquiv F hpi
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
          (PowerSeries.C a)) =
      CompleteDVF.EqualCharacteristicLaurent.coeffHom
        (F := F.toCompleteDVF) F.residueCharacteristic
        (n :=
          ⟨CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F,
            Module.finrank_pos⟩)
        (by
          simpa using
            CompleteDVF.higherPrincipalUnitGroup.residueField_card_eq_residueCharacteristic_pow_iwasawaResidueRank F)
        a := by
  rw [equalCharacteristicLaurentRingEquiv_apply]
  exact
    CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom_algebraMap_C
      (F := F.toCompleteDVF) F.residueCharacteristic
      (n :=
        ⟨CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F,
          Module.finrank_pos⟩)
      (by
        simpa using
          CompleteDVF.higherPrincipalUnitGroup.residueField_card_eq_residueCharacteristic_pow_iwasawaResidueRank F)
      pi hpi a

/-- States the theorem `equalCharacteristicLaurentRingEquiv_algebraMap_X`. -/
@[simp]
theorem equalCharacteristicLaurentRingEquiv_algebraMap_X
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {pi : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) :
    equalCharacteristicLaurentRingEquiv F hpi
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
          (PowerSeries.X : F.residueField⟦X⟧)) =
      (pi : K) := by
  rw [equalCharacteristicLaurentRingEquiv_apply]
  exact
    CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom_algebraMap_X
      (F := F.toCompleteDVF) F.residueCharacteristic
      (n :=
        ⟨CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F,
          Module.finrank_pos⟩)
      (by
        simpa using
          CompleteDVF.higherPrincipalUnitGroup.residueField_card_eq_residueCharacteristic_pow_iwasawaResidueRank F)
      pi hpi

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FormalModule.LubinTateEndomorphism
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The equal-characteristic Lubin–Tate action: the equal-characteristic Lubin--Tate endomorphism

After identifying an equal-characteristic local field with `κ((T))`, the
Lubin--Tate polynomial used in the equal-characteristic construction is

`e(Y) = Y ^ q + T * Y`, where `q = #κ`.

This file constructs `e` as an actual additive endomorphism and constructs
the finite bracket

`[a]_<n> = ∑_{i<n} a_i e^i`, for `a = ∑ a_i T^i`.

Thus the unit action used below is the genuine Lubin--Tate action, not
ordinary scalar multiplication in the ambient field.
-/

noncomputable section

open scoped PowerSeries LaurentSeries

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

private theorem addMonoidEnd_mul_apply
    {R : Type*} [AddCommMonoid R]
    (f g : AddMonoid.End R) (x : R) :
    (f * g) x = f (g x) :=
  rfl

private theorem addMonoidEnd_sum_apply
    {R : Type*} [AddCommMonoid R] {I : Type*}
    (s : Finset I) (f : I → AddMonoid.End R) (x : R) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      change f i x + (∑ j ∈ s, f j) x = f i x + ∑ j ∈ s, f j x
      rw [ih]

 instance equalCharacteristicLaurentCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] :
    CharP F.residueField⸨X⸩ F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap F.residueField F.residueField⸨X⸩).injective
    F.residueCharacteristic

/-- The additive Lubin--Tate endomorphism `Y ↦ Y^q + T Y` on `κ((T))`.
The `q`-power map is the Frobenius iterate supplied by the residue-cardinality
formula from the general Lubin–Tate construction. -/
noncomputable def equalCharacteristicLubinTatePiEnd
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] :
    AddMonoid.End F.residueField⸨X⸩ where
  toFun x :=
    iterateFrobenius F.residueField⸨X⸩ F.residueCharacteristic
        (CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F) x +
      equalCharacteristicLaurentUniformizer F * x
  map_zero' := by simp
  map_add' x y := by
    rw [(iterateFrobenius F.residueField⸨X⸩ F.residueCharacteristic
      (CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F)).map_add,
      mul_add]
    abel

/-- The Lubin–Tate `π`-endomorphism is Frobenius plus uniformizer multiplication. -/
@[simp]
theorem equalCharacteristicLubinTatePiEnd_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTatePiEnd F x =
      x ^ Nat.card F.residueField +
        equalCharacteristicLaurentUniformizer F * x := by
  change
    iterateFrobenius F.residueField⸨X⸩ F.residueCharacteristic
        (CompleteDVF.higherPrincipalUnitGroup.iwasawaResidueRank F) x +
      equalCharacteristicLaurentUniformizer F * x = _
  rw [iterateFrobenius_def]
  rw [CompleteDVF.higherPrincipalUnitGroup.residueField_card_eq_residueCharacteristic_pow_iwasawaResidueRank F]

/-- Multiplication by a residue-field coefficient, regarded as an additive
endomorphism of the Laurent-series field. -/
noncomputable def equalCharacteristicCoefficientEnd
    (F : LocalField.{u, v} K) (a : F.residueField) :
    AddMonoid.End F.residueField⸨X⸩ where
  toFun x :=
    algebraMap F.residueField F.residueField⸨X⸩ a * x
  map_zero' := mul_zero _
  map_add' := mul_add _

/-- A residue coefficient endomorphism acts by scalar multiplication. -/
@[simp]
theorem equalCharacteristicCoefficientEnd_apply
    (F : LocalField.{u, v} K) (a : F.residueField)
    (x : F.residueField⸨X⸩) :
    equalCharacteristicCoefficientEnd F a x =
      algebraMap F.residueField F.residueField⸨X⸩ a * x :=
  rfl

/-- The distinguished endomorphism commutes with the genuine coefficient
action. -/
theorem equalCharacteristicLubinTatePiEnd_coefficient_mul
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField) (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTatePiEnd F
        (algebraMap F.residueField F.residueField⸨X⸩ a * x) =
      algebraMap F.residueField F.residueField⸨X⸩ a *
        equalCharacteristicLubinTatePiEnd F x := by
  let : Fintype F.residueField := Fintype.ofFinite F.residueField
  rw [equalCharacteristicLubinTatePiEnd_apply,
    equalCharacteristicLubinTatePiEnd_apply, mul_pow, ← map_pow]
  have ha : a ^ Nat.card F.residueField = a := by
    simpa only [Nat.card_eq_fintype_card] using FiniteField.pow_card a
  rw [ha]
  ring

/-- The `i`-fold iterate of the distinguished Lubin--Tate endomorphism. -/
noncomputable def equalCharacteristicLubinTatePiIterate
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (i : ℕ) : AddMonoid.End F.residueField⸨X⸩ :=
  (equalCharacteristicLubinTatePiEnd F) ^ i

/-- The zeroth Lubin–Tate `π`-iterate is the identity. -/
@[simp]
theorem equalCharacteristicLubinTatePiIterate_zero
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTatePiIterate F 0 x = x := by
  simp [equalCharacteristicLubinTatePiIterate]

/-- A successor `π`-iterate applies one more Lubin–Tate `π`-endomorphism. -/
@[simp]
theorem equalCharacteristicLubinTatePiIterate_succ
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (i : ℕ) (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTatePiIterate F (i + 1) x =
      equalCharacteristicLubinTatePiIterate F i
        (equalCharacteristicLubinTatePiEnd F x) := by
  change
    ((equalCharacteristicLubinTatePiEnd F) ^ (i + 1)) x =
      ((equalCharacteristicLubinTatePiEnd F) ^ i)
        (equalCharacteristicLubinTatePiEnd F x)
  rw [pow_succ]
  rfl

/-- Every iterate of `e` commutes with multiplication by a residue-field
coefficient. -/
theorem equalCharacteristicLubinTatePiIterate_coefficient_mul
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (i : ℕ) (a : F.residueField) (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTatePiIterate F i
        (algebraMap F.residueField F.residueField⸨X⸩ a * x) =
      algebraMap F.residueField F.residueField⸨X⸩ a *
        equalCharacteristicLubinTatePiIterate F i x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
      rw [equalCharacteristicLubinTatePiIterate_succ,
        equalCharacteristicLubinTatePiEnd_coefficient_mul,
        ih,
        equalCharacteristicLubinTatePiIterate_succ]

/-- The genuine finite-level bracket
`[a]_<n> = ∑_{i<n} a_i e^i`. -/
noncomputable def equalCharacteristicLubinTateBracket
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧) :
    AddMonoid.End F.residueField⸨X⸩ :=
    ∑ i ∈ Finset.range n,
      equalCharacteristicCoefficientEnd F (PowerSeries.coeff i a) *
        equalCharacteristicLubinTatePiIterate F i

/-- Lubin–Tate bracket evaluation expands as the coefficient-and-iterate sum. -/
theorem equalCharacteristicLubinTateBracket_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧)
    (x : F.residueField⸨X⸩) :
    equalCharacteristicLubinTateBracket F n a x =
      ∑ i ∈ Finset.range n,
        algebraMap F.residueField F.residueField⸨X⸩
            (PowerSeries.coeff i a) *
          equalCharacteristicLubinTatePiIterate F i x :=
  by
    rw [equalCharacteristicLubinTateBracket,
      addMonoidEnd_sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [addMonoidEnd_mul_apply,
      equalCharacteristicCoefficientEnd_apply]

/-- The Lubin–Tate bracket of the zero series is the zero endomorphism. -/
@[simp]
theorem equalCharacteristicLubinTateBracket_zero
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateBracket F n 0 = 0 := by
  apply AddMonoidHom.ext
  intro x
  change
    equalCharacteristicLubinTateBracket F n 0 x =
      (0 : AddMonoid.End F.residueField⸨X⸩) x
  rw [equalCharacteristicLubinTateBracket_apply]
  simp

/-- The Lubin–Tate bracket is additive in its power-series parameter. -/
@[simp]
theorem equalCharacteristicLubinTateBracket_add
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a b : F.residueField⟦X⟧) :
    equalCharacteristicLubinTateBracket F n (a + b) =
      equalCharacteristicLubinTateBracket F n a +
        equalCharacteristicLubinTateBracket F n b := by
  apply AddMonoidHom.ext
  intro x
  change
    equalCharacteristicLubinTateBracket F n (a + b) x =
      equalCharacteristicLubinTateBracket F n a x +
        equalCharacteristicLubinTateBracket F n b x
  rw [equalCharacteristicLubinTateBracket_apply,
    equalCharacteristicLubinTateBracket_apply,
    equalCharacteristicLubinTateBracket_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(PowerSeries.coeff i).map_add,
    (algebraMap F.residueField F.residueField⸨X⸩).map_add,
    add_mul]

/-- The bracket of a constant power series is its coefficient endomorphism. -/
@[simp]
theorem equalCharacteristicLubinTateBracket_C
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField) :
    equalCharacteristicLubinTateBracket F (n + 1) (PowerSeries.C a) =
      equalCharacteristicCoefficientEnd F a := by
  apply AddMonoidHom.ext
  intro x
  change
    equalCharacteristicLubinTateBracket F (n + 1)
        (PowerSeries.C a) x =
      equalCharacteristicCoefficientEnd F a x
  rw [equalCharacteristicLubinTateBracket_apply,
    equalCharacteristicCoefficientEnd_apply]
  classical
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C,
      equalCharacteristicLubinTatePiIterate]
  · intro i hi hi0
    simp [PowerSeries.coeff_C, hi0]
  · simp

/-- The bracket of `X` is the Lubin–Tate `π`-endomorphism. -/
@[simp]
theorem equalCharacteristicLubinTateBracket_X
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateBracket F (n + 2)
        (PowerSeries.X : F.residueField⟦X⟧) =
      equalCharacteristicLubinTatePiEnd F := by
  apply AddMonoidHom.ext
  intro x
  change
    equalCharacteristicLubinTateBracket F (n + 2)
        (PowerSeries.X : F.residueField⟦X⟧) x =
      equalCharacteristicLubinTatePiEnd F x
  rw [equalCharacteristicLubinTateBracket_apply]
  simp [PowerSeries.coeff_X,
    equalCharacteristicLubinTatePiIterate]

end EqualCharacteristic
end LubinTate

end

end
