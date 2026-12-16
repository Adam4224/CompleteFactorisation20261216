-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0058
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.GaloisNorm
public import DZ436.P0060
public import DZ436.P0001
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
public import DZ436.P0038
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.IdealMap
public import DZ436.P0053
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Field.ProperSpace
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.Herbrand
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Herbrand cohomology of the relative idele class group

This file realizes the low-degree exact sequence on the actual relative
idele group

`1 → Lˣ → I_L → C_L → 1`.

The Galois actions are the concrete conjugation actions from the
tensor-product model of relative adeles.  The class norm is descended from
the determinant norm on relative ideles, and its relation with the Tate
norm is proved from the Galois product formula.
-/

open scoped BigOperators NumberField
open NumberField

noncomputable section


open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

namespace RelativeIdeleGroup
namespace Cohomology

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The natural Galois action on relative ideles, upgraded from the
existing multiplicative action to an action by group automorphisms. -/
@[reducible]
noncomputable def relativeIdeleMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup K L) where
  __ := RelativeIdeleGroup.relativeIdeleMulAction K L
  smul_one σ :=
    map_one (RelativeIdeleGroup.conjugationIdele K L σ)
  smul_mul σ a b :=
    map_mul
      (RelativeIdeleGroup.conjugationIdele K L σ) a b

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
theorem principalRelativeIdele_smul_mem
    (σ : L ≃ₐ[K] L)
    (a : RelativeIdeleGroup K L)
    (ha :
      a ∈ RelativeIdeleGroup.principalSubgroup K L) :
    σ • a ∈
      RelativeIdeleGroup.principalSubgroup K L := by
  rcases ha with ⟨x, rfl⟩
  refine
    ⟨Units.map σ.toRingEquiv.toMonoidHom x, ?_⟩
  exact
    (RelativeIdeleGroup.smul_principalIdele
      K L σ x).symm

/-- The actual quotient Galois action on the relative idele class group,
upgraded to an action by group automorphisms. -/
@[reducible]
noncomputable def ideleClassMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup.ClassGroup K L) := by
  letI := relativeIdeleMulDistribMulAction K L
  exact
    stableQuotientMulDistribMulAction
      (RelativeIdeleGroup.principalSubgroup K L)
      (principalRelativeIdele_smul_mem K L)

/-- The restricted Galois action on the actual subgroup of principal
relative ideles. -/
@[reducible]
noncomputable def principalIdeleMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup.principalSubgroup K L) := by
  letI := relativeIdeleMulDistribMulAction K L
  exact
    stableSubgroupMulDistribMulAction
      (RelativeIdeleGroup.principalSubgroup K L)
      (principalRelativeIdele_smul_mem K L)

/-- The norm on relative ideles, descended through principal ideles to
the actual idele class groups. -/
noncomputable def ideleClassNorm :
    RelativeIdeleGroup.ClassGroup K L →*
      IdeleClassGroup K :=
  QuotientGroup.map
    (RelativeIdeleGroup.principalSubgroup K L)
    (IdeleGroup.principalSubgroup K)
    (RelativeIdeleGroup.norm K L)
    (by
      rintro _ ⟨x, rfl⟩
      refine
        ⟨Units.map (Algebra.norm K) x, ?_⟩
      exact
        (RelativeIdeleGroup.norm_principalIdele
          K L x).symm)

omit [NumberField L] [IsGalois K L] in
@[simp]
theorem ideleClassNorm_mk
    (a : RelativeIdeleGroup K L) :
    ideleClassNorm K L
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (RelativeIdeleGroup.norm K L a) :=
  rfl

/-- The concrete norm quotient `C_K / N_{L/K} C_L`. -/
abbrev IdeleClassNormQuotient :=
  IdeleClassGroup K ⧸ (ideleClassNorm K L).range

section Actions

local instance :
    MulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup K L) :=
  relativeIdeleMulDistribMulAction K L

local instance :
    MulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup.ClassGroup K L) :=
  ideleClassMulDistribMulAction K L

local instance :
    MulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup.principalSubgroup K L) :=
  principalIdeleMulDistribMulAction K L

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem relativeIdele_smul_def
    (σ : L ≃ₐ[K] L)
    (a : RelativeIdeleGroup K L) :
    σ • a =
      RelativeIdeleGroup.conjugationIdele K L σ a :=
  rfl

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem ideleClass_smul_mk
    (σ : L ≃ₐ[K] L)
    (a : RelativeIdeleGroup K L) :
    σ • QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L) a =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L)
        (σ • a) :=
  rfl

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem principalIdele_smul_coe
    (σ : L ≃ₐ[K] L)
    (a :
      RelativeIdeleGroup.principalSubgroup K L) :
    ((σ • a :
        RelativeIdeleGroup.principalSubgroup K L) :
      RelativeIdeleGroup K L) =
        σ • (a : RelativeIdeleGroup K L) :=
  stableSubgroup_smul_coe
    (RelativeIdeleGroup.principalSubgroup K L)
    (principalRelativeIdele_smul_mem K L) σ a

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
/-- Equivariance of the principal-idele inclusion. -/
theorem principalIdeleSubtype_equivariant :
    ∀ (σ : L ≃ₐ[K] L)
      (a : RelativeIdeleGroup.principalSubgroup K L),
      (RelativeIdeleGroup.principalSubgroup K L).subtype
          (σ • a) =
        σ •
          (RelativeIdeleGroup.principalSubgroup K L).subtype
            a :=
  stableSubgroup_subtype_equivariant
    (RelativeIdeleGroup.principalSubgroup K L)
    (principalRelativeIdele_smul_mem K L)

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
/-- Equivariance of the actual quotient map `I_L → C_L`. -/
theorem ideleClassQuotientMap_equivariant :
    ∀ (σ : L ≃ₐ[K] L)
      (a : RelativeIdeleGroup K L),
      QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L)
          (σ • a) =
        σ • QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a :=
  stableSubgroup_quotientMap_equivariant
    (RelativeIdeleGroup.principalSubgroup K L)
    (principalRelativeIdele_smul_mem K L)

omit [NumberField L] in
/-- On relative ideles the Tate norm is the inclusion of the determinant
norm.  This is the Galois product formula, not a separate class-field
hypothesis. -/
theorem relativeIdele_tateNorm_eq_inclusion_norm
    (a : RelativeIdeleGroup K L) :
    tateNorm (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L) a =
      RelativeIdeleGroup.inclusion K L
        (RelativeIdeleGroup.norm K L a) := by
  simpa only [tateNorm] using
    (RelativeIdeleGroup.inclusion_norm_eq_prod_conjugates
      (K := K) (L := L) a).symm

omit [NumberField L] in
/-- The class norm agrees, after Galois descent, with the Tate norm on
the actual relative idele class group. -/
theorem classInclusion_ideleClassNorm_eq_tateNorm
    (c : RelativeIdeleGroup.ClassGroup K L) :
    RelativeIdeleGroup.classInclusion K L
        (ideleClassNorm K L c) =
      tateNorm (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L)
        (RelativeIdeleGroup.inclusion K L
          (RelativeIdeleGroup.norm K L a)) =
      ∏ σ : L ≃ₐ[K] L,
        QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L)
          (σ • a)
  rw [← map_prod]
  exact congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K L))
    (RelativeIdeleGroup.inclusion_norm_eq_prod_conjugates
      (K := K) (L := L) a)

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
/-- The fixed subgroup used by Tate cohomology is the concrete
Galois-fixed subgroup from idele-class descent. -/
theorem ideleClass_fixedSubgroup_eq_galoisFixed :
    fixedSubgroup (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) =
      RelativeIdeleGroup.galoisFixedClassSubgroup K L := by
  ext c
  constructor
  · intro hc σ
    exact hc σ
  · intro hc σ
    exact hc σ

/-- Galois descent as a homomorphism from the base idele class group to
the Tate fixed subgroup. -/
def baseIdeleClassToFixed :
    IdeleClassGroup K →*
      fixedSubgroup (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) :=
  (RelativeIdeleGroup.classInclusion K L).codRestrict
    (fixedSubgroup (L ≃ₐ[K] L)
      (RelativeIdeleGroup.ClassGroup K L))
    (by
      intro c
      rw [ideleClass_fixedSubgroup_eq_galoisFixed K L]
      exact
        RelativeIdeleGroup.classInclusion_range_le_galoisFixed
          K L ⟨c, rfl⟩)

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem baseIdeleClassToFixed_coe
    (c : IdeleClassGroup K) :
    ((baseIdeleClassToFixed K L c :
        fixedSubgroup (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) :
      RelativeIdeleGroup.ClassGroup K L) =
        RelativeIdeleGroup.classInclusion K L c :=
  rfl

/-- Galois descent packaged as the multiplicative equivalence
`C_K ≃ C_L^G` required by the `H⁰` calculation. -/
noncomputable def baseIdeleClassEquivFixed :
    IdeleClassGroup K ≃*
      fixedSubgroup (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) :=
  MulEquiv.ofBijective
    (baseIdeleClassToFixed K L)
    ⟨by
      intro a b hab
      apply RelativeIdeleGroup.classInclusion_injective K L
      exact congrArg Subtype.val hab,
    by
      intro c
      have hc :
          (c : RelativeIdeleGroup.ClassGroup K L) ∈
            (RelativeIdeleGroup.classInclusion K L).range := by
        rw [
          RelativeIdeleGroup.classInclusion_range_eq_galoisFixedClassSubgroup
            K L,
          ← ideleClass_fixedSubgroup_eq_galoisFixed K L]
        exact c.property
      rcases hc with ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩⟩

omit [NumberField L] in
@[simp]
theorem baseIdeleClassEquivFixed_coe
    (c : IdeleClassGroup K) :
    ((baseIdeleClassEquivFixed K L c :
        fixedSubgroup (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) :
      RelativeIdeleGroup.ClassGroup K L) =
        RelativeIdeleGroup.classInclusion K L c :=
  rfl

omit [NumberField L] in
/-- Under Galois descent, the image of the class norm is exactly the
Tate-norm subgroup of the fixed idele classes. -/
theorem ideleClassNorm_range_map_equivFixed :
    (ideleClassNorm K L).range.map
        (baseIdeleClassEquivFixed K L).toMonoidHom =
      (tateNormSubgroup (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L)).subgroupOf
          (fixedSubgroup (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) := by
  ext x
  constructor
  · rintro ⟨c, ⟨d, rfl⟩, rfl⟩
    change
      RelativeIdeleGroup.classInclusion K L
          (ideleClassNorm K L d) ∈
        tateNormSubgroup (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)
    exact
      ⟨d,
        (classInclusion_ideleClassNorm_eq_tateNorm
          K L d).symm⟩
  · intro hx
    change
      (x : RelativeIdeleGroup.ClassGroup K L) ∈
        tateNormSubgroup (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) at hx
    rcases hx with ⟨d, hd⟩
    refine
      ⟨ideleClassNorm K L d, ⟨d, rfl⟩, ?_⟩
    apply Subtype.ext
    exact
      (classInclusion_ideleClassNorm_eq_tateNorm
        K L d).trans hd

omit [NumberField L] in
/-- The Tate norm kernel on idele classes is the kernel of the descended
idele-class norm.  Injectivity of `C_K → C_L` is the descent input. -/
theorem ideleClass_normKernelSubgroup_eq_ker :
    normKernelSubgroup (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) =
      MonoidHom.ker (ideleClassNorm K L) := by
  ext c
  change
    tateNorm (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) c = 1 ↔
      ideleClassNorm K L c = 1
  constructor
  · intro hc
    apply RelativeIdeleGroup.classInclusion_injective K L
    rw [map_one,
      classInclusion_ideleClassNorm_eq_tateNorm K L c,
      hc]
  · intro hc
    rw [← classInclusion_ideleClassNorm_eq_tateNorm K L c,
      hc, map_one]

/-- The negative-first Tate group for the actual idele class module,
displayed as norm-one classes modulo augmentation classes. -/
noncomputable def ideleClassHerbrandHMinusOneEquiv
    (σ : L ≃ₐ[K] L) :
    HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) σ ≃*
      normKernelSubgroup (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) ⧸
        (augmentationSubgroup (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) σ).subgroupOf
            (normKernelSubgroup (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) :=
  HerbrandHMinusOne.equiv
    (G := L ≃ₐ[K] L)
    (A := RelativeIdeleGroup.ClassGroup K L) σ

section NormQuotientIdentification

local instance ideleClassNormQuotient_baseIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- The degree-zero Tate group of the actual idele class group is the
class-norm quotient `C_K / N_{L/K} C_L`. -/
noncomputable def ideleClassHerbrandH0EquivNormQuotient :
    HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) ≃*
      IdeleClassNormQuotient K L :=
  (HerbrandH0.equiv
    (G := L ≃ₐ[K] L)
    (A := RelativeIdeleGroup.ClassGroup K L)).trans
      (QuotientGroup.congr
        (ideleClassNorm K L).range
        ((tateNormSubgroup (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)).subgroupOf
            (fixedSubgroup (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)))
        (baseIdeleClassEquivFixed K L)
        (ideleClassNorm_range_map_equivFixed K L)).symm

omit [NumberField L] in
/-- The norm index is the cardinality of the actual degree-zero Tate
cohomology group.  This statement is valid without silently assigning a
positive finite index to an infinite quotient. -/
theorem ideleClassNorm_index_eq_herbrandH0_card :
    (ideleClassNorm K L).range.index =
      Nat.card
        (HerbrandH0 (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) := by
  rw [Subgroup.index_eq_card]
  exact
    (Nat.card_congr
      (ideleClassHerbrandH0EquivNormQuotient
        K L).toEquiv).symm

end NormQuotientIdentification

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
/-- Exactness at `I_L` of `Lˣ → I_L → C_L`. -/
theorem principalIdele_ideleClass_exact :
    ∀ a : RelativeIdeleGroup K L,
      QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a = 1 ↔
        ∃ p : RelativeIdeleGroup.principalSubgroup K L,
          (RelativeIdeleGroup.principalSubgroup K L).subtype p =
            a :=
  stableSubgroup_quotientMap_exact
    (RelativeIdeleGroup.principalSubgroup K L)

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
/-- The complete short-exactness data for the actual principal-idele
inclusion and idele-class quotient. -/
theorem principalIdele_ideleClass_shortExact :
    (∀ (σ : L ≃ₐ[K] L)
      (p : RelativeIdeleGroup.principalSubgroup K L),
      (RelativeIdeleGroup.principalSubgroup K L).subtype
          (σ • p) =
        σ •
          (RelativeIdeleGroup.principalSubgroup K L).subtype p) ∧
    (∀ (σ : L ≃ₐ[K] L)
      (a : RelativeIdeleGroup K L),
      QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L)
          (σ • a) =
        σ • QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a) ∧
    (∀ a : RelativeIdeleGroup K L,
      QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a = 1 ↔
        ∃ p : RelativeIdeleGroup.principalSubgroup K L,
          (RelativeIdeleGroup.principalSubgroup K L).subtype p =
            a) ∧
    Function.Injective
      (RelativeIdeleGroup.principalSubgroup K L).subtype ∧
    Function.Surjective
      (QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L)) := by
  exact
    ⟨principalIdeleSubtype_equivariant K L,
      ideleClassQuotientMap_equivariant K L,
      principalIdele_ideleClass_exact K L,
      (RelativeIdeleGroup.principalSubgroup K L).subtype_injective,
      QuotientGroup.mk'_surjective
        (RelativeIdeleGroup.principalSubgroup K L)⟩

omit [NumberField L] [IsGalois K L] in
/-- Herbrand-quotient multiplicativity for the actual exact sequence
`1 → Lˣ → I_L → C_L → 1`. -/
theorem relativeIdele_herbrandQuotient_eq_principal_mul_class
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    [Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L))]
    [Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) σ)]
    [Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L))]
    [Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L) σ)]
    [Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L))]
    [Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) σ)] :
    herbrandQuotient
        (G := L ≃ₐ[K] L)
        (A := RelativeIdeleGroup K L) σ =
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A :=
            RelativeIdeleGroup.principalSubgroup K L) σ *
        herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.ClassGroup K L) σ := by
  let q :
      RelativeIdeleGroup K L →*
        RelativeIdeleGroup.ClassGroup K L :=
    QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K L)
  have hqEquivariant :
      ∀ (τ : L ≃ₐ[K] L)
        (a : RelativeIdeleGroup K L),
        q (τ • a) = τ • q a := by
    exact ideleClassQuotientMap_equivariant K L
  have hqExact :
      ∀ a : RelativeIdeleGroup K L,
        q a = 1 ↔
          ∃ p : RelativeIdeleGroup.principalSubgroup K L,
            (RelativeIdeleGroup.principalSubgroup K L).subtype p =
              a := by
    exact principalIdele_ideleClass_exact K L
  have hqSurjective : Function.Surjective q := by
    exact QuotientGroup.mk'_surjective
      (RelativeIdeleGroup.principalSubgroup K L)
  exact
    @herbrandQuotient_multiplicative_of_shortExact
      (L ≃ₐ[K] L)
      (RelativeIdeleGroup.principalSubgroup K L)
      (RelativeIdeleGroup K L)
      (RelativeIdeleGroup.ClassGroup K L)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      (RelativeIdeleGroup.principalSubgroup K L).subtype
      q
      (principalIdeleSubtype_equivariant K L)
      hqEquivariant
      hqExact
      (RelativeIdeleGroup.principalSubgroup K L).subtype_injective
      hqSurjective
      σ hgen
      inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance

omit [NumberField L] [IsGalois K L] in
/-- Once the Herbrand quotients of principal ideles and relative ideles
have been computed, the actual idele-class quotient is automatically
defined and satisfies the multiplicativity identity.  This is the
connection point for the unrestricted local-factor and `S`-unit calculations. -/
theorem ideleClassHerbrandQuotientDefined_of_principal_relative
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    [Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L))]
    [Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) σ)]
    [Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L))]
    [Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L) σ)] :
    ∃ hC :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) σ,
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L) σ =
        herbrandQuotient
            (G := L ≃ₐ[K] L)
            (A :=
              RelativeIdeleGroup.principalSubgroup K L) σ *
          @herbrandQuotient
            (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)
            inferInstance inferInstance inferInstance
            (ideleClassMulDistribMulAction K L)
            σ hC.1 hC.2 := by
  let q :
      RelativeIdeleGroup K L →*
        RelativeIdeleGroup.ClassGroup K L :=
    QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K L)
  have hqEquivariant :
      ∀ (τ : L ≃ₐ[K] L)
        (a : RelativeIdeleGroup K L),
        q (τ • a) = τ • q a :=
    ideleClassQuotientMap_equivariant K L
  have hqExact :
      ∀ a : RelativeIdeleGroup K L,
        q a = 1 ↔
          ∃ p : RelativeIdeleGroup.principalSubgroup K L,
            (RelativeIdeleGroup.principalSubgroup K L).subtype p =
              a :=
    principalIdele_ideleClass_exact K L
  have hqSurjective : Function.Surjective q :=
    QuotientGroup.mk'_surjective
      (RelativeIdeleGroup.principalSubgroup K L)
  exact
    @herbrandQuotient_multiplicative_of_left_middle_defined
      (L ≃ₐ[K] L)
      (RelativeIdeleGroup.principalSubgroup K L)
      (RelativeIdeleGroup K L)
      (RelativeIdeleGroup.ClassGroup K L)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      (RelativeIdeleGroup.principalSubgroup K L).subtype
      q
      (principalIdeleSubtype_equivariant K L)
      hqEquivariant
      hqExact
      (RelativeIdeleGroup.principalSubgroup K L).subtype_injective
      hqSurjective
      σ hgen
      inferInstance inferInstance inferInstance inferInstance

end Actions

end Cohomology
end RelativeIdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Principal
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Principal ideles and their Galois module structure

This module exposes the diagonal embedding and idele class group, identifies
field units with principal relative ideles, and transports low-degree Tate
cohomology across that identification.
-/

noncomputable section

open RelativeIdeleGroup.Cohomology


open LocalClassFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The field-unit group is multiplicatively equivalent to the actual
subgroup of principal relative ideles. -/
noncomputable def fieldUnitsEquivPrincipalIdeles :
    Lˣ ≃*
      RelativeIdeleGroup.principalSubgroup K L :=
  MulEquiv.ofBijective
    (RelativeIdeleGroup.principalIdele K L).rangeRestrict
    ⟨fun _ _ h ↦
        RelativeIdeleGroup.principalIdele_injective K L
          (congrArg Subtype.val h),
      (RelativeIdeleGroup.principalIdele K L).rangeRestrict_surjective⟩

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem fieldUnitsEquivPrincipalIdeles_coe
    (x : Lˣ) :
    ((fieldUnitsEquivPrincipalIdeles K L x :
        RelativeIdeleGroup.principalSubgroup K L) :
      RelativeIdeleGroup K L) =
        RelativeIdeleGroup.principalIdele K L x :=
  rfl

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
/-- The identification of field units with principal ideles is equivariant
for the genuine Galois actions. -/
theorem fieldUnitsEquivPrincipalIdeles_smul
    (σ : L ≃ₐ[K] L) (x : Lˣ) :
    letI :=
      galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      relativeIdeleMulDistribMulAction K L
    letI :=
      principalIdeleMulDistribMulAction K L
    fieldUnitsEquivPrincipalIdeles K L (σ • x) =
      σ • fieldUnitsEquivPrincipalIdeles K L x := by
  let _ :=
    galoisGroupFieldUnitsMulDistribMulAction K L
  let _ :=
    relativeIdeleMulDistribMulAction K L
  let _ :=
    principalIdeleMulDistribMulAction K L
  apply Subtype.ext
  change
    RelativeIdeleGroup.principalIdele K L
        (Units.mapEquiv σ.toMulEquiv x) =
      σ • RelativeIdeleGroup.principalIdele K L x
  exact
    (RelativeIdeleGroup.smul_principalIdele
      K L σ x).symm

/-- Degree-zero Tate cohomology of principal ideles is the actual
degree-zero cohomology of `Lˣ`. -/
noncomputable def fieldUnitsHerbrandH0EquivPrincipalIdeles :
    letI :=
      galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      relativeIdeleMulDistribMulAction K L
    letI :=
      principalIdeleMulDistribMulAction K L
    HerbrandH0 (L ≃ₐ[K] L) Lˣ ≃*
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) := by
  letI :=
    galoisGroupFieldUnitsMulDistribMulAction K L
  letI :=
    relativeIdeleMulDistribMulAction K L
  letI :=
    principalIdeleMulDistribMulAction K L
  exact
    herbrandH0EquivariantMulEquiv
      (fieldUnitsEquivPrincipalIdeles K L)
      (fieldUnitsEquivPrincipalIdeles_smul K L)

/-- Degree-minus-one Tate cohomology of principal ideles is the actual
degree-minus-one cohomology of `Lˣ`. -/
noncomputable def fieldUnitsHerbrandHMinusOneEquivPrincipalIdeles
    (σ : L ≃ₐ[K] L) :
    letI :=
      galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      relativeIdeleMulDistribMulAction K L
    letI :=
      principalIdeleMulDistribMulAction K L
    HerbrandHMinusOne (L ≃ₐ[K] L) Lˣ σ ≃*
      HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) σ := by
  letI :=
    galoisGroupFieldUnitsMulDistribMulAction K L
  letI :=
    relativeIdeleMulDistribMulAction K L
  letI :=
    principalIdeleMulDistribMulAction K L
  exact
    herbrandHMinusOneEquivariantMulEquiv
      (fieldUnitsEquivPrincipalIdeles K L)
      (fieldUnitsEquivPrincipalIdeles_smul K L) σ
omit [NumberField L] [IsGalois K L] in
/-- A defined Herbrand quotient for field units supplies the corresponding
defined quotient for the actual principal-idele subgroup. -/
theorem principalIdelesHerbrandQuotientDefined
    (σ : L ≃ₐ[K] L)
    (h :
      letI :=
        galoisGroupFieldUnitsMulDistribMulAction K L
      HerbrandQuotientDefined
        (L ≃ₐ[K] L) Lˣ σ) :
    letI :=
      relativeIdeleMulDistribMulAction K L
    letI :=
      principalIdeleMulDistribMulAction K L
    HerbrandQuotientDefined
      (L ≃ₐ[K] L)
      (RelativeIdeleGroup.principalSubgroup K L) σ := by
  let _ :=
    galoisGroupFieldUnitsMulDistribMulAction K L
  let _ :=
    relativeIdeleMulDistribMulAction K L
  let _ :=
    principalIdeleMulDistribMulAction K L
  let _ : Finite
      (HerbrandH0 (L ≃ₐ[K] L) Lˣ) :=
    h.1
  let _ : Finite
      (HerbrandHMinusOne
        (L ≃ₐ[K] L) Lˣ σ) :=
    h.2
  exact
    ⟨herbrandH0Finite_of_equivariantMulEquiv
        (fieldUnitsEquivPrincipalIdeles K L)
        (fieldUnitsEquivPrincipalIdeles_smul K L),
      herbrandHMinusOneFinite_of_equivariantMulEquiv
        (fieldUnitsEquivPrincipalIdeles K L)
        (fieldUnitsEquivPrincipalIdeles_smul K L) σ⟩

omit [NumberField L] [IsGalois K L] in
/-- The field-unit and principal-idele Herbrand quotients agree. -/
theorem fieldUnits_herbrandQuotient_eq_principalIdeles
    (σ : L ≃ₐ[K] L)
    (h :
      letI :=
        galoisGroupFieldUnitsMulDistribMulAction K L
      HerbrandQuotientDefined
        (L ≃ₐ[K] L) Lˣ σ) :
    letI _fieldAction :=
      galoisGroupFieldUnitsMulDistribMulAction K L
    letI _relativeAction :=
      relativeIdeleMulDistribMulAction K L
    letI _principalAction :=
      principalIdeleMulDistribMulAction K L
    let hP :=
      principalIdelesHerbrandQuotientDefined
        K L σ h
    @herbrandQuotient
        (L ≃ₐ[K] L) Lˣ _ _ _
        (galoisGroupFieldUnitsMulDistribMulAction K L)
        σ h.1 h.2 =
      @herbrandQuotient
        (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L)
        _ _ _
        (principalIdeleMulDistribMulAction K L)
        σ hP.1 hP.2 := by
  let _ :=
    galoisGroupFieldUnitsMulDistribMulAction K L
  let _ :=
    relativeIdeleMulDistribMulAction K L
  let _ :=
    principalIdeleMulDistribMulAction K L
  let _ : Finite
      (HerbrandH0 (L ≃ₐ[K] L) Lˣ) :=
    h.1
  let _ : Finite
      (HerbrandHMinusOne
        (L ≃ₐ[K] L) Lˣ σ) :=
    h.2
  exact
    herbrandQuotient_eq_of_equivariantMulEquiv
      (fieldUnitsEquivPrincipalIdeles K L)
      (fieldUnitsEquivPrincipalIdeles_smul K L) σ

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.HerbrandExactSequence
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The final cardinal step in the idele-class Herbrand calculation

This file isolates the final cardinality argument in the idele-class Herbrand calculation. The
Herbrand quotients of the supported ideles and of the corresponding
principal ideles have a common nonzero local-degree factor.  Cancelling
that factor in the exact-sequence identity gives

`h(G, C_L) = |G|`.

The degree-zero Tate group is the actual idele-class norm quotient, so
its cardinality, and hence the norm index, is at least `|G| = [L : K]`.
-/

open scoped NumberField
open NumberField

noncomputable section

open RelativeIdeleGroup.Cohomology


open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Finiteness of the two low Tate groups of the actual relative idele
module, with its concrete Galois action. -/
def RelativeIdeleHerbrandQuotientDefined
    (σ : L ≃ₐ[K] L) : Prop :=
  letI := relativeIdeleMulDistribMulAction K L
  HerbrandQuotientDefined
    (L ≃ₐ[K] L) (RelativeIdeleGroup K L) σ

/-- Finiteness of the two low Tate groups of the actual principal-idele
module, with its concrete restricted Galois action. -/
def PrincipalIdeleHerbrandQuotientDefined
    (σ : L ≃ₐ[K] L) : Prop :=
  letI := relativeIdeleMulDistribMulAction K L
  letI := principalIdeleMulDistribMulAction K L
  HerbrandQuotientDefined
    (L ≃ₐ[K] L)
    (RelativeIdeleGroup.principalSubgroup K L) σ

omit [NumberField L] [IsGalois K L] in
/-- Cancellation for the final idele-class Herbrand quotient.  If the relative-idele and
principal-idele Herbrand quotients are respectively `q` and
`q / |G|`, then the idele-class Herbrand quotient is `|G|`.

The hypotheses are phrased on the actual relative idele and principal
idele groups.  The preceding supported-idele calculation supplies these
four finiteness instances and the two displayed values. -/
theorem ideleClass_herbrandQuotient_eq_card_of_relative_principal_values
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hRelativeDefined :
      RelativeIdeleHerbrandQuotientDefined K L σ)
    (hPrincipalDefined :
      PrincipalIdeleHerbrandQuotientDefined K L σ)
    (q : ℚ) (hq : q ≠ 0)
    (hRelative :
      letI := relativeIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L)) :=
        hRelativeDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L) σ) :=
        hRelativeDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L) σ = q)
    (hPrincipal :
      letI := relativeIdeleMulDistribMulAction K L
      letI := principalIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L)) :=
        hPrincipalDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L) σ) :=
        hPrincipalDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.principalSubgroup K L) σ =
        q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) :
    letI := ideleClassMulDistribMulAction K L
    ∃ hC :
        HerbrandQuotientDefined
          (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) σ,
      @herbrandQuotient
          (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)
          _ _ _ _ σ hC.1 hC.2 =
        (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
  let := relativeIdeleMulDistribMulAction K L
  let := principalIdeleMulDistribMulAction K L
  let := ideleClassMulDistribMulAction K L
  let : Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L)) :=
    hRelativeDefined.1
  let : Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup K L) σ) :=
    hRelativeDefined.2
  let : Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L)) :=
    hPrincipalDefined.1
  let : Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) σ) :=
    hPrincipalDefined.2
  obtain ⟨hC, hmul⟩ :=
    ideleClassHerbrandQuotientDefined_of_principal_relative
      K L σ hgen
  have hcard :
      (Fintype.card (L ≃ₐ[K] L) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfactor :
      q / (Fintype.card (L ≃ₐ[K] L) : ℚ) ≠ 0 :=
    div_ne_zero hq hcard
  refine ⟨hC, ?_⟩
  apply mul_left_cancel₀ hfactor
  calc
    (q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) *
          @herbrandQuotient
            (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)
            _ _ _ _ σ hC.1 hC.2 =
        q := by
      rw [← hPrincipal, ← hmul, hRelative]
    _ =
        (q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) *
          (Fintype.card (L ≃ₐ[K] L) : ℚ) := by
      rw [div_mul_cancel₀ q hcard]

omit [NumberField L] in
/-- Norm-index endpoint in group-order form. -/
theorem card_le_ideleClassNorm_index_of_relative_principal_values
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hRelativeDefined :
      RelativeIdeleHerbrandQuotientDefined K L σ)
    (hPrincipalDefined :
      PrincipalIdeleHerbrandQuotientDefined K L σ)
    (q : ℚ) (hq : q ≠ 0)
    (hRelative :
      letI := relativeIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L)) :=
        hRelativeDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L) σ) :=
        hRelativeDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L) σ = q)
    (hPrincipal :
      letI := relativeIdeleMulDistribMulAction K L
      letI := principalIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L)) :=
        hPrincipalDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L) σ) :=
        hPrincipalDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.principalSubgroup K L) σ =
        q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) :
    Fintype.card (L ≃ₐ[K] L) ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index := by
  let := relativeIdeleMulDistribMulAction K L
  let := principalIdeleMulDistribMulAction K L
  let := ideleClassMulDistribMulAction K L
  obtain ⟨hC, hCvalue⟩ :=
    ideleClass_herbrandQuotient_eq_card_of_relative_principal_values
      K L σ hgen hRelativeDefined hPrincipalDefined
        q hq hRelative hPrincipal
  let : Finite
      (HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L)) :=
    hC.1
  let : Finite
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L) σ) :=
    hC.2
  rw [ideleClassNorm_index_eq_herbrandH0_card K L]
  apply
    le_herbrandH0_card_of_herbrandQuotient_eq_nat
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.ClassGroup K L)
      σ (Fintype.card (L ≃ₐ[K] L))
  simpa using hCvalue

omit [NumberField L] in
/-- Norm-index endpoint in extension-degree form. -/
theorem finrank_le_ideleClassNorm_index_of_relative_principal_values
    (σ : L ≃ₐ[K] L)
    (hgen : ∀ τ : L ≃ₐ[K] L,
      τ ∈ Subgroup.zpowers σ)
    (hRelativeDefined :
      RelativeIdeleHerbrandQuotientDefined K L σ)
    (hPrincipalDefined :
      PrincipalIdeleHerbrandQuotientDefined K L σ)
    (q : ℚ) (hq : q ≠ 0)
    (hRelative :
      letI := relativeIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L)) :=
        hRelativeDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup K L) σ) :=
        hRelativeDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup K L) σ = q)
    (hPrincipal :
      letI := relativeIdeleMulDistribMulAction K L
      letI := principalIdeleMulDistribMulAction K L
      letI : Finite
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L)) :=
        hPrincipalDefined.1
      letI : Finite
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup.principalSubgroup K L) σ) :=
        hPrincipalDefined.2
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.principalSubgroup K L) σ =
        q / (Fintype.card (L ≃ₐ[K] L) : ℚ)) :
    Module.finrank K L ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index := by
  simpa only [Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank K L] using
    card_le_ideleClassNorm_index_of_relative_principal_values
      K L σ hgen hRelativeDefined hPrincipalDefined
        q hq hRelative hPrincipal

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.Core
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The ordinary ideal class group as an idele quotient

This file proves that quotienting the idele group by the
ideles integral at every finite place and by the principal ideles gives the
ordinary ideal class group.
-/

open scoped NumberField RestrictedProduct WithZero
open NumberField IsDedekindDomain

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace IdeleGroup

/-- The exponent of a prime in a principal fractional ideal is the additive
form of the corresponding normalized finite-place valuation. -/
theorem count_toPrincipalIdeal (x : Kˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v
        ((toPrincipalIdeal (𝓞 K) K x : FractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      -WithZero.log (v.valuation K (x : K)) := by
  obtain ⟨⟨n, d, hd⟩, hnd⟩ :=
    IsLocalization.surj (nonZeroDivisors (𝓞 K)) (x : K)
  let d' : nonZeroDivisors (𝓞 K) := ⟨d, hd⟩
  have hx :
      (x : K) = IsLocalization.mk' K n d' :=
    IsLocalization.eq_mk'_iff_mul_eq.mpr hnd
  have hn : n ≠ 0 := by
    intro hn
    have : (x : K) = 0 := by
      rw [hx, hn, IsFractionRing.mk'_eq_div, map_zero, zero_div]
    exact x.ne_zero this
  have hspan :
      (toPrincipalIdeal (𝓞 K) K x :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((algebraMap (𝓞 K) K) d)⁻¹ *
          (Ideal.span {n} :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [coe_toPrincipalIdeal, hx,
      FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton,
      IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [FractionalIdeal.count_well_defined K v
      (Units.ne_zero (toPrincipalIdeal (𝓞 K) K x)) hspan,
    hx, v.valuation_of_mk']
  rw [v.intValuation_if_neg hn,
    v.intValuation_if_neg (nonZeroDivisors.coe_ne_zero d')]
  simp [d', sub_eq_add_neg, add_comm]

/-- The fractional ideal map sends a principal idele to the corresponding
principal fractional ideal. -/
@[simp]
theorem fractionalIdeal_principalIdele (x : Kˣ) :
    fractionalIdeal (principalIdele K x) =
      toPrincipalIdeal (𝓞 K) K x := by
  apply FractionalIdealGroup.ext_count
  intro v
  rw [count_toPrincipalIdeal]
  change FractionalIdeal.count K v
      (((FractionalIdealGroup.factorization (K := K))
        (FiniteIdeleGroup.valuationVector
          (principalIdele K x).2) : FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      -WithZero.log (v.valuation K (x : K))
  rw [FractionalIdealGroup.count_factorization]
  change -WithZero.log
      (Valued.v (((principalIdele K x).2 v :
        (v.adicCompletion K)ˣ) : v.adicCompletion K)) =
      -WithZero.log (v.valuation K (x : K))
  rw [show ((((principalIdele K x).2 v :
      (v.adicCompletion K)ˣ) : v.adicCompletion K)) = (x : K) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

theorem classGroup_mk_eq_one_iff
    (I : FractionalIdealGroup K) :
    ClassGroup.mk K I = 1 ↔
      I ∈ (toPrincipalIdeal (𝓞 K) K).range := by
  constructor
  · intro h
    have h' := congrArg (ClassGroup.equiv K) h
    simpa using h'
  · intro h
    apply (ClassGroup.equiv K).injective
    simpa using h

@[simp]
theorem idealClass_principalIdele (x : Kˣ) :
    idealClass (principalIdele K x) = 1 := by
  change ClassGroup.mk K
      (fractionalIdeal (principalIdele K x)) = 1
  rw [fractionalIdeal_principalIdele,
    classGroup_mk_eq_one_iff]
  exact ⟨x, rfl⟩

/-- The subgroup `I_K^{S∞} Kˣ` defining the ordinary ideal class quotient. -/
def ordinaryIdealClassSubgroup : Subgroup (IdeleGroup K) :=
  integralAtFinitePlaces (K := K) ⊔ principalSubgroup K

/-- The kernel of the map from ideles to the ordinary ideal class group is
exactly `I_K^{S∞} Kˣ`. -/
theorem ordinaryIdealClassSubgroup_eq_ker :
    ordinaryIdealClassSubgroup (K := K) =
      (idealClass (K := K)).ker := by
  ext a
  constructor
  · intro ha
    rw [ordinaryIdealClassSubgroup, Subgroup.mem_sup] at ha
    obtain ⟨u, hu, p, hp, rfl⟩ := ha
    obtain ⟨x, rfl⟩ := hp
    have hu' : fractionalIdeal u = 1 := by
      rw [← MonoidHom.mem_ker,
        fractionalIdeal_ker]
      exact hu
    change idealClass (u * principalIdele K x) = 1
    rw [map_mul, idealClass_principalIdele, mul_one]
    change ClassGroup.mk K (fractionalIdeal u) = 1
    rw [hu', map_one]
  · intro ha
    change ClassGroup.mk K (fractionalIdeal a) = 1 at ha
    rw [classGroup_mk_eq_one_iff] at ha
    obtain ⟨x, hx⟩ := ha
    let u : IdeleGroup K := a * (principalIdele K x)⁻¹
    have hu : u ∈ integralAtFinitePlaces (K := K) := by
      rw [← fractionalIdeal_ker, MonoidHom.mem_ker]
      change fractionalIdeal
          (a * (principalIdele K x)⁻¹) = 1
      rw [map_mul, map_inv, fractionalIdeal_principalIdele,
        ← hx, mul_inv_cancel]
    rw [ordinaryIdealClassSubgroup, Subgroup.mem_sup]
    refine ⟨u, hu, principalIdele K x, ⟨x, rfl⟩, ?_⟩
    dsimp [u]
    group

/-- The ordinary ideal class group is the quotient of
the ideles by the ideles integral at all finite places and the principal
ideles. -/
def quotientIntegralSupPrincipalEquiv :
    IdeleGroup K ⧸
        (integralAtFinitePlaces (K := K) ⊔ principalSubgroup K) ≃*
      ClassGroup (𝓞 K) := by
  let h : integralAtFinitePlaces (K := K) ⊔ principalSubgroup K =
      (idealClass (K := K)).ker := by
    simpa [ordinaryIdealClassSubgroup] using
      ordinaryIdealClassSubgroup_eq_ker (K := K)
  exact
    (QuotientGroup.congr
      (integralAtFinitePlaces (K := K) ⊔ principalSubgroup K)
      (idealClass (K := K)).ker (MulEquiv.refl (IdeleGroup K))
      (by simpa using h)).trans
        (quotientIdealClassKernelEquiv (K := K))

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormCore
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The absolute norm of an idele

This file constructs the homomorphism `𝓝 : I_K → ℝ₊ˣ`. At a finite place a uniformizer contributes the norm
of its prime ideal; at infinity we divide by the normalized archimedean
norm.  This is the convention for which principal ideles have norm one.
-/

open scoped NumberField RestrictedProduct NNReal
open NumberField IsDedekindDomain

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

/-- The norm of a unit in a normed field, as a positive real unit. -/
def nnnormUnitHom (F : Type*) [NormedField F] :
    Fˣ →* ℝ≥0ˣ :=
  Units.map (nnnormHom : F →*₀ ℝ≥0).toMonoidHom

@[simp]
theorem nnnormUnitHom_val (F : Type*) [NormedField F] (x : Fˣ) :
    ((nnnormUnitHom F x : ℝ≥0ˣ) : ℝ≥0) = ‖(x : F)‖₊ :=
  rfl

namespace InfiniteIdeleGroup

/-- The product of the normalized norms of all archimedean components. -/
def archimedeanNorm :
    InfiniteIdeleGroup K →* ℝ≥0ˣ where
  toFun a := ∏ w : InfinitePlace K,
    nnnormUnitHom w.Completion (component w a) ^ w.mult
  map_one' := by
    apply Finset.prod_eq_one
    intro w _
    rw [map_one, map_one, one_pow]
  map_mul' a b := by
    simp only [map_mul, Finset.prod_mul_distrib, mul_pow]

@[simp]
theorem archimedeanNorm_apply (a : InfiniteIdeleGroup K) :
    archimedeanNorm a =
      ∏ w : InfinitePlace K,
        nnnormUnitHom w.Completion (component w a) ^ w.mult :=
  rfl

end InfiniteIdeleGroup

namespace FiniteIdeleGroup

/-- The positive real unit given by the absolute norm of a finite prime. -/
def primeNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ≥0ˣ :=
  Units.mk0 (v.asIdeal.absNorm : ℝ≥0)
    (HeightOneSpectrum.absNorm_ne_zero v)

/-- The homomorphism sending an integer exponent to the corresponding
power of the absolute norm of a finite prime. -/
def primeNormPowerHom (v : HeightOneSpectrum (𝓞 K)) :
    Multiplicative ℤ →* ℝ≥0ˣ :=
  MonoidHom.mk' (fun n => primeNorm v ^ n.toAdd)
    fun m n => by simp [zpow_add]

/-- The norm of a finitely supported divisor. -/
def divisorNorm :
    Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ) →* ℝ≥0ˣ :=
  MonoidHom.mk' (fun exps =>
      exps.toAdd.prod fun v n =>
        primeNormPowerHom v (Multiplicative.ofAdd n))
    fun _ _ => Finsupp.prod_hom_add_index
      (fun v => primeNormPowerHom v)

/-- The finite part of the absolute idele norm. -/
def absoluteNorm :
    FiniteIdeleGroup K →* ℝ≥0ˣ :=
  (divisorNorm (K := K)).comp (valuationVector (K := K))

@[simp]
theorem absoluteNorm_apply (a : FiniteIdeleGroup K) :
    absoluteNorm a =
      (valuationVector a).toAdd.prod fun v n =>
        primeNorm v ^ n := by
  rfl

end FiniteIdeleGroup

namespace IdeleGroup

/-- The absolute norm on the idele group. -/
def absoluteNorm :
    IdeleGroup K →* ℝ≥0ˣ :=
  MonoidHom.mk'
    (fun a => FiniteIdeleGroup.absoluteNorm a.2 *
      (InfiniteIdeleGroup.archimedeanNorm a.1)⁻¹)
    fun a b => by
      simp only [map_mul, Prod.fst_mul, Prod.snd_mul, mul_inv_rev]
      ac_rfl

@[simp]
theorem absoluteNorm_apply (a : IdeleGroup K) :
    absoluteNorm a =
      FiniteIdeleGroup.absoluteNorm a.2 *
        (InfiniteIdeleGroup.archimedeanNorm a.1)⁻¹ :=
  rfl

/-- The norm-one ideles. -/
def normOneSubgroup : Subgroup (IdeleGroup K) :=
  (absoluteNorm (K := K)).ker

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalNorm
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The product formula for principal ideles

This file proves that the absolute idele norm is trivial on the diagonal
copy of `Kˣ`, and hence descends to the idele class group.
-/

open scoped NumberField RestrictedProduct NNReal WithZero
open NumberField IsDedekindDomain

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace InfiniteIdeleGroup

/-- The archimedean norm of a principal idele is the absolute field norm. -/
theorem archimedeanNorm_principalIdele (x : Kˣ) :
    ((archimedeanNorm
        (IdeleGroup.principalIdele K x).1 : ℝ≥0ˣ) : ℝ≥0) =
      ⟨|(Algebra.norm ℚ) (x : K)|, abs_nonneg _⟩ := by
  rw [archimedeanNorm_apply]
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val,
    nnnormUnitHom_val]
  apply NNReal.eq
  simp only [NNReal.coe_prod, NNReal.coe_pow, coe_nnnorm]
  change (∏ w : InfinitePlace K,
      ‖((InfiniteIdeleGroup.component w
        (IdeleGroup.principalIdele K x).1 : w.Completionˣ) :
          w.Completion)‖ ^ w.mult) =
      |((Algebra.norm ℚ) (x : K) : ℝ)|
  simp_rw [show ∀ w : InfinitePlace K,
      ((InfiniteIdeleGroup.component w
        (IdeleGroup.principalIdele K x).1 : w.Completionˣ) :
          w.Completion) = (x : K) by
    intro w
    exact IdeleGroup.infiniteComponent_principalIdele x w]
  have hnorm (w : InfinitePlace K) :
      ‖((x : K) : w.Completion)‖ = w (x : K) := by
    change ‖(((WithAbs.equiv w.1).symm (x : K) :
      WithAbs w.1) : w.Completion)‖ = w (x : K)
    rw [InfinitePlace.Completion.norm_coe,
      (WithAbs.equiv w.1).apply_symm_apply]
  simp_rw [hnorm]
  have hproduct :=
    NumberField.prod_abs_eq_one (Units.ne_zero x)
  have hfinite :=
    FinitePlace.prod_eq_inv_abs_norm (Units.ne_zero x)
  rw [hfinite] at hproduct
  have hnorm_ne_zero :
      (Algebra.norm ℚ) (x : K) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (Units.ne_zero x)
  have habs_ne_zero :
      (|(Algebra.norm ℚ) (x : K)| : ℚ) ≠ 0 :=
    abs_ne_zero.mpr hnorm_ne_zero
  have hcast_ne_zero :
      ((|(Algebra.norm ℚ) (x : K)| : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast habs_ne_zero
  have hproduct' :
      (∏ w : InfinitePlace K, w (x : K) ^ w.mult) *
        ((|(Algebra.norm ℚ) (x : K)| : ℚ) : ℝ)⁻¹ = 1 := by
    simpa only [Rat.cast_inv] using hproduct
  have hresult :=
    (mul_inv_eq_one₀ hcast_ne_zero).mp hproduct'
  simpa only [Rat.cast_abs] using hresult

end InfiniteIdeleGroup

namespace FractionalIdealGroup

/-- The positive absolute norm of a nonzero fractional ideal. -/
def absoluteNorm :
    FractionalIdealGroup K →* ℝ≥0ˣ where
  toFun I :=
    Units.mk0
      ⟨(FractionalIdeal.absNorm
          (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ),
        Rat.cast_nonneg.mpr
          (FractionalIdeal.absNorm_nonneg
            (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⟩
      (by
        intro h
        have hr := congrArg (fun z : ℝ≥0 => z.1) h
        change
          ((FractionalIdeal.absNorm
            (I : FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) = 0 at hr
        have hq : FractionalIdeal.absNorm
            (I : FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K) = 0 := by
          exact_mod_cast hr
        exact Units.ne_zero I
          (FractionalIdeal.absNorm_eq_zero_iff.mp hq))
  map_one' := by
    apply Units.ext
    apply NNReal.eq
    change
      ((FractionalIdeal.absNorm
        (1 : FractionalIdeal
          (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) = 1
    rw [FractionalIdeal.absNorm_one]
    norm_num
  map_mul' I J := by
    apply Units.ext
    change
      (⟨(FractionalIdeal.absNorm
          ((I * J : FractionalIdealGroup K) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ),
        Rat.cast_nonneg.mpr
          (FractionalIdeal.absNorm_nonneg
            ((I * J : FractionalIdealGroup K) :
              FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⟩ : ℝ≥0) =
      ⟨(FractionalIdeal.absNorm
          (I : FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K) : ℝ),
        Rat.cast_nonneg.mpr
          (FractionalIdeal.absNorm_nonneg
            (I : FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K))⟩ *
      ⟨(FractionalIdeal.absNorm
          (J : FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K) : ℝ),
        Rat.cast_nonneg.mpr
          (FractionalIdeal.absNorm_nonneg
            (J : FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K))⟩
    apply NNReal.eq
    change
      ((FractionalIdeal.absNorm
        ((I * J : FractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) =
      ((FractionalIdeal.absNorm
        (I : FractionalIdeal
          (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
      ((FractionalIdeal.absNorm
        (J : FractionalIdeal
          (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ)
    norm_cast
    simpa only [Units.val_mul] using
      (map_mul FractionalIdeal.absNorm
        (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
        (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))

@[simp]
theorem absoluteNorm_prime (v : HeightOneSpectrum (𝓞 K)) :
    absoluteNorm (prime v) = FiniteIdeleGroup.primeNorm v := by
  apply Units.ext
  apply NNReal.eq
  change
    ((FractionalIdeal.absNorm
      (v.asIdeal :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) =
      (v.asIdeal.absNorm : ℝ)
  rw [FractionalIdeal.coeIdeal_absNorm]
  norm_cast

/-- The explicit prime-factor norm commutes with the factorization of a
fractional ideal. -/
theorem absoluteNorm_factorization
    (e : Multiplicative
      (HeightOneSpectrum (𝓞 K) →₀ ℤ)) :
    absoluteNorm (factorization e) =
      FiniteIdeleGroup.divisorNorm e := by
  change absoluteNorm
      (e.toAdd.prod fun v n => primePowerHom v
        (Multiplicative.ofAdd n)) =
    e.toAdd.prod fun v n =>
      FiniteIdeleGroup.primeNormPowerHom v
        (Multiplicative.ofAdd n)
  rw [map_finsuppProd]
  apply Finsupp.prod_congr
  intro v hv
  change absoluteNorm (prime v ^ e.toAdd v) =
    FiniteIdeleGroup.primeNorm v ^ e.toAdd v
  rw [map_zpow, absoluteNorm_prime]

/-- The norm of the principal fractional ideal `(x)` is the absolute field
norm of `x`. -/
theorem absoluteNorm_toPrincipalIdeal (x : Kˣ) :
    ((absoluteNorm
      (toPrincipalIdeal (𝓞 K) K x) : ℝ≥0ˣ) : ℝ≥0) =
      ⟨|((Algebra.norm ℚ) (x : K) : ℝ)|, abs_nonneg _⟩ := by
  apply NNReal.eq
  change
    ((FractionalIdeal.absNorm
      ((toPrincipalIdeal (𝓞 K) K x :
        FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) =
      |((Algebra.norm ℚ) (x : K) : ℝ)|
  rw [coe_toPrincipalIdeal,
    FractionalIdeal.absNorm_span_singleton, Rat.cast_abs]

end FractionalIdealGroup

namespace FiniteIdeleGroup

/-- The finite idele norm is the absolute norm of its associated fractional
ideal. -/
theorem absoluteNorm_eq_fractionalIdealAbsoluteNorm
    (a : FiniteIdeleGroup K) :
    absoluteNorm a =
      FractionalIdealGroup.absoluteNorm (fractionalIdeal a) := by
  change divisorNorm (valuationVector a) =
    FractionalIdealGroup.absoluteNorm
      (FractionalIdealGroup.factorization (valuationVector a))
  exact (FractionalIdealGroup.absoluteNorm_factorization
    (valuationVector a)).symm

/-- The finite norm of a principal idele is the absolute field norm. -/
theorem absoluteNorm_principalIdele (x : Kˣ) :
    ((absoluteNorm
      (IdeleGroup.principalIdele K x).2 : ℝ≥0ˣ) : ℝ≥0) =
      ⟨|((Algebra.norm ℚ) (x : K) : ℝ)|, abs_nonneg _⟩ := by
  rw [absoluteNorm_eq_fractionalIdealAbsoluteNorm]
  have h :
      fractionalIdeal (IdeleGroup.principalIdele K x).2 =
        toPrincipalIdeal (𝓞 K) K x :=
    IdeleGroup.fractionalIdeal_principalIdele x
  rw [h, FractionalIdealGroup.absoluteNorm_toPrincipalIdeal]

end FiniteIdeleGroup

namespace IdeleGroup

/-- The finite and archimedean norm factors agree on a principal idele. -/
theorem finite_absoluteNorm_eq_archimedeanNorm_principalIdele
    (x : Kˣ) :
    FiniteIdeleGroup.absoluteNorm (principalIdele K x).2 =
      InfiniteIdeleGroup.archimedeanNorm
        (principalIdele K x).1 := by
  apply Units.ext
  exact (FiniteIdeleGroup.absoluteNorm_principalIdele x).trans
    (InfiniteIdeleGroup.archimedeanNorm_principalIdele x).symm

/-- The number-field product formula in idelic form: every principal idele
has global absolute norm one. -/
@[simp]
theorem absoluteNorm_principalIdele (x : Kˣ) :
    absoluteNorm (principalIdele K x) = 1 := by
  rw [absoluteNorm_apply,
    finite_absoluteNorm_eq_archimedeanNorm_principalIdele]
  exact mul_inv_cancel _

/-- Principal ideles lie in the norm-one subgroup. -/
theorem principalSubgroup_le_normOneSubgroup :
    principalSubgroup K ≤ normOneSubgroup (K := K) := by
  rintro a ⟨x, rfl⟩
  exact absoluteNorm_principalIdele x

end IdeleGroup

namespace IdeleClassGroup

/-- The absolute idele norm descended through `C_K = I_K / Kˣ`. -/
def absoluteNorm :
    IdeleClassGroup K →* ℝ≥0ˣ :=
  QuotientGroup.lift (IdeleGroup.principalSubgroup K)
    (IdeleGroup.absoluteNorm (K := K))
    (IdeleGroup.principalSubgroup_le_normOneSubgroup (K := K))

@[simp]
theorem absoluteNorm_mk (a : IdeleGroup K) :
    absoluteNorm
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a) =
        IdeleGroup.absoluteNorm a :=
  QuotientGroup.lift_mk _ _ _

/-- The norm-one idele classes. -/
def normOneSubgroup : Subgroup (IdeleClassGroup K) :=
  (absoluteNorm (K := K)).ker

/-- Pulling the norm-one idele classes back to the idele group recovers
exactly the norm-one ideles. -/
theorem comap_normOneSubgroup :
    Subgroup.comap
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K))
      (normOneSubgroup (K := K)) =
        IdeleGroup.normOneSubgroup (K := K) := by
  ext a
  change absoluteNorm
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a) = 1 ↔
    IdeleGroup.absoluteNorm a = 1
  rw [absoluteNorm_mk]

@[simp]
theorem mk_mem_normOneSubgroup_iff (a : IdeleGroup K) :
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a ∈
        normOneSubgroup (K := K) ↔
      a ∈ IdeleGroup.normOneSubgroup (K := K) := by
  change absoluteNorm
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a) = 1 ↔
    IdeleGroup.absoluteNorm a = 1
  rw [absoluteNorm_mk]

end IdeleClassGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalTopology
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The topology of the principal ideles

This file proves that the principal ideles form a discrete,
and hence closed, subgroup of the idele group.

The proof uses the same arithmetic separation as the classical argument.
The finite-place condition forces a principal idele into the ring of
integers.  Its infinite component then lies in the Minkowski integer lattice,
whose topology is discrete.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace IdeleGroup

/-- The infinite component of an idele, written in Minkowski space. -/
def infiniteMixedEmbedding (a : IdeleGroup K) :
    NumberField.mixedEmbedding.mixedSpace K :=
  NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K
    (a.1 : NumberField.InfiniteAdeleRing K)

theorem continuous_infiniteMixedEmbedding :
    Continuous (infiniteMixedEmbedding (K := K)) := by
  rw [show infiniteMixedEmbedding (K := K) = fun a =>
      (fun v : {w : InfinitePlace K // w.IsReal} =>
          NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
            v.2 ((a.1 : NumberField.InfiniteAdeleRing K) v),
       fun v : {w : InfinitePlace K // w.IsComplex} =>
          NumberField.InfinitePlace.Completion.extensionEmbedding v.1
            ((a.1 : NumberField.InfiniteAdeleRing K) v)) by
    funext a
    exact NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace_apply K _]
  apply Continuous.prodMk
  · apply continuous_pi
    intro v
    have hcomponent :
        Continuous (fun a : IdeleGroup K =>
          ((a.1 : NumberField.InfiniteAdeleRing K)
            (v : InfinitePlace K))) := by
      exact
        Units.continuous_val.comp
          (infiniteComponentContinuous
            (v : InfinitePlace K)).continuous
    exact
      (NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
        v.2).continuous.comp hcomponent
  · apply continuous_pi
    intro v
    have hcomponent :
        Continuous (fun a : IdeleGroup K =>
          ((a.1 : NumberField.InfiniteAdeleRing K)
            (v : InfinitePlace K))) := by
      exact
        Units.continuous_val.comp
          (infiniteComponentContinuous
            (v : InfinitePlace K)).continuous
    exact
      (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding
        v.1).continuous.comp hcomponent

@[simp]
theorem infiniteMixedEmbedding_principal (x : Kˣ) :
    infiniteMixedEmbedding (principalIdele K x) =
      NumberField.mixedEmbedding K (x : K) := by
  rw [infiniteMixedEmbedding,
    NumberField.InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  rfl

omit [NumberField K] in
theorem mixedEmbedding_one_mem_integerLattice :
    NumberField.mixedEmbedding K (1 : K) ∈
      NumberField.mixedEmbedding.integerLattice K := by
  change _ ∈ LinearMap.range _
  refine ⟨1, ?_⟩
  simp

/-- A principal idele that is a unit at every finite place has infinite
component in the Minkowski integer lattice. -/
theorem principal_infiniteMixedEmbedding_mem_integerLattice
    (x : Kˣ)
    (hx : principalIdele K x ∈
      integralAtFinitePlaces (K := K)) :
    infiniteMixedEmbedding (principalIdele K x) ∈
      NumberField.mixedEmbedding.integerLattice K := by
  have hker :
      fractionalIdeal (principalIdele K x) = 1 := by
    rw [← MonoidHom.mem_ker, fractionalIdeal_ker]
    exact hx
  have hprincipal :
      toPrincipalIdeal (𝓞 K) K x = 1 := by
    rw [← fractionalIdeal_principalIdele]
    exact hker
  have hxmem :
      (x : K) ∈
        (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [← show
      ((toPrincipalIdeal (𝓞 K) K x :
          FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 1 by
          exact congrArg Units.val hprincipal,
      coe_toPrincipalIdeal]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨y, hy⟩ :=
    (FractionalIdeal.mem_one_iff
      (nonZeroDivisors (𝓞 K))).mp hxmem
  rw [infiniteMixedEmbedding_principal]
  change _ ∈ LinearMap.range _
  refine ⟨y, ?_⟩
  change NumberField.mixedEmbedding K
      (algebraMap (𝓞 K) K y) =
    NumberField.mixedEmbedding K (x : K)
  rw [hy]

/-- The principal ideles have the discrete subspace
topology. -/
instance principalSubgroupDiscreteTopology :
    DiscreteTopology (principalSubgroup K) := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  let z : NumberField.mixedEmbedding.integerLattice K :=
    ⟨NumberField.mixedEmbedding K (1 : K),
      mixedEmbedding_one_mem_integerLattice (K := K)⟩
  have hzOpen :
      IsOpen ({z} :
        Set (NumberField.mixedEmbedding.integerLattice K)) :=
    isOpen_discrete _
  rw [isOpen_induced_iff] at hzOpen
  obtain ⟨U, hU, hUeq⟩ := hzOpen
  have hzU :
      (z : NumberField.mixedEmbedding.mixedSpace K) ∈ U := by
    have hz :
        z ∈ Subtype.val ⁻¹' U :=
      hUeq.symm ▸ Set.mem_singleton z
    exact hz
  let V : Set (IdeleGroup K) :=
    (integralAtFinitePlaces (K := K) : Set (IdeleGroup K)) ∩
      infiniteMixedEmbedding ⁻¹' U
  have hIntegralOpen :
      IsOpen
        ((integralAtFinitePlaces (K := K) :
          Subgroup (IdeleGroup K)) : Set (IdeleGroup K)) := by
    have h :=
      isOpen_supportedAt (K := K)
        (∅ : Finset (HeightOneSpectrum (𝓞 K)))
    simpa only [Finset.coe_empty, supportedAt_empty (K := K)] using h
  have hVOpen : IsOpen V :=
    hIntegralOpen.inter
      (hU.preimage continuous_infiniteMixedEmbedding)
  have hpreOpen :
      IsOpen
        (Subtype.val ⁻¹' V :
          Set (principalSubgroup K)) :=
    hVOpen.preimage continuous_subtype_val
  have hpre :
      (Subtype.val ⁻¹' V :
          Set (principalSubgroup K)) = {1} := by
    ext p
    constructor
    · intro hp
      change (p : IdeleGroup K) ∈ V at hp
      obtain ⟨x, hx⟩ := p.property
      have hxIntegral :
          principalIdele K x ∈
            integralAtFinitePlaces (K := K) := by
        rw [hx]
        exact hp.1
      let y : NumberField.mixedEmbedding.integerLattice K :=
        ⟨infiniteMixedEmbedding (principalIdele K x),
          principal_infiniteMixedEmbedding_mem_integerLattice x hxIntegral⟩
      have hyU :
          (y : NumberField.mixedEmbedding.mixedSpace K) ∈ U := by
        change infiniteMixedEmbedding (principalIdele K x) ∈ U
        rw [hx]
        exact hp.2
      have hySingleton : y ∈ ({z} :
          Set (NumberField.mixedEmbedding.integerLattice K)) := by
        rw [← hUeq]
        exact hyU
      have hyz : y = z := Set.mem_singleton_iff.mp hySingleton
      have hmix :
          NumberField.mixedEmbedding K (x : K) =
            NumberField.mixedEmbedding K (1 : K) := by
        simpa [y, z] using congrArg Subtype.val hyz
      have hxOne : x = 1 := by
        apply Units.ext
        exact NumberField.mixedEmbedding_injective K hmix
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      rw [← hx, hxOne, map_one]
      rfl
    · intro hp
      have hpOne : p = 1 := Set.mem_singleton_iff.mp hp
      subst p
      change (1 : IdeleGroup K) ∈ V
      constructor
      · exact (integralAtFinitePlaces (K := K)).one_mem
      · change infiniteMixedEmbedding (1 : IdeleGroup K) ∈ U
        rw [← map_one (principalIdele K),
          infiniteMixedEmbedding_principal]
        exact hzU
  rw [← hpre]
  exact hpreOpen

/-- The principal ideles form a closed subgroup. -/
theorem principalSubgroup_isClosed :
    IsClosed
      ((principalSubgroup K :
        Subgroup (IdeleGroup K)) : Set (IdeleGroup K)) :=
  Subgroup.isClosed_of_discreteTopology

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.NormOneCompact
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Compactness of norm-one idele classes

This module combines local compactness, the logarithmic unit lattice, and the
principal-idele norm formula to prove compactness of the norm-one subgroup of
the idele class group.
-/

open scoped Classical NumberField Pointwise RestrictedProduct NNReal
open NumberField IsDedekindDomain
open NumberField.Units.dirichletUnitTheorem

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace FiniteIdeleGroup

/-- The product of all local integral-unit groups, embedded in the finite
idele group. -/
def integralStructureMap :
    (∀ v : HeightOneSpectrum (𝓞 K),
      (v.adicCompletionIntegers K).units) → FiniteIdeleGroup K :=
  RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum (𝓞 K) ↦ (v.adicCompletion K)ˣ)
    (fun v : HeightOneSpectrum (𝓞 K) ↦
      (v.adicCompletionIntegers K).units)
    Filter.cofinite

theorem range_integralStructureMap :
    Set.range (integralStructureMap (K := K)) =
      (integralSubgroup (K := K) : Set (FiniteIdeleGroup K)) := by
  ext a
  constructor
  · rintro ⟨u, rfl⟩ v
    exact (u v).property
  · intro ha
    let u : ∀ v : HeightOneSpectrum (𝓞 K),
        (v.adicCompletionIntegers K).units :=
      fun v ↦ ⟨a v, ha v⟩
    exact ⟨u, rfl⟩

/-- The everywhere integral finite ideles form a compact group. -/
theorem isCompact_integralSubgroup :
    IsCompact
      ((integralSubgroup (K := K) :
        Subgroup (FiniteIdeleGroup K)) : Set (FiniteIdeleGroup K)) := by
  have hlocal :
      ∀ v : HeightOneSpectrum (𝓞 K),
        CompactSpace (v.adicCompletionIntegers K).units := by
    intro v
    exact isCompact_iff_compactSpace.mp
      (isCompact_finiteLocalUnits K v)
  let (v : HeightOneSpectrum (𝓞 K)) :
      CompactSpace (v.adicCompletionIntegers K).units :=
    hlocal v
  have hdomain :
      IsCompact
        (Set.univ : Set (∀ v : HeightOneSpectrum (𝓞 K),
          (v.adicCompletionIntegers K).units)) :=
    isCompact_univ
  rw [← range_integralStructureMap (K := K)]
  unfold integralStructureMap
  simpa only [Set.image_univ] using
    hdomain.image
      (RestrictedProduct.isEmbedding_structureMap.continuous :
        Continuous (integralStructureMap (K := K)))

end FiniteIdeleGroup

namespace InfiniteIdeleGroup

/-- A compact annulus in one archimedean local multiplicative group. -/
def localAnnulus (w : InfinitePlace K) (B : ℝ) :
    Set w.Completionˣ :=
  {x | Real.exp (-B) ≤ ‖(x : w.Completion)‖ ∧
    ‖(x : w.Completion)‖ ≤ Real.exp B}

omit [NumberField K] in
theorem isCompact_localAnnulus (w : InfinitePlace K) (B : ℝ) :
    IsCompact (localAnnulus w B) := by
  have hnorm_two : ‖(2 : w.Completion)‖ = 2 := by
    calc
      ‖(2 : w.Completion)‖ =
          ‖NumberField.InfinitePlace.Completion.extensionEmbedding w
            (2 : w.Completion)‖ :=
        (Isometry.norm_map_of_map_zero
          (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w)
          (map_zero _) _).symm
      _ = 2 := by
        rw [map_ofNat]
        norm_num
  let : NontriviallyNormedField w.Completion :=
    NontriviallyNormedField.ofNormNeOne
      ⟨2, by
        intro h
        have hz : ‖(2 : w.Completion)‖ = 0 := by rw [h, norm_zero]
        rw [hnorm_two] at hz
        norm_num at hz,
       by rw [hnorm_two]; norm_num⟩
  let : ProperSpace w.Completion :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace
      w.Completion
  let A : Set w.Completion :=
    {x | Real.exp (-B) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp B}
  have hAclosed : IsClosed A := by
    change IsClosed
      ((fun x : w.Completion ↦ ‖x‖) ⁻¹'
        Set.Icc (Real.exp (-B)) (Real.exp B))
    exact isClosed_Icc.preimage continuous_norm
  have hAbounded : Bornology.IsBounded A := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨Real.exp B, fun x hx ↦ hx.2⟩
  have hAcompact : IsCompact A :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hAclosed, hAbounded⟩
  have hArange : A ⊆ Set.range (Units.val : w.Completionˣ → w.Completion) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      have hnonpos : Real.exp (-B) ≤ 0 := by
        simpa using hx.1
      exact (not_lt_of_ge hnonpos) (Real.exp_pos (-B))
    exact ⟨Units.mk0 x hx0, rfl⟩
  change IsCompact (Units.val ⁻¹' A)
  exact
    (Units.isEmbedding_val₀.isInducing.isCompact_preimage_iff hArange).mpr
      hAcompact

/-- A compact product of local archimedean annuli. -/
def annulus (B : ℝ) : Set (InfiniteIdeleGroup K) :=
  ContinuousMulEquiv.piUnits.symm ''
    Set.univ.pi (fun w : InfinitePlace K ↦ localAnnulus w B)

omit [NumberField K] in
theorem isCompact_annulus (B : ℝ) :
    IsCompact (annulus (K := K) B) := by
  apply IsCompact.image
  · exact isCompact_univ_pi fun w ↦ isCompact_localAnnulus w B
  · exact ContinuousMulEquiv.piUnits.symm.continuous

omit [NumberField K] in
theorem mem_annulus_iff (a : InfiniteIdeleGroup K) (B : ℝ) :
    a ∈ annulus (K := K) B ↔
      ∀ w : InfinitePlace K,
        Real.exp (-B) ≤
            ‖((component w a : w.Completionˣ) : w.Completion)‖ ∧
          ‖((component w a : w.Completionˣ) : w.Completion)‖ ≤
            Real.exp B := by
  constructor
  · rintro ⟨u, hu, rfl⟩ w
    change Real.exp (-B) ≤ ‖(u w : w.Completion)‖ ∧
      ‖(u w : w.Completion)‖ ≤ Real.exp B
    exact hu w (Set.mem_univ w)
  · intro ha
    refine ⟨ContinuousMulEquiv.piUnits a, ?_, ?_⟩
    · intro w _
      exact ha w
    · exact ContinuousMulEquiv.piUnits.symm_apply_apply a

/-- The archimedean norm is continuous. -/
theorem continuous_archimedeanNorm :
    Continuous (archimedeanNorm (K := K)) := by
  classical
  rw [show (archimedeanNorm (K := K) :
      InfiniteIdeleGroup K → ℝ≥0ˣ) =
      fun a ↦ ∏ w : InfinitePlace K,
        nnnormUnitHom w.Completion (component w a) ^ w.mult by
    rfl]
  apply continuous_finsetProd
  intro w _
  apply Continuous.pow
  exact (continuous_nnnorm.units_map _).comp
    ((continuous_apply w).comp
      ContinuousMulEquiv.piUnits.continuous)

/-- The logarithms of the normalized archimedean absolute values, with the
distinguished place omitted as in Dirichlet's unit theorem. -/
def logNorm (a : InfiniteIdeleGroup K) :
    logSpace K :=
  fun w ↦ w.1.mult *
    Real.log ‖((component w.1 a : w.1.Completionˣ) : w.1.Completion)‖

@[simp]
theorem logNorm_mul (a b : InfiniteIdeleGroup K) :
    logNorm (a * b) = logNorm a + logNorm b := by
  ext w
  have ha :
      ‖((component w.1 a : w.1.Completionˣ) :
        w.1.Completion)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (component w.1 a).ne_zero
  have hb :
      ‖((component w.1 b : w.1.Completionˣ) :
        w.1.Completion)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (component w.1 b).ne_zero
  simp only [logNorm, Pi.add_apply, map_mul, Units.val_mul, norm_mul,
    Real.log_mul ha hb, mul_add]

/-- Ring-of-integers units, viewed as units of the number field. -/
def ringUnitToFieldUnit :
    (𝓞 K)ˣ →* Kˣ :=
  Units.map (algebraMap (𝓞 K) K)

theorem norm_infiniteComponent_principalIdele (x : Kˣ)
    (w : InfinitePlace K) :
    ‖((component w (IdeleGroup.principalIdele K x).1 :
        w.Completionˣ) : w.Completion)‖ =
      w (x : K) := by
  change ‖((IdeleGroup.infiniteComponent w (IdeleGroup.principalIdele K x) :
    w.Completionˣ) : w.Completion)‖ = w (x : K)
  rw [IdeleGroup.infiniteComponent_principalIdele,
    NumberField.InfinitePlace.Completion.norm_coe] <;> rfl

/-- On an algebraic integer unit, the archimedean idele log is exactly
Dirichlet's logarithmic embedding. -/
theorem logNorm_principalRingUnit (u : (𝓞 K)ˣ) :
    logNorm (IdeleGroup.principalIdele K
        (ringUnitToFieldUnit (K := K) u)).1 =
      NumberField.Units.logEmbedding K (Additive.ofMul u) := by
  ext w
  rw [logNorm, logEmbedding_component,
    norm_infiniteComponent_principalIdele]
  rfl

theorem logNorm_component_le {r : ℝ} (a : InfiniteIdeleGroup K)
    (h : ‖logNorm a‖ ≤ r)
    (w : {w : InfinitePlace K //
      w ≠ w₀ (K := K)}) :
    |logNorm a w| ≤ r := by
  simpa only [Real.norm_eq_abs] using
    (norm_le_pi_norm (logNorm a) w).trans h

/-- If the total archimedean norm is one, the omitted logarithmic coordinate
is the negative sum of all the other coordinates. -/
theorem sum_logNorm_eq_neg_distinguished
    (a : InfiniteIdeleGroup K)
    (ha : archimedeanNorm a = 1) :
    ∑ w, logNorm a w =
      -(w₀ (K := K)).mult *
        Real.log
          ‖((component (w₀ (K := K)) a :
              (w₀ (K := K)).Completionˣ) :
            (w₀ (K := K)).Completion)‖ := by
  have hprod :
      ∏ w : InfinitePlace K,
          ‖((component w a : w.Completionˣ) : w.Completion)‖ ^ w.mult =
        1 := by
    have h := congrArg
      (fun z : ℝ≥0ˣ ↦ (((z : ℝ≥0) : ℝ))) ha
    simpa only [archimedeanNorm_apply, Units.coe_prod,
      Units.val_pow_eq_pow_val, nnnormUnitHom_val, NNReal.coe_prod,
      NNReal.coe_pow, coe_nnnorm, Units.val_one, NNReal.coe_one] using h
  have hsum :
      ∑ w : InfinitePlace K,
          w.mult *
            Real.log
              ‖((component w a : w.Completionˣ) :
                w.Completion)‖ = 0 := by
    calc
      ∑ w : InfinitePlace K,
          w.mult *
            Real.log
              ‖((component w a : w.Completionˣ) :
                w.Completion)‖ =
          Real.log
            (∏ w : InfinitePlace K,
              ‖((component w a : w.Completionˣ) :
                w.Completion)‖ ^ w.mult) := by
              rw [Real.log_prod]
              · apply Finset.sum_congr rfl
                intro w _
                rw [Real.log_pow]
              · intro w _
                exact pow_ne_zero _ <|
                  norm_ne_zero_iff.mpr (component w a).ne_zero
      _ = 0 := by rw [hprod, Real.log_one]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ (K := K))] at hsum
  have hsum' :
      (∑ w : {w : InfinitePlace K // w ≠ w₀ (K := K)},
          w.1.mult *
            Real.log
              ‖((component w.1 a : w.1.Completionˣ) :
                w.1.Completion)‖) =
        -(w₀ (K := K)).mult *
          Real.log
            ‖((component (w₀ (K := K)) a :
                (w₀ (K := K)).Completionˣ) :
              (w₀ (K := K)).Completion)‖ := by
    simpa only [neg_mul] using
      (eq_neg_of_add_eq_zero_right hsum)
  simpa only [logNorm] using hsum'

/-- A norm bound in the logarithmic space bounds every local logarithm.
The harmless factor `#S∞` also covers the omitted coordinate. -/
theorem abs_log_norm_component_le
    {r : ℝ} (hr : 0 ≤ r) (a : InfiniteIdeleGroup K)
    (hlog : ‖logNorm a‖ ≤ r)
    (hnorm : archimedeanNorm a = 1)
    (w : InfinitePlace K) :
    |Real.log
        ‖((component w a : w.Completionˣ) : w.Completion)‖| ≤
      (Fintype.card (InfinitePlace K) : ℝ) * r := by
  have hmult :
      ∀ x : ℝ, 0 ≤ x → x ≤ w.mult * x := by
    intro x hx
    nth_rw 1 [← one_mul x]
    refine mul_le_mul ?_ le_rfl hx ?_
    all_goals
      rw [NumberField.InfinitePlace.mult]
      split_ifs <;> norm_num
  by_cases hw : w = w₀ (K := K)
  · have h := congrArg (‖·‖)
      (sum_logNorm_eq_neg_distinguished a hnorm).symm
    replace h := (le_of_eq h).trans (norm_sum_le _ _)
    simp_rw [norm_mul, norm_neg, Real.norm_eq_abs, Nat.abs_cast] at h
    refine (le_trans ?_ h).trans ?_
    · rw [← hw]
      exact hmult _ (abs_nonneg _)
    · refine (Finset.sum_le_card_nsmul _ _ _
          (fun v _ ↦ logNorm_component_le a hlog v)).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hr
      exact_mod_cast
        (Fintype.card_subtype_le
          (fun w : InfinitePlace K ↦ w ≠ w₀ (K := K)))
  · have h := logNorm_component_le a hlog ⟨w, hw⟩
    rw [logNorm, abs_mul, Nat.abs_cast] at h
    refine (le_trans ?_ h).trans ?_
    · exact hmult _ (abs_nonneg _)
    · nth_rw 1 [← one_mul r]
      exact mul_le_mul
        (Nat.one_le_cast.mpr Fintype.card_pos)
        le_rfl hr (Nat.cast_nonneg _)

/-- Exponentiating the preceding logarithmic estimate gives a compact
annulus containing the idele. -/
theorem mem_annulus_of_logNorm_le
    {r : ℝ} (hr : 0 ≤ r) (a : InfiniteIdeleGroup K)
    (hlog : ‖logNorm a‖ ≤ r)
    (hnorm : archimedeanNorm a = 1) :
    a ∈ annulus (K := K)
      ((Fintype.card (InfinitePlace K) : ℝ) * r) := by
  rw [mem_annulus_iff]
  intro w
  let B := (Fintype.card (InfinitePlace K) : ℝ) * r
  have h :=
    abs_log_norm_component_le hr a hlog hnorm w
  have hnpos :
      0 <
        ‖((component w a : w.Completionˣ) :
          w.Completion)‖ :=
    norm_pos_iff.mpr (component w a).ne_zero
  have habs :
      -B ≤
          Real.log
            ‖((component w a : w.Completionˣ) :
              w.Completion)‖ ∧
        Real.log
            ‖((component w a : w.Completionˣ) :
              w.Completion)‖ ≤ B := by
    simpa only [B] using (abs_le.mp h)
  constructor
  · calc
      Real.exp (-B) ≤
          Real.exp
            (Real.log
              ‖((component w a : w.Completionˣ) :
                w.Completion)‖) :=
        Real.exp_le_exp.mpr habs.1
      _ = ‖((component w a : w.Completionˣ) :
            w.Completion)‖ :=
        Real.exp_log hnpos
  · calc
      ‖((component w a : w.Completionˣ) :
          w.Completion)‖ =
          Real.exp
            (Real.log
              ‖((component w a : w.Completionˣ) :
                w.Completion)‖) :=
        (Real.exp_log hnpos).symm
      _ ≤ Real.exp B := Real.exp_le_exp.mpr habs.2

/-- A real basis obtained from the full unit lattice. -/
 def unitLatticeRealBasis :
    Module.Basis
      (Module.Free.ChooseBasisIndex ℤ
        (NumberField.Units.unitLattice K))
      ℝ (logSpace K) :=
  (Module.Free.chooseBasis ℤ
    (NumberField.Units.unitLattice K)).ofZLatticeBasis
      ℝ (NumberField.Units.unitLattice K)

/-- An explicit uniform logarithmic bound for representatives modulo the
ordinary unit lattice. -/
def logFundamentalBound : ℝ :=
  ∑ i, ‖unitLatticeRealBasis (K := K) i‖

theorem logFundamentalBound_nonneg :
    0 ≤ logFundamentalBound (K := K) :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every archimedean idele can be multiplied by an algebraic integer unit
so that its logarithmic vector lies in a fixed bounded fundamental
parallelepiped. -/
theorem exists_ringUnit_logNorm_le (a : InfiniteIdeleGroup K) :
    ∃ u : (𝓞 K)ˣ,
      ‖logNorm
          (a * (IdeleGroup.principalIdele K
            (ringUnitToFieldUnit (K := K) u)).1)‖ ≤
        logFundamentalBound (K := K) := by
  let b := unitLatticeRealBasis (K := K)
  let f := ZSpan.floor b (logNorm a)
  have hf :
      (f : logSpace K) ∈ NumberField.Units.unitLattice K := by
    have hspan :
        Submodule.span ℤ (Set.range (b :
          Module.Free.ChooseBasisIndex ℤ
              (NumberField.Units.unitLattice K) →
            logSpace K)) =
          NumberField.Units.unitLattice K := by
      dsimp [b, unitLatticeRealBasis]
      exact (Module.Free.chooseBasis ℤ
        (NumberField.Units.unitLattice K)).ofZLatticeBasis_span
          ℝ (NumberField.Units.unitLattice K)
    exact hspan.le f.property
  change (f : logSpace K) ∈
      Submodule.map
        (NumberField.Units.logEmbedding K).toIntLinearMap ⊤ at hf
  obtain ⟨u, -, hu⟩ := hf
  refine ⟨u.toMul⁻¹, ?_⟩
  have hinv :
      NumberField.Units.logEmbedding K
          (Additive.ofMul u.toMul⁻¹) =
        -(f : logSpace K) := by
    calc
      NumberField.Units.logEmbedding K
          (Additive.ofMul u.toMul⁻¹) =
          -NumberField.Units.logEmbedding K u := by
            rw [← map_neg]
            rfl
      _ = -(f : logSpace K) := congrArg Neg.neg hu
  rw [logNorm_mul, logNorm_principalRingUnit, hinv,
    ← sub_eq_add_neg, ← ZSpan.fract_apply]
  exact ZSpan.norm_fract_le b (logNorm a)

end InfiniteIdeleGroup

namespace IdeleGroup

/-- A principal idele coming from a unit of the ring of integers is integral
at every finite place. -/
theorem principalRingUnit_mem_integralAtFinitePlaces
    (u : (𝓞 K)ˣ) :
    principalIdele K
        (InfiniteIdeleGroup.ringUnitToFieldUnit (K := K) u) ∈
      integralAtFinitePlaces (K := K) := by
  rw [← fractionalIdeal_ker, MonoidHom.mem_ker,
    fractionalIdeal_principalIdele]
  apply Units.ext
  rw [coe_toPrincipalIdeal]
  change
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
        (algebraMap (𝓞 K) K (u : 𝓞 K)) =
      (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  rw [← FractionalIdeal.coeIdeal_span_singleton,
    Ideal.span_singleton_eq_top.mpr u.isUnit,
    FractionalIdeal.coeIdeal_top]

theorem finite_absoluteNorm_eq_one_of_integral
    (a : FiniteIdeleGroup K)
    (ha : a ∈ FiniteIdeleGroup.integralSubgroup (K := K)) :
    FiniteIdeleGroup.absoluteNorm a = 1 := by
  rw [FiniteIdeleGroup.absoluteNorm_eq_fractionalIdealAbsoluteNorm]
  have hfrac :
      FiniteIdeleGroup.fractionalIdeal a = 1 := by
    rw [← MonoidHom.mem_ker,
      FiniteIdeleGroup.fractionalIdeal_ker]
    exact ha
  rw [hfrac, map_one]

/-- For an idele which is integral at all finite places, the global norm-one
condition is exactly the archimedean norm-one condition. -/
theorem archimedeanNorm_eq_one_of_normOne_integral
    (a : IdeleGroup K)
    (hnorm : a ∈ normOneSubgroup (K := K))
    (hintegral :
      a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)) :
    InfiniteIdeleGroup.archimedeanNorm a.1 = 1 := by
  have hfin :=
    finite_absoluteNorm_eq_one_of_integral a.2 hintegral
  change absoluteNorm a = 1 at hnorm
  rw [absoluteNorm_apply, hfin, one_mul] at hnorm
  exact inv_eq_one.mp hnorm

/-- The fixed compact set of norm-one ideles which are integral at every
finite place and logarithmically reduced modulo the ordinary units. -/
def compactIntegralNormOneSet : Set (IdeleGroup K) :=
  (InfiniteIdeleGroup.annulus (K := K)
      ((Fintype.card (InfinitePlace K) : ℝ) *
        InfiniteIdeleGroup.logFundamentalBound (K := K)) ×ˢ
    (FiniteIdeleGroup.integralSubgroup (K := K) :
      Set (FiniteIdeleGroup K))) ∩
  {a | InfiniteIdeleGroup.archimedeanNorm a.1 = 1}

theorem isCompact_compactIntegralNormOneSet :
    IsCompact (compactIntegralNormOneSet (K := K)) := by
  apply IsCompact.inter_right
  · exact
      (InfiniteIdeleGroup.isCompact_annulus
        ((Fintype.card (InfinitePlace K) : ℝ) *
          InfiniteIdeleGroup.logFundamentalBound (K := K))).prod
        (FiniteIdeleGroup.isCompact_integralSubgroup (K := K))
  · exact isClosed_singleton.preimage
      (InfiniteIdeleGroup.continuous_archimedeanNorm.comp continuous_fst)

theorem mem_compactIntegralNormOneSet_iff (a : IdeleGroup K) :
    a ∈ compactIntegralNormOneSet (K := K) ↔
      a.1 ∈ InfiniteIdeleGroup.annulus (K := K)
          ((Fintype.card (InfinitePlace K) : ℝ) *
            InfiniteIdeleGroup.logFundamentalBound (K := K)) ∧
        a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K) ∧
        InfiniteIdeleGroup.archimedeanNorm a.1 = 1 := by
  change
    ((a.1 ∈ InfiniteIdeleGroup.annulus (K := K)
          ((Fintype.card (InfinitePlace K) : ℝ) *
            InfiniteIdeleGroup.logFundamentalBound (K := K)) ∧
        a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)) ∧
      InfiniteIdeleGroup.archimedeanNorm a.1 = 1) ↔ _
  tauto

/-- A norm-one idele integral at every finite place is principal-equivalent
to an element of the fixed compact representative set. -/
theorem exists_compactIntegralNormOneSet_representative
    (a : IdeleGroup K)
    (hnorm : a ∈ normOneSubgroup (K := K))
    (hintegral :
      a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)) :
    ∃ b ∈ compactIntegralNormOneSet (K := K),
      QuotientGroup.mk' (principalSubgroup K) b =
        QuotientGroup.mk' (principalSubgroup K) a := by
  obtain ⟨u, hu⟩ :=
    InfiniteIdeleGroup.exists_ringUnit_logNorm_le a.1
  let p : IdeleGroup K :=
    principalIdele K
      (InfiniteIdeleGroup.ringUnitToFieldUnit (K := K) u)
  let b : IdeleGroup K := a * p
  have hpIntegral :
      p ∈ integralAtFinitePlaces (K := K) := by
    exact principalRingUnit_mem_integralAtFinitePlaces u
  have hbIntegral :
      b.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K) := by
    exact (integralAtFinitePlaces (K := K)).mul_mem hintegral
      hpIntegral
  have hpNorm :
      p ∈ normOneSubgroup (K := K) := by
    exact principalSubgroup_le_normOneSubgroup
      ⟨InfiniteIdeleGroup.ringUnitToFieldUnit (K := K) u, rfl⟩
  have hbNorm :
      b ∈ normOneSubgroup (K := K) :=
    (normOneSubgroup (K := K)).mul_mem hnorm hpNorm
  have hbArch :
      InfiniteIdeleGroup.archimedeanNorm b.1 = 1 :=
    archimedeanNorm_eq_one_of_normOne_integral b hbNorm hbIntegral
  have hbLog :
      ‖InfiniteIdeleGroup.logNorm b.1‖ ≤
        InfiniteIdeleGroup.logFundamentalBound (K := K) := by
    exact hu
  have hbAnnulus :
      b.1 ∈ InfiniteIdeleGroup.annulus (K := K)
        ((Fintype.card (InfinitePlace K) : ℝ) *
          InfiniteIdeleGroup.logFundamentalBound (K := K)) :=
    InfiniteIdeleGroup.mem_annulus_of_logNorm_le
      InfiniteIdeleGroup.logFundamentalBound_nonneg b.1 hbLog hbArch
  refine ⟨b,
    (mem_compactIntegralNormOneSet_iff b).mpr
      ⟨hbAnnulus, hbIntegral, hbArch⟩, ?_⟩
  change
    (QuotientGroup.mk' (principalSubgroup K)) (a * p) =
      (QuotientGroup.mk' (principalSubgroup K)) a
  rw [map_mul]
  have hpOne :
      QuotientGroup.mk' (principalSubgroup K) p = 1 := by
    apply (QuotientGroup.eq_one_iff p).mpr
    exact
      ⟨InfiniteIdeleGroup.ringUnitToFieldUnit (K := K) u, rfl⟩
  rw [hpOne]
  exact mul_one
    (QuotientGroup.mk' (principalSubgroup K) a)

/-- For every ordinary ideal class which occurs on a norm-one idele, choose
one such representative; use `1` for the (irrelevant) remaining classes. -/
 def normOneIdealClassRepresentative
    (c : ClassGroup (𝓞 K)) : IdeleGroup K :=
  if h : ∃ a : IdeleGroup K,
      a ∈ normOneSubgroup (K := K) ∧ idealClass a = c then
    Classical.choose h
  else
    1

private theorem normOneIdealClassRepresentative_mem
    (c : ClassGroup (𝓞 K)) :
    normOneIdealClassRepresentative (K := K) c ∈
      normOneSubgroup (K := K) := by
  rw [normOneIdealClassRepresentative]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact (normOneSubgroup (K := K)).one_mem

private theorem idealClass_normOneIdealClassRepresentative
    (c : ClassGroup (𝓞 K))
    (h : ∃ a : IdeleGroup K,
      a ∈ normOneSubgroup (K := K) ∧ idealClass a = c) :
    idealClass (normOneIdealClassRepresentative (K := K) c) = c := by
  rw [normOneIdealClassRepresentative, dite_eq_left h]
  exact (Classical.choose_spec h).2

/-- The finite set of chosen norm-one representatives of ordinary ideal
classes. -/
def normOneIdealClassRepresentativeSet : Set (IdeleGroup K) :=
  Set.range (normOneIdealClassRepresentative (K := K))

theorem isCompact_normOneIdealClassRepresentativeSet :
    IsCompact (normOneIdealClassRepresentativeSet (K := K)) := by
  apply Set.Finite.isCompact
  exact Set.finite_range _

theorem normOneIdealClassRepresentativeSet_subset_normOne :
    normOneIdealClassRepresentativeSet (K := K) ⊆
      (normOneSubgroup (K := K) : Set (IdeleGroup K)) := by
  rintro _ ⟨c, rfl⟩
  exact normOneIdealClassRepresentative_mem c

/-- Remove the ordinary ideal class of a norm-one idele.  The result is
integral at every finite place, and multiplying back by the chosen
representative recovers the original idele class. -/
theorem exists_integral_normOne_reduction
    (a : IdeleGroup K)
    (ha : a ∈ normOneSubgroup (K := K)) :
    ∃ b : IdeleGroup K,
      b.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K) ∧
      b ∈ normOneSubgroup (K := K) ∧
      QuotientGroup.mk' (principalSubgroup K)
          (b * normOneIdealClassRepresentative
            (K := K) (idealClass a)) =
        QuotientGroup.mk' (principalSubgroup K) a := by
  let r :=
    normOneIdealClassRepresentative (K := K) (idealClass a)
  have hrNorm : r ∈ normOneSubgroup (K := K) :=
    normOneIdealClassRepresentative_mem (idealClass a)
  have hrClass : idealClass r = idealClass a :=
    idealClass_normOneIdealClassRepresentative
      (idealClass a) ⟨a, ha, rfl⟩
  let d : IdeleGroup K := a * r⁻¹
  have hdClass : idealClass d = 1 := by
    dsimp [d]
    rw [map_mul, map_inv, hrClass]
    exact mul_inv_cancel _
  have hdPrincipal :
      fractionalIdeal d ∈
        (toPrincipalIdeal (𝓞 K) K).range := by
    change ClassGroup.mk K (fractionalIdeal d) = 1 at hdClass
    exact (classGroup_mk_eq_one_iff (fractionalIdeal d)).mp hdClass
  obtain ⟨x, hx⟩ := hdPrincipal
  let p : IdeleGroup K := principalIdele K x
  let b : IdeleGroup K := d * p⁻¹
  have hbIntegral :
      b.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K) := by
    change b ∈ integralAtFinitePlaces (K := K)
    rw [← fractionalIdeal_ker, MonoidHom.mem_ker]
    dsimp [b, p]
    rw [map_mul, map_inv, fractionalIdeal_principalIdele,
      hx, mul_inv_cancel]
  have hdNorm :
      d ∈ normOneSubgroup (K := K) :=
    (normOneSubgroup (K := K)).mul_mem ha
      ((normOneSubgroup (K := K)).inv_mem hrNorm)
  have hpNorm :
      p ∈ normOneSubgroup (K := K) :=
    principalSubgroup_le_normOneSubgroup ⟨x, rfl⟩
  have hbNorm :
      b ∈ normOneSubgroup (K := K) :=
    (normOneSubgroup (K := K)).mul_mem hdNorm
      ((normOneSubgroup (K := K)).inv_mem hpNorm)
  refine ⟨b, hbIntegral, hbNorm, ?_⟩
  apply QuotientGroup.eq_iff_div_mem.mpr
  change b * r * a⁻¹ ∈ principalSubgroup K
  refine ⟨x⁻¹, ?_⟩
  dsimp [b, d, p]
  rw [map_inv]
  symm
  calc
    a * r⁻¹ * (principalIdele K x)⁻¹ * r * a⁻¹ =
        (a * a⁻¹) * (r⁻¹ * r) * (principalIdele K x)⁻¹ := by
      ac_rfl
    _ = (principalIdele K x)⁻¹ := by simp

/-- A compact set of ideles meeting every norm-one idele class. -/
def compactNormOneClassCover : Set (IdeleGroup K) :=
  compactIntegralNormOneSet (K := K) *
    normOneIdealClassRepresentativeSet (K := K)

theorem isCompact_compactNormOneClassCover :
    IsCompact (compactNormOneClassCover (K := K)) :=
  by
    simpa [compactNormOneClassCover] using
      (isCompact_compactIntegralNormOneSet (K := K)).mul
        (isCompact_normOneIdealClassRepresentativeSet (K := K))

theorem compactIntegralNormOneSet_subset_normOne :
    compactIntegralNormOneSet (K := K) ⊆
      (normOneSubgroup (K := K) : Set (IdeleGroup K)) := by
  intro a ha
  rw [mem_compactIntegralNormOneSet_iff] at ha
  have hfin :=
    finite_absoluteNorm_eq_one_of_integral a.2 ha.2.1
  change absoluteNorm a = 1
  rw [absoluteNorm_apply, hfin, ha.2.2, inv_one, mul_one]

theorem compactNormOneClassCover_subset_normOne :
    compactNormOneClassCover (K := K) ⊆
      (normOneSubgroup (K := K) : Set (IdeleGroup K)) := by
  rintro z ⟨b, hb, r, hr, rfl⟩
  exact (normOneSubgroup (K := K)).mul_mem
    (compactIntegralNormOneSet_subset_normOne hb)
    (normOneIdealClassRepresentativeSet_subset_normOne hr)

end IdeleGroup

namespace IdeleClassGroup

/-- The image of the compact idele cover is exactly the group of norm-one
idele classes. -/
theorem image_compactNormOneClassCover :
    (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)) ''
        IdeleGroup.compactNormOneClassCover (K := K) =
      (normOneSubgroup (K := K) : Set (IdeleClassGroup K)) := by
  ext q
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mk_mem_normOneSubgroup_iff (K := K) a).mpr
      (IdeleGroup.compactNormOneClassCover_subset_normOne ha)
  · intro hq
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (IdeleGroup.principalSubgroup K) q
    have ha :
        a ∈ IdeleGroup.normOneSubgroup (K := K) :=
      (mk_mem_normOneSubgroup_iff a).mp hq
    obtain ⟨b, hbIntegral, hbNorm, hbClass⟩ :=
      IdeleGroup.exists_integral_normOne_reduction a ha
    obtain ⟨c, hcCompact, hcClass⟩ :=
      IdeleGroup.exists_compactIntegralNormOneSet_representative
        b hbNorm hbIntegral
    let r : IdeleGroup K :=
      IdeleGroup.normOneIdealClassRepresentative
        (K := K) (IdeleGroup.idealClass a)
    refine ⟨c * r, ?_, ?_⟩
    · exact
        ⟨c, hcCompact, r,
          ⟨IdeleGroup.idealClass a, rfl⟩, rfl⟩
    · calc
        QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (c * r) =
            QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K) c *
              QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K) r := by
                  rw [map_mul]
        _ =
            QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K) b *
              QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K) r := by
                  rw [hcClass]
        _ =
            QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K) (b * r) := by
                rw [map_mul]
        _ =
            QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K) a := hbClass

/-- The norm-one idele class group is compact. -/
theorem normOneSubgroup_isCompact :
    IsCompact
      ((normOneSubgroup (K := K) :
        Subgroup (IdeleClassGroup K)) : Set (IdeleClassGroup K)) := by
  rw [← image_compactNormOneClassCover (K := K)]
  exact
    (IdeleGroup.isCompact_compactNormOneClassCover (K := K)).image
      QuotientGroup.continuous_mk

/-- Compact-space form of the compactness theorem for norm-one idele classes. -/
instance normOneSubgroupCompactSpace :
    CompactSpace (normOneSubgroup (K := K)) :=
  isCompact_iff_compactSpace.mp
    (normOneSubgroup_isCompact (K := K))

end IdeleClassGroup

end

end
