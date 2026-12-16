-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsRayCongruent
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup
public import Mathlib.Data.Finsupp.Order
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsUnramifiedOutsideModulus
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAt
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianExtension
public import DZ436.P0191
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Units
public import DZ436.P0196
public import DZ436.P0206
public import DZ436.P0202
public import DZ436.P0179
public import DZ436.P0194
public import DZ436.P0118
public import DZ436.P0076
public import DZ436.P0135
public import DZ436.P0100

@[expose] public section

-- Begin source: ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassIdealModulusProjection
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Projection between ideal-theoretic ray class groups

Enlarging a modulus strengthens its finite congruences and real positivity
conditions. The induced inclusions of prime-to-modulus ideals and ray-principal
ideals give the canonical quotient map from the larger modulus to the smaller.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u

 def rayLocalIntegralValue
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (y : (v.adicCompletionIntegers K).units) :
    v.adicCompletionIntegers K :=
  ((v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType y :
    (v.adicCompletionIntegers K)ˣ).1

private theorem rayLocalHigherUnitMap_eq_one_iff
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (y : (v.adicCompletionIntegers K).units) :
    rayLocalHigherUnitMap v n y = 1 ↔
      rayLocalIntegralValue v y - 1 ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n := by
  let I := (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n
  change Units.map (Ideal.Quotient.mk I).toMonoidHom
      ((v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType y) =
        1 ↔ _
  rw [Units.ext_iff]
  change Ideal.Quotient.mk I (rayLocalIntegralValue v y) =
      Ideal.Quotient.mk I 1 ↔ _
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem
    (I := I) (rayLocalIntegralValue v y)
      (1 : v.adicCompletionIntegers K)

private theorem rayLocalHigherUnitGroup_antitone
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {m n : ℕ} (hmn : m ≤ n) :
    rayLocalHigherUnitGroup v n ≤ rayLocalHigherUnitGroup v m := by
  intro x hx
  change x ∈ Subgroup.map
    (v.adicCompletionIntegers K).units.subtype
    (rayLocalHigherUnitMap v n).ker at hx
  change x ∈ Subgroup.map
    (v.adicCompletionIntegers K).units.subtype
    (rayLocalHigherUnitMap v m).ker
  rw [Subgroup.mem_map] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, ?_, rfl⟩
  change rayLocalHigherUnitMap v n y = 1 at hy
  change rayLocalHigherUnitMap v m y = 1
  rw [rayLocalHigherUnitMap_eq_one_iff] at hy ⊢
  exact Ideal.pow_le_pow_right hmn hy

private theorem rayCongruent_of_le
    {K : Type u} [Field K] [NumberField K]
    {m n : RayClassModulus K} (hmn : m ≤ n)
    {x : Kˣ} (hx : IsRayCongruent n x) :
    IsRayCongruent m x := by
  constructor
  · intro v hv
    have hvn : v ∈ n.finitePart.support := by
      apply Finsupp.mem_support_iff.mpr
      have hpos : 0 < m.finitePart v :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      exact Nat.ne_of_gt (lt_of_lt_of_le hpos (hmn.1 v))
    exact rayLocalHigherUnitGroup_antitone v (hmn.1 v) (hx.1 v hvn)
  · intro v hv
    exact hx.2 v (hmn.2 hv)

 theorem rayPrimeToIdeals_antitone
    {K : Type u} [Field K] [NumberField K]
    {m n : RayClassModulus K} (hmn : m ≤ n) :
    rayClassPrimeToIdeals n ≤ rayClassPrimeToIdeals m := by
  intro I hI v hv
  exact hI v (Finsupp.support_mono hmn.1 hv)

 theorem rayPrincipalIdeals_antitone
    {K : Type u} [Field K] [NumberField K]
    {m n : RayClassModulus K} (hmn : m ≤ n) :
    rayPrincipalIdealSubgroup n ≤ rayPrincipalIdealSubgroup m := by
  apply Subgroup.closure_mono
  rintro I ⟨x, hx, hIx⟩
  exact ⟨x, rayCongruent_of_le hmn hx, hIx⟩

/-- The ideal-theoretic ray class group modulo a larger modulus projects to
the ray class group modulo a smaller modulus. -/
def rayClassIdealModulusProjection
    (K : Type u) [Field K] [NumberField K]
    {m n : RayClassModulus K} (hmn : m ≤ n) :
    RayClassGroup n →* RayClassGroup m := by
  let hI : rayClassPrimeToIdeals n ≤ rayClassPrimeToIdeals m :=
    rayPrimeToIdeals_antitone hmn
  letI : (rayPrincipalIdealSubgroupInPrimeTo m).Normal :=
    Subgroup.normal_of_isMulCommutative _
  refine QuotientGroup.map
    (rayPrincipalIdealSubgroupInPrimeTo n)
    (rayPrincipalIdealSubgroupInPrimeTo m)
    (Subgroup.inclusion hI) ?_
  intro I hI'
  change (I : NumberFieldFractionalIdealGroup K) ∈
    rayPrincipalIdealSubgroup n at hI'
  change (I : NumberFieldFractionalIdealGroup K) ∈
    rayPrincipalIdealSubgroup m
  exact rayPrincipalIdeals_antitone hmn hI'

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassIdealModulusProjectionPrime
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Prime classes and reduction of a ray modulus

An ideal prime to the larger modulus represents the same prime ideal after
projection to the ray class group of the smaller modulus.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u

/-- Modulus reduction preserves the class of every prime outside the larger
modulus. -/
theorem rayClassIdealModulusProjection_prime
    (K : Type u) [Field K] [NumberField K]
    {m n : RayClassModulus K} (hmn : m ≤ n)
    (v : HeightOneSpectrum (𝓞 K))
    (hvn : v ∉ n.finitePart.support) :
    rayClassIdealModulusProjection K hmn
        (rayClassOfFinitePrime n v hvn) =
      rayClassOfFinitePrime m v
        (by
          intro hvm
          exact hvn (Finsupp.support_mono hmn.1 hvm)) := by
  rfl

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassSubgroupRealization
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Class fields attached to ray class subgroups
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTheory

universe u

/-- A finite abelian class field realizing a subgroup of a ray class group.

The Artin map has exactly the prescribed kernel and is normalized on prime
classes by arithmetic Frobenius. -/
structure RayClassSubgroupRealization
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m)) where
  /-- The corresponding finite abelian extension. -/
  extension : FiniteAbelianExtension K
  /-- The extension is unramified away from the modulus. -/
  unramifiedOutsideModulus :
    IsUnramifiedOutsideModulus K extension m
  /-- The Artin map attached to the extension. -/
  artin : RayClassGroup m →* (extension ≃ₐ[K] extension)
  /-- The Artin map is onto. -/
  artin_surjective : Function.Surjective artin
  /-- The prescribed subgroup is exactly the Artin kernel. -/
  artin_ker : artin.ker = H
  /-- A prime class maps to arithmetic Frobenius. -/
  artin_frobenius :
    ∀ (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∉ m.finitePart.support)
      (w : HeightOneSpectrum (𝓞 extension)),
      w.asIdeal.LiesOver v.asIdeal →
        artin (rayClassOfFinitePrime m v hv) =
          arithmeticFrobeniusAt (K := K) w

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassSubgroupQuotientEquiv
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The quotient induced by a ray-class Artin map

The prescribed subgroup is identified with the Artin kernel before applying
the first isomorphism theorem.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u

/-- The isomorphism induced by the Artin map of a ray-class realization. -/
def rayClassSubgroupQuotientEquiv
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m))
    (R : RayClassSubgroupRealization K m H) :
    (RayClassGroup m ⧸ H) ≃* (R.extension ≃ₐ[K] R.extension) :=
  (QuotientGroup.quotientMulEquivOfEq R.artin_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      R.artin R.artin_surjective)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupQuotientEquivMk
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Evaluation of a ray-class subgroup quotient isomorphism

The quotient isomorphism retains the prescribed Artin normalization.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u

/-- A ray class maps to its original Artin value under the induced quotient isomorphism. -/
@[simp]
theorem rayClassSubgroupQuotientEquiv_mk
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m))
    (R : RayClassSubgroupRealization K m H)
    (x : RayClassGroup m) :
    rayClassSubgroupQuotientEquiv K m H R
        (QuotientGroup.mk' H x) = R.artin x := by
  rfl

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupDegree
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Degree of the class field of a ray-class subgroup

The degree of a finite abelian class field is the index of its defining
subgroup in the ray class group.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u

/-- A ray-class subgroup realization has degree equal to the subgroup index. -/
theorem rayClassSubgroup_degree
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m))
    (R : RayClassSubgroupRealization K m H) :
    Module.finrank K R.extension = H.index := by
  calc
    Module.finrank K R.extension =
        Nat.card (R.extension ≃ₐ[K] R.extension) :=
      (IsGalois.card_aut_eq_finrank K R.extension).symm
    _ = Nat.card (RayClassGroup m ⧸ H) :=
      Nat.card_congr (rayClassSubgroupQuotientEquiv K m H R).symm.toEquiv
    _ = H.index := H.index_eq_card.symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupQuotient
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Quotient form of ray-class subgroup reciprocity

The quotient of a ray class group by the subgroup defining a class field is
the Galois group of that field.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u

/-- A ray-class realization identifies its prescribed quotient with its
finite abelian Galois group. -/
theorem rayClassSubgroup_quotientEquiv
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) (H : Subgroup (RayClassGroup m))
    (R : RayClassSubgroupRealization K m H) :
    Nonempty ((RayClassGroup m ⧸ H) ≃* (R.extension ≃ₐ[K] R.extension)) := by
  exact ⟨rayClassSubgroupQuotientEquiv K m H R⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HasseArf.IsUpperRamificationJump
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Upper ramification jumps

The right-limit group is the supremum of upper groups at strictly larger
indices. A jump occurs exactly when that right limit differs from the group
at the index itself.
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The upper ramification group immediately after a real index. -/
def upperRamificationGroupAfter
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (t : ℝ) :
    Subgroup (((ValuativeRel.valuation L).valuationSubring).decompositionSubgroup K) :=
  ⨆ s : {s : ℝ // t < s}, upperRamificationGroup K L s

/-- A real upper index is a jump when the upper filtration changes
immediately to its right. -/
def IsUpperRamificationJump
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (t : ℝ) : Prop :=
  upperRamificationGroup K L t ≠ upperRamificationGroupAfter K L t

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HasseArf.All
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

end

-- Begin source: ClassFieldTheory.Definitions.LocalClassFieldTheory.OpenFiniteIndexSubgroup
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Open finite-index subgroups of a field's multiplicative group
-/

namespace ClassFieldTheory

universe u

/-- An open finite-index subgroup of the multiplicative group `Kˣ`.  The
inherited order is ordinary subgroup inclusion. -/
abbrev OpenFiniteIndexSubgroup
    (K : Type u) [Field K] [TopologicalSpace K] :=
  { H : Subgroup Kˣ // IsOpen (H : Set Kˣ) ∧ H.FiniteIndex }

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.LocalClassFieldTheory.All
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.MathlibFieldClassification
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Mathlib intermediate fields and finite local class-field theory

The finite-existence theorem is formulated internally using closed subgroups
of the absolute Galois group.  Here we identify those objects with finite
abelian intermediate fields of Mathlib's chosen separable closure.
-/

noncomputable section

namespace LocalClassFieldTheory

open ClassFormation RamificationTheory

variable (K : Type) [Field K]

/-- Regard a finite abelian intermediate field as an abstract subextension. -/
def abstractExtensionOfFiniteAbelianField
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    FiniteAbelianSubextension (intrinsicAbstractBase K) :=
  finiteAbelianAbstractExtensionOfEmbedding K E.1 E.1.val

/-- Recover the intermediate field represented by an abstract finite abelian subextension. -/
def finiteAbelianFieldOfAbstractExtension
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    ClassFieldTheory.FiniteAbelianLocalExtension K :=
  ⟨abstractFixedField K (SeparableClosure K) L.field,
    abstractFixedField_finiteDimensional K (SeparableClosure K) L.field
      (finiteAbelianSubextension_finite_over_absoluteBase K L),
    finiteAbelianSubextension_fixedField_isAbelianGalois K L⟩

/-- The fixed field of the abstract package constructed from an intermediate
field is the original field. -/
theorem finiteAbelianFieldOfAbstractExtension_ofField
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    finiteAbelianFieldOfAbstractExtension K
      (abstractExtensionOfFiniteAbelianField K E) = E := by
  apply Subtype.ext
  change IntermediateField.fixedField
      (closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange E.1.val)).toSubgroup = E.1
  rw [IntermediateField.fieldRange_val]
  exact InfiniteGalois.fixedField_fixingSubgroup E.1

/-- Abstracting the fixed field of an abstract extension recovers the same
closed subgroup, hence the same finite abelian extension. -/
theorem abstractExtensionOfFiniteAbelianField_ofAbstract
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    abstractExtensionOfFiniteAbelianField K
      (finiteAbelianFieldOfAbstractExtension K L) = L := by
  apply FiniteAbelianSubextension.ext
  change closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange
        (abstractFixedField K (SeparableClosure K) L.field).val) = L.field
  rw [IntermediateField.fieldRange_val]
  exact closedFixingSubgroup_abstractFixedField_eq K (SeparableClosure K) L.field

/-- Concrete finite abelian intermediate fields and the abstract extension
objects used by the local-existence theorem have the same order. -/
def finiteAbelianFieldAbstractOrderIso :
    ClassFieldTheory.FiniteAbelianLocalExtension K ≃o
      FiniteAbelianSubextension (intrinsicAbstractBase K) where
  toEquiv := {
    toFun := abstractExtensionOfFiniteAbelianField K
    invFun := finiteAbelianFieldOfAbstractExtension K
    left_inv := finiteAbelianFieldOfAbstractExtension_ofField K
    right_inv := abstractExtensionOfFiniteAbelianField_ofAbstract K
  }
  map_rel_iff' := by
    intro E F
    change
      (closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange F.1.val)).toSubgroup ≤
      (closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange E.1.val)).toSubgroup ↔ E.1 ≤ F.1
    simp only [IntermediateField.fieldRange_val]
    change F.1.fixingSubgroup ≤ E.1.fixingSubgroup ↔ E.1 ≤ F.1
    constructor
    · intro h
      have hf := IntermediateField.fixedField_le h
      simpa only [InfiniteGalois.fixedField_fixingSubgroup] using hf
    · intro h
      exact E.1.fixingSubgroup_le h

/-- The internal open-subgroup structure and the Mathlib-facing subtype
encode the same subgroup with the same inclusion order. -/
def openFiniteIndexSubgroupMathlibOrderIso
    [TopologicalSpace K] :
    OpenFiniteIndexSubgroup K ≃o
      ClassFieldTheory.OpenFiniteIndexSubgroup K where
  toEquiv := {
    toFun := fun H => ⟨H.subgroup, H.isOpen, H.finiteIndex⟩
    invFun := fun H => ⟨H.1, H.2.1, H.2.2⟩
    left_inv := by intro H; cases H; rfl
    right_inv := by intro H; cases H; rfl
  }
  map_rel_iff' := by intro H J; rfl

/-- The abstract norm subgroup is the actual field-norm subgroup after
identifying an abstract extension with its concrete fixed field. -/
theorem finiteAbelianFieldOfAbstractExtension_normSubgroup
    (L : FiniteAbelianSubextension (intrinsicAbstractBase K)) :
    (finiteAbelianFieldOfAbstractExtension K L).normSubgroup =
      finiteAbelianNormSubgroup K L :=
  rfl

/-- The internal order classification, expressed entirely using concrete
finite abelian intermediate fields and Mathlib's subgroup subtype. -/
def finiteAbelianFieldNormSubgroupOrderIso
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ClassFieldTheory.FiniteAbelianLocalExtension K ≃o
      (ClassFieldTheory.OpenFiniteIndexSubgroup K)ᵒᵈ :=
  (finiteAbelianFieldAbstractOrderIso K).trans
    ((finiteAbelianNormSubgroupOrderIso K).trans
      (openFiniteIndexSubgroupMathlibOrderIso K).dual)

/-- The concrete classification sends each finite abelian extension to its
field-norm subgroup. -/
theorem finiteAbelianFieldNormSubgroupOrderIso_apply
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    (OrderDual.ofDual (finiteAbelianFieldNormSubgroupOrderIso K E)).1 =
      E.normSubgroup := by
  change finiteAbelianNormSubgroup K
      (abstractExtensionOfFiniteAbelianField K E) = E.normSubgroup
  rw [← finiteAbelianFieldOfAbstractExtension_normSubgroup K]
  rw [finiteAbelianFieldOfAbstractExtension_ofField]

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.MathlibInterface
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Mathlib-facing finite local class field theory

This is the implementation layer for the reader-facing local CFT module.
It collects the existing finite, absolute, naturality, normalization, and
existence results without renaming them or wrapping them in an existence
structure.
-/

noncomputable section

namespace ClassFieldTheory.LocalCFT

open ClassFormation

noncomputable local instance localNormQuotientTopologicalSpace
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [TopologicalSpace K] :
    TopologicalSpace (LocalFieldTheory.NormQuotient K L) := by
  change TopologicalSpace (Kˣ ⧸ LocalFieldTheory.localNormSubgroup K L)
  infer_instance

noncomputable local instance fieldNormQuotientTopologicalSpace
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [TopologicalSpace K] :
    TopologicalSpace (FieldNormQuotient K L) := by
  change TopologicalSpace (Kˣ ⧸ fieldNormSubgroup K L)
  infer_instance

/-- Finite abelian local extensions are classified, contravariantly, by
open finite-index subgroups of `Kˣ`. -/
theorem finiteAbelianLocalExistence
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∀ H : LocalClassFieldTheory.OpenFiniteIndexSubgroup K,
      ∃ L : FiniteAbelianSubextension
          (LocalClassFieldTheory.intrinsicAbstractBase K),
        LocalClassFieldTheory.finiteAbelianNormSubgroupMap K L = H :=
  LocalClassFieldTheory.finiteAbelianNormSubgroupMap_surjective K

/-- Order-isomorphism form of the finite abelian local existence theorem. -/
theorem finiteAbelianLocalExistence_orderIso
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Nonempty
      (FiniteAbelianSubextension
          (LocalClassFieldTheory.intrinsicAbstractBase K) ≃o
        (LocalClassFieldTheory.OpenFiniteIndexSubgroup K)ᵒᵈ) :=
  ⟨LocalClassFieldTheory.finiteAbelianNormSubgroupOrderIso K⟩

/-- Construction of the Artin map in the finite abelian local reciprocity
theorem, expressed only through its mathematical universal properties. -/
theorem finiteAbelianLocalReciprocity
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ artin : Kˣ →ₜ* (L ≃ₐ[K] L),
      Function.Surjective artin ∧
      ∀ x : Kˣ, artin x = 1 ↔ IsFieldNorm K L x := by
  refine ⟨LocalClassFieldTheory.abelianLocalArtinMap K L,
    LocalClassFieldTheory.abelianLocalArtinMap_surjective K L, ?_⟩
  intro x
  change x ∈ (LocalClassFieldTheory.abelianLocalArtinMap K L).toMonoidHom.ker ↔
    x ∈ fieldNormSubgroup K L
  rw [LocalClassFieldTheory.abelianLocalArtinMap_ker]
  rfl

/-- The quotient form of finite abelian local reciprocity. -/
theorem finiteAbelianLocalReciprocity_quotient
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Nonempty
      (FieldNormQuotient K L ≃ₜ* (L ≃ₐ[K] L)) := by
  refine ⟨(LocalClassFieldTheory.localReciprocityEquiv K L).trans
    (LocalClassFieldTheory.topologicalAbelianizationEquivSelf K L)⟩

/-- The field-norm subgroup is open in the native topology on `Kˣ`. -/
theorem isOpen_fieldNormSubgroup
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    IsOpen (fieldNormSubgroup K L : Set Kˣ) := by
  change IsOpen (LocalFieldTheory.localNormSubgroup K L : Set Kˣ)
  exact LocalClassFieldTheory.localNormSubgroup_isOpen K L

/-- The field-norm subgroup has finite index, by finite local reciprocity. -/
theorem fieldNormSubgroup_finiteIndex
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (fieldNormSubgroup K L).FiniteIndex := by
  let : Finite (L ≃ₐ[K] L) := by
    apply Nat.finite_of_card_ne_zero
    rw [IsGalois.card_aut_eq_finrank K L]
    exact Nat.ne_of_gt Module.finrank_pos
  obtain ⟨e⟩ := finiteAbelianLocalReciprocity_quotient K L
  let : Finite (FieldNormQuotient K L) :=
    Finite.of_equiv (L ≃ₐ[K] L) e.symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The norm-subgroup index equals the degree of the abelian extension. -/
theorem fieldNormSubgroup_index_eq_finrank
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (fieldNormSubgroup K L).index = Module.finrank K L := by
  obtain ⟨e⟩ := finiteAbelianLocalReciprocity_quotient K L
  rw [Subgroup.index_eq_card]
  exact (Nat.card_congr e.toEquiv).trans (IsGalois.card_aut_eq_finrank K L)

end ClassFieldTheory.LocalCFT

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.ShrinkOpenSubgroups
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Open finite-index subgroups under a small field equivalence

The topological field equivalence between `K` and its small representative
induces an order equivalence between their open finite-index subgroups of
units.
-/

noncomputable section

namespace LocalFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The multiplicative groups of a local field and its small representative
are topologically isomorphic. -/
def shrinkUnitsContinuousMulEquiv :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    (Shrink.{0} K)ˣ ≃ₜ* Kˣ := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let h : Shrink.{0} K ≃ₜ K := (Shrink.homeomorph K).symm
  exact Units.mapContinuousMulEquiv {
    toMulEquiv := (Shrink.ringEquiv K).toMulEquiv
    continuous_toFun := h.continuous
    continuous_invFun := h.symm.continuous
  }

/-- Open finite-index subgroups correspond along the topological group
equivalence of unit groups. -/
def shrinkOpenFiniteIndexOrderIso :
    letI : Small.{0} K := nonarchimedeanLocalField_small K
    ClassFieldTheory.OpenFiniteIndexSubgroup (Shrink.{0} K) ≃o
      ClassFieldTheory.OpenFiniteIndexSubgroup K := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let e := shrinkUnitsContinuousMulEquiv K
  exact {
    toEquiv := {
      toFun := fun H => ⟨H.1.map e.toMulEquiv.toMonoidHom, by
        change IsOpen (e '' (H.1 : Set (Shrink.{0} K)ˣ))
        exact e.toHomeomorph.isOpenMap _ H.2.1, by
        let : H.1.FiniteIndex := H.2.2
        exact Subgroup.FiniteIndex.map_of_surjective H.1 e.surjective⟩
      invFun := fun H => ⟨H.1.map e.symm.toMulEquiv.toMonoidHom, by
        change IsOpen (e.symm '' (H.1 : Set Kˣ))
        exact e.symm.toHomeomorph.isOpenMap _ H.2.1, by
        let : H.1.FiniteIndex := H.2.2
        exact Subgroup.FiniteIndex.map_of_surjective H.1 e.symm.surjective⟩
      left_inv := by
        intro H
        apply Subtype.ext
        exact (e.toMulEquiv.mapSubgroup).symm_apply_apply H.1
      right_inv := by
        intro H
        apply Subtype.ext
        exact (e.toMulEquiv.mapSubgroup).apply_symm_apply H.1
    }
    map_rel_iff' := by
      intro H J
      change e '' (H.1 : Set (Shrink.{0} K)ˣ) ⊆
          e '' (J.1 : Set (Shrink.{0} K)ˣ) ↔
        (H.1 : Set (Shrink.{0} K)ˣ) ⊆ J.1
      exact Set.image_subset_image_iff e.injective
  }

end LocalFieldTheory

end

end
