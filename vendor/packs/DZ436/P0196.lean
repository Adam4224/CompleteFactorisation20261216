-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import DZ436.P0106
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import DZ436.P0052
public import DZ436.P0036
public import DZ436.P0135
public import Mathlib.RingTheory.Valuation.Extension
public import DZ436.P0118
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

-- Begin source: ClassFieldTheory.Definitions.LocalClassFieldTheory.FieldNormHom
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The field norm on multiplicative groups
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The field norm as a homomorphism on multiplicative groups. -/
def fieldNormHom
    (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    Lˣ →* Kˣ :=
  Units.map (Algebra.norm K)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.LocalClassFieldTheory.FieldNormSubgroup
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The subgroup of field norms
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The subgroup `N_{L/K}(Lˣ)` of nonzero field norms. -/
def fieldNormSubgroup
    (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    Subgroup Kˣ :=
  (fieldNormHom K L).range

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.LocalClassFieldTheory.FiniteAbelianLocalExtension
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finite abelian local extensions
-/

noncomputable section

namespace ClassFieldTheory

universe u

/-- A finite abelian extension of `K` inside Mathlib's chosen separable
closure.  The inherited order is field inclusion. -/
abbrev FiniteAbelianLocalExtension
    (K : Type u) [Field K] :=
  { E : IntermediateField K (SeparableClosure K) //
      FiniteDimensional K E ∧ IsAbelianGalois K E }

namespace FiniteAbelianLocalExtension

variable {K : Type u} [Field K]

/-- The packaged intermediate field is finite-dimensional over the base. -/
instance finiteDimensional (E : FiniteAbelianLocalExtension K) :
    FiniteDimensional K E.1 :=
  E.2.1

/-- The packaged intermediate field is abelian Galois over the base. -/
instance isAbelianGalois (E : FiniteAbelianLocalExtension K) :
    IsAbelianGalois K E.1 :=
  E.2.2

/-- The norm subgroup belonging to a packaged finite abelian extension. -/
def normSubgroup (E : FiniteAbelianLocalExtension K) : Subgroup Kˣ :=
  fieldNormSubgroup K E.1

end FiniteAbelianLocalExtension

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.LocalClassFieldTheory.FieldNormQuotient
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The field-norm quotient
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The norm quotient `Kˣ / N_{L/K}(Lˣ)`. -/
abbrev FieldNormQuotient
    (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :=
  Kˣ ⧸ fieldNormSubgroup K L

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.LocalClassFieldTheory.IsFieldNorm
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Predicate for field norms
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- A nonzero element of `K` is a field norm from `L`. -/
def IsFieldNorm
    (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (x : Kˣ) : Prop :=
  x ∈ fieldNormSubgroup K L

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.NormSubgroupRingEquiv
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Transport of finite-extension norm subgroups

Compatible field equivalences carry the actual group of field norms to the
actual group of field norms.  This is the norm comparison needed when finite
local class-field theory is transported to a small representative.
-/

noncomputable section

namespace ClassFieldTheory

universe u v w x

variable {F : Type u} {M : Type v} {F' : Type w} {M' : Type x}
  [Field F] [Field M] [Field F'] [Field M']
  [Algebra F M] [Algebra F' M']
  [FiniteDimensional F M] [FiniteDimensional F' M']

/-- The field-norm homomorphisms commute with compatible field equivalences. -/
theorem fieldNormHom_map_ringEquiv
    (eF : F ≃+* F') (eM : M ≃+* M')
    (he : (algebraMap F' M').comp eF.toRingHom =
      eM.toRingHom.comp (algebraMap F M))
    (y : Mˣ) :
    (Units.mapEquiv eF.toMulEquiv) (fieldNormHom F M y) =
      fieldNormHom F' M' (Units.mapEquiv eM.toMulEquiv y) := by
  apply Units.ext
  change eF (Algebra.norm F (y : M)) =
    Algebra.norm F' (eM (y : M))
  rw [Algebra.norm_eq_of_equiv_equiv eF eM he]
  exact eF.apply_symm_apply _

/-- The image of a field-norm subgroup under a base-field equivalence is
exactly the norm subgroup of the transported extension. -/
theorem fieldNormSubgroup_map_ringEquiv
    (eF : F ≃+* F') (eM : M ≃+* M')
    (he : (algebraMap F' M').comp eF.toRingHom =
      eM.toRingHom.comp (algebraMap F M)) :
    (fieldNormSubgroup F M).map
        (Units.mapEquiv eF.toMulEquiv).toMonoidHom =
      fieldNormSubgroup F' M' := by
  ext z
  constructor
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨Units.mapEquiv eM.toMulEquiv x,
      (fieldNormHom_map_ringEquiv eF eM he x).symm⟩
  · rintro ⟨x, rfl⟩
    let y := (Units.mapEquiv eM.toMulEquiv).symm x
    refine ⟨fieldNormHom F M y, ⟨y, rfl⟩, ?_⟩
    change (Units.mapEquiv eF.toMulEquiv) (fieldNormHom F M y) =
      fieldNormHom F' M' x
    simpa only [y, MulEquiv.apply_symm_apply] using
      fieldNormHom_map_ringEquiv eF eM he y

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FieldNormSubgroupRingEquiv
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Norm membership under compatible field equivalences

Transporting both fields of a finite extension through compatible ring
equivalences preserves the actual field norms, not merely their index.
-/

noncomputable section

namespace ClassFieldTheory

universe u v w x

/-- An element is a field norm exactly when its image under a compatible
base-field equivalence is a field norm in the transported extension. -/
theorem mem_fieldNormSubgroup_iff_ringEquiv
    {F : Type u} {M : Type v} {F' : Type w} {M' : Type x}
    [Field F] [Field M] [Field F'] [Field M']
    [Algebra F M] [Algebra F' M']
    [FiniteDimensional F M] [FiniteDimensional F' M']
    (eF : F ≃+* F') (eM : M ≃+* M')
    (he : (algebraMap F' M').comp eF.toRingHom =
      eM.toRingHom.comp (algebraMap F M))
    (a : Fˣ) :
    a ∈ fieldNormSubgroup F M ↔
      (Units.mapEquiv eF.toMulEquiv) a ∈ fieldNormSubgroup F' M' := by
  rw [← fieldNormSubgroup_map_ringEquiv eF eM he]
  simp only [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocityUnramifiedHomExt
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Uniqueness from an unramified norm kernel and a uniformizer value

For a fixed finite unramified abelian extension, the norm subgroup contains
every integer unit. The decomposition of a field unit into an integer unit
and a power of an inverse uniformizer therefore determines a homomorphism
with this kernel from its value on that inverse uniformizer.

This is the unramified generator step, not uniqueness of finite local Artin
maps for ramified extensions.
-/

open scoped ValuativeRel
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable section

namespace ClassFieldTheory

/-- For an unramified extension, two norm-kernel homomorphisms that agree on
one inverse uniformizer agree on all field units. -/
theorem finiteAbelianLocalReciprocity_unramified_hom_ext
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    (hUnram : (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] = 1)
    (π : 𝒪[K])
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K))
    (f g : Kˣ →ₜ* (L ≃ₐ[K] L))
    (hfker : f.toMonoidHom.ker = fieldNormSubgroup K L)
    (hgker : g.toMonoidHom.ker = fieldNormSubgroup K L)
    (hϖ : f ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) =
      g ((Units.mk0 (π : K) hπ.ne_zero)⁻¹)) :
    f = g := by
  let : IsIntegralClosure 𝒪[L] 𝒪[K] L :=
    LocalFieldTheory.localCompleteDVF_integerRing_isIntegralClosure K L
  let : Module.Finite 𝒪[K] 𝒪[L] :=
    LocalFieldTheory.localCompleteDVF_integerRing_moduleFinite K L
  let : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      K L := ⟨hUnram⟩
  let ϖ : Kˣ := (Units.mk0 (π : K) hπ.ne_zero)⁻¹
  have hϖval : valuationMap K (Additive.ofMul ϖ) = 1 := by
    have hπval := valuationMap_uniformizerFieldUnit K π hπ
    calc
      valuationMap K (Additive.ofMul ϖ) =
          -valuationMap K
            (Additive.ofMul (Units.mk0 (π : K) hπ.ne_zero)) := by
        change valuationMap K
          (-(Additive.ofMul (Units.mk0 (π : K) hπ.ne_zero))) = _
        exact valuationMap_neg K _
      _ = 1 := by
        change -(valuationMap K
          (Additive.ofMul (uniformizerFieldUnit K π hπ))) = 1
        rw [hπval]
        norm_num
  have hNorm (u : 𝒪[K]ˣ) :
      integerUnitsToFieldUnits K u ∈ fieldNormSubgroup K L := by
    change integerUnitsToFieldUnits K u ∈
      LocalFieldTheory.localNormSubgroup K L
    rw [LocalClassFieldTheory.normSubgroup_eq_unramifiedNormSubgroup_of_isIntegralClosure
      K L]
    apply (LocalClassFieldTheory.mem_unramifiedNormSubgroup_iff K
      (Module.finrank K L) (integerUnitsToFieldUnits K u)).2
    rw [valuationMap_apply, v_integerUnitsToFieldUnits]
    exact dvd_zero _
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨u, hu⟩ := exists_integerUnit_mul_uniformizer_zpow K ϖ hϖval x
  have hfu : f (integerUnitsToFieldUnits K u) = 1 := by
    have hmem : integerUnitsToFieldUnits K u ∈ f.toMonoidHom.ker := by
      rw [hfker]
      exact hNorm u
    exact hmem
  have hgu : g (integerUnitsToFieldUnits K u) = 1 := by
    have hmem : integerUnitsToFieldUnits K u ∈ g.toMonoidHom.ker := by
      rw [hgker]
      exact hNorm u
    exact hmem
  calc
    f x = f (integerUnitsToFieldUnits K u *
        ϖ ^ valuationMap K (Additive.ofMul x)) := congrArg f hu.symm
    _ = f (integerUnitsToFieldUnits K u) *
        (f ϖ) ^ valuationMap K (Additive.ofMul x) := by
      rw [map_mul, map_zpow]
    _ = g (integerUnitsToFieldUnits K u) *
        (g ϖ) ^ valuationMap K (Additive.ofMul x) := by
      rw [hfu, hgu, hϖ]
    _ = g (integerUnitsToFieldUnits K u *
        ϖ ^ valuationMap K (Additive.ofMul x)) := by
      rw [map_mul, map_zpow]
    _ = g x := congrArg g hu

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocityUnramifiedFamilyExt
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Uniqueness of normalized families on unramified members

Two finite local reciprocity families with the norm kernels and arithmetic
Frobenius residue normalization agree on every unramified valued member. This
does not assert uniqueness on ramified members of the families.
-/

open scoped ValuativeRel

noncomputable section

namespace ClassFieldTheory

/-- The norm-kernel and arithmetic Frobenius conditions determine the value of
two local reciprocity families at an unramified member. -/
theorem finiteAbelianLocalReciprocity_unramified_family_ext
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (f g : (E : FiniteAbelianLocalExtension K) →
      Kˣ →ₜ* (E.1 ≃ₐ[K] E.1))
    (hfker : ∀ E : FiniteAbelianLocalExtension K,
      (f E).toMonoidHom.ker = E.normSubgroup)
    (hgker : ∀ E : FiniteAbelianLocalExtension K,
      (g E).toMonoidHom.ker = E.normSubgroup)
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
    (E : FiniteAbelianLocalExtension K)
    [ValuativeRel E.1] [UniformSpace E.1] [IsUniformAddGroup E.1]
    [IsNonarchimedeanLocalField E.1]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation E.1)]
    (hUnram : (𝓂[E.1] : Ideal 𝒪[E.1]).ramificationIdx 𝒪[K] = 1)
    (π : 𝒪[K])
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K)) :
    f E = g E := by
  let : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      K E.1 := ⟨hUnram⟩
  have hfϖ :
      f E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) =
        LocalClassFieldTheory.abelianLocalArtinMap K E.1
          ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) :=
    (finiteAbelianLocalArtinMap_inverseUniformizer_residue_pow_iff
      K E.1 π hπ _).mp (hfrob E hUnram π hπ)
  have hgϖ :
      g E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) =
        LocalClassFieldTheory.abelianLocalArtinMap K E.1
          ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) :=
    (finiteAbelianLocalArtinMap_inverseUniformizer_residue_pow_iff
      K E.1 π hπ _).mp (hgrob E hUnram π hπ)
  have hfker' := hfker E
  have hgker' := hgker E
  change (f E).toMonoidHom.ker = fieldNormSubgroup K E.1 at hfker'
  change (g E).toMonoidHom.ker = fieldNormSubgroup K E.1 at hgker'
  exact finiteAbelianLocalReciprocity_unramified_hom_ext
    K E.1 hUnram π hπ (f E) (g E) hfker' hgker' (hfϖ.trans hgϖ.symm)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocityFamilyArithmeticFrobenius
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Arithmetic Frobenius in the coherent local reciprocity family

For an unramified member of one coherent finite local Artin family, the
inverse of every uniformizer maps to the unique Galois automorphism whose
reduction is the arithmetic `q`-power Frobenius.  The uniqueness clause is
essential: residue-field behavior is a normalization of the same family,
not a separate independently chosen reciprocity map.
-/

open scoped ValuativeRel

noncomputable section

namespace ClassFieldTheory

/-- A coherent finite local reciprocity family whose inverse-uniformizer
value is characterized uniquely by arithmetic Frobenius on residues. -/
theorem finiteAbelianLocalReciprocity_family_arithmeticFrobenius
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ artin : (E : FiniteAbelianLocalExtension K) →
        Kˣ →ₜ* (E.1 ≃ₐ[K] E.1),
      (∀ E : FiniteAbelianLocalExtension K,
        Function.Surjective (artin E) ∧
          (artin E).toMonoidHom.ker = E.normSubgroup) ∧
      (∀ (E F : FiniteAbelianLocalExtension K)
        (hEF : E.1 ≤ F.1) (x : Kˣ) (y : E.1),
        IntermediateField.inclusion hEF ((artin E x) y) =
          (artin F x) (IntermediateField.inclusion hEF y)) ∧
      ∀ (E : FiniteAbelianLocalExtension K)
        [ValuativeRel E.1] [UniformSpace E.1] [IsUniformAddGroup E.1]
        [IsNonarchimedeanLocalField E.1]
        [Valuation.HasExtension (ValuativeRel.valuation K)
          (ValuativeRel.valuation E.1)],
        (𝓂[E.1] : Ideal 𝒪[E.1]).ramificationIdx 𝒪[K] = 1 →
        ∀ (π : 𝒪[K])
          (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K))
          (σ : E.1 ≃ₐ[K] E.1),
          (∀ x : 𝒪[E.1],
            ∃ z : 𝒪[E.1],
              (z : E.1) = σ (x : E.1) ∧
                IsLocalRing.residue 𝒪[E.1] z =
                  (IsLocalRing.residue 𝒪[E.1] x) ^ Nat.card 𝓀[K]) ↔
            σ = artin E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) := by
  refine ⟨fun E => LocalClassFieldTheory.abelianLocalArtinMap K E.1,
    ?_, ?_, ?_⟩
  · intro E
    constructor
    · exact LocalClassFieldTheory.abelianLocalArtinMap_surjective K E.1
    · change
        (LocalClassFieldTheory.abelianLocalArtinMap K E.1).toMonoidHom.ker =
          LocalFieldTheory.localNormSubgroup K E.1
      exact LocalClassFieldTheory.abelianLocalArtinMap_ker K E.1
  · intro E F hEF x y
    have hrestrict := DFunLike.congr_fun
      (LocalClassFieldTheory.abelianLocalArtinMap_restrict K E.1 F.1 hEF) x
    change
      RamificationTheory.intermediateFieldRestrictNormalHom E.1 F.1 hEF
          (LocalClassFieldTheory.abelianLocalArtinMap K F.1 x) =
        LocalClassFieldTheory.abelianLocalArtinMap K E.1 x at hrestrict
    apply Subtype.ext
    change
      E.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K E.1 x) y) =
        F.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K F.1 x)
          (IntermediateField.inclusion hEF y))
    calc
      E.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K E.1 x) y) =
          E.1.val
            ((RamificationTheory.intermediateFieldRestrictNormalHom
                E.1 F.1 hEF
                (LocalClassFieldTheory.abelianLocalArtinMap K F.1 x)) y) := by
            rw [hrestrict]
      _ = F.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K F.1 x)
            (IntermediateField.inclusion hEF y)) :=
          RamificationTheory.intermediateFieldRestrictNormalHom_apply_val
            E.1 F.1 hEF
            (LocalClassFieldTheory.abelianLocalArtinMap K F.1 x) y
  · intro E _ _ _ _ _ hUnram π hπ σ
    exact
      letI : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
          K E.1 := ⟨hUnram⟩
      finiteAbelianLocalArtinMap_inverseUniformizer_residue_pow_iff
        K E.1 π hπ σ

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocityFamily
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# A coherent family of finite local Artin maps

The finite-level Artin maps can be chosen simultaneously for all finite
abelian subextensions of a fixed separable closure. Their norm kernels and
restriction compatibility refer to the same family, not to independently
chosen maps for each tower. The arithmetic-Frobenius normalization is a
separate property of this family. This theorem currently uses the source
construction at `Type 0`; arbitrary-universe transport remains separate.
-/

noncomputable section

namespace ClassFieldTheory

/-- One family of continuous local Artin maps has the expected norm kernels
and commutes with inclusion of finite abelian subextensions. -/
theorem finiteAbelianLocalReciprocity_family
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ artin : (E : FiniteAbelianLocalExtension K) →
        Kˣ →ₜ* (E.1 ≃ₐ[K] E.1),
      (∀ E : FiniteAbelianLocalExtension K,
        Function.Surjective (artin E) ∧
          (artin E).toMonoidHom.ker = E.normSubgroup) ∧
      ∀ (E F : FiniteAbelianLocalExtension K)
        (hEF : E.1 ≤ F.1) (x : Kˣ) (y : E.1),
        IntermediateField.inclusion hEF ((artin E x) y) =
          (artin F x) (IntermediateField.inclusion hEF y) := by
  refine ⟨fun E => LocalClassFieldTheory.abelianLocalArtinMap K E.1, ?_, ?_⟩
  · intro E
    constructor
    · exact LocalClassFieldTheory.abelianLocalArtinMap_surjective K E.1
    · change
        (LocalClassFieldTheory.abelianLocalArtinMap K E.1).toMonoidHom.ker =
          LocalFieldTheory.localNormSubgroup K E.1
      exact LocalClassFieldTheory.abelianLocalArtinMap_ker K E.1
  · intro E F hEF x y
    have hrestrict := DFunLike.congr_fun
      (LocalClassFieldTheory.abelianLocalArtinMap_restrict K E.1 F.1 hEF) x
    change
      RamificationTheory.intermediateFieldRestrictNormalHom E.1 F.1 hEF
          (LocalClassFieldTheory.abelianLocalArtinMap K F.1 x) =
        LocalClassFieldTheory.abelianLocalArtinMap K E.1 x at hrestrict
    apply Subtype.ext
    change
      E.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K E.1 x) y) =
        F.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K F.1 x)
          (IntermediateField.inclusion hEF y))
    calc
      E.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K E.1 x) y) =
          E.1.val
            ((RamificationTheory.intermediateFieldRestrictNormalHom
                E.1 F.1 hEF
                (LocalClassFieldTheory.abelianLocalArtinMap K F.1 x)) y) := by
            rw [hrestrict]
      _ = F.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K F.1 x)
            (IntermediateField.inclusion hEF y)) :=
          RamificationTheory.intermediateFieldRestrictNormalHom_apply_val
            E.1 F.1 hEF
            (LocalClassFieldTheory.abelianLocalArtinMap K F.1 x) y

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocityFamilyUnramifiedNormalization
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Frobenius normalization of one coherent finite local reciprocity family

The same family has norm kernels and restriction compatibility, and at each
unramified valued realization sends an inverse uniformizer to arithmetic
Frobenius on the residue field. The local-field structures on an intermediate
field are explicit because the chosen separable closure does not currently
carry a canonical valued-field structure in the public definitions.
-/

open scoped ValuativeRel

noncomputable section

namespace ClassFieldTheory

/-- One coherent family of finite local Artin maps is normalized by arithmetic
Frobenius at every unramified valued realization of a member. The valuation
of the member must extend the valuation of `K`. -/
theorem finiteAbelianLocalReciprocity_family_unramifiedNormalization
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ artin : (E : FiniteAbelianLocalExtension K) →
        Kˣ →ₜ* (E.1 ≃ₐ[K] E.1),
      (∀ E : FiniteAbelianLocalExtension K,
        Function.Surjective (artin E) ∧
          (artin E).toMonoidHom.ker = E.normSubgroup) ∧
      (∀ (E F : FiniteAbelianLocalExtension K)
        (hEF : E.1 ≤ F.1) (x : Kˣ) (y : E.1),
        IntermediateField.inclusion hEF ((artin E x) y) =
          (artin F x) (IntermediateField.inclusion hEF y)) ∧
      ∀ (E : FiniteAbelianLocalExtension K)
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
                (artin E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹)) (x : E.1) ∧
              IsLocalRing.residue 𝒪[E.1] z =
                (IsLocalRing.residue 𝒪[E.1] x) ^ Nat.card 𝓀[K] := by
  refine ⟨fun E => LocalClassFieldTheory.abelianLocalArtinMap K E.1, ?_, ?_, ?_⟩
  · intro E
    constructor
    · exact LocalClassFieldTheory.abelianLocalArtinMap_surjective K E.1
    · change
        (LocalClassFieldTheory.abelianLocalArtinMap K E.1).toMonoidHom.ker =
          LocalFieldTheory.localNormSubgroup K E.1
      exact LocalClassFieldTheory.abelianLocalArtinMap_ker K E.1
  · intro E F hEF x y
    have hrestrict := DFunLike.congr_fun
      (LocalClassFieldTheory.abelianLocalArtinMap_restrict K E.1 F.1 hEF) x
    change
      RamificationTheory.intermediateFieldRestrictNormalHom E.1 F.1 hEF
          (LocalClassFieldTheory.abelianLocalArtinMap K F.1 x) =
        LocalClassFieldTheory.abelianLocalArtinMap K E.1 x at hrestrict
    apply Subtype.ext
    change
      E.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K E.1 x) y) =
        F.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K F.1 x)
          (IntermediateField.inclusion hEF y))
    calc
      E.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K E.1 x) y) =
          E.1.val
            ((RamificationTheory.intermediateFieldRestrictNormalHom
                E.1 F.1 hEF
                (LocalClassFieldTheory.abelianLocalArtinMap K F.1 x)) y) := by
            rw [hrestrict]
      _ = F.1.val ((LocalClassFieldTheory.abelianLocalArtinMap K F.1 x)
            (IntermediateField.inclusion hEF y)) :=
          RamificationTheory.intermediateFieldRestrictNormalHom_apply_val
            E.1 F.1 hEF
            (LocalClassFieldTheory.abelianLocalArtinMap K F.1 x) y
  · intro E _ _ _ _ _ hUnram π hπ x
    have : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        K E.1 := ⟨hUnram⟩
    let u : Kˣ := Units.mk0 (π : K) hπ.ne_zero
    have hvalUnit :
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul u) = -1 :=
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_uniformizerFieldUnit
        K π hπ
    have hval :
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul (u⁻¹)) = 1 := by
      calc
        _ = -LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul u) := by
              change
                LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
                    (-(Additive.ofMul u)) = _
              exact
                LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_neg
                  K (Additive.ofMul u)
        _ = 1 := by rw [hvalUnit]; norm_num
    simpa only [u] using
      (finiteAbelianLocalArtinMap_inverseUniformizer_residue_pow
        K E.1 (u⁻¹) hval x)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocityUnramifiedNormalization
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Arithmetic normalization of finite local reciprocity

For an unramified finite abelian extension, one and the same Artin map is
surjective, has the field-norm kernel, and sends every inverse uniformizer
to the arithmetic Frobenius on residues. The statement uses only Mathlib
and public Definitions vocabulary; the implementation is used in the proof.
-/

open scoped ValuativeRel

noncomputable section

namespace ClassFieldTheory

/-- An unramified finite abelian extension admits a norm-kernel Artin map
whose value on the inverse of each uniformizer acts by the arithmetic
`q`-power Frobenius on the residue field. -/
theorem finiteAbelianLocalReciprocity_unramifiedNormalization
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    (hUnram : (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] = 1) :
    ∃ artin : Kˣ →ₜ* (L ≃ₐ[K] L),
      Function.Surjective artin ∧
        artin.toMonoidHom.ker = fieldNormSubgroup K L ∧
        ∀ (π : 𝒪[K])
          (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K))
          (x : 𝒪[L]),
          ∃ z : 𝒪[L],
            (z : L) =
                (artin ((Units.mk0 (π : K) hπ.ne_zero)⁻¹)) (x : L) ∧
              IsLocalRing.residue 𝒪[L] z =
                (IsLocalRing.residue 𝒪[L] x) ^ Nat.card 𝓀[K] := by
  have : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      K L := ⟨hUnram⟩
  refine ⟨LocalClassFieldTheory.abelianLocalArtinMap K L, ?_, ?_, ?_⟩
  · exact LocalClassFieldTheory.abelianLocalArtinMap_surjective K L
  · change
      (LocalClassFieldTheory.abelianLocalArtinMap K L).toMonoidHom.ker =
        LocalFieldTheory.localNormSubgroup K L
    exact LocalClassFieldTheory.abelianLocalArtinMap_ker K L
  · intro π hπ x
    let u : Kˣ := Units.mk0 (π : K) hπ.ne_zero
    have hvalUnit :
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul u) = -1 := by
      exact
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_uniformizerFieldUnit
          K π hπ
    have hval :
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul (u⁻¹)) = 1 := by
      calc
        _ = -LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul u) := by
              change
                LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
                    (-(Additive.ofMul u)) = _
              exact
                LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_neg
                  K (Additive.ofMul u)
        _ = 1 := by rw [hvalUnit]; norm_num
    exact finiteAbelianLocalArtinMap_inverseUniformizer_residue_pow
      K L (u⁻¹) hval x

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FieldNormSubgroupTower
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norm subgroups in a tower

The norm from a larger field factors through the norm from every intermediate
field. Thus enlarging a finite extension can only shrink its subgroup of
norms in the base field. No local-field or Galois assumption is needed.
-/

noncomputable section

namespace ClassFieldTheory

universe u v w

/-- In a finite tower `K ⊆ M ⊆ L`, every norm from `L` to `K` is a norm
from `M` to `K`. -/
theorem fieldNormSubgroup_le_of_tower
    (K : Type u) (M : Type v) (L : Type w)
    [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L] [FiniteDimensional K L] :
    fieldNormSubgroup K L ≤ fieldNormSubgroup K M := by
  rintro x ⟨y, rfl⟩
  refine ⟨fieldNormHom M L y, ?_⟩
  apply Units.ext
  exact Algebra.norm_norm

end ClassFieldTheory

end

end
