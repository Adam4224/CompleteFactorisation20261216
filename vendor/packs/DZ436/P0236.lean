-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0199
public import DZ436.P0191
public import DZ436.P0231
public import DZ436.P0208
public import DZ436.P0171
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import DZ436.P0233
public import DZ436.P0221
public import DZ436.P0180
public import DZ436.P0201
public import DZ436.P0225
public import DZ436.P0205
public import DZ436.P0196
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.LocalField.Basic
public import DZ436.P0211
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import DZ436.P0118

@[expose] public section

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.GlobalHilbertPairingSupportBound
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# An explicit support bound for every local Hilbert-pairing family

The norm-residue criterion determines the zero set of every such family,
even though it does not determine all of its nontrivial values.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- The finite-place factors of a locally Hilbert family are trivial
where the exponent and both arguments are valuation-ring units. -/
theorem globalHilbertPairing_mulSupport_subset_finitePlaceHilbertBadSet
    (F : Type) [Field F] [NumberField F]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (B : GlobalHilbertPairingFamily F n)
    (hB : GlobalHilbertPairingFamily.IsLocallyHilbert F B)
    (a b : Fˣ) :
    Function.mulSupport
        (fun v : HeightOneSpectrum (𝓞 F) =>
          GlobalHilbertPairingFamily.finiteFactor F B hmu v a b) ⊆
      finitePlaceHilbertBadSet F n a b := by
  intro v hv
  by_contra hvBad
  change ¬ (v.valuation F (a : F) ≠ 1 ∨
    v.valuation F (b : F) ≠ 1 ∨
    v.valuation F ((n : ℕ) : F) ≠ 1) at hvBad
  have hva : v.valuation F (a : F) = 1 := by
    by_contra h
    exact hvBad (Or.inl h)
  have hvb : v.valuation F (b : F) = 1 := by
    by_contra h
    exact hvBad (Or.inr (Or.inl h))
  have hvn : v.valuation F ((n : ℕ) : F) = 1 := by
    by_contra h
    exact hvBad (Or.inr (Or.inr h))
  let C := finitePlaceAdicHilbertPairingFamily F n hmu
  have hC : GlobalHilbertPairingFamily.IsLocallyHilbert F C :=
    finitePlaceAdicHilbertPairingFamily_isLocallyHilbert F n hmu
  have hnF : ((n : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hsource :
      GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol
        F n hnF hmu v a b = 1 :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol_eq_one_of_valuation_eq_one
      F n hnF hmu a b v hva hvb hvn
  have hCfactor :
      GlobalHilbertPairingFamily.finiteFactor F C hmu v a b = 1 := by
    rw [finitePlaceAdicHilbertPairingFamily_finiteFactor F n hnF hmu v a b]
    change KummerTheory.nthRootsSubgroupEquivRootsOfUnity F (n : ℕ)
      (GlobalClassFieldTheory.Reciprocity.finitePlaceHilbertSymbol
        F n hnF hmu v a b) = 1
    rw [hsource, map_one]
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let e : rootsOfUnity (n : ℕ) F ≃*
      rootsOfUnity (n : ℕ) (v.adicCompletion F) :=
    rootsOfUnityEquivOfPrimitiveRoots
      (algebraMap F (v.adicCompletion F)).injective hmu
  let av : (v.adicCompletion F)ˣ :=
    Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a
  let bv : (v.adicCompletion F)ˣ :=
    Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b
  have hzero :
      GlobalHilbertPairingFamily.finiteFactor F C hmu v a b = 1 ↔
        GlobalHilbertPairingFamily.finiteFactor F B hmu v a b = 1 := by
    change e.symm ((C v).symbol av bv) = 1 ↔
      e.symm ((B v).symbol av bv) = 1
    simp only [MulEquiv.map_eq_one_iff]
    exact ((hC v).2.2.2 av bv).trans ((hB v).2.2.2 av bv).symm
  exact hv (hzero.mp hCfactor)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.PowerClassEqIff
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Equality of power classes

Two representatives have the same power class precisely when their ratio
is an `n`-th power.
-/

namespace ClassFieldTheory

universe u

/-- Two elements represent the same power class exactly when their ratio is
an `n`-th power. -/
theorem powerClass_eq_iff
    (K : Type u) [Field K] (n : ℕ+) (a b : Kˣ) :
    powerClass K n a = powerClass K n b ↔
      a / b ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  exact QuotientGroup.eq_iff_div_mem

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.PowerClassEqOneIff
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Power-class laws and representatives

For a field `K` and a positive integer `n`, `PowerClassGroup K n` is the
quotient of `Kˣ` by the subgroup of `n`-th powers. A class is the identity
exactly when its representative belongs to the power subgroup.
-/

namespace ClassFieldTheory

universe u

/-- A power class is trivial exactly when its representative is an `n`-th
power. -/
@[simp]
theorem powerClass_eq_one_iff
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ) :
    powerClass K n a = 1 ↔
      a ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  exact QuotientGroup.eq_one_iff a

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.PowerClassInv
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Inversion of power classes

The quotient map to power classes preserves inverses.
-/

namespace ClassFieldTheory

universe u

/-- The class of an inverse is the inverse class. -/
@[simp]
theorem powerClass_inv
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ) :
    powerClass K n a⁻¹ = (powerClass K n a)⁻¹ :=
  map_inv (powerClass K n) a

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.PowerClassMul
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Multiplication of power classes

The quotient map to power classes preserves multiplication.
-/

namespace ClassFieldTheory

universe u

/-- The class of a product is the product of the classes. -/
@[simp]
theorem powerClass_mul
    (K : Type u) [Field K] (n : ℕ+) (a b : Kˣ) :
    powerClass K n (a * b) = powerClass K n a * powerClass K n b :=
  map_mul (powerClass K n) a b

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.PowerClassPow
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Powers of power classes

The quotient map to power classes preserves powers.
-/

namespace ClassFieldTheory

universe u

/-- The class of a power is the corresponding power of the class. -/
@[simp]
theorem powerClass_pow
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ) (m : ℕ) :
    powerClass K n (a ^ m) = (powerClass K n a) ^ m :=
  map_pow (powerClass K n) a m

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.RootQuotientChoiceIndependence
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Independence of the chosen Kummer root

When the base field contains the `n`-th roots of unity, the quotient
`σ(u) / u` depends only on `u ^ n`. In particular, the Artin root quotient
used to normalize a local Hilbert symbol does not depend on the root chosen.
-/

namespace ClassFieldTheory

/-- Two roots with the same `n`-th power have the same Galois root quotient
when the base field contains a primitive `n`-th root of unity. This also
applies when `σ` is a local Artin automorphism. -/
theorem rootQuotient_eq_of_pow_eq_pow
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (u v : Lˣ) (huv : u ^ (n : ℕ) = v ^ (n : ℕ))
    (σ : L ≃ₐ[K] L) :
    σ • u / u = σ • v / v := by
  have hpow : (u / v) ^ (n : ℕ) = 1 := by
    rw [div_pow, huv]
    exact div_self' (v ^ (n : ℕ))
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Kˣ,
      u / v = Units.map (algebraMap K L).toMonoidHom ζ := by
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    let η : rootsOfUnity (n : ℕ) L := ⟨u / v, hpow⟩
    let e : rootsOfUnity (n : ℕ) K ≃* rootsOfUnity (n : ℕ) L :=
      rootsOfUnityEquivOfPrimitiveRoots (algebraMap K L).injective hmu
    refine ⟨(e.symm η : rootsOfUnity (n : ℕ) K).1, ?_⟩
    apply Units.ext
    exact (rootsOfUnityEquivOfPrimitiveRoots_symm_apply
      (algebraMap K L).injective hmu η).symm
  have hfixed : σ • (u / v) = u / v := by
    rw [hζ]
    apply Units.ext
    change σ (algebraMap K L (ζ : K)) = algebraMap K L (ζ : K)
    exact σ.commutes (ζ : K)
  have hquot : (σ • u / u) / (σ • v / v) = 1 := by
    have hchange : (σ • u / u) / (σ • v / v) =
        (σ • (u / v)) / (u / v) := by
      rw [smul_div' σ u v]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      calc
        (σ • u) * u⁻¹ * (v * (σ • v)⁻¹) =
            (σ • u) * v * (u⁻¹ * (σ • v)⁻¹) :=
          mul_mul_mul_comm _ _ _ _
        _ = (σ • u) * v * ((σ • v)⁻¹ * u⁻¹) :=
          congrArg (fun t : Lˣ => (σ • u) * v * t)
            (mul_comm u⁻¹ (σ • v)⁻¹)
        _ = (σ • u) * (σ • v)⁻¹ * (v * u⁻¹) :=
          mul_mul_mul_comm _ _ _ _
    rw [hchange, hfixed]
    exact div_self' (u / v)
  exact div_eq_one.mp hquot

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.All
section





































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


































set_option autoImplicit false

/-!
# Hilbert symbols

This `All` module collects the power-class quotient theorem, existence and
the norm-residue criterion for local Hilbert pairings, and existence of a
coherent family satisfying the global product formula.
-/

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FieldNormSubgroupFiniteIndex
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Finite index of the local norm subgroup

Finite local reciprocity implies that the subgroup of nonzero field norms
has finite index in the multiplicative group of the base field.
-/

namespace ClassFieldTheory

/-- The norm subgroup of a finite abelian local extension has finite index. -/
theorem fieldNormSubgroup_finiteIndex
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (fieldNormSubgroup K L).FiniteIndex := by
  exact LocalCFT.fieldNormSubgroup_finiteIndex K L

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FieldNormSubgroupIsOpen
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Openness of the local norm subgroup

For a finite abelian extension of a nonarchimedean local field, the subgroup
of nonzero field norms is open in the multiplicative group of the base.
-/

namespace ClassFieldTheory

/-- The norm subgroup of a finite abelian local extension is open. -/
theorem isOpen_fieldNormSubgroup
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    IsOpen (fieldNormSubgroup K L : Set Kˣ) := by
  exact LocalCFT.isOpen_fieldNormSubgroup K L

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocityIndex
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Index formula in finite abelian local reciprocity

The index of the norm subgroup equals the degree of the finite abelian local
extension.  This is the numerical form of the reciprocity isomorphism.
-/

namespace ClassFieldTheory

/-- The norm-subgroup index is the degree of the extension. -/
theorem fieldNormSubgroup_index_eq_finrank
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (fieldNormSubgroup K L).index = Module.finrank K L := by
  exact LocalCFT.fieldNormSubgroup_index_eq_finrank K L

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocity
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Finite abelian local reciprocity

This module states local reciprocity for a finite abelian extension `L / K`
of a nonarchimedean local field.  The assumptions provide the finite
abelian-Galois extension together with the valuative topology on `K`.  The
conclusion supplies a surjective continuous homomorphism from `Kˣ` to the
Galois group whose kernel consists exactly of nonzero field norms from `L`.

This finite quotient statement deliberately leaves the usual uniformizer
normalization and tower functoriality to separate compatibility theorems; it
does not claim that the displayed witness is uniquely determined.
-/

noncomputable section

namespace ClassFieldTheory

/-- A finite abelian local extension has a surjective continuous Artin map
whose kernel is its field-norm subgroup. -/
theorem finiteAbelianLocalReciprocity
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ artin : Kˣ →ₜ* (L ≃ₐ[K] L),
      Function.Surjective artin ∧
      ∀ x : Kˣ, artin x = 1 ↔ IsFieldNorm K L x := by
  exact LocalCFT.finiteAbelianLocalReciprocity K L

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.MemFieldNormSubgroupIff
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Membership in the field-norm subgroup

This module gives the concrete meaning of the public predicate
`IsFieldNorm`.  For a finite-dimensional extension of fields `L / K` and a
unit `x` of `K`, it states that `x` belongs to the range of the unit-valued
field norm exactly when some unit of `L` has algebra norm equal to `x`.
No Galois, local-field, or topological assumption is required.
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- Membership in the norm subgroup is equivalent to being the algebra norm
of a unit of the extension field. -/
theorem mem_fieldNormSubgroup_iff
    (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (x : Kˣ) :
    IsFieldNorm K L x ↔
      ∃ y : Lˣ, Algebra.norm K (y : L) = (x : K) := by
  change (∃ y : Lˣ, fieldNormHom K L y = x) ↔
    ∃ y : Lˣ, Algebra.norm K (y : L) = (x : K)
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg (fun z : Kˣ => (z : K)) hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Units.ext hy⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocityTower
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Tower compatibility of finite local reciprocity

The canonical finite local Artin maps are compatible with restriction in a
tower of finite abelian extensions. This is stronger than separately choosing
the maps supplied by the finite-level existence theorem; the proof uses the
single compatible construction in the implementation layer.
-/

noncomputable section

namespace ClassFieldTheory

/-- In a finite abelian tower `K ⊆ E ⊆ L`, one can choose the two continuous
Artin maps so that restriction of the upper map equals the lower map. Both
maps retain the expected norm kernels. -/
theorem finiteAbelianLocalReciprocity_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ artinL : Kˣ →ₜ* (L ≃ₐ[K] L),
      ∃ artinE : Kˣ →ₜ* (E ≃ₐ[K] E),
        Function.Surjective artinL ∧
        Function.Surjective artinE ∧
        artinL.ker = fieldNormSubgroup K L ∧
        artinE.ker = fieldNormSubgroup K E ∧
        (AlgEquiv.restrictNormalHom E).comp artinL.toMonoidHom =
          artinE.toMonoidHom := by
  refine ⟨LocalClassFieldTheory.abelianLocalArtinMap K L,
    LocalClassFieldTheory.abelianLocalArtinMap K E,
    LocalClassFieldTheory.abelianLocalArtinMap_surjective K L,
    LocalClassFieldTheory.abelianLocalArtinMap_surjective K E,
    ?_, ?_, ?_⟩
  · change (LocalClassFieldTheory.abelianLocalArtinMap K L).toMonoidHom.ker =
      LocalFieldTheory.localNormSubgroup K L
    exact LocalClassFieldTheory.abelianLocalArtinMap_ker K L
  · change (LocalClassFieldTheory.abelianLocalArtinMap K E).toMonoidHom.ker =
      LocalFieldTheory.localNormSubgroup K E
    exact LocalClassFieldTheory.abelianLocalArtinMap_ker K E
  · rw [LocalClassFieldTheory.abelianLocalArtinMap_toMonoidHom K L,
      LocalClassFieldTheory.abelianLocalArtinMap_toMonoidHom K E]
    exact LocalClassFieldTheory.abelianLocalArtinMonoidHom_restrict_tower K E L

end ClassFieldTheory

end

end
