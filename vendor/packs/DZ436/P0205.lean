-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsUnramifiedOutsideModulus
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAt
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianExtension
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup
public import DZ436.P0191
public import DZ436.P0199
public import DZ436.P0171
public import DZ436.P0180
public import DZ436.P0201
public import DZ436.P0188
public import DZ436.P0198
public import DZ436.P0054
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import DZ436.P0100
public import DZ436.P0126
public import DZ436.P0053
public import DZ436.P0106
public import DZ436.P0135
public import Mathlib.NumberTheory.LocalField.Basic
public import DZ436.P0055
public import DZ436.P0204

@[expose] public section

-- Begin source: ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassFieldRealization
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Ray class fields
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTheory

universe u

/-- A finite abelian extension realizing the ray class group through a
Frobenius-normalized Artin isomorphism. -/
structure RayClassFieldRealization
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) where
  /-- The ray class field. -/
  extension : FiniteAbelianExtension K
  /-- The extension is unramified away from the modulus. -/
  unramifiedOutsideModulus :
    IsUnramifiedOutsideModulus K extension m
  /-- The Artin isomorphism for the ray class field. -/
  artinEquiv : RayClassGroup m ≃* (extension ≃ₐ[K] extension)
  /-- A prime class maps to arithmetic Frobenius. -/
  artin_frobenius :
    ∀ (v : HeightOneSpectrum (𝓞 K))
      (hv : v ∉ m.finitePart.support)
      (w : HeightOneSpectrum (𝓞 extension)),
      w.asIdeal.LiesOver v.asIdeal →
        artinEquiv (rayClassOfFinitePrime m v hv) =
          arithmeticFrobeniusAt (K := K) w

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.ConductorsAndRayClassFields.EmbedsInRayClassField
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Embedding into a ray class field
-/

namespace ClassFieldTheory

universe u v

/-- A finite extension embeds into a ray class field for `m`.  The existential
formulation avoids making a global choice of ray class field. -/
def EmbedsInRayClassField
    (K : Type u) [Field K] [NumberField K]
    (L : Type v) [Field L] [NumberField L] [Algebra K L]
    (m : RayClassModulus K) : Prop :=
  ∃ R : RayClassFieldRealization K m,
    Nonempty (L →ₐ[K] R.extension)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayArtin
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The ray Artin map
-/

noncomputable section

namespace ClassFieldTheory.RayClassFieldRealization

universe u

/-- The Frobenius-normalized ray Artin map. -/
def rayArtin
    {K : Type u} [Field K] [NumberField K]
    {m : RayClassModulus K}
    (R : RayClassFieldRealization K m) :
    RayClassGroup m →* (R.extension ≃ₐ[K] R.extension) :=
  R.artinEquiv.toMonoidHom

end ClassFieldTheory.RayClassFieldRealization

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassFieldDegree
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Degree of a ray class field

For any ray class field realization of `m`, its degree is the cardinality of
the ideal-theoretic ray class group.  The realization is explicit, so this
module does not depend on an implementation-level choice of field.
-/

open scoped Classical NumberField

noncomputable section

namespace ClassFieldTheory

universe u

/-- The ray class field has degree equal to the ray class number. -/
theorem rayClassField_degree
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K)
    (R : RayClassFieldRealization K m) :
    Module.finrank K R.extension = Nat.card (RayClassGroup m) := by
  calc
    Module.finrank K R.extension =
        Nat.card (R.extension ≃ₐ[K] R.extension) :=
      (IsGalois.card_aut_eq_finrank K R.extension).symm
    _ = Nat.card (RayClassGroup m) :=
      Nat.card_congr R.artinEquiv.symm.toEquiv

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsAbelianConductor
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Conductors of finite abelian extensions
-/

namespace ClassFieldTheory

universe u v

/-- A modulus is the conductor of a finite abelian extension when it is
exactly the least modulus whose ray class field contains the extension. -/
def IsAbelianConductor
    (K : Type u) [Field K] [NumberField K]
    (L : Type v) [Field L] [NumberField L] [Algebra K L]
    (c : RayClassModulus K) : Prop :=
  ∀ m : RayClassModulus K,
    EmbedsInRayClassField K L m ↔ c ≤ m

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.AbelianConductorRayClassFieldLe
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The conductor of a ray class field

The conductor of the ray class field for a modulus `m` is bounded above by
`m`. Equality need not hold: a modulus may contain redundant conditions.
-/

namespace ClassFieldTheory

universe u

/-- A ray class field's conductor is at most its defining modulus. -/
theorem IsAbelianConductor.le_rayClassFieldModulus
    {K : Type u} [Field K] [NumberField K]
    {m c : RayClassModulus K}
    (R : RayClassFieldRealization K m)
    (hc : IsAbelianConductor K R.extension c) :
    c ≤ m := by
  apply (hc m).mp
  exact ⟨R, ⟨AlgHom.id K R.extension⟩⟩

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.IsAbelianConductorUnique
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Uniqueness of the conductor

A finite abelian extension has at most one modulus that characterizes exactly
the ray class fields containing it.
-/

namespace ClassFieldTheory

universe u v

/-- The least modulus characterized by ray-class-field containment is unique. -/
theorem IsAbelianConductor.unique
    {K : Type u} [Field K] [NumberField K]
    {L : Type v} [Field L] [NumberField L] [Algebra K L]
    {c d : RayClassModulus K}
    (hc : IsAbelianConductor K L c)
    (hd : IsAbelianConductor K L d) : c = d := by
  apply le_antisymm
  · exact (hc d).mp ((hd d).mpr le_rfl)
  · exact (hd c).mp ((hc c).mpr le_rfl)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.All
section




















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

















set_option autoImplicit false

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.MathlibHilbertPairing
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Mathlib-facing local Hilbert pairing

The existing local Artin construction is transported to the public
power-class group and root-of-unity subgroup.
-/

noncomputable section

namespace ClassFieldTheory

variable (K : Type) [Field K]
variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The local norm-residue Hilbert symbol, expressed in Mathlib's
`rootsOfUnity` rather than the internal subgroup of units. -/
noncomputable def localHilbertSymbol
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    rootsOfUnity (n : ℕ) K :=
  (KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ))
    (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b)

/-- The descended local pairing, transported to Mathlib's
`PowerClassGroup` and `rootsOfUnity`. -/
noncomputable def localHilbertPairing
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    HilbertPairing K n :=
  ((MonoidHom.compHom (M := PowerClassGroup K n)
      (N := KummerTheory.nthRootsSubgroup K (n : ℕ))
      (P := rootsOfUnity (n : ℕ) K))
      (KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)).toMonoidHom).comp
    (LocalClassFieldTheory.Kummer.localHilbertPairing K n hnK hmu)

/-- The public pairing evaluates to the public Hilbert symbol on
representatives. -/
theorem localHilbertPairing_powerClass
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    localHilbertPairing K n hnK hmu (powerClass K n a) (powerClass K n b) =
      localHilbertSymbol K n hnK hmu a b := by
  let e := KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)
  change
    e (LocalClassFieldTheory.Kummer.localHilbertPairing K n hnK hmu
      (QuotientGroup.mk'
        (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range a)
      (QuotientGroup.mk'
        (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range b)) =
      e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b)
  exact congrArg e
    (LocalClassFieldTheory.Kummer.localHilbertPairing_apply
      K n hnK hmu a b)

/-- The local Hilbert symbol is multiplicative in its first variable. -/
theorem localHilbertSymbol_mul_left
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b c : Kˣ) :
    localHilbertSymbol K n hnK hmu (a * b) c =
      localHilbertSymbol K n hnK hmu a c *
        localHilbertSymbol K n hnK hmu b c := by
  let e := KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)
  let h := LocalClassFieldTheory.Kummer.localHilbertSymbolHom K n hnK hmu c
  change e (h (a * b)) = e (h a) * e (h b)
  calc
    e (h (a * b)) = e (h a * h b) := congrArg e (map_mul h a b)
    _ = e (h a) * e (h b) := map_mul e (h a) (h b)

/-- The local Hilbert symbol is multiplicative in its second variable. -/
theorem localHilbertSymbol_mul_right
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b c : Kˣ) :
    localHilbertSymbol K n hnK hmu a (b * c) =
      localHilbertSymbol K n hnK hmu a b *
        localHilbertSymbol K n hnK hmu a c := by
  let e := KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)
  change
    e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a (b * c)) =
      e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b) *
        e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a c)
  calc
    e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a (b * c)) =
        e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b *
          LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a c) :=
      congrArg e
        (LocalClassFieldTheory.Kummer.localHilbertSymbol_mul_right
          K n hnK hmu a b c)
    _ = e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b) *
        e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a c) :=
      map_mul e _ _

/-- The local Hilbert symbol satisfies the Steinberg relation
`(a, 1 - a) = 1`. -/
theorem localHilbertSymbol_steinberg
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : Kˣ) (h_one_sub : 1 - (a : K) ≠ 0) :
    localHilbertSymbol K n hnK hmu a
        (Units.mk0 (1 - (a : K)) h_one_sub) = 1 := by
  let e := KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)
  change
    e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a
      (Units.mk0 (1 - (a : K)) h_one_sub)) = 1
  calc
    e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a
        (Units.mk0 (1 - (a : K)) h_one_sub)) = e 1 :=
      congrArg e
        (LocalClassFieldTheory.Kummer.localHilbertSymbol_steinberg
          K n hnK hmu a h_one_sub)
    _ = 1 := map_one e

/-- The local Hilbert symbol is skew-symmetric. -/
theorem localHilbertSymbol_skew
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    localHilbertSymbol K n hnK hmu a b =
      (localHilbertSymbol K n hnK hmu b a)⁻¹ := by
  let e := KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)
  change
    e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b) =
      (e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu b a))⁻¹
  calc
    e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b) =
        e ((LocalClassFieldTheory.Kummer.localHilbertSymbol
          K n hnK hmu b a)⁻¹) :=
      congrArg e
        (LocalClassFieldTheory.Kummer.localHilbertSymbol_skew
          K n hnK hmu a b)
    _ = (e (LocalClassFieldTheory.Kummer.localHilbertSymbol
        K n hnK hmu b a))⁻¹ := map_inv e _

/-- The common left kernel of the local Hilbert symbol is the subgroup of
`n`-th powers. -/
theorem localHilbertSymbol_left_kernel
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) :
    (∀ b : Kˣ, localHilbertSymbol K n hnK hmu a b = 1) ↔
      a ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  let e := KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)
  constructor
  · intro h
    apply (LocalClassFieldTheory.Kummer.localHilbertSymbol_left_kernel
      K n hnK hmu a).1
    intro b
    apply e.injective
    calc
      e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b) =
          localHilbertSymbol K n hnK hmu a b := rfl
      _ = 1 := h b
      _ = e 1 := (map_one e).symm
  · intro ha b
    have hInternal :=
      (LocalClassFieldTheory.Kummer.localHilbertSymbol_left_kernel
        K n hnK hmu a).2 ha b
    calc
      localHilbertSymbol K n hnK hmu a b =
          e (LocalClassFieldTheory.Kummer.localHilbertSymbol
            K n hnK hmu a b) := rfl
      _ = e 1 := congrArg e hInternal
      _ = 1 := map_one e

/-- The common right kernel of the local Hilbert symbol is the subgroup of
`n`-th powers. -/
theorem localHilbertSymbol_right_kernel
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    (∀ a : Kˣ, localHilbertSymbol K n hnK hmu a b = 1) ↔
      b ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  let e := KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)
  constructor
  · intro h
    apply (LocalClassFieldTheory.Kummer.localHilbertSymbol_right_kernel
      K n hnK hmu b).1
    intro a
    apply e.injective
    calc
      e (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b) =
          localHilbertSymbol K n hnK hmu a b := rfl
      _ = 1 := h a
      _ = e 1 := (map_one e).symm
  · intro hb a
    have hInternal :=
      (LocalClassFieldTheory.Kummer.localHilbertSymbol_right_kernel
        K n hnK hmu b).2 hb a
    calc
      localHilbertSymbol K n hnK hmu a b =
          e (LocalClassFieldTheory.Kummer.localHilbertSymbol
            K n hnK hmu a b) := rfl
      _ = e 1 := congrArg e hInternal
      _ = 1 := map_one e

/-- The local Hilbert pairing separates power classes in both variables. -/
theorem localHilbertPairing_nondegenerate
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (∀ a : PowerClassGroup K n,
      (∀ b : PowerClassGroup K n,
        localHilbertPairing K n hnK hmu a b = 1) → a = 1) ∧
    (∀ b : PowerClassGroup K n,
      (∀ a : PowerClassGroup K n,
        localHilbertPairing K n hnK hmu a b = 1) → b = 1) := by
  let e := KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)
  let B := LocalClassFieldTheory.Kummer.localHilbertPairing K n hnK hmu
  have hB := LocalClassFieldTheory.Kummer.localHilbertPairing_nondegenerate
    K n hnK hmu
  constructor
  · intro a ha
    apply hB.1 a
    intro b
    apply e.injective
    calc
      e (B a b) = localHilbertPairing K n hnK hmu a b := rfl
      _ = 1 := ha b
      _ = e 1 := (map_one e).symm
  · intro b hb
    apply hB.2 b
    intro a
    apply e.injective
    calc
      e (B a b) = localHilbertPairing K n hnK hmu a b := rfl
      _ = 1 := hb a
      _ = e 1 := (map_one e).symm

/-- A local Hilbert symbol vanishes exactly when its second argument is a
norm from the canonical, possibly reducible Kummer algebra of the first. -/
theorem localHilbertSymbol_eq_one_iff_isKummerNorm
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    localHilbertSymbol K n hnK hmu a b = 1 ↔ IsKummerNorm K n a b := by
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  let e := KummerTheory.nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)
  have hmap : localHilbertSymbol K n hnK hmu a b = 1 ↔
      LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b = 1 := by
    change e (LocalClassFieldTheory.Kummer.localHilbertSymbol
      K n hnK hmu a b) = 1 ↔ _
    rw [← map_one e, e.injective.eq_iff]
  have hskew : LocalClassFieldTheory.Kummer.localHilbertSymbol
      K n hnK hmu a b = 1 ↔
      LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu b a = 1 := by
    rw [LocalClassFieldTheory.Kummer.localHilbertSymbol_skew K n hnK hmu a b]
    simp only [inv_eq_one]
  have hnorm : b ∈ LocalFieldTheory.localNormSubgroup K E ↔
      ∃ z : Eˣ, Algebra.norm K (z : E) = (b : K) := by
    change (∃ z : Eˣ, LocalFieldTheory.normUnits K E z = b) ↔ _
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      exact congrArg (fun u : Kˣ => (u : K)) hz
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      apply Units.ext
      exact hz
  calc
    localHilbertSymbol K n hnK hmu a b = 1 ↔
        LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu a b = 1 :=
      hmap
    _ ↔ LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu b a = 1 :=
      hskew
    _ ↔ b ∈ LocalFieldTheory.localNormSubgroup K E :=
      LocalClassFieldTheory.Kummer.localHilbertSymbol_eq_one_iff_mem_localNormSubgroup
        K n hnK hmu b a
    _ ↔ (∃ z : Eˣ, Algebra.norm K (z : E) = (b : K)) := hnorm
    _ ↔ IsKummerNorm K n a b :=
      (LocalClassFieldTheory.Kummer.adjoinRoot_norm_iff_chosenSimpleKummerNorm
        K n hnK hmu a b).symm

/-- The Mathlib-facing local Hilbert pairing obeys all local algebraic laws,
including the canonical Kummer norm-residue criterion. -/
theorem localHilbertPairing_isLocalHilbertPairing
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    HilbertPairing.IsLocalHilbertPairing
      (localHilbertPairing K n hnK hmu) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    change localHilbertPairing K n hnK hmu (powerClass K n a)
      (powerClass K n (Units.mk0 (1 - (a : K)) ha)) = 1
    rw [localHilbertPairing_powerClass]
    exact localHilbertSymbol_steinberg K n hnK hmu a ha
  · intro x y
    refine QuotientGroup.induction_on x ?_
    intro a
    refine QuotientGroup.induction_on y ?_
    intro b
    change localHilbertPairing K n hnK hmu
      (powerClass K n a) (powerClass K n b) =
        (localHilbertPairing K n hnK hmu
          (powerClass K n b) (powerClass K n a))⁻¹
    rw [localHilbertPairing_powerClass, localHilbertPairing_powerClass]
    exact localHilbertSymbol_skew K n hnK hmu a b
  · exact localHilbertPairing_nondegenerate K n hnK hmu
  · intro a b
    change localHilbertPairing K n hnK hmu (powerClass K n a)
      (powerClass K n b) = 1 ↔ IsKummerNorm K n a b
    rw [localHilbertPairing_powerClass]
    exact localHilbertSymbol_eq_one_iff_isKummerNorm K n hnK hmu a b

end ClassFieldTheory

namespace ClassFieldTheory

/-- After mapping the public Hilbert value into the simple Kummer extension,
it is the quotient of the Artin image of the chosen root by that root.
The left pairing argument is the input to the canonical local Artin map. -/
theorem localHilbertPairing_artin_rootQuotient
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a b : Kˣ) :
    let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
    Units.map (algebraMap K E).toMonoidHom
        (localHilbertPairing K n hnK hmu
          (powerClass K n b) (powerClass K n a)).1 =
      KummerTheory.rootQuotient
        (K := K) (L := E)
        (KummerTheory.chosenSimpleKummerRootUnit K n hnK a)
        (LocalClassFieldTheory.Kummer.chosenSimpleKummerNormResidueAutomorphism
          K n hnK hmu a b) := by
  dsimp only
  rw [localHilbertPairing_powerClass]
  have h := congrArg Subtype.val
    (LocalClassFieldTheory.Kummer.localHilbertSymbol_map_eq_rootQuotient
      K n hnK hmu b a)
  change
    Units.map
      (algebraMap K (KummerTheory.chosenSimpleKummerExtension K n hnK a)).toMonoidHom
      (LocalClassFieldTheory.Kummer.localHilbertSymbol K n hnK hmu b a).1 =
      KummerTheory.rootQuotient
        (K := K) (L := KummerTheory.chosenSimpleKummerExtension K n hnK a)
        (KummerTheory.chosenSimpleKummerRootUnit K n hnK a)
        (LocalClassFieldTheory.Kummer.chosenSimpleKummerNormResidueAutomorphism
          K n hnK hmu a b) at h
  exact h

/-- The public Type 0 Hilbert value agrees with the Artin root quotient for
any root of `a` in the chosen simple Kummer extension, not only the root
used to construct that extension. The pairing remains Artin-first. -/
theorem localHilbertPairing_artin_rootQuotient_of_same_pow
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a b : Kˣ)
    (u : (KummerTheory.chosenSimpleKummerExtension K n hnK a)ˣ)
    (hu : u ^ (n : ℕ) =
      Units.map
        (algebraMap K (KummerTheory.chosenSimpleKummerExtension K n hnK a)).toMonoidHom
        a) :
    Units.map
        (algebraMap K (KummerTheory.chosenSimpleKummerExtension K n hnK a)).toMonoidHom
        (localHilbertPairing K n hnK hmu
          (powerClass K n b) (powerClass K n a)).1 =
      KummerTheory.rootQuotient
        (K := K) (L := KummerTheory.chosenSimpleKummerExtension K n hnK a)
        u
        (LocalClassFieldTheory.Kummer.chosenSimpleKummerNormResidueAutomorphism
          K n hnK hmu a b) := by
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  let beta : Eˣ := KummerTheory.chosenSimpleKummerRootUnit K n hnK a
  let sigma : E ≃ₐ[K] E :=
    LocalClassFieldTheory.Kummer.chosenSimpleKummerNormResidueAutomorphism
      K n hnK hmu a b
  have hbeta : beta ^ (n : ℕ) = Units.map (algebraMap K E).toMonoidHom a :=
    KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK a
  change u ^ (n : ℕ) = Units.map (algebraMap K E).toMonoidHom a at hu
  have hpow : (u / beta) ^ (n : ℕ) = 1 :=
    KummerTheory.div_pow_eq_one_of_pow_eq_pow (hu.trans hbeta.symm)
  obtain ⟨zeta, hzeta⟩ :=
    (KummerTheory.nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := E) n hmu) (u / beta) hpow
  have hquot : KummerTheory.rootQuotient (K := K) (L := E)
      (u / beta) sigma = 1 := by
    rw [← hzeta]
    exact KummerTheory.rootQuotient_algebraMap_unit zeta sigma
  have hroot : KummerTheory.rootQuotient (K := K) (L := E) u sigma =
      KummerTheory.rootQuotient (K := K) (L := E) beta sigma :=
    div_eq_one.mp
      ((KummerTheory.rootQuotient_changeRoot (K := K) (L := E)
        u beta sigma).trans hquot)
  have hchosen :
      Units.map (algebraMap K E).toMonoidHom
          (localHilbertPairing K n hnK hmu
            (powerClass K n b) (powerClass K n a)).1 =
        KummerTheory.rootQuotient (K := K) (L := E) beta sigma := by
    simpa only [E, beta, sigma] using
      (localHilbertPairing_artin_rootQuotient K n hnK hmu a b)
  exact hchosen.trans hroot.symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.SmallHilbertPairingTransport
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Transport of Hilbert pairings across field equivalences

The Type 0 local construction can be applied to a small representative of a
local field.  This file transports its public power-class and Kummer-norm
statements back across the field equivalence.
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- A field equivalence identifies the groups of `n`-th power classes. -/
noncomputable def powerClassGroupEquivOfRingEquiv
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+) :
    PowerClassGroup F n ≃* PowerClassGroup G n := by
  let eu : Fˣ ≃* Gˣ := Units.mapEquiv e.toMulEquiv
  let NF : Subgroup Fˣ := (powMonoidHom (n : ℕ) : Fˣ →* Fˣ).range
  let NG : Subgroup Gˣ := (powMonoidHom (n : ℕ) : Gˣ →* Gˣ).range
  have hfg : NF ≤ NG.comap eu.toMonoidHom := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    change eu (y ^ (n : ℕ)) ∈ NG
    exact ⟨eu y, by simp⟩
  have hgf : NG ≤ NF.comap eu.symm.toMonoidHom := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    change eu.symm (y ^ (n : ℕ)) ∈ NF
    exact ⟨eu.symm y, by simp⟩
  let fwd : Fˣ ⧸ NF →* Gˣ ⧸ NG :=
    QuotientGroup.map NF NG eu.toMonoidHom hfg
  let bwd : Gˣ ⧸ NG →* Fˣ ⧸ NF :=
    QuotientGroup.map NG NF eu.symm.toMonoidHom hgf
  change (Fˣ ⧸ NF) ≃* (Gˣ ⧸ NG)
  refine MonoidHom.toMulEquiv fwd bwd ?_ ?_
  · ext x
    simp [fwd, bwd]
  · ext x
    simp [fwd, bwd]

/-- A field equivalence identifies the `n`-th roots of unity. -/
noncomputable def rootsOfUnityEquivOfRingEquiv
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty) :
    rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) G := by
  letI : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  exact rootsOfUnityEquivOfPrimitiveRoots e.injective hmu

/-- The image of a representative under the induced power-class equivalence. -/
theorem powerClassGroupEquivOfRingEquiv_powerClass
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+) (a : Fˣ) :
    powerClassGroupEquivOfRingEquiv e n (powerClass F n a) =
      powerClass G n (Units.mapEquiv e.toMulEquiv a) := by
  rfl

/-- A representative pulled back from the target power-class group. -/
theorem powerClassGroupEquivOfRingEquiv_symm_powerClass
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+) (a : Gˣ) :
    (powerClassGroupEquivOfRingEquiv e n).symm (powerClass G n a) =
      powerClass F n ((Units.mapEquiv e.toMulEquiv).symm a) := by
  apply (powerClassGroupEquivOfRingEquiv e n).injective
  rw [MulEquiv.apply_symm_apply, powerClassGroupEquivOfRingEquiv_powerClass]
  simp only [MulEquiv.apply_symm_apply]

/-- Kummer-algebra norm membership is invariant under a field equivalence,
even when the Kummer polynomial is reducible. -/
theorem isKummerNorm_iff_of_ringEquiv
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+) (a b : Fˣ) :
    IsKummerNorm F n a b ↔
      IsKummerNorm G n
        (Units.mapEquiv e.toMulEquiv a)
        (Units.mapEquiv e.toMulEquiv b) := by
  let eu : Fˣ ≃* Gˣ := Units.mapEquiv e.toMulEquiv
  let pF : Polynomial F := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : F)
  let pG : Polynomial G := Polynomial.X ^ (n : ℕ) - Polynomial.C (eu a : G)
  have hpmap : pF.map e.toRingHom = pG := by
    simp [pF, pG, eu, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Units.coe_mapEquiv]
  let eqv : AdjoinRoot pF ≃+* AdjoinRoot pG :=
    AdjoinRoot.mapRingEquiv e pF pG (Associated.of_eq hpmap)
  have hcomp : RingHom.comp (algebraMap G (AdjoinRoot pG)) e.toRingHom =
      RingHom.comp eqv.toRingHom (algebraMap F (AdjoinRoot pF)) := by
    ext x
    simp [eqv, AdjoinRoot.algebraMap_eq]
  have hnorm (y : AdjoinRoot pF) :
      e (Algebra.norm F y) = Algebra.norm G (eqv y) := by
    have h := Algebra.norm_eq_of_equiv_equiv e eqv hcomp y
    exact (congrArg e h).trans (e.apply_symm_apply _)
  change (∃ y : (AdjoinRoot pF)ˣ, Algebra.norm F (y : AdjoinRoot pF) = (b : F)) ↔
    ∃ z : (AdjoinRoot pG)ˣ, Algebra.norm G (z : AdjoinRoot pG) = (eu b : G)
  constructor
  · rintro ⟨y, hy⟩
    let z : (AdjoinRoot pG)ˣ := Units.mapEquiv eqv.toMulEquiv y
    refine ⟨z, ?_⟩
    change Algebra.norm G (eqv (y : AdjoinRoot pF)) = (eu b : G)
    calc
      Algebra.norm G (eqv (y : AdjoinRoot pF)) =
          e (Algebra.norm F (y : AdjoinRoot pF)) := (hnorm _).symm
      _ = e (b : F) := congrArg e hy
      _ = (eu b : G) := by simp [eu]
  · rintro ⟨z, hz⟩
    let y : (AdjoinRoot pF)ˣ := (Units.mapEquiv eqv.toMulEquiv).symm z
    refine ⟨y, ?_⟩
    apply e.injective
    calc
      e (Algebra.norm F (y : AdjoinRoot pF)) =
          Algebra.norm G (eqv (y : AdjoinRoot pF)) := hnorm _
      _ = Algebra.norm G (z : AdjoinRoot pG) := by
            congr 1
            simp [y]
      _ = (eu b : G) := hz
      _ = e (b : F) := by simp [eu]

/-- Pull a pairing on power classes across an equivalence of base fields. -/
noncomputable def hilbertPairingOfRingEquiv
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (B : HilbertPairing F n) : HilbertPairing G n :=
  let pF := PowerClassGroup F n
  let pG := PowerClassGroup G n
  let rF := rootsOfUnity (n : ℕ) F
  let rG := rootsOfUnity (n : ℕ) G
  let ep := powerClassGroupEquivOfRingEquiv e n
  let er := rootsOfUnityEquivOfRingEquiv e n hmu
  ((MonoidHom.compHom (M := pG) (N := rF) (P := rG)) er.toMonoidHom).comp
    (((MonoidHom.compHom' (M := pG) (N := pF) (P := rF))
      ep.symm.toMonoidHom).comp (B.comp ep.symm.toMonoidHom))

/-- Evaluation of a transported Hilbert pairing. -/
theorem hilbertPairingOfRingEquiv_apply
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (B : HilbertPairing F n)
    (x y : PowerClassGroup G n) :
    hilbertPairingOfRingEquiv e n hmu B x y =
      rootsOfUnityEquivOfRingEquiv e n hmu
        (B ((powerClassGroupEquivOfRingEquiv e n).symm x)
          ((powerClassGroupEquivOfRingEquiv e n).symm y)) := by
  rfl

/-- The Steinberg relation is preserved by base-field equivalence. -/
theorem hilbertPairingOfRingEquiv_isSteinberg
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (B : HilbertPairing F n) (hB : B.IsSteinberg) :
    (hilbertPairingOfRingEquiv e n hmu B).IsSteinberg := by
  let eu : Fˣ ≃* Gˣ := Units.mapEquiv e.toMulEquiv
  let er := rootsOfUnityEquivOfRingEquiv e n hmu
  intro a ha
  let a0 : Fˣ := eu.symm a
  have ha0 : 1 - (a0 : F) ≠ 0 := by
    intro hz
    apply ha
    have hzG := congrArg e hz
    simpa [a0, eu] using hzG
  let c0 : Fˣ := Units.mk0 (1 - (a0 : F)) ha0
  have hc0 : eu.symm (Units.mk0 (1 - (a : G)) ha) = c0 := by
    apply Units.ext
    change e.symm (1 - (a : G)) = 1 - (a0 : F)
    simp [a0, eu]
  change hilbertPairingOfRingEquiv e n hmu B (powerClass G n a)
    (powerClass G n (Units.mk0 (1 - (a : G)) ha)) = 1
  rw [hilbertPairingOfRingEquiv_apply,
    powerClassGroupEquivOfRingEquiv_symm_powerClass,
    powerClassGroupEquivOfRingEquiv_symm_powerClass, hc0]
  change er (B.symbol a0 c0) = 1
  rw [hB a0 ha0, map_one]

/-- Skew-symmetry is preserved by base-field equivalence. -/
theorem hilbertPairingOfRingEquiv_isSkewSymmetric
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (B : HilbertPairing F n) (hB : B.IsSkewSymmetric) :
    (hilbertPairingOfRingEquiv e n hmu B).IsSkewSymmetric := by
  intro x y
  rw [hilbertPairingOfRingEquiv_apply, hilbertPairingOfRingEquiv_apply]
  rw [hB ((powerClassGroupEquivOfRingEquiv e n).symm x)
      ((powerClassGroupEquivOfRingEquiv e n).symm y), map_inv]

/-- Nondegeneracy in both variables is preserved by field equivalence. -/
theorem hilbertPairingOfRingEquiv_isNondegenerate
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (B : HilbertPairing F n) (hB : B.IsNondegenerate) :
    (hilbertPairingOfRingEquiv e n hmu B).IsNondegenerate := by
  let ep := powerClassGroupEquivOfRingEquiv e n
  let er := rootsOfUnityEquivOfRingEquiv e n hmu
  constructor
  · intro x hx
    have hx0 : ep.symm x = 1 := by
      apply hB.1
      intro y
      have hxy := hx (ep y)
      rw [hilbertPairingOfRingEquiv_apply, ep.symm_apply_apply] at hxy
      apply er.injective
      simpa only [map_one] using hxy
    calc
      x = ep (ep.symm x) := (ep.apply_symm_apply x).symm
      _ = ep 1 := congrArg ep hx0
      _ = 1 := map_one ep
  · intro y hy
    have hy0 : ep.symm y = 1 := by
      apply hB.2
      intro x
      have hxy := hy (ep x)
      rw [hilbertPairingOfRingEquiv_apply, ep.symm_apply_apply] at hxy
      apply er.injective
      simpa only [map_one] using hxy
    calc
      y = ep (ep.symm y) := (ep.apply_symm_apply y).symm
      _ = ep 1 := congrArg ep hy0
      _ = 1 := map_one ep

/-- The canonical Kummer norm-residue law is preserved by field equivalence. -/
theorem hilbertPairingOfRingEquiv_satisfiesNormResidueCriterion
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (B : HilbertPairing F n) (hB : B.SatisfiesNormResidueCriterion) :
    (hilbertPairingOfRingEquiv e n hmu B).SatisfiesNormResidueCriterion := by
  let eu : Fˣ ≃* Gˣ := Units.mapEquiv e.toMulEquiv
  let er := rootsOfUnityEquivOfRingEquiv e n hmu
  intro a b
  let a0 : Fˣ := eu.symm a
  let b0 : Fˣ := eu.symm b
  have htr : (hilbertPairingOfRingEquiv e n hmu B).symbol a b = 1 ↔
      B.symbol a0 b0 = 1 := by
    change hilbertPairingOfRingEquiv e n hmu B
      (powerClass G n a) (powerClass G n b) = 1 ↔ _
    rw [hilbertPairingOfRingEquiv_apply,
      powerClassGroupEquivOfRingEquiv_symm_powerClass,
      powerClassGroupEquivOfRingEquiv_symm_powerClass]
    change er (B.symbol a0 b0) = 1 ↔ B.symbol a0 b0 = 1
    rw [← map_one er, er.injective.eq_iff]
  calc
    (hilbertPairingOfRingEquiv e n hmu B).symbol a b = 1 ↔
        B.symbol a0 b0 = 1 := htr
    _ ↔ IsKummerNorm F n a0 b0 := hB a0 b0
    _ ↔ IsKummerNorm G n a b := by
      have ha : Units.mapEquiv e.toMulEquiv a0 = a :=
        eu.apply_symm_apply a
      have hb : Units.mapEquiv e.toMulEquiv b0 = b :=
        eu.apply_symm_apply b
      simpa only [ha, hb] using
        (isKummerNorm_iff_of_ringEquiv e n a0 b0)

/-- All public local-pairing properties are invariant under a field
equivalence. -/
theorem hilbertPairingOfRingEquiv_isLocalHilbertPairing
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (B : HilbertPairing F n)
    (hB : HilbertPairing.IsLocalHilbertPairing B) :
    HilbertPairing.IsLocalHilbertPairing
      (hilbertPairingOfRingEquiv e n hmu B) := by
  exact ⟨hilbertPairingOfRingEquiv_isSteinberg e n hmu B hB.1,
    hilbertPairingOfRingEquiv_isSkewSymmetric e n hmu B hB.2.1,
    hilbertPairingOfRingEquiv_isNondegenerate e n hmu B hB.2.2.1,
    hilbertPairingOfRingEquiv_satisfiesNormResidueCriterion e n hmu B hB.2.2.2⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.PowerClassGroupFinite
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Finiteness of local power classes

The nonzero residue of the exponent in a nonarchimedean local field makes its
multiplicative `n`-th-power quotient finite. This is the finiteness input for
turning a nondegenerate Hilbert pairing into a perfect pairing.
-/

namespace ClassFieldTheory

universe u

/-- The power-class group of a nonarchimedean local field is finite when
the exponent is nonzero in the field. -/
theorem powerClassGroup_finite
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) :
    Finite (PowerClassGroup K n) := by
  let : Small.{0} K := LocalFieldTheory.nonarchimedeanLocalField_small K
  let S := Shrink.{0} K
  let : ValuativeRel S := LocalFieldTheory.shrinkLocalFieldValuativeRel K
  let : IsNonarchimedeanLocalField S :=
    LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField K
  let e : S ≃+* K := Shrink.ringEquiv K
  have hnS : ((n : ℕ) : S) ≠ 0 := by
    intro hz
    apply hnK
    have hzK := congrArg e hz
    simpa [e] using hzK
  let : Finite (PowerClassGroup S n) := by
    change Finite (Sˣ ⧸ (powMonoidHom (n : ℕ) : Sˣ →* Sˣ).range)
    exact LocalFieldTheory.finite_nthPowerQuotient_of_natCast_ne_zero
      S (n : ℕ) hnS
  exact Finite.of_equiv (PowerClassGroup S n)
    (powerClassGroupEquivOfRingEquiv e n).toEquiv

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceAdicLocalField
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
# Local-field structure on a finite adic completion

The distinguished integer-valued valuation on a number-field completion
provides the valuation relation required by local reciprocity.  The
valuation relation is passed explicitly, not registered globally.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u

/-- The valuation relation induced by the canonical discrete valuation on
the completion at a finite place. -/
@[reducible]
def finitePlaceCompletionValuativeRel
    (F : Type u) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    ValuativeRel (v.adicCompletion F) :=
  ValuativeRel.ofValuation
    (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)))

/-- The canonical finite adic completion is a nonarchimedean local field for
its distinguished valuation. -/
theorem finitePlaceCompletionIsNonarchimedeanLocalField
    (F : Type u) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    @IsNonarchimedeanLocalField (v.adicCompletion F) inferInstance
      (finitePlaceCompletionValuativeRel F v) inferInstance := by
  let C := v.adicCompletion F
  let ν : Valuation C (WithZero (Multiplicative ℤ)) := Valued.v
  let _ : ν.IsNontrivial := inferInstance
  let _ : ValuativeRel C := finitePlaceCompletionValuativeRel F v
  let _ : ν.Compatible := Valuation.Compatible.ofValuation ν
  let _ : ValuativeRel.IsNontrivial C :=
    (ValuativeRel.isNontrivial_iff_isNontrivial ν).2 inferInstance
  let _ : IsValuativeTopology C :=
    LocalFieldTheory.isValuativeTopology_of_valued_ofValuation
      C (WithZero (Multiplicative ℤ))
  exact
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }

end ClassFieldTheory

section CompletionComparison

open LocalClassFieldTheory

variable (F : Type) [Field F] [NumberField F]
variable (v : HeightOneSpectrum (𝓞 F))

local instance finitePlaceCompletionComparisonSourceValuativeRel :
    ValuativeRel (HeightOneSpectrum.adicAbv F v).Completion :=
  GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v

local instance finitePlaceCompletionComparisonTargetValuativeRel :
    ValuativeRel (v.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F v

/-- The canonical equivalence between the two finite-completion models
respects their chosen valuation relations. -/
theorem finitePlaceCompletion_semilinearValuationCompatible :
    SemilinearValuationCompatible
      (HeightOneSpectrum.adicAbv F v).Completion
      (v.adicCompletion F)
      (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv := by
  let C := (HeightOneSpectrum.adicAbv F v).Completion
  let C' := v.adicCompletion F
  let e := (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv
  let _ : Algebra C C' := e.toRingHom.toAlgebra
  change (ValuativeRel.valuation C).HasExtension (ValuativeRel.valuation C')
  constructor
  intro x y
  change ValuativeRel.valuation C x ≤ ValuativeRel.valuation C y ↔
    ValuativeRel.valuation C' (e x) ≤ ValuativeRel.valuation C' (e y)
  rw [← Valuation.Compatible.vle_iff_le, ← Valuation.Compatible.vle_iff_le]
  change ‖x‖₊ ≤ ‖y‖₊ ↔
    (Valued.v : Valuation C' (WithZero (Multiplicative ℤ))) (e x) ≤ Valued.v (e y)
  rw [← Valued.toNormedField.norm_le_iff]
  change ‖x‖ ≤ ‖y‖ ↔ ‖relativeFinitePlaceCompletionRingEquiv v x‖ ≤
    ‖relativeFinitePlaceCompletionRingEquiv v y‖
  rw [relativeFinitePlaceCompletionRingEquiv_norm,
    relativeFinitePlaceCompletionRingEquiv_norm]

end CompletionComparison

namespace ClassFieldTheory

/-- At each finite place, transport the local Hilbert pairing from the
absolute-value completion to Mathlib's adic completion. -/
def finitePlaceAdicHilbertPairingFamily
    (F : Type) [Field F] [NumberField F]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty) :
    GlobalHilbertPairingFamily F n := by
  intro v
  let C := (HeightOneSpectrum.adicAbv F v).Completion
  letI : ValuativeRel C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
  letI : IsNonarchimedeanLocalField C :=
    GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  letI : CharZero C :=
    charZero_of_injective_algebraMap (algebraMap F C).injective
  have hnC : ((n : ℕ) : C) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr n.ne_zero
  have hmuC : (primitiveRoots (n : ℕ) C).Nonempty := by
    obtain ⟨ζ, hζ⟩ := hmu
    exact ⟨algebraMap F C ζ,
      (mem_primitiveRoots n.pos).2
        (((mem_primitiveRoots n.pos).1 hζ).map_of_injective
          (algebraMap F C).injective)⟩
  exact hilbertPairingOfRingEquiv
    (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv n hmuC
    (localHilbertPairing C n hnC hmuC)

/-- Every finite member of the transported family satisfies the local
Steinberg, skew-symmetry, nondegeneracy, and Kummer norm-residue laws. -/
theorem finitePlaceAdicHilbertPairingFamily_isLocallyHilbert
    (F : Type) [Field F] [NumberField F]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty) :
    GlobalHilbertPairingFamily.IsLocallyHilbert F
      (finitePlaceAdicHilbertPairingFamily F n hmu) := by
  intro v
  let C := (HeightOneSpectrum.adicAbv F v).Completion
  exact
    letI : ValuativeRel C :=
      GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel v
    letI : IsNonarchimedeanLocalField C :=
      GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
    letI : CharZero C :=
      charZero_of_injective_algebraMap (algebraMap F C).injective
    have hnC : ((n : ℕ) : C) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    have hmuC : (primitiveRoots (n : ℕ) C).Nonempty := by
      obtain ⟨ζ, hζ⟩ := hmu
      exact ⟨algebraMap F C ζ,
        (mem_primitiveRoots n.pos).2
          (((mem_primitiveRoots n.pos).1 hζ).map_of_injective
            (algebraMap F C).injective)⟩
    show HilbertPairing.IsLocalHilbertPairing (hilbertPairingOfRingEquiv
      (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv n hmuC
      (localHilbertPairing C n hnC hmuC)) from
      hilbertPairingOfRingEquiv_isLocalHilbertPairing
        (relativeFinitePlaceCompletionAlgEquiv v).toRingEquiv n hmuC
        (localHilbertPairing C n hnC hmuC)
        (localHilbertPairing_isLocalHilbertPairing C n hnC hmuC)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.HilbertFiniteFactorNaturality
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
# Naturality of the finite Hilbert factor

The factor obtained by evaluating a local pairing on global units commutes
with equivalences of both the number fields and their completions. The
commuting square for the two field embeddings is the only geometric input.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- Transporting a local Hilbert pairing through a compatible equivalence of
completions transports its finite factor through the equivalence of global
roots of unity. -/
theorem globalHilbertPairingFamily_finiteFactor_congr
    {F : Type u} {G : Type v}
    [Field F] [NumberField F] [Field G] [NumberField G]
    (e : F ≃+* G) (n : ℕ+)
    (hmuF : (primitiveRoots (n : ℕ) F).Nonempty)
    (hmuG : (primitiveRoots (n : ℕ) G).Nonempty)
    (v : HeightOneSpectrum (𝓞 F)) (W : HeightOneSpectrum (𝓞 G))
    (ec : v.adicCompletion F ≃+* W.adicCompletion G)
    (hcomm : ∀ x : F,
      ec (algebraMap F (v.adicCompletion F) x) =
        algebraMap G (W.adicCompletion G) (e x))
    (hmuC : (primitiveRoots (n : ℕ) (v.adicCompletion F)).Nonempty)
    (BF : GlobalHilbertPairingFamily F n)
    (BG : GlobalHilbertPairingFamily G n)
    (hB : BG W = hilbertPairingOfRingEquiv ec n hmuC (BF v))
    (a b : Fˣ) :
    rootsOfUnityEquivOfRingEquiv e n hmuF
        (GlobalHilbertPairingFamily.finiteFactor F BF hmuF v a b) =
      GlobalHilbertPairingFamily.finiteFactor G BG hmuG W
        (Units.mapEquiv e.toMulEquiv a)
        (Units.mapEquiv e.toMulEquiv b) := by
  let C := v.adicCompletion F
  let D := W.adicCompletion G
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let eFC : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) C :=
    rootsOfUnityEquivOfPrimitiveRoots (algebraMap F C).injective hmuF
  let eGD : rootsOfUnity (n : ℕ) G ≃* rootsOfUnity (n : ℕ) D :=
    rootsOfUnityEquivOfPrimitiveRoots (algebraMap G D).injective hmuG
  let eCD : rootsOfUnity (n : ℕ) C ≃* rootsOfUnity (n : ℕ) D :=
    rootsOfUnityEquivOfRingEquiv ec n hmuC
  let eFG : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) G :=
    rootsOfUnityEquivOfRingEquiv e n hmuF
  have hroots (z : rootsOfUnity (n : ℕ) F) :
      eGD (eFG z) = eCD (eFC z) := by
    apply Subtype.ext
    apply Units.ext
    change algebraMap G D (e ((z : Fˣ) : F)) =
      ec (algebraMap F C ((z : Fˣ) : F))
    exact (hcomm _).symm
  have hunit (x : Fˣ) :
      (Units.mapEquiv ec.toMulEquiv).symm
          (Units.map (algebraMap G D).toMonoidHom
            (Units.mapEquiv e.toMulEquiv x)) =
        Units.map (algebraMap F C).toMonoidHom x := by
    apply Units.ext
    apply ec.injective
    change ec (ec.symm (algebraMap G D (e (x : F)))) =
      ec (algebraMap F C (x : F))
    rw [ec.apply_symm_apply]
    exact (hcomm _).symm
  apply eGD.injective
  change eGD (eFG (eFC.symm
      (BF v
        (powerClass C n
          (Units.map (algebraMap F C).toMonoidHom a))
        (powerClass C n
          (Units.map (algebraMap F C).toMonoidHom b))))) =
    eGD (eGD.symm
      (BG W
        (powerClass D n
          (Units.map (algebraMap G D).toMonoidHom
            (Units.mapEquiv e.toMulEquiv a)))
        (powerClass D n
          (Units.map (algebraMap G D).toMonoidHom
            (Units.mapEquiv e.toMulEquiv b)))))
  rw [eGD.apply_symm_apply, hroots, eFC.apply_symm_apply, hB,
    hilbertPairingOfRingEquiv_apply,
    powerClassGroupEquivOfRingEquiv_symm_powerClass,
    powerClassGroupEquivOfRingEquiv_symm_powerClass,
    hunit a, hunit b]

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfiniteHilbertFactorNaturality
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
# Naturality of the infinite Hilbert factor

The real-place sign in the explicit infinite Hilbert factor is unchanged
under an equivalence of number fields. This reindexes the infinite part of
the product formula when a field is replaced by a small model.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace ClassFieldTheory

universe u v

/-- Corresponding real embeddings assign the same real value to a field
element and its image under the field equivalence. -/
theorem infinitePlace_embedding_of_isReal_congr
    {F : Type u} {G : Type v} [Field F] [Field G]
    (e : F ≃+* G) (W : InfinitePlace G)
    (hv : ((infinitePlaceEquivOfRingEquiv e).symm W).IsReal)
    (hW : W.IsReal) (x : F) :
    InfinitePlace.embedding_of_isReal hv x =
      InfinitePlace.embedding_of_isReal hW (e x) := by
  apply Complex.ofReal_injective
  rw [InfinitePlace.embedding_of_isReal_apply,
    InfinitePlace.embedding_of_isReal_apply]
  change ((W.comap e.toRingHom).embedding) x = W.embedding (e x)
  rw [InfinitePlace.comap_embedding_of_isReal e.toRingHom hv]
  rfl

/-- The explicit infinite Hilbert factor commutes with equivalence of number
fields, including the exceptional quadratic real-place sign. -/
theorem globalInfinitePlaceHilbertSymbol_congr
    {F : Type u} {G : Type v}
    [Field F] [NumberField F] [Field G] [NumberField G]
    (e : F ≃+* G) (n : ℕ+)
    (hmuF : (primitiveRoots (n : ℕ) F).Nonempty)
    (W : InfinitePlace G) (a b : Fˣ) :
    rootsOfUnityEquivOfRingEquiv e n hmuF
        (globalInfinitePlaceHilbertSymbol F n
          ((infinitePlaceEquivOfRingEquiv e).symm W) a b) =
      globalInfinitePlaceHilbertSymbol G n W
        (Units.mapEquiv e.toMulEquiv a)
        (Units.mapEquiv e.toMulEquiv b) := by
  let v := (infinitePlaceEquivOfRingEquiv e).symm W
  let er := rootsOfUnityEquivOfRingEquiv e n hmuF
  change er (globalInfinitePlaceHilbertSymbol F n v a b) =
    globalInfinitePlaceHilbertSymbol G n W
      (Units.mapEquiv e.toMulEquiv a)
      (Units.mapEquiv e.toMulEquiv b)
  have hviff : v.IsReal ↔ W.IsReal := by
    change (W.comap e.toRingHom).IsReal ↔ W.IsReal
    exact InfinitePlace.isReal_comap_iff e
  by_cases hn : (n : ℕ) = 2
  · by_cases hW : W.IsReal
    · have hv : v.IsReal := hviff.mpr hW
      have haiff :
          InfinitePlace.embedding_of_isReal hv (a : F) < 0 ↔
            InfinitePlace.embedding_of_isReal hW
              ((Units.mapEquiv e.toMulEquiv a : Gˣ) : G) < 0 := by
        rw [show ((Units.mapEquiv e.toMulEquiv a : Gˣ) : G) = e (a : F) by
          simp]
        rw [infinitePlace_embedding_of_isReal_congr e W hv hW]
      have hbiff :
          InfinitePlace.embedding_of_isReal hv (b : F) < 0 ↔
            InfinitePlace.embedding_of_isReal hW
              ((Units.mapEquiv e.toMulEquiv b : Gˣ) : G) < 0 := by
        rw [show ((Units.mapEquiv e.toMulEquiv b : Gˣ) : G) = e (b : F) by
          simp]
        rw [infinitePlace_embedding_of_isReal_congr e W hv hW]
      by_cases ha : InfinitePlace.embedding_of_isReal hv (a : F) < 0
      · have haG := haiff.mp ha
        change InfinitePlace.embedding_of_isReal hW (e (a : F)) < 0 at haG
        by_cases hb : InfinitePlace.embedding_of_isReal hv (b : F) < 0
        · have hbG := hbiff.mp hb
          change InfinitePlace.embedding_of_isReal hW (e (b : F)) < 0 at hbG
          simp [globalInfinitePlaceHilbertSymbol, hn, hv,
            hW, ha, hb, haG, hbG]
          apply Subtype.ext
          apply Units.ext
          change e (-1 : F) = (-1 : G)
          simp
        · have hbG := fun h => hb (hbiff.mpr h)
          change ¬InfinitePlace.embedding_of_isReal hW (e (b : F)) < 0 at hbG
          simp [globalInfinitePlaceHilbertSymbol, hn, hv,
            hW, ha, hb, haG, hbG]
      · have haG := fun h => ha (haiff.mpr h)
        change ¬InfinitePlace.embedding_of_isReal hW (e (a : F)) < 0 at haG
        simp [globalInfinitePlaceHilbertSymbol, hn, hv,
          hW, ha, haG]
    · have hv : ¬v.IsReal := fun h => hW (hviff.mp h)
      simp [globalInfinitePlaceHilbertSymbol, hn, hv, hW]
  · simp [globalInfinitePlaceHilbertSymbol, hn]

end ClassFieldTheory

end

end
