-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0132
public import DZ436.P0106
public import DZ436.P0118
public import Mathlib.FieldTheory.KummerExtension
public import DZ436.P0187
public import DZ436.P0153
public import DZ436.P0179
public import DZ436.P0184
public import DZ436.P0161
public import DZ436.P0164
public import DZ436.P0163
public import DZ436.P0160
public import DZ436.P0154
public import DZ436.P0156
public import DZ436.P0158
public import DZ436.P0148
public import DZ436.P0127
public import DZ436.P0143
public import DZ436.P0165
public import DZ436.P0169
public import DZ436.P0174
public import DZ436.P0115

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.LocalHilbertSymbol
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Local Hilbert symbols

This file constructs the local Hilbert symbol from the public Kummer-theory
and local-reciprocity APIs.

For `b : Kˣ`, a root `β` of `X ^ n - b` is chosen in the separable closure
and the literal simple extension `K(β)` is formed.  If `K` contains the
`n`-th roots of unity, Kummer theory makes this extension finite abelian
Galois.  The Hilbert symbol is the root quotient of the local Artin
automorphism, transported back to `μₙ(K)`.
-/

noncomputable section

namespace LocalClassFieldTheory
namespace Kummer

open CyclicCohomology KummerTheory ClassFormation
open LocalFieldTheory LocalClassFieldTheory

variable (K : Type) [Field K]

variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The local Artin automorphism of the concrete Kummer extension. -/
noncomputable def chosenSimpleKummerNormResidueAutomorphism
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    Kˣ →* Gal((chosenSimpleKummerExtension K n hnK b)/K) := by
  let E := chosenSimpleKummerExtension K n hnK b
  letI : FiniteDimensional K E :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  letI : IsAbelianGalois K E :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  exact abelianLocalArtinMonoidHom K E

/-- The local Hilbert symbol `(a,b)ₙ`, valued in the actual subgroup
`μₙ(K)`. -/
noncomputable def localHilbertSymbol
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    nthRootsSubgroup K (n : ℕ) :=
  (nthRootsSubgroupEquivOfPrimitiveRoots
    K (chosenSimpleKummerExtension K n hnK b) n hmu).symm
      (chosenSimpleKummerRootCharacter K n hnK hmu b
        (chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a))

/-- For fixed `b`, the local Hilbert symbol is a homomorphism in its first
argument. -/
noncomputable def localHilbertSymbolHom
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    Kˣ →* nthRootsSubgroup K (n : ℕ) :=
  (nthRootsSubgroupEquivOfPrimitiveRoots
      K (chosenSimpleKummerExtension K n hnK b) n hmu).symm.toMonoidHom.comp
    ((chosenSimpleKummerRootCharacter K n hnK hmu b).comp
      (chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b))

@[simp]
theorem localHilbertSymbolHom_apply
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    localHilbertSymbolHom K n hnK hmu b a =
      localHilbertSymbol K n hnK hmu a b :=
  rfl

/-- Base change sends the Hilbert symbol to its defining root quotient. -/
theorem localHilbertSymbol_map_eq_rootQuotient
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    nthRootsSubgroupMap K (chosenSimpleKummerExtension K n hnK b) (n : ℕ)
        (localHilbertSymbol K n hnK hmu a b) =
      ⟨rootQuotient
          (K := K) (L := chosenSimpleKummerExtension K n hnK b)
          (chosenSimpleKummerRootUnit K n hnK b)
          (chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a),
        chosenSimpleKummer_rootQuotient_mem K n hnK b
          (chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a)⟩ := by
  change
    (nthRootsSubgroupEquivOfPrimitiveRoots
      K (chosenSimpleKummerExtension K n hnK b) n hmu)
        ((nthRootsSubgroupEquivOfPrimitiveRoots
          K (chosenSimpleKummerExtension K n hnK b) n hmu).symm
            (chosenSimpleKummerRootCharacter K n hnK hmu b
              (chosenSimpleKummerNormResidueAutomorphism
                K n hnK hmu b a))) = _
  rw [(nthRootsSubgroupEquivOfPrimitiveRoots
    K (chosenSimpleKummerExtension K n hnK b) n hmu).apply_symm_apply]
  exact
    chosenSimpleKummerRootCharacter_apply K n hnK hmu b
      (chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a)

/-- The local Artin automorphism acts on the chosen radical by
multiplication with the Hilbert symbol. -/
theorem normResidueAutomorphism_map_rootUnit_eq_hilbertSymbol_mul
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    let E := chosenSimpleKummerExtension K n hnK b
    let sigma : Gal(E/K) :=
      chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a
    let beta : Eˣ := chosenSimpleKummerRootUnit K n hnK b
    Units.map sigma beta =
      Units.map (algebraMap K E).toMonoidHom
          (localHilbertSymbol K n hnK hmu a b).1 * beta := by
  let E := chosenSimpleKummerExtension K n hnK b
  let sigma : Gal(E/K) :=
    chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a
  let beta : Eˣ := chosenSimpleKummerRootUnit K n hnK b
  change Units.map sigma beta =
    Units.map (algebraMap K E).toMonoidHom
      (localHilbertSymbol K n hnK hmu a b).1 * beta
  have hmap0 := congrArg Subtype.val
    (localHilbertSymbol_map_eq_rootQuotient K n hnK hmu a b)
  have hmap :
      Units.map (algebraMap K E).toMonoidHom
          (localHilbertSymbol K n hnK hmu a b).1 =
        rootQuotient (K := K) (L := E) beta sigma := by
    change
      Units.map
          (algebraMap K (chosenSimpleKummerExtension K n hnK b)).toMonoidHom
          (localHilbertSymbol K n hnK hmu a b).1 =
        rootQuotient
          (K := K) (L := chosenSimpleKummerExtension K n hnK b)
          (chosenSimpleKummerRootUnit K n hnK b)
          (chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a) at hmap0
    simpa only [E, beta, sigma] using hmap0
  rw [hmap]
  simpa only [AlgEquiv.smul_units_def] using
    (rootQuotient_mul_right
      (K := K) (L := E) beta sigma).symm

/-- Element-valued form of the defining Artin action. -/
theorem normResidueAutomorphism_apply_root_eq_hilbertSymbol_mul
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    let E := chosenSimpleKummerExtension K n hnK b
    let beta : E := (chosenSimpleKummerRootUnit K n hnK b : Eˣ)
    chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a beta =
      algebraMap K E ((localHilbertSymbol K n hnK hmu a b).1 : K) * beta := by
  let E := chosenSimpleKummerExtension K n hnK b
  let betaUnit : Eˣ := chosenSimpleKummerRootUnit K n hnK b
  have hunit :
      Units.map
          (chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a) betaUnit =
        Units.map (algebraMap K E).toMonoidHom
            (localHilbertSymbol K n hnK hmu a b).1 * betaUnit := by
    simpa only [E, betaUnit] using
      (normResidueAutomorphism_map_rootUnit_eq_hilbertSymbol_mul
        K n hnK hmu a b)
  exact congrArg (fun u : Eˣ => (u : E)) hunit

/-- The concrete Artin homomorphism has precisely the local norm subgroup
as its kernel. -/
theorem chosenSimpleKummerNormResidueAutomorphism_ker
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    (chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b).ker =
      LocalFieldTheory.localNormSubgroup K
        (chosenSimpleKummerExtension K n hnK b) := by
  let E := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K E :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K E :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  change (abelianLocalArtinMonoidHom K E).ker =
    LocalFieldTheory.localNormSubgroup K E
  exact abelianLocalArtinMonoidHom_ker K E

/-- Every norm from `K(ⁿ√b)` is killed by the Hilbert-symbol character. -/
theorem localNormSubgroup_le_localHilbertSymbolHom_ker
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    LocalFieldTheory.localNormSubgroup K
        (chosenSimpleKummerExtension K n hnK b) ≤
      (localHilbertSymbolHom K n hnK hmu b).ker := by
  intro a ha
  have hartin :
      chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a = 1 := by
    have hker :
        a ∈ (chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b).ker := by
      rw [chosenSimpleKummerNormResidueAutomorphism_ker K n hnK hmu b]
      exact ha
    exact hker
  change localHilbertSymbolHom K n hnK hmu b a = 1
  simp [localHilbertSymbolHom, hartin]

/-- The local Hilbert symbol descended to the concrete local norm
quotient. -/
noncomputable def localHilbertSymbolFromNormQuotient
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    LocalFieldTheory.NormQuotient K
        (chosenSimpleKummerExtension K n hnK b) →*
      nthRootsSubgroup K (n : ℕ) :=
  LocalFieldTheory.normQuotientLift
    (localHilbertSymbolHom K n hnK hmu b)
    (localNormSubgroup_le_localHilbertSymbolHom_ker
      K n hnK hmu b)

@[simp]
theorem localHilbertSymbolFromNormQuotient_normClass
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    localHilbertSymbolFromNormQuotient K n hnK hmu b
        (LocalFieldTheory.normClass K
          (chosenSimpleKummerExtension K n hnK b) a) =
      localHilbertSymbol K n hnK hmu a b := by
  rw [localHilbertSymbolFromNormQuotient]
  exact localHilbertSymbolHom_apply K n hnK hmu a b

end Kummer
end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.LocalHilbertSymbolLaws
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Kernel laws for the local Hilbert symbol

The local Hilbert-symbol character is the composite of the local Artin map,
the injective character obtained by evaluating automorphisms on the chosen
Kummer radical, and the equivalence that transports roots of unity back to
the base field.  Consequently its kernel is exactly the local norm subgroup.
This also makes the induced character on the concrete norm quotient
injective.
-/

noncomputable section

namespace LocalClassFieldTheory
namespace Kummer

open KummerTheory
open LocalFieldTheory

variable (K : Type) [Field K]
variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The kernel of the local Hilbert-symbol character is exactly the norm
subgroup from the associated simple Kummer extension. -/
theorem localHilbertSymbolHom_ker
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    (localHilbertSymbolHom K n hnK hmu b).ker =
      localNormSubgroup K (chosenSimpleKummerExtension K n hnK b) := by
  unfold localHilbertSymbolHom
  rw [MonoidHom.ker_comp_of_injective _ _
    (nthRootsSubgroupEquivOfPrimitiveRoots
      K (chosenSimpleKummerExtension K n hnK b) n hmu).symm.injective]
  rw [MonoidHom.ker_comp_of_injective _ _
    (chosenSimpleKummerRootCharacter_injective K n hnK hmu b)]
  exact chosenSimpleKummerNormResidueAutomorphism_ker K n hnK hmu b

/-- A local Hilbert symbol is one exactly when its first argument is a norm
from the simple Kummer extension determined by its second argument. -/
theorem localHilbertSymbol_eq_one_iff_mem_localNormSubgroup
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    localHilbertSymbol K n hnK hmu a b = 1 ↔
      a ∈ localNormSubgroup K (chosenSimpleKummerExtension K n hnK b) := by
  change localHilbertSymbolHom K n hnK hmu b a = 1 ↔ _
  rw [← MonoidHom.mem_ker, localHilbertSymbolHom_ker K n hnK hmu b]

/-- The local Hilbert-symbol character induced on the corresponding norm
quotient is injective. -/
theorem localHilbertSymbolFromNormQuotient_injective
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    Function.Injective
      (localHilbertSymbolFromNormQuotient K n hnK hmu b) := by
  apply
    (localHilbertSymbolFromNormQuotient K n hnK hmu b).ker_eq_bot_iff.mp
  ext q
  refine NormQuotient.inductionOn
    (motive := fun q =>
      q ∈ (localHilbertSymbolFromNormQuotient K n hnK hmu b).ker ↔
        q ∈ (⊥ : Subgroup
          (NormQuotient K (chosenSimpleKummerExtension K n hnK b))))
    q ?_
  intro a
  rw [MonoidHom.mem_ker, Subgroup.mem_bot,
    localHilbertSymbolFromNormQuotient_normClass,
    localHilbertSymbol_eq_one_iff_mem_localNormSubgroup,
    normClass_eq_one_iff_mem]

end Kummer
end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.MaximalLocalKummerPairing
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The maximal local Kummer pairing

The maximal exponent-`n` Kummer extension of a nonarchimedean local field is
finite.  Evaluating its Kummer pairing at the local Artin automorphism therefore
gives a multiplicative character in the radical variable.  This file packages
that evaluation as a right-variable monoid homomorphism.  Its comparison with
the simple-extension definition of the local Hilbert symbol remains separate.
-/

noncomputable section

namespace LocalClassFieldTheory
namespace Kummer

open KummerTheory LocalFieldTheory RamificationTheory

variable (K : Type) [Field K]
variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The extension obtained by adjoining all exponent-`n` Kummer radicals of
the local field. -/
abbrev maximalLocalKummerExtension (n : ℕ+) :=
  kummerRadicalExtension
    (K := K) (Omega := SeparableClosure K) n
      (maximalKummerSubgroup K n).1

/-- The local Artin homomorphism valued in the maximal exponent-`n` Kummer
extension. -/
noncomputable def maximalLocalKummerNormResidueAutomorphism
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    Kˣ →* Gal((maximalLocalKummerExtension K n)/K) := by
  let Delta := maximalKummerSubgroup K n
  let E := maximalLocalKummerExtension K n
  letI : FiniteDimensional K E :=
    maximalKummerRadicalExtension_finiteDimensional K n hnK hmu
  letI : IsAbelianGalois K E :=
    kummerRadicalExtension_isAbelianGalois
      (K := K) (Omega := SeparableClosure K) n hmu Delta.1
  exact abelianLocalArtinMonoidHom K E

 noncomputable def maximalLocalKummerPairingSource
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) :
    Kˣ →* nthRootsSubgroup (maximalLocalKummerExtension K n) (n : ℕ) := by
  let Delta := maximalKummerSubgroup K n
  let E := maximalLocalKummerExtension K n
  let hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := E) n :=
    le_finiteKummerRadicalSubgroup_kummerRadicalExtension n hnK Delta.1
  let incl : Kˣ →* Delta.1 :=
    { toFun := fun b => ⟨b, by simp [Delta, maximalKummerSubgroup]⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let sigma : Gal(E/K) :=
    maximalLocalKummerNormResidueAutomorphism K n hnK hmu a
  let evaluate : (Gal(E/K) →* nthRootsSubgroup E (n : ℕ)) →*
      nthRootsSubgroup E (n : ℕ) :=
    { toFun := fun chi => chi sigma
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact evaluate.comp
    ((restrictedSubgroupKummerCharacter n hmu Delta hDelta).comp incl)

/-- The maximal finite Kummer pairing, evaluated at the local Artin
automorphism of `a`, is multiplicative in its radical variable. -/
noncomputable def maximalLocalKummerPairingRightHom
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) :
    Kˣ →* nthRootsSubgroup K (n : ℕ) :=
  (nthRootsSubgroupEquivOfPrimitiveRoots
      K (maximalLocalKummerExtension K n) n hmu).symm.toMonoidHom.comp
    (maximalLocalKummerPairingSource K n hnK hmu a)

@[simp]
theorem maximalLocalKummerPairingRightHom_apply
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    maximalLocalKummerPairingRightHom K n hnK hmu a b =
      (nthRootsSubgroupEquivOfPrimitiveRoots
        K (maximalLocalKummerExtension K n) n hmu).symm
        (maximalLocalKummerPairingSource K n hnK hmu a b) :=
  rfl

/-- Mapping the maximal pairing into its defining extension identifies its
value with the root quotient of any radical having the prescribed power. -/
theorem maximalLocalKummerPairingRightHom_map_eq_rootQuotient_of_pow
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ)
    (beta : (maximalLocalKummerExtension K n)ˣ)
    (hbeta : beta ^ (n : ℕ) =
      Units.map
        (algebraMap K (maximalLocalKummerExtension K n)).toMonoidHom b) :
    nthRootsSubgroupMap K (maximalLocalKummerExtension K n) (n : ℕ)
        (maximalLocalKummerPairingRightHom K n hnK hmu a b) =
      ⟨rootQuotient
          (K := K) (L := maximalLocalKummerExtension K n) beta
          (maximalLocalKummerNormResidueAutomorphism K n hnK hmu a),
        by
          apply rootQuotient_mem_nthRootsSubgroup_of_pow_fixed
          intro tau
          rw [hbeta]
          exact RadicalDatum.smul_algebraMap_unit
            (K := K) (L := maximalLocalKummerExtension K n) tau b⟩ := by
  let Delta := maximalKummerSubgroup K n
  let E := maximalLocalKummerExtension K n
  let hDelta : Delta.1 ≤
      finiteKummerRadicalSubgroup (K := K) (L := E) n :=
    le_finiteKummerRadicalSubgroup_kummerRadicalExtension n hnK Delta.1
  let incl : Kˣ →* Delta.1 :=
    { toFun := fun c => ⟨c, by simp [Delta, maximalKummerSubgroup]⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let sigma : Gal(E/K) :=
    maximalLocalKummerNormResidueAutomorphism K n hnK hmu a
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := E) n
  let delta : D.carrier :=
    restrictedRadicalInclusion n Delta hDelta (incl b)
  let hfixed :=
    restrictedKummerFixed (K := K) (L := E) n hmu
  have hbeta' :
      beta ^ (n : ℕ) =
        Units.map (algebraMap K E).toMonoidHom delta.1 := by
    change beta ^ (n : ℕ) =
      Units.map (algebraMap K E).toMonoidHom b
    exact hbeta
  change
    (nthRootsSubgroupEquivOfPrimitiveRoots K E n hmu)
        ((nthRootsSubgroupEquivOfPrimitiveRoots K E n hmu).symm
          (maximalLocalKummerPairingSource K n hnK hmu a b)) = _
  rw [(nthRootsSubgroupEquivOfPrimitiveRoots K E n hmu).apply_symm_apply]
  apply Subtype.ext
  change D.rootCharacter delta hfixed sigma =
    rootQuotient (K := K) (L := E) beta sigma
  exact (D.rootCharacter_eq_of_same_pow hfixed delta hbeta' sigma).symm

@[simp]
theorem maximalLocalKummerPairing_mul_right
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b c : Kˣ) :
    maximalLocalKummerPairingRightHom K n hnK hmu a (b * c) =
      maximalLocalKummerPairingRightHom K n hnK hmu a b *
        maximalLocalKummerPairingRightHom K n hnK hmu a c :=
  map_mul (maximalLocalKummerPairingRightHom K n hnK hmu a) b c

end Kummer
end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.LocalHilbertPairing
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Comparison of maximal and simple local Kummer pairings

The chosen simple Kummer extension attached to one radical lies in the maximal
finite Kummer extension.  Restriction of the maximal local Artin automorphism
to that simple extension, together with functoriality of root quotients,
identifies the maximal pairing with the existing local Hilbert symbol.
-/

noncomputable section

namespace KummerTheory

open RamificationTheory

universe u v

variable {K : Type u} {Omega : Type v}
  [Field K] [Field Omega] [Algebra K Omega]

/-- Root quotients commute with inclusion between normal intermediate
fields in a common ambient extension. -/
theorem rootQuotient_map_intermediateFieldInclusion
    (E F : IntermediateField K Omega) (hEF : E ≤ F)
    [Normal K E] (beta : Eˣ) (sigma : Gal(F / K)) :
    rootQuotient (K := K) (L := F)
        (Units.map (IntermediateField.inclusion hEF).toMonoidHom beta) sigma =
      Units.map (IntermediateField.inclusion hEF).toMonoidHom
        (rootQuotient (K := K) (L := E) beta
          (intermediateFieldRestrictNormalHom E F hEF sigma)) := by
  have hcomm :
      IntermediateField.inclusion hEF
          (intermediateFieldRestrictNormalHom E F hEF sigma (beta : E)) =
        sigma (IntermediateField.inclusion hEF (beta : E)) := by
    apply F.val.injective
    exact intermediateFieldRestrictNormalHom_apply_val E F hEF sigma beta
  apply Units.ext
  simp only [rootQuotient, AlgEquiv.smul_units_def,
    Units.val_div_eq_div_val, Units.coe_map]
  calc
    sigma (IntermediateField.inclusion hEF (beta : E)) /
        IntermediateField.inclusion hEF (beta : E) =
      IntermediateField.inclusion hEF
          (intermediateFieldRestrictNormalHom E F hEF sigma (beta : E)) /
        IntermediateField.inclusion hEF (beta : E) :=
      congrArg
        (fun x : F => x / IntermediateField.inclusion hEF (beta : E))
        hcomm.symm
    _ = IntermediateField.inclusion hEF
        (intermediateFieldRestrictNormalHom E F hEF sigma (beta : E) /
          (beta : E)) :=
      (map_div₀ (IntermediateField.inclusion hEF).toRingHom
        (intermediateFieldRestrictNormalHom E F hEF sigma (beta : E))
        (beta : E)).symm

end KummerTheory

namespace LocalClassFieldTheory
namespace Kummer

open KummerTheory LocalFieldTheory RamificationTheory

variable (K : Type) [Field K]
variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Restricting the maximal Kummer Artin automorphism to the simple Kummer
extension gives its defining simple-extension Artin automorphism. -/
theorem maximalLocalArtin_restrict_chosenSimpleKummer
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    letI : IsAbelianGalois K (chosenSimpleKummerExtension K n hnK b) :=
      chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
    intermediateFieldRestrictNormalHom
        (chosenSimpleKummerExtension K n hnK b)
        (maximalLocalKummerExtension K n)
        (chosenSimpleKummerExtension_le_maximalKummerExtension K n hnK b)
        (maximalLocalKummerNormResidueAutomorphism K n hnK hmu a) =
      chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a := by
  let E := chosenSimpleKummerExtension K n hnK b
  let F := maximalLocalKummerExtension K n
  let hEF : E ≤ F :=
    chosenSimpleKummerExtension_le_maximalKummerExtension K n hnK b
  let Delta := maximalKummerSubgroup K n
  let : FiniteDimensional K E :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K E :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let : FiniteDimensional K F :=
    maximalKummerRadicalExtension_finiteDimensional K n hnK hmu
  let : IsAbelianGalois K F :=
    kummerRadicalExtension_isAbelianGalois
      (K := K) (Omega := SeparableClosure K) n hmu Delta.1
  change intermediateFieldRestrictNormalHom E F hEF
      (abelianLocalArtinMonoidHom K F a) =
    abelianLocalArtinMonoidHom K E a
  exact DFunLike.congr_fun
    (abelianLocalArtinMonoidHom_restrict K E F hEF) a

/-- The maximal pairing evaluated at `(a,b)` agrees with the local Hilbert
symbol homomorphism for the simple extension generated by `b`. -/
theorem maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    maximalLocalKummerPairingRightHom K n hnK hmu a b =
      localHilbertSymbolHom K n hnK hmu b a := by
  let E := chosenSimpleKummerExtension K n hnK b
  let F := maximalLocalKummerExtension K n
  let hEF : E ≤ F :=
    chosenSimpleKummerExtension_le_maximalKummerExtension K n hnK b
  let betaE : Eˣ := chosenSimpleKummerRootUnit K n hnK b
  let betaF : Fˣ :=
    Units.map (IntermediateField.inclusion hEF).toMonoidHom betaE
  let sigmaF : Gal(F / K) :=
    maximalLocalKummerNormResidueAutomorphism K n hnK hmu a
  let sigmaE : Gal(E / K) :=
    chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a
  let : FiniteDimensional K E :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K E :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  have hbetaF :
      betaF ^ (n : ℕ) = Units.map (algebraMap K F).toMonoidHom b := by
    change
      (Units.map (IntermediateField.inclusion hEF).toMonoidHom betaE) ^
          (n : ℕ) =
        Units.map (algebraMap K F).toMonoidHom b
    rw [← map_pow, show betaE ^ (n : ℕ) =
      Units.map (algebraMap K E).toMonoidHom b by
        exact chosenSimpleKummerRootUnit_pow K n hnK b]
    apply Units.ext
    rfl
  have hrestrict :
      intermediateFieldRestrictNormalHom E F hEF sigmaF = sigmaE := by
    simpa only [E, F, hEF, sigmaF, sigmaE] using
      maximalLocalArtin_restrict_chosenSimpleKummer K n hnK hmu a b
  have hmaxVal :
      Units.map (algebraMap K F).toMonoidHom
          (maximalLocalKummerPairingRightHom K n hnK hmu a b).1 =
        rootQuotient (K := K) (L := F) betaF sigmaF := by
    have h := congrArg Subtype.val
      (maximalLocalKummerPairingRightHom_map_eq_rootQuotient_of_pow
        K n hnK hmu a b betaF hbetaF)
    exact h
  have hlocalVal :
      Units.map (algebraMap K E).toMonoidHom
          (localHilbertSymbolHom K n hnK hmu b a).1 =
        rootQuotient (K := K) (L := E) betaE sigmaE := by
    have h := congrArg Subtype.val
      (localHilbertSymbol_map_eq_rootQuotient K n hnK hmu a b)
    change
      Units.map
          (algebraMap K (chosenSimpleKummerExtension K n hnK b)).toMonoidHom
          (localHilbertSymbol K n hnK hmu a b).1 =
        rootQuotient
          (K := K) (L := chosenSimpleKummerExtension K n hnK b)
          (chosenSimpleKummerRootUnit K n hnK b)
          (chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a) at h
    simpa only [localHilbertSymbolHom_apply, E, betaE, sigmaE] using h
  apply nthRootsSubgroupMap_injective K F (n : ℕ)
  apply Subtype.ext
  change
    Units.map (algebraMap K F).toMonoidHom
        (maximalLocalKummerPairingRightHom K n hnK hmu a b).1 =
      Units.map (algebraMap K F).toMonoidHom
        (localHilbertSymbolHom K n hnK hmu b a).1
  calc
    Units.map (algebraMap K F).toMonoidHom
        (maximalLocalKummerPairingRightHom K n hnK hmu a b).1 =
        rootQuotient (K := K) (L := F) betaF sigmaF := hmaxVal
    _ = Units.map (IntermediateField.inclusion hEF).toMonoidHom
          (rootQuotient (K := K) (L := E) betaE
            (intermediateFieldRestrictNormalHom E F hEF sigmaF)) := by
      exact rootQuotient_map_intermediateFieldInclusion E F hEF betaE sigmaF
    _ = Units.map (IntermediateField.inclusion hEF).toMonoidHom
          (rootQuotient (K := K) (L := E) betaE sigmaE) := by
      rw [hrestrict]
    _ = Units.map (algebraMap K F).toMonoidHom
          (localHilbertSymbolHom K n hnK hmu b a).1 := by
      rw [← hlocalVal]
      apply Units.ext
      rfl

/-- The local Hilbert symbol is multiplicative in its second argument. -/
@[simp]
theorem localHilbertSymbol_mul_right
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b c : Kˣ) :
    localHilbertSymbol K n hnK hmu a (b * c) =
      localHilbertSymbol K n hnK hmu a b *
        localHilbertSymbol K n hnK hmu a c := by
  calc
    localHilbertSymbol K n hnK hmu a (b * c) =
        maximalLocalKummerPairingRightHom K n hnK hmu a (b * c) := by
      exact (maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom
        K n hnK hmu a (b * c)).symm
    _ = maximalLocalKummerPairingRightHom K n hnK hmu a b *
        maximalLocalKummerPairingRightHom K n hnK hmu a c :=
      maximalLocalKummerPairing_mul_right K n hnK hmu a b c
    _ = localHilbertSymbol K n hnK hmu a b *
        localHilbertSymbol K n hnK hmu a c := by
      rw [maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom,
        maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom]
      simp only [localHilbertSymbolHom_apply]

/-- The local Hilbert symbol of a unit and its nonzero complement is one. -/
@[simp]
theorem localHilbertSymbol_steinberg
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : Kˣ) (h_one_sub : 1 - (a : K) ≠ 0) :
    localHilbertSymbol K n hnK hmu a
        (Units.mk0 (1 - (a : K)) h_one_sub) = 1 := by
  apply
    (localHilbertSymbol_eq_one_iff_mem_localNormSubgroup
      K n hnK hmu a (Units.mk0 (1 - (a : K)) h_one_sub)).2
  exact
    unit_mem_localNormSubgroup_chosenSimpleKummerExtension_one_sub
      K n hnK hmu a h_one_sub

/-- The local Hilbert symbol of a unit and its negative is one. -/
@[simp]
theorem localHilbertSymbol_neg_self
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) :
    localHilbertSymbol K n hnK hmu a (-a) = 1 := by
  let B : Kˣ → Kˣ → nthRootsSubgroup K (n : ℕ) :=
    fun x y => localHilbertSymbol K n hnK hmu x y
  have hmul_right (x y z : Kˣ) :
      B x (y * z) = B x y * B x z := by
    exact localHilbertSymbol_mul_right K n hnK hmu x y z
  have hinv_left (x y : Kˣ) : B x⁻¹ y = (B x y)⁻¹ := by
    change
      localHilbertSymbolHom K n hnK hmu y x⁻¹ =
        (localHilbertSymbolHom K n hnK hmu y x)⁻¹
    exact map_inv (localHilbertSymbolHom K n hnK hmu y) x
  have hone_left (y : Kˣ) : B 1 y = 1 := by
    change localHilbertSymbolHom K n hnK hmu y 1 = 1
    exact map_one (localHilbertSymbolHom K n hnK hmu y)
  have hone_right (x : Kˣ) : B x 1 = 1 := by
    calc
      B x 1 = maximalLocalKummerPairingRightHom K n hnK hmu x 1 := by
        exact
          (maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom
            K n hnK hmu x 1).symm
      _ = 1 := map_one (maximalLocalKummerPairingRightHom K n hnK hmu x)
  have hinv_right (x y : Kˣ) : B x y⁻¹ = (B x y)⁻¹ := by
    have hmul := hmul_right x y y⁻¹
    rw [mul_inv_cancel, hone_right] at hmul
    exact eq_inv_of_mul_eq_one_right hmul.symm
  change B a (-a) = 1
  by_cases ha : a = 1
  · subst a
    exact hone_left (-1)
  · have ha_val : (a : K) ≠ 1 := by
      intro h
      apply ha
      apply Units.ext
      exact h
    have hc0 : 1 - (a : K) ≠ 0 := by
      intro h
      exact ha_val (sub_eq_zero.mp h).symm
    have hd0 : 1 - ((a⁻¹ : Kˣ) : K) ≠ 0 := by
      intro h
      apply inv_ne_one.mpr ha_val
      simpa only [Units.val_inv_eq_inv_val] using (sub_eq_zero.mp h).symm
    let c : Kˣ := Units.mk0 (1 - (a : K)) hc0
    let d : Kˣ := Units.mk0 (1 - ((a⁻¹ : Kˣ) : K)) hd0
    have hd : d = (-c) * a⁻¹ := by
      apply Units.ext
      simp only [d, c, Units.val_mk0, Units.val_mul, Units.val_neg,
        Units.val_inv_eq_inv_val]
      change 1 - (a : K)⁻¹ = -(1 - (a : K)) * (a : K)⁻¹
      calc
        1 - (a : K)⁻¹ = ((a : K) - 1) * (a : K)⁻¹ := by
          rw [sub_mul, mul_inv_cancel₀ (Units.ne_zero a), one_mul]
        _ = -(1 - (a : K)) * (a : K)⁻¹ := by ring
    have hs1 : B a c = 1 := by
      exact localHilbertSymbol_steinberg K n hnK hmu a hc0
    have hs2 : B a⁻¹ d = 1 := by
      exact localHilbertSymbol_steinberg K n hnK hmu a⁻¹ hd0
    have hs2' : B a d = 1 := by
      rw [hinv_left] at hs2
      exact inv_eq_one.mp hs2
    have hdiag : B a (-c) = B a a := by
      rw [hd, hmul_right, hinv_right] at hs2'
      exact mul_inv_eq_one.mp hs2'
    have hc : c = (-1 : Kˣ) * (-c) := by simp
    have hneg_diag : B a (-1) * B a a = 1 := by
      rw [hc, hmul_right, hdiag] at hs1
      exact hs1
    rw [show -a = (-1 : Kˣ) * a by simp, hmul_right]
    exact hneg_diag

/-- The local Hilbert symbol is skew-symmetric. -/
theorem localHilbertSymbol_skew
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a b : Kˣ) :
    localHilbertSymbol K n hnK hmu a b =
      (localHilbertSymbol K n hnK hmu b a)⁻¹ := by
  let B : Kˣ → Kˣ → nthRootsSubgroup K (n : ℕ) :=
    fun x y => localHilbertSymbol K n hnK hmu x y
  have hmul_left (x y z : Kˣ) :
      B (x * y) z = B x z * B y z := by
    change
      localHilbertSymbolHom K n hnK hmu z (x * y) =
        localHilbertSymbolHom K n hnK hmu z x *
          localHilbertSymbolHom K n hnK hmu z y
    exact map_mul (localHilbertSymbolHom K n hnK hmu z) x y
  have hmul_right (x y z : Kˣ) :
      B x (y * z) = B x y * B x z := by
    exact localHilbertSymbol_mul_right K n hnK hmu x y z
  have hneg_self (x : Kˣ) : B x (-x) = 1 := by
    exact localHilbertSymbol_neg_self K n hnK hmu x
  have hexpand :
      B (a * b) (-(a * b)) =
        (B a (-a) * B a b) * (B b (-b) * B b a) := by
    rw [hmul_left]
    congr 1
    · rw [show -(a * b) = (-a) * b by simp, hmul_right]
    · rw [show -(a * b) = (-b) * a by simp [mul_comm], hmul_right]
  have hprod : B a b * B b a = 1 := by
    calc
      B a b * B b a =
          (B a (-a) * B a b) * (B b (-b) * B b a) := by
        simp only [hneg_self, one_mul]
      _ = B (a * b) (-(a * b)) := hexpand.symm
      _ = 1 := hneg_self (a * b)
  exact (eq_inv_iff_mul_eq_one).2 hprod

end Kummer
end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.Core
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
# Global-place Hilbert symbols

This module starts the local-to-global Hilbert-symbol layer.  At a finite
place, global units are mapped into the canonical absolute-value completion,
the genuine local Hilbert symbol is evaluated there, and its value is
transported back to the roots of unity in the number field.

The later local--global comparison can therefore identify this intrinsically
local definition with the root character of the finite-place global Artin
automorphism without building that comparison into the definition.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory
open AlgebraicNumberTheory.Valuations

variable (K : Type) [Field K] [NumberField K]

omit [NumberField K] in
/-- A Kummer root quotient does not depend on the chosen `n`-th root once
the base field contains a primitive `n`-th root of unity.  This is the
root-choice transport leaf used by the finite-place local--global
comparison. -/
theorem rootQuotient_eq_of_same_pow_of_primitiveRoots
    {L : Type} [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : Kˣ) (u u' : Lˣ)
    (hu : u ^ (n : ℕ) =
      Units.map (algebraMap K L).toMonoidHom a)
    (hu' : u' ^ (n : ℕ) =
      Units.map (algebraMap K L).toMonoidHom a)
    (sigma : Gal(L/K)) :
    rootQuotient (K := K) (L := L) u sigma =
      rootQuotient (K := K) (L := L) u' sigma := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
  let delta : D.carrier := ⟨a, u, hu⟩
  let hfixed :=
    nthRootsOfUnity_fixed (K := K) (L := L) n
      (nthRootsOfUnityInBase_of_primitiveRoots
        (K := K) (L := L) n hmu)
  calc
    rootQuotient (K := K) (L := L) u sigma =
        D.rootCharacter delta hfixed sigma :=
      D.rootCharacter_eq_of_same_pow hfixed delta hu sigma
    _ = rootQuotient (K := K) (L := L) u' sigma :=
      (D.rootCharacter_eq_of_same_pow hfixed delta hu' sigma).symm

omit [NumberField K] in
/-- Conjugating a Galois automorphism through an algebra equivalence carries
the corresponding root quotient through the same equivalence. -/
theorem rootQuotient_map_algEquiv
    {L E : Type} [Field L] [Field E] [Algebra K L] [Algebra K E]
    (e : L ≃ₐ[K] E) (u : Lˣ) (sigma : Gal(L/K)) :
    rootQuotient (K := K) (L := E)
        (Units.map e.toMonoidHom u) (AlgEquiv.autCongr e sigma) =
      Units.map e.toMonoidHom
        (rootQuotient (K := K) (L := L) u sigma) := by
  apply Units.ext
  simp [rootQuotient, AlgEquiv.autCongr_apply]

/-- A field generated by one `n`-th root is the splitting field of its
Kummer polynomial as soon as the base field already contains a primitive
`n`-th root of unity. -/
theorem isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top_of_primitiveRoots
    (F E : Type) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (a : F) (alpha : E)
    (halpha : alpha ^ (n : ℕ) = algebraMap F E a)
    (hgenerate : IntermediateField.adjoin F {alpha} = ⊤) :
    Polynomial.IsSplittingField F E
      (Polynomial.X ^ (n : ℕ) - Polynomial.C a) := by
  constructor
  · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    obtain ⟨zeta, hzeta⟩ := hmu
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      (((mem_primitiveRoots n.pos).1 hzeta).map_of_injective
        (algebraMap F E).injective) halpha
  · rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← hgenerate,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsAlgebraic.of_finite F alpha)]
    apply Algebra.adjoin_mono
    rw [Set.singleton_subset_iff,
      Polynomial.mem_rootSet_of_ne
        (Polynomial.X_pow_sub_C_ne_zero n.pos a),
      Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C, halpha, sub_self]

theorem finitePlaceHilbert_natCast_ne_zero
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) :
    ((n : ℕ) :
        (NumberField.HeightOneSpectrum.adicAbv K v).Completion) ≠ 0 := by
  intro hn
  apply hnK
  apply
    (algebraMap K
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion).injective
  simpa only [map_natCast, map_zero] using hn

theorem finitePlaceHilbert_primitiveRoots_nonempty
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) :
    (primitiveRoots (n : ℕ)
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion).Nonempty := by
  obtain ⟨zeta, hzeta⟩ := hmu
  refine ⟨algebraMap K
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion zeta, ?_⟩
  apply (mem_primitiveRoots n.pos).2
  exact ((mem_primitiveRoots n.pos).1 hzeta).map_of_injective
    (algebraMap K
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion).injective

/-- The image of a global unit in the canonical absolute-value completion
at a finite place. -/
noncomputable def finitePlaceHilbert_completionUnit
    (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    (NumberField.HeightOneSpectrum.adicAbv K v).Completionˣ :=
  Units.map
    (algebraMap K
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a

/-- The local Hilbert-symbol value in the canonical absolute-value completion
at a finite place, before transport back to the number field. -/
noncomputable def finitePlaceLocalHilbertSymbol
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    nthRootsSubgroup
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion (n : ℕ) := by
  let C := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
  letI : ValuativeRel C :=
    finitePlaceLocalArtinCompletionValuativeRel v
  letI : IsNonarchimedeanLocalField C :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  exact
    LocalClassFieldTheory.Kummer.localHilbertSymbol C n
      (finitePlaceHilbert_natCast_ne_zero K n hnK v)
      (finitePlaceHilbert_primitiveRoots_nonempty K n hmu v)
      (finitePlaceHilbert_completionUnit K v a)
      (finitePlaceHilbert_completionUnit K v b)

/-- The Hilbert symbol of two global units at a finite place, evaluated in
the actual local completion and transported back to `μₙ(K)`. -/
noncomputable def finitePlaceHilbertSymbol
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    nthRootsSubgroup K (n : ℕ) :=
  (nthRootsSubgroupEquivOfPrimitiveRoots K
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion n hmu).symm
    (finitePlaceLocalHilbertSymbol K n hnK hmu v a b)

/-- Extending the finite-place symbol to the completion recovers the
underlying local Hilbert symbol on the images of the two global units. -/
theorem finitePlaceHilbertSymbol_map_eq_localHilbertSymbol
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    nthRootsSubgroupMap K
        (NumberField.HeightOneSpectrum.adicAbv K v).Completion (n : ℕ)
        (finitePlaceHilbertSymbol K n hnK hmu v a b) =
      finitePlaceLocalHilbertSymbol K n hnK hmu v a b := by
  change
    (nthRootsSubgroupEquivOfPrimitiveRoots K
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion n hmu)
        ((nthRootsSubgroupEquivOfPrimitiveRoots K
          (NumberField.HeightOneSpectrum.adicAbv K v).Completion n hmu).symm
            (finitePlaceLocalHilbertSymbol K n hnK hmu v a b)) =
      finitePlaceLocalHilbertSymbol K n hnK hmu v a b
  exact
    (nthRootsSubgroupEquivOfPrimitiveRoots K
      (NumberField.HeightOneSpectrum.adicAbv K v).Completion n hmu).apply_symm_apply _

/-- Evaluate the transported Kummer root character on a local Artin homomorphism. -/
noncomputable def finitePlaceKummerRootCharacterOfArtinHom
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (artin : (v.adicCompletion K)ˣ →*
      Gal(chosenSimpleKummerExtension K n hnK b / K)) :
    nthRootsSubgroup K (n : ℕ) :=
  (nthRootsSubgroupEquivOfPrimitiveRoots K
      (chosenSimpleKummerExtension K n hnK b) n hmu).symm
    (chosenSimpleKummerRootCharacter K n hnK hmu b
      (artin (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a)))

/-- The global Kummer root character evaluated at the finite-place Artin
automorphism attached to a specified extension of the place.  Its value is
transported from the chosen global simple Kummer extension back to `μₙ(K)`.
-/
noncomputable def finitePlaceKummerRootCharacterOfExtension
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    nthRootsSubgroup K (n : ℕ) := by
  let L := chosenSimpleKummerExtension K n hnK b
  letI : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  letI : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  exact finitePlaceKummerRootCharacterOfArtinHom K n hnK hmu v a b
    (finitePlaceArtinMonoidHomOfExtension (K := K) (L := L) v w)

set_option maxHeartbeats 2500000 in
/-- Changing the extension of the base absolute value does not change the
transported Kummer root-character value. -/
theorem finitePlaceKummerRootCharacterOfExtension_eq_of_extensions
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    finitePlaceKummerRootCharacterOfExtension
        K n hnK hmu v a b w =
      finitePlaceKummerRootCharacterOfExtension
        K n hnK hmu v a b w' := by
  let L := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  unfold finitePlaceKummerRootCharacterOfExtension
  exact congrArg (finitePlaceKummerRootCharacterOfArtinHom K n hnK hmu v a b)
    (finitePlaceArtinMonoidHomOfExtension_eq (K := K) (L := L) v w w')

/-- The finite-place Kummer root-character value obtained from the canonical
chosen extension of the base place. -/
noncomputable def finitePlaceKummerRootCharacter
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    nthRootsSubgroup K (n : ℕ) := by
  let L := chosenSimpleKummerExtension K n hnK b
  letI : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  letI : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  exact
    finitePlaceKummerRootCharacterOfExtension K n hnK hmu v a b
      (chosenFinitePlaceExtension (L := L) v)

/-- The finite-place Kummer root-character value is independent of the
extension of the base absolute value used to construct the local Artin map.
-/
theorem finitePlaceKummerRootCharacterOfExtension_eq
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    finitePlaceKummerRootCharacterOfExtension
        K n hnK hmu v a b w =
      finitePlaceKummerRootCharacter K n hnK hmu v a b := by
  let L := chosenSimpleKummerExtension K n hnK b
  let : FiniteDimensional K L :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K L :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let w' := chosenFinitePlaceExtension (L := L) v
  unfold finitePlaceKummerRootCharacter
  exact finitePlaceKummerRootCharacterOfExtension_eq_of_extensions
    K n hnK hmu v a b w w'

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ProductFormula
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
# The local--global norm-symbol bridge

This file isolates the exact quotient calculation used by the Hilbert-symbol
product formula.  The one-place embedding sends the chosen local norm group
directly into the ordinary idele-class norm group, so it descends without an
intermediate raw-idele quotient.  The resulting character identity gives the
finite-support and
principal-idèle product identities for every character of that target.
-/

open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

theorem productFormulaIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] productFormulaIdeleClassGroupIsMulCommutative

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The one-place embedding, descended directly from the chosen local norm
quotient to the ordinary idele-class norm quotient. -/
noncomputable def finitePlaceNormQuotientToGlobalClass
    (v : HeightOneSpectrum (𝓞 K)) :
    ChosenFinitePlaceNormQuotient
      (K := K) (L := L) v →*
      IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range :=
  QuotientGroup.lift
    (chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v)
    ((globalNormClassFromIdele K L).comp
      (finitePlaceIdele v))
    (by
      intro x hx
      have hnorm :
          finitePlaceIdele v x ∈
            ideleNormSubgroup (K := K) (L := L) :=
        (finitePlaceIdele_mem_ideleNormSubgroup_iff_chosenLocalNorm
          (K := K) (L := L) v x).2 hx
      obtain ⟨z, hz⟩ := hnorm
      change
        QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (finitePlaceIdele v x)) = 1
      apply (QuotientGroup.eq_one_iff _).2
      refine
        ⟨QuotientGroup.mk'
            (IdeleGroup.principalSubgroup L)
            (relativeIdeleBaseChangeMulEquiv
              (K := K) (L := L) z), ?_⟩
      rw [_root_.ideleClassNorm_mk,
        IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv,
        hz])

/-- Exact local--global compatibility on representatives. -/
@[simp]
theorem finitePlaceNormQuotientToGlobalClass_localClass
    (v : HeightOneSpectrum (𝓞 K))
    (a : (v.adicCompletion K)ˣ) :
    finitePlaceNormQuotientToGlobalClass
        (K := K) (L := L) v
        (finitePlaceTensorNormClass
          (K := K) (L := L) v a) =
      globalNormClassFromIdele K L
        (finitePlaceIdele v a) := by
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- A character of the global class norm quotient, restricted to the
one-place class at `v`. -/
noncomputable def finitePlaceGlobalSymbol
    {A : Type*} [CommGroup A]
    (chi :
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) →* A)
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* A :=
  chi.comp
    ((globalNormClassFromIdele K L).comp
      (finitePlaceIdele v))

/-- The one-place global symbol is the character of the transported local norm
class. -/
@[simp]
theorem finitePlaceGlobalSymbol_eq_localNormClass
    {A : Type*} [CommGroup A]
    (chi :
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) →* A)
    (v : HeightOneSpectrum (𝓞 K))
    (a : (v.adicCompletion K)ˣ) :
    finitePlaceGlobalSymbol (K := K) (L := L) chi v a =
      chi
        (finitePlaceNormQuotientToGlobalClass
          (K := K) (L := L) v
          (finitePlaceTensorNormClass
            (K := K) (L := L) v a)) := by
  rw [finitePlaceGlobalSymbol, MonoidHom.comp_apply,
    MonoidHom.comp_apply,
    finitePlaceNormQuotientToGlobalClass_localClass]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Finite-support form of the product formula for a global norm-quotient
character. -/
theorem finitePlaceGlobalSymbol_finiteLocalFamily
    {A : Type*} [CommGroup A]
    (chi :
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) →* A)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    ∏ v : ↥S,
        finitePlaceGlobalSymbol (K := K) (L := L) chi v.1 (a v) =
      chi
        (globalNormClassFromIdele K L
          (IdeleGroup.ideleOfFiniteLocalFamily S a)) := by
  let : CommGroup (IdeleClassGroup K) :=
    QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup K)
  rw [globalNormClass_finiteLocalFamily]
  rw [map_prod]
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- A global norm-quotient character is trivial on a principal idèle. -/
theorem globalNormQuotientCharacter_principal
    {A : Type*} [CommGroup A]
    (chi :
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) →* A)
    (x : Kˣ) :
  chi
        (globalNormClassFromIdele K L
          (IdeleGroup.principalIdele K x)) = 1 := by
  rw [globalNormClassFromIdele_principalIdele, map_one]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Exact bridge from a finite local representative of a principal global
norm class to the product-one identity.  The premise is a concrete equality
in `C_K / N C_L`, not a product-formula assumption. -/
theorem finitePlaceGlobalSymbol_product_eq_one_of_eq_principal
    {A : Type*} [CommGroup A]
    (chi :
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) →* A)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ)
    (x : Kˣ)
    (hprincipal :
      globalNormClassFromIdele K L
          (IdeleGroup.ideleOfFiniteLocalFamily S a) =
        globalNormClassFromIdele K L
          (IdeleGroup.principalIdele K x)) :
    ∏ v : ↥S,
        finitePlaceGlobalSymbol (K := K) (L := L) chi v.1 (a v) = 1 := by
  rw [finitePlaceGlobalSymbol_finiteLocalFamily]
  rw [hprincipal]
  exact globalNormQuotientCharacter_principal chi x

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.FinitePlaceComparison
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
# Finite-place local--global Kummer comparison

This file isolates the completion factor used to compare the global Kummer
root character with the local Hilbert symbol.  The algebra, finiteness, root,
and splitting-field data are named separately so downstream proofs do not
rebuild the localized-completion instance tower.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory
open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

/-- The absolute-value completion used at the finite place `v`. -/
abbrev finitePlaceKummerBaseCompletion
    (v : HeightOneSpectrum (𝓞 K)) :=
  (NumberField.HeightOneSpectrum.adicAbv K v).Completion

/-- The localized completion of the chosen global simple Kummer extension. -/
abbrev finitePlaceKummerLocalizedCompletion
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :=
  LocalizedCompletion
    (NumberField.HeightOneSpectrum.adicAbv K v) w

/-- The canonical completion algebra for the localized global Kummer
extension. -/
@[reducible]
noncomputable def finitePlaceKummerLocalizedAlgebra
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    Algebra (finitePlaceKummerBaseCompletion K v)
      (finitePlaceKummerLocalizedCompletion K n hnK v b w) :=
  finitePlaceLocalArtinLocalizedAlgebra
    (K := K) (L := chosenSimpleKummerExtension K n hnK b) v w

/-- The named finite-dimensional certificate for the localized global
Kummer extension. -/
theorem finitePlaceKummerLocalizedFiniteDimensional
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    letI : Algebra (finitePlaceKummerBaseCompletion K v)
        (finitePlaceKummerLocalizedCompletion K n hnK v b w) :=
      finitePlaceKummerLocalizedAlgebra K n hnK v b w
    FiniteDimensional (finitePlaceKummerBaseCompletion K v)
      (finitePlaceKummerLocalizedCompletion K n hnK v b w) := by
  let : FiniteDimensional K (chosenSimpleKummerExtension K n hnK b) :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  exact finitePlaceLocalArtinFiniteDimensional
    (K := K) (L := chosenSimpleKummerExtension K n hnK b) v w

/-- The image of the global chosen radical as a unit of the localized
completion. -/
noncomputable def finitePlaceKummerLocalizedRootUnit
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    (finitePlaceKummerLocalizedCompletion K n hnK v b w)ˣ :=
  Units.map
    (AbsoluteValue.toAlgebraicLocalization
      (NumberField.HeightOneSpectrum.adicAbv K v) w.1 w.2).toMonoidHom
    (chosenSimpleKummerRootUnit K n hnK b)

/-- The localized global radical is an `n`-th root of the image of `b` in
the finite-place completion. -/
theorem finitePlaceKummerLocalizedRootUnit_pow
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    letI : Algebra (finitePlaceKummerBaseCompletion K v)
        (finitePlaceKummerLocalizedCompletion K n hnK v b w) :=
      finitePlaceKummerLocalizedAlgebra K n hnK v b w
    finitePlaceKummerLocalizedRootUnit K n hnK v b w ^ (n : ℕ) =
      Units.map
        (algebraMap (finitePlaceKummerBaseCompletion K v)
          (finitePlaceKummerLocalizedCompletion K n hnK v b w)).toMonoidHom
        (finitePlaceHilbert_completionUnit K v b) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  have hroot_val :
      (((chosenSimpleKummerRootUnit K n hnK b :
          (chosenSimpleKummerExtension K n hnK b)ˣ) :
        chosenSimpleKummerExtension K n hnK b) ^ (n : ℕ)) =
        algebraMap K (chosenSimpleKummerExtension K n hnK b) (b : K) := by
    apply Subtype.ext
    exact chosenSimpleKummerRoot_pow K n hnK b
  let L := chosenSimpleKummerExtension K n hnK b
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := LocalizedCompletion vK w
  let : Algebra vK.Completion E :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  apply Units.ext
  simp only [finitePlaceKummerLocalizedRootUnit,
    finitePlaceHilbert_completionUnit, Units.val_pow_eq_pow_val, Units.coe_map]
  calc
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
          (((chosenSimpleKummerRootUnit K n hnK b : Lˣ) : L)) ^ (n : ℕ) =
        AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
          (((chosenSimpleKummerRootUnit K n hnK b : Lˣ) : L) ^ (n : ℕ)) := by
      exact (map_pow
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2)
        (((chosenSimpleKummerRootUnit K n hnK b : Lˣ) : L)) (n : ℕ)).symm
    _ = AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
          (algebraMap K L (b : K)) := by rw [hroot_val]
    _ = algebraMap vK.Completion E
          (algebraMap K vK.Completion (b : K)) :=
      AbsoluteValue.toAlgebraicLocalization_algebraMap
        vK w.1 w.2 (b : K)

/-- The localized image of the global chosen radical generates the whole
localized extension over the base completion. -/
theorem finitePlaceKummerLocalizedRoot_adjoin_eq_top
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    letI : Algebra (finitePlaceKummerBaseCompletion K v)
        (finitePlaceKummerLocalizedCompletion K n hnK v b w) :=
      finitePlaceKummerLocalizedAlgebra K n hnK v b w
    IntermediateField.adjoin (finitePlaceKummerBaseCompletion K v)
      {((finitePlaceKummerLocalizedRootUnit K n hnK v b w :
          (finitePlaceKummerLocalizedCompletion K n hnK v b w)ˣ) :
        finitePlaceKummerLocalizedCompletion K n hnK v b w)} = ⊤ := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let L := chosenSimpleKummerExtension K n hnK b
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := LocalizedCompletion vK w
  let : Algebra vK.Completion E :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  let : Algebra K E := localizedCompletionGlobalAlgebra vK w
  let : SMul K E := (localizedCompletionGlobalAlgebra vK w).toSMul
  let : IsScalarTower K vK.Completion E :=
    localizedCompletionIsScalarTower vK w
  exact localizedCompletion_adjoin_image_eq_top_of_adjoin_eq_top
    vK w
    (((chosenSimpleKummerRootUnit K n hnK b : Lˣ) : L))
    (chosenSimpleKummerExtension_adjoin_root_eq_top K n hnK b)

/-- The localized global simple Kummer extension is a splitting field for
the local Kummer polynomial. -/
theorem finitePlaceKummerLocalized_isSplittingField
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    let C := finitePlaceKummerBaseCompletion K v
    let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
    letI : Algebra C E :=
      finitePlaceKummerLocalizedAlgebra K n hnK v b w
    letI : FiniteDimensional C E :=
      finitePlaceKummerLocalizedFiniteDimensional K n hnK v b w
    Polynomial.IsSplittingField C E
      (Polynomial.X ^ (n : ℕ) -
        Polynomial.C (algebraMap K C (b : K))) := by
  let C := finitePlaceKummerBaseCompletion K v
  let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
  let : Algebra C E :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  let : FiniteDimensional C E :=
    finitePlaceKummerLocalizedFiniteDimensional K n hnK v b w
  exact
    isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top_of_primitiveRoots
      C E n (finitePlaceHilbert_primitiveRoots_nonempty K n hmu v)
      (algebraMap K C (b : K))
      ((finitePlaceKummerLocalizedRootUnit K n hnK v b w : Eˣ) : E)
      (congrArg Units.val
        (finitePlaceKummerLocalizedRootUnit_pow K n hnK v b w))
      (finitePlaceKummerLocalizedRoot_adjoin_eq_top K n hnK v b w)

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalHilbertSymbol.FinitePlaceLocalGlobal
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
# Finite-place local--global Kummer transport

This file compares the two splitting fields of the finite-place Kummer
polynomial: the simple Kummer extension chosen directly over the completion
and the localization of the chosen global simple Kummer extension.  The
completion input, finiteness, splitting-field, and equivalence data are kept
as separate declarations so the eventual root-character comparison does not
rebuild their instance towers.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open KummerTheory
open AlgebraicNumberTheory.Valuations

variable (K : Type) [Field K] [NumberField K]

/-- The Kummer polynomial obtained by mapping a global radicand into the
finite-place completion. -/
abbrev finitePlaceKummerPolynomial
    (n : ℕ+) (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ) :=
  Polynomial.X ^ (n : ℕ) -
    Polynomial.C
      (algebraMap K (finitePlaceKummerBaseCompletion K v) (b : K))

/-- The simple Kummer extension chosen intrinsically over the finite-place
completion. -/
noncomputable abbrev finitePlaceKummerLocalExtension
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ) :=
  chosenSimpleKummerExtension
    (finitePlaceKummerBaseCompletion K v) n
    (finitePlaceHilbert_natCast_ne_zero K n hnK v)
    (finitePlaceHilbert_completionUnit K v b)

/-- Mapping a global unit through the concrete adic-completion model and
then back through the canonical completion equivalence gives its ordinary
image in the absolute-value completion. -/
theorem finitePlaceLocalArtinInput_globalUnit
    (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    finitePlaceLocalArtinInput v
        (Units.map
          (algebraMap K (v.adicCompletion K)).toMonoidHom a) =
      finitePlaceHilbert_completionUnit K v a := by
  apply Units.ext
  apply (finitePlaceCompletionRingEquiv v).injective
  let x : (v.adicCompletion K)ˣ :=
    Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a
  have hleft :
      finitePlaceCompletionRingEquiv v
          (finitePlaceLocalArtinInput v x :
            finitePlaceKummerBaseCompletion K v) =
        (x : v.adicCompletion K) := by
    exact congrArg Units.val
      ((finitePlaceCompletionUnitsContinuousMulEquiv v).apply_symm_apply x)
  calc
    finitePlaceCompletionRingEquiv v
        (finitePlaceLocalArtinInput v
          (Units.map
            (algebraMap K (v.adicCompletion K)).toMonoidHom a) :
          finitePlaceKummerBaseCompletion K v) =
      (x : v.adicCompletion K) := hleft
    _ = algebraMap K (v.adicCompletion K) (a : K) := rfl
    _ = finitePlaceCompletionRingEquiv v
        (finitePlaceHilbert_completionUnit K v a :
          finitePlaceKummerBaseCompletion K v) := by
      change
        algebraMap K (v.adicCompletion K) (a : K) =
          finitePlaceCompletionRingEquiv v
            (algebraMap K (finitePlaceKummerBaseCompletion K v) (a : K))
      rw [finitePlaceCompletionRingEquiv_eq_relative]
      exact (relativeFinitePlaceCompletionAlgEquiv v).commutes (a : K) |>.symm

/-- The named finite-dimensional certificate for the Kummer extension
chosen directly over the completion. -/
theorem finitePlaceKummerLocalFiniteDimensional
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ) :
    FiniteDimensional (finitePlaceKummerBaseCompletion K v)
      (finitePlaceKummerLocalExtension K n hnK v b) :=
  chosenSimpleKummerExtension_finiteDimensional
    (finitePlaceKummerBaseCompletion K v) n
    (finitePlaceHilbert_natCast_ne_zero K n hnK v)
    (finitePlaceHilbert_completionUnit K v b)

/-- The simple Kummer extension chosen directly over the completion is a
splitting field of the finite-place Kummer polynomial. -/
theorem finitePlaceKummerLocal_isSplittingField
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ) :
    Polynomial.IsSplittingField
      (finitePlaceKummerBaseCompletion K v)
      (finitePlaceKummerLocalExtension K n hnK v b)
      (finitePlaceKummerPolynomial K n v b) := by
  let C := finitePlaceKummerBaseCompletion K v
  let hnC := finitePlaceHilbert_natCast_ne_zero K n hnK v
  let bC := finitePlaceHilbert_completionUnit K v b
  let S := chosenSimpleKummerExtension C n hnC bC
  let : FiniteDimensional C S :=
    finitePlaceKummerLocalFiniteDimensional K n hnK v b
  change Polynomial.IsSplittingField C S
    (Polynomial.X ^ (n : ℕ) - Polynomial.C (bC : C))
  apply
    isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top_of_primitiveRoots
      C S n (finitePlaceHilbert_primitiveRoots_nonempty K n hmu v)
      (bC : C)
      ((chosenSimpleKummerRootUnit C n hnC bC : Sˣ) : S)
  · apply Subtype.ext
    exact chosenSimpleKummerRoot_pow C n hnC bC
  · exact chosenSimpleKummerExtension_adjoin_root_eq_top C n hnC bC

/-- A canonical algebra equivalence between the intrinsically local Kummer
extension and the localization of the chosen global Kummer extension.  It is
constructed solely from the fact that both fields split the same polynomial;
no compatibility between their chosen roots is assumed. -/
noncomputable def finitePlaceKummerLocalGlobalAlgEquiv
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v : HeightOneSpectrum (𝓞 K)) (b : Kˣ)
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenSimpleKummerExtension K n hnK b)) :
    let C := finitePlaceKummerBaseCompletion K v
    let S := finitePlaceKummerLocalExtension K n hnK v b
    let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
    letI : Algebra C E :=
      finitePlaceKummerLocalizedAlgebra K n hnK v b w
    S ≃ₐ[C] E := by
  let C := finitePlaceKummerBaseCompletion K v
  let S := finitePlaceKummerLocalExtension K n hnK v b
  let E := finitePlaceKummerLocalizedCompletion K n hnK v b w
  let f := finitePlaceKummerPolynomial K n v b
  letI : Algebra C E :=
    finitePlaceKummerLocalizedAlgebra K n hnK v b w
  letI : FiniteDimensional C S :=
    finitePlaceKummerLocalFiniteDimensional K n hnK v b
  letI : FiniteDimensional C E :=
    finitePlaceKummerLocalizedFiniteDimensional K n hnK v b w
  letI : Polynomial.IsSplittingField C S f :=
    finitePlaceKummerLocal_isSplittingField K n hnK hmu v b
  letI : Polynomial.IsSplittingField C E f :=
    finitePlaceKummerLocalized_isSplittingField K n hnK hmu v b w
  exact
    (Polynomial.IsSplittingField.algEquiv S f).trans
      (Polynomial.IsSplittingField.algEquiv E f).symm

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.EqualCharacteristicTransportedUpperRamification
section

















































































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/














































































set_option autoImplicit false

/-!
# Upper ramification groups on transported equal-characteristic levels

The explicit Lubin--Tate level field is unchanged when its Laurent-series
base algebra is transported to an arbitrary equal-characteristic local
field.  The normalized Laurent equivalence preserves the valuation rings,
so the general base-field transport theorem identifies the two upper
ramification filtrations.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

namespace LubinTate

open LocalFieldTheory
open RamificationTheory.LocalField
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.IsNonarchimedeanLocalField
open LubinTate.EqualCharacteristic

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The two algebra maps from the Laurent model and the target local field
to a transported Lubin--Tate level have the same image. -/
theorem equalCharacteristicTransportedLubinTate_algebraMap_compat
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ)
    (x :
      let F := equalCharacteristicTargetLocalField K
      F.residueField⸨X⸩) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F n
    letI : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    algebraMap K E
        (equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ x) =
      algebraMap B E x := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F n
  let : Algebra B E :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  have hcomp :=
    DFunLike.congr_fun
      (equalCharacteristicTransportedLubinTateLevelAlgebra_comp
        K p ϖ hϖ n) x
  simpa using hcomp

/-- Identification of the Galois group over the Laurent base with the
Galois group for the transported target-field algebra.  It leaves every
underlying automorphism of the level field unchanged. -/
noncomputable def equalCharacteristicTransportedLubinTateGaloisEquiv
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F n
    letI : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    Gal(E / B) ≃* Gal(E / K) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  letI : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F n
  letI : Algebra B E :=
    equalCharacteristicLubinTateLevelAlgebra F n
  letI : CharP K p := hKp
  letI : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  exact
    galoisGroupEquivOfBaseRingEquiv B K E
      (equalCharacteristicTargetLaurentRingEquiv K p ϖ hϖ)
      (equalCharacteristicTransportedLubinTate_algebraMap_compat
        K p ϖ hϖ n)

@[simp]
theorem equalCharacteristicTransportedLubinTateGaloisEquiv_apply
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ)
    (σ :
      let F := equalCharacteristicTargetLocalField K
      let B := F.residueField⸨X⸩
      letI : CharP K F.residueCharacteristic :=
        equalCharacteristicTargetResidueCharacteristicCharP K p
      let E := equalCharacteristicLubinTateLevelField F n
      letI : Algebra B E :=
        equalCharacteristicLubinTateLevelAlgebra F n
      Gal(E / B))
    (x :
      let F := equalCharacteristicTargetLocalField K
      letI : CharP K F.residueCharacteristic :=
        equalCharacteristicTargetResidueCharacteristicCharP K p
      equalCharacteristicLubinTateLevelField F n) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F n
    letI : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    equalCharacteristicTransportedLubinTateGaloisEquiv
        K p ϖ hϖ n σ x =
      σ x := by
  rfl

private theorem
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_map_eq_baseChange
    [Fact
      (equalCharacteristicTargetLocalField K).residueCharacteristic.Prime]
    [CharP K
      (equalCharacteristicTargetLocalField K).residueCharacteristic]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) (t : ℝ) :
    let F := equalCharacteristicTargetLocalField K
    let q := F.residueCharacteristic
    let B := F.residueField⸨X⸩
    let E := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B :=
      equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI algBE : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI finBE : FiniteDimensional B E :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    letI galBE : IsGalois B E :=
      equalCharacteristicLubinTateLevelField_isGalois F n
    let upperB :=
      @localUpperRamificationGroup B E
        inferInstance inferInstance
        algBE finBE galBE
        inferInstance inferInstance inferInstance
    letI algKE : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K q ϖ hϖ n
    letI finKE : FiniteDimensional K E :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K q ϖ hϖ n
    letI galKE : IsGalois K E :=
      equalCharacteristicTransportedLubinTateLevel_isGalois
        K q ϖ hϖ n
    let upperK :=
      @localUpperRamificationGroup K E
        inferInstance inferInstance
        algKE finKE galKE
        inferInstance inferInstance inferInstance
    Subgroup.map
        (@galoisGroupEquivOfBaseRingEquiv
          B K E
          inferInstance inferInstance inferInstance
          algBE algKE
          (equalCharacteristicTargetLaurentRingEquiv K q ϖ hϖ)
          (equalCharacteristicTransportedLubinTate_algebraMap_compat
            K q ϖ hϖ n)).toMonoidHom
        (upperB t) =
      upperK t := by
  let F := equalCharacteristicTargetLocalField K
  let q := F.residueCharacteristic
  let B := F.residueField⸨X⸩
  let E := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B :=
    equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let algBE : Algebra B E :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let finBE : FiniteDimensional B E :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let galBE : IsGalois B E :=
    equalCharacteristicLubinTateLevelField_isGalois F n
  let algKE : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K q ϖ hϖ n
  let finKE : FiniteDimensional K E :=
    equalCharacteristicTransportedLubinTateLevel_finiteDimensional
      K q ϖ hϖ n
  let galKE : IsGalois K E :=
    equalCharacteristicTransportedLubinTateLevel_isGalois
      K q ϖ hϖ n
  dsimp only
  convert
    @localUpperRamificationGroup_map_baseRingEquiv
      B K E
      inferInstance inferInstance inferInstance
      algBE algKE finBE finKE galBE galKE
      inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (equalCharacteristicTargetLaurentRingEquiv K q ϖ hϖ)
      (equalCharacteristicTransportedLubinTate_algebraMap_compat
        K q ϖ hϖ n)
      (equalCharacteristicTargetLaurentRingEquiv_val_le_one_iff
        K q ϖ hϖ) t using 1

private theorem
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_map_eq_residueCharacteristic
    [Fact
      (equalCharacteristicTargetLocalField K).residueCharacteristic.Prime]
    [CharP K
      (equalCharacteristicTargetLocalField K).residueCharacteristic]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) (t : ℝ) :
    let F := equalCharacteristicTargetLocalField K
    let q := F.residueCharacteristic
    let B := F.residueField⸨X⸩
    let E := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B :=
      equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI algBE : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI finBE : FiniteDimensional B E :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    letI galBE : IsGalois B E :=
      equalCharacteristicLubinTateLevelField_isGalois F n
    let upperB :=
      @localUpperRamificationGroup B E
        (by infer_instance) (by infer_instance)
        algBE finBE galBE
        (by infer_instance) (by infer_instance) (by infer_instance)
    letI algKE : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K q ϖ hϖ n
    letI finKE : FiniteDimensional K E :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K q ϖ hϖ n
    letI galKE : IsGalois K E :=
      equalCharacteristicTransportedLubinTateLevel_isGalois
        K q ϖ hϖ n
    let upperK :=
      @localUpperRamificationGroup K E
        (by infer_instance) (by infer_instance)
        algKE finKE galKE
        (by infer_instance) (by infer_instance) (by infer_instance)
    Subgroup.map
        (equalCharacteristicTransportedLubinTateGaloisEquiv
          K q ϖ hϖ n).toMonoidHom
        (upperB t) =
      upperK t := by
  simpa only [equalCharacteristicTransportedLubinTateGaloisEquiv] using
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_map_eq_baseChange
      K ϖ hϖ n t

/-- The normalized base-field equivalence transports the canonical local
upper ramification group on every explicit Lubin--Tate level. -/
theorem
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_map_eq
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (n : ℕ) (t : ℝ) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F n
    letI : ValuativeRel B :=
      equalCharacteristicLaurentValuativeRel F
    letI : IsNonarchimedeanLocalField B :=
      equalCharacteristicLaurentIsNonarchimedeanLocalField F
    letI : FiniteDimensional B E :=
      equalCharacteristicLubinTateLevelField_finiteDimensional F n
    let upperB := localUpperRamificationGroup B E
    letI : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p (hKp := hKp) ϖ hϖ n
    letI : Module K E := Algebra.toModule
    letI : IsGalois K E :=
      equalCharacteristicTransportedLubinTateLevel_isGalois
        K p (hKp := hKp) ϖ hϖ n
    letI : FiniteDimensional K E :=
      equalCharacteristicTransportedLubinTateLevel_finiteDimensional
        K p (hKp := hKp) ϖ hϖ n
    let upperK := localUpperRamificationGroup K E
    Subgroup.map
        (equalCharacteristicTransportedLubinTateGaloisEquiv
          K p (hKp := hKp) ϖ hϖ n).toMonoidHom
        (upperB t) =
      upperK t := by
  let F := equalCharacteristicTargetLocalField K
  have hp : F.residueCharacteristic = p :=
    F.residueCharacteristic_eq_of_charP p
      ((Fact.out : Nat.Prime p).ne_zero)
  subst p
  convert
    equalCharacteristicTransportedLubinTateLocalUpperRamificationGroup_map_eq_residueCharacteristic
      K ϖ hϖ n t using 1

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.EqualCharacteristicTransportedLevelTower
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Towers of transported equal-characteristic Lubin--Tate levels

The explicit level fields form a tower inside the Laurent separable closure.
After transporting their base algebra to the target local field, the same
inclusions are target-field linear.  This file packages the resulting
restriction homomorphism and its compatibility with the unchanged
underlying Galois automorphisms.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

namespace LubinTate

open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.IsNonarchimedeanLocalField
open LubinTate.EqualCharacteristic
open RamificationTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Restriction between two transported Lubin--Tate levels, viewed as
extensions of the target equal-characteristic local field. -/
noncomputable def
    equalCharacteristicTransportedLubinTateRestrictNormalHom
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    {m n : ℕ} (hmn : m ≤ n) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    let L := equalCharacteristicLubinTateLevelField F n
    letI : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F m
    letI : Algebra B L :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ m
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    Gal(L / K) →* Gal(E / K) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  letI hKq : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let L := equalCharacteristicLubinTateLevelField F n
  letI : Algebra B E :=
    equalCharacteristicLubinTateLevelAlgebra F m
  letI : Algebra B L :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let hEL : E ≤ L :=
    equalCharacteristicLubinTateLevelField_mono F hmn
  letI : IsGalois B E :=
    equalCharacteristicLubinTateLevelField_isGalois F m
  let restrictB :=
    intermediateFieldRestrictNormalHom E L hEL
  letI : CharP K p := hKp
  letI : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ m
  letI : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  exact
    (equalCharacteristicTransportedLubinTateGaloisEquiv
        K p ϖ hϖ m).toMonoidHom.comp
      (restrictB.comp
        (equalCharacteristicTransportedLubinTateGaloisEquiv
          K p ϖ hϖ n).symm.toMonoidHom)

/-- Evaluation of transported restriction agrees in the common Laurent
separable closure with restricting the underlying automorphism. -/
theorem
    equalCharacteristicTransportedLubinTateRestrictNormalHom_apply_val
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    {m n : ℕ} (hmn : m ≤ n)
    (σ :
      let F := equalCharacteristicTargetLocalField K
      letI : CharP K F.residueCharacteristic :=
        equalCharacteristicTargetResidueCharacteristicCharP K p
      let L := equalCharacteristicLubinTateLevelField F n
      letI : CharP K p := hKp
      letI : Algebra K L :=
        equalCharacteristicTransportedLubinTateLevelAlgebra
          K p ϖ hϖ n
      Gal(L / K))
    (x :
      let F := equalCharacteristicTargetLocalField K
      letI : CharP K F.residueCharacteristic :=
        equalCharacteristicTargetResidueCharacteristicCharP K p
      equalCharacteristicLubinTateLevelField F m) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    let L := equalCharacteristicLubinTateLevelField F n
    letI : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F m
    letI : Algebra B L :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ m
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let hEL : E ≤ L :=
      equalCharacteristicLubinTateLevelField_mono F hmn
    letI : CharP K p := hKp
    E.val
        (equalCharacteristicTransportedLubinTateRestrictNormalHom
          K p ϖ hϖ hmn σ x) =
      L.val (σ (IntermediateField.inclusion hEL x)) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let hKq : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let L := equalCharacteristicLubinTateLevelField F n
  let : Algebra B E :=
    equalCharacteristicLubinTateLevelAlgebra F m
  let : Algebra B L :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let hEL : E ≤ L :=
    equalCharacteristicLubinTateLevelField_mono F hmn
  let : IsGalois B E :=
    equalCharacteristicLubinTateLevelField_isGalois F m
  let restrictB :=
    intermediateFieldRestrictNormalHom E L hEL
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ m
  let : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  let qE :=
    equalCharacteristicTransportedLubinTateGaloisEquiv
      K p ϖ hϖ m
  let qL :=
    equalCharacteristicTransportedLubinTateGaloisEquiv
      K p ϖ hϖ n
  have hrestrict :
      E.val (restrictB (qL.symm σ) x) =
        L.val (qL.symm σ (IntermediateField.inclusion hEL x)) :=
    intermediateFieldRestrictNormalHom_apply_val
      E L hEL (qL.symm σ) x
  have hqL :
      L.val (qL.symm σ (IntermediateField.inclusion hEL x)) =
        L.val (σ (IntermediateField.inclusion hEL x)) := by
    have h :=
      congrArg
        (fun τ : Gal(L / K) =>
          L.val (τ (IntermediateField.inclusion hEL x)))
        (qL.apply_symm_apply σ)
    rw [equalCharacteristicTransportedLubinTateGaloisEquiv_apply] at h
    exact h
  change E.val (qE (restrictB (qL.symm σ)) x) =
    L.val (σ (IntermediateField.inclusion hEL x))
  rw [equalCharacteristicTransportedLubinTateGaloisEquiv_apply]
  exact hrestrict.trans hqL

/-- The Galois-group identifications at two levels commute with restriction
between those levels. -/
theorem
    equalCharacteristicTransportedLubinTateGaloisEquiv_restrict
    (p : ℕ) [Fact p.Prime] [hKp : CharP K p]
    (ϖ : Kˣ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    {m n : ℕ} (hmn : m ≤ n)
    (σ :
      let F := equalCharacteristicTargetLocalField K
      let B := F.residueField⸨X⸩
      letI : CharP K F.residueCharacteristic :=
        equalCharacteristicTargetResidueCharacteristicCharP K p
      let L := equalCharacteristicLubinTateLevelField F n
      letI : Algebra B L :=
        equalCharacteristicLubinTateLevelAlgebra F n
      Gal(L / B)) :
    let F := equalCharacteristicTargetLocalField K
    let B := F.residueField⸨X⸩
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let E := equalCharacteristicLubinTateLevelField F m
    let L := equalCharacteristicLubinTateLevelField F n
    letI : Algebra B E :=
      equalCharacteristicLubinTateLevelAlgebra F m
    letI : Algebra B L :=
      equalCharacteristicLubinTateLevelAlgebra F n
    letI : CharP K p := hKp
    letI : Algebra K E :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ m
    letI : Algebra K L :=
      equalCharacteristicTransportedLubinTateLevelAlgebra
        K p ϖ hϖ n
    letI : CharP K F.residueCharacteristic :=
      equalCharacteristicTargetResidueCharacteristicCharP K p
    let hEL : E ≤ L :=
      equalCharacteristicLubinTateLevelField_mono F hmn
    letI : CharP K p := hKp
    equalCharacteristicTransportedLubinTateRestrictNormalHom
        K p ϖ hϖ hmn
        (equalCharacteristicTransportedLubinTateGaloisEquiv
          K p ϖ hϖ n σ) =
      equalCharacteristicTransportedLubinTateGaloisEquiv
        K p ϖ hϖ m
        (intermediateFieldRestrictNormalHom E L hEL σ) := by
  let F := equalCharacteristicTargetLocalField K
  let B := F.residueField⸨X⸩
  let hKq : CharP K F.residueCharacteristic :=
    equalCharacteristicTargetResidueCharacteristicCharP K p
  let E := equalCharacteristicLubinTateLevelField F m
  let L := equalCharacteristicLubinTateLevelField F n
  let : Algebra B E :=
    equalCharacteristicLubinTateLevelAlgebra F m
  let : Algebra B L :=
    equalCharacteristicLubinTateLevelAlgebra F n
  let hEL : E ≤ L :=
    equalCharacteristicLubinTateLevelField_mono F hmn
  let : IsGalois B E :=
    equalCharacteristicLubinTateLevelField_isGalois F m
  let : CharP K p := hKp
  let : Algebra K E :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ m
  let : Algebra K L :=
    equalCharacteristicTransportedLubinTateLevelAlgebra
      K p ϖ hϖ n
  apply AlgEquiv.ext
  intro x
  apply E.val.injective
  calc
    E.val
        (equalCharacteristicTransportedLubinTateRestrictNormalHom
          K p ϖ hϖ hmn
          (equalCharacteristicTransportedLubinTateGaloisEquiv
            K p ϖ hϖ n σ) x) =
        L.val
          (equalCharacteristicTransportedLubinTateGaloisEquiv
            K p ϖ hϖ n σ
            (IntermediateField.inclusion hEL x)) :=
      equalCharacteristicTransportedLubinTateRestrictNormalHom_apply_val
        K p ϖ hϖ hmn _ x
    _ = L.val (σ (IntermediateField.inclusion hEL x)) := by
      rw [equalCharacteristicTransportedLubinTateGaloisEquiv_apply]
    _ =
        E.val
          (intermediateFieldRestrictNormalHom E L hEL σ x) :=
      (intermediateFieldRestrictNormalHom_apply_val
        E L hEL σ x).symm
    _ =
        E.val
          (equalCharacteristicTransportedLubinTateGaloisEquiv
            K p ϖ hϖ m
            (intermediateFieldRestrictNormalHom E L hEL σ) x) := by
      rw [equalCharacteristicTransportedLubinTateGaloisEquiv_apply]

end LubinTate

end

end
