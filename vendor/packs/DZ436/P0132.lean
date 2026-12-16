-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0126
public import DZ436.P0110
public import DZ436.P0036
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

@[expose] public section

-- Begin source: GaloisCohomology.Kummer.Concrete.LocalMaximalKummerExtension
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Maximal finite Kummer extensions of local fields

For a positive integer `n` that is nonzero in a nonarchimedean local field,
the Kummer extension obtained by adjoining all `n`-th roots is finite.
-/

noncomputable section

universe v

namespace KummerTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The maximal restricted radical quotient is finite when the exponent is
nonzero in the local field. -/
theorem finite_maximalRestrictedRadicalQuotient
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) :
    Finite (RestrictedRadicalQuotient n (maximalKummerSubgroup K n)) := by
  let _ : Finite (Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) :=
    LocalFieldTheory.finite_nthPowerQuotient_of_natCast_ne_zero
      K (n : ℕ) hnK
  exact Finite.of_equiv
    (Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range)
    (maximalRestrictedRadicalQuotientEquiv K n).toEquiv

variable {Omega : Type v} [Field Omega] [Algebra K Omega] [IsSepClosure K Omega]

/-- The maximal exponent-`n` Kummer extension is finite-dimensional. -/
theorem maximalKummerRadicalExtension_finiteDimensional
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    FiniteDimensional K
      (kummerRadicalExtension (K := K) (Omega := Omega) n
        (maximalKummerSubgroup K n).1) := by
  let Delta := maximalKummerSubgroup K n
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta.1
  let R := RestrictedRadicalQuotient n Delta
  let M := nthRootsSubgroup E (n : ℕ)
  let _ : IsGalois K E :=
    kummerRadicalExtension_isGalois (K := K) (Omega := Omega) n Delta.1
  let _ : Finite R := finite_maximalRestrictedRadicalQuotient K n hnK
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let _ : Fintype M := nthRootsSubgroupFintype E (n : ℕ)
  let _ : Finite (R →* M) :=
    Finite.of_injective (fun chi : R →* M => (chi : R → M))
      DFunLike.coe_injective
  let e := kummerRadicalExtensionRestrictedTransposeMulEquiv
    (K := K) (Omega := Omega) n hnK hmu Delta
  let _ : Finite Gal(E/K) := Finite.of_equiv (R →* M) e.symm.toEquiv
  exact IsGalois.finiteDimensional_of_finite K E

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.SimpleExtension
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Simple Kummer extensions

This file exposes the chosen singleton-radical construction used in
Kummer theory.  For `b : Kˣ`, it chooses an embedded field
`K(ⁿ√b)` inside the separable closure and proves that, when `K` contains
the `n`-th roots of unity, this is a finite cyclic Galois extension.
-/

noncomputable section

namespace KummerTheory

variable (K : Type) [Field K]

/-- A chosen `n`-th root of `b` in the separable closure. -/
noncomputable def chosenSimpleKummerRoot
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    SeparableClosure K :=
  Classical.choose
    (exists_kummerRootSet
      (K := K) (Omega := SeparableClosure K) n hnK
      (maximalKummerSubgroup K n).1
      (⟨b, by simp [maximalKummerSubgroup]⟩ :
        (maximalKummerSubgroup K n).1))

/-- The chosen root belongs to the maximal Kummer root set. -/
theorem chosenSimpleKummerRoot_mem
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    chosenSimpleKummerRoot K n hnK b ∈
      kummerRootSet (K := K) (Omega := SeparableClosure K) n
        (maximalKummerSubgroup K n).1 :=
  (Classical.choose_spec
    (exists_kummerRootSet
      (K := K) (Omega := SeparableClosure K) n hnK
      (maximalKummerSubgroup K n).1
      (⟨b, by simp [maximalKummerSubgroup]⟩ :
        (maximalKummerSubgroup K n).1))).1

/-- The chosen element is an actual `n`-th root of `b`. -/
theorem chosenSimpleKummerRoot_pow
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    chosenSimpleKummerRoot K n hnK b ^ (n : ℕ) =
      algebraMap K (SeparableClosure K) (b : K) :=
  (Classical.choose_spec
    (exists_kummerRootSet
      (K := K) (Omega := SeparableClosure K) n hnK
      (maximalKummerSubgroup K n).1
      (⟨b, by simp [maximalKummerSubgroup]⟩ :
        (maximalKummerSubgroup K n).1))).2

/-- The simple Kummer extension generated by the chosen root of `b`. -/
def chosenSimpleKummerExtension
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K {chosenSimpleKummerRoot K n hnK b}

/-- The simple extension generated by one chosen radical is contained in the
extension generated by all radicals of the maximal Kummer subgroup. -/
theorem chosenSimpleKummerExtension_le_maximalKummerExtension
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    chosenSimpleKummerExtension K n hnK b ≤
      kummerRadicalExtension
        (K := K) (Omega := SeparableClosure K) n
          (maximalKummerSubgroup K n).1 := by
  rw [chosenSimpleKummerExtension]
  apply IntermediateField.adjoin_le_iff.mpr
  intro beta hbeta
  have hbeta' : beta = chosenSimpleKummerRoot K n hnK b :=
    Set.mem_singleton_iff.mp hbeta
  subst beta
  rw [kummerRadicalExtension]
  exact IntermediateField.subset_adjoin K _
    (chosenSimpleKummerRoot_mem K n hnK b)

/-- The chosen radical as a unit of `K(ⁿ√b)`. -/
noncomputable def chosenSimpleKummerRootUnit
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    (chosenSimpleKummerExtension K n hnK b)ˣ :=
  Units.mk0
    ⟨chosenSimpleKummerRoot K n hnK b,
      IntermediateField.subset_adjoin K
        {chosenSimpleKummerRoot K n hnK b}
        (Set.mem_singleton (chosenSimpleKummerRoot K n hnK b))⟩
    (by
      intro hzero
      apply kummerRootSet_ne_zero
        (K := K) (Omega := SeparableClosure K) n
        (maximalKummerSubgroup K n).1
        (chosenSimpleKummerRoot_mem K n hnK b)
      exact congrArg Subtype.val hzero)

/-- The radical still has `n`-th power `b` in the simple extension. -/
@[simp]
theorem chosenSimpleKummerRootUnit_pow
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    chosenSimpleKummerRootUnit K n hnK b ^ (n : ℕ) =
      Units.map
        (algebraMap K (chosenSimpleKummerExtension K n hnK b)).toMonoidHom b := by
  apply Units.ext
  apply Subtype.ext
  exact chosenSimpleKummerRoot_pow K n hnK b

/-- The chosen radical generates the whole simple extension. -/
theorem chosenSimpleKummerExtension_adjoin_root_eq_top
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    let E := chosenSimpleKummerExtension K n hnK b
    IntermediateField.adjoin K
      {((chosenSimpleKummerRootUnit K n hnK b : Eˣ) : E)} = ⊤ := by
  let E := chosenSimpleKummerExtension K n hnK b
  let beta : E := (chosenSimpleKummerRootUnit K n hnK b : Eˣ)
  let R : IntermediateField K E :=
    IntermediateField.adjoin K {beta}
  change R = ⊤
  apply top_unique
  intro x _
  have hall : ∀ y : SeparableClosure K, ∀ hy : y ∈ E,
      (⟨y, hy⟩ : E) ∈ R := by
    intro y hy
    change y ∈ IntermediateField.adjoin K
      {chosenSimpleKummerRoot K n hnK b} at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
        have hy' : y = chosenSimpleKummerRoot K n hnK b :=
          Set.mem_singleton_iff.mp hy
        subst y
        apply IntermediateField.subset_adjoin K
        rw [Set.mem_singleton_iff]
        apply Subtype.ext
        rfl
    | algebraMap a => exact R.algebraMap_mem a
    | add x y hx hy ihx ihy => exact R.add_mem ihx ihy
    | inv x hx ihx => exact R.inv_mem ihx
    | mul x y hx hy ihx ihy => exact R.mul_mem ihx ihy
  exact hall x.1 x.property

/-- The extension generated by the chosen simple Kummer root is finite-dimensional. -/
theorem chosenSimpleKummerExtension_finiteDimensional
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ) :
    FiniteDimensional K (chosenSimpleKummerExtension K n hnK b) := by
  apply IntermediateField.finiteDimensional_adjoin
  intro x hx
  have hx' : x = chosenSimpleKummerRoot K n hnK b :=
    Set.mem_singleton_iff.mp hx
  subst x
  apply IsIntegral.of_pow n.pos
  rw [chosenSimpleKummerRoot_pow K n hnK b]
  exact isIntegral_algebraMap

/-- If `K` contains `μₙ`, then `K(ⁿ√b) / K` is abelian Galois. -/
theorem chosenSimpleKummerExtension_isAbelianGalois
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    IsAbelianGalois K (chosenSimpleKummerExtension K n hnK b) := by
  classical
  let Delta := maximalKummerSubgroup K n
  let beta := chosenSimpleKummerRoot K n hnK b
  let T : Finset (SeparableClosure K) := {beta}
  have hT : (T : Set (SeparableClosure K)) ⊆
      kummerRootSet (K := K) (Omega := SeparableClosure K) n Delta.1 := by
    intro x hx
    have hx' : x = beta := by simpa [T] using hx
    subst x
    simpa [Delta, beta] using chosenSimpleKummerRoot_mem K n hnK b
  let Delta0 := admissibleFiniteSupportSubgroup
    (K := K) (Omega := SeparableClosure K) n Delta T hT
  have hAbelian : IsAbelianGalois K
      (kummerRadicalExtension
        (K := K) (Omega := SeparableClosure K) n Delta0.1) :=
    kummerRadicalExtension_isAbelianGalois
      (K := K) (Omega := SeparableClosure K) n hmu Delta0.1
  have hfield := kummerRadicalExtension_admissibleFiniteSupport_eq
    (K := K) (Omega := SeparableClosure K) n Delta T hT hmu
  rw [hfield] at hAbelian
  change IsAbelianGalois K
    (IntermediateField.adjoin K (T : Set (SeparableClosure K))) at hAbelian
  have hTset : (T : Set (SeparableClosure K)) =
      {chosenSimpleKummerRoot K n hnK b} := by
    ext x
    simp [T, beta]
  rw [hTset] at hAbelian
  exact hAbelian

/-- Every Galois root quotient of the chosen radical is an `n`-th root
of unity. -/
theorem chosenSimpleKummer_rootQuotient_mem
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ)
    (sigma : Gal((chosenSimpleKummerExtension K n hnK b)/K)) :
    rootQuotient
        (K := K) (L := chosenSimpleKummerExtension K n hnK b)
        (chosenSimpleKummerRootUnit K n hnK b) sigma ∈
      nthRootsSubgroup (chosenSimpleKummerExtension K n hnK b) (n : ℕ) := by
  apply rootQuotient_mem_nthRootsSubgroup_of_pow_fixed
  intro tau
  rw [chosenSimpleKummerRootUnit_pow K n hnK b]
  exact RadicalDatum.smul_algebraMap_unit
    (K := K) (L := chosenSimpleKummerExtension K n hnK b) tau b

/-- The root quotient of the chosen radical is a character of the
Galois group. -/
noncomputable def chosenSimpleKummerRootCharacter
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    Gal((chosenSimpleKummerExtension K n hnK b)/K) →*
      nthRootsSubgroup (chosenSimpleKummerExtension K n hnK b) (n : ℕ) :=
  let E := chosenSimpleKummerExtension K n hnK b
  let : MulDistribMulAction Gal(E/K) Eˣ :=
    AlgEquiv.instMulDistribMulActionUnits
  let D :=
    chosenFiniteKummerRadicalDatum (K := K) (L := E) n
  let delta : D.carrier :=
    ⟨b, chosenSimpleKummerRootUnit K n hnK b,
      chosenSimpleKummerRootUnit_pow K n hnK b⟩
  let hfixed :
      ∀ sigma : Gal(E/K), ∀ u : Eˣ,
        u ^ (n : ℕ) = 1 →
          Units.map sigma.toMonoidHom u = u :=
    nthRootsOfUnity_fixed (K := K) (L := E) n
      (nthRootsOfUnityInBase_of_primitiveRoots
        (K := K) (L := E) n hmu)
  D.rootCharacterToMuWithoutSection delta hfixed

/-- The character attached to the chosen Kummer root agrees with the root
quotient of the chosen generator. -/
@[simp]
theorem chosenSimpleKummerRootCharacter_apply
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ)
    (sigma : Gal((chosenSimpleKummerExtension K n hnK b)/K)) :
    chosenSimpleKummerRootCharacter K n hnK hmu b sigma =
      ⟨rootQuotient
          (K := K) (L := chosenSimpleKummerExtension K n hnK b)
          (chosenSimpleKummerRootUnit K n hnK b) sigma,
        chosenSimpleKummer_rootQuotient_mem K n hnK b sigma⟩ := by
  let E := chosenSimpleKummerExtension K n hnK b
  let _ : MulDistribMulAction Gal(E/K) Eˣ :=
    AlgEquiv.instMulDistribMulActionUnits
  let D :=
    chosenFiniteKummerRadicalDatum (K := K) (L := E) n
  let delta : D.carrier :=
    ⟨b, chosenSimpleKummerRootUnit K n hnK b,
      chosenSimpleKummerRootUnit_pow K n hnK b⟩
  let hfixed :
      ∀ tau : Gal(E/K), ∀ u : Eˣ,
        u ^ (n : ℕ) = 1 →
          Units.map tau.toMonoidHom u = u :=
    nthRootsOfUnity_fixed (K := K) (L := E) n
      (nthRootsOfUnityInBase_of_primitiveRoots
        (K := K) (L := E) n hmu)
  apply Subtype.ext
  change
    D.rootCharacter delta hfixed sigma =
      rootQuotient
        (K := K) (L := E)
        (chosenSimpleKummerRootUnit K n hnK b) sigma
  exact
    (D.rootCharacter_eq_of_same_pow hfixed delta
      (chosenSimpleKummerRootUnit_pow K n hnK b) sigma).symm

/-- A Galois automorphism fixes the chosen radical exactly when it is the
identity. -/
theorem chosenSimpleKummerRootQuotient_eq_one_iff
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) (b : Kˣ)
    (sigma : Gal((chosenSimpleKummerExtension K n hnK b)/K)) :
    rootQuotient
        (K := K) (L := chosenSimpleKummerExtension K n hnK b)
        (chosenSimpleKummerRootUnit K n hnK b) sigma = 1 ↔
      sigma = 1 := by
  constructor
  · intro hquot
    have hfix := (rootQuotient_eq_one_iff
      (K := K) (L := chosenSimpleKummerExtension K n hnK b)
      (chosenSimpleKummerRootUnit K n hnK b) sigma).1 hquot
    apply AlgEquiv.coe_toAlgHom_injective
    apply IntermediateField.adjoin_algHom_ext K
    intro beta hbeta
    have hbeta' : beta = chosenSimpleKummerRoot K n hnK b :=
      Set.mem_singleton_iff.mp hbeta
    subst beta
    have hval := congrArg Units.val hfix
    change
      sigma
          (chosenSimpleKummerRootUnit K n hnK b :
            chosenSimpleKummerExtension K n hnK b) =
        (1 : Gal((chosenSimpleKummerExtension K n hnK b)/K))
          (chosenSimpleKummerRootUnit K n hnK b :
            chosenSimpleKummerExtension K n hnK b)
    exact hval
  · rintro rfl
    exact rootQuotient_one
      (K := K) (L := chosenSimpleKummerExtension K n hnK b)
      (chosenSimpleKummerRootUnit K n hnK b)

/-- Evaluation on the generating radical separates all automorphisms. -/
theorem chosenSimpleKummerRootCharacter_injective
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    Function.Injective
      (chosenSimpleKummerRootCharacter K n hnK hmu b) := by
  intro sigma tau hst
  apply div_eq_one.mp
  apply
    (chosenSimpleKummerRootQuotient_eq_one_iff
      K n hnK b (sigma / tau)).1
  have hchar :
      chosenSimpleKummerRootCharacter K n hnK hmu b (sigma / tau) = 1 := by
    rw [map_div, hst]
    exact div_self' _
  rw [chosenSimpleKummerRootCharacter_apply K n hnK hmu b] at hchar
  exact congrArg Subtype.val hchar

/-- The Galois group of a simple Kummer extension is cyclic. -/
theorem chosenSimpleKummerExtension_isCyclic
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ) :
    IsCyclic Gal((chosenSimpleKummerExtension K n hnK b)/K) := by
  let : IsAbelianGalois K (chosenSimpleKummerExtension K n hnK b) :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  exact
    isCyclic_of_injective
      (chosenSimpleKummerRootCharacter K n hnK hmu b)
      (chosenSimpleKummerRootCharacter_injective K n hnK hmu b)

/-- Every automorphism of a simple Kummer extension has exponent
dividing `n`. -/
theorem chosenSimpleKummerExtension_galois_pow_eq_one
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (b : Kˣ)
    (sigma : Gal((chosenSimpleKummerExtension K n hnK b)/K)) :
    sigma ^ (n : ℕ) = 1 := by
  apply chosenSimpleKummerRootCharacter_injective K n hnK hmu b
  rw [map_pow, map_one]
  apply Subtype.ext
  exact (chosenSimpleKummerRootCharacter K n hnK hmu b sigma).property

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.SimpleExtensionNorm
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Norm witnesses in simple Kummer extensions

This file constructs a field-generic norm witness for the pair formed by a
unit and its nonzero complement.  The construction uses the finite quotient
of the roots of unity by the image of the simple Kummer character, so it does
not require the defining power polynomial to be irreducible.
-/

noncomputable section

namespace KummerTheory

open scoped BigOperators

variable (K : Type) [Field K]

/-- If both `a` and `1 - a` are nonzero, then `a` is a norm from the simple
Kummer extension obtained by adjoining an `n`-th root of `1 - a`. -/
theorem unit_mem_localNormSubgroup_chosenSimpleKummerExtension_one_sub
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a : Kˣ) (h_one_sub : 1 - (a : K) ≠ 0) :
    a ∈ LocalFieldTheory.localNormSubgroup K
      (chosenSimpleKummerExtension K n hnK
        (Units.mk0 (1 - (a : K)) h_one_sub)) := by
  classical
  let b : Kˣ := Units.mk0 (1 - (a : K)) h_one_sub
  let E := chosenSimpleKummerExtension K n hnK b
  let beta : Eˣ := chosenSimpleKummerRootUnit K n hnK b
  let _ : FiniteDimensional K E :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let _ : IsAbelianGalois K E :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let _ : MulDistribMulAction Gal(E / K) Eˣ :=
    AlgEquiv.instMulDistribMulActionUnits
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let mu := nthRootsSubgroup E (n : ℕ)
  let chi : Gal(E / K) →* mu :=
    chosenSimpleKummerRootCharacter K n hnK hmu b
  let H : Subgroup mu := chi.range
  let Q := mu ⧸ H
  let _ : Fintype mu := nthRootsSubgroupFintype E (n : ℕ)
  let _ : Fintype Q := Fintype.ofFinite _
  have hchi : Function.Injective chi := by
    simpa only [chi, E] using
      chosenSimpleKummerRootCharacter_injective K n hnK hmu b
  let indexMap : Q × Gal(E / K) → mu := fun p =>
    Quotient.out p.1 * chi p.2
  have indexMap_injective : Function.Injective indexMap := by
    rintro ⟨q, sigma⟩ ⟨r, tau⟩ h
    have hchi_sigma : chi sigma ∈ H := ⟨sigma, rfl⟩
    have hchi_tau : chi tau ∈ H := ⟨tau, rfl⟩
    have hq : q = r := by
      have hm := congrArg
        (fun z : mu => (QuotientGroup.mk z : Q)) h
      rw [QuotientGroup.mk_mul_of_mem _ hchi_sigma,
        QuotientGroup.mk_mul_of_mem _ hchi_tau] at hm
      simpa only [Quotient.out_eq'] using hm
    subst r
    have hsigma : sigma = tau := by
      apply hchi
      exact mul_left_cancel h
    subst tau
    rfl
  have indexMap_surjective : Function.Surjective indexMap := by
    intro z
    let q : Q := QuotientGroup.mk z
    have hrel : (Quotient.out q) ⁻¹ * z ∈ H := by
      apply QuotientGroup.leftRel_apply.mp
      exact @Quotient.exact' mu (QuotientGroup.leftRel H) _ _
        (by simpa only [q] using Quotient.out_eq' q)
    change (Quotient.out q) ⁻¹ * z ∈ chi.range at hrel
    rcases hrel with ⟨sigma, hsigma⟩
    refine ⟨(q, sigma), ?_⟩
    change Quotient.out q * chi sigma = z
    rw [hsigma]
    simp
  let indexEquiv : Q × Gal(E / K) ≃ mu :=
    Equiv.ofBijective indexMap ⟨indexMap_injective, indexMap_surjective⟩
  have indexEquiv_apply (q : Q) (sigma : Gal(E / K)) :
      indexEquiv (q, sigma) = Quotient.out q * chi sigma := by
    rfl
  have factor_ne (q : Q) :
      1 - ((((Quotient.out q : mu).1 : Eˣ) : E) * (beta : E)) ≠ 0 := by
    intro hzero
    have hmul : (Quotient.out q : mu).1 * beta = 1 := by
      apply Units.ext
      exact (sub_eq_zero.mp hzero).symm
    have hb_map : Units.map (algebraMap K E).toMonoidHom b = 1 := by
      calc
        Units.map (algebraMap K E).toMonoidHom b = beta ^ (n : ℕ) :=
          (chosenSimpleKummerRootUnit_pow K n hnK b).symm
        _ = ((Quotient.out q : mu).1 * beta) ^ (n : ℕ) := by
          rw [mul_pow, (Quotient.out q : mu).2, one_mul]
        _ = 1 := by rw [hmul, one_pow]
    have hb : b = 1 :=
      (Units.map_injective (f := (algebraMap K E).toMonoidHom)
        (algebraMap K E).injective) hb_map
    have hb_val := congrArg Units.val hb
    change 1 - (a : K) = 1 at hb_val
    exact a.ne_zero (sub_eq_self.mp hb_val)
  let factor (q : Q) : Eˣ :=
    Units.mk0
      (1 - ((((Quotient.out q : mu).1 : Eˣ) : E) * (beta : E)))
      (factor_ne q)
  let witness : Eˣ := ∏ q : Q, factor q
  let hbase : NthRootsOfUnityInBase (K := K) (L := E) n :=
    nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := E) n hmu
  have chi_mul_beta (sigma : Gal(E / K)) :
      (chi sigma).1 * beta = Units.map sigma.toMonoidHom beta := by
    change
      (chosenSimpleKummerRootCharacter K n hnK hmu b sigma).1 * beta =
        Units.map sigma.toMonoidHom beta
    rw [chosenSimpleKummerRootCharacter_apply]
    change
      rootQuotient (K := K) (L := E) beta sigma * beta =
        Units.map sigma.toMonoidHom beta
    simp only [rootQuotient]
    rw [div_mul_cancel]
    simp only [AlgEquiv.smul_units_def]
    apply Units.ext
    rfl
  have map_factor (sigma : Gal(E / K)) (q : Q) :
      sigma (factor q : E) =
        1 - (((((Quotient.out q : mu) * chi sigma).1 : Eˣ) : E) *
          (beta : E)) := by
    have hroot_fixed := nthRootsOfUnity_fixed n hbase sigma
      (Quotient.out q : mu).1 (Quotient.out q : mu).2
    change
      Units.map sigma.toMonoidHom (Quotient.out q : mu).1 =
        (Quotient.out q : mu).1 at hroot_fixed
    have hroot_fixed_val := congrArg Units.val hroot_fixed
    have hbeta_val := congrArg Units.val (chi_mul_beta sigma)
    change
      sigma
          (1 - (((Quotient.out q : mu).1 : Eˣ) : E) * (beta : E)) =
        1 - (((((Quotient.out q : mu) * chi sigma).1 : Eˣ) : E) *
          (beta : E))
    rw [map_sub, map_one, map_mul]
    change
      sigma ((((Quotient.out q : mu).1 : Eˣ) : E)) =
        (((Quotient.out q : mu).1 : Eˣ) : E) at hroot_fixed_val
    change
      ((((chi sigma).1 * beta : Eˣ) : E)) = sigma (beta : E) at hbeta_val
    rw [hroot_fixed_val, ← hbeta_val]
    change
      1 - ((((Quotient.out q : mu).1 : Eˣ) : E) *
          ((((chi sigma).1 : Eˣ) : E) * (beta : E))) =
        1 - (((((Quotient.out q : mu).1 : Eˣ) : E) *
          (((chi sigma).1 : Eˣ) : E)) * (beta : E))
    rw [mul_assoc]
  let rootsEquiv :
      mu ≃ {z : E // z ∈ Polynomial.nthRootsFinset (n : ℕ) (1 : E)} :=
    { toFun := fun z =>
        ⟨((z.1 : Eˣ) : E), by
          rw [Polynomial.mem_nthRootsFinset n.pos]
          exact congrArg Units.val z.2⟩
      invFun := fun z =>
        ⟨Units.mk0 z.1
            (Polynomial.ne_zero_of_mem_nthRootsFinset one_ne_zero z.2),
          by
            apply Units.ext
            exact (Polynomial.mem_nthRootsFinset n.pos (1 : E)).1 z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Units.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  have roots_product :
      Finset.univ.prod
          (fun z : mu => 1 - (((z.1 : Eˣ) : E) * (beta : E))) =
        1 - (beta : E) ^ (n : ℕ) := by
    obtain ⟨zeta, hzeta_mem⟩ := hmu
    have hzeta : IsPrimitiveRoot zeta (n : ℕ) :=
      (mem_primitiveRoots n.pos).1 hzeta_mem
    have hzeta_E : IsPrimitiveRoot (algebraMap K E zeta) (n : ℕ) :=
      hzeta.map_of_injective (algebraMap K E).injective
    calc
      Finset.univ.prod
          (fun z : mu => 1 - (((z.1 : Eˣ) : E) * (beta : E))) =
          Finset.univ.prod
            (fun z : {z : E //
                z ∈ Polynomial.nthRootsFinset (n : ℕ) (1 : E)} =>
              1 - ((z : E) * (beta : E))) := by
        exact Fintype.prod_equiv rootsEquiv _ _ (fun _ => rfl)
      _ = (Polynomial.nthRootsFinset (n : ℕ) (1 : E)).prod
            (fun z => 1 - z * (beta : E)) := by
        simpa only using
          (Finset.prod_coe_sort
            (s := Polynomial.nthRootsFinset (n : ℕ) (1 : E))
            (f := fun z => 1 - z * (beta : E)))
      _ = 1 - (beta : E) ^ (n : ℕ) := by
        simpa only [one_pow] using
          (hzeta_E.pow_sub_pow_eq_prod_sub_mul
            (1 : E) (beta : E) n.pos).symm
  change a ∈ (LocalFieldTheory.normUnits K E).range
  refine ⟨witness, ?_⟩
  apply Units.ext
  apply (algebraMap K E).injective
  change
    algebraMap K E (Algebra.norm K (witness : E)) =
      algebraMap K E (a : K)
  calc
    algebraMap K E (Algebra.norm K (witness : E)) =
        Finset.univ.prod
          (fun sigma : Gal(E / K) => sigma (witness : E)) :=
      Algebra.norm_eq_prod_automorphisms K (witness : E)
    _ = Finset.univ.prod (fun sigma : Gal(E / K) =>
          Finset.univ.prod (fun q : Q => sigma (factor q : E))) := by
      apply Finset.prod_congr rfl
      intro sigma _
      simp only [witness, Units.coe_prod, map_prod]
    _ = Finset.univ.prod (fun sigma : Gal(E / K) =>
          Finset.univ.prod (fun q : Q =>
            1 - (((((Quotient.out q : mu) * chi sigma).1 : Eˣ) : E) *
              (beta : E)))) := by
      apply Finset.prod_congr rfl
      intro sigma _
      apply Finset.prod_congr rfl
      intro q _
      exact map_factor sigma q
    _ = Finset.univ.prod (fun p : Q × Gal(E / K) =>
          1 - (((((Quotient.out p.1 : mu) * chi p.2).1 : Eˣ) : E) *
            (beta : E))) := by
      exact (Fintype.prod_prod_type_right' _).symm
    _ = Finset.univ.prod
          (fun z : mu => 1 - (((z.1 : Eˣ) : E) * (beta : E))) := by
      exact Fintype.prod_equiv indexEquiv _ _ (by
        intro p
        rw [indexEquiv_apply p.1 p.2])
    _ = 1 - (beta : E) ^ (n : ℕ) := roots_product
    _ = algebraMap K E (a : K) := by
      have hbeta_pow := congrArg Units.val
        (chosenSimpleKummerRootUnit_pow K n hnK b)
      change
        (beta : E) ^ (n : ℕ) =
          algebraMap K E (1 - (a : K)) at hbeta_pow
      rw [hbeta_pow, map_sub, map_one]
      ring

end KummerTheory

end

end
