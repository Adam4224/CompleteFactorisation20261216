-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayLocalHigherUnitGroup
public import DZ436.P0073
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.IsRayCongruent
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayPrincipalIdealSubgroup
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import DZ436.P0080
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassOfFinitePrime
public import DZ436.P0206
public import DZ436.P0199
public import DZ436.P0226
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAt
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import DZ436.P0212
public import DZ436.P0134
public import DZ436.P0222
public import DZ436.P0191
public import DZ436.P0009

@[expose] public section

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayLocalHigherUnitAntitone
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Monotonicity of local higher-unit groups
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u

open NumberField IsDedekindDomain

/-- Deeper local congruence conditions give smaller higher-unit groups. -/
theorem rayLocalHigherUnitGroup_antitone
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {m n : ℕ} (hmn : m ≤ n) :
    rayLocalHigherUnitGroup v n ≤ rayLocalHigherUnitGroup v m := by
  change RayClass.localHigherUnitGroup v n ≤
    RayClass.localHigherUnitGroup v m
  exact RayClass.localHigherUnitGroup_antitone v hmn

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.IsRayCongruentOfLe
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Ray congruence under enlargement of the modulus

A larger modulus has at least as strong a congruence condition at each
finite prime and at least as many real positivity conditions.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory.IsRayCongruent

universe u

open NumberField IsDedekindDomain

/-- An element ray-congruent for a larger modulus is ray-congruent for a
smaller modulus. -/
theorem of_le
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

end ClassFieldTheory.IsRayCongruent

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayPrincipalIdealMembership
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Membership in the ray-principal ideal subgroup

The ray-congruent generators already form a subgroup under the principal
ideal map, so taking their subgroup closure adds no new ideals.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace ClassFieldTheory

universe u

/-- A fractional ideal is ray-principal exactly when it has one
ray-congruent nonzero generator. -/
theorem mem_rayPrincipalIdealSubgroup_iff
    {K : Type u} [Field K] [NumberField K]
    (m : RayClassModulus K)
    (I : NumberFieldFractionalIdealGroup K) :
    I ∈ rayPrincipalIdealSubgroup m ↔
      ∃ x : Kˣ, IsRayCongruent m x ∧
        toPrincipalIdeal (𝓞 K) K x = I := by
  let P : Subgroup (NumberFieldFractionalIdealGroup K) := {
    carrier := {J | ∃ x : Kˣ,
      IsRayCongruent m x ∧ toPrincipalIdeal (𝓞 K) K x = J}
    one_mem' := by
      refine ⟨1, IsRayCongruent.one m, ?_⟩
      simp only [map_one]
    mul_mem' := by
      rintro J J' ⟨x, hx, hxJ⟩ ⟨y, hy, hyJ⟩
      refine ⟨x * y, IsRayCongruent.mul hx hy, ?_⟩
      rw [map_mul, hxJ, hyJ]
    inv_mem' := by
      rintro J ⟨x, hx, hxJ⟩
      refine ⟨x⁻¹, IsRayCongruent.inv hx, ?_⟩
      rw [map_inv, hxJ] }
  have hP : rayPrincipalIdealSubgroup m = P := by
    change Subgroup.closure (P : Set (NumberFieldFractionalIdealGroup K)) = P
    exact Subgroup.closure_eq P
  rw [hP]
  rfl

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayPrincipalIdealPrimeTo
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Ray-principal ideals are prime to the modulus

The local congruence condition makes the corresponding principal idèle
integral-unit-valued at every finite prime in the modulus support.
-/

open scoped Classical NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain

universe u

/-- A ray-principal fractional ideal has zero exponent at every finite
prime in the modulus support. -/
theorem rayPrincipalIdealSubgroup_le_primeToIdeals
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K) :
    rayPrincipalIdealSubgroup m ≤ rayClassPrimeToIdeals m := by
  intro I hI
  obtain ⟨x, hx, hIx⟩ := (mem_rayPrincipalIdealSubgroup_iff m I).1 hI
  intro v hv
  rw [← hIx, ← IdeleGroup.fractionalIdeal_principalIdele]
  change FractionalIdeal.count K v
      (((FractionalIdealGroup.factorization (K := K))
        (FiniteIdeleGroup.valuationVector
          (IdeleGroup.principalIdele K x).2) : FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0
  rw [FractionalIdealGroup.count_factorization,
    FiniteIdeleGroup.valuationVector_apply]
  apply (FiniteIdeleGroup.localOrder_eq_zero_iff v
    ((IdeleGroup.principalIdele K x).2 v)).2
  apply RayClass.localHigherUnitGroup_le_integralUnits v (m.finitePart v)
  exact hx.1 v hv

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.BigHilbertClassFieldPrimeSplittingPositivePrincipal
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Totally positive principal primes and splitting

A finite prime splits completely in the big Hilbert class field exactly
when its fractional ideal has a totally positive generator.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- Equivalently, a prime splits completely in the big Hilbert class field
exactly when it has a totally positive generator. -/
theorem finitePrime_splitsCompletelyInBigHilbertClassField_iff_positivePrincipal
    (K : Type) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E)
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePrimeSplitsCompletely K E v ↔
      ∃ x : Kˣ,
        (∀ w : RayClassRealPlace K,
          0 < w.1.embedding_of_isReal w.2 (x : K)) ∧
        toPrincipalIdeal (𝓞 K) K x = finitePrimeFractionalIdeal v := by
  rw [finitePrime_splitsCompletelyInBigHilbertClassField_iff K E hE v]
  change ((⟨finitePrimeFractionalIdeal v, _⟩ :
    rayClassPrimeToIdeals (narrowRayClassModulus K)) :
      RayClassGroup (narrowRayClassModulus K)) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  change finitePrimeFractionalIdeal v ∈
    rayPrincipalIdealSubgroup (narrowRayClassModulus K) ↔ _
  rw [mem_rayPrincipalIdealSubgroup_iff]
  simp [IsRayCongruent, narrowRayClassModulus]

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusIndependentOfPrime
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Independence of arithmetic Frobenius from the prime above

At an unramified prime of an abelian extension, all primes above the same
finite base prime give the same canonical arithmetic Frobenius element.
This is the equality, rather than merely conjugacy, needed to avoid choosing
an upstairs prime.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- At an unramified finite prime of an abelian extension, arithmetic
Frobenius is independent of the chosen prime above the base prime. -/
theorem arithmeticFrobeniusAt_eq_of_primesAbove
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w w' : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (hw' : w'.asIdeal.LiesOver v.asIdeal)
    (_hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    arithmeticFrobeniusAt (K := K) w =
      arithmeticFrobeniusAt (K := K) w' := by
  obtain ⟨τ, hτ⟩ := isConj_iff.mp
    (isConj_arithFrobAt (𝓞 K) (L ≃ₐ[K] L)
      w.asIdeal w'.asIdeal (hw.over.symm.trans hw'.over))
  calc
    arithmeticFrobeniusAt (K := K) w =
        τ * arithmeticFrobeniusAt (K := K) w * τ⁻¹ := by
      rw [IsMulCommutative.is_comm.comm τ
        (arithmeticFrobeniusAt (K := K) w), mul_assoc,
        mul_inv_cancel, mul_one]
    _ = arithmeticFrobeniusAt (K := K) w' := hτ

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAlgEquivTransport
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Arithmetic Frobenius under transport of a prime

An automorphism of an abelian extension may move a prime above a fixed base
prime. At an unramified prime, the arithmetic Frobenius element is unchanged.
The prime transport is Mathlib's equivalence of height-one spectra induced by
the automorphism of the ring of integers.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- In an abelian extension, transporting an unramified prime by a
`K`-automorphism does not change its arithmetic Frobenius element. -/
theorem arithmeticFrobeniusAt_mapAlgEquiv
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal)
    (σ : L ≃ₐ[K] L)
    (hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    arithmeticFrobeniusAt (K := K)
        ((HeightOneSpectrum.equivOfRingEquiv
          (RingOfIntegers.mapAlgEquiv σ).toRingEquiv) w) =
      arithmeticFrobeniusAt (K := K) w := by
  let e : (𝓞 L) ≃ₐ[𝓞 K] (𝓞 L) := RingOfIntegers.mapAlgEquiv σ
  have hwσ :
      ((HeightOneSpectrum.equivOfRingEquiv e.toRingEquiv) w).asIdeal.LiesOver
        v.asIdeal := by
    change (w.asIdeal.comap e.symm.toRingHom).LiesOver v.asIdeal
    refine ⟨?_⟩
    change v.asIdeal =
      (w.asIdeal.comap e.symm.toRingHom).comap
        (algebraMap (𝓞 K) (𝓞 L))
    rw [Ideal.comap_comap]
    have he : e.symm.toRingHom.comp (algebraMap (𝓞 K) (𝓞 L)) =
        algebraMap (𝓞 K) (𝓞 L) := by
      apply RingHom.ext
      intro x
      exact e.symm.commutes x
    rw [he]
    exact hw.over
  exact (arithmeticFrobeniusAt_eq_of_primesAbove v w
    ((HeightOneSpectrum.equivOfRingEquiv e.toRingEquiv) w)
    hw hwσ hunram).symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusIsArithmetic
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Arithmetic Frobenius satisfies the residue-field congruence

This statement exposes Mathlib's intrinsic arithmetic Frobenius, rather than
an element named through a particular implementation of the global Artin
map.  It is therefore the precise bridge to `IsArithFrobAt` that downstream
ramification arguments can use.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u v

open NumberField IsDedekindDomain

/-- The chosen arithmetic Frobenius at `w` satisfies Mathlib's defining
residue-field Frobenius congruence. -/
theorem arithmeticFrobeniusAt_isArithFrobAt
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]
    (w : HeightOneSpectrum (𝓞 L)) :
    IsArithFrobAt (𝓞 K) (arithmeticFrobeniusAt (K := K) w) w.asIdeal := by
  exact IsArithFrobAt.arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusRestrictTower
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Arithmetic Frobenius in a finite abelian tower

At a prime unramified in the top field, restriction of arithmetic Frobenius
to an intermediate field is arithmetic Frobenius at the prime below it.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

open NumberField IsDedekindDomain IdeleGroup
open GlobalClassFieldTheory.GlobalClassFields

private theorem arithmeticFinitePlacePrimeArtin_restrict_tower_of_globalArtin
    (K E L : Type) [Field K] [Field E] [Field L]
    [NumberField K] [NumberField E] [NumberField L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) :
    AlgEquiv.restrictNormalHom E
        (arithmeticFinitePlacePrimeArtin (K := K) (L := L) v) =
      arithmeticFinitePlacePrimeArtin (K := K) (L := E) v := by
  rw [arithmeticFinitePlacePrimeArtin_eq_inv (K := K) (L := L) v,
    arithmeticFinitePlacePrimeArtin_eq_inv (K := K) (L := E) v, map_inv]
  simpa only [finitePlacePrimeArtin, MonoidHom.comp_apply] using
    congrArg Inv.inv
      (DFunLike.congr_fun
        (GlobalClassFieldTheory.Reciprocity.globalArtinMonoidHom_restrict_tower
          (K := K) (L := L) (E := E))
        (IdeleGroup.finitePrimeIdele v))

/-- In a finite abelian tower `K ⊆ E ⊆ L`, arithmetic Frobenius at an
unramified prime of `L` restricts to arithmetic Frobenius at the specified
prime of `E` below it. -/
theorem arithmeticFrobeniusAt_restrict_tower
    {K E L : Type}
    [Field K] [NumberField K]
    [Field E] [NumberField E]
    [Field L] [NumberField L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K))
    (wE : HeightOneSpectrum (𝓞 E))
    (wL : HeightOneSpectrum (𝓞 L))
    (hwE : wE.asIdeal.LiesOver v.asIdeal)
    (hwL : wL.asIdeal.LiesOver wE.asIdeal)
    (hunram : Algebra.IsUnramifiedAt (𝓞 K) wL.asIdeal) :
    AlgEquiv.restrictNormalHom E (arithmeticFrobeniusAt (K := K) wL) =
      arithmeticFrobeniusAt (K := K) wE := by
  have : wL.asIdeal.LiesOver wE.asIdeal := hwL
  have hwLv : wL.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans wL.asIdeal wE.asIdeal v.asIdeal
  have hunramE : Algebra.IsUnramifiedAt (𝓞 K) wE.asIdeal :=
    Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) wE.asIdeal wL.asIdeal
  calc
    AlgEquiv.restrictNormalHom E (arithmeticFrobeniusAt (K := K) wL) =
        AlgEquiv.restrictNormalHom E
          (arithmeticFinitePlacePrimeArtin (K := K) (L := L) v) := by
            rw [GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
              v wL hwLv hunram]
    _ = arithmeticFinitePlacePrimeArtin (K := K) (L := E) v :=
      arithmeticFinitePlacePrimeArtin_restrict_tower_of_globalArtin K E L v
    _ = arithmeticFrobeniusAt (K := K) wE :=
      GlobalClassFieldComparison.arithmeticPrimeArtin_eq_arithmeticFrobeniusAt
        v wE hwE hunramE

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.All
section































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




























set_option autoImplicit false

/-!
# Frobenius and Hilbert class fields

This `All` module collects the Mathlib-native arithmetic Frobenius statements
and the intrinsic existence, Artin isomorphism, degree, splitting, and
principalization results for small and big Hilbert class fields.
-/

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.RealLowerRamificationGroupNat
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-! # Real lower groups at natural indices -/

namespace ClassFieldTheory

universe u v

/-- The real lower group at a natural index is the original lower group. -/
theorem realLowerRamificationGroup_nat
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (n : ℕ) :
    realLowerRamificationGroup K A (n : ℝ) = lowerRamificationGroup K A n := by
  have hpow : (Int.ceil ((n : ℝ) + 1)).toNat = n + 1 :=
    RamificationTheory.HilbertRamification.Higher.realRamificationExponent_nat n
  apply Subgroup.ext
  intro σ
  change (∀ x : A,
      σ • x - x ∈ (IsLocalRing.maximalIdeal A) ^ (Int.ceil ((n : ℝ) + 1)).toNat) ↔
    (∀ x : A, σ • x - x ∈ (IsLocalRing.maximalIdeal A) ^ (n + 1))
  rw [hpow]

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.RealLowerRamificationGroupNormal
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Normality of real lower ramification groups

Conjugation preserves powers of the maximal ideal, so the real lower groups
are normal in the decomposition group.
-/

namespace ClassFieldTheory

universe u v

/-- Each real lower ramification group is normal in its decomposition group. -/
theorem realLowerRamificationGroup_normal
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (s : ℝ) :
    (realLowerRamificationGroup K A s).Normal where
  conj_mem := by
    intro σ hσ γ
    change ∀ x : A,
      (γ * σ * γ⁻¹) • x - x ∈
        (IsLocalRing.maximalIdeal A) ^ (Int.ceil (s + 1)).toNat
    intro x
    let e : A ≃+* A :=
      MulSemiringAction.toRingAut (A.decompositionSubgroup K) A γ
    have hmap :
        e (σ • (γ⁻¹ • x) - (γ⁻¹ • x)) ∈
          ((IsLocalRing.maximalIdeal A) ^ (Int.ceil (s + 1)).toNat).map e :=
      Ideal.mem_map_of_mem e (hσ (γ⁻¹ • x))
    have hstable :
        γ • (σ • (γ⁻¹ • x) - (γ⁻¹ • x)) ∈
          (IsLocalRing.maximalIdeal A) ^ (Int.ceil (s + 1)).toNat := by
      change γ • (σ • (γ⁻¹ • x) - (γ⁻¹ • x)) ∈
        ((IsLocalRing.maximalIdeal A) ^ (Int.ceil (s + 1)).toNat).map e at hmap
      rwa [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal] at hmap
    simpa only [smul_sub, mul_smul, smul_inv_smul] using hstable

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.RealAndUpperRamificationGroupNormal
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Normality of real lower and upper ramification groups

Upper groups are real lower groups evaluated at inverse Herbrand indices,
so their normality follows from normality of the real lower groups.
-/

namespace ClassFieldTheory

universe u v

/-- Each canonical real upper ramification group is normal in its
decomposition group. -/
theorem upperRamificationGroup_normal
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (t : ℝ) :
    (upperRamificationGroup K L t).Normal :=
  realLowerRamificationGroup_normal K
    (ValuativeRel.valuation L).valuationSubring
    (inverseHerbrandFunction K L t)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.UpperRamificationGroupCanonical
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Upper groups at Herbrand indices

The public inverse Herbrand identity identifies the upper group at `φ(s)`
with the public real lower group at `s`.
-/

namespace ClassFieldTheory

/-- The upper group at the Herbrand image of a real lower index is exactly
the corresponding real lower group of the canonical valuation ring. -/
theorem upperRamificationGroup_herbrandFunction
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (s : ℝ) :
    upperRamificationGroup K L
      (herbrandFunction K (ValuativeRel.valuation L).valuationSubring s) =
    realLowerRamificationGroup K
      (ValuativeRel.valuation L).valuationSubring s := by
  unfold upperRamificationGroup
  rw [inverseHerbrandFunction_herbrandFunction K L s]

end ClassFieldTheory

end
