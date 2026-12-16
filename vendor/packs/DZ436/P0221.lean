-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import DZ436.P0184
public import DZ436.P0217
public import ClassFieldTheory.AlgebraicNumberTheory.Ramification.FiniteRamifiedPrimes
public import DZ436.P0131
public import DZ436.P0216
public import DZ436.P0193
public import DZ436.P0214
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.Basic.Countable.Small
public import Mathlib.Data.Rat.Encodable
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import DZ436.P0203
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.IdeleClassConnectedQuotient
public import DZ436.P0220
public import DZ436.P0204
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import DZ436.P0191
public import DZ436.P0199
public import DZ436.P0208
public import DZ436.P0213
public import Mathlib.Algebra.BigOperators.Finprod
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.IsMaximalAbelianGlobalArtin
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Ramification.DegreeProduct
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# A finite-group degree product

Once the chosen inertia groups generate the full abelian Galois group and
their orders satisfy the local prime-power bounds, the global degree is at
most the totient of the conductor candidate.  This file isolates that finite
group calculation from the arithmetic construction of the chosen primes.
-/

noncomputable section

namespace AlgebraicNumberTheory.Ramification

open RamificationTheory
open scoped BigOperators IsMulCommutative

/-- Euler's totient is multiplicative on a finite product of powers of
distinct primes. -/
theorem totient_prod_primePowers
    (S : Finset Nat.Primes) (e : Nat.Primes → ℕ) :
    Nat.totient (∏ p ∈ S, p.1 ^ e p) =
      ∏ p ∈ S, Nat.totient (p.1 ^ e p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hcoprime : Nat.Coprime (p.1 ^ e p) (∏ q ∈ S, q.1 ^ e q) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.pow_right
        exact (Nat.coprime_primes p.2 q.2).2
          (Subtype.coe_ne_coe.mpr fun hpq => hp (hpq.symm ▸ hq))
      rw [Finset.prod_insert hp, Finset.prod_insert hp,
        Nat.totient_mul hcoprime, ih]

/-- The finite-group degree bound obtained from the inertia subgroups. -/
theorem finrank_le_totient_prod_primePowers_of_inertia_bounds
    (M : Type) [Field M] [Algebra ℚ M]
    [FiniteDimensional ℚ M] [IsAbelianGalois ℚ M]
    (S : Finset Nat.Primes) (e : Nat.Primes → ℕ)
    (I : Nat.Primes → Subgroup (M ≃ₐ[ℚ] M))
    (hgenerate : S.sup I = ⊤)
    (hcard : ∀ p ∈ S, Nat.card (I p) ≤ Nat.totient (p.1 ^ e p)) :
    Module.finrank ℚ M ≤
      Nat.totient (∏ p ∈ S, p.1 ^ e p) := by
  let : Finite (M ≃ₐ[ℚ] M) := inferInstance
  calc
    Module.finrank ℚ M = Nat.card (M ≃ₐ[ℚ] M) :=
      (IsGalois.card_aut_eq_finrank ℚ M).symm
    _ = Nat.card (S.sup I : Subgroup (M ≃ₐ[ℚ] M)) := by
      rw [hgenerate]
      simp
    _ ≤ ∏ p ∈ S, Nat.card (I p) :=
      natCard_finsetSup_le_prod_natCard
        (G := M ≃ₐ[ℚ] M) (ι := Nat.Primes) S I
    _ ≤ ∏ p ∈ S, Nat.totient (p.1 ^ e p) := by
      exact Finset.prod_le_prod (fun p hp => hcard p hp)
    _ = Nat.totient (∏ p ∈ S, p.1 ^ e p) :=
      (totient_prod_primePowers S e).symm

end AlgebraicNumberTheory.Ramification

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Ramification.DegreeFromChosenPrimes
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Global degree bound from chosen finite-prime inertia groups

This combines three generic steps in the global degree estimate: coverage by one
prime over each member of `S`, generation of the full Galois group by all
finite-prime inertia, and the finite abelian product bound.
-/

noncomputable section

namespace AlgebraicNumberTheory.Ramification

open NumberField
open HilbertRamification.Dedekind
open scoped NumberField IsMulCommutative

/-- The generic global degree estimate used by the concrete inertia-field
compositum. -/
theorem finrank_le_totient_prod_primePowers_of_chosen_primes
    (M : Type) [Field M] [NumberField M] [IsAbelianGalois ℚ M]
    (S : Finset Nat.Primes) (e : Nat.Primes → ℕ)
    (chosen : ∀ p : Nat.Primes,
      Ideal.primesOver (rationalPrimeIdeal p) (𝓞 M))
    (hunramifiedOutside :
      ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.IsMaximal],
        (¬ ∃ p ∈ S, rationalPrimeIdeal p = Q.under ℤ) →
          Algebra.IsUnramifiedAt ℤ Q)
    (hcard : ∀ p ∈ S,
      Nat.card
          (inertiaGroup (chosen p).1 (M ≃ₐ[ℚ] M)) ≤
        Nat.totient (p.1 ^ e p)) :
    Module.finrank ℚ M ≤
      Nat.totient (∏ p ∈ S, p.1 ^ e p) := by
  let I : Nat.Primes → Subgroup (M ≃ₐ[ℚ] M) :=
    fun p ↦ inertiaGroup (chosen p).1 (M ≃ₐ[ℚ] M)
  have hcoverage :
      ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.IsMaximal],
        inertiaGroup Q (M ≃ₐ[ℚ] M) ≤ S.sup I :=
    inertiaGroup_le_finsetSup_chosen_of_unramified_outside
      S chosen hunramifiedOutside
  have hgenerate : S.sup I = ⊤ :=
    subgroup_eq_top_of_forall_inertiaGroup_le (S.sup I) hcoverage
  exact finrank_le_totient_prod_primePowers_of_inertia_bounds
    M S e I hgenerate hcard

end AlgebraicNumberTheory.Ramification

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Ramification.All
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Ramification of number fields

Public aggregate for finite ramification support, rational prime ideals,
everywhere-unramified rational extensions, and global degree bounds.
-/

end

-- Begin source: ClassFieldTheory.KroneckerWeber.Final
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Global Kronecker--Weber

The synchronized prime above each member of the finite ramification support
has inertia cardinality at most the corresponding prime-power totient.
Outside that support the auxiliary compositum is unramified.  The finite
inertia groups therefore generate its full abelian Galois group, and their
product bounds its degree by the degree of the conductor cyclotomic field.
-/

noncomputable section

namespace KroneckerWeber

open NumberField
open AlgebraicNumberTheory
open AlgebraicNumberTheory.Ramification
open HilbertRamification.Dedekind
open scoped NumberField

variable (L : Type) [Field L]
variable [hNF : NumberField L] [hLab : IsAbelianGalois ℚ L]

/-- The global degree estimate which completes the arithmetic part of the
Kronecker–Weber argument. -/
theorem kroneckerWeberCompositum_finrank_le_totient :
    Module.finrank ℚ (kroneckerWeberCompositumField L) ≤
      Nat.totient (kroneckerWeberConductorCandidate (L := L)) := by
  classical
  let M := kroneckerWeberCompositumField L
  let C := CyclotomicField (kroneckerWeberConductorCandidate (L := L)) ℚ
  let S := kroneckerWeberRamifiedPrimes (L := L)
  let e : Nat.Primes → ℕ :=
    kroneckerWeberLocalRamificationExponent (L := L)
  let A : IntermediateField ℚ M :=
    kroneckerWeberCompositumLeftField (L := L)
  let B : IntermediateField ℚ M :=
    (kroneckerWeberCompositumEmbeddingRight (L := L)).fieldRange
  let eLA : L ≃ₐ[ℚ] A :=
    kroneckerWeberCompositumLeftEquiv (L := L)
  let eCB : C ≃ₐ[ℚ] B :=
    AlgEquiv.ofInjectiveField
      (kroneckerWeberCompositumEmbeddingRight (L := L))
  let _ : IsAbelianGalois ℚ A :=
    IsAbelianGalois.of_algHom eLA.symm.toAlgHom
  let _ : IsAbelianGalois ℚ B :=
    IsAbelianGalois.of_algHom eCB.symm.toAlgHom
  have hsup : A ⊔ B = ⊤ := by
    change
      (finiteAbelianCompositumEmbeddingLeft ℚ L
          (CyclotomicField
            (kroneckerWeberConductorCandidate (L := L)) ℚ)).fieldRange ⊔
        (finiteAbelianCompositumEmbeddingRight ℚ L
          (CyclotomicField
            (kroneckerWeberConductorCandidate (L := L)) ℚ)).fieldRange = ⊤
    exact finiteAbelianCompositum_embeddingRanges_sup_eq_top
      ℚ L
        (CyclotomicField
          (kroneckerWeberConductorCandidate (L := L)) ℚ)

  let chosen : ∀ p : Nat.Primes,
      Ideal.primesOver (rationalPrimeIdeal p) (𝓞 M) := fun p ↦
    if hp : p ∈ S then
      letI : Fact p.1.Prime := ⟨p.2⟩
      let wM :=
        kroneckerWeberGlobalCompositumCyclotomicPadicExtension
          (L := L) p hp
      have hpPrime : (⟨p.1, Fact.out⟩ : Nat.Primes) = p :=
        Subtype.ext rfl
      ⟨globalPadicPrimeIdeal p.1 M wM,
        globalPadicPrimeIdeal_isPrime p.1 M wM,
        by simpa only [hpPrime] using globalPadicPrimeIdeal_liesOver p.1 M wM⟩
    else
      kroneckerWeberCompositumPrimeAbove (L := L) p

  have hunramifiedOutside :
      ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.IsMaximal],
        (¬ ∃ p ∈ S, rationalPrimeIdeal p = Q.under ℤ) →
          Algebra.IsUnramifiedAt ℤ Q := by
    intro Q _ _ hQ
    exact kroneckerWeberCompositum_isUnramifiedAt_of_not_mem
      (L := L) A B eLA eCB hsup Q hQ

  have hcard : ∀ p ∈ S,
      Nat.card
          (inertiaGroup (chosen p).1 (M ≃ₐ[ℚ] M)) ≤
        Nat.totient (p.1 ^ e p) := by
    intro p hp
    let _ : Fact p.1.Prime := ⟨p.2⟩
    let wM :=
      kroneckerWeberGlobalCompositumCyclotomicPadicExtension
        (L := L) p hp
    have hchosen :
        (chosen p).1 = globalPadicPrimeIdeal p.1 M wM := by
      simp only [chosen, dite_eq_left hp]
      congr 1
    rw [hchosen]
    have hbridge :=
      globalPadicPrimeIdeal_inertia_natCard_le_valuationInertia p.1 M wM
    have hlocal :=
      kroneckerWeberGlobalCompositumValuationInertiaCard_le
        (L := L) p hp
    rw [kroneckerWeberGlobalCompositumValuationInertiaCard] at hlocal
    exact hbridge.trans hlocal

  have hdegree :=
    finrank_le_totient_prod_primePowers_of_chosen_primes
      M S e chosen hunramifiedOutside hcard
  simpa [M, S, e, kroneckerWeberConductorCandidate] using hdegree

/-- The actual embedding into the cyclotomic field whose order is the
conductor candidate assembled from the finitely many ramified primes. -/
noncomputable def kroneckerWeberCyclotomicEmbedding :
    L →ₐ[ℚ]
      CyclotomicField (kroneckerWeberConductorCandidate (L := L)) ℚ :=
  kroneckerWeberEmbeddingOfCompositumFinrankLe
    (L := L) (kroneckerWeberCompositum_finrank_le_totient (L := L))

end KroneckerWeber

end

end

-- Begin source: ClassFieldTheory.KroneckerWeber.Core
section



















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
















set_option autoImplicit false

/-!
# Kronecker--Weber

The reader-facing entry point for the local and global Kronecker--Weber
theorems.  Importing this module exposes both supported endpoints.
-/

/-!
# The global Kronecker--Weber theorem

Every finite abelian extension of `ℚ` is contained in a cyclotomic field.
The arithmetic construction and global degree estimate are kept in the
semantic support modules under `KroneckerWeber.Global`; this root exposes the
canonical theorem statement.
-/

noncomputable section

namespace KroneckerWeber

/-- **Global Kronecker--Weber.**

Every finite abelian extension of `ℚ` embeds in `ℚ(ζₙ)` for some positive
integer `n`.  Here `CyclotomicField n ℚ` is the concrete model of
`ℚ(ζₙ)`. -/
theorem exists_cyclotomicEmbedding
    (L : Type) [Field L] [NumberField L] [IsAbelianGalois ℚ L] :
    ∃ n : ℕ, 0 < n ∧
      Nonempty (L →ₐ[ℚ] CyclotomicField n ℚ) :=
  ⟨kroneckerWeberConductorCandidate (L := L),
    kroneckerWeberConductorCandidate_pos (L := L),
    ⟨kroneckerWeberCyclotomicEmbedding (L := L)⟩⟩

end KroneckerWeber

end

end

-- Begin source: ClassFieldTheory.KroneckerWeber.All
section




















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

















set_option autoImplicit false

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.SmallModel
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Small models of number fields

A number field has finite dimension over the countable field `ℚ`, so its
underlying type has a representative in the lowest universe.  The ring
equivalence to that representative preserves the number-field structure.
-/

namespace ClassFieldTheory

universe u

/-- Every number field can be represented by a type in universe zero. -/
theorem numberField_small (F : Type u) [Field F] [NumberField F] :
    Small.{0} F := by
  let : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  infer_instance

/-- The shrunk model of a number field remains a number field. -/
theorem numberField_shrink (F : Type u) [Field F] [NumberField F] :
    letI : Small.{0} F := numberField_small F
    NumberField (Shrink.{0} F) := by
  let : Small.{0} F := numberField_small F
  exact NumberField.of_ringEquiv F (Shrink.{0} F) (Shrink.ringEquiv F).symm

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.KroneckerWeber
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Kronecker--Weber theorem

Let `L` be a number field that is finite abelian over `ℚ`.  Kronecker--Weber
asserts that `L` is contained in a cyclotomic extension: there is a positive
integer `n` and a `ℚ`-algebra embedding of `L` into `ℚ(ζₙ)`.  The positivity
condition excludes the degenerate order-zero cyclotomic construction.
-/

namespace ClassFieldTheory

universe u

/-- **Kronecker--Weber.** Every finite abelian extension of `ℚ` embeds in a
cyclotomic field of positive order. -/
theorem kroneckerWeber
    (L : Type u) [Field L] [NumberField L] [IsAbelianGalois ℚ L] :
    ∃ n : ℕ, 0 < n ∧
      Nonempty (L →ₐ[ℚ] CyclotomicField n ℚ) := by
  let : Small.{0} L := numberField_small L
  let S := Shrink.{0} L
  let : NumberField S := numberField_shrink L
  let e : S ≃ₐ[ℚ] L := (Shrink.ringEquiv L).toRatAlgEquiv
  let : IsAbelianGalois ℚ S := by
    apply isAbelianGalois_of_equiv_equiv
      (f := RingEquiv.refl ℚ) (g := e.symm.toRingEquiv)
    apply RingHom.ext
    intro x
    change algebraMap ℚ S x = e.symm (algebraMap ℚ L x)
    exact (e.symm.commutes x).symm
  obtain ⟨n, hn, ⟨i⟩⟩ :=
    KroneckerWeber.exists_cyclotomicEmbedding S
  exact ⟨n, hn, ⟨i.comp e.symm.toAlgHom⟩⟩

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.GlobalClassFieldTheory.TopologicalGlobalReciprocity
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

open scoped NumberField

/-!
# Topological global reciprocity

For a number field `K`, the idèle class group modulo its identity component
is topologically isomorphic to the maximal abelian quotient of the absolute
Galois group. The statement uses Mathlib's groups on both sides.
-/

namespace ClassFieldTheory

universe u

/-- The topological form of global class field theory. -/
theorem topologicalGlobalReciprocity
    (K : Type u) [Field K] [NumberField K] :
    Nonempty (IdeleClassConnectedQuotient K ≃ₜ*
      Field.absoluteGaloisGroupAbelianization K) := by
  let : Small.{0} K := numberField_small K
  let S := Shrink.{0} K
  let : NumberField S := numberField_shrink K
  let e : S ≃ₐ[ℚ] K := (Shrink.ringEquiv K).toRatAlgEquiv
  let cS : IdeleClassGroup S ≃ₜ*
      NumberField.IdeleClassGroup (𝓞 S) S :=
    IdeleGroup.ideleClassGroupContinuousMulEquivMathlib S
  let cK : IdeleClassGroup K ≃ₜ*
      NumberField.IdeleClassGroup (𝓞 K) K :=
    IdeleGroup.ideleClassGroupContinuousMulEquivMathlib K
  let c : NumberField.IdeleClassGroup (𝓞 S) S ≃ₜ*
      NumberField.IdeleClassGroup (𝓞 K) K :=
    cS.symm.trans ((ideleClassCongrContinuousMulEquiv e).trans cK)
  let q : IdeleClassConnectedQuotient S ≃ₜ*
      IdeleClassConnectedQuotient K :=
    connectedComponentQuotientCongr c
  let g : Field.absoluteGaloisGroupAbelianization S ≃ₜ*
      Field.absoluteGaloisGroupAbelianization K :=
    absoluteGaloisGroupAbelianizationEquivOfRingEquiv e.toRingEquiv
  let r : IdeleClassConnectedQuotient S ≃ₜ*
      Field.absoluteGaloisGroupAbelianization S :=
    GlobalClassFieldTheory.Reciprocity.mathlibIdeleClassConnectedQuotientEquivAbelianization S
  exact ⟨q.symm.trans (r.trans g)⟩

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.HilbertProductFormula
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Existence of a coherent global Hilbert-pairing family

For a number field containing the `n`-th roots of unity, local class field
theory supplies a Hilbert pairing on every finite completion.  These
pairings can be chosen coherently: their values on two nonzero elements of
the number field have finite multiplicative support, and together with the
explicit infinite-place factors they satisfy the Hilbert product formula.

The statement is existential on purpose.  Mathlib provides the completions,
power-class groups, and roots of unity, but it does not choose a local Artin
map or a Hilbert symbol.  Consequently this theorem asserts the existence of
one family satisfying all the stated local pairing laws, including the
Kummer norm-residue criterion, and the global formula.  It does not disguise
the remaining choice of a value normalization as a definition.
-/

open scoped BigOperators NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTheory

universe u

/-- **Hilbert product formula.**  There is a family of local Hilbert
pairings on the finite completions whose global evaluations have finite
support and whose product, including the canonical infinite-place factors,
is one. -/
theorem exists_globalHilbertPairingFamily_productFormula
    (F : Type u) [Field F] [NumberField F]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty) :
    ∃ B : GlobalHilbertPairingFamily F n,
      GlobalHilbertPairingFamily.IsLocallyHilbert F B ∧
      GlobalHilbertPairingFamily.HasFiniteSupport F B hmu ∧
      ∀ a b : Fˣ,
        (∏ v : InfinitePlace F,
            globalInfinitePlaceHilbertSymbol F n v a b) *
          ∏ᶠ v : HeightOneSpectrum (𝓞 F),
            GlobalHilbertPairingFamily.finiteFactor F B hmu v a b = 1 := by
  let : Small.{0} F := numberField_small F
  let S := Shrink.{0} F
  let : NumberField S := numberField_shrink F
  let e : S ≃ₐ[ℚ] F := (Shrink.ringEquiv F).toRatAlgEquiv
  have hmuS : (primitiveRoots (n : ℕ) S).Nonempty := by
    obtain ⟨ζ, hζ⟩ := hmu
    exact ⟨e.symm ζ,
      (mem_primitiveRoots n.pos).2
        (((mem_primitiveRoots n.pos).1 hζ).map_of_injective
          e.symm.injective)⟩
  let BS := finitePlaceAdicHilbertPairingFamily S n hmuS
  let B := globalHilbertPairingFamilyCongr e n hmuS BS
  obtain ⟨hLocal, hSupport, hFormula⟩ :=
    finitePlaceAdicHilbertPairingFamily_productFormula S n hmuS
  refine ⟨B, ?_, ?_, ?_⟩
  · exact globalHilbertPairingFamilyCongr_isLocallyHilbert
      e n hmuS BS hLocal
  · exact globalHilbertPairingFamilyCongr_hasFiniteSupport
      e n hmuS hmu BS hSupport
  · exact globalHilbertPairingFamilyCongr_productFormula
      e n hmuS hmu BS hFormula

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.GlobalHilbertPairingFiniteSupport
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite support of every local Hilbert-pairing family

The norm-residue criterion determines exactly where a local symbol equals
one, even though it does not determine the symbol's other values.  Hence the
finite support of one constructed family transfers to every family satisfying
the local Hilbert-pairing laws.  No product-formula assumption is made about
the family being studied.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u

/-- The local norm-residue law alone forces finite support of the finite-place
values on any fixed pair of nonzero global elements. -/
theorem globalHilbertPairing_hasFiniteSupport_of_isLocallyHilbert
    (F : Type u) [Field F] [NumberField F]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (B : GlobalHilbertPairingFamily F n)
    (hB : GlobalHilbertPairingFamily.IsLocallyHilbert F B) :
    GlobalHilbertPairingFamily.HasFiniteSupport F B hmu := by
  obtain ⟨C, hC, hCfinite, _⟩ :=
    exists_globalHilbertPairingFamily_productFormula F n hmu
  intro a b
  apply (hCfinite a b).of_eq_one_iff
  intro v
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let e : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) (v.adicCompletion F) :=
    rootsOfUnityEquivOfPrimitiveRoots
      (algebraMap F (v.adicCompletion F)).injective hmu
  let av : (v.adicCompletion F)ˣ :=
    Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a
  let bv : (v.adicCompletion F)ˣ :=
    Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b
  change e.symm ((C v).symbol av bv) = 1 ↔
    e.symm ((B v).symbol av bv) = 1
  simp only [MulEquiv.map_eq_one_iff]
  exact ((hC v).2.2.2 av bv).trans ((hB v).2.2.2 av bv).symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.GlobalClassFieldTheory.MaximalAbelianGlobalArtin
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The maximal abelian global Artin map

This map from Mathlib's idèle class group to Mathlib's abelianized absolute
Galois group is continuous, surjective, and has the identity component as
its kernel. It is induced by a topological reciprocity isomorphism. The
statement does not yet fix Frobenius normalization at finite levels, so it
does not assert uniqueness of the map.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u

/-- A continuous surjective global Artin map with the expected kernel exists. -/
theorem maximalAbelianGlobalArtin
    (K : Type u) [Field K] [NumberField K] :
    ∃ artin : NumberField.IdeleClassGroup (𝓞 K) K →ₜ*
        Field.absoluteGaloisGroupAbelianization K,
      IsMaximalAbelianGlobalArtin K artin := by
  obtain ⟨e⟩ := topologicalGlobalReciprocity K
  let H : Subgroup (NumberField.IdeleClassGroup (𝓞 K) K) :=
    Subgroup.connectedComponentOfOne _
  let q : NumberField.IdeleClassGroup (𝓞 K) K →ₜ*
      IdeleClassConnectedQuotient K :=
    { toMonoidHom := QuotientGroup.mk' H
      continuous_toFun := QuotientGroup.continuous_mk }
  let artin : NumberField.IdeleClassGroup (𝓞 K) K →ₜ*
      Field.absoluteGaloisGroupAbelianization K :=
    (ContinuousMonoidHom.toContinuousMonoidHom e).comp q
  refine ⟨artin, ?_, ?_⟩
  · intro g
    obtain ⟨y, rfl⟩ := e.surjective g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H y
    exact ⟨x, rfl⟩
  · change artin.toMonoidHom.ker = H
    change (e.toMonoidHom.comp (QuotientGroup.mk' H)).ker = H
    rw [MonoidHom.ker_comp_of_injective (QuotientGroup.mk' H) e.toMonoidHom
      e.injective]
    exact QuotientGroup.ker_mk' H

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.TameDifferentTrace
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# A trace witness bounds a primary factor of the different

For a coprime factorization of q times the integer ring, the Chinese
remainder idempotent (1, 0) has trace equal to the dimension of the first
factor. If that factor has norm q^m and q does not divide m, its trace is
nonzero modulo q. Mathlib's trace-dual criterion then shows that the first
factor cannot divide the different. The factor need not be prime.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace AlgebraicNumberTheory.Discriminant

/-- A primary factor whose residue dimension is prime to q cannot divide
an entire additional power into the different. -/
theorem not_dvd_differentIdeal_of_coprime_norm_exponent
    (L : Type*) [Field L] [NumberField L]
    (q m : ℕ) (hq : q.Prime)
    (R Q : Ideal (𝓞 L)) (hRQ : IsCoprime R Q)
    (hMul : R * Q = (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 L)))
    (hNorm : R.absNorm = q ^ m) (hm : ¬ q ∣ m) :
    ¬ R ∣ differentIdeal ℤ (𝓞 L) := by
  classical
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  let : Fact q.Prime := ⟨hq⟩
  let : Field (ℤ ⧸ p) := Ideal.Quotient.field p
  let : Algebra (ℤ ⧸ p) (𝓞 L ⧸ R) :=
    Ideal.Quotient.algebraQuotientOfLEComap (by
      rw [← Ideal.map_le_iff_le_comap, ← hMul]
      exact Ideal.mul_le_left)
  let : Algebra (ℤ ⧸ p) (𝓞 L ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (by
      rw [← Ideal.map_le_iff_le_comap, ← hMul]
      exact Ideal.mul_le_right)
  have : IsScalarTower ℤ (ℤ ⧸ p) (𝓞 L ⧸ R) := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ (ℤ ⧸ p) (𝓞 L ⧸ Q) := .of_algebraMap_eq' rfl
  have : Module.Finite (ℤ ⧸ p) (𝓞 L ⧸ R) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ p) (𝓞 L ⧸ R)
  have : Module.Finite (ℤ ⧸ p) (𝓞 L ⧸ Q) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ p) (𝓞 L ⧸ Q)
  have hpCard : Nat.card (ℤ ⧸ p) = q := Int.card_ideal_quot q
  have hRCard : Nat.card (𝓞 L ⧸ R) = q ^ m := by
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hNorm
  have hDim : Module.finrank (ℤ ⧸ p) (𝓞 L ⧸ R) = m := by
    apply Nat.pow_right_injective hq.two_le
    have hCard := Module.natCard_eq_pow_finrank (K := ℤ ⧸ p) (V := 𝓞 L ⧸ R)
    rw [hpCard, hRCard] at hCard
    exact hCard.symm
  have hCast : (m : ℤ ⧸ p) ≠ 0 := by
    intro h
    have hz : (m : ZMod q) = 0 := by
      simpa using congrArg (Int.quotientSpanNatEquivZMod q) h
    exact hm ((ZMod.natCast_eq_zero_iff m q).mp hz)
  let e : (𝓞 L ⧸ p.map (algebraMap ℤ (𝓞 L))) ≃ₐ[ℤ ⧸ p]
      ((𝓞 L ⧸ R) × (𝓞 L ⧸ Q)) :=
    { __ := (Ideal.quotEquivOfEq hMul.symm).trans
        (Ideal.quotientMulEquivQuotientProd R Q hRQ)
      commutes' := Quotient.ind fun _ ↦ rfl }
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e.symm (1, 0))
  refine not_dvd_differentIdeal_of_intTrace_not_mem ℤ R Q hMul x ?_ ?_
  · have h := congr((e $hx).2)
    simp at h
    change Ideal.Quotient.mk Q x = 0 at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  · rw [← Ideal.Quotient.eq_zero_iff_mem,
      ← Algebra.trace_quotient_eq_of_isDedekindDomain, hx,
      Algebra.trace_eq_of_algEquiv, Algebra.trace_prod_apply]
    have ht : Algebra.trace (ℤ ⧸ p) (𝓞 L ⧸ R) 1 = (m : ℤ ⧸ p) := by
      simpa only [map_one, nsmul_one, hDim] using
        (Algebra.trace_algebraMap (R := ℤ ⧸ p) (S := 𝓞 L ⧸ R) (1 : ℤ ⧸ p))
    change Algebra.trace (ℤ ⧸ p) (𝓞 L ⧸ R) 1 +
      Algebra.trace (ℤ ⧸ p) (𝓞 L ⧸ Q) 0 ≠ 0
    rw [ht, map_zero, add_zero]
    exact hCast

end AlgebraicNumberTheory.Discriminant

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.GaloisDifferentBound
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# The different at a prime not dividing a Galois degree

The local factor P^e of q times the integer ring has absolute norm
q^(e*f). The Galois fundamental identity makes e*f a divisor of the
extension degree, so it is prime to q. The literal CRT trace witness then
proves that P^e does not divide the different. No completion comparison or
an assumed different-exponent formula is used.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace AlgebraicNumberTheory.Discriminant

/-- A full ramification power cannot divide the different at a rational
prime that does not divide the finite Galois degree. -/
theorem ramification_power_not_dvd_differentIdeal_of_not_dvd_degree
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (q : ℕ) (hq : q.Prime) (P : Ideal (𝓞 L)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(q : ℤ)})]
    (hDegree : ¬ q ∣ Module.finrank ℚ L) :
    ¬ P ^ P.ramificationIdx ℤ ∣ differentIdeal ℤ (𝓞 L) := by
  classical
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  have : Fact q.Prime := ⟨hq⟩
  have hp0 : p ≠ ⊥ := by
    exact mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hq.ne_zero)
  have hpMap0 : p.map (algebraMap ℤ (𝓞 L)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot hp0
  obtain ⟨Q, hPQ, hFactor⟩ := Ideal.eq_prime_pow_mul_coprime hpMap0 P
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P hpMap0]
    at hFactor
  have hNorm : (P ^ P.ramificationIdx ℤ).absNorm =
      q ^ (P.ramificationIdx ℤ * P.inertiaDeg ℤ) := by
    rw [map_pow, ← Ideal.pow_inertiaDeg q P, ← pow_mul, Nat.mul_comm]
  have hFundamental :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 L) Gal(L/ℚ)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(L/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg p P Gal(L/ℚ),
    IsGalois.card_aut_eq_finrank] at hFundamental
  have hEF : P.ramificationIdx ℤ * P.inertiaDeg ℤ ∣ Module.finrank ℚ L := by
    refine ⟨(Ideal.primesOver p (𝓞 L)).ncard, ?_⟩
    simpa only [Nat.mul_comm] using hFundamental.symm
  exact not_dvd_differentIdeal_of_coprime_norm_exponent L q
    (P.ramificationIdx ℤ * P.inertiaDeg ℤ) hq
    (P ^ P.ramificationIdx ℤ) Q
    (IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.mpr hPQ))
    hFactor.symm hNorm (fun h ↦ hDegree (h.trans hEF))

end AlgebraicNumberTheory.Discriminant

end

end
