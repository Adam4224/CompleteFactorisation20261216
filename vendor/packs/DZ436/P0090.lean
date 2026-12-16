-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import DZ436.P0021
public import Mathlib.NumberTheory.RamificationInertia.Unramified

@[expose] public section

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.Basic
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Hilbert ramification theory: Dedekind-domain layer

This file manages the Dedekind-domain part of Hilbert ramification theory in
prime-decomposition theory.

The implementation uses mathlib's ramification/inertia theorems where those
are already the source proof, but the decomposition/inertia/residue-action
interface is proved here: membership criteria, residue-action formula,
normality of inertia in the decomposition group, exactness, and quotient form.
-/

noncomputable section

namespace HilbertRamification
namespace Dedekind

open scoped Pointwise
open Algebra Module

attribute [local instance] Ideal.Quotient.field

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The decomposition and inertia definition:
the decomposition group of a prime ideal. -/
abbrev decompositionGroup
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    Subgroup G :=
  MulAction.stabilizer G P

/-- Membership in the decomposition group is exactly stabilization of the prime
ideal. -/
@[simp]
theorem mem_decompositionGroup_iff
    {P : Ideal B} {G : Type*} [Group G] [MulSemiringAction G B] {σ : G} :
    σ ∈ decompositionGroup P G ↔ σ • P = P :=
  Iff.rfl

/-- The inertia-field definition:
the inertia group of a prime ideal. -/
abbrev inertiaGroup
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    Subgroup G :=
  P.toAddSubgroup.inertia G

/-- Membership in the inertia group is trivial action on the residue ring. -/
@[simp]
theorem mem_inertiaGroup_iff
    {P : Ideal B} {G : Type*} [Group G] [MulSemiringAction G B] {σ : G} :
    σ ∈ inertiaGroup P G ↔ ∀ x : B, σ • x - x ∈ P :=
  Iff.rfl

/-- prime-decomposition theory:
the residue-field action of the decomposition group. -/
abbrev residueStabilizerHom
    (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    decompositionGroup P G →* (B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P :=
  Ideal.Quotient.stabilizerHom P p G

/-- prime-decomposition theory:
the residue action is concretely `a mod P ↦ σ a mod P`. -/
@[simp] theorem residueStabilizerHom_apply
    (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    (σ : decompositionGroup P G) (b : B) :
    residueStabilizerHom p P G σ b = ↑(σ • b) :=
  Ideal.Quotient.stabilizerHom_apply P p G σ b

/-- Inertia is normal inside the decomposition group.  The proof is the
intrinsic conjugation argument: if `σ` is trivial mod `P`, then
`τ σ τ⁻¹` is also trivial mod `P` because `τ` stabilizes `P`. -/
instance inertiaSubgroupOfDecomposition_normal
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    ((inertiaGroup P G).subgroupOf (decompositionGroup P G)).Normal := by
  refine ⟨?_⟩
  intro σ hσ τ
  rw [Subgroup.mem_subgroupOf] at hσ ⊢
  rw [mem_inertiaGroup_iff] at hσ ⊢
  intro x
  let y : B := (σ : G) • ((τ : G)⁻¹ • x) - ((τ : G)⁻¹ • x)
  have hy : y ∈ P := hσ ((τ : G)⁻¹ • x)
  have hτy : (τ : G) • y ∈ (τ : G) • P :=
    Ideal.smul_mem_pointwise_smul (τ : G) y P hy
  rw [τ.property] at hτy
  simpa [y, smul_sub, mul_smul, inv_smul_smul] using hτy

/-- The valuation-conjugacy theorem:
the Galois group acts transitively on primes over a fixed prime. -/
theorem exists_smul_eq_of_isGaloisGroup
    (p : Ideal A) (P Q : Ideal B)
    [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    ∃ σ : G, σ • P = Q := by
  exact Ideal.exists_smul_eq_of_isGaloisGroup p P Q G

/-- prime-decomposition theory: in the Galois case the ramification index is
independent of the prime above `p`. -/
theorem dedekindRamification_ramificationIdx_eq
    (p : Ideal A) (P Q : Ideal B)
    [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    P.ramificationIdx A = Q.ramificationIdx A := by
  exact Ideal.ramificationIdx_eq_of_isGaloisGroup p P Q G

/-- prime-decomposition theory: in the Galois case the inertia degree is
independent of the prime above `p`. -/
theorem dedekindRamification_inertiaDeg_eq
    (p : Ideal A) [p.IsMaximal] (P Q : Ideal B)
    [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    P.inertiaDeg A = Q.inertiaDeg A := by
  exact Ideal.inertiaDeg_eq_of_isGaloisGroup p P Q G


/-- Decomposition and inertia groups satisfy:
the primes above `p` are identified with the cosets `G/G_P`. -/
noncomputable def dedekindDecomposition_primesOverEquivQuotientDecompositionGroup
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    p.primesOver B ≃ G ⧸ decompositionGroup P G :=
  (Set.equivOfEq
      (IsInvariant.orbit_eq_primesOver A B G p P).symm).trans
    (MulAction.orbitEquivQuotientStabilizer G P)

/-- Decomposition and inertia groups satisfy:
the number of primes above `p` is the index `(G : G_P)`. -/
theorem dedekindDecomposition_ncard_primesOver_eq_decomposition_index
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    (p.primesOver B).ncard = (decompositionGroup P G).index := by
  rw [← IsInvariant.orbit_eq_primesOver A B G p P]
  exact (MulAction.index_stabilizer G P).symm

/-- Decomposition and inertia groups satisfy:
the group-action form of nonsplitting, `G_P = G` iff there is one prime above
`p`. -/
theorem dedekindDecomposition_decompositionGroup_eq_top_iff_primesOver_ncard_eq_one
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    decompositionGroup P G = ⊤ ↔ (p.primesOver B).ncard = 1 := by
  rw [dedekindDecomposition_ncard_primesOver_eq_decomposition_index (A := A) (B := B) p P G]
  exact Iff.symm Subgroup.index_eq_one

/-- Decomposition and inertia groups satisfy:
the group-action form of total splitting, `G_P = 1` iff the number of primes
above `p` is `#G`. -/
theorem dedekindDecomposition_decompositionGroup_eq_bot_iff_primesOver_ncard_eq_card
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    {G : Type*} [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    decompositionGroup P G = ⊥ ↔ (p.primesOver B).ncard = Nat.card G := by
  constructor
  · intro hG
    rw [dedekindDecomposition_ncard_primesOver_eq_decomposition_index
      (A := A) (B := B) p P G, hG, Subgroup.index_bot]
  · intro hp
    have hindex : (decompositionGroup P G).index = Nat.card G := by
      rw [← dedekindDecomposition_ncard_primesOver_eq_decomposition_index
        (A := A) (B := B) p P G, hp]
    apply Subgroup.eq_bot_of_card_eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G))
      (by simpa [hindex] using (decompositionGroup P G).index_mul_card)



/-- prime-decomposition theory:
the kernel of the residue action is the inertia group. -/
theorem dedekindRamification_residueAction_ker
    (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    MonoidHom.ker (residueStabilizerHom p P G) =
      (inertiaGroup P G).subgroupOf (decompositionGroup P G) := by
  exact Ideal.Quotient.ker_stabilizerHom P p G

/-- prime-decomposition theory:
`I_P -> G_P -> Aut(kappa(P)/kappa(p))` is exact at `G_P`. -/
theorem dedekindRamification_residueAction_mulExact
    (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    Function.MulExact
      ((inertiaGroup P G).subgroupOf (decompositionGroup P G)).subtype
      (residueStabilizerHom p P G) := by
  rw [MonoidHom.mulExact_iff, dedekindRamification_residueAction_ker]
  exact (Subgroup.range_subtype _).symm

/-- prime-decomposition theory:
for a finite invariant Galois action, the residue action is surjective. -/
theorem dedekindRamification_residueAction_surjective
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] :
    Function.Surjective (residueStabilizerHom p P G) := by
  exact Ideal.Quotient.stabilizerHom_surjective G p P

/-- prime-decomposition theory:
the residue class field extension is normal. -/
theorem dedekindRamification_residueExtension_normal
    (p : Ideal A) [p.IsMaximal] (P : Ideal B)
    [P.IsMaximal] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [Algebra.IsInvariant A B G] :
    Normal (A ⧸ p) (B ⧸ P) := by
  exact Ideal.Quotient.normal (A := A) G p P

/-- prime-decomposition theory:
if the residue class field extension is separable, then it is Galois. -/
theorem dedekindRamification_residueExtension_isGalois
    (p : Ideal A) [p.IsMaximal] (P : Ideal B)
    [P.IsMaximal] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [Algebra.IsInvariant A B G] [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)] :
    IsGalois (A ⧸ p) (B ⧸ P) := by
  exact isGalois_iff.mpr
    ⟨inferInstance, dedekindRamification_residueExtension_normal (A := A) (B := B) p P G⟩

/-- The conjugation and base-change law:
the residue extension is normal and the decomposition group maps onto its
residue Galois group. -/
theorem dedekindResidue_residueExtension_normal_and_residueAction_surjective
    (p : Ideal A) [p.IsMaximal] (P : Ideal B)
    [P.IsMaximal] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] :
    Normal (A ⧸ p) (B ⧸ P) ∧
      Function.Surjective (residueStabilizerHom p P G) := by
  exact
    ⟨dedekindRamification_residueExtension_normal (A := A) (B := B) p P G,
      dedekindRamification_residueAction_surjective (A := A) (B := B) p P G⟩

/-- The localization and decomposition comparison gives:
`1 -> I_P -> G_P -> Gal(kappa(P)/kappa(p)) -> 1`, in the finite invariant
Galois-action form. -/
theorem dedekindRamification_residueAction_shortExact
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] :
    Function.Injective
        ((inertiaGroup P G).subgroupOf (decompositionGroup P G)).subtype ∧
      Function.MulExact
        ((inertiaGroup P G).subgroupOf (decompositionGroup P G)).subtype
        (residueStabilizerHom p P G) ∧
      Function.Surjective (residueStabilizerHom p P G) := by
  exact
    ⟨Subtype.coe_injective, dedekindRamification_residueAction_mulExact p P G,
      dedekindRamification_residueAction_surjective p P G⟩

/-- The localization and decomposition comparison gives:
the quotient of the decomposition group by inertia is the residue Galois group.
-/
def dedekindRamification_decompositionQuotientInertiaEquivResidueGalois
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] :
    decompositionGroup P G ⧸
        (inertiaGroup P G).subgroupOf (decompositionGroup P G) ≃*
      (B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P :=
  (QuotientGroup.quotientMulEquivOfEq
      (dedekindRamification_residueAction_ker p P G).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (residueStabilizerHom p P G)
      (dedekindRamification_residueAction_surjective p P G))

/-- A trivial-inertia special case:
if the inertia group is trivial, then the residue action is injective. -/
theorem dedekindRamification_residueAction_injective_of_inertiaGroup_eq_bot
    (p : Ideal A) (P : Ideal B) [P.LiesOver p]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    (hI : inertiaGroup P G = ⊥) :
    Function.Injective (residueStabilizerHom p P G) :=
  (MonoidHom.ker_eq_bot_iff (residueStabilizerHom p P G)).mp <| by
    rw [dedekindRamification_residueAction_ker, hI, Subgroup.bot_subgroupOf]

/-- A trivial-inertia special case:
if the inertia group is trivial, then the residue action identifies `G_P` with
the residue Galois group. -/
theorem dedekindRamification_residueAction_bijective_of_inertiaGroup_eq_bot
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hI : inertiaGroup P G = ⊥) :
    Function.Bijective (residueStabilizerHom p P G) :=
  ⟨dedekindRamification_residueAction_injective_of_inertiaGroup_eq_bot p P G hI,
    dedekindRamification_residueAction_surjective p P G⟩

/-- A trivial-inertia special case:
when `I_P = 1`, the residue Galois group is isomorphic to `G_P`. -/
noncomputable def dedekindRamification_decompositionGroupEquivResidueGalois_of_inertiaGroup_eq_bot
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hI : inertiaGroup P G = ⊥) :
    decompositionGroup P G ≃*
      (B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P :=
  MulEquiv.ofBijective (residueStabilizerHom p P G)
    (dedekindRamification_residueAction_bijective_of_inertiaGroup_eq_bot p P G hI)

/-- A trivial-inertia special case:
when `I_P = 1`, the residue Galois group embeds into `G` through the
decomposition group. -/
noncomputable def dedekindRamification_residueGaloisEmbeddingIntoG_of_inertiaGroup_eq_bot
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hI : inertiaGroup P G = ⊥) :
    ((B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P) →* G :=
  (decompositionGroup P G).subtype.comp
    (dedekindRamification_decompositionGroupEquivResidueGalois_of_inertiaGroup_eq_bot
      p P G hI).symm.toMonoidHom

/-- The residue-Galois embedding into `G` from the preceding declaration is
injective. -/
theorem dedekindRamification_residueGaloisEmbeddingIntoG_of_inertiaGroup_eq_bot_injective
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hI : inertiaGroup P G = ⊥) :
    Function.Injective
      (dedekindRamification_residueGaloisEmbeddingIntoG_of_inertiaGroup_eq_bot p P G hI) := by
  intro σ τ hστ
  apply (dedekindRamification_decompositionGroupEquivResidueGalois_of_inertiaGroup_eq_bot
    p P G hI).symm.injective
  exact Subtype.ext <| by
    simpa [dedekindRamification_residueGaloisEmbeddingIntoG_of_inertiaGroup_eq_bot] using hστ



/-- prime-decomposition theory:
in the Galois case the prime decomposition has a common ramification index,
`p B = ∏ P|p P^e`. -/
theorem dedekindRamification_galois_prime_decomposition
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    Ideal.map (algebraMap A B) p =
      ∏ P ∈ p.primesOver B, P ^ Ideal.ramificationIdxIn p B := by
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := B) (S := A) (p := p) hp]
  apply Finset.prod_congr rfl
  intro P hP
  have hP' : P ∈ p.primesOver B := by
    simpa [Set.mem_toFinset] using hP
  have : P.IsPrime := hP'.1
  have : P.LiesOver p := hP'.2
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G]

/-- prime-decomposition theory, Galois fundamental identity:
`r * e * f = |G|`, with `e` and `f` independent of the chosen prime above `p`.
-/
theorem dedekindRamification_galois_fundamental_identity
    [IsDedekindDomain A] (p : Ideal A) [p.IsMaximal] (_hpb : p ≠ ⊥)
    (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [IsTorsionFree A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    (p.primesOver B).ncard *
        (Ideal.ramificationIdxIn p B * Ideal.inertiaDegIn p B) =
      Nat.card G := by
  exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B G

/-- At an unramified prime, the Galois fundamental identity reduces to
`r * f = |G|`. -/
theorem dedekindRamification_unramified_decomposition_law
    [IsDedekindDomain A]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [IsTorsionFree A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B]
    (hunramified : Ideal.ramificationIdxIn p B = 1) :
    (p.primesOver B).ncard * Ideal.inertiaDegIn p B =
      Nat.card G := by
  have hfund :=
    dedekindRamification_galois_fundamental_identity
      (A := A) p hp B G
  simpa [hunramified] using hfund

/-- Division form of the unramified Galois decomposition law. -/
theorem
    dedekindRamification_unramified_numberOfPrimes_eq_degree_div_inertiaDegree
    [IsDedekindDomain A]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [IsTorsionFree A B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B]
    (hunramified : Ideal.ramificationIdxIn p B = 1) :
    (p.primesOver B).ncard =
      Nat.card G / Ideal.inertiaDegIn p B := by
  have h :=
    dedekindRamification_unramified_decomposition_law
      (A := A) p hp B G hunramified
  rw [← h]
  symm
  simpa [Nat.mul_comm] using
    (Nat.mul_div_cancel_left
      (p.primesOver B).ncard
      (Nat.pos_of_ne_zero
        (Ideal.inertiaDegIn_ne_zero
          (A := A) (B := B) (p := p) G)))

/-- The prime-decomposition tower identity:
orbit-stabilizer for the action on primes above `p`,
`r * #G_P = #G`. -/
theorem dedekindRamification_ncard_primesOver_mul_decomposition_card
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    (p.primesOver B).ncard * Nat.card (decompositionGroup P G) =
      Nat.card G := by
  rw [← IsInvariant.orbit_eq_primesOver A B G p P]
  simpa [decompositionGroup] using
    Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G P)

/-- The prime-decomposition tower identity:
the decomposition group has cardinality `e * f`. -/
theorem dedekindRamification_decomposition_card_eq_ramificationIdxIn_mul_inertiaDegIn
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    Nat.card (decompositionGroup P G) =
      Ideal.ramificationIdxIn p B * Ideal.inertiaDegIn p B := by
  have hdec :=
    dedekindRamification_ncard_primesOver_mul_decomposition_card
      (A := A) (B := B) p P G
  have hfund :=
    dedekindRamification_galois_fundamental_identity
      (A := A) p hp B G
  exact
    Nat.mul_left_cancel
      (Nat.pos_of_ne_zero (IsDedekindDomain.primesOver_ncard_ne_zero p B))
      (hdec.trans hfund.symm)



/-- Prime-decomposition statement:
the quotient of the decomposition group by inertia has cardinality equal to
the inertia degree. -/
theorem dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
    (p : Ideal A) [p.IsMaximal]
    (P : Ideal B) [P.IsPrime] [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
  Nat.card
        (decompositionGroup P G ⧸
          (inertiaGroup P G).subgroupOf (decompositionGroup P G)) =
      P.inertiaDeg A := by
  have h : IsGalois (A ⧸ p) (B ⧸ P) :=
    isGalois_iff.mpr ⟨inferInstance, Ideal.Quotient.normal (A := A) G p P⟩
  let : Module.Finite (A ⧸ p) (B ⧸ P) := Ideal.Quotient.finite_of_isInvariant G p P
  let : FiniteDimensional (A ⧸ p) (B ⧸ P) := IsGalois.finiteDimensional_of_finite
    (F := A ⧸ p) (E := B ⧸ P)
  calc
    Nat.card
        (decompositionGroup P G ⧸
          (inertiaGroup P G).subgroupOf (decompositionGroup P G)) =
        Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P) := by
      exact
        Nat.card_congr
          (dedekindRamification_decompositionQuotientInertiaEquivResidueGalois
            (A := A) (B := B) p P G).toEquiv
    _ = Module.finrank (A ⧸ p) (B ⧸ P) := by
      simpa using (IsGalois.card_aut_eq_finrank (F := A ⧸ p) (E := B ⧸ P))
    _ = P.inertiaDeg A := by
      rw [Ideal.inertiaDeg_eq_of_isMaximal p P]

/-- Prime-decomposition statement:
the quotient cardinality is the Galois-invariant inertia degree `f`. -/
theorem dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDegIn
    (p : Ideal A) [p.IsMaximal]
    (P : Ideal B) [P.IsPrime] [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    Nat.card
        (decompositionGroup P G ⧸
          (inertiaGroup P G).subgroupOf (decompositionGroup P G)) =
      Ideal.inertiaDegIn p B := by
  rw [dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
    (A := A) (B := B) p P G]
  exact (Ideal.inertiaDegIn_eq_inertiaDeg p P G).symm

/-- Prime-decomposition statement:
`#G_P = #(G_P/I_P) * #I_P` for the exact residue sequence. -/
theorem dedekindRamification_decomposition_card_eq_quotient_card_mul_inertia_card
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    Nat.card (decompositionGroup P G) =
      Nat.card
          (decompositionGroup P G ⧸
            (inertiaGroup P G).subgroupOf (decompositionGroup P G)) *
        Nat.card (inertiaGroup P G) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
    ((inertiaGroup P G).subgroupOf (decompositionGroup P G))]
  congr 1
  exact
    Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe
        (Ideal.inertia_le_stabilizer (M := G) P)).toEquiv

/-- Prime-decomposition statement:
`#G_P = #I_P * f`, with `f` the Galois-invariant inertia degree. -/
theorem dedekindRamification_decomposition_card_eq_inertia_card_mul_inertiaDegIn
    (p : Ideal A) [p.IsMaximal]
    (P : Ideal B) [P.IsPrime] [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    Nat.card (decompositionGroup P G) =
      Nat.card (inertiaGroup P G) * Ideal.inertiaDegIn p B := by
  rw [dedekindRamification_decomposition_card_eq_quotient_card_mul_inertia_card
    (B := B) P G,
    dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDegIn
      (A := A) (B := B) p P G,
    mul_comm]


/-- prime-decomposition theory: the inertia subgroup has cardinality equal to the
Galois ramification index. -/
theorem dedekindRamification_inertia_card_eq_ramificationIdxIn
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) (P : Ideal B) [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] (hp : p ≠ ⊥) :
    Nat.card (P.toAddSubgroup.inertia G) = Ideal.ramificationIdxIn p B := by
  let : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let : p.IsMaximal := Ideal.IsMaximal.of_isMaximal_liesOver P p
  have hdecomp_inertia :=
    dedekindRamification_decomposition_card_eq_inertia_card_mul_inertiaDegIn
      (A := A) (B := B) p P G
  have hdecomp_ramification :=
    dedekindRamification_decomposition_card_eq_ramificationIdxIn_mul_inertiaDegIn
      (A := A) (B := B) p hp P G
  have hinertiaDeg_pos : 0 < Ideal.inertiaDegIn p B := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg p P G]
    exact P.inertiaDeg_pos A
  apply Nat.mul_left_cancel hinertiaDeg_pos
  calc
    Ideal.inertiaDegIn p B * Nat.card (P.toAddSubgroup.inertia G) =
        Nat.card (P.toAddSubgroup.inertia G) * Ideal.inertiaDegIn p B := by
      rw [mul_comm]
    _ = Nat.card (decompositionGroup P G) := hdecomp_inertia.symm
    _ = Ideal.ramificationIdxIn p B * Ideal.inertiaDegIn p B :=
      hdecomp_ramification
    _ = Ideal.inertiaDegIn p B * Ideal.ramificationIdxIn p B := by
      rw [mul_comm]

end Dedekind
end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.FixedFields
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Hilbert ramification theory: decomposition and inertia fields

This file contains the fixed-field layer of prime-decomposition theory.  The
Dedekind-domain file defines the decomposition and inertia groups attached to
a prime ideal; here we view those groups as subgroups of a finite Galois group
acting on the fraction field and use mathlib's Galois correspondence.
-/

noncomputable section

namespace HilbertRamification
namespace Dedekind

open Algebra Module

variable {A B K L : Type*}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Field K] [Field L] [Algebra K L]
variable (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

/-- The fixed field of a subgroup of a finite Galois group, in the
`IsGaloisGroup` formulation used by the Dedekind ramification API. -/
abbrev fixedFieldOfSubgroup (H : Subgroup G) : IntermediateField K L :=
  FixedPoints.intermediateField H

variable {G}

/-- Elementwise membership in the fixed field of a subgroup. -/
@[simp]
theorem mem_fixedFieldOfSubgroup_iff
    {H : Subgroup G} {x : L} :
    x ∈ fixedFieldOfSubgroup (K := K) (L := L) G H ↔
      ∀ σ : H, (σ : G) • x = x := by
  rfl

/-- Membership in a subgroup fixed field, written with subgroup membership
rather than subtype elements. -/
theorem mem_fixedFieldOfSubgroup_iff_forall_mem
    {H : Subgroup G} {x : L} :
    x ∈ fixedFieldOfSubgroup (K := K) (L := L) G H ↔
      ∀ σ ∈ H, σ • x = x := by
  rw [mem_fixedFieldOfSubgroup_iff]
  exact ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h σ => h σ σ.property⟩

variable (G)

/-- The subgroup fixing the fixed field of a subgroup is the subgroup itself. -/
theorem fixedFieldOfSubgroup_fixingSubgroup_eq
    (H : Subgroup G) [Finite G] [IsGaloisGroup G K L] :
    fixingSubgroup G
        ((fixedFieldOfSubgroup (K := K) (L := L) G H : IntermediateField K L) :
          Set L) =
      H := by
  simp [fixedFieldOfSubgroup,
    (IsGaloisGroup.fixingSubgroup_fixedPoints
      (G := G) (K := K) (L := L) (H := H))]

variable {G}

/-- A subgroup has full fixed field exactly when it is trivial. -/
theorem fixedFieldOfSubgroup_eq_top_iff_subgroup_eq_bot
    {H : Subgroup G} [Finite G] [IsGaloisGroup G K L] :
    fixedFieldOfSubgroup (K := K) (L := L) G H = ⊤ ↔ H = ⊥ := by
  constructor
  · intro hF
    calc
      H =
          fixingSubgroup G
            ((fixedFieldOfSubgroup (K := K) (L := L) G H :
              IntermediateField K L) : Set L) :=
        (fixedFieldOfSubgroup_fixingSubgroup_eq (K := K) (L := L) G H).symm
      _ =
          fixingSubgroup G ((⊤ : IntermediateField K L) : Set L) := by
        rw [hF]
      _ = ⊥ := IsGaloisGroup.fixingSubgroup_top (G := G) (K := K) (L := L)
  · intro hH
    rw [hH]
    exact IsGaloisGroup.fixedPoints_bot (G := G) (K := K) (L := L)

/-- A subgroup has base fixed field exactly when it is all of the Galois group. -/
theorem fixedFieldOfSubgroup_eq_bot_iff_subgroup_eq_top
    {H : Subgroup G} [Finite G] [IsGaloisGroup G K L] :
    fixedFieldOfSubgroup (K := K) (L := L) G H = ⊥ ↔ H = ⊤ := by
  constructor
  · intro hF
    calc
      H =
          fixingSubgroup G
            ((fixedFieldOfSubgroup (K := K) (L := L) G H :
              IntermediateField K L) : Set L) :=
        (fixedFieldOfSubgroup_fixingSubgroup_eq (K := K) (L := L) G H).symm
      _ =
          fixingSubgroup G ((⊥ : IntermediateField K L) : Set L) := by
        rw [hF]
      _ = ⊤ := IsGaloisGroup.fixingSubgroup_bot (G := G) (K := K) (L := L)
  · intro hH
    rw [hH]
    exact IsGaloisGroup.fixedPoints_top (G := G) (K := K) (L := L)

variable (G)

/-- The decomposition and inertia definition:
the decomposition field `Z_P`, as the fixed field of the decomposition group.
-/
abbrev decompositionField
    (P : Ideal B) [MulSemiringAction G B] : IntermediateField K L :=
  fixedFieldOfSubgroup (K := K) (L := L) G (decompositionGroup P G)

variable {G}

/-- Elementwise membership in the decomposition field. -/
@[simp]
theorem mem_decompositionField_iff
    {P : Ideal B} [MulSemiringAction G B] {x : L} :
    x ∈ decompositionField (K := K) (L := L) G P ↔
      ∀ σ ∈ decompositionGroup P G, σ • x = x := by
  simp [decompositionField]

variable (G)

/-- Decomposition and inertia groups satisfy:
the subgroup fixing the decomposition field is the decomposition group. -/
theorem dedekindDecomposition_decompositionField_fixingSubgroup_eq
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    fixingSubgroup G
        ((decompositionField (K := K) (L := L) G P : IntermediateField K L) :
          Set L) =
      decompositionGroup P G := by
  simp [decompositionField]

variable {G}

/-- Decomposition and inertia groups satisfy:
`G_P = 1` if and only if `Z_P = L`. -/
theorem dedekindDecomposition_decompositionField_eq_top_iff_decompositionGroup_eq_bot
    {P : Ideal B} [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    decompositionField (K := K) (L := L) G P = ⊤ ↔
      decompositionGroup P G = ⊥ := by
  simpa [decompositionField] using
    fixedFieldOfSubgroup_eq_top_iff_subgroup_eq_bot
      (K := K) (L := L) (G := G) (H := decompositionGroup P G)

/-- Decomposition and inertia groups satisfy:
`G_P = G` if and only if `Z_P = K`. -/
theorem dedekindDecomposition_decompositionField_eq_bot_iff_decompositionGroup_eq_top
    {P : Ideal B} [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    decompositionField (K := K) (L := L) G P = ⊥ ↔
      decompositionGroup P G = ⊤ := by
  simpa [decompositionField] using
    fixedFieldOfSubgroup_eq_bot_iff_subgroup_eq_top
      (K := K) (L := L) (G := G) (H := decompositionGroup P G)

/-- Decomposition and inertia groups satisfy:
the fixed-field form of total splitting, `Z_P = L` iff the number of primes
above `p` is `#G`. -/
theorem dedekindDecomposition_decompositionField_eq_top_iff_primesOver_ncard_eq_card
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] [IsGaloisGroup G A B] :
    decompositionField (K := K) (L := L) G P = ⊤ ↔
      (p.primesOver B).ncard = Nat.card G :=
  (dedekindDecomposition_decompositionField_eq_top_iff_decompositionGroup_eq_bot
    (K := K) (L := L) (G := G) (P := P)).trans
    (dedekindDecomposition_decompositionGroup_eq_bot_iff_primesOver_ncard_eq_card
      (A := A) (B := B) (G := G) p P)

/-- Decomposition and inertia groups satisfy:
the fixed-field form of nonsplitting, `Z_P = K` iff `P` is the only prime
above `p`. -/
theorem dedekindDecomposition_decompositionField_eq_bot_iff_primesOver_ncard_eq_one
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] [IsGaloisGroup G A B] :
    decompositionField (K := K) (L := L) G P = ⊥ ↔
      (p.primesOver B).ncard = 1 :=
  (dedekindDecomposition_decompositionField_eq_bot_iff_decompositionGroup_eq_top
    (K := K) (L := L) (G := G) (P := P)).trans
    (dedekindDecomposition_decompositionGroup_eq_top_iff_primesOver_ncard_eq_one
      (A := A) (B := B) p P G)

variable (G)

/-- The prime-decomposition tower identity:
`[L : Z_P] = #G_P`. -/
theorem dedekindTower_decompositionField_finrank_eq_decomposition_card
    (P : Ideal B) [MulSemiringAction G B] [IsGaloisGroup G K L] :
    Module.finrank (decompositionField (K := K) (L := L) G P) L =
      Nat.card (decompositionGroup P G) := by
  simp [decompositionField, fixedFieldOfSubgroup,
    (IsGaloisGroup.finrank_fixedPoints_eq_card_subgroup
      (G := G) (K := K) (L := L) (H := decompositionGroup P G))]

/-- The prime-decomposition tower identity:
the decomposition group is the Galois group of `L/Z_P`. -/
instance decompositionGroup_isGaloisGroup
    (P : Ideal B) [MulSemiringAction G B] [IsGaloisGroup G K L] :
    IsGaloisGroup (decompositionGroup P G)
      (decompositionField (K := K) (L := L) G P) L := by
  dsimp [decompositionField, fixedFieldOfSubgroup]
  infer_instance

/-- The inertia-field definition:
the inertia field `T_P`, as the fixed field of the inertia group. -/
abbrev inertiaField
    (P : Ideal B) [MulSemiringAction G B] : IntermediateField K L :=
  fixedFieldOfSubgroup (K := K) (L := L) G (inertiaGroup P G)

variable {G}

/-- Elementwise membership in the inertia field. -/
@[simp]
theorem mem_inertiaField_iff
    {P : Ideal B} [MulSemiringAction G B] {x : L} :
    x ∈ inertiaField (K := K) (L := L) G P ↔
      ∀ σ ∈ inertiaGroup P G, σ • x = x := by
  simp [inertiaField]

variable (G)

/-- Prime-decomposition statement:
the decomposition field is contained in the inertia field. -/
theorem decompositionField_le_inertiaField
    (P : Ideal B) [MulSemiringAction G B] :
    decompositionField (K := K) (L := L) G P ≤
      inertiaField (K := K) (L := L) G P :=
  by
    simpa [decompositionField, inertiaField, fixedFieldOfSubgroup, inertiaGroup, decompositionGroup] using
      (IsGaloisGroup.fixedPoints_le_of_le
        (G := G) (K := K) (L := L)
        (H := inertiaGroup P G) (H' := decompositionGroup P G)
        (by
          simpa [inertiaGroup, decompositionGroup] using
            (Ideal.inertia_le_stabilizer (M := G) P)))

/-- Prime-decomposition statement:
the subgroup fixing the inertia field is the inertia group. -/
theorem dedekindRamification_inertiaField_fixingSubgroup_eq
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    fixingSubgroup G
        ((inertiaField (K := K) (L := L) G P : IntermediateField K L) :
          Set L) =
      inertiaGroup P G := by
  simp [inertiaField]

variable {G}

/-- A fixed-field special case:
`I_P = 1` if and only if `T_P = L`. -/
theorem dedekindRamification_inertiaField_eq_top_iff_inertiaGroup_eq_bot
    {P : Ideal B} [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    inertiaField (K := K) (L := L) G P = ⊤ ↔
      inertiaGroup P G = ⊥ := by
  simpa [inertiaField] using
    fixedFieldOfSubgroup_eq_top_iff_subgroup_eq_bot
      (K := K) (L := L) (G := G) (H := inertiaGroup P G)

/-- Fixed-field source for the opposite extreme of the inertia field:
`I_P = G` if and only if `T_P = K`. -/
theorem dedekindRamification_inertiaField_eq_bot_iff_inertiaGroup_eq_top
    {P : Ideal B} [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    inertiaField (K := K) (L := L) G P = ⊥ ↔
      inertiaGroup P G = ⊤ := by
  simpa [inertiaField] using
    fixedFieldOfSubgroup_eq_bot_iff_subgroup_eq_top
      (K := K) (L := L) (G := G) (H := inertiaGroup P G)

variable (G)

/-- A prime-decomposition consequence:
`[L : T_P] = #I_P`. -/
theorem dedekindRamification_inertiaField_finrank_eq_inertia_card
    (P : Ideal B) [MulSemiringAction G B] [IsGaloisGroup G K L] :
    Module.finrank (inertiaField (K := K) (L := L) G P) L =
      Nat.card (inertiaGroup P G) := by
  simp [inertiaField, fixedFieldOfSubgroup,
    (IsGaloisGroup.finrank_fixedPoints_eq_card_subgroup
      (G := G) (K := K) (L := L) (H := inertiaGroup P G))]

/-- A prime-decomposition consequence:
the inertia group is the Galois group of `L/T_P`. -/
instance inertiaGroup_isGaloisGroup
    (P : Ideal B) [MulSemiringAction G B] [IsGaloisGroup G K L] :
    IsGaloisGroup (inertiaGroup P G)
      (inertiaField (K := K) (L := L) G P) L := by
  dsimp [inertiaField, fixedFieldOfSubgroup]
  infer_instance

end Dedekind
end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.OrbitCardinality
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Hilbert ramification theory: prime-decomposition cardinalities

This file records the parts of the prime-decomposition tower identity that are
already available from the Dedekind-domain Galois action and mathlib's
ramification/inertia API.
-/

noncomputable section

namespace HilbertRamification
namespace Dedekind

open scoped Pointwise
open Algebra Module

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private theorem orbit_eq_singleton_of_le_stabilizer
    {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) {x : X} (hH : H ≤ MulAction.stabilizer G x) :
    MulAction.orbit H x = {x} := by
  ext y
  constructor
  · intro hy
    rw [Set.mem_singleton_iff]
    rcases MulAction.mem_orbit_iff.mp hy with ⟨σ, hσ⟩
    rw [← hσ]
    exact (MulAction.mem_stabilizer_iff.mp (hH σ.property))
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact MulAction.mem_orbit_self x

/-- The prime-decomposition tower identity:
under the decomposition group `G_P`, the orbit of `P` is a singleton.  This is
the group-action core of the assertion that over the decomposition field
`Z_P`, the prime `P` is nonsplit. -/
theorem dedekindTower_decompositionGroup_orbit_eq_singleton
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    MulAction.orbit (decompositionGroup P G) P = {P} := by
  exact orbit_eq_singleton_of_le_stabilizer
    (decompositionGroup P G)
    (fun σ hσ => (mem_decompositionGroup_iff (P := P) (G := G) (σ := σ)).1 hσ)

/-- The prime-decomposition tower identity:
the decomposition-group orbit of `P` has one element. -/
theorem dedekindTower_decompositionGroup_orbit_ncard_eq_one
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    (MulAction.orbit (decompositionGroup P G) P).ncard = 1 := by
  rw [dedekindTower_decompositionGroup_orbit_eq_singleton (B := B) P G]
  simp

/-- A prime-decomposition consequence:
under the inertia group `I_P`, the orbit of `P` is a singleton. -/
theorem dedekindRamification_inertiaGroup_orbit_eq_singleton
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    MulAction.orbit (inertiaGroup P G) P = {P} := by
  exact orbit_eq_singleton_of_le_stabilizer
    (inertiaGroup P G)
    (fun σ hσ => Ideal.inertia_le_stabilizer (M := G) P hσ)

/-- A prime-decomposition consequence:
the inertia-group orbit of `P` has one element. -/
theorem dedekindRamification_inertiaGroup_orbit_ncard_eq_one
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    (MulAction.orbit (inertiaGroup P G) P).ncard = 1 := by
  rw [dedekindRamification_inertiaGroup_orbit_eq_singleton (B := B) P G]
  simp

/-- A prime-decomposition consequence:
when `I_P` itself is viewed as the acting Galois group, every element fixes
`P`, so the decomposition group is the whole group. -/
theorem dedekindRamification_inertiaGroup_decompositionGroup_eq_top
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    decompositionGroup P (inertiaGroup P G) = ⊤ := by
  apply le_antisymm le_top
  intro σ _hσ
  rw [mem_decompositionGroup_iff]
  change (σ : G) • P = P
  exact Ideal.inertia_le_stabilizer (M := G) P σ.property

/-- A prime-decomposition consequence:
when `I_P` itself is viewed as the acting Galois group, its inertia group is
the whole group. -/
theorem dedekindRamification_inertiaGroup_inertiaGroup_eq_top
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B] :
    inertiaGroup P (inertiaGroup P G) = ⊤ := by
  apply le_antisymm le_top
  intro σ _hσ
  rw [mem_inertiaGroup_iff]
  intro x
  exact σ.property x

/-- The prime-decomposition tower identity:
the decomposition group has cardinality `e(P/p) * f(P/p)` for the chosen
prime `P` over `p`, not just for the Galois-invariant representatives
`ramificationIdxIn` and `inertiaDegIn`. -/
theorem dedekindTower_decomposition_card_eq_ramificationIdx_mul_inertiaDeg
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] :
    Nat.card (decompositionGroup P G) =
      P.ramificationIdx A * P.inertiaDeg A := by
  rw [dedekindRamification_decomposition_card_eq_ramificationIdxIn_mul_inertiaDegIn
    (A := A) (B := B) p hp P G]
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P G,
    Ideal.inertiaDegIn_eq_inertiaDeg p P G]

/-- The prime-decomposition tower identity:
if a prime is nonsplit in a finite Galois Dedekind extension, then the product
`e * f` equals the order of the Galois group. -/
theorem dedekindTower_ramificationIdxIn_mul_inertiaDegIn_eq_card_of_nonsplit
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B]
    (hnonsplit : (p.primesOver B).ncard = 1) :
    Ideal.ramificationIdxIn p B * Ideal.inertiaDegIn p B = Nat.card G := by
  have hfund :=
    dedekindRamification_galois_fundamental_identity
      (A := A) p hp B G
  rwa [hnonsplit, one_mul] at hfund

/-- The prime-decomposition tower identity:
chosen-prime form of `e * f = #G` under nonsplitting. -/
theorem dedekindTower_ramificationIdx_mul_inertiaDeg_eq_card_of_nonsplit
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥)
    (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B]
    (hnonsplit : (p.primesOver B).ncard = 1) :
    P.ramificationIdx A * P.inertiaDeg A =
      Nat.card G := by
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P G,
    ← Ideal.inertiaDegIn_eq_inertiaDeg p P G]
  exact
    dedekindTower_ramificationIdxIn_mul_inertiaDegIn_eq_card_of_nonsplit
      (A := A) (B := B) p hp G hnonsplit

/-- The separable-residue cardinality relation:
when the residue extension is separable, the inertia group has cardinality
equal to the ramification index of the chosen prime. -/
theorem inertia_card_eq_ramificationIdx
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) (P : Ideal B) [P.LiesOver p] [P.IsPrime] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] (hp : p ≠ ⊥) :
    Nat.card (inertiaGroup P G) =
      P.ramificationIdx A := by
  rw [dedekindRamification_inertia_card_eq_ramificationIdxIn
    (A := A) (B := B) p P G hp]
  exact Ideal.ramificationIdxIn_eq_ramificationIdx p P G

/-- The separable-residue cardinality relation:
the separable-residue cardinality conclusions
`#I_P = e(P/p)` and `#(G_P/I_P) = f(P/p)`. -/
theorem dedekindRamification_separable_residue_cardinalities
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
    [IsTorsionFree A B]
    (p : Ideal A) [p.IsMaximal] (P : Ideal B)
    [P.IsPrime] [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B]
    [IsGaloisGroup G A B] (hp : p ≠ ⊥) :
    Nat.card (inertiaGroup P G) =
        P.ramificationIdx A ∧
      Nat.card
          (decompositionGroup P G ⧸
            (inertiaGroup P G).subgroupOf (decompositionGroup P G)) =
        P.inertiaDeg A := by
  exact
    ⟨inertia_card_eq_ramificationIdx
        (A := A) (B := B) p P G hp,
      dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
        (A := A) (B := B) p P G⟩

end Dedekind
end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.TowerInvariants
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Hilbert ramification theory: ramification and inertia in towers

This file records the tower identities for ramification indices and inertia
degrees used in the prime-decomposition tower identity.
-/

noncomputable section

namespace HilbertRamification
namespace Dedekind

variable {A B C : Type*}
variable [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C]
variable [IsScalarTower A B C]

/-- The prime-decomposition tower identity:
ramification indices multiply in a tower. -/
theorem ramificationIdx_tower
    [IsDedekindDomain B] [IsDedekindDomain C]
    {p : Ideal A} {P : Ideal B} {Q : Ideal C}
    [P.IsPrime] [Q.IsPrime]
    (hP : Ideal.map (algebraMap B C) P ≠ ⊥)
    (hp : Ideal.map (algebraMap A C) p ≠ ⊥)
    (hPQ : Ideal.map (algebraMap B C) P ≤ Q) :
    Ideal.ramificationIdx' p Q =
      Ideal.ramificationIdx' p P *
        Ideal.ramificationIdx' P Q := by
  exact Ideal.ramificationIdx'_algebra_tower hP hp hPQ

/-- The prime-decomposition tower identity:
inertia degrees multiply in a tower. -/
theorem dedekindTower_inertiaDeg_tower
    (p : Ideal A) [p.IsMaximal]
    (P : Ideal B) [P.IsMaximal] [P.LiesOver p]
    (Q : Ideal C) [Q.LiesOver P] :
    Q.inertiaDeg A =
      P.inertiaDeg A * Q.inertiaDeg B := by
  exact Ideal.inertiaDeg_tower (R := A) P Q

/-- The prime-decomposition tower arithmetic identity:
if the top layer of a tower already accounts for the full product `e * f`,
while ramification indices and inertia degrees multiply in the tower, then the
lower layer is unramified with residue degree one, and the top layer has the
original invariants. -/
theorem dedekindTower_tower_invariants_of_top_product
    {e f eBase fBase eTop fTop : ℕ}
    (heTop : eTop ≠ 0) (hfTop : fTop ≠ 0)
    (he : e = eBase * eTop)
    (hf : f = fBase * fTop)
    (hprod : eTop * fTop = e * f) :
    eBase = 1 ∧ fBase = 1 ∧ eTop = e ∧ fTop = f := by
  have htop_pos : 0 < eTop * fTop :=
    Nat.mul_pos (Nat.pos_of_ne_zero heTop) (Nat.pos_of_ne_zero hfTop)
  have hmain : eBase * fBase = 1 := by
    apply Nat.mul_right_cancel htop_pos
    calc
      (eBase * fBase) * (eTop * fTop)
          = (eBase * eTop) * (fBase * fTop) := by ac_rfl
      _ = e * f := by rw [← he, ← hf]
      _ = eTop * fTop := hprod.symm
      _ = 1 * (eTop * fTop) := by simp
  have heBase : eBase = 1 :=
    Nat.eq_one_of_mul_eq_one_right hmain
  have hfBase : fBase = 1 :=
    Nat.eq_one_of_mul_eq_one_left hmain
  refine ⟨heBase, hfBase, ?_, ?_⟩
  · rw [he, heBase, one_mul]
  · rw [hf, hfBase, one_mul]

/-- The prime-decomposition tower identity:
the ideal-theoretic tower form of the preceding arithmetic cancellation.  The
hypothesis `hprod` is exactly the equality supplied in the prime-decomposition tower identity by
the nonsplitting of the top prime and the fixed-field degree computation
`[L : Z_P] = e * f`. -/
theorem dedekindTower_ideal_tower_invariants_of_top_product
    [IsDedekindDomain B] [IsDedekindDomain C] [Module.Finite B C]
    {p : Ideal A} [p.IsMaximal]
    {P : Ideal B} [P.IsPrime] [P.IsMaximal] [P.LiesOver p]
    {Q : Ideal C} [Q.IsPrime] [Q.LiesOver P]
    (hP : Ideal.map (algebraMap B C) P ≠ ⊥)
    (hp : Ideal.map (algebraMap A C) p ≠ ⊥)
    (hPQ : Ideal.map (algebraMap B C) P ≤ Q)
    (hprod :
      Ideal.ramificationIdx' P Q * Q.inertiaDeg B =
        Ideal.ramificationIdx' p Q * Q.inertiaDeg A) :
    Ideal.ramificationIdx' p P = 1 ∧
      P.inertiaDeg A = 1 ∧
      Ideal.ramificationIdx' P Q =
        Ideal.ramificationIdx' p Q ∧
      Q.inertiaDeg B = Q.inertiaDeg A := by
  have heTop :
      Ideal.ramificationIdx' P Q ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (p := P) (P := Q) hP inferInstance hPQ
  exact
    dedekindTower_tower_invariants_of_top_product
      heTop (Q.inertiaDeg_pos B).ne'
      (ramificationIdx_tower
        (A := A) (B := B) (C := C) hP hp hPQ)
      (dedekindTower_inertiaDeg_tower
        (A := A) (B := B) (C := C) p P Q)
      hprod

/-- A prime-decomposition arithmetic consequence:
if the top layer of a tower has the full ramification index and residue degree
one, then the middle layer has ramification index one and the full residue
degree. -/
theorem dedekindRamification_tower_middle_invariants_of_top_invariants
    {e f eBase fBase eTop fTop : ℕ}
    (heTop : eTop ≠ 0)
    (he : e = eBase * eTop)
    (hf : f = fBase * fTop)
    (heTop_eq : eTop = e)
    (hfTop_eq : fTop = 1) :
    eBase = 1 ∧ fBase = f := by
  have heBase : eBase = 1 := by
    apply Eq.symm
    apply Nat.mul_right_cancel (Nat.pos_of_ne_zero heTop)
    calc
      1 * eTop = eTop := one_mul eTop
      _ = e := heTop_eq
      _ = eBase * eTop := he
  have hfBase : fBase = f := by
    rw [hf, hfTop_eq, mul_one]
  exact ⟨heBase, hfBase⟩

/-- A prime-decomposition consequence:
the ideal-theoretic tower form of the preceding arithmetic cancellation.  This
is the step from the already-proved `P/P_T` invariants to the `P_T/P_Z`
invariants in the diagram `Z_P -> T_P -> L`. -/
theorem dedekindRamification_ideal_tower_middle_invariants_of_top_invariants
    [IsDedekindDomain B] [IsDedekindDomain C]
    {p : Ideal A} [p.IsMaximal]
    {P : Ideal B} [P.IsPrime] [P.IsMaximal] [P.LiesOver p]
    {Q : Ideal C} [Q.IsPrime] [Q.LiesOver P]
    (hP : Ideal.map (algebraMap B C) P ≠ ⊥)
    (hp : Ideal.map (algebraMap A C) p ≠ ⊥)
    (hPQ : Ideal.map (algebraMap B C) P ≤ Q)
    (heTop :
      Ideal.ramificationIdx' P Q =
        Ideal.ramificationIdx' p Q)
    (hfTop : Q.inertiaDeg B = 1) :
    Ideal.ramificationIdx' p P = 1 ∧
      P.inertiaDeg A = Q.inertiaDeg A := by
  have heTop_ne :
      Ideal.ramificationIdx' P Q ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
      (p := P) (P := Q) hP inferInstance hPQ
  exact
    dedekindRamification_tower_middle_invariants_of_top_invariants
      heTop_ne
      (ramificationIdx_tower
        (A := A) (B := B) (C := C) hP hp hPQ)
      (dedekindTower_inertiaDeg_tower
        (A := A) (B := B) (C := C) p P Q)
      heTop hfTop

end Dedekind
end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.ValuedGalois
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Inertia cardinality for finite valued extensions

The ideal-theoretic inertia group has cardinality equal to the canonical
ramification index of a finite separable extension of complete discrete
valuation fields.
-/

noncomputable section

universe u v w x

namespace ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]
variable (G : Type*) [Group G] [Finite G]
variable [MulSemiringAction G target.valuationSubring]
variable [IsGaloisGroup G base.valuationSubring target.valuationSubring]

/-- In a finite separable valued extension, ideal-theoretic inertia has
cardinality equal to the canonical ramification index. -/
theorem card_inertia_eq_ramificationIndex_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    [Algebra.IsSeparable
      (base.valuationSubring ⧸ base.maximalIdeal)
      (target.valuationSubring ⧸ target.maximalIdeal)] :
    Nat.card (target.maximalIdeal.toAddSubgroup.inertia G) =
      ramificationIndex base.toDVF target.toDVF := by
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable base target
  let : target.maximalIdeal.LiesOver base.maximalIdeal :=
    maximalIdeal_liesOver base target
  rw [HilbertRamification.Dedekind.dedekindRamification_inertia_card_eq_ramificationIdxIn
    (A := base.valuationSubring) (B := target.valuationSubring)
    base.maximalIdeal target.maximalIdeal G base.maximalIdeal_ne_bot]
  simpa [ramificationIndex] using
    (Ideal.ramificationIdxIn_eq_ramificationIdx
      base.maximalIdeal target.maximalIdeal G).trans
      (Ideal.ramificationIdx'_eq_ramificationIdx
        base.maximalIdeal target.maximalIdeal base.maximalIdeal_ne_bot).symm

end ValuationTheory.DiscreteValuationField.ValuedExtension

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.Conjugation
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Hilbert ramification theory: conjugate prime ideals

This file records the conjugation statement in prime-decomposition theory:
the decomposition group of a conjugate prime ideal is the conjugate subgroup.
-/

noncomputable section

namespace HilbertRamification
namespace Dedekind

open scoped Pointwise

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Decomposition and inertia groups satisfy:
the decomposition group of the conjugate prime `σ P` is the conjugate
subgroup `σ G_P σ⁻¹`. -/
theorem dedekindDecomposition_decompositionGroup_smul_eq_map_conj
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B]
    (σ : G) :
    decompositionGroup (σ • P) G =
      (decompositionGroup P G).map (MulAut.conj σ).toMonoidHom := by
  exact MulAction.stabilizer_smul_eq_stabilizer_map_conj σ P

/-- Prime-decomposition statement:
membership in the inertia group of a conjugate prime ideal.  This is the
inertia-group part of the simultaneous conjugacy used later for Frobenius
classes. -/
theorem mem_inertiaGroup_smul_iff
    {P : Ideal B} {G : Type*} [Group G] [MulSemiringAction G B]
    {σ τ : G} :
    τ ∈ inertiaGroup (σ • P) G ↔
      σ⁻¹ * τ * σ ∈ inertiaGroup P G := by
  rw [mem_inertiaGroup_iff, mem_inertiaGroup_iff]
  constructor
  · intro h x
    have hx := h (σ • x)
    have hx' :
        σ⁻¹ • (τ • (σ • x) - σ • x) ∈ σ⁻¹ • (σ • P) :=
      Ideal.smul_mem_pointwise_smul σ⁻¹ _ _ hx
    simpa [smul_sub, mul_smul, mul_assoc, inv_smul_smul] using hx'
  · intro h x
    have hx := h (σ⁻¹ • x)
    have hx' :
        σ • ((σ⁻¹ * τ * σ) • (σ⁻¹ • x) - σ⁻¹ • x) ∈ σ • P :=
      Ideal.smul_mem_pointwise_smul σ _ _ hx
    simpa [smul_sub, mul_smul, mul_assoc] using hx'

/-- Prime-decomposition statement:
the inertia group of the conjugate prime `σ P` is the conjugate subgroup
`σ I_P σ⁻¹`. -/
theorem dedekindRamification_inertiaGroup_smul_eq_map_conj
    (P : Ideal B) (G : Type*) [Group G] [MulSemiringAction G B]
    (σ : G) :
    inertiaGroup (σ • P) G =
      (inertiaGroup P G).map (MulAut.conj σ).toMonoidHom := by
  ext τ
  rw [mem_inertiaGroup_smul_iff (P := P) (G := G) (σ := σ)]
  rw [Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply]

end Dedekind
end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.FixedFieldTower
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Hilbert ramification theory: decomposition and inertia tower

This file contains the group-theoretic fixed-field part of the tower
`Z_P ⊆ T_P ⊆ L` in prime-decomposition theory.
-/

noncomputable section

namespace HilbertRamification
namespace Dedekind

open Algebra Module

variable {A B K L : Type*}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [Field K] [Field L] [Algebra K L]
variable (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

/-- prime-decomposition theory:
the inertia field, viewed as an intermediate field over the decomposition
field. -/
abbrev inertiaFieldOverDecompositionField
    (P : Ideal B) [MulSemiringAction G B] :
    IntermediateField (decompositionField (K := K) (L := L) G P) L :=
  IntermediateField.extendScalars
    (decompositionField_le_inertiaField (K := K) (L := L) G P)

variable {G}

/-- Elementwise membership in the inertia field viewed over the decomposition
field. -/
@[simp]
theorem mem_inertiaFieldOverDecompositionField_iff
    {P : Ideal B} [MulSemiringAction G B] {x : L} :
    x ∈ inertiaFieldOverDecompositionField (K := K) (L := L) G P ↔
      ∀ σ ∈ inertiaGroup P G, σ • x = x := by
  rw [inertiaFieldOverDecompositionField, IntermediateField.mem_extendScalars,
    mem_inertiaField_iff]

variable (G)

/-- Restricting the inertia field over the decomposition field back to `K`
recovers the inertia field over `K`. -/
@[simp]
theorem inertiaFieldOverDecompositionField_restrictScalars
    (P : Ideal B) [MulSemiringAction G B] :
    (inertiaFieldOverDecompositionField (K := K) (L := L) G P).restrictScalars K =
      inertiaField (K := K) (L := L) G P :=
  rfl

/-- The prime-decomposition tower identity:
identify the decomposition group with `Gal(L/Z_P)`. -/
def dedekindTower_decompositionGroupEquivGalDecompositionField
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    decompositionGroup P G ≃*
      (L ≃ₐ[decompositionField (K := K) (L := L) G P] L) :=
  haveI : Finite (decompositionGroup P G) := inferInstance
  IsGaloisGroup.mulEquivAlgEquiv
    (decompositionGroup P G)
    (decompositionField (K := K) (L := L) G P) L

/-- The equivalence `G_P ≃ Gal(L/Z_P)` acts by the original group action on
elements of `L`. -/
@[simp]
theorem dedekindTower_decompositionGroupEquivGalDecompositionField_apply
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L]
    (σ : decompositionGroup P G) (x : L) :
    dedekindTower_decompositionGroupEquivGalDecompositionField
        (K := K) (L := L) G P σ x =
      (σ : G) • x :=
  rfl

/-- Source fact for the tower `Z_P ⊆ L`: `L` is finite-dimensional over the
decomposition field. -/
theorem dedekindTower_decompositionField_finiteDimensional
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    FiniteDimensional (decompositionField (K := K) (L := L) G P) L := by
  have : Finite (decompositionGroup P G) := inferInstance
  exact
    IsGaloisGroup.finiteDimensional
      (decompositionGroup P G)
      (decompositionField (K := K) (L := L) G P) L

/-- Source fact for the tower `Z_P ⊆ L`: `L/Z_P` is Galois. -/
theorem dedekindTower_decompositionField_isGalois
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    IsGalois (decompositionField (K := K) (L := L) G P) L := by
  have : Finite (decompositionGroup P G) := inferInstance
  exact
    IsGaloisGroup.isGalois
      (decompositionGroup P G)
      (decompositionField (K := K) (L := L) G P) L

/-- prime-decomposition theory:
the inertia subgroup transported to `Gal(L/Z_P)`. -/
abbrev inertiaGroupOverDecompositionField
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    Subgroup (L ≃ₐ[decompositionField (K := K) (L := L) G P] L) :=
  Subgroup.map
    (dedekindTower_decompositionGroupEquivGalDecompositionField
      (K := K) (L := L) G P).toMonoidHom
    ((inertiaGroup P G).subgroupOf (decompositionGroup P G))

variable {G}

/-- Membership in the transported inertia subgroup over the decomposition field. -/
@[simp]
theorem mem_inertiaGroupOverDecompositionField_iff
    {P : Ideal B} [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L]
    {σ : L ≃ₐ[decompositionField (K := K) (L := L) G P] L} :
    σ ∈ inertiaGroupOverDecompositionField (K := K) (L := L) G P ↔
      ∃ τ : (inertiaGroup P G).subgroupOf (decompositionGroup P G),
        dedekindTower_decompositionGroupEquivGalDecompositionField
          (K := K) (L := L) G P (τ : decompositionGroup P G) = σ := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨⟨τ, hτ⟩, rfl⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨(τ : decompositionGroup P G), τ.property, rfl⟩

variable (G)

/-- The transported inertia subgroup is normal in `Gal(L/Z_P)`. -/
instance inertiaGroupOverDecompositionField_normal
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    (inertiaGroupOverDecompositionField (K := K) (L := L) G P).Normal := by
  let e :=
    dedekindTower_decompositionGroupEquivGalDecompositionField
      (K := K) (L := L) G P
  simpa [inertiaGroupOverDecompositionField, e] using
    (Subgroup.Normal.map
      (inertiaSubgroupOfDecomposition_normal P G)
      e.toMonoidHom e.surjective)

/-- A prime-decomposition consequence:
the fixed field of the transported inertia subgroup over `Z_P` is `T_P`. -/
theorem dedekindRamification_inertiaFieldOverDecompositionField_fixedField_eq
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    IntermediateField.fixedField
        (inertiaGroupOverDecompositionField (K := K) (L := L) G P) =
      inertiaFieldOverDecompositionField (K := K) (L := L) G P := by
  ext x
  rw [IntermediateField.mem_fixedField_iff,
    mem_inertiaFieldOverDecompositionField_iff]
  constructor
  · intro hx σ hσ
    let τ : decompositionGroup P G :=
      ⟨σ, Ideal.inertia_le_stabilizer (M := G) P hσ⟩
    have hτ :
        τ ∈ (inertiaGroup P G).subgroupOf (decompositionGroup P G) :=
      hσ
    have hτmap :
        dedekindTower_decompositionGroupEquivGalDecompositionField
            (K := K) (L := L) G P τ ∈
          inertiaGroupOverDecompositionField (K := K) (L := L) G P := by
      exact ⟨τ, hτ, rfl⟩
    simpa [τ] using hx
      (dedekindTower_decompositionGroupEquivGalDecompositionField
        (K := K) (L := L) G P τ) hτmap
  · intro hx σ hσ
    rcases
      (mem_inertiaGroupOverDecompositionField_iff
        (K := K) (L := L) (G := G) (P := P) (σ := σ)).mp hσ with
      ⟨τ, rfl⟩
    simpa using hx ((τ : decompositionGroup P G) : G) τ.property

/-- A prime-decomposition consequence:
`G(L/T_P)` over the decomposition field is the transported inertia subgroup.
-/
theorem dedekindRamification_inertiaFieldOverDecompositionField_fixingSubgroup_eq
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    (inertiaFieldOverDecompositionField (K := K) (L := L) G P).fixingSubgroup =
      inertiaGroupOverDecompositionField (K := K) (L := L) G P := by
  have := dedekindTower_decompositionField_finiteDimensional (K := K) (L := L) G P
  rw [← dedekindRamification_inertiaFieldOverDecompositionField_fixedField_eq
    (K := K) (L := L) G P]
  exact
    IntermediateField.fixingSubgroup_fixedField
      (inertiaGroupOverDecompositionField (K := K) (L := L) G P)

/-- The localization and decomposition comparison:
`T_P/Z_P` is normal, at the fixed-field source level. -/
instance inertiaFieldOverDecompositionField_isGalois
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    IsGalois (decompositionField (K := K) (L := L) G P)
      (inertiaFieldOverDecompositionField (K := K) (L := L) G P) := by
  have := dedekindTower_decompositionField_finiteDimensional (K := K) (L := L) G P
  have := dedekindTower_decompositionField_isGalois (K := K) (L := L) G P
  rw [← dedekindRamification_inertiaFieldOverDecompositionField_fixedField_eq
    (K := K) (L := L) G P]
  infer_instance

/-- The localization and decomposition comparison gives:
`G_P/I_P ≃ Gal(T_P/Z_P)`, the fixed-field quotient form. -/
def dedekindRamification_decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    decompositionGroup P G ⧸
        (inertiaGroup P G).subgroupOf (decompositionGroup P G) ≃*
      (inertiaFieldOverDecompositionField (K := K) (L := L) G P ≃ₐ[
        decompositionField (K := K) (L := L) G P]
        inertiaFieldOverDecompositionField (K := K) (L := L) G P) := by
  haveI := dedekindTower_decompositionField_finiteDimensional (K := K) (L := L) G P
  haveI := dedekindTower_decompositionField_isGalois (K := K) (L := L) G P
  exact
    (QuotientGroup.congr
      ((inertiaGroup P G).subgroupOf (decompositionGroup P G))
      (inertiaGroupOverDecompositionField (K := K) (L := L) G P)
      (dedekindTower_decompositionGroupEquivGalDecompositionField
        (K := K) (L := L) G P)
      rfl).trans
      (by
        rw [← dedekindRamification_inertiaFieldOverDecompositionField_fixedField_eq
          (K := K) (L := L) G P]
        exact
          IsGalois.normalAutEquivQuotient
            (inertiaGroupOverDecompositionField (K := K) (L := L) G P))

/-- A prime-decomposition consequence:
`[T_P : Z_P] = #(G_P / I_P)`. -/
theorem dedekindRamification_inertiaFieldOverDecompositionField_finrank_eq_quotient_card
    (P : Ideal B) [MulSemiringAction G B]
    [Finite G] [IsGaloisGroup G K L] :
    Module.finrank (decompositionField (K := K) (L := L) G P)
        (inertiaFieldOverDecompositionField (K := K) (L := L) G P) =
      Nat.card
        (decompositionGroup P G ⧸
          (inertiaGroup P G).subgroupOf (decompositionGroup P G)) := by
  have := dedekindTower_decompositionField_finiteDimensional (K := K) (L := L) G P
  calc
    Module.finrank (decompositionField (K := K) (L := L) G P)
        (inertiaFieldOverDecompositionField (K := K) (L := L) G P) =
        Nat.card
          (inertiaFieldOverDecompositionField (K := K) (L := L) G P ≃ₐ[
            decompositionField (K := K) (L := L) G P]
            inertiaFieldOverDecompositionField (K := K) (L := L) G P) := by
      rw [← IsGalois.card_aut_eq_finrank]
    _ =
        Nat.card
          (decompositionGroup P G ⧸
            (inertiaGroup P G).subgroupOf (decompositionGroup P G)) := by
      exact
        Nat.card_congr
          (dedekindRamification_decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition
            (K := K) (L := L) G P).symm.toEquiv

/-- The localization and decomposition comparison:
`Gal(T_P/Z_P) ≃ Gal(kappa(P)/kappa(p))`, obtained by composing the
fixed-field quotient identification with the residue exact sequence. -/
def dedekindRamification_galInertiaFieldOverDecompositionEquivResidueGalois
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [MulSemiringAction G B] [SMulCommClass G A B]
    [Finite G] [IsGaloisGroup G K L] [Algebra.IsInvariant A B G] :
    (inertiaFieldOverDecompositionField (K := K) (L := L) G P ≃ₐ[
        decompositionField (K := K) (L := L) G P]
        inertiaFieldOverDecompositionField (K := K) (L := L) G P) ≃*
      (B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P :=
  (dedekindRamification_decompositionQuotientInertiaEquivGalInertiaFieldOverDecomposition
    (K := K) (L := L) G P).symm.trans
    (dedekindRamification_decompositionQuotientInertiaEquivResidueGalois
      (A := A) (B := B) p P G)

/-- The localization and decomposition comparison:
the inertia field proposition, bundled in the field-theoretic form: `T_P/Z_P` is
normal, `Gal(T_P/Z_P)` is the residue Galois group, and `G(L/T_P)=I_P`. -/
theorem dedekindInertiaField_inertiaField_properties
    (p : Ideal A) (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [MulSemiringAction G B] [SMulCommClass G A B]
    [Finite G] [IsGaloisGroup G K L] [Algebra.IsInvariant A B G] :
    IsGalois (decompositionField (K := K) (L := L) G P)
        (inertiaFieldOverDecompositionField (K := K) (L := L) G P) ∧
      Nonempty
        ((inertiaFieldOverDecompositionField (K := K) (L := L) G P ≃ₐ[
            decompositionField (K := K) (L := L) G P]
            inertiaFieldOverDecompositionField (K := K) (L := L) G P) ≃*
          (B ⧸ P) ≃ₐ[A ⧸ p] B ⧸ P) ∧
      fixingSubgroup G
          ((inertiaField (K := K) (L := L) G P : IntermediateField K L) :
            Set L) =
        inertiaGroup P G := by
  exact
    ⟨inferInstance,
      ⟨dedekindRamification_galInertiaFieldOverDecompositionEquivResidueGalois
        (A := A) (B := B) (K := K) (L := L) G p P⟩,
      dedekindRamification_inertiaField_fixingSubgroup_eq (K := K) (L := L) G P⟩

end Dedekind
end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.PrimeContractions
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Hilbert ramification theory: number-field prime contractions

This file specializes the fixed fields `Z_P` and `T_P` to rings of integers
of number fields and defines the contracted primes `p`, `P_Z`, and `P_T`.
-/

noncomputable section

namespace HilbertRamification
namespace Dedekind

open Algebra NumberField
open scoped Pointwise

attribute [local instance] Ideal.Quotient.field

variable {K L : Type*}
variable [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

/-- Number-field ring-of-integers extensions are finite as modules.  Mathlib
keeps the corresponding `Algebra.IsIntegral.finite` conversion out of instance
search, so the HRT number-field layer records the source explicitly. -/
theorem ringOfIntegers_moduleFinite :
    Module.Finite (𝓞 K) (𝓞 L) := by
  exact
    ⟨(isNoetherian_def.mp
      (inferInstance : IsNoetherian (𝓞 K) (𝓞 L)) ⊤)⟩

/-- The contraction of a maximal finite prime of a number-field ring of
integers to a subfield ring of integers is nonzero. -/
theorem ringOfIntegers_under_ne_bot
    {E F : Type*} [Field E] [Field F] [NumberField E] [NumberField F]
    [Algebra E F] (P : Ideal (𝓞 F)) [P.IsMaximal] :
    P.under (𝓞 E) ≠ ⊥ := by
  exact
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := P.under (𝓞 E)) inferInstance
      (RingOfIntegers.not_isField E)

/-- prime-decomposition theory:
`p = P ∩ O_K`, the prime ideal of the base number field below `P`. -/
abbrev basePrime
    (P : Ideal (𝓞 L)) :
    Ideal (𝓞 K) :=
  P.under (𝓞 K)

/-- The contracted base prime is prime. -/
instance basePrime_isPrime
    (P : Ideal (𝓞 L)) [P.IsPrime] :
    (basePrime (K := K) P).IsPrime :=
  inferInstance

/-- The top prime lies over its contraction to the base ring of integers. -/
instance basePrime_liesOver
    (P : Ideal (𝓞 L)) :
    P.LiesOver (basePrime (K := K) P) where
  over := rfl

/-- Prime-decomposition statement:
for a finite prime `P` of `O_L`, its contraction to `O_K` is nonzero. -/
theorem basePrime_ne_bot
    (P : Ideal (𝓞 L)) [P.IsMaximal] :
    basePrime (K := K) P ≠ ⊥ := by
  exact ringOfIntegers_under_ne_bot (E := K) (F := L) P

/-- The prime-decomposition tower identity:
`P_Z = P ∩ O_{Z_P}` for the decomposition field. -/
abbrev decompositionFieldPrime
    (P : Ideal (𝓞 L)) :
    Ideal (𝓞 (decompositionField (K := K) (L := L) G P)) :=
  P.under (𝓞 (decompositionField (K := K) (L := L) G P))

/-- The contracted decomposition-field prime is prime. -/
instance decompositionFieldPrime_isPrime
    (P : Ideal (𝓞 L)) [P.IsPrime] :
    (decompositionFieldPrime (K := K) (L := L) G P).IsPrime :=
  inferInstance

/-- The top prime lies over its contraction to the decomposition field. -/
instance decompositionFieldPrime_liesOver
    (P : Ideal (𝓞 L)) :
    P.LiesOver (decompositionFieldPrime (K := K) (L := L) G P) where
  over := rfl

/-- The decomposition-field contraction lies over the base contraction. -/
instance decompositionFieldPrime_liesOver_basePrime
    (P : Ideal (𝓞 L)) :
    (decompositionFieldPrime (K := K) (L := L) G P).LiesOver
      (basePrime (K := K) P) :=
  Ideal.LiesOver.tower_bot P
    (decompositionFieldPrime (K := K) (L := L) G P)
    (basePrime (K := K) P)

/-- The prime-decomposition tower identity:
the contracted decomposition-field prime `P_Z` is nonzero for a finite prime
`P` of `O_L`. -/
theorem decompositionFieldPrime_ne_bot
    (P : Ideal (𝓞 L)) [P.IsMaximal] :
    decompositionFieldPrime (K := K) (L := L) G P ≠ ⊥ := by
  exact
    ringOfIntegers_under_ne_bot
      (E := decompositionField (K := K) (L := L) G P) (F := L) P

/-- A prime-decomposition consequence:
`P_T = P ∩ O_{T_P}` for the inertia field. -/
abbrev inertiaFieldPrime
    (P : Ideal (𝓞 L)) :
    Ideal (𝓞 (inertiaField (K := K) (L := L) G P)) :=
  P.under (𝓞 (inertiaField (K := K) (L := L) G P))

/-- The contracted inertia-field prime is prime. -/
instance inertiaFieldPrime_isPrime
    (P : Ideal (𝓞 L)) [P.IsPrime] :
    (inertiaFieldPrime (K := K) (L := L) G P).IsPrime :=
  inferInstance

/-- The top prime lies over its contraction to the inertia field. -/
instance inertiaFieldPrime_liesOver
    (P : Ideal (𝓞 L)) :
    P.LiesOver (inertiaFieldPrime (K := K) (L := L) G P) where
  over := rfl

/-- The inertia field has the same underlying field whether viewed over `K`
or over the decomposition field; this instance keeps ring-of-integers
extensions in the tower explicit. -/
instance inertiaField_algebra_decompositionField
    (P : Ideal (𝓞 L)) :
    Algebra (decompositionField (K := K) (L := L) G P)
      (inertiaField (K := K) (L := L) G P) := by
  change
    Algebra (decompositionField (K := K) (L := L) G P)
      (inertiaFieldOverDecompositionField (K := K) (L := L) G P)
  infer_instance

/-- The ring-of-integers tower from the decomposition field through the inertia
field to `L` is scalar-compatible. -/
instance ringOfIntegers_isScalarTower_decomposition_inertia
    (P : Ideal (𝓞 L)) :
    IsScalarTower
      (𝓞 (decompositionField (K := K) (L := L) G P))
      (𝓞 (inertiaField (K := K) (L := L) G P))
      (𝓞 L) := by
  change
    IsScalarTower
      (𝓞 (decompositionField (K := K) (L := L) G P))
      (𝓞 (inertiaFieldOverDecompositionField (K := K) (L := L) G P))
      (𝓞 L)
  infer_instance

/-- The inertia-field contraction lies over the decomposition-field
contraction. -/
instance inertiaFieldPrime_liesOver_decompositionFieldPrime
    (P : Ideal (𝓞 L)) :
    (inertiaFieldPrime (K := K) (L := L) G P).LiesOver
      (decompositionFieldPrime (K := K) (L := L) G P) :=
  Ideal.LiesOver.tower_bot P
    (inertiaFieldPrime (K := K) (L := L) G P)
    (decompositionFieldPrime (K := K) (L := L) G P)

/-- The inertia-field contraction lies over the base contraction. -/
instance inertiaFieldPrime_liesOver_basePrime
    (P : Ideal (𝓞 L)) :
    (inertiaFieldPrime (K := K) (L := L) G P).LiesOver
      (basePrime (K := K) P) :=
  Ideal.LiesOver.tower_bot P
    (inertiaFieldPrime (K := K) (L := L) G P)
    (basePrime (K := K) P)

/-- A prime-decomposition consequence:
the contracted inertia-field prime `P_T` is nonzero for a finite prime `P` of
`O_L`. -/
theorem inertiaFieldPrime_ne_bot
    (P : Ideal (𝓞 L)) [P.IsMaximal] :
    inertiaFieldPrime (K := K) (L := L) G P ≠ ⊥ := by
  exact
    ringOfIntegers_under_ne_bot
      (E := inertiaField (K := K) (L := L) G P) (F := L) P

end Dedekind
end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.NumberFieldPrimes
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Hilbert ramification theory: number-field prime ideals in the fixed fields

This file proves the ramification and inertia invariant statements for the
contracted primes `P_Z` and `P_T` appearing in
the decomposition and inertia fixed-field tower.
-/

noncomputable section

namespace HilbertRamification
namespace Dedekind

open Algebra NumberField
open scoped Pointwise

attribute [local instance] Ideal.Quotient.field

variable {K L : Type*}
variable [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

/-- The prime-decomposition tower identity:
`P` is the only prime of `O_L` above `P_Z`. -/
theorem dedekindTower_decompositionFieldPrime_primesOver_ncard_eq_one
    (P : Ideal (𝓞 L)) [P.IsPrime]
    [Finite G] [IsGaloisGroup G K L] :
    ((decompositionFieldPrime (K := K) (L := L) G P).primesOver (𝓞 L)).ncard =
      1 := by
  let :
      IsGaloisGroup (decompositionGroup P G)
        (decompositionField (K := K) (L := L) G P) L :=
    IsGaloisGroup.subgroup G K L (decompositionGroup P G)
  let :
      IsGaloisGroup (decompositionGroup P G)
        (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (decompositionGroup P G)
      (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L)
      (decompositionField (K := K) (L := L) G P) L
  have horbit :
      MulAction.orbit (decompositionGroup P G) P =
        (decompositionFieldPrime (K := K) (L := L) G P).primesOver (𝓞 L) := by
    exact
      IsInvariant.orbit_eq_primesOver
        (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L)
        (decompositionGroup P G)
        (decompositionFieldPrime (K := K) (L := L) G P) P
  rw [← horbit]
  exact dedekindTower_decompositionGroup_orbit_ncard_eq_one P G

/-- The prime-decomposition tower identity:
over the decomposition field, the local product `e(P/P_Z) * f(P/P_Z)`
equals the original product `e(P/p) * f(P/p)`.  This is the exact
`e' f' = e f` product comparison in the prime-decomposition proof. -/
theorem dedekindTower_decompositionFieldPrime_product_eq_base_product
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L] :
    Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) P *
        P.inertiaDeg
          (𝓞 (decompositionField (K := K) (L := L) G P)) =
      Ideal.ramificationIdx' (basePrime (K := K) P) P *
        P.inertiaDeg (𝓞 K) := by
  let :
      IsGaloisGroup (decompositionGroup P G)
        (decompositionField (K := K) (L := L) G P) L :=
    IsGaloisGroup.subgroup G K L (decompositionGroup P G)
  let :
      IsGaloisGroup (decompositionGroup P G)
        (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (decompositionGroup P G)
      (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L)
      (decompositionField (K := K) (L := L) G P) L
  have :
      Module.Finite
        (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L) :=
    ringOfIntegers_moduleFinite
      (K := decompositionField (K := K) (L := L) G P) (L := L)
  have : Module.Finite (𝓞 K) (𝓞 L) :=
    ringOfIntegers_moduleFinite (K := K) (L := L)
  have htop :
      Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) P *
          P.inertiaDeg
            (𝓞 (decompositionField (K := K) (L := L) G P)) =
        Nat.card (decompositionGroup P G) := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx
      (decompositionFieldPrime (K := K) (L := L) G P) P
      (decompositionFieldPrime_ne_bot (K := K) (L := L) G P)]
    exact
      dedekindTower_ramificationIdx_mul_inertiaDeg_eq_card_of_nonsplit
        (A := 𝓞 (decompositionField (K := K) (L := L) G P))
        (B := 𝓞 L)
        (p := decompositionFieldPrime (K := K) (L := L) G P)
        (P := P)
        (decompositionFieldPrime_ne_bot (K := K) (L := L) G P)
        (decompositionGroup P G)
        (dedekindTower_decompositionFieldPrime_primesOver_ncard_eq_one
          (K := K) (L := L) G P)
  have hbase :
      Nat.card (decompositionGroup P G) =
        Ideal.ramificationIdx' (basePrime (K := K) P) P *
          P.inertiaDeg (𝓞 K) := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx
      (basePrime (K := K) P) P (basePrime_ne_bot (K := K) P)]
    exact
      dedekindTower_decomposition_card_eq_ramificationIdx_mul_inertiaDeg
        (A := 𝓞 K) (B := 𝓞 L)
        (basePrime (K := K) P) (basePrime_ne_bot (K := K) P) P G
  exact htop.trans hbase

/-- The prime-decomposition tower identity:
for the decomposition field prime `P_Z`, the top extension has the original
ramification index and inertia degree, while `P_Z/p` has both invariants
equal to `1`. -/
theorem dedekindTower_decompositionFieldPrime_tower_invariants
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L] :
    Ideal.ramificationIdx' (basePrime (K := K) P) (decompositionFieldPrime (K := K) (L := L) G P) = 1 ∧
      (decompositionFieldPrime (K := K) (L := L) G P).inertiaDeg
          (𝓞 K) = 1 ∧
      Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) P =
        Ideal.ramificationIdx' (basePrime (K := K) P) P ∧
      P.inertiaDeg (𝓞 (decompositionField (K := K) (L := L) G P)) =
        P.inertiaDeg (𝓞 K) := by
  have :
      Module.Finite
        (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L) :=
    ringOfIntegers_moduleFinite
      (K := decompositionField (K := K) (L := L) G P) (L := L)
  have hPZ_ne :
      Ideal.map
          (algebraMap
            (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L))
          (decompositionFieldPrime (K := K) (L := L) G P) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot
      (decompositionFieldPrime_ne_bot (K := K) (L := L) G P)
  have hp_ne :
      Ideal.map (algebraMap (𝓞 K) (𝓞 L))
          (basePrime (K := K) P) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (basePrime_ne_bot (K := K) P)
  have hPZ_le :
      Ideal.map
          (algebraMap
            (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L))
          (decompositionFieldPrime (K := K) (L := L) G P) ≤ P := by
    rw [decompositionFieldPrime, Ideal.under_def]
    exact Ideal.map_comap_le
  exact
    dedekindTower_ideal_tower_invariants_of_top_product
      (A := 𝓞 K)
      (B := 𝓞 (decompositionField (K := K) (L := L) G P))
      (C := 𝓞 L)
      (p := basePrime (K := K) P)
      (P := decompositionFieldPrime (K := K) (L := L) G P)
      (Q := P)
      hPZ_ne hp_ne hPZ_le
      (dedekindTower_decompositionFieldPrime_product_eq_base_product
        (K := K) (L := L) G P)

/-- A prime-decomposition consequence:
`P` is the only prime of `O_L` above `P_T`. -/
theorem dedekindRamification_inertiaFieldPrime_primesOver_ncard_eq_one
    (P : Ideal (𝓞 L)) [P.IsPrime]
    [Finite G] [IsGaloisGroup G K L] :
    ((inertiaFieldPrime (K := K) (L := L) G P).primesOver (𝓞 L)).ncard =
      1 := by
  let :
      IsGaloisGroup (inertiaGroup P G)
        (inertiaField (K := K) (L := L) G P) L :=
    IsGaloisGroup.subgroup G K L (inertiaGroup P G)
  let :
      IsGaloisGroup (inertiaGroup P G)
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (inertiaGroup P G)
      (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L)
      (inertiaField (K := K) (L := L) G P) L
  have horbit :
      MulAction.orbit (inertiaGroup P G) P =
        (inertiaFieldPrime (K := K) (L := L) G P).primesOver (𝓞 L) := by
    exact
      IsInvariant.orbit_eq_primesOver
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L)
        (inertiaGroup P G)
        (inertiaFieldPrime (K := K) (L := L) G P) P
  rw [← horbit]
  exact dedekindRamification_inertiaGroup_orbit_ncard_eq_one P G

/-- A prime-decomposition consequence:
over the inertia field, the local product `e(P/P_T) * f(P/P_T)` equals the
original ramification index `e(P/p)` when the residue extension is separable.
-/
theorem dedekindRamification_inertiaFieldPrime_product_eq_base_ramificationIdx
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Ideal.ramificationIdx' (inertiaFieldPrime (K := K) (L := L) G P) P *
        P.inertiaDeg
          (𝓞 (inertiaField (K := K) (L := L) G P)) =
      Ideal.ramificationIdx' (basePrime (K := K) P) P := by
  let :
      IsGaloisGroup (inertiaGroup P G)
        (inertiaField (K := K) (L := L) G P) L :=
    IsGaloisGroup.subgroup G K L (inertiaGroup P G)
  let :
      IsGaloisGroup (inertiaGroup P G)
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (inertiaGroup P G)
      (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L)
      (inertiaField (K := K) (L := L) G P) L
  have :
      Module.Finite
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    ringOfIntegers_moduleFinite
      (K := inertiaField (K := K) (L := L) G P) (L := L)
  have : Module.Finite (𝓞 K) (𝓞 L) :=
    ringOfIntegers_moduleFinite (K := K) (L := L)
  have htop :
      Ideal.ramificationIdx' (inertiaFieldPrime (K := K) (L := L) G P) P *
          P.inertiaDeg
            (𝓞 (inertiaField (K := K) (L := L) G P)) =
        Nat.card (inertiaGroup P G) := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx
      (inertiaFieldPrime (K := K) (L := L) G P) P
      (inertiaFieldPrime_ne_bot (K := K) (L := L) G P)]
    exact
      dedekindTower_ramificationIdx_mul_inertiaDeg_eq_card_of_nonsplit
        (A := 𝓞 (inertiaField (K := K) (L := L) G P))
        (B := 𝓞 L)
        (p := inertiaFieldPrime (K := K) (L := L) G P)
        (P := P)
        (inertiaFieldPrime_ne_bot (K := K) (L := L) G P)
        (inertiaGroup P G)
        (dedekindRamification_inertiaFieldPrime_primesOver_ncard_eq_one
          (K := K) (L := L) G P)
  have hbase :
      Nat.card (inertiaGroup P G) =
        Ideal.ramificationIdx' (basePrime (K := K) P) P := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx
      (basePrime (K := K) P) P (basePrime_ne_bot (K := K) P)]
    exact
      inertia_card_eq_ramificationIdx
        (A := 𝓞 K) (B := 𝓞 L)
        (basePrime (K := K) P) P G (basePrime_ne_bot (K := K) P)
  exact htop.trans hbase

omit [NumberField K] [NumberField L] in
/-- A prime-decomposition consequence:
the residue extension for `P/P_T` is separable whenever the original residue
extension `kappa(P)/kappa(p)` is separable. -/
theorem dedekindRamification_inertiaFieldPrime_residue_isSeparable
    (P : Ideal (𝓞 L)) [P.IsMaximal]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Algebra.IsSeparable
      ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
        inertiaFieldPrime (K := K) (L := L) G P)
      ((𝓞 L) ⧸ P) := by
  have hKT :=
    (inertiaFieldPrime (K := K) (L := L) G P).over_def
      (basePrime (K := K) P)
  have hTL :=
    P.over_def (inertiaFieldPrime (K := K) (L := L) G P)
  have hKL :=
    P.over_def (basePrime (K := K) P)
  let :
      Algebra ((𝓞 K) ⧸ basePrime (K := K) P)
        ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
          inertiaFieldPrime (K := K) (L := L) G P) :=
    Ideal.Quotient.algebraQuotientOfLEComap hKT.le
  let :
      Algebra
        ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
          inertiaFieldPrime (K := K) (L := L) G P)
        ((𝓞 L) ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap hTL.le
  let :
      Algebra ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap hKL.le
  let :
      IsScalarTower
        ((𝓞 K) ⧸ basePrime (K := K) P)
        ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
          inertiaFieldPrime (K := K) (L := L) G P)
        ((𝓞 L) ⧸ P) :=
    IsScalarTower.of_algebraMap_eq <| by
      rintro ⟨x⟩
      exact
        congr_arg _
          (IsScalarTower.algebraMap_apply
            (𝓞 K) (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) x)
  exact
    Algebra.isSeparable_tower_top_of_isSeparable
      ((𝓞 K) ⧸ basePrime (K := K) P)
      ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
        inertiaFieldPrime (K := K) (L := L) G P)
      ((𝓞 L) ⧸ P)

/-- A prime-decomposition consequence:
`P/P_T` has residue degree one. -/
theorem dedekindRamification_inertiaFieldPrime_inertiaDeg_eq_one
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    P.inertiaDeg (𝓞 (inertiaField (K := K) (L := L) G P)) = 1 := by
  let :
      IsGaloisGroup (inertiaGroup P G)
        (inertiaField (K := K) (L := L) G P) L :=
    IsGaloisGroup.subgroup G K L (inertiaGroup P G)
  let :
      IsGaloisGroup (inertiaGroup P G)
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (inertiaGroup P G)
      (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L)
      (inertiaField (K := K) (L := L) G P) L
  have :
      Module.Finite
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    ringOfIntegers_moduleFinite
      (K := inertiaField (K := K) (L := L) G P) (L := L)
  have :
      Algebra.IsSeparable
        ((𝓞 (inertiaField (K := K) (L := L) G P)) ⧸
          inertiaFieldPrime (K := K) (L := L) G P)
        ((𝓞 L) ⧸ P) :=
    dedekindRamification_inertiaFieldPrime_residue_isSeparable (K := K) (L := L) G P
  have hquot :
      Nat.card
          (decompositionGroup P (inertiaGroup P G) ⧸
            (inertiaGroup P (inertiaGroup P G)).subgroupOf
              (decompositionGroup P (inertiaGroup P G))) =
        P.inertiaDeg (𝓞 (inertiaField (K := K) (L := L) G P)) := by
    exact
      dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
        (A := 𝓞 (inertiaField (K := K) (L := L) G P)) (B := 𝓞 L)
        (inertiaFieldPrime (K := K) (L := L) G P) P (inertiaGroup P G)
  have hsubtop :
      (inertiaGroup P (inertiaGroup P G)).subgroupOf
          (decompositionGroup P (inertiaGroup P G)) = ⊤ := by
    rw [dedekindRamification_inertiaGroup_inertiaGroup_eq_top (B := 𝓞 L) P G,
      dedekindRamification_inertiaGroup_decompositionGroup_eq_top (B := 𝓞 L) P G,
      Subgroup.top_subgroupOf]
  have hquot_one :
      Nat.card
          (decompositionGroup P (inertiaGroup P G) ⧸
            (inertiaGroup P (inertiaGroup P G)).subgroupOf
              (decompositionGroup P (inertiaGroup P G))) = 1 := by
    rw [hsubtop]
    exact
      Nat.card_eq_one_iff_unique.mpr
        ⟨QuotientGroup.subsingleton_quotient_top, ⟨1⟩⟩
  exact hquot.symm.trans hquot_one

/-- Ramification over the inertia field:
over the inertia field, `P` has ramification index `e` and residue degree `1`.
-/
theorem dedekindRamification_inertiaFieldPrime_top_invariants
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Ideal.ramificationIdx' (inertiaFieldPrime (K := K) (L := L) G P) P =
        Ideal.ramificationIdx' (basePrime (K := K) P) P ∧
      P.inertiaDeg (𝓞 (inertiaField (K := K) (L := L) G P)) = 1 := by
  have hf :
      P.inertiaDeg (𝓞 (inertiaField (K := K) (L := L) G P)) = 1 :=
    dedekindRamification_inertiaFieldPrime_inertiaDeg_eq_one (K := K) (L := L) G P
  refine ⟨?_, hf⟩
  have hprod :=
    dedekindRamification_inertiaFieldPrime_product_eq_base_ramificationIdx
      (K := K) (L := L) G P
  rwa [hf, mul_one] at hprod

/-- Ramification between the decomposition and inertia fields:
between the decomposition field and inertia field, `P_T/P_Z` has
ramification index `1` and residue degree `f`. -/
theorem dedekindRamification_inertiaFieldPrime_middle_invariants
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) (inertiaFieldPrime (K := K) (L := L) G P) = 1 ∧
      (inertiaFieldPrime (K := K) (L := L) G P).inertiaDeg
          (𝓞 (decompositionField (K := K) (L := L) G P)) =
        P.inertiaDeg (𝓞 K) := by
  have :
      Module.Finite
        (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L) :=
    ringOfIntegers_moduleFinite
      (K := inertiaField (K := K) (L := L) G P) (L := L)
  have hPT_ne :
      Ideal.map
          (algebraMap
            (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L))
          (inertiaFieldPrime (K := K) (L := L) G P) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot
      (inertiaFieldPrime_ne_bot (K := K) (L := L) G P)
  have hPZ_ne :
      Ideal.map
          (algebraMap
            (𝓞 (decompositionField (K := K) (L := L) G P)) (𝓞 L))
          (decompositionFieldPrime (K := K) (L := L) G P) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot
      (decompositionFieldPrime_ne_bot (K := K) (L := L) G P)
  have hPT_le :
      Ideal.map
          (algebraMap
            (𝓞 (inertiaField (K := K) (L := L) G P)) (𝓞 L))
          (inertiaFieldPrime (K := K) (L := L) G P) ≤ P := by
    rw [inertiaFieldPrime, Ideal.under_def]
    exact Ideal.map_comap_le
  have htop :=
    dedekindRamification_inertiaFieldPrime_top_invariants (K := K) (L := L) G P
  have hdecomposition :=
    dedekindTower_decompositionFieldPrime_tower_invariants
      (K := K) (L := L) G P
  have heTop :
      Ideal.ramificationIdx' (inertiaFieldPrime (K := K) (L := L) G P) P =
        Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) P :=
    htop.1.trans hdecomposition.2.2.1.symm
  have hmiddle :
      Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) (inertiaFieldPrime (K := K) (L := L) G P) = 1 ∧
        (inertiaFieldPrime (K := K) (L := L) G P).inertiaDeg
            (𝓞 (decompositionField (K := K) (L := L) G P)) =
          P.inertiaDeg
            (𝓞 (decompositionField (K := K) (L := L) G P)) :=
    dedekindRamification_ideal_tower_middle_invariants_of_top_invariants
      (A := 𝓞 (decompositionField (K := K) (L := L) G P))
      (B := 𝓞 (inertiaField (K := K) (L := L) G P))
      (C := 𝓞 L)
      (p := decompositionFieldPrime (K := K) (L := L) G P)
      (P := inertiaFieldPrime (K := K) (L := L) G P)
      (Q := P)
      hPT_ne hPZ_ne hPT_le heTop htop.2
  exact ⟨hmiddle.1, hmiddle.2.trans hdecomposition.2.2.2⟩

/-- A prime-decomposition consequence:
`[L : T_P] = e`. -/
theorem dedekindRamification_inertiaField_finrank_eq_base_ramificationIdx
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Module.finrank (inertiaField (K := K) (L := L) G P) L =
      P.ramificationIdx (𝓞 K) := by
  calc
    Module.finrank (inertiaField (K := K) (L := L) G P) L =
        Nat.card (inertiaGroup P G) :=
      dedekindRamification_inertiaField_finrank_eq_inertia_card
        (K := K) (L := L) G P
    _ =
        P.ramificationIdx (𝓞 K) := by
      exact
        inertia_card_eq_ramificationIdx
          (A := 𝓞 K) (B := 𝓞 L)
          (basePrime (K := K) P) P G (basePrime_ne_bot (K := K) P)

/-- A prime-decomposition consequence:
`[T_P : Z_P] = f`. -/
theorem dedekindRamification_inertiaFieldOverDecompositionField_finrank_eq_base_inertiaDeg
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Module.finrank (decompositionField (K := K) (L := L) G P)
        (inertiaFieldOverDecompositionField (K := K) (L := L) G P) =
      P.inertiaDeg (𝓞 K) := by
  calc
    Module.finrank (decompositionField (K := K) (L := L) G P)
        (inertiaFieldOverDecompositionField (K := K) (L := L) G P) =
        Nat.card
          (decompositionGroup P G ⧸
            (inertiaGroup P G).subgroupOf (decompositionGroup P G)) :=
      dedekindRamification_inertiaFieldOverDecompositionField_finrank_eq_quotient_card
        (K := K) (L := L) G P
    _ =
        P.inertiaDeg (𝓞 K) := by
      exact
        dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
          (A := 𝓞 K) (B := 𝓞 L) (basePrime (K := K) P) P G

/-- Degree and cardinality relations in the fixed-field tower:
`#I_P = [L:T_P] = e` and `#(G_P/I_P) = [T_P:Z_P] = f`. -/
theorem dedekindRamification_inertiaField_degree_cardinalities
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Nat.card (inertiaGroup P G) =
        P.ramificationIdx (𝓞 K) ∧
      Module.finrank (inertiaField (K := K) (L := L) G P) L =
        P.ramificationIdx (𝓞 K) ∧
      Nat.card
          (decompositionGroup P G ⧸
            (inertiaGroup P G).subgroupOf (decompositionGroup P G)) =
        P.inertiaDeg (𝓞 K) ∧
      Module.finrank (decompositionField (K := K) (L := L) G P)
          (inertiaFieldOverDecompositionField (K := K) (L := L) G P) =
        P.inertiaDeg (𝓞 K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      inertia_card_eq_ramificationIdx
        (A := 𝓞 K) (B := 𝓞 L)
        (basePrime (K := K) P) P G (basePrime_ne_bot (K := K) P)
  · exact
      dedekindRamification_inertiaField_finrank_eq_base_ramificationIdx
        (K := K) (L := L) G P
  · exact
      dedekindRamification_decompositionQuotientInertia_card_eq_inertiaDeg
        (A := 𝓞 K) (B := 𝓞 L) (basePrime (K := K) P) P G
  · exact
      dedekindRamification_inertiaFieldOverDecompositionField_finrank_eq_base_inertiaDeg
        (K := K) (L := L) G P

/-- Ramification and residue degrees in the ideal-level fixed-field tower:
`Z_P -> T_P -> L` has ramification indices `1, e` and residue degrees
`f, 1`. -/
theorem dedekindRamification_inertiaFieldPrime_tower_invariants
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    Ideal.ramificationIdx' (inertiaFieldPrime (K := K) (L := L) G P) P =
        Ideal.ramificationIdx' (basePrime (K := K) P) P ∧
      P.inertiaDeg (𝓞 (inertiaField (K := K) (L := L) G P)) = 1 ∧
      Ideal.ramificationIdx' (decompositionFieldPrime (K := K) (L := L) G P) (inertiaFieldPrime (K := K) (L := L) G P) = 1 ∧
      (inertiaFieldPrime (K := K) (L := L) G P).inertiaDeg
          (𝓞 (decompositionField (K := K) (L := L) G P)) =
        P.inertiaDeg (𝓞 K) := by
  have htop :=
    dedekindRamification_inertiaFieldPrime_top_invariants (K := K) (L := L) G P
  have hmiddle :=
    dedekindRamification_inertiaFieldPrime_middle_invariants (K := K) (L := L) G P
  exact ⟨htop.1, htop.2, hmiddle.1, hmiddle.2⟩

omit [SMulCommClass G K L] in
/-- A trivial-inertia special case:
under the separable residue hypothesis, `I_P = 1` if and only if `P` is
unramified over `O_K`. -/
theorem inertiaGroup_eq_bot_iff_isUnramifiedAt
    {P : Ideal (𝓞 L)} [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    inertiaGroup P G = ⊥ ↔ Algebra.IsUnramifiedAt (𝓞 K) P := by
  have hunram :
      Algebra.IsUnramifiedAt (𝓞 K) P ↔
        P.ramificationIdx (𝓞 K) = 1 :=
    (Ideal.ramificationIdx_eq_one_iff (q := P) (R := 𝓞 K)).symm
  have hram :
      inertiaGroup P G = ⊥ ↔
        P.ramificationIdx (𝓞 K) = 1 := by
    rw [← Subgroup.card_eq_one,
      inertia_card_eq_ramificationIdx
      (A := 𝓞 K) (B := 𝓞 L)
      (basePrime (K := K) P) P G (basePrime_ne_bot (K := K) P)]
  exact hram.trans hunram.symm

/-- A trivial-inertia special case:
under the separable residue hypothesis, `T_P = L` if and only if `P` is
unramified over `O_K`. -/
theorem dedekindRamification_inertiaField_eq_top_iff_isUnramifiedAt
    {P : Ideal (𝓞 L)} [P.IsPrime] [P.IsMaximal]
    [Finite G] [IsGaloisGroup G K L]
    [Algebra.IsSeparable ((𝓞 K) ⧸ basePrime (K := K) P) ((𝓞 L) ⧸ P)] :
    inertiaField (K := K) (L := L) G P = ⊤ ↔
      Algebra.IsUnramifiedAt (𝓞 K) P :=
  (dedekindRamification_inertiaField_eq_top_iff_inertiaGroup_eq_bot
    (K := K) (L := L) (G := G) (P := P)).trans
    (inertiaGroup_eq_bot_iff_isUnramifiedAt
      (K := K) (L := L) (G := G) (P := P))

end Dedekind
end HilbertRamification

end

end
