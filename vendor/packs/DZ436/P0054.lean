-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public section

-- Begin source: GaloisCohomology.Kummer.Concrete.GaloisCohomology
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Galois cohomology for Kummer theory

Hilbert 90 and multiplicative cocycle statements used by the concrete Kummer correspondence.
-/

namespace KummerTheory

open groupCohomology

section NoetherHilbert90

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable {f : Gal(L/K) → Lˣ}

/-- Rearranged unit-valued form of Noether's Hilbert theorem 90. -/
theorem noetherHilbert90_exists_mul (hf : IsMulCocycle₁ f) :
    ∃ β : Lˣ, ∀ σ : Gal(L/K), σ • β = f σ * β := by
  rcases
      groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf with
    ⟨β, hβ⟩
  refine ⟨β, ?_⟩
  intro σ
  rw [← hβ σ]
  exact (div_mul_cancel (σ • β) β).symm

/-- Field-valued version of Noether's Hilbert theorem 90. -/
theorem noetherHilbert90_exists_nonzero_div (hf : IsMulCocycle₁ f) :
    ∃ β : L, β ≠ 0 ∧ ∀ σ : Gal(L/K), σ β / β = f σ := by
  rcases
      groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf with
    ⟨β, hβ⟩
  refine ⟨β, Units.ne_zero β, ?_⟩
  intro σ
  simpa using congrArg Units.val (hβ σ)

/-- Rearranged field-valued form of Noether's Hilbert theorem 90. -/
theorem noetherHilbert90_exists_nonzero_mul (hf : IsMulCocycle₁ f) :
    ∃ β : L, β ≠ 0 ∧ ∀ σ : Gal(L/K), σ β = f σ * β := by
  rcases noetherHilbert90_exists_nonzero_div (K := K) (L := L) hf with ⟨β, hβ0, hβ⟩
  refine ⟨β, hβ0, ?_⟩
  intro σ
  have h := hβ σ
  rw [div_eq_iff hβ0] at h
  exact h

end NoetherHilbert90

section CyclicHilbert90

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable [IsGalois K L]

/-- Cyclic Hilbert theorem 90: a norm-one element in a cyclic extension is `y / σ(y)`. -/
theorem cyclicHilbert90_exists_div_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {x : L}
    (hx : Algebra.norm K x = 1) :
    ∃ y : Lˣ, ↑y / g ↑y = x := by
  let : IsCyclic (Gal(L/K)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg⟩
  exact groupCohomology.exists_div_of_norm_eq_one hg hx

/-- Field-valued version of Cyclic Hilbert theorem 90. -/
theorem cyclicHilbert90_exists_nonzero_div_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {x : L}
    (hx : Algebra.norm K x = 1) :
    ∃ y : L, y ≠ 0 ∧ y / g y = x := by
  let : IsCyclic (Gal(L/K)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg⟩
  rcases groupCohomology.exists_div_of_norm_eq_one (K := K) (L := L) hg hx with ⟨y, hy⟩
  exact ⟨y, Units.ne_zero y, hy⟩

/-- The `β^{σ-1}` orientation of Hilbert 90.  Mathlib's
standard endpoint uses `β / σ(β)`; applying it to the inverse generator
gives the ambient-power quotient `σ(β) / β` for the specified generator. -/
theorem cyclicHilbert90_exists_gal_div_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {x : L}
    (hx : Algebra.norm K x = 1) :
    ∃ y : Lˣ, g (y : L) / y = x := by
  let : IsCyclic (Gal(L/K)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg⟩
  have hg_inv : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g⁻¹ := by
    intro σ
    rw [Subgroup.zpowers_inv]
    exact hg σ
  rcases groupCohomology.exists_div_of_norm_eq_one
      (K := K) (L := L) (g := g⁻¹) hg_inv hx with ⟨z, hz⟩
  refine ⟨g⁻¹ • z, ?_⟩
  simpa using hz

/-- Unit-valued version of Cyclic Hilbert theorem 90. -/
theorem cyclicHilbert90_exists_unit_div_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {x : Lˣ}
    (hx : Algebra.norm K (x : L) = 1) :
    ∃ y : Lˣ, x = y / (g • y) := by
  let : IsCyclic (Gal(L/K)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg⟩
  rcases groupCohomology.exists_div_of_norm_eq_one (K := K) (L := L) hg hx with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  ext
  simpa using hy.symm

/-- Rearranged unit-valued version of Cyclic Hilbert theorem 90. -/
theorem cyclicHilbert90_exists_unit_mul_gal_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {x : Lˣ}
    (hx : Algebra.norm K (x : L) = 1) :
    ∃ y : Lˣ, x * (g • y) = y := by
  rcases cyclicHilbert90_exists_unit_div_of_norm_eq_one (K := K) (L := L) hg hx with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  rw [hy]
  exact div_mul_cancel y (g • y)

end CyclicHilbert90

section IntegralHilbert90

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable [IsGalois K L]
variable {A B : Type*} [CommRing A] [CommRing B]
variable [Algebra A B] [Algebra A L] [Algebra A K] [Algebra B L]
variable [IsScalarTower A B L] [IsScalarTower A K L] [IsFractionRing A K]
variable [IsDomain A] [IsIntegralClosure B A L]

/-- Integral Hilbert 90 for a cyclic Galois extension. -/
theorem cyclicHilbert90_exists_mul_galRestrict_of_norm_eq_one
    {g : Gal(L/K)} (hg : ∀ σ : Gal(L/K), σ ∈ Subgroup.zpowers g) {η : B}
    (hη : Algebra.norm K ((algebraMap B L) η) = 1) :
    ∃ ε : B, ε ≠ 0 ∧ η * ((galRestrict A K L B) g) ε = ε := by
  let : IsCyclic (Gal(L/K)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg⟩
  exact groupCohomology.exists_mul_galRestrict_of_norm_eq_one hg hη

end IntegralHilbert90

end KummerTheory

end

-- Begin source: GaloisCohomology.Kummer.Concrete.RootCharacters
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Root characters for Kummer theory

Support API for root-quotient constructions in concrete Kummer extensions.
-/

namespace KummerTheory

open groupCohomology

section RootQuotientPrelim

variable {L : Type*} [Field L]

/-- Two unit roots with the same `n`-th power differ by an `n`-th root of unity. -/
theorem div_pow_eq_one_of_pow_eq_pow
    {n : ℕ} {u v : Lˣ} (h : u ^ n = v ^ n) :
    (u / v) ^ n = 1 := by
  rw [div_pow, h]
  exact div_self' (v ^ n)

end RootQuotientPrelim

section TorsionSubgroups

variable (L : Type*) [Field L]

/-- The subgroup of units whose `n`-th power is `1`. -/
def nthRootsSubgroup (n : ℕ) : Subgroup Lˣ where
  carrier := {u | u ^ n = 1}
  one_mem' := by
    simp
  mul_mem' := by
    intro u v hu hv
    change (u * v) ^ n = 1
    rw [mul_pow, hu, hv, one_mul]
  inv_mem' := by
    intro u hu
    change u⁻¹ ^ n = 1
    rw [inv_pow, hu, inv_one]

/-- Membership in the roots subgroup is equivalent to satisfying the `n`th-root equation. -/
@[simp] theorem mem_nthRootsSubgroup_iff {n : ℕ} {u : Lˣ} :
    u ∈ nthRootsSubgroup L n ↔ u ^ n = 1 :=
  Iff.rfl

/-- If two units have the same `n`-th power, then their quotient lies in `μₙ(L)`. -/
theorem div_mem_nthRootsSubgroup_of_pow_eq_pow
    {n : ℕ} {u v : Lˣ} (h : u ^ n = v ^ n) :
    u / v ∈ nthRootsSubgroup L n := by
  rw [mem_nthRootsSubgroup_iff]
  exact div_pow_eq_one_of_pow_eq_pow (n := n) h

/-- Galois automorphisms preserve the subgroup of `n`-torsion units. -/
theorem smul_mem_nthRootsSubgroup
    {K : Type*} [Field K] [Algebra K L]
    (n : ℕ) (σ : Gal(L/K)) {u : Lˣ}
    (hu : u ∈ nthRootsSubgroup L n) :
    σ • u ∈ nthRootsSubgroup L n := by
  rw [mem_nthRootsSubgroup_iff] at hu ⊢
  calc
    (σ • u) ^ n = σ • (u ^ n) := by
      exact (map_pow (MulDistribMulAction.toMonoidHom Lˣ σ) u n).symm
    _ = 1 := by simp [hu]

end TorsionSubgroups

section RootQuotients

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The basic root-quotient attached to a unit `β` and a Galois automorphism `σ`. -/
def rootQuotient (β : Lˣ) (σ : Gal(L/K)) : Lˣ :=
  σ • β / β

/-- The root-quotient attached to the identity automorphism is trivial. -/
@[simp] theorem rootQuotient_one (β : Lˣ) :
    rootQuotient (K := K) (L := L) β 1 = 1 := by
  simp [rootQuotient]

/-- Multiplying the root-quotient by the chosen root recovers its Galois transform. -/
@[simp] theorem rootQuotient_mul_right (β : Lˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) β σ * β = σ • β := by
  simp [rootQuotient]

/-- Base-field units have trivial root-quotient. -/
@[simp] theorem rootQuotient_algebraMap_unit (u : Kˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) (Units.map (algebraMap K L).toMonoidHom u) σ = 1 := by
  unfold rootQuotient
  ext
  simp

/-- The root-quotient attached to a product is the product of the root-quotients. -/
theorem rootQuotient_mul_root (u v : Lˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) (u * v) σ =
      rootQuotient (K := K) (L := L) u σ *
        rootQuotient (K := K) (L := L) v σ := by
  simp [rootQuotient, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- The root-quotient is trivial exactly when the chosen root is fixed by `σ`. -/
theorem rootQuotient_eq_one_iff (β : Lˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) β σ = 1 ↔ σ • β = β := by
  unfold rootQuotient
  exact div_eq_one

/-- The root-quotient construction satisfies the multiplicative cocycle identity. -/
theorem rootQuotient_mul (β : Lˣ) (σ τ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) β (σ * τ) =
      σ • rootQuotient (K := K) (L := L) β τ *
        rootQuotient (K := K) (L := L) β σ := by
  rw [rootQuotient]
  rw [mul_smul]
  simp [rootQuotient, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- Reformulation: `σ ↦ σ(β) / β` is a multiplicative `1`-cocycle. -/
theorem isMulCocycle₁_rootQuotient (β : Lˣ) :
    IsMulCocycle₁ (rootQuotient (K := K) (L := L) β) := by
  intro σ τ
  exact rootQuotient_mul (K := K) (L := L) β σ τ

/-- The root-quotient at `σ⁻¹` is determined by the value at `σ`. -/
theorem rootQuotient_inv (β : Lˣ) (σ : Gal(L/K)) :
    σ • rootQuotient (K := K) (L := L) β σ⁻¹ =
      (rootQuotient (K := K) (L := L) β σ)⁻¹ := by
  exact groupCohomology.map_inv_of_isMulCocycle₁
    (isMulCocycle₁_rootQuotient (K := K) (L := L) β) σ

/-- The root-quotient of a quotient is the quotient of the root-quotients. -/
theorem rootQuotient_div (u v : Lˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) (u / v) σ =
      rootQuotient (K := K) (L := L) u σ /
        rootQuotient (K := K) (L := L) v σ := by
  simp [rootQuotient, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- Changing the chosen root changes the corresponding quotient cocycle by a coboundary. -/
theorem rootQuotient_changeRoot (u v : Lˣ) (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) u σ /
        rootQuotient (K := K) (L := L) v σ =
      rootQuotient (K := K) (L := L) (u / v) σ := by
  exact (rootQuotient_div (K := K) (L := L) u v σ).symm

/-- If `β ^ n` is fixed by Galois, then `σ(β) / β` is `n`-torsion. -/
theorem rootQuotient_pow_eq_one_of_pow_fixed
    {n : ℕ} {β : Lˣ} (hβ : ∀ σ : Gal(L/K), σ • (β ^ n) = β ^ n)
    (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) β σ ^ n = 1 := by
  unfold rootQuotient
  apply div_pow_eq_one_of_pow_eq_pow
  exact (map_pow (MulDistribMulAction.toMonoidHom Lˣ σ) β n).symm.trans (hβ σ)

/-- If `β ^ n` is fixed by Galois, then the root-quotient lands in `μₙ(L)`. -/
theorem rootQuotient_mem_nthRootsSubgroup_of_pow_fixed
    {n : ℕ} {β : Lˣ} (hβ : ∀ σ : Gal(L/K), σ • (β ^ n) = β ^ n)
    (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) β σ ∈ nthRootsSubgroup L n := by
  rw [mem_nthRootsSubgroup_iff]
  exact rootQuotient_pow_eq_one_of_pow_fixed (K := K) (L := L) hβ σ

end RootQuotients

section RadicalData

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/--
A radical datum of exponent `n` consists of a subgroup of `Kˣ` together with a chosen
`n`-th root in `Lˣ` for each of its elements.
-/
structure RadicalDatum (n : ℕ+) where
  /-- The subgroup of base-field units for which roots are chosen. -/
  carrier : Subgroup Kˣ
  /-- A chosen `n`-th root in `Lˣ` for each unit in `carrier`. -/
  root : carrier → Lˣ
  /-- Each chosen root has `n`-th power equal to the image of its base-field unit in `Lˣ`. -/
  root_pow_eq : ∀ a : carrier,
    root a ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1

namespace RadicalDatum

variable {n : ℕ+} (D : RadicalDatum (K := K) (L := L) n)

/-- The chosen root witness has the prescribed `n`-th power. -/
@[simp] theorem root_pow_eq_map (a : D.carrier) :
    D.root a ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1 :=
  D.root_pow_eq a

/-- Two `n`-th roots of the same radical element differ by an `n`-th root of unity. -/
theorem div_pow_eq_one_of_same_image
    {u v : Lˣ} (a : D.carrier)
    (hu : u ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (hv : v ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1) :
    (u / v) ^ (n : ℕ) = 1 := by
  exact div_pow_eq_one_of_pow_eq_pow (n := (n : ℕ)) (hu.trans hv.symm)

/-- The root-quotient map `σ ↦ σ(β) / β` attached to the chosen root witness of `a`. -/
def rootCocycle (a : D.carrier) (σ : Gal(L/K)) : Lˣ :=
  rootQuotient (K := K) (L := L) (D.root a) σ

/-- The chosen root-quotient is trivial at the identity automorphism. -/
@[simp] theorem rootCocycle_one (a : D.carrier) :
    D.rootCocycle a 1 = 1 := by
  simp [rootCocycle]

/-- The chosen root-quotient satisfies the multiplicative cocycle identity. -/
theorem rootCocycle_mul (a : D.carrier) (σ τ : Gal(L/K)) :
    D.rootCocycle a (σ * τ) =
      σ • D.rootCocycle a τ * D.rootCocycle a σ := by
  exact rootQuotient_mul (K := K) (L := L) (D.root a) σ τ

/-- Reformulation: the chosen root-quotient is a multiplicative `1`-cocycle. -/
theorem isMulCocycle₁_rootCocycle (a : D.carrier) :
    IsMulCocycle₁ (D.rootCocycle a) := by
  exact isMulCocycle₁_rootQuotient (K := K) (L := L) (D.root a)

/-- Galois automorphisms fix units coming from the base field. -/
@[simp] theorem smul_algebraMap_unit (σ : Gal(L/K)) (u : Kˣ) :
    σ • Units.map (algebraMap K L).toMonoidHom u =
      Units.map (algebraMap K L).toMonoidHom u := by
  ext
  simp

/-- The chosen root-quotient of `a` lands in the `n`-torsion subgroup of `Lˣ`. -/
theorem rootCocycle_pow_eq_one (a : D.carrier) (σ : Gal(L/K)) :
    D.rootCocycle a σ ^ (n : ℕ) = 1 := by
  refine rootQuotient_pow_eq_one_of_pow_fixed (K := K) (L := L)
      (β := D.root a) ?_ σ
  intro τ
  rw [D.root_pow_eq_map]
  exact smul_algebraMap_unit (K := K) (L := L) τ a.1

/-- The chosen root-quotient of `a` belongs to `μₙ(L)`. -/
theorem rootCocycle_mem_nthRootsSubgroup (a : D.carrier) (σ : Gal(L/K)) :
    D.rootCocycle a σ ∈ nthRootsSubgroup L (n : ℕ) := by
  rw [mem_nthRootsSubgroup_iff]
  exact D.rootCocycle_pow_eq_one a σ

/-- If two root choices are used for the same radical element, their quotient is `n`-torsion. -/
theorem changeRoot_rootQuotient_pow_eq_one
    {u v : Lˣ} (a : D.carrier)
    (hu : u ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (hv : v ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (σ : Gal(L/K)) :
    (rootQuotient (K := K) (L := L) u σ /
        rootQuotient (K := K) (L := L) v σ) ^ (n : ℕ) = 1 := by
  rw [rootQuotient_changeRoot]
  refine rootQuotient_pow_eq_one_of_pow_fixed (K := K) (L := L)
      (β := u / v) ?_ σ
  intro τ
  have hpow : (u / v) ^ (n : ℕ) = 1 :=
    D.div_pow_eq_one_of_same_image a hu hv
  rw [hpow]
  simp

/-- Change-of-root quotient cocycles land in `μₙ(L)`. -/
theorem changeRoot_rootQuotient_mem_nthRootsSubgroup
    {u v : Lˣ} (a : D.carrier)
    (hu : u ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (hv : v ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) u σ /
        rootQuotient (K := K) (L := L) v σ ∈ nthRootsSubgroup L (n : ℕ) := by
  rw [mem_nthRootsSubgroup_iff]
  exact D.changeRoot_rootQuotient_pow_eq_one a hu hv σ

/-- If `μₙ(L)` is fixed by Galois, root-quotients for the same radical element agree. -/
theorem rootQuotient_eq_rootCocycle_of_same_pow
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    {u : Lˣ} (a : D.carrier)
    (hu : u ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) u σ = D.rootCocycle a σ := by
  have hpow : (u / D.root a) ^ (n : ℕ) = 1 := by
    exact D.div_pow_eq_one_of_same_image a hu (D.root_pow_eq_map a)
  have hfixed_delta : σ • (u / D.root a) = u / D.root a :=
    hfixed σ (u / D.root a) hpow
  have hquot_one : rootQuotient (K := K) (L := L) (u / D.root a) σ = 1 :=
    (rootQuotient_eq_one_iff (K := K) (L := L) (u / D.root a) σ).2 hfixed_delta
  have hdiv_one : rootQuotient (K := K) (L := L) u σ / D.rootCocycle a σ = 1 := by
    rw [rootCocycle, rootQuotient_changeRoot]
    exact hquot_one
  exact div_eq_one.mp hdiv_one

/-- If `μₙ(L)` is fixed by Galois, the chosen root-quotient is a character. -/
def rootCharacter (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    Gal(L/K) →* Lˣ where
  toFun := D.rootCocycle a
  map_one' := by
    exact D.rootCocycle_one a
  map_mul' := by
    intro σ τ
    rw [D.rootCocycle_mul]
    rw [hfixed σ (D.rootCocycle a τ) (D.rootCocycle_pow_eq_one a τ)]
    exact mul_comm _ _

/-- The Kummer root character evaluates as the Galois translate divided by the chosen root. -/
@[simp] theorem rootCharacter_apply (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    (σ : Gal(L/K)) :
    D.rootCharacter a hfixed σ = D.rootCocycle a σ :=
  rfl

/-- The canonical character agrees with any root quotient having the same `n`-th power. -/
theorem rootCharacter_eq_of_same_pow
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    {u : Lˣ} (a : D.carrier)
    (hu : u ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a.1)
    (σ : Gal(L/K)) :
    rootQuotient (K := K) (L := L) u σ = D.rootCharacter a hfixed σ := by
  rw [D.rootCharacter_apply]
  exact D.rootQuotient_eq_rootCocycle_of_same_pow hfixed a hu σ

/-- The character obtained from a chosen root still takes values in `μₙ(L)`. -/
theorem rootCharacter_pow_eq_one (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    (σ : Gal(L/K)) :
    D.rootCharacter a hfixed σ ^ (n : ℕ) = 1 := by
  rw [D.rootCharacter_apply]
  exact D.rootCocycle_pow_eq_one a σ

/-- The character obtained from a chosen root lands in `μₙ(L)`. -/
theorem rootCharacter_mem_nthRootsSubgroup (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    (σ : Gal(L/K)) :
    D.rootCharacter a hfixed σ ∈ nthRootsSubgroup L (n : ℕ) := by
  rw [mem_nthRootsSubgroup_iff]
  exact D.rootCharacter_pow_eq_one a hfixed σ

end RadicalDatum
end RadicalData

end KummerTheory

end

-- Begin source: GaloisCohomology.Kummer.Concrete.RadicalQuotient
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Ambient radical quotients

Source lemmas for the quotient on the radical side of the Kummer pairing in
Concrete Kummer radical quotients.  Unlike `MultiplicativeRadicalDatum`, this construction starts
with an arbitrary choice of roots.  The hypothesis that `μₙ(L)` is fixed by
Galois makes the resulting root characters independent of that choice.

The denominator is the subgroup of elements of `D.carrier` which are `n`-th
powers in the ambient group `Kˣ`, in the ambient group, rather than the generally
smaller subgroup of `n`-th powers of elements of `D.carrier`.
-/

namespace KummerTheory

section RadicalQuotient

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace RadicalDatum

variable {n : ℕ+} (D : RadicalDatum (K := K) (L := L) n)

/-- Multiplicativity of root characters does not require a multiplicative choice of roots. -/
theorem rootCharacter_mul_withoutSection
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    (a b : D.carrier) :
    D.rootCharacter (a * b) hfixed =
      D.rootCharacter a hfixed * D.rootCharacter b hfixed := by
  apply MonoidHom.ext
  intro σ
  change D.rootCocycle (a * b) σ = D.rootCocycle a σ * D.rootCocycle b σ
  rw [← D.rootQuotient_eq_rootCocycle_of_same_pow hfixed (a * b) (u := D.root a * D.root b)]
  · exact rootQuotient_mul_root (K := K) (L := L) (D.root a) (D.root b) σ
  · rw [mul_pow, D.root_pow_eq_map, D.root_pow_eq_map]
    exact (map_mul (Units.map (algebraMap K L).toMonoidHom) a.1 b.1).symm

/-- The root character of `1` is trivial, without choosing roots multiplicatively. -/
theorem rootCharacter_one_withoutSection
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    D.rootCharacter 1 hfixed = 1 := by
  apply MonoidHom.ext
  intro σ
  rw [D.rootCharacter_apply]
  rw [← D.rootQuotient_eq_rootCocycle_of_same_pow hfixed (1 : D.carrier)
    (u := Units.map (algebraMap K L).toMonoidHom (1 : Kˣ))]
  · exact rootQuotient_algebraMap_unit (K := K) (L := L) 1 σ
  · simp

/-- The root character, bundled with its codomain restricted to `μₙ(L)`. -/
def rootCharacterToMuWithoutSection (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    Gal(L/K) →* nthRootsSubgroup L (n : ℕ) where
  toFun := fun σ =>
    ⟨D.rootCharacter a hfixed σ, D.rootCharacter_mem_nthRootsSubgroup a hfixed σ⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (D.rootCharacter a hfixed)
  map_mul' := by
    intro σ τ
    apply Subtype.ext
    exact map_mul (D.rootCharacter a hfixed) σ τ

/-- The section-free root character evaluates as the quotient of the transported
root by the root itself. -/
@[simp] theorem rootCharacterToMuWithoutSection_apply (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    (σ : Gal(L/K)) :
    D.rootCharacterToMuWithoutSection a hfixed σ =
      ⟨D.rootCharacter a hfixed σ, D.rootCharacter_mem_nthRootsSubgroup a hfixed σ⟩ :=
  rfl

/-- The root-character construction is a homomorphism on the radical subgroup. -/
def kummerCharacterWithoutSection
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    D.carrier →* (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) where
  toFun := fun a => D.rootCharacterToMuWithoutSection a hfixed
  map_one' := by
    apply MonoidHom.ext
    intro σ
    apply Subtype.ext
    exact congrArg (fun χ : Gal(L/K) →* Lˣ => χ σ)
      (D.rootCharacter_one_withoutSection hfixed)
  map_mul' := by
    intro a b
    apply MonoidHom.ext
    intro σ
    apply Subtype.ext
    exact congrArg (fun χ : Gal(L/K) →* Lˣ => χ σ)
      (D.rootCharacter_mul_withoutSection hfixed a b)

/-- Elements of the radical subgroup which are `n`-th powers in the ambient `Kˣ`. -/
def ambientNthPowersSubgroup : Subgroup D.carrier :=
  (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range.comap D.carrier.subtype

/-- An element belongs to the ambient power subgroup exactly when it is an `n`th power. -/
theorem mem_ambientNthPowersSubgroup_iff {a : D.carrier} :
    a ∈ D.ambientNthPowersSubgroup ↔ ∃ b : Kˣ, b ^ (n : ℕ) = a.1 :=
  Iff.rfl

/-- A root character is trivial on an ambient `n`-th power. -/
theorem rootCharacter_eq_one_of_mem_ambientNthPowers
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u)
    {a : D.carrier} (ha : a ∈ D.ambientNthPowersSubgroup) :
    D.rootCharacter a hfixed = 1 := by
  obtain ⟨b, hb⟩ := (D.mem_ambientNthPowersSubgroup_iff).1 ha
  apply MonoidHom.ext
  intro σ
  rw [D.rootCharacter_apply]
  rw [← D.rootQuotient_eq_rootCocycle_of_same_pow hfixed a
    (u := Units.map (algebraMap K L).toMonoidHom b)]
  · exact rootQuotient_algebraMap_unit (K := K) (L := L) b σ
  · rw [← map_pow, hb]

/-- The ambient `n`-th-power subgroup lies in the kernel of the Kummer character. -/
theorem ambientNthPowersSubgroup_le_ker
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    D.ambientNthPowersSubgroup ≤ MonoidHom.ker (D.kummerCharacterWithoutSection hfixed) := by
  intro a ha
  change D.kummerCharacterWithoutSection hfixed a = 1
  apply MonoidHom.ext
  intro σ
  apply Subtype.ext
  exact congrArg (fun χ : Gal(L/K) →* Lˣ => χ σ)
    (D.rootCharacter_eq_one_of_mem_ambientNthPowers hfixed ha)

/-- For a Galois extension, triviality of the Kummer character forces the
chosen root to come from the base field.  Consequently the kernel is exactly
the subgroup of ambient `n`-th powers, not merely a subgroup containing it. -/
theorem ker_kummerCharacterWithoutSection_eq_ambientNthPowers
    [IsGalois K L]
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    MonoidHom.ker (D.kummerCharacterWithoutSection hfixed) =
      D.ambientNthPowersSubgroup := by
  apply le_antisymm
  · intro a ha
    have hroot : ∀ σ : Gal(L/K), σ • D.root a = D.root a := by
      intro σ
      have hvalue : D.rootCharacterToMuWithoutSection a hfixed σ = 1 := by
        have happ := congrArg
          (fun χ : Gal(L/K) →* nthRootsSubgroup L (n : ℕ) ↦ χ σ) ha
        simpa [kummerCharacterWithoutSection] using happ
      have hquot : rootQuotient (K := K) (L := L) (D.root a) σ = 1 := by
        exact congrArg Subtype.val hvalue
      exact (rootQuotient_eq_one_iff (K := K) (L := L) (D.root a) σ).1 hquot
    have hfixedVal : ∀ σ : Gal(L/K), σ (D.root a : L) = D.root a := by
      intro σ
      exact congrArg Units.val (hroot σ)
    obtain ⟨b, hb⟩ :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := L) (D.root a : L)).2
        hfixedVal
    have hb0 : b ≠ 0 := by
      intro hbzero
      have : (D.root a : L) = 0 := by simpa [hbzero] using hb.symm
      exact Units.ne_zero (D.root a) this
    refine (D.mem_ambientNthPowersSubgroup_iff).2 ⟨Units.mk0 b hb0, ?_⟩
    apply Units.ext
    calc
      ((Units.mk0 b hb0 : Kˣ) ^ (n : ℕ) : K) = b ^ (n : ℕ) := rfl
      _ = a.1 := by
        apply (algebraMap K L).injective
        calc
          algebraMap K L (b ^ (n : ℕ)) = (D.root a : L) ^ (n : ℕ) := by
            rw [map_pow, hb]
          _ = algebraMap K L (a.1 : K) := congrArg Units.val (D.root_pow_eq_map a)
  · exact D.ambientNthPowersSubgroup_le_ker hfixed

/-- The ambient radical quotient `Δ / (Δ ∩ Kˣⁿ)`. -/
def RadicalQuotient : Type _ :=
  D.carrier ⧸ D.ambientNthPowersSubgroup

/-- The commutative group structure transported to the named ambient
radical quotient. -/
instance radicalQuotient_commGroupInstance : CommGroup D.RadicalQuotient := by
  change CommGroup (D.carrier ⧸ D.ambientNthPowersSubgroup)
  infer_instance

/-- Comparison with the group-library presentation of the ambient radical
quotient. -/
def radicalQuotientMulEquiv :
    D.RadicalQuotient ≃* (D.carrier ⧸ D.ambientNthPowersSubgroup) :=
  MulEquiv.refl _

/-- The canonical projection to the named ambient radical quotient. -/
def radicalQuotientMk : D.carrier →* D.RadicalQuotient :=
  QuotientGroup.mk' D.ambientNthPowersSubgroup

/-- The named radical quotient projection agrees with the underlying quotient map. -/
@[simp]
theorem radicalQuotientMk_apply (a : D.carrier) :
    D.radicalQuotientMulEquiv (D.radicalQuotientMk a) =
      (QuotientGroup.mk a : D.carrier ⧸ D.ambientNthPowersSubgroup) :=
  rfl

/-- A radical quotient class is trivial exactly when its representative is an
ambient `n`th power. -/
@[simp]
theorem radicalQuotientMk_eq_one_iff (a : D.carrier) :
    D.radicalQuotientMk a = 1 ↔ a ∈ D.ambientNthPowersSubgroup := by
  change
    (QuotientGroup.mk' D.ambientNthPowersSubgroup) a = 1 ↔
      a ∈ D.ambientNthPowersSubgroup
  exact QuotientGroup.eq_one_iff a

/-- Two radical quotient representatives agree exactly when their ratio is an
ambient `n`th power. -/
@[simp]
theorem radicalQuotientMk_eq_iff (a b : D.carrier) :
    D.radicalQuotientMk a = D.radicalQuotientMk b ↔
      a / b ∈ D.ambientNthPowersSubgroup := by
  change
    (QuotientGroup.mk' D.ambientNthPowersSubgroup) a =
        (QuotientGroup.mk' D.ambientNthPowersSubgroup) b ↔
      a / b ∈ D.ambientNthPowersSubgroup
  exact QuotientGroup.eq_iff_div_mem

/-- Every ambient radical class has a representative in `D.carrier`. -/
theorem radicalQuotientMk_surjective :
    Function.Surjective D.radicalQuotientMk := by
  change Function.Surjective
    (QuotientGroup.mk' D.ambientNthPowersSubgroup)
  exact QuotientGroup.mk'_surjective D.ambientNthPowersSubgroup

/-- Eliminate a named ambient radical quotient through its canonical
representatives. -/
protected theorem radicalQuotient_inductionOn
    {motive : D.RadicalQuotient → Prop} (q : D.RadicalQuotient)
    (mk : ∀ a : D.carrier, motive (D.radicalQuotientMk a)) :
    motive q := by
  exact QuotientGroup.induction_on' q mk

/-- Descend a homomorphism through the named ambient radical quotient. -/
def radicalQuotientLift {M : Type*} [Group M]
    (f : D.carrier →* M)
    (hf : D.ambientNthPowersSubgroup ≤ MonoidHom.ker f) :
    D.RadicalQuotient →* M :=
  (QuotientGroup.lift D.ambientNthPowersSubgroup f hf).comp
    D.radicalQuotientMulEquiv.toMonoidHom

/-- The radical quotient lift evaluates on a representative by the prescribed lift. -/
@[simp]
theorem radicalQuotientLift_mk {M : Type*} [Group M]
    (f : D.carrier →* M)
    (hf : D.ambientNthPowersSubgroup ≤ MonoidHom.ker f)
    (a : D.carrier) :
    D.radicalQuotientLift f hf (D.radicalQuotientMk a) = f a :=
  rfl

/-- The Kummer character descended to the correct ambient-power quotient. -/
def quotientKummerCharacterWithoutSection
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    D.RadicalQuotient →* (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) :=
  D.radicalQuotientLift (D.kummerCharacterWithoutSection hfixed)
    (D.ambientNthPowersSubgroup_le_ker hfixed)

/-- The section-free Kummer character on a quotient class is computed from any representative. -/
@[simp] theorem quotientKummerCharacterWithoutSection_mk (a : D.carrier)
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    D.quotientKummerCharacterWithoutSection hfixed
        (D.radicalQuotientMk a) =
      D.kummerCharacterWithoutSection hfixed a :=
  D.radicalQuotientLift_mk _ _ a

/-- The character map on the ambient radical quotient is injective.  This is
the kernel half of the canonical isomorphism in the finite Kummer character equivalence. -/
theorem quotientKummerCharacterWithoutSection_injective
    [IsGalois K L]
    (hfixed : ∀ σ : Gal(L/K), ∀ u : Lˣ, u ^ (n : ℕ) = 1 → σ • u = u) :
    Function.Injective (D.quotientKummerCharacterWithoutSection hfixed) := by
  intro q
  refine D.radicalQuotient_inductionOn
    (motive := fun q => ∀ r,
      D.quotientKummerCharacterWithoutSection hfixed q =
          D.quotientKummerCharacterWithoutSection hfixed r →
        q = r)
    q ?_
  intro a r
  refine D.radicalQuotient_inductionOn
    (motive := fun r =>
      D.quotientKummerCharacterWithoutSection hfixed
          (D.radicalQuotientMk a) =
          D.quotientKummerCharacterWithoutSection hfixed r →
        D.radicalQuotientMk a = r)
    r ?_
  intro b hab
  apply (D.radicalQuotientMk_eq_iff a b).2
  rw [← D.ker_kummerCharacterWithoutSection_eq_ambientNthPowers hfixed]
  have hab' : D.kummerCharacterWithoutSection hfixed a =
      D.kummerCharacterWithoutSection hfixed b := by
    simpa using hab
  rw [MonoidHom.mem_ker, map_div, hab']
  exact div_self' (D.kummerCharacterWithoutSection hfixed b)

end RadicalDatum
end RadicalQuotient

end KummerTheory

end

-- Begin source: GaloisCohomology.Kummer.Concrete.FiniteCharacterEquiv
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# finite Kummer character isomorphism

For an actual finite Galois extension `L/K`, this file constructs

`Delta = {a : Kˣ | there is beta : Lˣ with beta ^ n = a}`

as a subgroup, chooses one root for each element only after the subgroup has
been constructed, and proves the character isomorphism

`Delta / (Delta intersect Kˣ^n) ~= Hom(Gal(L/K), mu_n)`.

There is no multiplicative choice of roots.  Surjectivity is produced by
Noether's Hilbert theorem 90.  This is the finite actual-field character-
isomorphism half of The finite Kummer character equivalence; it does not assert the full
lattice correspondence between radical subgroups and abelian extensions.
-/

noncomputable section

namespace KummerTheory

section FiniteKummerCharacterIso

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The radical subgroup `A_L^n intersect Kˣ` for the actual extension
`L/K`: its elements are precisely the base-field units admitting an `n`-th
root in `Lˣ`. -/
def finiteKummerRadicalSubgroup (n : ℕ+) : Subgroup Kˣ where
  carrier := {a | ∃ β : Lˣ,
    β ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨α, hα⟩ ⟨β, hβ⟩
    refine ⟨α * β, ?_⟩
    rw [mul_pow, hα, hβ, map_mul]
  inv_mem' := by
    rintro a ⟨α, hα⟩
    refine ⟨α⁻¹, ?_⟩
    rw [inv_pow, hα, map_inv]

/-- The finite Kummer radical consists exactly of classes annihilated by every
defining character. -/
@[simp] theorem mem_finiteKummerRadicalSubgroup_iff
    (n : ℕ+) {a : Kˣ} :
    a ∈ finiteKummerRadicalSubgroup (K := K) (L := L) n ↔
      ∃ β : Lˣ, β ^ (n : ℕ) = Units.map (algebraMap K L).toMonoidHom a :=
  Iff.rfl

/-- An arbitrary root choice on the already constructed radical subgroup.
No compatibility between the choices is imposed. -/
def chosenFiniteKummerRadicalDatum (n : ℕ+) : RadicalDatum (K := K) (L := L) n where
  carrier := finiteKummerRadicalSubgroup (K := K) (L := L) n
  root a := Classical.choose a.property
  root_pow_eq a := Classical.choose_spec a.property

/-- The field-level form of the roots-of-unity hypothesis `mu_n subset K`, restricted
to the roots of unity occurring in `L`: every `n`-th root of unity in `Lˣ`
comes from a unit of `K`. -/
def NthRootsOfUnityInBase (n : ℕ+) : Prop :=
  ∀ u : Lˣ, u ^ (n : ℕ) = 1 →
    ∃ zeta : Kˣ, Units.map (algebraMap K L).toMonoidHom zeta = u

/-- Under `mu_n subset K`, every Galois automorphism fixes `mu_n(L)`. -/
theorem nthRootsOfUnity_fixed
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := L) n)
    (sigma : Gal(L/K)) (u : Lˣ) (hu : u ^ (n : ℕ) = 1) :
    sigma • u = u := by
  obtain ⟨zeta, rfl⟩ := hmu u hu
  exact RadicalDatum.smul_algebraMap_unit (K := K) (L := L) sigma zeta

/-- The root-choice-free Kummer character on the ambient-power quotient is
surjective.  The preimage of a character is produced by Noether Hilbert 90,
not supplied as a hypothesis. -/
theorem finiteKummerQuotientCharacter_surjective
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := L) n) :
    Function.Surjective
      ((chosenFiniteKummerRadicalDatum (K := K) (L := L) n).quotientKummerCharacterWithoutSection
          (nthRootsOfUnity_fixed (K := K) (L := L) n hmu)) := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
  let hfixed : ∀ sigma : Gal(L/K), ∀ u : Lˣ,
      u ^ (n : ℕ) = 1 → sigma • u = u :=
    nthRootsOfUnity_fixed (K := K) (L := L) n hmu
  intro chi
  let f : Gal(L/K) → Lˣ := fun sigma => (chi sigma).1
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro sigma tau
    change (chi (sigma * tau)).1 = sigma • (chi tau).1 * (chi sigma).1
    rw [map_mul, hfixed sigma (chi tau).1 (chi tau).2, mul_comm]
    rfl
  obtain ⟨beta, hbeta_div⟩ :=
    groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  have hbeta : ∀ sigma : Gal(L/K), sigma • beta = f sigma * beta := by
    intro sigma
    rw [← hbeta_div sigma]
    exact (div_mul_cancel (sigma • beta) beta).symm
  have hbeta_pow_fixed : ∀ sigma : Gal(L/K),
      sigma • (beta ^ (n : ℕ)) = beta ^ (n : ℕ) := by
    intro sigma
    calc
      sigma • (beta ^ (n : ℕ)) = (sigma • beta) ^ (n : ℕ) := by
        exact map_pow (MulDistribMulAction.toMonoidHom Lˣ sigma) beta (n : ℕ)
      _ = (f sigma * beta) ^ (n : ℕ) := by rw [hbeta sigma]
      _ = (f sigma) ^ (n : ℕ) * beta ^ (n : ℕ) := mul_pow _ _ _
      _ = beta ^ (n : ℕ) := by
        rw [show (f sigma) ^ (n : ℕ) = 1 from (chi sigma).2, one_mul]
  have hbeta_pow_range : ((beta ^ (n : ℕ) : Lˣ) : L) ∈
      Set.range (algebraMap K L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed
      (((beta ^ (n : ℕ) : Lˣ) : L))).2
    intro sigma
    exact congrArg Units.val (hbeta_pow_fixed sigma)
  obtain ⟨a, ha⟩ := hbeta_pow_range
  have ha_ne : a ≠ 0 := by
    intro ha_zero
    have : (((beta ^ (n : ℕ) : Lˣ) : L)) = 0 := by
      simpa [ha_zero] using ha.symm
    exact (beta ^ (n : ℕ)).ne_zero this
  let aunit : Kˣ := Units.mk0 a ha_ne
  have hbeta_pow : beta ^ (n : ℕ) =
      Units.map (algebraMap K L).toMonoidHom aunit := by
    apply Units.ext
    exact ha.symm
  let delta : D.carrier := ⟨aunit, beta, hbeta_pow⟩
  refine ⟨D.radicalQuotientMk delta, ?_⟩
  rw [D.quotientKummerCharacterWithoutSection_mk]
  apply MonoidHom.ext
  intro sigma
  apply Subtype.ext
  change D.rootCharacter delta hfixed sigma = (chi sigma).1
  rw [← D.rootCharacter_eq_of_same_pow hfixed delta hbeta_pow sigma]
  simp [rootQuotient, hbeta sigma, f]

/-- The finite actual-field Kummer character isomorphism on
`Delta / (Delta intersect Kˣ^n)`.  This is the character-isomorphism half of
the finite Kummer character equivalence, not the full subgroup/extension correspondence. -/
def finiteKummerCharacterEquiv
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := L) n) :
    (chosenFiniteKummerRadicalDatum (K := K) (L := L) n).RadicalQuotient ≃*
      (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) :=
  MulEquiv.ofBijective
    ((chosenFiniteKummerRadicalDatum (K := K) (L := L) n).quotientKummerCharacterWithoutSection
        (nthRootsOfUnity_fixed (K := K) (L := L) n hmu))
    ⟨(chosenFiniteKummerRadicalDatum (K := K) (L := L) n).quotientKummerCharacterWithoutSection_injective
          (nthRootsOfUnity_fixed (K := K) (L := L) n hmu),
      finiteKummerQuotientCharacter_surjective (K := K) (L := L) n hmu⟩

end FiniteKummerCharacterIso

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.FiniteGeneration
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# finite actual-field form

Let `L/K` be a finite abelian Galois extension whose Galois group is killed by
`n`, and suppose that `K` contains a primitive `n`-th root of unity.  This file
proves that `L` is generated over `K` by all nonzero `beta : L` such that
`beta ^ n` belongs to `K`.

The proof uses finite-abelian character separation and the finite Kummer
character isomorphism.  It is the finite `n`-th-power, actual-field form of
the Kummer generation theorem; it is not the general abstract-module or infinite statement.
-/

noncomputable section

namespace KummerTheory

open scoped IsMulCommutative

section FiniteKummerGeneration

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- All nonzero elements of `L` whose `n`-th power comes from `K`. -/
def finiteKummerRootSet (n : ℕ+) : Set L :=
  {beta | beta ≠ 0 ∧
    ∃ a : Kˣ, beta ^ (n : ℕ) = algebraMap K L (a : K)}

/-- A primitive `n`-th root in `K` implies the field-level hypothesis that
all `n`-th roots of unity occurring in `L` come from `K`. -/
theorem nthRootsOfUnityInBase_of_primitiveRoots
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    NthRootsOfUnityInBase (K := K) (L := L) n := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  intro u hu
  let eta : rootsOfUnity (n : ℕ) L := ⟨u, hu⟩
  let e : rootsOfUnity (n : ℕ) K ≃* rootsOfUnity (n : ℕ) L :=
    rootsOfUnityEquivOfPrimitiveRoots (algebraMap K L).injective hmu
  refine ⟨(e.symm eta : rootsOfUnity (n : ℕ) K).1, ?_⟩
  apply Units.ext
  exact rootsOfUnityEquivOfPrimitiveRoots_symm_apply
    (algebraMap K L).injective hmu eta

/-- Finite actual-field version of The Kummer generation theorem.

An abelian Galois extension of exponent dividing `n`, over a field containing
the `n`-th roots of unity, is generated by the elements whose `n`-th powers
belong to the base field. -/
theorem finiteKummerRootSet_adjoin_eq_top
    [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ sigma : Gal(L/K), sigma ^ (n : ℕ) = 1) :
    IntermediateField.adjoin K (finiteKummerRootSet (K := K) (L := L) n) = ⊤ := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
  let hbase : NthRootsOfUnityInBase (K := K) (L := L) n :=
    nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := L) n hmu
  let hfixed : ∀ sigma : Gal(L/K), ∀ u : Lˣ,
      u ^ (n : ℕ) = 1 → sigma • u = u :=
    nthRootsOfUnity_fixed (K := K) (L := L) n hbase
  let E : IntermediateField K L :=
    IntermediateField.adjoin K (finiteKummerRootSet (K := K) (L := L) n)
  apply IsGalois.intermediateFieldEquivSubgroup.injective
  rw [map_top, eq_top_iff]
  intro sigma hsigma
  have hsigma_eq_one : sigma = 1 := by
    by_contra hsigma_ne
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    obtain ⟨zeta, hzeta⟩ := hmu
    have hzeta_primitive : IsPrimitiveRoot zeta (n : ℕ) :=
      (mem_primitiveRoots n.pos).1 hzeta
    let : HasEnoughRootsOfUnity K (n : ℕ) :=
      { prim := ⟨zeta, hzeta_primitive⟩
        cyc := rootsOfUnity.isCyclic K (n : ℕ) }
    have hexponent_dvd : Monoid.exponent Gal(L/K) ∣ (n : ℕ) :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (fun tau => by
        simpa only using hexponent tau)
    let : HasEnoughRootsOfUnity K (Monoid.exponent Gal(L/K)) :=
      HasEnoughRootsOfUnity.of_dvd K hexponent_dvd
    obtain ⟨phi, hphi⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Gal(L/K) K hsigma_ne
    let chi : Gal(L/K) →* nthRootsSubgroup L (n : ℕ) :=
      { toFun := fun tau =>
          ⟨Units.map (algebraMap K L).toMonoidHom (phi tau), by
            calc
              (Units.map (algebraMap K L).toMonoidHom (phi tau)) ^ (n : ℕ) =
                  Units.map (algebraMap K L).toMonoidHom ((phi tau) ^ (n : ℕ)) :=
                (map_pow (Units.map (algebraMap K L).toMonoidHom)
                  (phi tau) (n : ℕ)).symm
              _ = Units.map (algebraMap K L).toMonoidHom (phi (tau ^ (n : ℕ))) := by
                exact congrArg (Units.map (algebraMap K L).toMonoidHom)
                  (map_pow phi tau (n : ℕ)).symm
              _ = 1 := by rw [hexponent tau, map_one, map_one]⟩
        map_one' := by
          apply Subtype.ext
          simp
        map_mul' := by
          intro sigma tau
          apply Subtype.ext
          simp }
    have hchi_sigma : chi sigma ≠ 1 := by
      intro hchi
      have hmap : Units.map (algebraMap K L).toMonoidHom (phi sigma) = 1 := by
        simpa [chi] using congrArg Subtype.val hchi
      apply hphi
      apply (Units.map_injective (f := (algebraMap K L).toMonoidHom)
        (algebraMap K L).injective)
      simpa using hmap
    obtain ⟨q, hq⟩ :=
      finiteKummerQuotientCharacter_surjective (K := K) (L := L) n hbase chi
    obtain ⟨delta, rfl⟩ := D.radicalQuotientMk_surjective q
    have hroot_mem : (D.root delta : L) ∈
        finiteKummerRootSet (K := K) (L := L) n := by
      refine ⟨(D.root delta).ne_zero, delta.1, ?_⟩
      exact congrArg Units.val (D.root_pow_eq_map delta)
    have hroot_fixed_val : sigma (D.root delta : L) = D.root delta :=
      hsigma ⟨D.root delta,
        IntermediateField.subset_adjoin K
          (finiteKummerRootSet (K := K) (L := L) n) hroot_mem⟩
    have hroot_fixed : sigma • D.root delta = D.root delta := by
      apply Units.ext
      exact hroot_fixed_val
    have hkummer_sigma : D.kummerCharacterWithoutSection hfixed delta sigma = 1 := by
      apply Subtype.ext
      change D.rootCharacter delta hfixed sigma = 1
      rw [D.rootCharacter_apply]
      change rootQuotient (K := K) (L := L) (D.root delta) sigma = 1
      exact (rootQuotient_eq_one_iff (K := K) (L := L) (D.root delta) sigma).2
        hroot_fixed
    have hchi_eq : D.kummerCharacterWithoutSection hfixed delta = chi := by
      rw [← D.quotientKummerCharacterWithoutSection_mk delta hfixed]
      exact hq
    apply hchi_sigma
    rw [← hchi_eq]
    exact hkummer_sigma
  rw [hsigma_eq_one]
  exact one_mem _

end FiniteKummerGeneration

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.InfiniteContinuity
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# continuity of Kummer characters for infinite extensions

For an infinite Galois extension `Ω/K`, a Kummer character attached to a
chosen root `β` is already determined on the finite Galois normal closure of
`K(β)`.  Equivalently, its kernel contains the fixing subgroup of that finite
Galois intermediate field.  This makes the kernel open in the Krull topology
and proves continuity into the discrete group of `n`-th roots of unity.

The final construction descends these continuous characters through the
ambient-power quotient `Δ / (Δ ∩ Kˣⁿ)`.  No surjectivity or lattice correspondence is
asserted here.
-/

noncomputable section

namespace KummerTheory

open scoped Topology
open Filter

/-- The group `μₙ(L)` equipped explicitly with the discrete topology used for
continuous characters in the infinite form of the finite Kummer character equivalence. -/
def DiscreteNthRootsSubgroup (L : Type*) [Field L] (n : ℕ) :=
  nthRootsSubgroup L n

namespace DiscreteNthRootsSubgroup

variable (L : Type*) [Field L] (n : ℕ)

/-- The discrete copy of the roots-of-unity subgroup retains its commutative group structure. -/
instance : CommGroup (DiscreteNthRootsSubgroup L n) :=
  inferInstanceAs (CommGroup (nthRootsSubgroup L n))

/-- The discrete roots-of-unity copy is equipped with the bottom topology. -/
instance : TopologicalSpace (DiscreteNthRootsSubgroup L n) := ⊥

/-- The bottom topology makes the roots-of-unity copy discrete. -/
instance : DiscreteTopology (DiscreteNthRootsSubgroup L n) :=
  discreteTopology_bot _

end DiscreteNthRootsSubgroup

section InfiniteKummerContinuity

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The Kummer root character with codomain given its intended discrete
topology. -/
def infiniteKummerRootCharacter
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier) :
    Gal(Ω/K) →* DiscreteNthRootsSubgroup Ω (n : ℕ) :=
  (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).rootCharacterToMuWithoutSection
    a (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu)

/-- The infinite Kummer root character evaluates by the usual Galois ratio. -/
@[simp] theorem infiniteKummerRootCharacter_apply
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier)
    (σ : Gal(Ω/K)) :
    infiniteKummerRootCharacter n hmu a σ =
      (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).rootCharacterToMuWithoutSection
        a (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu) σ :=
  rfl

variable [IsGalois K Ω]

/-- The fixing subgroup of the finite Galois normal closure of the chosen
root lies in the kernel of its Kummer character. -/
theorem fixingSubgroup_adjoin_root_le_infiniteKummerRootCharacter_ker
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier) :
    (FiniteGaloisIntermediateField.adjoin K
      {((chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).root a : Ω)}).fixingSubgroup ≤
        MonoidHom.ker (infiniteKummerRootCharacter n hmu a) := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n
  let E := FiniteGaloisIntermediateField.adjoin K {(D.root a : Ω)}
  intro σ hσ
  rw [MonoidHom.mem_ker]
  apply Subtype.ext
  change D.rootCharacter a
      (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu) σ = 1
  rw [D.rootCharacter_apply]
  apply (rootQuotient_eq_one_iff (K := K) (L := Ω) (D.root a) σ).2
  apply Units.ext
  exact ((IntermediateField.mem_fixingSubgroup_iff E.toIntermediateField σ).mp hσ)
    (D.root a : Ω)
    (FiniteGaloisIntermediateField.subset_adjoin K {(D.root a : Ω)}
      (Set.mem_singleton (D.root a : Ω)))

/-- The kernel of an infinite Kummer root character is open in the Krull
topology. -/
theorem infiniteKummerRootCharacter_isOpen_ker
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier) :
    IsOpen (MonoidHom.ker (infiniteKummerRootCharacter n hmu a) :
      Set Gal(Ω/K)) := by
  exact Subgroup.isOpen_mono
    (fixingSubgroup_adjoin_root_le_infiniteKummerRootCharacter_ker n hmu a)
    (IntermediateField.fixingSubgroup_isOpen
      (FiniteGaloisIntermediateField.adjoin K
        {((chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).root a : Ω)}).toIntermediateField)

/-- Every Kummer root character for an infinite actual-field Galois extension
is continuous into the discrete group `μₙ(Ω)`. -/
theorem infiniteKummerRootCharacter_continuous
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier) :
    Continuous (infiniteKummerRootCharacter n hmu a) := by
  apply continuous_of_continuousAt_one (infiniteKummerRootCharacter n hmu a)
  rw [ContinuousAt, map_one]
  rw [show (𝓝 : DiscreteNthRootsSubgroup Ω (n : ℕ) →
      Filter (DiscreteNthRootsSubgroup Ω (n : ℕ))) = pure from nhds_discrete _,
    tendsto_pure]
  exact (infiniteKummerRootCharacter_isOpen_ker n hmu a).mem_nhds (by simp)

/-- The continuous Kummer character attached to one radical element. -/
def infiniteKummerContinuousRootCharacter
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (a : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier) :
    Gal(Ω/K) →ₜ* DiscreteNthRootsSubgroup Ω (n : ℕ) :=
  ⟨infiniteKummerRootCharacter n hmu a,
    infiniteKummerRootCharacter_continuous n hmu a⟩

/-- Radical elements map multiplicatively to continuous Kummer characters. -/
def infiniteKummerContinuousCharacter
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n) :
    (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).carrier →*
      (Gal(Ω/K) →ₜ* DiscreteNthRootsSubgroup Ω (n : ℕ)) where
  toFun := infiniteKummerContinuousRootCharacter n hmu
  map_one' := by
    apply ContinuousMonoidHom.ext
    intro σ
    exact congrArg
      (fun χ : Gal(Ω/K) →* nthRootsSubgroup Ω (n : ℕ) => χ σ)
      (map_one
        ((chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).kummerCharacterWithoutSection
          (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu)))
  map_mul' := by
    intro a b
    apply ContinuousMonoidHom.ext
    intro σ
    exact congrArg
      (fun χ : Gal(Ω/K) →* nthRootsSubgroup Ω (n : ℕ) => χ σ)
      (map_mul
        ((chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).kummerCharacterWithoutSection
          (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu)) a b)

/-- The infinite continuous Kummer character map on the ambient-power quotient
`Δ / (Δ ∩ Kˣⁿ)`.  This is the canonical map; surjectivity is not asserted,
and injectivity is proved below from the existing algebraic kernel result. -/
def infiniteKummerContinuousQuotientCharacter
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n) :
    (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).RadicalQuotient →*
      (Gal(Ω/K) →ₜ* DiscreteNthRootsSubgroup Ω (n : ℕ)) :=
  (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).radicalQuotientLift
    (infiniteKummerContinuousCharacter n hmu)
    (by
      let D := chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n
      let hfixed := nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu
      intro a ha
      change infiniteKummerContinuousRootCharacter n hmu a = 1
      apply ContinuousMonoidHom.ext
      intro σ
      have hker : D.kummerCharacterWithoutSection hfixed a = 1 :=
        D.ambientNthPowersSubgroup_le_ker hfixed ha
      exact congrArg
        (fun χ : Gal(Ω/K) →* nthRootsSubgroup Ω (n : ℕ) => χ σ) hker)

/-- Forgetting continuity recovers the previously constructed algebraic
Kummer character on the same ambient-power quotient. -/
@[simp] theorem infiniteKummerContinuousQuotientCharacter_toMonoidHom
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n)
    (q : (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).RadicalQuotient) :
    (infiniteKummerContinuousQuotientCharacter n hmu q).toMonoidHom =
      (chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n).quotientKummerCharacterWithoutSection
        (nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu) q := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n
  obtain ⟨a, rfl⟩ := D.radicalQuotientMk_surjective q
  apply MonoidHom.ext
  intro σ
  rfl

/-- The continuous character map on the ambient-power quotient is injective.  This is
the existing algebraic kernel computation with the continuity structure
forgotten; it does not use or assert surjectivity. -/
theorem infiniteKummerContinuousQuotientCharacter_injective
    (n : ℕ+) (hmu : NthRootsOfUnityInBase (K := K) (L := Ω) n) :
    Function.Injective (infiniteKummerContinuousQuotientCharacter n hmu) := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := Ω) n
  let hfixed := nthRootsOfUnity_fixed (K := K) (L := Ω) n hmu
  intro q r hqr
  apply D.quotientKummerCharacterWithoutSection_injective hfixed
  have hforget := congrArg
    (fun χ : Gal(Ω/K) →ₜ* DiscreteNthRootsSubgroup Ω (n : ℕ) => χ.toMonoidHom) hqr
  change (infiniteKummerContinuousQuotientCharacter n hmu q).toMonoidHom =
    (infiniteKummerContinuousQuotientCharacter n hmu r).toMonoidHom at hforget
  rw [infiniteKummerContinuousQuotientCharacter_toMonoidHom n hmu q,
    infiniteKummerContinuousQuotientCharacter_toMonoidHom n hmu r] at hforget
  exact hforget

end InfiniteKummerContinuity

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.FiniteDualSeparation
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# finite Kummer dual separation

This file supplies the first missing finite-duality source for the full
subgroup/extension correspondence in the Kummer correspondence.  Characters of a finite
abelian group killed by `n` can be chosen with values in `μₙ`, and these
characters separate points.  Consequently, the transpose of a character
equivalence `R ≃ Hom(G, μₙ)` is injective.

No lattice correspondence or infinite Kummer endpoint is asserted here.
-/

noncomputable section

namespace KummerTheory

/-- Restrict a unit-valued character to `μₙ` when its source is killed by
`n`. -/
def characterToNthRoots
    {G K : Type*} [Group G] [Field K]
    (n : ℕ+) (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    (φ : G →* Kˣ) : G →* nthRootsSubgroup K (n : ℕ) where
  toFun g :=
    ⟨φ g, by
      calc
        φ g ^ (n : ℕ) = φ (g ^ (n : ℕ)) := (map_pow φ g (n : ℕ)).symm
        _ = 1 := by rw [hexponent g, map_one]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one φ
  map_mul' := by
    intro g h
    apply Subtype.ext
    exact map_mul φ g h

/-- A finite character evaluates in the subgroup of `n`th roots of unity. -/
@[simp] theorem characterToNthRoots_apply
    {G K : Type*} [Group G] [Field K]
    (n : ℕ+) (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    (φ : G →* Kˣ) (g : G) :
    (characterToNthRoots n hexponent φ g : Kˣ) = φ g :=
  rfl

/-- Characters with values in the actual `n`-th roots of unity of `K`
separate points of a finite abelian group killed by `n`. -/
theorem exists_nthRoots_character_apply_ne_one
    {G K : Type*} [CommGroup G] [Finite G] [Field K]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    {g : G} (hg : g ≠ 1) :
    ∃ χ : G →* nthRootsSubgroup K (n : ℕ), χ g ≠ 1 := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨zeta, hzeta⟩ := hmu
  have hzeta_primitive : IsPrimitiveRoot zeta (n : ℕ) :=
    (mem_primitiveRoots n.pos).1 hzeta
  let : HasEnoughRootsOfUnity K (n : ℕ) :=
    { prim := ⟨zeta, hzeta_primitive⟩
      cyc := rootsOfUnity.isCyclic K (n : ℕ) }
  have hexponent_dvd : Monoid.exponent G ∣ (n : ℕ) :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (fun q => by
      simpa only using hexponent q)
  let : HasEnoughRootsOfUnity K (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd K hexponent_dvd
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G K hg
  refine ⟨characterToNthRoots n hexponent φ, ?_⟩
  intro h
  apply hφ
  exact congrArg Subtype.val h

/-- Algebraic extension maps carry `μₙ(K)` injectively into `μₙ(L)`. -/
def nthRootsSubgroupMap
    (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    nthRootsSubgroup K n →* nthRootsSubgroup L n where
  toFun z :=
    ⟨Units.map (algebraMap K L).toMonoidHom z.1, by
      calc
        Units.map (algebraMap K L).toMonoidHom z.1 ^ n =
            Units.map (algebraMap K L).toMonoidHom (z.1 ^ n) :=
          (map_pow (Units.map (algebraMap K L).toMonoidHom) z.1 n).symm
        _ = 1 := by rw [z.2, map_one]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Units.map (algebraMap K L).toMonoidHom)
  map_mul' := by
    intro z w
    apply Subtype.ext
    exact map_mul (Units.map (algebraMap K L).toMonoidHom) z.1 w.1

/-- The canonical map from roots of unity into the `n`th-roots subgroup is injective. -/
theorem nthRootsSubgroupMap_injective
    (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    Function.Injective (nthRootsSubgroupMap K L n) := by
  intro z w h
  apply Subtype.ext
  apply (Units.map_injective (f := (algebraMap K L).toMonoidHom)
    (algebraMap K L).injective)
  exact congrArg Subtype.val h

/-- The locally defined `nthRootsSubgroup` is canonically the same group as
mathlib's `rootsOfUnity`. -/
def nthRootsSubgroupEquivRootsOfUnity
    (K : Type*) [Field K] (n : ℕ) :
    nthRootsSubgroup K n ≃* rootsOfUnity n K where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The subgroup of `n`th roots of unity has a canonical finite type structure. -/
noncomputable instance nthRootsSubgroupFintype
    (K : Type*) [Field K] (n : ℕ) [NeZero n] : Fintype (nthRootsSubgroup K n) :=
  letI : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  Fintype.ofEquiv (rootsOfUnity n K)
    (nthRootsSubgroupEquivRootsOfUnity K n).symm.toEquiv

/-- If `K` contains a primitive `n`-th root, extension of scalars identifies
the `n`-th roots of unity in `K` and in every extension field `L`. -/
def nthRootsSubgroupEquivOfPrimitiveRoots
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    nthRootsSubgroup K (n : ℕ) ≃* nthRootsSubgroup L (n : ℕ) :=
  MulEquiv.ofBijective (nthRootsSubgroupMap K L (n : ℕ))
    ⟨nthRootsSubgroupMap_injective K L (n : ℕ), by
      intro u
      obtain ⟨zeta, hzeta⟩ :=
        nthRootsOfUnityInBase_of_primitiveRoots
          (K := K) (L := L) n hmu u.1 u.2
      have hzeta_pow : zeta ^ (n : ℕ) = 1 := by
        apply (Units.map_injective (f := (algebraMap K L).toMonoidHom)
          (algebraMap K L).injective)
        calc
          Units.map (algebraMap K L).toMonoidHom (zeta ^ (n : ℕ)) =
              (Units.map (algebraMap K L).toMonoidHom zeta) ^ (n : ℕ) :=
            map_pow (Units.map (algebraMap K L).toMonoidHom) zeta (n : ℕ)
          _ = u.1 ^ (n : ℕ) := by rw [hzeta]
          _ = 1 := u.2
          _ = Units.map (algebraMap K L).toMonoidHom 1 :=
            (map_one (Units.map (algebraMap K L).toMonoidHom)).symm
      exact ⟨⟨zeta, hzeta_pow⟩, Subtype.ext hzeta⟩⟩

/-- For a group killed by `n`, restricting a `Kˣ`-valued character to
`μₙ(K)` loses no information. -/
def unitCharactersEquivNthRoots
    {G K : Type*} [CommGroup G] [Field K]
    (n : ℕ+) (hexponent : ∀ g : G, g ^ (n : ℕ) = 1) :
    (G →* Kˣ) ≃* (G →* nthRootsSubgroup K (n : ℕ)) where
  toFun := characterToNthRoots n hexponent
  invFun χ := (nthRootsSubgroup K (n : ℕ)).subtype.comp χ
  left_inv φ := by
    apply MonoidHom.ext
    intro g
    rfl
  right_inv χ := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    rfl
  map_mul' φ ψ := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    rfl

/-- Finite abelian duality with the character codomain restricted to the
actual `n`-th roots of unity in an extension field. -/
theorem finiteNthRootsCharacterDuality
    {G K L : Type*} [CommGroup G] [Finite G]
    [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1) :
    Nonempty ((G →* nthRootsSubgroup L (n : ℕ)) ≃* G) := by
  let rootsEquiv := nthRootsSubgroupEquivOfPrimitiveRoots K L n hmu
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨zeta, hzeta⟩ := hmu
  have hzeta_primitive : IsPrimitiveRoot zeta (n : ℕ) :=
    (mem_primitiveRoots n.pos).1 hzeta
  let : HasEnoughRootsOfUnity K (n : ℕ) :=
    { prim := ⟨zeta, hzeta_primitive⟩
      cyc := rootsOfUnity.isCyclic K (n : ℕ) }
  have hexponent_dvd : Monoid.exponent G ∣ (n : ℕ) :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (fun g => by
      simpa only using hexponent g)
  let : HasEnoughRootsOfUnity K (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_dvd K hexponent_dvd
  obtain ⟨dual⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G K
  exact ⟨(rootsEquiv.monoidHomCongrRight (M := G)).symm |>.trans
    (unitCharactersEquivNthRoots n hexponent).symm |>.trans dual⟩

/-- The same separation result with values in the roots of unity of an
extension field `L`. -/
theorem exists_nthRoots_character_apply_ne_one_in_extension
    {G K L : Type*} [CommGroup G] [Finite G]
    [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    {g : G} (hg : g ≠ 1) :
    ∃ χ : G →* nthRootsSubgroup L (n : ℕ), χ g ≠ 1 := by
  obtain ⟨χ, hχ⟩ :=
    exists_nthRoots_character_apply_ne_one n hmu hexponent hg
  refine ⟨(nthRootsSubgroupMap K L (n : ℕ)).comp χ, ?_⟩
  intro h
  apply hχ
  apply nthRootsSubgroupMap_injective K L (n : ℕ)
  simpa using h

/-- Transpose a character equivalence by evaluation. -/
def transposeCharacterEquiv
    {G R M : Type*} [CommGroup G] [CommGroup R] [CommGroup M]
    (e : R ≃* (G →* M)) : G →* (R →* M) where
  toFun g :=
    { toFun := fun r => e r g
      map_one' := by simp
      map_mul' := by
        intro r s
        exact congrArg (fun χ : G →* M => χ g) (map_mul e r s) }
  map_one' := by
    apply MonoidHom.ext
    intro r
    exact map_one (e r)
  map_mul' := by
    intro g h
    apply MonoidHom.ext
    intro r
    exact map_mul (e r) g h

/-- The transposed character equivalence evaluates by pairing with the original character. -/
@[simp] theorem transposeCharacterEquiv_apply
    {G R M : Type*} [CommGroup G] [CommGroup R] [CommGroup M]
    (e : R ≃* (G →* M)) (g : G) (r : R) :
    transposeCharacterEquiv e g r = e r g :=
  rfl

/-- Nondegeneracy on the Galois side of the finite Kummer pairing.  This is
the injectivity source needed before the cardinality step can upgrade the
transpose to the canonical isomorphism in the Kummer correspondence. -/
theorem transposeCharacterEquiv_injective
    {G R K L : Type*} [CommGroup G] [Finite G] [CommGroup R]
    [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    (e : R ≃* (G →* nthRootsSubgroup L (n : ℕ))) :
    Function.Injective (transposeCharacterEquiv e) := by
  intro g h hgh
  apply div_eq_one.mp
  by_contra hdiv
  obtain ⟨χ, hχ⟩ :=
    exists_nthRoots_character_apply_ne_one_in_extension
      (G := G) (K := K) (L := L) n hmu hexponent hdiv
  obtain ⟨r, hr⟩ := e.surjective χ
  have hquotient : transposeCharacterEquiv e (g / h) = 1 := by
    rw [map_div, hgh]
    exact div_self' (transposeCharacterEquiv e h)
  have hvalue := congrArg
    (fun ψ : R →* nthRootsSubgroup L (n : ℕ) => ψ r) hquotient
  change e r (g / h) = 1 at hvalue
  apply hχ
  simpa only [hr] using hvalue

/-- The finite cardinality step upgrades nondegeneracy of the transposed
Kummer pairing to surjectivity.  The needed equality of cardinalities is
produced by finite abelian duality; it is not assumed. -/
theorem transposeCharacterEquiv_surjective
    {G R K L : Type*} [CommGroup G] [Finite G] [CommGroup R]
    [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    (e : R ≃* (G →* nthRootsSubgroup L (n : ℕ))) :
    Function.Surjective (transposeCharacterEquiv e) := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let : Finite (G →* nthRootsSubgroup L (n : ℕ)) :=
    Finite.of_injective
      (fun χ : G →* nthRootsSubgroup L (n : ℕ) =>
        (χ : G → nthRootsSubgroup L (n : ℕ))) DFunLike.coe_injective
  let : Finite R := Finite.of_equiv
    (G →* nthRootsSubgroup L (n : ℕ)) e.symm.toEquiv
  have hRexponent : ∀ r : R, r ^ (n : ℕ) = 1 := by
    intro r
    apply e.injective
    rw [map_pow, map_one]
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    exact (e r g).2
  obtain ⟨dualR⟩ := finiteNthRootsCharacterDuality
    (G := R) (K := K) (L := L) n hmu hRexponent
  obtain ⟨dualG⟩ := finiteNthRootsCharacterDuality
    (G := G) (K := K) (L := L) n hmu hexponent
  let targetEquivG : (R →* nthRootsSubgroup L (n : ℕ)) ≃ G :=
    dualR.toEquiv.trans (e.toEquiv.trans dualG.toEquiv)
  exact (transposeCharacterEquiv_injective n hmu hexponent e).surjective_of_finite
    targetEquivG.symm

/-- The canonical finite Kummer transpose equivalence.  This is the finite
perfect-pairing equivalence underlying the Galois-group isomorphism; it
does not yet assert the subgroup/extension lattice endpoint. -/
def transposeCharacterMulEquiv
    {G R K L : Type*} [CommGroup G] [Finite G] [CommGroup R]
    [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (hexponent : ∀ g : G, g ^ (n : ℕ) = 1)
    (e : R ≃* (G →* nthRootsSubgroup L (n : ℕ))) :
    G ≃* (R →* nthRootsSubgroup L (n : ℕ)) :=
  MulEquiv.ofBijective (transposeCharacterEquiv e)
    ⟨transposeCharacterEquiv_injective n hmu hexponent e,
      transposeCharacterEquiv_surjective n hmu hexponent e⟩

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.RadicalExtension
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# the radical-extension construction

Let `Delta` be a subgroup of `Kˣ`.  Inside a fixed separable closure `Omega/K`,
we adjoin *all* roots `beta` of the equations `beta ^ n = a`, for `a ∈ Delta`.
Using all roots makes the construction independent of choices and visibly
stable under `Gal(Omega/K)`.

The hypothesis `(n : K) ≠ 0` is the usual assumption that `n` is prime to
the characteristic.  It is used exactly to make `X ^ n - a` separable.  The
primitive-root hypothesis is used later to make the resulting Galois group
abelian of exponent dividing `n`.
-/

noncomputable section

namespace KummerTheory

section RadicalExtension

open Polynomial

variable {K Omega : Type*} [Field K] [Field Omega] [Algebra K Omega]

/-- The subgroup `Kˣ^n` of `n`-th powers in the unit group. -/
def unitNthPowersSubgroup (K : Type*) [Field K] (n : ℕ+) : Subgroup Kˣ :=
  (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range

/-- A unit lies in the unit power subgroup exactly when it is an `n`th power of a unit. -/
@[simp] theorem mem_unitNthPowersSubgroup_iff
    (n : ℕ+) {a : Kˣ} :
    a ∈ unitNthPowersSubgroup K n ↔ ∃ b : Kˣ, b ^ (n : ℕ) = a :=
  Iff.rfl

/-- The subgroup-side objects in the Kummer correspondence: subgroups `Delta ≤ Kˣ`
containing `Kˣ^n`. -/
def KummerSubgroup (K : Type*) [Field K] (n : ℕ+) :=
  {Delta : Subgroup Kˣ // unitNthPowersSubgroup K n ≤ Delta}

/-- All roots in `Omega` of the Kummer equations belonging to `Delta`. -/
def kummerRootSet (n : ℕ+) (Delta : Subgroup Kˣ) : Set Omega :=
  {beta | ∃ a : Delta,
    beta ^ (n : ℕ) = algebraMap K Omega (a.1 : K)}

/-- The field `K(√[n]{Delta})` inside the chosen separable closure. -/
def kummerRadicalExtension (n : ℕ+) (Delta : Subgroup Kˣ) :
    IntermediateField K Omega :=
  IntermediateField.adjoin K (kummerRootSet (K := K) (Omega := Omega) n Delta)

/-- Every prescribed Kummer equation has a root in the separable closure.
This is the only point where the characteristic hypothesis is needed. -/
theorem exists_kummerRootSet
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0) (Delta : Subgroup Kˣ) (a : Delta) :
    ∃ beta : Omega,
      beta ∈ kummerRootSet (K := K) (Omega := Omega) n Delta ∧
        beta ^ (n : ℕ) = algebraMap K Omega (a.1 : K) := by
  let aOmega : Omega := algebraMap K Omega (a.1 : K)
  have haOmega : aOmega ≠ 0 :=
    (_root_.map_ne_zero (algebraMap K Omega)).2 a.1.ne_zero
  have hnOmega : ((n : ℕ) : Omega) ≠ 0 := by
    rw [← map_natCast (algebraMap K Omega)]
    exact (_root_.map_ne_zero (algebraMap K Omega)).2 hn
  let : IsSepClosed Omega := IsSepClosure.sep_closed K
  obtain ⟨beta, hbeta⟩ := IsSepClosed.exists_root
    (X ^ (n : ℕ) - C aOmega)
    (by rw [degree_X_pow_sub_C n.pos]; exact_mod_cast n.ne_zero)
    (separable_X_pow_sub_C aOmega hnOmega haOmega)
  have hpow : beta ^ (n : ℕ) = aOmega := by
    apply sub_eq_zero.mp
    simpa [IsRoot.def, aOmega] using hbeta
  exact ⟨beta, ⟨a, hpow⟩, hpow⟩

/-- Every element of `Delta` acquires an `n`-th root in the constructed
field.  This is the elementary inclusion `Delta ≤ Delta_{K(√[n]{Delta})}`
in the Kummer correspondence. -/
theorem le_finiteKummerRadicalSubgroup_kummerRadicalExtension
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0) (Delta : Subgroup Kˣ) :
    Delta ≤ finiteKummerRadicalSubgroup
      (K := K) (L := kummerRadicalExtension (K := K) (Omega := Omega) n Delta) n := by
  intro a ha
  let aDelta : Delta := ⟨a, ha⟩
  obtain ⟨beta, hbeta, hpow⟩ :=
    exists_kummerRootSet (K := K) (Omega := Omega) n hn Delta aDelta
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta
  let betaE : E :=
    ⟨beta, IntermediateField.subset_adjoin K
      (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩
  have hbetaE : betaE ≠ 0 := by
    intro hzero
    have hbeta_zero : beta = 0 := congrArg Subtype.val hzero
    have hmap_zero : algebraMap K Omega (a : K) = 0 := by
      rw [← hpow, hbeta_zero, zero_pow n.ne_zero]
    exact ((_root_.map_ne_zero (algebraMap K Omega)).2 a.ne_zero) hmap_zero
  refine ⟨Units.mk0 betaE hbetaE, ?_⟩
  apply Units.ext
  apply Subtype.ext
  exact hpow

/-- In particular, for an admissible subgroup-side object, the radical
subgroup recovered from its field still contains `Kˣ^n`. -/
theorem unitNthPowersSubgroup_le_constructedRadical
    [IsSepClosure K Omega]
    (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0) (Delta : KummerSubgroup K n) :
    unitNthPowersSubgroup K n ≤ finiteKummerRadicalSubgroup
      (K := K)
      (L := kummerRadicalExtension (K := K) (Omega := Omega) n Delta.1) n :=
  Delta.2.trans
    (le_finiteKummerRadicalSubgroup_kummerRadicalExtension n hn Delta.1)

/-- A Kummer root is nonzero because its prescribed power is a unit. -/
theorem kummerRootSet_ne_zero
    (n : ℕ+) (Delta : Subgroup Kˣ) {beta : Omega}
    (hbeta : beta ∈ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    beta ≠ 0 := by
  obtain ⟨a, ha⟩ := hbeta
  intro hzero
  have : algebraMap K Omega (a.1 : K) = 0 := by
    rw [← ha, hzero, zero_pow n.ne_zero]
  exact ((_root_.map_ne_zero (algebraMap K Omega)).2 a.1.ne_zero) this

/-- Every `K`-automorphism of the separable closure preserves the full root
set. -/
theorem kummerRootSet_mapsTo
    (n : ℕ+) (Delta : Subgroup Kˣ) (sigma : Gal(Omega/K)) :
    Set.MapsTo sigma
      (kummerRootSet (K := K) (Omega := Omega) n Delta)
      (kummerRootSet (K := K) (Omega := Omega) n Delta) := by
  rintro beta ⟨a, hbeta⟩
  refine ⟨a, ?_⟩
  calc
    sigma beta ^ (n : ℕ) = sigma (beta ^ (n : ℕ)) :=
      (map_pow sigma beta (n : ℕ)).symm
    _ = sigma (algebraMap K Omega (a.1 : K)) := congrArg sigma hbeta
    _ = algebraMap K Omega (a.1 : K) := sigma.commutes (a.1 : K)

/-- Because inverse automorphisms preserve the same equations, the root set
is carried onto itself, not merely into itself. -/
theorem kummerRootSet_image
    (n : ℕ+) (Delta : Subgroup Kˣ) (sigma : Gal(Omega/K)) :
    sigma '' kummerRootSet (K := K) (Omega := Omega) n Delta =
      kummerRootSet (K := K) (Omega := Omega) n Delta := by
  apply Set.Subset.antisymm
  · rintro _ ⟨beta, hbeta, rfl⟩
    exact kummerRootSet_mapsTo n Delta sigma hbeta
  · intro beta hbeta
    refine ⟨sigma.symm beta, kummerRootSet_mapsTo n Delta sigma.symm hbeta, ?_⟩
    exact sigma.apply_symm_apply beta

/-- The actual radical field is stable under every automorphism of the
separable closure. -/
theorem kummerRadicalExtension_map
    (n : ℕ+) (Delta : Subgroup Kˣ) (sigma : Gal(Omega/K)) :
    (kummerRadicalExtension (K := K) (Omega := Omega) n Delta).map sigma =
      kummerRadicalExtension (K := K) (Omega := Omega) n Delta := by
  rw [kummerRadicalExtension, IntermediateField.adjoin_map]
  congr 1
  exact kummerRootSet_image n Delta sigma

/-- The stability just proved is precisely normality over `K`. -/
theorem kummerRadicalExtension_normal
    [IsSepClosure K Omega]
    (n : ℕ+) (Delta : Subgroup Kˣ) :
    Normal K (kummerRadicalExtension (K := K) (Omega := Omega) n Delta) := by
  rw [IntermediateField.normal_iff_forall_map_eq']
  exact kummerRadicalExtension_map n Delta

/-- The extension `K(√[n]{Delta})/K` is Galois.  Separability comes from the
ambient separable closure and normality from invariance of the full root
set. -/
theorem kummerRadicalExtension_isGalois
    [IsSepClosure K Omega]
    (n : ℕ+) (Delta : Subgroup Kˣ) :
    IsGalois K (kummerRadicalExtension (K := K) (Omega := Omega) n Delta) := by
  rw [isGalois_iff]
  exact ⟨inferInstance, kummerRadicalExtension_normal n Delta⟩

/-- On every radical generator, two automorphisms commute.  The quotient
`sigma(beta) / beta` is an `n`-th root of unity, hence lies in and is fixed
by the base field under the primitive-root hypothesis. -/
theorem kummerRadicalExtension_generator_commute
    [IsSepClosure K Omega]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : Subgroup Kˣ)
    (sigma tau : Gal(kummerRadicalExtension (K := K) (Omega := Omega) n Delta/K))
    {beta : Omega}
    (hbeta : beta ∈ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    (sigma * tau)
        ⟨beta, IntermediateField.subset_adjoin K
          (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩ =
      (tau * sigma)
        ⟨beta, IntermediateField.subset_adjoin K
          (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩ := by
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta
  let betaE : E :=
    ⟨beta, IntermediateField.subset_adjoin K
      (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩
  let betaUnit : Eˣ := Units.mk0 betaE (by
    intro hzero
    apply kummerRootSet_ne_zero n Delta hbeta
    exact congrArg Subtype.val hzero)
  obtain ⟨a, ha⟩ := hbeta
  have hpow : betaUnit ^ (n : ℕ) =
      Units.map (algebraMap K E).toMonoidHom a.1 := by
    apply Units.ext
    apply Subtype.ext
    exact ha
  have hpow_fixed : ∀ rho : Gal(E/K),
      rho • (betaUnit ^ (n : ℕ)) = betaUnit ^ (n : ℕ) := by
    intro rho
    rw [hpow]
    exact RadicalDatum.smul_algebraMap_unit (K := K) (L := E) rho a.1
  let hbase : NthRootsOfUnityInBase (K := K) (L := E) n :=
    nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := E) n hmu
  have hquot_pow (rho : Gal(E/K)) :
      rootQuotient (K := K) (L := E) betaUnit rho ^ (n : ℕ) = 1 :=
    rootQuotient_pow_eq_one_of_pow_fixed (K := K) (L := E) hpow_fixed rho
  have hquot_fixed (rho eta : Gal(E/K)) :
      eta • rootQuotient (K := K) (L := E) betaUnit rho =
        rootQuotient (K := K) (L := E) betaUnit rho :=
    nthRootsOfUnity_fixed (K := K) (L := E) n hbase eta _ (hquot_pow rho)
  have hquot_commute :
      rootQuotient (K := K) (L := E) betaUnit (sigma * tau) =
        rootQuotient (K := K) (L := E) betaUnit (tau * sigma) := by
    rw [rootQuotient_mul, rootQuotient_mul,
      hquot_fixed tau sigma, hquot_fixed sigma tau, mul_comm]
  have hunit_commute : (sigma * tau) • betaUnit = (tau * sigma) • betaUnit := by
    rw [← rootQuotient_mul_right (K := K) (L := E) betaUnit (sigma * tau),
      ← rootQuotient_mul_right (K := K) (L := E) betaUnit (tau * sigma),
      hquot_commute]
  exact congrArg Units.val hunit_commute

/-- Hence `Gal(K(√[n]{Delta})/K)` is commutative.  Equality is checked on
the radical generators of the adjoin. -/
theorem kummerRadicalExtension_isMulCommutative
    [IsSepClosure K Omega]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : Subgroup Kˣ) :
    IsMulCommutative Gal(kummerRadicalExtension (K := K) (Omega := Omega) n Delta/K) := by
  refine ⟨⟨fun sigma tau => ?_⟩⟩
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext K
  intro beta hbeta
  exact kummerRadicalExtension_generator_commute n hmu Delta sigma tau hbeta

/-- On every radical generator, the `n`-th power of an automorphism is the
identity. -/
theorem kummerRadicalExtension_generator_pow_eq_one
    [IsSepClosure K Omega]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : Subgroup Kˣ)
    (sigma : Gal(kummerRadicalExtension (K := K) (Omega := Omega) n Delta/K))
    {beta : Omega}
    (hbeta : beta ∈ kummerRootSet (K := K) (Omega := Omega) n Delta) :
    (sigma ^ (n : ℕ))
        ⟨beta, IntermediateField.subset_adjoin K
          (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩ =
      ⟨beta, IntermediateField.subset_adjoin K
        (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩ := by
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta
  let betaE : E :=
    ⟨beta, IntermediateField.subset_adjoin K
      (kummerRootSet (K := K) (Omega := Omega) n Delta) hbeta⟩
  let betaUnit : Eˣ := Units.mk0 betaE (by
    intro hzero
    apply kummerRootSet_ne_zero n Delta hbeta
    exact congrArg Subtype.val hzero)
  obtain ⟨a, ha⟩ := hbeta
  have hpow : betaUnit ^ (n : ℕ) =
      Units.map (algebraMap K E).toMonoidHom a.1 := by
    apply Units.ext
    apply Subtype.ext
    exact ha
  have hpow_fixed : ∀ rho : Gal(E/K),
      rho • (betaUnit ^ (n : ℕ)) = betaUnit ^ (n : ℕ) := by
    intro rho
    rw [hpow]
    exact RadicalDatum.smul_algebraMap_unit (K := K) (L := E) rho a.1
  let hbase : NthRootsOfUnityInBase (K := K) (L := E) n :=
    nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := E) n hmu
  let q : Eˣ := rootQuotient (K := K) (L := E) betaUnit sigma
  have hq_pow : q ^ (n : ℕ) = 1 :=
    rootQuotient_pow_eq_one_of_pow_fixed (K := K) (L := E) hpow_fixed sigma
  have hq_fixed (rho : Gal(E/K)) : rho • q = q :=
    nthRootsOfUnity_fixed (K := K) (L := E) n hbase rho q hq_pow
  have hquot_pow : ∀ m : ℕ,
      rootQuotient (K := K) (L := E) betaUnit (sigma ^ m) = q ^ m := by
    intro m
    induction m with
    | zero => simp [q]
    | succ m ih =>
        rw [pow_succ, rootQuotient_mul, hq_fixed, ih]
        exact (pow_succ' q m).symm
  have hquot_one :
      rootQuotient (K := K) (L := E) betaUnit (sigma ^ (n : ℕ)) = 1 := by
    rw [hquot_pow, hq_pow]
  have hunit_fixed : (sigma ^ (n : ℕ)) • betaUnit = betaUnit :=
    (rootQuotient_eq_one_iff (K := K) (L := E) betaUnit
      (sigma ^ (n : ℕ))).1 hquot_one
  exact congrArg Units.val hunit_fixed

/-- Every element of the Galois group has `n`-th power one. -/
theorem kummerRadicalExtension_galois_pow_eq_one
    [IsSepClosure K Omega]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : Subgroup Kˣ)
    (sigma : Gal(kummerRadicalExtension (K := K) (Omega := Omega) n Delta/K)) :
    sigma ^ (n : ℕ) = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext K
  intro beta hbeta
  exact kummerRadicalExtension_generator_pow_eq_one n hmu Delta sigma hbeta

/-- the Kummer correspondence, forward construction: adjoining the radicals attached to
`Delta` produces an abelian Galois extension. -/
theorem kummerRadicalExtension_isAbelianGalois
    [IsSepClosure K Omega]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : Subgroup Kˣ) :
    IsAbelianGalois K
      (kummerRadicalExtension (K := K) (Omega := Omega) n Delta) where
  toIsGalois := kummerRadicalExtension_isGalois n Delta
  toIsMulCommutative := kummerRadicalExtension_isMulCommutative n hmu Delta

end RadicalExtension

end KummerTheory

end

end

-- Begin source: GaloisCohomology.Kummer.Concrete.RestrictedFinite
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# finite restricted Kummer pairing

Let `Delta ≤ Kˣ` contain `Kˣ^n`, and suppose every element of `Delta` has
an `n`-th root in a finite Galois extension `L/K`.  This file restricts the
actual finite Kummer character to

`Delta / Kˣ^n → Hom(Gal(L/K), μₙ(L))`.

The exact kernel theorem for the actual radical subgroup proves this
restricted map injective.  We then transpose the pairing.  If `L` is
generated by the roots belonging to `Delta`, the transpose is injective
because an automorphism in its kernel fixes every generator.

No character-surjectivity or lattice-correspondence conclusion is assumed.
-/

noncomputable section

namespace KummerTheory

section RestrictedFiniteKummer

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The copy of `Kˣ^n` inside an admissible subgroup `Delta`. -/
def restrictedNthPowersSubgroup
    (n : ℕ+) (Delta : KummerSubgroup K n) : Subgroup Delta.1 :=
  (unitNthPowersSubgroup K n).comap Delta.1.subtype

/-- Restricted power-subgroup membership is characterized by an `n`th-power
witness in the restricted group. -/
@[simp] theorem mem_restrictedNthPowersSubgroup_iff
    (n : ℕ+) (Delta : KummerSubgroup K n) {a : Delta.1} :
    a ∈ restrictedNthPowersSubgroup n Delta ↔
      ∃ b : Kˣ, b ^ (n : ℕ) = a.1 :=
  Iff.rfl

/-- The subgroup-side quotient `Delta / Kˣ^n` from the Kummer correspondence. -/
def RestrictedRadicalQuotient
    (n : ℕ+) (Delta : KummerSubgroup K n) :=
  Delta.1 ⧸ restrictedNthPowersSubgroup n Delta

/-- The commutative group structure on the named restricted radical
quotient. -/
instance restrictedRadicalQuotient_commGroupInstance
    (n : ℕ+) (Delta : KummerSubgroup K n) :
    CommGroup (RestrictedRadicalQuotient n Delta) := by
  change CommGroup (Delta.1 ⧸ restrictedNthPowersSubgroup n Delta)
  infer_instance

/-- Comparison with the group-library presentation of the restricted
radical quotient. -/
def restrictedRadicalQuotientMulEquiv
    (n : ℕ+) (Delta : KummerSubgroup K n) :
    RestrictedRadicalQuotient n Delta ≃*
      (Delta.1 ⧸ restrictedNthPowersSubgroup n Delta) :=
  MulEquiv.refl _

/-- The canonical projection to the named restricted radical quotient. -/
def restrictedRadicalQuotientMk
    (n : ℕ+) (Delta : KummerSubgroup K n) :
    Delta.1 →* RestrictedRadicalQuotient n Delta :=
  QuotientGroup.mk' (restrictedNthPowersSubgroup n Delta)

/-- A restricted radical class is trivial exactly when its representative is a
restricted `n`th power. -/
@[simp]
theorem restrictedRadicalQuotientMk_eq_one_iff
    (n : ℕ+) (Delta : KummerSubgroup K n) (a : Delta.1) :
    restrictedRadicalQuotientMk n Delta a = 1 ↔
      a ∈ restrictedNthPowersSubgroup n Delta := by
  change
    (QuotientGroup.mk' (restrictedNthPowersSubgroup n Delta)) a = 1 ↔ _
  exact QuotientGroup.eq_one_iff a

/-- Equality in the restricted radical quotient is characterized by a restricted power ratio. -/
@[simp]
theorem restrictedRadicalQuotientMk_eq_iff
    (n : ℕ+) (Delta : KummerSubgroup K n) (a b : Delta.1) :
    restrictedRadicalQuotientMk n Delta a =
        restrictedRadicalQuotientMk n Delta b ↔
      a / b ∈ restrictedNthPowersSubgroup n Delta := by
  change
    (QuotientGroup.mk' (restrictedNthPowersSubgroup n Delta)) a =
        (QuotientGroup.mk' (restrictedNthPowersSubgroup n Delta)) b ↔ _
  exact QuotientGroup.eq_iff_div_mem

/-- Every restricted radical class has a representative in `Delta`. -/
theorem restrictedRadicalQuotientMk_surjective
    (n : ℕ+) (Delta : KummerSubgroup K n) :
    Function.Surjective (restrictedRadicalQuotientMk n Delta) := by
  change Function.Surjective
    (QuotientGroup.mk' (restrictedNthPowersSubgroup n Delta))
  exact QuotientGroup.mk'_surjective _

/-- Eliminate a restricted radical quotient through canonical
representatives. -/
theorem restrictedRadicalQuotient_inductionOn
    (n : ℕ+) (Delta : KummerSubgroup K n)
    {motive : RestrictedRadicalQuotient n Delta → Prop}
    (q : RestrictedRadicalQuotient n Delta)
    (mk : ∀ a : Delta.1,
      motive (restrictedRadicalQuotientMk n Delta a)) :
    motive q := by
  exact QuotientGroup.induction_on' q mk

/-- Descend a homomorphism through the named restricted radical quotient. -/
def restrictedRadicalQuotientLift {M : Type*} [Group M]
    (n : ℕ+) (Delta : KummerSubgroup K n) (f : Delta.1 →* M)
    (hf : restrictedNthPowersSubgroup n Delta ≤ MonoidHom.ker f) :
    RestrictedRadicalQuotient n Delta →* M :=
  (QuotientGroup.lift (restrictedNthPowersSubgroup n Delta) f hf).comp
    (restrictedRadicalQuotientMulEquiv n Delta).toMonoidHom

/-- The restricted radical lift evaluates on quotient representatives by the chosen lift. -/
@[simp]
theorem restrictedRadicalQuotientLift_mk {M : Type*} [Group M]
    (n : ℕ+) (Delta : KummerSubgroup K n) (f : Delta.1 →* M)
    (hf : restrictedNthPowersSubgroup n Delta ≤ MonoidHom.ker f)
    (a : Delta.1) :
    restrictedRadicalQuotientLift n Delta f hf
        (restrictedRadicalQuotientMk n Delta a) = f a :=
  rfl

/-- The field-level fixed-roots hypothesis supplied by a primitive root in
the base field. -/
theorem restrictedKummerFixed
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    ∀ sigma : Gal(L/K), ∀ u : Lˣ,
      u ^ (n : ℕ) = 1 → sigma • u = u :=
  nthRootsOfUnity_fixed (K := K) (L := L) n
    (nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := L) n hmu)

/-- Include the specified subgroup into the actual radical subgroup of
`L/K`. -/
def restrictedRadicalInclusion
    (n : ℕ+) (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    Delta.1 →* (chosenFiniteKummerRadicalDatum (K := K) (L := L) n).carrier :=
  Subgroup.inclusion hDelta

/-- The Kummer character restricted from the actual radical subgroup to
the prescribed subgroup `Delta`. -/
def restrictedSubgroupKummerCharacter
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    Delta.1 →* (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) :=
  ((chosenFiniteKummerRadicalDatum (K := K) (L := L) n).kummerCharacterWithoutSection
    (restrictedKummerFixed n hmu)).comp
      (restrictedRadicalInclusion n Delta hDelta)

/-- The restricted subgroup character has exactly the expected kernel `Kˣ^n`.
This is inherited from the exact kernel theorem on the actual radical
subgroup; it is not an additional hypothesis. -/
theorem ker_restrictedSubgroupKummerCharacter
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    MonoidHom.ker (restrictedSubgroupKummerCharacter n hmu Delta hDelta) =
      restrictedNthPowersSubgroup n Delta := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
  let hfixed := restrictedKummerFixed (K := K) (L := L) n hmu
  apply le_antisymm
  · intro a ha
    have hinc : restrictedRadicalInclusion n Delta hDelta a ∈
        MonoidHom.ker (D.kummerCharacterWithoutSection hfixed) := by
      simpa [restrictedSubgroupKummerCharacter, D, hfixed] using ha
    have hpowers : restrictedRadicalInclusion n Delta hDelta a ∈
        D.ambientNthPowersSubgroup := by
      rw [← D.ker_kummerCharacterWithoutSection_eq_ambientNthPowers hfixed]
      exact hinc
    exact (mem_restrictedNthPowersSubgroup_iff n Delta).2
      ((D.mem_ambientNthPowersSubgroup_iff).1 hpowers)
  · intro a ha
    have hpowers : restrictedRadicalInclusion n Delta hDelta a ∈
        D.ambientNthPowersSubgroup :=
      (D.mem_ambientNthPowersSubgroup_iff).2
        ((mem_restrictedNthPowersSubgroup_iff n Delta).1 ha)
    have hker : restrictedRadicalInclusion n Delta hDelta a ∈
        MonoidHom.ker (D.kummerCharacterWithoutSection hfixed) := by
      rw [D.ker_kummerCharacterWithoutSection_eq_ambientNthPowers hfixed]
      exact hpowers
    simpa [restrictedSubgroupKummerCharacter, D, hfixed] using hker

/-- The restricted character descended to `Delta / Kˣ^n`. -/
def restrictedQuotientKummerCharacter
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    RestrictedRadicalQuotient n Delta →*
      (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) :=
  restrictedRadicalQuotientLift n Delta
    (restrictedSubgroupKummerCharacter n hmu Delta hDelta)
    (by rw [ker_restrictedSubgroupKummerCharacter n hmu Delta hDelta])

/-- The restricted Kummer character is computed on a quotient representative by
its root character. -/
@[simp] theorem restrictedQuotientKummerCharacter_mk
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (a : Delta.1) :
    restrictedQuotientKummerCharacter n hmu Delta hDelta
        (restrictedRadicalQuotientMk n Delta a) =
      restrictedSubgroupKummerCharacter n hmu Delta hDelta a :=
  rfl

/-- Exactness of the subgroup-level kernel makes the restricted quotient character
injective. -/
theorem restrictedQuotientKummerCharacter_injective
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    Function.Injective (restrictedQuotientKummerCharacter n hmu Delta hDelta) := by
  intro q r hqr
  revert hqr
  refine restrictedRadicalQuotient_inductionOn
    (motive := fun q =>
      restrictedQuotientKummerCharacter n hmu Delta hDelta q =
          restrictedQuotientKummerCharacter n hmu Delta hDelta r →
        q = r)
    n Delta q ?_
  intro a
  refine restrictedRadicalQuotient_inductionOn
    (motive := fun r =>
      restrictedQuotientKummerCharacter n hmu Delta hDelta
          (restrictedRadicalQuotientMk n Delta a) =
          restrictedQuotientKummerCharacter n hmu Delta hDelta r →
        restrictedRadicalQuotientMk n Delta a = r)
    n Delta r ?_
  intro b hab
  apply (restrictedRadicalQuotientMk_eq_iff n Delta a b).2
  rw [← ker_restrictedSubgroupKummerCharacter n hmu Delta hDelta]
  have hab' :
      restrictedSubgroupKummerCharacter n hmu Delta hDelta a =
        restrictedSubgroupKummerCharacter n hmu Delta hDelta b := by
    exact hab
  rw [MonoidHom.mem_ker, map_div, hab']
  exact div_self' (restrictedSubgroupKummerCharacter n hmu Delta hDelta b)

/-- Transpose the restricted Kummer pairing by evaluation. -/
def restrictedKummerTranspose
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n) :
    Gal(L/K) →*
      (RestrictedRadicalQuotient n Delta →* nthRootsSubgroup L (n : ℕ)) where
  toFun sigma :=
    { toFun := fun q => restrictedQuotientKummerCharacter n hmu Delta hDelta q sigma
      map_one' := by simp
      map_mul' := by
        intro q r
        exact congrArg (fun chi : Gal(L/K) →* nthRootsSubgroup L (n : ℕ) => chi sigma)
          (map_mul (restrictedQuotientKummerCharacter n hmu Delta hDelta) q r) }
  map_one' := by
    apply MonoidHom.ext
    intro q
    exact map_one (restrictedQuotientKummerCharacter n hmu Delta hDelta q)
  map_mul' := by
    intro sigma tau
    apply MonoidHom.ext
    intro q
    exact map_mul (restrictedQuotientKummerCharacter n hmu Delta hDelta q) sigma tau

/-- The restricted Kummer transpose evaluates a radical class against the
corresponding character. -/
@[simp] theorem restrictedKummerTranspose_apply
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (sigma : Gal(L/K)) (q : RestrictedRadicalQuotient n Delta) :
    restrictedKummerTranspose n hmu Delta hDelta sigma q =
      restrictedQuotientKummerCharacter n hmu Delta hDelta q sigma :=
  rfl

/-- If the transposed character of `sigma` is trivial, then `sigma` fixes
every actual `n`-th root belonging to `Delta`.  Independence of the root
choice follows from the fact that all `n`-th roots of unity lie in `K`. -/
theorem restrictedKummerTranspose_fixes_root
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (sigma : Gal(L/K))
    (hsigma : restrictedKummerTranspose n hmu Delta hDelta sigma = 1)
    {beta : L}
    (hbeta : beta ∈ kummerRootSet (K := K) (Omega := L) n Delta.1) :
    sigma beta = beta := by
  let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
  let hfixed := restrictedKummerFixed (K := K) (L := L) n hmu
  have hbetaNe : beta ≠ 0 := kummerRootSet_ne_zero n Delta.1 hbeta
  obtain ⟨a, ha⟩ := hbeta
  let aD : D.carrier := restrictedRadicalInclusion n Delta hDelta a
  let betaUnit : Lˣ := Units.mk0 beta hbetaNe
  have hbetaPow : betaUnit ^ (n : ℕ) =
      Units.map (algebraMap K L).toMonoidHom aD.1 := by
    apply Units.ext
    exact ha
  let q : RestrictedRadicalQuotient n Delta :=
    restrictedRadicalQuotientMk n Delta a
  have hvalue : restrictedQuotientKummerCharacter n hmu Delta hDelta q sigma = 1 := by
    have happ := congrArg
      (fun chi : RestrictedRadicalQuotient n Delta →* nthRootsSubgroup L (n : ℕ) =>
        chi q) hsigma
    exact happ
  have hraw : restrictedSubgroupKummerCharacter n hmu Delta hDelta a sigma = 1 := by
    exact hvalue
  have hchosen : D.rootCharacterToMuWithoutSection aD hfixed sigma = 1 := by
    change D.rootCharacterToMuWithoutSection aD hfixed sigma = 1 at hraw
    exact hraw
  have hchosenVal : D.rootCocycle aD sigma = 1 := by
    have hval := congrArg Subtype.val hchosen
    simpa [RadicalDatum.rootCharacterToMuWithoutSection_apply,
      RadicalDatum.rootCharacter_apply] using hval
  have hquotient : rootQuotient (K := K) (L := L) betaUnit sigma = 1 := by
    rw [D.rootQuotient_eq_rootCocycle_of_same_pow hfixed aD hbetaPow sigma]
    exact hchosenVal
  have hunit : sigma • betaUnit = betaUnit :=
    (rootQuotient_eq_one_iff (K := K) (L := L) betaUnit sigma).1 hquotient
  exact congrArg Units.val hunit

/-- If the roots attached to `Delta` generate `L`, the transposed restricted
Kummer pairing is nondegenerate on the Galois side. -/
theorem restrictedKummerTranspose_injective_of_adjoin
    [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (hgenerate : IntermediateField.adjoin K
      (kummerRootSet (K := K) (Omega := L) n Delta.1) = ⊤) :
    Function.Injective (restrictedKummerTranspose n hmu Delta hDelta) := by
  intro sigma tau hsigmaTau
  apply div_eq_one.mp
  let rho : Gal(L/K) := sigma / tau
  have hrhoTranspose : restrictedKummerTranspose n hmu Delta hDelta rho = 1 := by
    rw [show rho = sigma / tau from rfl, map_div, hsigmaTau]
    exact div_self' (restrictedKummerTranspose n hmu Delta hDelta tau)
  have hrho : rho = 1 := by
    apply AlgEquiv.ext
    intro x
    change rho x = x
    have hx : x ∈ IntermediateField.adjoin K
        (kummerRootSet (K := K) (Omega := L) n Delta.1) := by
      rw [hgenerate]
      exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
        exact restrictedKummerTranspose_fixes_root n hmu Delta hDelta rho
          hrhoTranspose hx
    | algebraMap x =>
        exact rho.commutes x
    | add x y hx hy ihx ihy =>
        rw [map_add, ihx, ihy]
    | inv x hx ihx =>
        rw [map_inv₀, ihx]
    | mul x y hx hy ihx ihy =>
        rw [map_mul, ihx, ihy]
  exact hrho

/-- The subgroup quotient `Delta / Kˣ^n` is killed by `n`. -/
theorem restrictedRadicalQuotient_pow_eq_one
    (n : ℕ+) (Delta : KummerSubgroup K n)
    (q : RestrictedRadicalQuotient n Delta) :
    q ^ (n : ℕ) = 1 := by
  refine restrictedRadicalQuotient_inductionOn
    (motive := fun q => q ^ (n : ℕ) = 1) n Delta q ?_
  intro a
  rw [← map_pow]
  exact (restrictedRadicalQuotientMk_eq_one_iff
    n Delta (a ^ (n : ℕ))).2
      ((mem_restrictedNthPowersSubgroup_iff n Delta).2 ⟨a.1, rfl⟩)

/-- At a finite stage, injectivity of the restricted character and of its
transpose force equality of the two finite cardinalities.  Finite abelian
duality then upgrades the restricted character to a surjection. -/
theorem restrictedQuotientKummerCharacter_surjective_of_adjoin
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (hgenerate : IntermediateField.adjoin K
      (kummerRootSet (K := K) (Omega := L) n Delta.1) = ⊤) :
    Function.Surjective (restrictedQuotientKummerCharacter n hmu Delta hDelta) := by
  let G := Gal(L/K)
  let R := RestrictedRadicalQuotient n Delta
  let M := nthRootsSubgroup L (n : ℕ)
  let f : R →* (G →* M) := restrictedQuotientKummerCharacter n hmu Delta hDelta
  let t : G →* (R →* M) := restrictedKummerTranspose n hmu Delta hDelta
  have hf : Function.Injective f :=
    restrictedQuotientKummerCharacter_injective n hmu Delta hDelta
  have ht : Function.Injective t :=
    restrictedKummerTranspose_injective_of_adjoin n hmu Delta hDelta hgenerate
  let : IsMulCommutative G :=
    { is_comm := ⟨fun sigma tau => by
        apply ht
        rw [map_mul, map_mul]
        exact mul_comm (t sigma) (t tau)⟩ }
  let _ : CommGroup G :=
    CommGroup.mk (fun a b => IsMulCommutative.is_comm.comm a b)
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let : Finite (G →* M) :=
    Finite.of_injective
      (fun chi : G →* M => (chi : G → M)) DFunLike.coe_injective
  let : Finite R := Finite.of_injective f hf
  let : Finite (R →* M) :=
    Finite.of_injective
      (fun chi : R →* M => (chi : R → M)) DFunLike.coe_injective
  have hRExponent : ∀ r : R, r ^ (n : ℕ) = 1 :=
    restrictedRadicalQuotient_pow_eq_one n Delta
  have hGExponent : ∀ sigma : G, sigma ^ (n : ℕ) = 1 := by
    intro sigma
    apply ht
    rw [map_pow, map_one]
    apply MonoidHom.ext
    intro r
    apply Subtype.ext
    exact (t sigma r).2
  obtain ⟨dualG⟩ := finiteNthRootsCharacterDuality
    (G := G) (K := K) (L := L) n hmu hGExponent
  obtain ⟨dualR⟩ := finiteNthRootsCharacterDuality
    (G := R) (K := K) (L := L) n hmu hRExponent
  let : Fintype G := Fintype.ofFinite G
  let : Fintype R := Fintype.ofFinite R
  let : Fintype (G →* M) := Fintype.ofFinite (G →* M)
  have hcardRG : Fintype.card R ≤ Fintype.card G :=
    Fintype.card_le_of_injective
      (fun r : R => dualG (f r)) (dualG.injective.comp hf)
  have hcardGR : Fintype.card G ≤ Fintype.card R :=
    Fintype.card_le_of_injective
      (fun sigma : G => dualR (t sigma)) (dualR.injective.comp ht)
  have hcardRHomG : Fintype.card R = Fintype.card (G →* M) := by
    calc
      Fintype.card R = Fintype.card G := Nat.le_antisymm hcardRG hcardGR
      _ = Fintype.card (G →* M) := (Fintype.card_congr dualG.toEquiv).symm
  exact hf.surjective_of_finite (Fintype.equivOfCardEq hcardRHomG)

/-- The finite restricted Kummer character equivalence obtained from the
two nondegeneracy statements and finite duality. -/
def restrictedKummerCharacterMulEquivOfAdjoin
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (hgenerate : IntermediateField.adjoin K
      (kummerRootSet (K := K) (Omega := L) n Delta.1) = ⊤) :
    RestrictedRadicalQuotient n Delta ≃*
      (Gal(L/K) →* nthRootsSubgroup L (n : ℕ)) :=
  MulEquiv.ofBijective (restrictedQuotientKummerCharacter n hmu Delta hDelta)
    ⟨restrictedQuotientKummerCharacter_injective n hmu Delta hDelta,
      restrictedQuotientKummerCharacter_surjective_of_adjoin
        n hmu Delta hDelta hgenerate⟩

/-- Finite inverse endpoint of the Kummer correspondence.

If `L` is generated by the roots attached to `Delta`, then no additional
base-field radical appears in `L`: the actual radical subgroup of `L/K` is
exactly `Delta`.  Surjectivity of the restricted pairing supplies a
`Delta`-class with the same character as an arbitrary actual radical;
the exact kernel theorem says that the two representatives differ by an
ambient `n`-th power, which already belongs to `Delta`. -/
theorem finiteKummerRadicalSubgroup_eq_of_adjoin
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (Delta : KummerSubgroup K n)
    (hDelta : Delta.1 ≤ finiteKummerRadicalSubgroup (K := K) (L := L) n)
    (hgenerate : IntermediateField.adjoin K
      (kummerRootSet (K := K) (Omega := L) n Delta.1) = ⊤) :
    finiteKummerRadicalSubgroup (K := K) (L := L) n = Delta.1 := by
  apply le_antisymm
  · intro a ha
    let D := chosenFiniteKummerRadicalDatum (K := K) (L := L) n
    let hfixed := restrictedKummerFixed (K := K) (L := L) n hmu
    let aD : D.carrier := ⟨a, ha⟩
    let qa : D.RadicalQuotient :=
      D.radicalQuotientMk aD
    obtain ⟨q, hq⟩ :=
      restrictedQuotientKummerCharacter_surjective_of_adjoin
        n hmu Delta hDelta hgenerate
        (D.quotientKummerCharacterWithoutSection hfixed qa)
    obtain ⟨delta, rfl⟩ :=
      restrictedRadicalQuotientMk_surjective n Delta q
    let deltaD : D.carrier := restrictedRadicalInclusion n Delta hDelta delta
    have hcharacters : D.kummerCharacterWithoutSection hfixed deltaD =
        D.kummerCharacterWithoutSection hfixed aD := by
      change D.kummerCharacterWithoutSection hfixed deltaD =
        D.kummerCharacterWithoutSection hfixed aD at hq
      exact hq
    have hclasses :
        D.radicalQuotientMk deltaD = D.radicalQuotientMk aD := by
      apply D.quotientKummerCharacterWithoutSection_injective hfixed
      simpa using hcharacters
    have hdiv : deltaD / aD ∈ D.ambientNthPowersSubgroup :=
      (D.radicalQuotientMk_eq_iff deltaD aD).1 hclasses
    obtain ⟨b, hb⟩ := (D.mem_ambientNthPowersSubgroup_iff).1 hdiv
    have hbDelta : b ^ (n : ℕ) ∈ Delta.1 :=
      Delta.2 ((mem_unitNthPowersSubgroup_iff n).2 ⟨b, rfl⟩)
    have hdeltaDiv : delta.1 / b ^ (n : ℕ) ∈ Delta.1 :=
      div_mem delta.2 hbDelta
    have hdeltaD_coe : (deltaD : Kˣ) = delta.1 := by
      exact Subgroup.coe_inclusion hDelta delta
    have haD_coe : (aD : Kˣ) = a := rfl
    have hb' : b ^ (n : ℕ) = delta.1 / a := by
      calc
        b ^ (n : ℕ) = (deltaD / aD : D.carrier) := hb
        _ = (deltaD : Kˣ) / (aD : Kˣ) := rfl
        _ = delta.1 / a := by rw [hdeltaD_coe, haD_coe]
    have haeq : a = delta.1 / b ^ (n : ℕ) := by
      rw [hb']
      exact (div_div_self' delta.1 a).symm
    rw [haeq]
    exact hdeltaDiv
  · exact hDelta

end RestrictedFiniteKummer

end KummerTheory

end

end
