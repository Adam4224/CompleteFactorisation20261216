-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0062
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayLocalHigherUnitGroup
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Algebra.Ring.Compact
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Sign

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.Basic
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite ray-modulus data

This file contains the finite local data used by ray congruence subgroups.
A full modulus, including a selected set of real places, is defined in
`AlgebraicNumberTheory.RayClass.FullModulus`.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace RayClass

/-- A finite ray modulus. Its finite support records the prime powers
dividing the modulus. -/
abbrev FiniteModulus (K : Type*) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K) →₀ ℕ

/-- Reduction of local integral units modulo the `n`-th power of the maximal
ideal. -/
def localHigherUnitMap
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (v.adicCompletionIntegers K).units →*
      ((v.adicCompletionIntegers K) ⧸
        (IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers K)) ^ n)ˣ :=
  (Units.map
      (Ideal.Quotient.mk
        ((IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers K)) ^ n)).toMonoidHom).comp
    (v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType.toMonoidHom

/-- The local higher unit group `U_v^(n)`. -/
def localHigherUnitGroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.map
    (v.adicCompletionIntegers K).units.subtype
    (localHigherUnitMap v n).ker

theorem mem_localHigherUnitGroup_iff
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (x : (v.adicCompletion K)ˣ) :
    x ∈ localHigherUnitGroup v n ↔
      ∃ y : (v.adicCompletionIntegers K).units,
        (y : (v.adicCompletion K)ˣ) = x ∧
        localHigherUnitMap v n y = 1 := by
  rw [localHigherUnitGroup, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, rfl, MonoidHom.mem_ker.mp hy⟩
  · rintro ⟨y, rfl, hy⟩
    exact ⟨y, MonoidHom.mem_ker.mpr hy, rfl⟩

/-- The zeroth higher unit group is the full group of local integral
units. -/
theorem localHigherUnitGroup_zero
    (v : HeightOneSpectrum (𝓞 K)) :
    localHigherUnitGroup v 0 =
      (v.adicCompletionIntegers K).units := by
  ext x
  rw [mem_localHigherUnitGroup_iff]
  constructor
  · rintro ⟨y, rfl, _hy⟩
    exact y.property
  · intro hx
    let y : (v.adicCompletionIntegers K).units := ⟨x, hx⟩
    refine ⟨y, rfl, ?_⟩
    change Units.map
      (Ideal.Quotient.mk
        ((IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers K)) ^ 0)).toMonoidHom
        ((v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType y) =
      1
    let : Subsingleton
        ((v.adicCompletionIntegers K) ⧸
          (IsLocalRing.maximalIdeal
            (v.adicCompletionIntegers K)) ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    apply Units.ext
    exact Subsingleton.elim _ _

/-- Positivity at a real infinite place.  At a complex place the condition
is vacuous, so this is the whole local multiplicative group. -/
def infinitePositiveSubgroup (v : InfinitePlace K) :
    Subgroup v.Completionˣ where
  carrier := {x | ∀ hv : v.IsReal,
    0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
      hv (x : v.Completion)}
  one_mem' hv := by simp
  mul_mem' {x y} hx hy hv := by
    change 0 <
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
        hv ((x : v.Completion) * (y : v.Completion))
    rw [map_mul]
    exact mul_pos (hx hv) (hy hv)
  inv_mem' {x} hx hv := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_pos.mpr (hx hv)

omit [NumberField K] in
@[simp]
theorem mem_infinitePositiveSubgroup_iff
    (v : InfinitePlace K) (x : v.Completionˣ) :
    x ∈ infinitePositiveSubgroup v ↔
      ∀ hv : v.IsReal,
        0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
          hv (x : v.Completion) :=
  Iff.rfl

/-- The finite idele congruence subgroup attached to a modulus. -/
def finiteCongruenceSubgroup (m : FiniteModulus K) :
    Subgroup (FiniteIdeleGroup K) where
  carrier := {a | ∀ v, a v ∈ localHigherUnitGroup v (m v)}
  one_mem' v := (localHigherUnitGroup v (m v)).one_mem
  mul_mem' ha hb v :=
    (localHigherUnitGroup v (m v)).mul_mem (ha v) (hb v)
  inv_mem' ha v :=
    (localHigherUnitGroup v (m v)).inv_mem (ha v)

@[simp]
theorem mem_finiteCongruenceSubgroup_iff
    (m : FiniteModulus K) (a : FiniteIdeleGroup K) :
    a ∈ finiteCongruenceSubgroup m ↔
      ∀ v, a v ∈ localHigherUnitGroup v (m v) :=
  Iff.rfl

/-- Ideles positive at every real infinite place. -/
def narrowInfiniteCongruenceSubgroup :
    Subgroup (InfiniteIdeleGroup K) :=
  Subgroup.comap ContinuousMulEquiv.piUnits.toMonoidHom
    (Subgroup.pi Set.univ (fun v => infinitePositiveSubgroup v))

omit [NumberField K] in
@[simp]
theorem mem_narrowInfiniteCongruenceSubgroup_iff
    (a : InfiniteIdeleGroup K) :
    a ∈ narrowInfiniteCongruenceSubgroup (K := K) ↔
      ∀ v, ContinuousMulEquiv.piUnits a v ∈
        infinitePositiveSubgroup v := by
  change ContinuousMulEquiv.piUnits a ∈
      Subgroup.pi Set.univ (fun v => infinitePositiveSubgroup v) ↔ _
  rw [Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies]

end RayClass

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.FullModulus
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Ray moduli with selected real places

A ray modulus consists of a finite modulus together with the real places at
which positivity is imposed.  This file defines the corresponding idèle and
idèle-class congruence subgroups without fixing an archimedean convention.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace RayClass

/-- A real infinite place of a number field. -/
abbrev RealPlace (K : Type*) [Field K] [NumberField K] :=
  {v : InfinitePlace K // v.IsReal}

/-- A ray modulus consists of its finite part and the selected real places
at which the positivity condition is imposed. -/
structure Modulus (K : Type*) [Field K] [NumberField K] where
  /-- The finite prime-power part of the modulus. -/
  finitePart : FiniteModulus K
  /-- The real places at which positivity is imposed. -/
  infinitePart : Finset (RealPlace K)

namespace Modulus

/-- The full modulus with a prescribed finite part and no archimedean
positivity condition. -/
def ofFinite (m : FiniteModulus K) : Modulus K where
  finitePart := m
  infinitePart := ∅

/-- The full modulus with a prescribed finite part and positivity at every
real place. -/
noncomputable def narrowOfFinite (m : FiniteModulus K) : Modulus K where
  finitePart := m
  infinitePart := Finset.univ

instance : Zero (Modulus K) where
  zero := ofFinite 0

@[simp]
theorem finitePart_ofFinite (m : FiniteModulus K) :
    (ofFinite m).finitePart = m :=
  rfl

@[simp]
theorem infinitePart_ofFinite (m : FiniteModulus K) :
    (ofFinite m).infinitePart = ∅ :=
  rfl

@[simp]
theorem finitePart_narrowOfFinite (m : FiniteModulus K) :
    (narrowOfFinite m).finitePart = m :=
  rfl

@[simp]
theorem infinitePart_narrowOfFinite (m : FiniteModulus K) :
    (narrowOfFinite m).infinitePart = Finset.univ :=
  rfl

@[simp]
theorem finitePart_zero :
    (0 : Modulus K).finitePart = 0 :=
  rfl

@[simp]
theorem infinitePart_zero :
    (0 : Modulus K).infinitePart = ∅ :=
  rfl

theorem ext {m n : Modulus K}
    (hfinite : m.finitePart = n.finitePart)
    (hinfinite : m.infinitePart = n.infinitePart) :
    m = n := by
  cases m
  cases n
  cases hfinite
  cases hinfinite
  rfl

instance : LE (Modulus K) where
  le m n :=
    m.finitePart ≤ n.finitePart ∧ m.infinitePart ⊆ n.infinitePart

@[simp]
theorem le_iff {m n : Modulus K} :
    m ≤ n ↔
      m.finitePart ≤ n.finitePart ∧ m.infinitePart ⊆ n.infinitePart :=
  Iff.rfl

instance : PartialOrder (Modulus K) where
  le_refl m := ⟨le_rfl, fun _ hx => hx⟩
  le_trans m n p hmn hnp :=
    ⟨hmn.1.trans hnp.1, fun x hx => hnp.2 (hmn.2 hx)⟩
  le_antisymm m n hmn hnm :=
    ext (le_antisymm hmn.1 hnm.1) (by
      apply Finset.ext
      intro x
      exact ⟨fun hx => hmn.2 hx, fun hx => hnm.2 hx⟩)
noncomputable instance : SemilatticeInf (Modulus K) where
  inf m n :=
    { finitePart := m.finitePart ⊓ n.finitePart
      infinitePart := m.infinitePart ∩ n.infinitePart }
  inf_le_left _ _ :=
    ⟨inf_le_left, fun _ hx => (Finset.mem_inter.mp hx).1⟩
  inf_le_right _ _ :=
    ⟨inf_le_right, fun _ hx => (Finset.mem_inter.mp hx).2⟩
  le_inf _ _ _ hmn hmp :=
    ⟨le_inf hmn.1 hmp.1,
      fun _ hx => Finset.mem_inter.mpr ⟨hmn.2 hx, hmp.2 hx⟩⟩

noncomputable instance : SemilatticeSup (Modulus K) where
  sup m n :=
    { finitePart := m.finitePart ⊔ n.finitePart
      infinitePart := m.infinitePart ∪ n.infinitePart }
  le_sup_left _ _ :=
    ⟨le_sup_left, fun _ hx => Finset.mem_union.mpr (Or.inl hx)⟩
  le_sup_right _ _ :=
    ⟨le_sup_right, fun _ hx => Finset.mem_union.mpr (Or.inr hx)⟩
  sup_le _ _ _ hmp hnp :=
    ⟨sup_le hmp.1 hnp.1, fun _ hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hmp.2 hx
      · exact hnp.2 hx⟩

instance : Bot (Modulus K) where
  bot := 0

instance : OrderBot (Modulus K) where
  bot_le _ := ⟨bot_le, Finset.empty_subset _⟩

/-- Replace the finite part of a full modulus while retaining exactly its
selected real places. -/
def replaceFinitePart
    (m : Modulus K) (f : FiniteModulus K) : Modulus K where
  finitePart := f
  infinitePart := m.infinitePart

@[simp]
theorem finitePart_replaceFinitePart
    (m : Modulus K) (f : FiniteModulus K) :
    (m.replaceFinitePart f).finitePart = f :=
  rfl

@[simp]
theorem infinitePart_replaceFinitePart
    (m : Modulus K) (f : FiniteModulus K) :
    (m.replaceFinitePart f).infinitePart = m.infinitePart :=
  rfl

/-- Remove the positivity condition at one real place. -/
noncomputable def eraseRealPlace
    (m : Modulus K) (v : RealPlace K) : Modulus K where
  finitePart := m.finitePart
  infinitePart := m.infinitePart.erase v

@[simp]
theorem finitePart_eraseRealPlace
    (m : Modulus K) (v : RealPlace K) :
    (m.eraseRealPlace v).finitePart = m.finitePart :=
  rfl

@[simp]
theorem infinitePart_eraseRealPlace
    (m : Modulus K) (v : RealPlace K) :
    (m.eraseRealPlace v).infinitePart = m.infinitePart.erase v :=
  rfl

/-- Remove the positivity conditions at a finite set of real places. -/
noncomputable def eraseRealPlaces
    (m : Modulus K) (s : Finset (RealPlace K)) : Modulus K where
  finitePart := m.finitePart
  infinitePart := m.infinitePart \ s

@[simp]
theorem finitePart_eraseRealPlaces
    (m : Modulus K) (s : Finset (RealPlace K)) :
    (m.eraseRealPlaces s).finitePart = m.finitePart :=
  rfl

@[simp]
theorem infinitePart_eraseRealPlaces
    (m : Modulus K) (s : Finset (RealPlace K)) :
    (m.eraseRealPlaces s).infinitePart = m.infinitePart \ s :=
  rfl

@[simp]
theorem eraseRealPlaces_empty (m : Modulus K) :
    m.eraseRealPlaces ∅ = m := by
  apply ext
  · rfl
  · exact Finset.sdiff_empty

@[simp]
theorem eraseRealPlaces_insert
    (m : Modulus K) (s : Finset (RealPlace K)) (v : RealPlace K) :
    m.eraseRealPlaces (insert v s) =
      (m.eraseRealPlaces s).eraseRealPlace v := by
  apply ext
  · rfl
  · exact Finset.sdiff_insert _ _ _

/-- The local infinite congruence condition at an infinite place.  It is the
positive subgroup exactly at a real place selected by the modulus, and the
whole local group otherwise. -/
noncomputable def localInfiniteCongruenceSubgroup (m : Modulus K)
    (w : InfinitePlace K) : Subgroup w.Completionˣ := by
  classical
  exact if hw : w.IsReal then
    if hmem : (⟨w, hw⟩ : RealPlace K) ∈ m.infinitePart then
      infinitePositiveSubgroup w
    else ⊤
  else ⊤

@[simp]
theorem localInfiniteCongruenceSubgroup_replaceFinitePart
    (m : Modulus K) (f : FiniteModulus K) (w : InfinitePlace K) :
    (m.replaceFinitePart f).localInfiniteCongruenceSubgroup w =
      m.localInfiniteCongruenceSubgroup w := by
  rfl

@[simp]
theorem localInfiniteCongruenceSubgroup_of_mem
    (m : Modulus K) (v : RealPlace K) (hv : v ∈ m.infinitePart) :
    m.localInfiniteCongruenceSubgroup v.1 = infinitePositiveSubgroup v.1 := by
  simp [localInfiniteCongruenceSubgroup, v.property, hv]

@[simp]
theorem localInfiniteCongruenceSubgroup_of_not_mem
    (m : Modulus K) (v : RealPlace K) (hv : v ∉ m.infinitePart) :
    m.localInfiniteCongruenceSubgroup v.1 = ⊤ := by
  simp [localInfiniteCongruenceSubgroup, v.property, hv]

@[simp]
theorem localInfiniteCongruenceSubgroup_of_not_isReal
    (m : Modulus K) (w : InfinitePlace K) (hw : ¬ w.IsReal) :
    m.localInfiniteCongruenceSubgroup w = ⊤ := by
  simp [localInfiniteCongruenceSubgroup, hw]

/-- The subgroup of infinite idèles positive at the real places selected by
the modulus. -/
def infiniteCongruenceSubgroup (m : Modulus K) :
    Subgroup (InfiniteIdeleGroup K) :=
  Subgroup.comap ContinuousMulEquiv.piUnits.toMonoidHom
    (Subgroup.pi Set.univ (fun w => m.localInfiniteCongruenceSubgroup w))

@[simp]
theorem mem_infiniteCongruenceSubgroup_iff_local
    (m : Modulus K) (a : InfiniteIdeleGroup K) :
    a ∈ m.infiniteCongruenceSubgroup ↔
      ∀ w, ContinuousMulEquiv.piUnits a w ∈ m.localInfiniteCongruenceSubgroup w := by
  change ContinuousMulEquiv.piUnits a ∈
      Subgroup.pi Set.univ (fun w => m.localInfiniteCongruenceSubgroup w) ↔ _
  rw [Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies]

@[simp]
theorem mem_infiniteCongruenceSubgroup_iff
    (m : Modulus K) (a : InfiniteIdeleGroup K) :
    a ∈ m.infiniteCongruenceSubgroup ↔
      ∀ v : RealPlace K, v ∈ m.infinitePart →
        ContinuousMulEquiv.piUnits a v.1 ∈ infinitePositiveSubgroup v.1 :=
  by
    rw [mem_infiniteCongruenceSubgroup_iff_local]
    constructor
    · intro ha v hv
      have hlocal := ha v.1
      rw [localInfiniteCongruenceSubgroup_of_mem m v hv] at hlocal
      exact hlocal
    · intro ha w
      by_cases hw : w.IsReal
      · by_cases hmem : (⟨w, hw⟩ : RealPlace K) ∈ m.infinitePart
        · simpa [localInfiniteCongruenceSubgroup, hw, hmem] using
            ha ⟨w, hw⟩ hmem
        · simp [localInfiniteCongruenceSubgroup, hw, hmem]
      · simp [localInfiniteCongruenceSubgroup, hw]

/-- Selecting every real place recovers the narrow infinite congruence
subgroup. -/
theorem infiniteCongruenceSubgroup_narrowOfFinite (f : FiniteModulus K) :
    (narrowOfFinite f).infiniteCongruenceSubgroup =
      narrowInfiniteCongruenceSubgroup (K := K) := by
  ext a
  rw [mem_infiniteCongruenceSubgroup_iff,
    mem_narrowInfiniteCongruenceSubgroup_iff]
  simp only [infinitePart_narrowOfFinite, Finset.mem_univ, true_implies]
  constructor
  · intro ha w
    by_cases hw : w.IsReal
    · exact ha ⟨w, hw⟩
    · rw [mem_infinitePositiveSubgroup_iff]
      exact fun hreal => (hw hreal).elim
  · intro ha v
    exact ha v.1

/-- The idèle congruence subgroup attached to a full ray modulus. -/
def ideleCongruenceSubgroup (m : Modulus K) :
    Subgroup (IdeleGroup K) :=
  m.infiniteCongruenceSubgroup.prod
    (finiteCongruenceSubgroup m.finitePart)

@[simp]
theorem mem_ideleCongruenceSubgroup_iff
    (m : Modulus K) (a : IdeleGroup K) :
    a ∈ m.ideleCongruenceSubgroup ↔
      a.1 ∈ m.infiniteCongruenceSubgroup ∧
        a.2 ∈ finiteCongruenceSubgroup m.finitePart :=
  Iff.rfl

/-- Selecting every real place recovers the narrow idèle congruence subgroup. -/
theorem ideleCongruenceSubgroup_narrowOfFinite (f : FiniteModulus K) :
    (narrowOfFinite f).ideleCongruenceSubgroup =
      (narrowInfiniteCongruenceSubgroup (K := K)).prod
        (finiteCongruenceSubgroup f) := by
  simp only [ideleCongruenceSubgroup, finitePart_narrowOfFinite]
  rw [infiniteCongruenceSubgroup_narrowOfFinite]

/-- The ray congruence subgroup of the idèle class group attached to a full
modulus. -/
def congruenceSubgroup (m : Modulus K) :
    Subgroup (IdeleClassGroup K) :=
  Subgroup.map
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup K))
    (m.ideleCongruenceSubgroup ⊔ IdeleGroup.principalSubgroup K)

/-- The full ray congruence subgroup is normal in the idèle class group. -/
instance congruenceSubgroup_normal (m : Modulus K) :
    m.congruenceSubgroup.Normal := by
  let : IsMulCommutative (IdeleClassGroup K) := ⟨⟨fun a b => mul_comm a b⟩⟩
  exact Subgroup.normal_of_isMulCommutative _

end Modulus

/-- The ray class group attached to a full modulus. -/
abbrev RayClassGroup (m : Modulus K) :=
  IdeleClassGroup K ⧸ m.congruenceSubgroup

/-- The ray class group is equivalently the idèle group modulo the product
of its congruence subgroup with the principal idèles. -/
def rayClassGroupEquivIdeleQuotient (m : Modulus K) :
    RayClassGroup m ≃*
      IdeleGroup K ⧸
        (m.ideleCongruenceSubgroup ⊔ IdeleGroup.principalSubgroup K) :=
  QuotientGroup.quotientQuotientEquivQuotient
    (IdeleGroup.principalSubgroup K)
    (m.ideleCongruenceSubgroup ⊔ IdeleGroup.principalSubgroup K)
    le_sup_right

end RayClass

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.PublicHigherUnitComparison
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Comparison of public and idelic higher-unit groups

The reader-facing higher-unit group agrees with the group used in the
existing ray-class and idelic implementation. Keep this definitional
comparison at the boundary between the two APIs.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- The public local higher-unit group is the same subgroup as the one used
by the existing ray-class implementation. -/
theorem rayLocalHigherUnitGroup_eq_rayClass
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    rayLocalHigherUnitGroup v n = RayClass.localHigherUnitGroup v n := by
  rfl

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayLocalHigherUnitMembership
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Congruence description of local higher units

An element of the `n`-th higher-unit group is an integral unit congruent to
`1` modulo the `n`-th power of the maximal ideal. This also applies at `n = 0`,
where the condition reduces to being an integral unit.
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u

open NumberField IsDedekindDomain

/-- Membership in the `n`-th local higher-unit group is precisely the
congruence `y ≡ 1 (mod 𝔪_v^n)` for an integral-unit representative. -/
theorem mem_rayLocalHigherUnitGroup_iff
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (x : (v.adicCompletion K)ˣ) :
    x ∈ rayLocalHigherUnitGroup v n ↔
      ∃ y : (v.adicCompletionIntegers K)ˣ,
        ((v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType.symm y :
          (v.adicCompletion K)ˣ) = x ∧
        (y : v.adicCompletionIntegers K) - 1 ∈
          (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n := by
  change x ∈ RayClass.localHigherUnitGroup v n ↔ _
  rw [RayClass.mem_localHigherUnitGroup_iff]
  constructor
  · rintro ⟨y, hxy, hmap⟩
    let z : (v.adicCompletionIntegers K)ˣ :=
      (v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType y
    refine ⟨z, ?_, ?_⟩
    · have hback :
          (v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType.symm z = y := by
        exact Equiv.symm_apply_apply _ _
      rw [hback]
      exact hxy
    · have hq : Ideal.Quotient.mk
          ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n)
          (z : v.adicCompletionIntegers K) = 1 := by
        have hv := congrArg Units.val hmap
        change Ideal.Quotient.mk
          ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n)
          (z : v.adicCompletionIntegers K) = 1 at hv
        exact hv
      exact (Ideal.Quotient.mk_eq_one_iff_sub_mem
        (I := (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n)
        (z : v.adicCompletionIntegers K)).mp hq
  · rintro ⟨z, hz, hcong⟩
    let y : (v.adicCompletionIntegers K).units :=
      (v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType.symm z
    refine ⟨y, hz, ?_⟩
    apply Units.ext
    change Ideal.Quotient.mk
      ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n)
      (z : v.adicCompletionIntegers K) = 1
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem
      (I := (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n)
      (z : v.adicCompletionIntegers K)).mpr hcong

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayLocalHigherUnitZero
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The zeroth local higher-unit group
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

universe u

open NumberField IsDedekindDomain

/-- At depth zero the local higher-unit group is the full group of
integral units, not the full multiplicative group of the local field. -/
theorem rayLocalHigherUnitGroup_zero
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    rayLocalHigherUnitGroup v 0 =
      (v.adicCompletionIntegers K).units := by
  change RayClass.localHigherUnitGroup v 0 =
    (v.adicCompletionIntegers K).units
  exact RayClass.localHigherUnitGroup_zero v

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayLocalHigherUnitOneAdd
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Positive-depth higher units as `1 + 𝔪ᵛⁿ`

At positive depth, every element of `1 + 𝔪ᵛⁿ` is automatically a unit in
the local integer ring. Consequently no integral-unit witness is needed in
the membership criterion below.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u

/-- For `n ≥ 1`, a local field unit belongs to the `n`-th higher-unit
group exactly when its value is `1 + t` for some `t` in the `n`-th power of
the maximal ideal of the local integer ring. -/
theorem mem_rayLocalHigherUnitGroup_iff_exists_one_add
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) (hn : 1 ≤ n)
    (x : (v.adicCompletion K)ˣ) :
    x ∈ rayLocalHigherUnitGroup v n ↔
      ∃ t : v.adicCompletionIntegers K,
        t ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) ^ n ∧
          (x : v.adicCompletion K) =
            ((1 + t : v.adicCompletionIntegers K) : v.adicCompletion K) := by
  constructor
  · intro hx
    obtain ⟨y, hxy, hcong⟩ :=
      (mem_rayLocalHigherUnitGroup_iff v n x).mp hx
    refine ⟨(y : v.adicCompletionIntegers K) - 1, hcong, ?_⟩
    have hval := congrArg Units.val hxy
    change ((y : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (x : v.adicCompletion K) at hval
    calc
      (x : v.adicCompletion K) =
          ((y : v.adicCompletionIntegers K) : v.adicCompletion K) := hval.symm
      _ = ((1 + ((y : v.adicCompletionIntegers K) - 1) :
            v.adicCompletionIntegers K) : v.adicCompletion K) := by
        congr 1
        ring
  · rintro ⟨t, ht, hx⟩
    have htmax : t ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) :=
      (Ideal.pow_le_self (Nat.ne_of_gt hn)) ht
    have hnon : -t ∈ nonunits (v.adicCompletionIntegers K) :=
      (IsLocalRing.mem_maximalIdeal (-t)).mp
        ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).neg_mem htmax)
    have hunit : IsUnit (1 + t : v.adicCompletionIntegers K) := by
      simpa only [sub_neg_eq_add] using
        (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-t) hnon)
    obtain ⟨y, hy⟩ := hunit
    apply (mem_rayLocalHigherUnitGroup_iff v n x).mpr
    refine ⟨y, ?_, ?_⟩
    · apply Units.ext
      change ((y : v.adicCompletionIntegers K) : v.adicCompletion K) =
        (x : v.adicCompletion K)
      calc
        ((y : v.adicCompletionIntegers K) : v.adicCompletion K) =
            ((1 + t : v.adicCompletionIntegers K) : v.adicCompletion K) :=
          congrArg
            (fun z : v.adicCompletionIntegers K =>
              (z : v.adicCompletion K)) hy
        _ = (x : v.adicCompletion K) := hx.symm
    · have hsub : (y : v.adicCompletionIntegers K) - 1 = t := by
        rw [hy]
        ring
      rw [hsub]
      exact ht

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.Topology
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# The congruence topology on the idele class group

The local higher-unit groups are open,
the ray congruence subgroups are open (and hence closed) of finite index, and
the congruence subgroups are cofinal among the closed finite-index subgroups
of the idele class group.
-/

open scoped Classical NumberField RestrictedProduct WithZero
open NumberField IsDedekindDomain
open Topology

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace RayClass

/-- The integral representative of a unit in a finite completion. -/
def localIntegralValue
    (v : HeightOneSpectrum (𝓞 K))
    (y : (v.adicCompletionIntegers K).units) :
    v.adicCompletionIntegers K :=
  ((v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType y :
    (v.adicCompletionIntegers K)ˣ).1

/-- A local integral unit maps to one modulo the `n`-th maximal-ideal
power exactly when its difference from one belongs to that power. -/
theorem localHigherUnitMap_eq_one_iff
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (y : (v.adicCompletionIntegers K).units) :
    localHigherUnitMap v n y = 1 ↔
      localIntegralValue v y - 1 ∈
          (IsLocalRing.maximalIdeal
            (v.adicCompletionIntegers K)) ^ n := by
  let I :=
    (IsLocalRing.maximalIdeal
      (v.adicCompletionIntegers K)) ^ n
  change
    Units.map (Ideal.Quotient.mk I).toMonoidHom
        ((v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType y) =
      1 ↔ _
  rw [Units.ext_iff]
  change Ideal.Quotient.mk I (localIntegralValue v y) =
      Ideal.Quotient.mk I 1 ↔ _
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem
    (I := I) (localIntegralValue v y)
      (1 : v.adicCompletionIntegers K)

/-- Local higher-unit groups are contravariant in their depth. -/
theorem localHigherUnitGroup_antitone
    (v : HeightOneSpectrum (𝓞 K))
    {m n : ℕ} (hmn : m ≤ n) :
    localHigherUnitGroup v n ≤ localHigherUnitGroup v m := by
  intro x hx
  rw [mem_localHigherUnitGroup_iff] at hx ⊢
  obtain ⟨y, rfl, hy⟩ := hx
  refine ⟨y, rfl, ?_⟩
  rw [localHigherUnitMap_eq_one_iff] at hy ⊢
  exact Ideal.pow_le_pow_right hmn hy

/-- Every local higher-unit group is open in the multiplicative group of the
finite completion. -/
theorem isOpen_localHigherUnitGroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    IsOpen
      ((localHigherUnitGroup v n :
        Subgroup (v.adicCompletion K)ˣ) :
          Set (v.adicCompletion K)ˣ) := by
  let D : Subgroup (v.adicCompletion K)ˣ :=
    (v.adicCompletionIntegers K).units
  let I : Ideal (v.adicCompletionIntegers K) :=
    (IsLocalRing.maximalIdeal
      (v.adicCompletionIntegers K)) ^ n
  let toInteger : D → v.adicCompletionIntegers K :=
    fun y ↦ localIntegralValue v y
  have htoInteger : Continuous toInteger := by
    apply continuous_induced_rng.mpr
    exact Units.continuous_val.comp continuous_subtype_val
  let W : Set D := {y | toInteger y - 1 ∈ I}
  have : CompactSpace (v.adicCompletionIntegers K) :=
    Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance
  have hIOpen : IsOpen (I : Set (v.adicCompletionIntegers K)) := by
    exact IsLocalRing.isOpen_maximalIdeal_pow
      (v.adicCompletionIntegers K) n
  have hWOpen : IsOpen W := by
    exact hIOpen.preimage (htoInteger.sub continuous_const)
  have hDOpen : IsOpen (D : Set (v.adicCompletion K)ˣ) := by
    exact isOpen_finiteLocalUnits K v
  have himageOpen :
      IsOpen (Subtype.val '' W : Set (v.adicCompletion K)ˣ) :=
    hDOpen.isOpenEmbedding_subtypeVal.isOpenMap W hWOpen
  have heq :
      (localHigherUnitGroup v n :
          Set (v.adicCompletion K)ˣ) =
        Subtype.val '' W := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, rfl, hy⟩ :=
        (mem_localHigherUnitGroup_iff v n x).1 hx
      refine ⟨y, ?_, rfl⟩
      exact (localHigherUnitMap_eq_one_iff v n y).1 hy
    · rintro ⟨y, hyW, rfl⟩
      let y' : (v.adicCompletionIntegers K).units := y
      apply (mem_localHigherUnitGroup_iff v n y).2
      refine ⟨y', rfl, ?_⟩
      exact (localHigherUnitMap_eq_one_iff v n y').2 hyW
  rw [heq]
  exact himageOpen

/-- The local higher-unit group lies in the local integral-unit group. -/
theorem localHigherUnitGroup_le_finiteLocalUnits
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    localHigherUnitGroup v n ≤
      (v.adicCompletionIntegers K).units := by
  intro x hx
  rw [mem_localHigherUnitGroup_iff] at hx
  obtain ⟨y, rfl, _⟩ := hx
  exact y.property

/-- The finite idele congruence subgroup is open. -/
theorem isOpen_finiteCongruenceSubgroup (m : FiniteModulus K) :
    IsOpen
      ((finiteCongruenceSubgroup m :
        Subgroup (FiniteIdeleGroup K)) :
          Set (FiniteIdeleGroup K)) := by
  let T := m.support
  let U : Set (FiniteIdeleGroup K) :=
    (FiniteIdeleGroup.integralSubgroup (K := K) :
      Set (FiniteIdeleGroup K)) ∩
    ⋂ v ∈ T,
      (fun a : FiniteIdeleGroup K ↦ a v) ⁻¹'
        (localHigherUnitGroup v (m v) :
          Set (v.adicCompletion K)ˣ)
  have hIntegralOpen :
      IsOpen
        ((FiniteIdeleGroup.integralSubgroup (K := K) :
          Subgroup (FiniteIdeleGroup K)) :
            Set (FiniteIdeleGroup K)) := by
    change IsOpen {a : FiniteIdeleGroup K |
      ∀ v, a v ∈ (v.adicCompletionIntegers K).units}
    exact RestrictedProduct.isOpen_forall_mem
      (fun v ↦ isOpen_finiteLocalUnits K v)
  have hUOpen : IsOpen U := by
    apply hIntegralOpen.inter
    apply isOpen_biInter_finset
    intro v hv
    exact (isOpen_localHigherUnitGroup v (m v)).preimage
      (RestrictedProduct.continuous_eval v)
  have heq :
      (finiteCongruenceSubgroup m : Set (FiniteIdeleGroup K)) = U := by
    ext a
    constructor
    · intro ha
      have ha' :=
        (mem_finiteCongruenceSubgroup_iff m a).1 ha
      constructor
      · exact fun v ↦
          localHigherUnitGroup_le_finiteLocalUnits v (m v) (ha' v)
      · apply Set.mem_iInter.mpr
        intro v
        apply Set.mem_iInter.mpr
        intro _hv
        exact ha' v
    · rintro ⟨haIntegral, haT⟩
      apply (mem_finiteCongruenceSubgroup_iff m a).2
      intro v
      by_cases hv : v ∈ T
      · have h₁ := Set.mem_iInter.mp haT v
        exact Set.mem_iInter.mp h₁ hv
      · have hmv : m v = 0 := by
          by_contra hne
          exact hv (Finsupp.mem_support_iff.mpr hne)
        rw [hmv, localHigherUnitGroup_zero]
        exact haIntegral v
  rw [heq]
  exact hUOpen

omit [NumberField K] in
/-- At a real place the positivity subgroup is open; at a complex place it
is the whole local multiplicative group. -/
theorem isOpen_infinitePositiveSubgroup (v : InfinitePlace K) :
    IsOpen
      ((infinitePositiveSubgroup v : Subgroup v.Completionˣ) :
        Set v.Completionˣ) := by
  by_cases hv : v.IsReal
  · rw [show
      (infinitePositiveSubgroup v : Set v.Completionˣ) =
        {x : v.Completionˣ |
          0 <
            InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hv (x : v.Completion)} by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h
          exact h hv
        · intro h hv'
          simpa only [Subsingleton.elim hv' hv] using h]
    exact isOpen_Ioi.preimage
      ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).continuous.comp
        Units.continuous_val)
  · have htop :
        infinitePositiveSubgroup v = ⊤ := by
      ext x
      simp [mem_infinitePositiveSubgroup_iff, hv]
    rw [htop]
    exact isOpen_univ

/-- The positivity subgroup in the product of all infinite local groups is
open. -/
theorem isOpen_infinitePositivePiSubgroup :
    IsOpen
      ((Subgroup.pi Set.univ (fun v : InfinitePlace K ↦
          infinitePositiveSubgroup v) :
        Subgroup ((v : InfinitePlace K) → v.Completionˣ)) :
          Set ((v : InfinitePlace K) → v.Completionˣ)) := by
  change IsOpen
    (Set.univ.pi fun v : InfinitePlace K ↦
      (infinitePositiveSubgroup v : Set v.Completionˣ))
  exact isOpen_set_pi Set.finite_univ fun v _ ↦
    isOpen_infinitePositiveSubgroup v

/-- The narrow archimedean congruence subgroup is open. -/
theorem isOpen_narrowInfiniteCongruenceSubgroup :
    IsOpen
      ((narrowInfiniteCongruenceSubgroup (K := K) :
        Subgroup (InfiniteIdeleGroup K)) :
          Set (InfiniteIdeleGroup K)) :=
  isOpen_infinitePositivePiSubgroup.preimage
    ContinuousMulEquiv.piUnits.continuous

/-- The archimedean congruence subgroup selected by a full modulus is open. -/
theorem isOpen_infiniteCongruenceSubgroup (m : Modulus K) :
    IsOpen
      ((m.infiniteCongruenceSubgroup :
        Subgroup (InfiniteIdeleGroup K)) :
          Set (InfiniteIdeleGroup K)) := by
  let U : Set (InfiniteIdeleGroup K) :=
    ⋂ v ∈ m.infinitePart,
      (fun a : InfiniteIdeleGroup K ↦ ContinuousMulEquiv.piUnits a v.1) ⁻¹'
        (infinitePositiveSubgroup v.1 : Set v.1.Completionˣ)
  have hUOpen : IsOpen U := by
    apply isOpen_biInter_finset
    intro v hv
    have hEval : Continuous
        (fun a : InfiniteIdeleGroup K ↦ ContinuousMulEquiv.piUnits a v.1) :=
      (continuous_apply v.1).comp ContinuousMulEquiv.piUnits.continuous
    exact (isOpen_infinitePositiveSubgroup v.1).preimage hEval
  have hU :
      (m.infiniteCongruenceSubgroup : Set (InfiniteIdeleGroup K)) = U := by
    ext a
    change a ∈ m.infiniteCongruenceSubgroup ↔ a ∈ U
    rw [Modulus.mem_infiniteCongruenceSubgroup_iff]
    constructor
    · intro ha
      apply Set.mem_iInter.mpr
      intro v
      apply Set.mem_iInter.mpr
      intro hv
      exact ha v hv
    · intro ha v hv
      exact Set.mem_iInter.mp (Set.mem_iInter.mp ha v) hv
  rw [hU]
  exact hUOpen

/-- The idele congruence subgroup `I_K^m` is open. -/
theorem isOpen_ideleCongruenceSubgroup (m : Modulus K) :
    IsOpen
      ((m.ideleCongruenceSubgroup :
        Subgroup (IdeleGroup K)) :
          Set (IdeleGroup K)) :=
  (isOpen_infiniteCongruenceSubgroup m).prod
    (isOpen_finiteCongruenceSubgroup m.finitePart)

/-- Membership in the `n`-th local higher-unit group bounds the norm of
the difference from one by the `n`-th power of a uniformizer norm. -/
theorem localHigherUnit_norm_sub_one_le
    (v : HeightOneSpectrum (𝓞 K))
    (ϖ : v.adicCompletionIntegers K) (hϖ : Irreducible ϖ)
    (n : ℕ) {x : (v.adicCompletion K)ˣ}
    (hx : x ∈ localHigherUnitGroup v n) :
    ‖(x : v.adicCompletion K) - 1‖ ≤ ‖ϖ‖ ^ n := by
  obtain ⟨y, rfl, hy⟩ :=
    (mem_localHigherUnitGroup_iff v n x).1 hx
  have hyIdeal :
      localIntegralValue v y - 1 ∈
        (IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers K)) ^ n :=
    (localHigherUnitMap_eq_one_iff v n y).1 hy
  have hIdealSet :=
    Valuation.Integers.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow
      (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers
        K v) hϖ n
  have hyVal :
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
          (algebraMap (v.adicCompletionIntegers K)
            (v.adicCompletion K) (localIntegralValue v y - 1)) ≤
        (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
            (algebraMap (v.adicCompletionIntegers K)
              (v.adicCompletion K) ϖ) ^ n := by
    exact (Set.ext_iff.mp hIdealSet
      (localIntegralValue v y - 1)).mp hyIdeal
  have hcoe :
      (((y : (v.adicCompletionIntegers K).units) :
          (v.adicCompletion K)ˣ) : v.adicCompletion K) =
        ((localIntegralValue v y :
          v.adicCompletionIntegers K) : v.adicCompletion K) :=
    rfl
  rw [hcoe]
  change
    ‖((localIntegralValue v y :
        v.adicCompletionIntegers K) : v.adicCompletion K) - 1‖ ≤
      ‖((ϖ : v.adicCompletionIntegers K) :
        v.adicCompletion K)‖ ^ n
  rw [← norm_pow]
  apply Valued.toNormedField.norm_le_iff.mpr
  have hyVal' :
      @LE.le ℤᵐ⁰ WithZero.instPreorder.toLE
        ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
          (((localIntegralValue v y :
            v.adicCompletionIntegers K) :
              v.adicCompletion K) - 1))
        ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
          (((ϖ : v.adicCompletionIntegers K) :
            v.adicCompletion K) ^ n)) := by
    have hAlgebraMap :
        ∀ z : v.adicCompletionIntegers K,
          algebraMap (v.adicCompletionIntegers K)
              (v.adicCompletion K) z =
            (z : v.adicCompletion K) :=
      fun _ ↦ rfl
    simpa [hAlgebraMap] using hyVal
  have withZeroPreorder_le :
      ∀ a b : ℤᵐ⁰,
        @LE.le ℤᵐ⁰ WithZero.instPreorder.toLE a b →
          a ≤ b := by
    intro a b hab
    cases a <;> cases b <;>
      simp_all
  exact withZeroPreorder_le _ _ hyVal'

/-- An irreducible element of the valuation ring of a finite completion
has norm strictly less than one. -/
theorem local_irreducible_norm_lt_one
    (v : HeightOneSpectrum (𝓞 K))
    {ϖ : v.adicCompletionIntegers K} (hϖ : Irreducible ϖ) :
    ‖ϖ‖ < 1 := by
  change
    ‖((ϖ : v.adicCompletionIntegers K) :
      v.adicCompletion K)‖ < 1
  apply Valued.toNormedField.norm_lt_one_iff.mpr
  simpa only using!
    ((IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers
      K v).valuation_irreducible_lt_one hϖ)

/-- The higher-unit groups form a neighborhood basis of `1` in a finite
local multiplicative group. -/
theorem exists_localHigherUnitGroup_subset
    (v : HeightOneSpectrum (𝓞 K))
    {U : Set (v.adicCompletion K)ˣ}
    (hU : U ∈ 𝓝 (1 : (v.adicCompletion K)ˣ)) :
    ∃ n : ℕ,
      (localHigherUnitGroup v n :
        Set (v.adicCompletion K)ˣ) ⊆ U := by
  have hU' :
      U ∈ Filter.comap
        (Units.val : (v.adicCompletion K)ˣ →
          v.adicCompletion K)
        (𝓝 (1 : v.adicCompletion K)) := by
    have heq :
        𝓝 (1 : (v.adicCompletion K)ˣ) =
          Filter.comap
            (Units.val : (v.adicCompletion K)ˣ →
              v.adicCompletion K)
            (𝓝 (1 : v.adicCompletion K)) := by
      simpa using
        Units.isEmbedding_val₀.nhds_eq_comap
          (1 : (v.adicCompletion K)ˣ)
    rw [← heq]
    exact hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨ϖ, hϖ⟩ :=
    IsDiscreteValuationRing.exists_irreducible
      (v.adicCompletionIntegers K)
  have hϖlt : ‖ϖ‖ < 1 :=
    local_irreducible_norm_lt_one v hϖ
  obtain ⟨n, hn⟩ :
      ∃ n : ℕ, ‖ϖ‖ ^ n < ε :=
    exists_pow_lt_of_lt_one hε hϖlt
  refine ⟨n, ?_⟩
  intro x hx
  apply hVU
  apply hball
  change dist
      (((x : (v.adicCompletion K)ˣ) :
        v.adicCompletion K))
      1 < ε
  rw [dist_eq_norm]
  exact (localHigherUnit_norm_sub_one_le v ϖ hϖ n hx).trans_lt hn

/-- Every identity neighborhood in the finite ideles contains a finite
congruence subgroup. -/
theorem exists_finiteCongruenceSubgroup_subset
    {U : Set (FiniteIdeleGroup K)}
    (hUopen : IsOpen U) (hUone : (1 : FiniteIdeleGroup K) ∈ U) :
    ∃ m : FiniteModulus K,
      (finiteCongruenceSubgroup m :
        Set (FiniteIdeleGroup K)) ⊆ U := by
  let D :=
    fun v : HeightOneSpectrum (𝓞 K) ↦
      (v.adicCompletionIntegers K).units
  let s : (∀ v, D v) → FiniteIdeleGroup K :=
    FiniteIdeleGroup.integralStructureMap
  let V : Set (∀ v, D v) := s ⁻¹' U
  have hs : Continuous s := by
    exact RestrictedProduct.isEmbedding_structureMap.continuous
  have hVopen : IsOpen V :=
    hUopen.preimage hs
  have hVone : (1 : ∀ v, D v) ∈ V := by
    change s 1 ∈ U
    have hsone : s 1 = 1 := by
      ext v
      rfl
    rw [hsone]
    exact hUone
  obtain ⟨T, u, hu, hTu⟩ :=
    isOpen_pi_iff.mp hVopen (1 : ∀ v, D v) hVone
  let W :
      ∀ v : T, Set (v.1.adicCompletion K)ˣ :=
    fun v ↦ Subtype.val '' u v.1
  have hWopen (v : T) : IsOpen (W v) := by
    exact
      (isOpen_finiteLocalUnits K v.1).isOpenEmbedding_subtypeVal.isOpenMap
        (u v.1) (hu v.1 v.2).1
  have hWone (v : T) :
      (1 : (v.1.adicCompletion K)ˣ) ∈ W v := by
    exact ⟨1, (hu v.1 v.2).2, rfl⟩
  have hWnhds (v : T) :
      W v ∈ 𝓝 (1 : (v.1.adicCompletion K)ˣ) :=
    (hWopen v).mem_nhds (hWone v)
  choose n hn using fun v : T ↦
    exists_localHigherUnitGroup_subset v.1 (hWnhds v)
  let exponent : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v ↦ if hv : v ∈ T then n ⟨v, hv⟩ else 0
  have hexponent :
      ∀ v, exponent v ≠ 0 → v ∈ T := by
    intro v hv
    by_contra hvT
    exact hv (by simp [exponent, hvT])
  let m : FiniteModulus K :=
    Finsupp.onFinset T exponent hexponent
  refine ⟨m, ?_⟩
  intro a ha
  have ha' :
      ∀ v, a v ∈ localHigherUnitGroup v (m v) :=
    (mem_finiteCongruenceSubgroup_iff m a).1 ha
  have haIntegral :
      ∀ v, a v ∈ (v.adicCompletionIntegers K).units :=
    fun v ↦ localHigherUnitGroup_le_finiteLocalUnits v (m v) (ha' v)
  let d : ∀ v, D v :=
    fun v ↦ ⟨a v, haIntegral v⟩
  have hdTu : d ∈ (T : Set _).pi u := by
    intro v hv
    have hv' : v ∈ T :=
      Finset.mem_coe.mp hv
    let vt : T := ⟨v, hv'⟩
    have hmv : m v = n vt := by
      simp [m, exponent, hv', vt]
    have hav :
        a v ∈ localHigherUnitGroup v (n vt) := by
      simpa only [hmv] using ha' v
    obtain ⟨z, hzu, hza⟩ := hn vt hav
    have hzd : z = d v :=
      Subtype.ext hza
    rwa [← hzd]
  have hdV : d ∈ V :=
    hTu hdTu
  have hsd : s d = a := by
    ext v
    rfl
  change s d ∈ U at hdV
  rwa [hsd] at hdV

/-- The multiplicative topological equivalence between a real infinite
completion and `ℝ`. -/
def realCompletionContinuousMulEquiv
    (v : InfinitePlace K) (hv : v.IsReal) :
    v.Completion ≃ₜ* ℝ where
  __ :=
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv).toMulEquiv
  continuous_toFun :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).continuous
  continuous_invFun :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous

/-- The multiplicative topological equivalence between a complex infinite
completion and `ℂ`. -/
def complexCompletionContinuousMulEquiv
    (v : InfinitePlace K) (hv : v.IsComplex) :
    v.Completion ≃ₜ* ℂ where
  __ :=
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toMulEquiv
  continuous_toFun :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).continuous
  continuous_invFun :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).symm.continuous

/-- A positive real number regarded as a unit. -/
def positiveRealUnit (x : Set.Ioi (0 : ℝ)) : ℝˣ :=
  Units.mk0 x.1 x.2.ne'

/-- The map from positive real numbers to real units is continuous. -/
theorem continuous_positiveRealUnit :
    Continuous positiveRealUnit := by
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous
      (fun x : Set.Ioi (0 : ℝ) ↦ (x : ℝ))
    exact continuous_subtype_val
  · change Continuous
      (fun x : Set.Ioi (0 : ℝ) ↦ ((x : ℝ)⁻¹))
    exact continuous_subtype_val.inv₀
      (fun x : Set.Ioi (0 : ℝ) ↦ x.2.ne')

omit [NumberField K] in
/-- The positive local multiplicative group at an infinite place is
connected. -/
theorem isConnected_infinitePositiveSubgroup
    (v : InfinitePlace K) :
    IsConnected
      ((infinitePositiveSubgroup v : Subgroup v.Completionˣ) :
        Set v.Completionˣ) := by
  rw [isConnected_iff_connectedSpace]
  by_cases hv : v.IsReal
  · let e : v.Completionˣ ≃ₜ* ℝˣ :=
      Units.mapContinuousMulEquiv
        (realCompletionContinuousMulEquiv v hv)
    let f : Set.Ioi (0 : ℝ) → infinitePositiveSubgroup v :=
      fun x ↦
        ⟨e.symm (positiveRealUnit x), by
          apply (mem_infinitePositiveSubgroup_iff v _).2
          intro hv'
          have heq : hv' = hv :=
            Subsingleton.elim _ _
          subst hv'
          change
            0 < ((e (e.symm (positiveRealUnit x)) : ℝˣ) : ℝ)
          rw [e.apply_symm_apply]
          exact x.2⟩
    let : ConnectedSpace (Set.Ioi (0 : ℝ)) :=
      isConnected_iff_connectedSpace.mp isConnected_Ioi
    apply Function.Surjective.connectedSpace (f := f)
    · intro z
      have hzpos :
          0 < ((e z.1 : ℝˣ) : ℝ) := by
        change 0 <
          InfinitePlace.Completion.extensionEmbeddingOfIsReal
            hv (z.1 : v.Completion)
        exact
          ((mem_infinitePositiveSubgroup_iff v z.1).1 z.2 hv)
      let x : Set.Ioi (0 : ℝ) :=
        ⟨((e z.1 : ℝˣ) : ℝ), hzpos⟩
      refine ⟨x, ?_⟩
      apply Subtype.ext
      change e.symm (positiveRealUnit x) = z.1
      apply e.injective
      simp [x, positiveRealUnit]
    · apply continuous_induced_rng.mpr
      exact e.symm.continuous.comp continuous_positiveRealUnit
  · have hvc : v.IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.mp hv
    let e : v.Completionˣ ≃ₜ* ℂˣ :=
      Units.mapContinuousMulEquiv
        (complexCompletionContinuousMulEquiv v hvc)
    let f : ℂˣ → infinitePositiveSubgroup v :=
      fun x ↦
        ⟨e.symm x, by
          apply (mem_infinitePositiveSubgroup_iff v _).2
          intro hv'
          exact (hv hv').elim⟩
    apply Function.Surjective.connectedSpace (f := f)
    · intro z
      refine ⟨e z.1, ?_⟩
      apply Subtype.ext
      exact e.symm_apply_apply z.1
    · apply continuous_induced_rng.mpr
      exact e.symm.continuous

omit [NumberField K] in
/-- The narrow archimedean positivity subgroup is connected. -/
theorem isConnected_narrowInfiniteCongruenceSubgroup :
    IsConnected
      ((narrowInfiniteCongruenceSubgroup (K := K) :
        Subgroup (InfiniteIdeleGroup K)) :
          Set (InfiniteIdeleGroup K)) := by
  rw [isConnected_iff_connectedSpace]
  let (v : InfinitePlace K) :
      ConnectedSpace (infinitePositiveSubgroup v) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_infinitePositiveSubgroup v)
  let f :
      (∀ v : InfinitePlace K, infinitePositiveSubgroup v) →
        narrowInfiniteCongruenceSubgroup (K := K) :=
    fun x ↦
      ⟨ContinuousMulEquiv.piUnits.symm
          (fun v ↦ (x v : v.Completionˣ)), by
        apply (mem_narrowInfiniteCongruenceSubgroup_iff _).2
        intro v
        exact (x v).2⟩
  apply Function.Surjective.connectedSpace (f := f)
  · intro a
    let x : ∀ v : InfinitePlace K, infinitePositiveSubgroup v :=
      fun v ↦
        ⟨ContinuousMulEquiv.piUnits a.1 v,
          (mem_narrowInfiniteCongruenceSubgroup_iff a.1).1 a.2 v⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change ContinuousMulEquiv.piUnits.symm
        (fun v ↦ (x v : v.Completionˣ)) = a.1
    apply ContinuousMulEquiv.piUnits.injective
    simp [x]
  · apply continuous_induced_rng.mpr
    apply ContinuousMulEquiv.piUnits.symm.continuous.comp
    exact continuous_pi fun v ↦
      continuous_subtype_val.comp (continuous_apply v)

/-- The sign of a unit at a real infinite place. -/
def realPlaceSign
    (v : {w : InfinitePlace K // w.IsReal}) :
    v.1.Completionˣ →* SignTypeˣ :=
  (Units.map signHom.toMonoidHom).comp
    (Units.map
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal
        v.2).toMonoidHom)

/-- The tuple of signs of an infinite idele at all real places. -/
def infiniteSign :
    InfiniteIdeleGroup K →*
      ((v : {w : InfinitePlace K // w.IsReal}) → SignTypeˣ) :=
  MonoidHom.pi fun v ↦
    (realPlaceSign v).comp (InfiniteIdeleGroup.component v.1)

omit [NumberField K] in
/-- Positivity at all real places is exactly the kernel of the infinite sign
map. -/
theorem infiniteSign_ker_eq_narrowInfiniteCongruenceSubgroup :
    (infiniteSign (K := K)).ker =
      narrowInfiniteCongruenceSubgroup (K := K) := by
  ext a
  constructor
  · intro ha
    have ha' : infiniteSign (K := K) a = 1 :=
      MonoidHom.mem_ker.mp ha
    apply (mem_narrowInfiniteCongruenceSubgroup_iff a).2
    intro v
    apply (mem_infinitePositiveSubgroup_iff v
      (ContinuousMulEquiv.piUnits a v)).2
    intro hv
    have hsign :=
      congrArg Units.val (congrFun ha' ⟨v, hv⟩)
    change
      SignType.sign
          (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
            ((InfiniteIdeleGroup.component v a :
              v.Completionˣ) : v.Completion)) =
        1 at hsign
    exact sign_eq_one_iff.mp hsign
  · intro ha
    apply MonoidHom.mem_ker.mpr
    funext v
    apply Units.ext
    change
      SignType.sign
          (InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2
            ((InfiniteIdeleGroup.component v.1 a :
              v.1.Completionˣ) : v.1.Completion)) =
        1
    rw [sign_eq_one_iff]
    exact
      ((mem_narrowInfiniteCongruenceSubgroup_iff a).1 ha v.1) v.2

/-- The infinite positivity subgroup has finite index (its quotient is
detected by the finitely many real signs). -/
instance narrowInfiniteCongruenceSubgroupFiniteIndex :
    (narrowInfiniteCongruenceSubgroup (K := K)).FiniteIndex := by
  rw [← infiniteSign_ker_eq_narrowInfiniteCongruenceSubgroup (K := K)]
  exact Subgroup.finiteIndex_ker (infiniteSign (K := K))

/-- Every selected-real-place congruence subgroup has finite index, because
it contains the narrow positivity subgroup. -/
instance Modulus.infiniteCongruenceSubgroupFiniteIndex
    (m : Modulus K) :
    m.infiniteCongruenceSubgroup.FiniteIndex := by
  apply Subgroup.finiteIndex_of_le
    (H := narrowInfiniteCongruenceSubgroup (K := K))
    (K := m.infiniteCongruenceSubgroup)
  intro a ha
  rw [Modulus.mem_infiniteCongruenceSubgroup_iff]
  intro v _
  exact (mem_narrowInfiniteCongruenceSubgroup_iff a).1 ha v.1

/-- The finite idele congruence subgroup lies in the everywhere-integral
finite ideles. -/
theorem finiteCongruenceSubgroup_le_integralSubgroup
    (m : FiniteModulus K) :
    finiteCongruenceSubgroup m ≤
      FiniteIdeleGroup.integralSubgroup (K := K) := by
  intro a ha v
  exact localHigherUnitGroup_le_finiteLocalUnits v (m v) (ha v)

/-- Within the compact group of everywhere-integral finite ideles, every
finite congruence subgroup has finite index. -/
instance finiteCongruenceSubgroupFiniteRelIndex
    (m : FiniteModulus K) :
    (finiteCongruenceSubgroup m).IsFiniteRelIndex
      (FiniteIdeleGroup.integralSubgroup (K := K)) := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
  let U := FiniteIdeleGroup.integralSubgroup (K := K)
  let J := finiteCongruenceSubgroup m
  have hJU : J ≤ U :=
    finiteCongruenceSubgroup_le_integralSubgroup m
  let J' : Subgroup U := J.subgroupOf U
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp
      (FiniteIdeleGroup.isCompact_integralSubgroup (K := K))
  have hJOpen : IsOpen (J' : Set U) := by
    exact Subgroup.subgroupOf_isOpen U J
      (isOpen_finiteCongruenceSubgroup m)
  have : Finite (U ⧸ J') :=
    J'.quotient_finite_of_isOpen hJOpen
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Finite congruence subgroups are contravariant in the finite modulus. -/
theorem finiteCongruenceSubgroup_antitone
    {m n : FiniteModulus K} (hmn : m ≤ n) :
    finiteCongruenceSubgroup n ≤ finiteCongruenceSubgroup m := by
  intro a ha
  rw [mem_finiteCongruenceSubgroup_iff] at ha ⊢
  intro v
  exact localHigherUnitGroup_antitone v (hmn v) (ha v)

/-- Infinite congruence subgroups are contravariant in the selected real
places of a full modulus. -/
theorem Modulus.infiniteCongruenceSubgroup_antitone
    {m n : Modulus K} (hmn : m ≤ n) :
    n.infiniteCongruenceSubgroup ≤ m.infiniteCongruenceSubgroup := by
  intro a ha
  rw [Modulus.mem_infiniteCongruenceSubgroup_iff] at ha ⊢
  intro v hv
  exact ha v (hmn.2 hv)

/-- Idèle congruence subgroups are contravariant in a full modulus. -/
theorem Modulus.ideleCongruenceSubgroup_antitone
    {m n : Modulus K} (hmn : m ≤ n) :
    n.ideleCongruenceSubgroup ≤ m.ideleCongruenceSubgroup := by
  intro a ha
  rw [Modulus.mem_ideleCongruenceSubgroup_iff] at ha ⊢
  exact ⟨Modulus.infiniteCongruenceSubgroup_antitone hmn ha.1,
    finiteCongruenceSubgroup_antitone hmn.1 ha.2⟩

/-- Ray congruence subgroups are contravariant in a full modulus. -/
theorem Modulus.congruenceSubgroup_antitone
    {m n : Modulus K} (hmn : m ≤ n) :
    n.congruenceSubgroup ≤ m.congruenceSubgroup := by
  unfold Modulus.congruenceSubgroup
  apply Subgroup.map_mono
  exact sup_le
    ((Modulus.ideleCongruenceSubgroup_antitone hmn).trans le_sup_left)
    le_sup_right

/-- Ideles integral at all finite places split as the infinite ideles times
the compact group of integral finite ideles. -/
def integralIdeleEquiv :
    IdeleGroup.integralAtFinitePlaces (K := K) ≃*
      InfiniteIdeleGroup K ×
        FiniteIdeleGroup.integralSubgroup (K := K) where
  toFun a := (a.1.1, ⟨a.1.2, a.2⟩)
  invFun a := ⟨(a.1, a.2.1), a.2.2⟩
  left_inv a := by
    apply Subtype.ext
    rfl
  right_inv a := rfl
  map_mul' a b := rfl

/-- Under `integralIdeleEquiv`, the idele congruence subgroup maps to the
product of its infinite and finite congruence factors. -/
theorem map_ideleCongruenceSubgroup_subgroupOf_integral (m : Modulus K) :
    ((m.ideleCongruenceSubgroup).subgroupOf
      (IdeleGroup.integralAtFinitePlaces (K := K))).map
        (integralIdeleEquiv (K := K)).toMonoidHom =
      m.infiniteCongruenceSubgroup.prod
        ((finiteCongruenceSubgroup m.finitePart).subgroupOf
          (FiniteIdeleGroup.integralSubgroup (K := K))) := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.1, hx.2⟩
  · rintro ⟨ha, hb⟩
    refine ⟨⟨(a.1, a.2.1), a.2.2⟩, ⟨ha, hb⟩, rfl⟩

/-- The idele congruence subgroup has finite relative index in the ideles
which are integral at every finite place. -/
instance ideleCongruenceSubgroupFiniteRelIndex
    (m : Modulus K) :
    m.ideleCongruenceSubgroup.IsFiniteRelIndex
      (IdeleGroup.integralAtFinitePlaces (K := K)) := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex,
    Subgroup.finiteIndex_iff]
  rw [← Subgroup.index_map_equiv
      ((m.ideleCongruenceSubgroup).subgroupOf
        (IdeleGroup.integralAtFinitePlaces (K := K)))
      (integralIdeleEquiv (K := K))]
  change
    (((m.ideleCongruenceSubgroup).subgroupOf
      (IdeleGroup.integralAtFinitePlaces (K := K))).map
        (integralIdeleEquiv (K := K)).toMonoidHom).index ≠ 0
  rw [map_ideleCongruenceSubgroup_subgroupOf_integral]
  let :
      ((finiteCongruenceSubgroup m.finitePart).subgroupOf
        (FiniteIdeleGroup.integralSubgroup (K := K))).FiniteIndex :=
    Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf
  rw [Subgroup.index_prod]
  exact mul_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero :
      m.infiniteCongruenceSubgroup.index ≠ 0)
    (Subgroup.FiniteIndex.index_ne_zero :
      ((finiteCongruenceSubgroup m.finitePart).subgroupOf
        (FiniteIdeleGroup.integralSubgroup (K := K))).index ≠ 0)

/-- The subgroup defining the ordinary ideal class group has finite index. -/
instance ordinaryIdealClassSubgroupFiniteIndex :
    (IdeleGroup.integralAtFinitePlaces (K := K) ⊔
      IdeleGroup.principalSubgroup K).FiniteIndex := by
  let : Finite
      (IdeleGroup K ⧸
        (IdeleGroup.integralAtFinitePlaces (K := K) ⊔
          IdeleGroup.principalSubgroup K)) :=
    Finite.of_equiv (ClassGroup (𝓞 K))
    (IdeleGroup.quotientIntegralSupPrincipalEquiv
      (K := K)).symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The subgroup `I_K^m Kˣ` has finite index in the idele group. -/
instance ideleCongruenceSupPrincipalFiniteIndex
    (m : Modulus K) :
    (m.ideleCongruenceSubgroup ⊔
      IdeleGroup.principalSubgroup K).FiniteIndex := by
  let J := m.ideleCongruenceSubgroup
  let P := IdeleGroup.principalSubgroup K
  let U := IdeleGroup.integralAtFinitePlaces (K := K)
  let H := J ⊔ P
  let V := U ⊔ P
  have hJU : J ≤ U := by
    intro a ha
    exact finiteCongruenceSubgroup_le_integralSubgroup m.finitePart ha.2
  have hHV : H ≤ V :=
    sup_le (hJU.trans le_sup_left) le_sup_right
  have hJUfinite : J.IsFiniteRelIndex U :=
    ideleCongruenceSubgroupFiniteRelIndex m
  have hHUfinite : H.IsFiniteRelIndex U :=
    Subgroup.isFiniteRelIndex_of_le_left U le_sup_left
  have hsup : U ⊔ H = V := by
    dsimp only [H, V]
    calc
      U ⊔ (J ⊔ P) = (U ⊔ J) ⊔ P := (sup_assoc U J P).symm
      _ = U ⊔ P := by rw [sup_eq_left.mpr hJU]
  have hrel : H.relIndex V ≠ 0 := by
    rw [← hsup, Subgroup.relIndex_sup_right]
    exact Subgroup.relIndex_ne_zero
  have hVindex : V.index ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero
  change H.FiniteIndex
  rw [Subgroup.finiteIndex_iff,
    ← Subgroup.relIndex_mul_index hHV]
  exact mul_ne_zero hrel hVindex

/-- The ray congruence subgroup in the idele class group is open. -/
theorem isOpen_congruenceSubgroup (m : Modulus K) :
    IsOpen
      ((m.congruenceSubgroup :
        Subgroup (IdeleClassGroup K)) :
          Set (IdeleClassGroup K)) := by
  let J := m.ideleCongruenceSubgroup
  let P := IdeleGroup.principalSubgroup K
  have hsupOpen : IsOpen ((J ⊔ P : Subgroup (IdeleGroup K)) :
      Set (IdeleGroup K)) :=
    Subgroup.isOpen_mono le_sup_left
      (isOpen_ideleCongruenceSubgroup m)
  rw [Modulus.congruenceSubgroup, Subgroup.coe_map]
  exact QuotientGroup.isOpenMap_coe _ hsupOpen

/-- Every ray congruence subgroup is closed. -/
theorem isClosed_congruenceSubgroup (m : Modulus K) :
    IsClosed
      ((m.congruenceSubgroup :
        Subgroup (IdeleClassGroup K)) :
          Set (IdeleClassGroup K)) :=
  (m.congruenceSubgroup).isClosed_of_isOpen
    (isOpen_congruenceSubgroup m)

/-- Every ray congruence subgroup has finite index. -/
instance congruenceSubgroupFiniteIndex (m : Modulus K) :
    m.congruenceSubgroup.FiniteIndex := by
  let : Finite (RayClassGroup m) :=
    Finite.of_equiv
    (IdeleGroup K ⧸
      (m.ideleCongruenceSubgroup ⊔
        IdeleGroup.principalSubgroup K))
    (rayClassGroupEquivIdeleQuotient m).symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The image of the connected narrow archimedean positivity subgroup lies in
every open subgroup of the idele class group. -/
theorem narrowInfiniteCongruenceSubgroup_mapsTo_openSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K)))
    {a : InfiniteIdeleGroup K}
    (ha : a ∈ narrowInfiniteCongruenceSubgroup (K := K)) :
    (((a, (1 : FiniteIdeleGroup K)) : IdeleGroup K) :
      IdeleClassGroup K) ∈ H := by
  let : ConnectedSpace
      (narrowInfiniteCongruenceSubgroup (K := K)) :=
    isConnected_iff_connectedSpace.mp
      isConnected_narrowInfiniteCongruenceSubgroup
  let f :
      narrowInfiniteCongruenceSubgroup (K := K) →
        IdeleClassGroup K :=
    fun x ↦
      (((x.1, (1 : FiniteIdeleGroup K)) : IdeleGroup K) :
        IdeleClassGroup K)
  have hf : Continuous f := by
    apply QuotientGroup.continuous_mk.comp
    exact continuous_subtype_val.prodMk continuous_const
  have hf_one : f 1 = 1 := by
    change
      ((QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K))
          ((1 : InfiniteIdeleGroup K),
            (1 : FiniteIdeleGroup K))) = 1
    exact map_one _
  have hinter :
      (Set.range f ∩ (H : Set (IdeleClassGroup K))).Nonempty := by
    refine ⟨1, ?_, H.one_mem⟩
    exact ⟨1, hf_one⟩
  have hsubset : Set.range f ⊆ (H : Set (IdeleClassGroup K)) :=
    (isConnected_range hf).isPreconnected.subset_isClopen
      ⟨H.isClosed_of_isOpen hH, hH⟩ hinter
  exact hsubset ⟨⟨a, ha⟩, rfl⟩

/-- Congruence subgroups are cofinal among the open subgroups of the idele
class group. -/
theorem exists_congruenceSubgroup_le_of_isOpen
    (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) :
    ∃ m : Modulus K, m.congruenceSubgroup ≤ H := by
  let P := IdeleGroup.principalSubgroup K
  let q : IdeleGroup K →* IdeleClassGroup K :=
    QuotientGroup.mk' P
  let g : FiniteIdeleGroup K → IdeleClassGroup K :=
    fun b ↦ q ((1 : InfiniteIdeleGroup K), b)
  let U : Set (FiniteIdeleGroup K) := g ⁻¹' (H : Set _)
  have hq : Continuous q :=
    QuotientGroup.continuous_mk
  have hg : Continuous g := by
    exact hq.comp (continuous_const.prodMk continuous_id)
  have hUopen : IsOpen U :=
    hH.preimage hg
  have hUone : (1 : FiniteIdeleGroup K) ∈ U := by
    change g 1 ∈ H
    have hg_one : g 1 = 1 := by
      change q
          ((1 : InfiniteIdeleGroup K),
            (1 : FiniteIdeleGroup K)) = 1
      exact map_one q
    rw [hg_one]
    exact H.one_mem
  obtain ⟨f, hf⟩ :=
    exists_finiteCongruenceSubgroup_subset hUopen hUone
  let m : Modulus K := Modulus.narrowOfFinite f
  have hJ :
      m.ideleCongruenceSubgroup ≤ Subgroup.comap q H := by
    intro x hx
    have hx' := (Modulus.mem_ideleCongruenceSubgroup_iff m x).1 hx
    have hinf :
        q (x.1, (1 : FiniteIdeleGroup K)) ∈ H := by
      apply narrowInfiniteCongruenceSubgroup_mapsTo_openSubgroup H hH
      rw [← Modulus.infiniteCongruenceSubgroup_narrowOfFinite f]
      simpa [m] using hx'.1
    have hfin :
        q ((1 : InfiniteIdeleGroup K), x.2) ∈ H := by
      have hfinite : x.2 ∈ finiteCongruenceSubgroup f := by
        simpa [m] using hx'.2
      have := hf hfinite
      change g x.2 ∈ H at this
      exact this
    have hmul := H.mul_mem hinf hfin
    have hqx :
        q x =
          q (x.1, (1 : FiniteIdeleGroup K)) *
            q ((1 : InfiniteIdeleGroup K), x.2) := by
      rw [← map_mul]
      apply congrArg q
      apply Prod.ext
      · exact (mul_one x.1).symm
      · exact (one_mul x.2).symm
    rw [← hqx] at hmul
    exact hmul
  refine ⟨m, ?_⟩
  rw [Modulus.congruenceSubgroup, Subgroup.map_le_iff_le_comap]
  apply sup_le
  · exact hJ
  · intro x hx
    change q x ∈ H
    have hxone : q x = 1 := by
      exact QuotientGroup.eq_one_iff x |>.2 hx
    rw [hxone]
    exact H.one_mem

/-- A modulus whose ray congruence subgroup lies in the given open
subgroup. -/
noncomputable def chosenModulusInside
    (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) :
    Modulus K :=
  Classical.choose
    (exists_congruenceSubgroup_le_of_isOpen H hH)

/-- The chosen modulus has the required subgroup
inclusion. -/
theorem chosenModulusInside_spec
    (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) :
    (chosenModulusInside H hH).congruenceSubgroup ≤ H :=
  Classical.choose_spec
    (exists_congruenceSubgroup_le_of_isOpen H hH)

/-- Closed finite-index subgroups are open, hence also contain a chosen ray
congruence subgroup. -/
noncomputable def modulusInsideClosedFiniteIndex
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Modulus K :=
  chosenModulusInside H
    (H.isOpen_of_isClosed_of_finiteIndex hclosed)

/-- Specification of the modulus selected for a closed finite-index
subgroup. -/
theorem modulusInsideClosedFiniteIndex_spec
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (modulusInsideClosedFiniteIndex H hclosed).congruenceSubgroup ≤ H :=
  chosenModulusInside_spec H
    (H.isOpen_of_isClosed_of_finiteIndex hclosed)

/-- A subgroup of the idele class group is closed of
finite index exactly when it contains a ray congruence subgroup. -/
theorem isClosed_and_finiteIndex_iff_exists_congruenceSubgroup_le
    (H : Subgroup (IdeleClassGroup K)) :
    (IsClosed (H : Set (IdeleClassGroup K)) ∧ H.FiniteIndex) ↔
      ∃ m : Modulus K, m.congruenceSubgroup ≤ H := by
  constructor
  · rintro ⟨hHclosed, hHfinite⟩
    let : H.FiniteIndex := hHfinite
    exact exists_congruenceSubgroup_le_of_isOpen H
      (H.isOpen_of_isClosed_of_finiteIndex hHclosed)
  · rintro ⟨m, hm⟩
    have hHopen : IsOpen (H : Set (IdeleClassGroup K)) :=
      Subgroup.isOpen_mono hm (isOpen_congruenceSubgroup m)
    have : H.FiniteIndex :=
      Subgroup.finiteIndex_of_le hm
    exact ⟨H.isClosed_of_isOpen hHopen, inferInstance⟩

end RayClass

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.Narrow
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Narrow ideal classes

This file proves the exact sequence from
global unit signs through the narrow and ordinary class groups.
-/

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace RayClass

theorem finiteCongruenceSubgroup_zero :
    finiteCongruenceSubgroup (0 : FiniteModulus K) =
      FiniteIdeleGroup.integralSubgroup (K := K) := by
  ext a
  simp only [mem_finiteCongruenceSubgroup_iff,
    Finsupp.zero_apply, localHigherUnitGroup_zero,
    FiniteIdeleGroup.mem_integralSubgroup_iff]

theorem narrowIdeleCongruenceSubgroup_zero_le_integral :
    (Modulus.narrowOfFinite (0 : FiniteModulus K)).ideleCongruenceSubgroup ≤
      IdeleGroup.integralAtFinitePlaces (K := K) := by
  rw [Modulus.ideleCongruenceSubgroup_narrowOfFinite]
  intro a ha
  change a.2 ∈ FiniteIdeleGroup.integralSubgroup (K := K)
  rw [← finiteCongruenceSubgroup_zero (K := K)]
  exact ha.2

/-- The subgroup generated by the zero-modulus congruence subgroup and
the principal ideles; its quotient is the narrow class group. -/
def narrowDenominator :
    Subgroup (IdeleGroup K) :=
  (Modulus.narrowOfFinite (0 : FiniteModulus K)).ideleCongruenceSubgroup ⊔
    IdeleGroup.principalSubgroup K

/-- The narrow class group realized as an idele quotient. -/
abbrev NarrowClassGroup
    (K : Type*) [Field K] [NumberField K] :=
  IdeleGroup K ⧸ narrowDenominator (K := K)

/-- The ray class group with zero finite part and every real place selected is
the narrow class group. -/
def rayClassGroupNarrowZeroEquivNarrowClassGroup :
    RayClassGroup (Modulus.narrowOfFinite (0 : FiniteModulus K)) ≃*
      NarrowClassGroup K :=
  rayClassGroupEquivIdeleQuotient
    (Modulus.narrowOfFinite (0 : FiniteModulus K))

/-- The canonical map from the narrow class group to the ordinary ideal
class group. -/
def narrowToClassGroup :
    NarrowClassGroup K →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift (narrowDenominator (K := K))
    (IdeleGroup.idealClass (K := K)) (by
      intro a ha
      rw [narrowDenominator, Subgroup.mem_sup] at ha
      obtain ⟨u, hu, p, hp, rfl⟩ := ha
      obtain ⟨x, rfl⟩ := hp
      rw [MonoidHom.mem_ker]
      rw [map_mul, IdeleGroup.idealClass_principalIdele, mul_one]
      change ClassGroup.mk K (IdeleGroup.fractionalIdeal u) = 1
      have hu' :
          u ∈ IdeleGroup.integralAtFinitePlaces (K := K) :=
        narrowIdeleCongruenceSubgroup_zero_le_integral hu
      rw [← IdeleGroup.fractionalIdeal_ker,
        MonoidHom.mem_ker] at hu'
      rw [hu', map_one])

theorem narrowToClassGroup_mk (a : IdeleGroup K) :
    narrowToClassGroup
      (QuotientGroup.mk' (narrowDenominator (K := K)) a) =
      IdeleGroup.idealClass a :=
  QuotientGroup.lift_mk _ _ _

theorem narrowToClassGroup_surjective :
    Function.Surjective
      (narrowToClassGroup (K := K)) := by
  intro c
  obtain ⟨a, rfl⟩ :=
    IdeleGroup.idealClass_surjective (K := K) c
  exact ⟨QuotientGroup.mk'
    (narrowDenominator (K := K)) a,
    narrowToClassGroup_mk a⟩

/-- The quotient of infinite ideles by the positive congruence
subgroup. -/
abbrev realSignGroup
    (K : Type*) [Field K] [NumberField K] :=
  InfiniteIdeleGroup K ⧸ narrowInfiniteCongruenceSubgroup (K := K)

/-- Embed an infinite idele as an idele with trivial finite component. -/
def infiniteToIdele :
    InfiniteIdeleGroup K →* IdeleGroup K where
  toFun a := (a, 1)
  map_one' := rfl
  map_mul' _ _ := by simp

/-- Map an infinite idele to its narrow ideal class. -/
def infiniteToNarrow :
    InfiniteIdeleGroup K →* NarrowClassGroup K :=
  (QuotientGroup.mk' (narrowDenominator (K := K))).comp
    (infiniteToIdele (K := K))

theorem narrowInfiniteCongruenceSubgroup_le_infiniteToNarrow_ker :
    narrowInfiniteCongruenceSubgroup (K := K) ≤
      (infiniteToNarrow (K := K)).ker := by
  intro a ha
  rw [MonoidHom.mem_ker]
  change ((infiniteToIdele (K := K) a :
    IdeleGroup K) : NarrowClassGroup K) = 1
  rw [QuotientGroup.eq_one_iff]
  apply Subgroup.mem_sup_left
  rw [Modulus.ideleCongruenceSubgroup_narrowOfFinite]
  exact ⟨ha, by
    rw [finiteCongruenceSubgroup_zero]
    exact (FiniteIdeleGroup.integralSubgroup (K := K)).one_mem⟩

/-- The homomorphism from real sign classes to the narrow class group. -/
def signToNarrow :
    realSignGroup K →* NarrowClassGroup K :=
  QuotientGroup.lift (narrowInfiniteCongruenceSubgroup (K := K))
    (infiniteToNarrow (K := K))
    (narrowInfiniteCongruenceSubgroup_le_infiniteToNarrow_ker (K := K))

@[simp]
theorem signToNarrow_mk (a : InfiniteIdeleGroup K) :
    signToNarrow
        (QuotientGroup.mk'
          (narrowInfiniteCongruenceSubgroup (K := K)) a) =
      QuotientGroup.mk' (narrowDenominator (K := K))
        (infiniteToIdele (K := K) a) :=
  QuotientGroup.lift_mk _ _ _

theorem signToNarrow_range_eq_narrowToClassGroup_ker :
    (signToNarrow (K := K)).range =
      (narrowToClassGroup (K := K)).ker := by
  apply le_antisymm
  · rintro z ⟨s, rfl⟩
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (narrowInfiniteCongruenceSubgroup (K := K)) s
    rw [MonoidHom.mem_ker, signToNarrow_mk,
      narrowToClassGroup_mk]
    change ClassGroup.mk K
        (FiniteIdeleGroup.fractionalIdeal (1 :
          FiniteIdeleGroup K)) = 1
    simp
  · intro z hz
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (narrowDenominator (K := K)) z
    rw [MonoidHom.mem_ker, narrowToClassGroup_mk] at hz
    have ha :
        a ∈ IdeleGroup.ordinaryIdealClassSubgroup (K := K) := by
      rw [IdeleGroup.ordinaryIdealClassSubgroup_eq_ker]
      exact hz
    rw [IdeleGroup.ordinaryIdealClassSubgroup,
      Subgroup.mem_sup] at ha
    obtain ⟨u, hu, p, hp, rfl⟩ := ha
    have hfinite :
        (1, u.2) ∈
          (Modulus.narrowOfFinite (0 : FiniteModulus K)).ideleCongruenceSubgroup := by
      rw [Modulus.ideleCongruenceSubgroup_narrowOfFinite]
      refine ⟨?_, ?_⟩
      · exact (narrowInfiniteCongruenceSubgroup (K := K)).one_mem
      · rw [finiteCongruenceSubgroup_zero]
        exact hu
    have hfiniteDen :
        (1, u.2) ∈ narrowDenominator (K := K) :=
      Subgroup.mem_sup_left hfinite
    have hpDen :
        p ∈ narrowDenominator (K := K) :=
      Subgroup.mem_sup_right hp
    have huDecomp :
        u = (u.1, 1) * (1, u.2) := by
      ext <;> simp
    have hfiniteQuot :
        QuotientGroup.mk' (narrowDenominator (K := K))
            (1, u.2) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hfiniteDen
    have hpQuot :
        QuotientGroup.mk' (narrowDenominator (K := K)) p = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hpDen
    refine ⟨QuotientGroup.mk'
      (narrowInfiniteCongruenceSubgroup (K := K)) u.1, ?_⟩
    rw [signToNarrow_mk]
    change
      QuotientGroup.mk' (narrowDenominator (K := K))
          (u.1, 1) =
        QuotientGroup.mk' (narrowDenominator (K := K))
          (u * p)
    calc
      QuotientGroup.mk' (narrowDenominator (K := K))
          (u.1, 1) =
          QuotientGroup.mk' (narrowDenominator (K := K)) u := by
            calc
              QuotientGroup.mk' (narrowDenominator (K := K))
                  (u.1, 1) =
                  QuotientGroup.mk' (narrowDenominator (K := K))
                    ((u.1, 1) * (1, u.2)) := by
                      rw [map_mul, hfiniteQuot]
                      exact (mul_one
                        (QuotientGroup.mk' (narrowDenominator (K := K))
                          (u.1, 1))).symm
              _ = QuotientGroup.mk'
                  (narrowDenominator (K := K)) u :=
                congrArg
                  (QuotientGroup.mk'
                    (narrowDenominator (K := K)))
                  huDecomp.symm
      _ = QuotientGroup.mk' (narrowDenominator (K := K))
          (u * p) := by
            rw [map_mul, hpQuot]
            exact (mul_one
              (QuotientGroup.mk' (narrowDenominator (K := K)) u)).symm

/-- The inclusion of global integral units into the field units. -/
def integralUnitToFieldUnit :
    (𝓞 K)ˣ →* Kˣ :=
  Units.map (algebraMap (𝓞 K) K)

/-- A field unit generates the unit fractional ideal exactly when it comes
from a global integral unit. -/
theorem toPrincipalIdeal_eq_one_iff_mem_integralUnits
    (x : Kˣ) :
    toPrincipalIdeal (𝓞 K) K x = 1 ↔
      x ∈ (integralUnitToFieldUnit (K := K)).range := by
  constructor
  · intro hx
    have hx' :
        FractionalIdeal.spanSingleton
            (nonZeroDivisors (𝓞 K)) (x : K) =
          FractionalIdeal.spanSingleton
            (nonZeroDivisors (𝓞 K)) (1 : K) := by
      simpa only [coe_toPrincipalIdeal,
        Units.val_one, FractionalIdeal.spanSingleton_one] using
        congrArg Units.val hx
    obtain ⟨u, hu⟩ :=
      (FractionalIdeal.spanSingleton_eq_spanSingleton).mp hx'
    refine ⟨u⁻¹, ?_⟩
    apply Units.ext
    change algebraMap (𝓞 K) K (↑(u⁻¹) : 𝓞 K) = (x : K)
    change algebraMap (𝓞 K) K (u : 𝓞 K) * (x : K) = 1 at hu
    simpa using (eq_inv_of_mul_eq_one_right hu).symm
  · rintro ⟨u, rfl⟩
    apply Units.ext
    rw [coe_toPrincipalIdeal]
    change FractionalIdeal.spanSingleton
        (nonZeroDivisors (𝓞 K))
          (algebraMap (𝓞 K) K (u : 𝓞 K)) =
      (1 : FractionalIdeal
        (nonZeroDivisors (𝓞 K)) K)
    rw [← FractionalIdeal.spanSingleton_one]
    apply
      (FractionalIdeal.spanSingleton_eq_spanSingleton).mpr
    refine ⟨u⁻¹, ?_⟩
    change algebraMap (𝓞 K) K (↑(u⁻¹) : 𝓞 K) *
        algebraMap (𝓞 K) K (u : 𝓞 K) = 1
    rw [← map_mul]
    simp

/-- The archimedean image of a global integral unit. -/
def integralUnitToInfiniteIdele :
    (𝓞 K)ˣ →* InfiniteIdeleGroup K :=
  (MonoidHom.fst _ _).comp
    ((IdeleGroup.principalIdele K).comp
      (integralUnitToFieldUnit (K := K)))

/-- The totally positive global units. -/
def totallyPositiveUnitSubgroup :
    Subgroup ((𝓞 K)ˣ) :=
  Subgroup.comap (integralUnitToInfiniteIdele (K := K))
    (narrowInfiniteCongruenceSubgroup (K := K))

/-- The sign classes of global integral units. -/
abbrev IntegralUnitSignGroup :=
  (𝓞 K)ˣ ⧸ totallyPositiveUnitSubgroup (K := K)

/-- Send a global integral unit to its real sign class. -/
def integralUnitToRealSign :
    (𝓞 K)ˣ →* realSignGroup K :=
  (QuotientGroup.mk'
      (narrowInfiniteCongruenceSubgroup (K := K))).comp
    (integralUnitToInfiniteIdele (K := K))

theorem totallyPositiveUnitSubgroup_le_integralUnitToRealSign_ker :
    totallyPositiveUnitSubgroup (K := K) ≤
      (integralUnitToRealSign (K := K)).ker := by
  intro u hu
  rw [MonoidHom.mem_ker]
  exact (QuotientGroup.eq_one_iff _).mpr hu

/-- The induced map from integral-unit sign classes to real sign
classes. -/
def integralUnitSignToRealSign :
    IntegralUnitSignGroup (K := K) →* realSignGroup K :=
  QuotientGroup.lift
    (totallyPositiveUnitSubgroup (K := K))
    (integralUnitToRealSign (K := K))
    (totallyPositiveUnitSubgroup_le_integralUnitToRealSign_ker
      (K := K))

@[simp]
theorem integralUnitSignToRealSign_mk (u : (𝓞 K)ˣ) :
    integralUnitSignToRealSign
        (QuotientGroup.mk'
          (totallyPositiveUnitSubgroup (K := K)) u) =
      QuotientGroup.mk'
        (narrowInfiniteCongruenceSubgroup (K := K))
        (integralUnitToInfiniteIdele (K := K) u) :=
  QuotientGroup.lift_mk _ _ _

theorem integralUnitSignToRealSign_injective :
    Function.Injective
      (integralUnitSignToRealSign (K := K)) := by
  intro x y hxy
  obtain ⟨u, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (totallyPositiveUnitSubgroup (K := K)) x
  obtain ⟨v, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (totallyPositiveUnitSubgroup (K := K)) y
  rw [integralUnitSignToRealSign_mk,
    integralUnitSignToRealSign_mk] at hxy
  have hxy' :
      integralUnitToInfiniteIdele (K := K) u /
          integralUnitToInfiniteIdele (K := K) v ∈
        narrowInfiniteCongruenceSubgroup (K := K) :=
    (QuotientGroup.eq_iff_div_mem
      (N := narrowInfiniteCongruenceSubgroup (K := K))
      (x := integralUnitToInfiniteIdele (K := K) u)
      (y := integralUnitToInfiniteIdele (K := K) v)).mp hxy
  apply
    (QuotientGroup.eq_iff_div_mem
      (N := totallyPositiveUnitSubgroup (K := K))
      (x := u) (y := v)).mpr
  change integralUnitToInfiniteIdele (K := K) (u / v) ∈
    narrowInfiniteCongruenceSubgroup (K := K)
  simpa using hxy'

theorem principalIdele_integralUnit_finite_integral
    (u : (𝓞 K)ˣ) :
    (IdeleGroup.principalIdele K
        (integralUnitToFieldUnit (K := K) u)).2 ∈
      FiniteIdeleGroup.integralSubgroup (K := K) := by
  rw [← FiniteIdeleGroup.fractionalIdeal_ker,
    MonoidHom.mem_ker]
  change IdeleGroup.fractionalIdeal
      (IdeleGroup.principalIdele K
        (integralUnitToFieldUnit (K := K) u)) = 1
  rw [IdeleGroup.fractionalIdeal_principalIdele]
  exact
    (toPrincipalIdeal_eq_one_iff_mem_integralUnits
      (integralUnitToFieldUnit (K := K) u)).mpr
      ⟨u, rfl⟩

theorem signToNarrow_integralUnit (u : (𝓞 K)ˣ) :
    signToNarrow
        (QuotientGroup.mk'
          (narrowInfiniteCongruenceSubgroup (K := K))
          (integralUnitToInfiniteIdele (K := K) u)) = 1 := by
  rw [signToNarrow_mk]
  let p : IdeleGroup K :=
    IdeleGroup.principalIdele K
      (integralUnitToFieldUnit (K := K) u)
  have hp :
      p ∈ IdeleGroup.principalSubgroup K :=
    ⟨integralUnitToFieldUnit (K := K) u, rfl⟩
  have hfinite :
      (1, p.2) ∈
        (Modulus.narrowOfFinite (0 : FiniteModulus K)).ideleCongruenceSubgroup := by
    rw [Modulus.ideleCongruenceSubgroup_narrowOfFinite]
    refine ⟨(narrowInfiniteCongruenceSubgroup (K := K)).one_mem, ?_⟩
    rw [finiteCongruenceSubgroup_zero]
    exact principalIdele_integralUnit_finite_integral u
  have hfiniteDen :
      (1, p.2) ∈ narrowDenominator (K := K) :=
    Subgroup.mem_sup_left hfinite
  have hpDen :
      p ∈ narrowDenominator (K := K) :=
    Subgroup.mem_sup_right hp
  have hpDecomp :
      p = (p.1, 1) * (1, p.2) := by
    ext <;> simp
  have hfiniteQuot :
      QuotientGroup.mk' (narrowDenominator (K := K))
          (1, p.2) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hfiniteDen
  have hpQuot :
      QuotientGroup.mk' (narrowDenominator (K := K)) p = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hpDen
  change QuotientGroup.mk' (narrowDenominator (K := K))
      (p.1, 1) = 1
  calc
    QuotientGroup.mk' (narrowDenominator (K := K))
        (p.1, 1) =
        QuotientGroup.mk' (narrowDenominator (K := K))
          ((p.1, 1) * (1, p.2)) := by
            rw [map_mul, hfiniteQuot]
            exact (mul_one
              (QuotientGroup.mk' (narrowDenominator (K := K))
                (p.1, 1))).symm
    _ = QuotientGroup.mk' (narrowDenominator (K := K)) p :=
      congrArg
        (QuotientGroup.mk' (narrowDenominator (K := K)))
        hpDecomp.symm
    _ = 1 := hpQuot

theorem integralUnitSignToRealSign_range_eq_signToNarrow_ker :
    (integralUnitSignToRealSign (K := K)).range =
      (signToNarrow (K := K)).ker := by
  apply le_antisymm
  · rintro s ⟨q, rfl⟩
    obtain ⟨u, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (totallyPositiveUnitSubgroup (K := K)) q
    rw [MonoidHom.mem_ker,
      integralUnitSignToRealSign_mk]
    exact signToNarrow_integralUnit u
  · intro s hs
    obtain ⟨a, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (narrowInfiniteCongruenceSubgroup (K := K)) s
    rw [MonoidHom.mem_ker, signToNarrow_mk] at hs
    have hs' :
        infiniteToIdele (K := K) a ∈
          narrowDenominator (K := K) :=
      (QuotientGroup.eq_one_iff _).mp hs
    rw [narrowDenominator, Subgroup.mem_sup] at hs'
    obtain ⟨c, hc, p, hp, hcp⟩ := hs'
    obtain ⟨x, rfl⟩ := hp
    have hcIntegral :
        c ∈ IdeleGroup.integralAtFinitePlaces (K := K) :=
      narrowIdeleCongruenceSubgroup_zero_le_integral hc
    have hcFractionalIdeal :
        IdeleGroup.fractionalIdeal c = 1 := by
      rw [← MonoidHom.mem_ker,
        IdeleGroup.fractionalIdeal_ker]
      exact hcIntegral
    have hxIdeal :
        toPrincipalIdeal (𝓞 K) K x = 1 := by
      calc
        toPrincipalIdeal (𝓞 K) K x =
            IdeleGroup.fractionalIdeal
              (IdeleGroup.principalIdele K x) :=
          (IdeleGroup.fractionalIdeal_principalIdele x).symm
        _ = IdeleGroup.fractionalIdeal c *
            IdeleGroup.fractionalIdeal
              (IdeleGroup.principalIdele K x) := by
          rw [hcFractionalIdeal, one_mul]
        _ = IdeleGroup.fractionalIdeal
            (c * IdeleGroup.principalIdele K x) := by
          rw [map_mul]
        _ = IdeleGroup.fractionalIdeal
            (infiniteToIdele (K := K) a) :=
          congrArg (IdeleGroup.fractionalIdeal (K := K)) hcp
        _ = 1 := by
          change FiniteIdeleGroup.fractionalIdeal
            (1 : FiniteIdeleGroup K) = 1
          simp
    obtain ⟨u, hu⟩ :=
      (toPrincipalIdeal_eq_one_iff_mem_integralUnits x).mp
        hxIdeal
    have hcInfinite :
        c.1 ∈ narrowInfiniteCongruenceSubgroup (K := K) :=
      by
        rw [← Modulus.infiniteCongruenceSubgroup_narrowOfFinite]
        exact hc.1
    have hcInfiniteQuot :
        QuotientGroup.mk'
            (narrowInfiniteCongruenceSubgroup (K := K)) c.1 = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hcInfinite
    have hcpInfinite :
        c.1 * (IdeleGroup.principalIdele K x).1 = a :=
      congrArg Prod.fst hcp
    refine ⟨QuotientGroup.mk'
      (totallyPositiveUnitSubgroup (K := K)) u, ?_⟩
    rw [integralUnitSignToRealSign_mk]
    have huInfinite :
        integralUnitToInfiniteIdele (K := K) u =
          (IdeleGroup.principalIdele K x).1 := by
      change
        (IdeleGroup.principalIdele K
          (integralUnitToFieldUnit (K := K) u)).1 =
          (IdeleGroup.principalIdele K x).1
      rw [hu]
    rw [huInfinite]
    calc
      QuotientGroup.mk'
          (narrowInfiniteCongruenceSubgroup (K := K))
          (IdeleGroup.principalIdele K x).1 =
          QuotientGroup.mk'
            (narrowInfiniteCongruenceSubgroup (K := K))
            (c.1 * (IdeleGroup.principalIdele K x).1) := by
              rw [map_mul, hcInfiniteQuot]
              exact (one_mul
                (QuotientGroup.mk'
                  (narrowInfiniteCongruenceSubgroup (K := K))
                  (IdeleGroup.principalIdele K x).1)).symm
      _ = QuotientGroup.mk'
          (narrowInfiniteCongruenceSubgroup (K := K)) a :=
        congrArg
          (QuotientGroup.mk'
            (narrowInfiniteCongruenceSubgroup (K := K)))
          hcpInfinite

/-- The exact sequence

`1 → 𝓞_Kˣ / 𝓞_{K,+}ˣ → ∏_{v real} ℝˣ / ℝ_{>0}ˣ
  → Cl_K¹ → Cl_K → 1`.

Here complex places contribute a trivial sign quotient, so `realSignGroup`
may uniformly be defined using all infinite places. -/
theorem narrowClassGroup_exact_sequence :
    Function.Injective
        (integralUnitSignToRealSign (K := K)) ∧
      (integralUnitSignToRealSign (K := K)).range =
        (signToNarrow (K := K)).ker ∧
      (signToNarrow (K := K)).range =
        (narrowToClassGroup (K := K)).ker ∧
      Function.Surjective (narrowToClassGroup (K := K)) := by
  exact ⟨integralUnitSignToRealSign_injective,
    integralUnitSignToRealSign_range_eq_signToNarrow_ker,
    signToNarrow_range_eq_narrowToClassGroup_ker,
    narrowToClassGroup_surjective⟩

end RayClass

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.Conductor
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Narrow finite conductors

This file constructs the finite part of the conductor in the convention
where every real place has the positive ray condition.  It is therefore a
*narrow finite conductor*, not yet the full global conductor of an
arbitrary modulus with an archimedean component.

The narrow finite conductor is the gcd of all finite moduli whose ray
class fields contain the given class field.  On norm subgroups, those are
exactly the moduli `m` for which `C_K^m ≤ H`.

We construct the gcd rather than postulating it.  At each finite prime its
exponent is the least exponent occurring among all defining moduli.  A
single defining modulus bounds the support, so these pointwise minima
assemble into a genuine finitely supported modulus.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- A modulus defines a ray class field containing the class field
corresponding to `H` exactly when its congruence subgroup lies in `H`. -/
def IsDefiningModulus
    (H : Subgroup (IdeleClassGroup K))
    (m : RayClass.Modulus K) : Prop :=
  m.congruenceSubgroup ≤ H

/-- An idèle-class subgroup for which a finite ray-class defining modulus
exists.  This is precisely the domain on which the narrow finite conductor
is defined. -/
abbrev ConductorialSubgroup
    (K : Type*) [Field K] [NumberField K] :=
  {H : Subgroup (IdeleClassGroup K) //
    ∃ m : RayClass.Modulus K, IsDefiningModulus H m}

/-- At every finite place, some defining full modulus supplies a finite
defining exponent.  This is the nonemptiness input for the pointwise finite
conductor minimum. -/
theorem exists_definingFiniteExponent
    (H : Subgroup (IdeleClassGroup K))
    (h : ∃ m, IsDefiningModulus H m)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ n : ℕ, ∃ m : RayClass.Modulus K,
      IsDefiningModulus H m ∧ m.finitePart v = n := by
  let m := Classical.choose h
  exact ⟨m.finitePart v, m, Classical.choose_spec h, rfl⟩

namespace ConductorialSubgroup

/-- A chosen full modulus defining a conductorial subgroup. -/
noncomputable def chosenDefiningModulus
    (H : ConductorialSubgroup K) :
    RayClass.Modulus K :=
  Classical.choose H.2

/-- The chosen full defining modulus has the advertised defining property. -/
theorem chosenDefiningModulus_spec
    (H : ConductorialSubgroup K) :
    IsDefiningModulus H.1 H.chosenDefiningModulus :=
  Classical.choose_spec H.2

/-- The finite part of one chosen defining modulus, used to bound the
support of the narrow finite conductor. -/
noncomputable def narrowFiniteConductorBoundingModulus
    (H : ConductorialSubgroup K) :
    RayClass.FiniteModulus K :=
  H.chosenDefiningModulus.finitePart

/-- The finite bounding modulus comes from an actual defining full modulus. -/
theorem narrowFiniteConductorBoundingModulus_spec
    (H : ConductorialSubgroup K) :
    ∃ m : RayClass.Modulus K,
      IsDefiningModulus H.1 m ∧
        m.finitePart = H.narrowFiniteConductorBoundingModulus :=
  ⟨H.chosenDefiningModulus, H.chosenDefiningModulus_spec, rfl⟩

/-- The least narrow finite conductor exponent at `v` among all defining
moduli. -/
noncomputable def narrowFiniteConductorExponent
  (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.find (exists_definingFiniteExponent H.1 H.2 v)

/-- The least narrow finite conductor exponent is attained by an actual
defining modulus. -/
theorem narrowFiniteConductorExponent_spec
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ m : RayClass.Modulus K,
      IsDefiningModulus H.1 m ∧
        m.finitePart v = H.narrowFiniteConductorExponent v :=
  Nat.find_spec (exists_definingFiniteExponent H.1 H.2 v)

/-- The narrow finite conductor exponent is no larger than the exponent in
any defining modulus. -/
theorem narrowFiniteConductorExponent_le
    (H : ConductorialSubgroup K)
    {m : RayClass.Modulus K}
    (hm : IsDefiningModulus H.1 m)
    (v : HeightOneSpectrum (𝓞 K)) :
    H.narrowFiniteConductorExponent v ≤ m.finitePart v := by
  exact Nat.find_min'
    (exists_definingFiniteExponent H.1 H.2 v)
    ⟨m, hm, rfl⟩

/-- The finite part of the conductor in the all-real-positive (narrow)
convention. -/
noncomputable def narrowFiniteConductor
    (H : ConductorialSubgroup K) :
    RayClass.FiniteModulus K where
  toFun := H.narrowFiniteConductorExponent
  support :=
    H.narrowFiniteConductorBoundingModulus.support.filter
      (fun v => H.narrowFiniteConductorExponent v ≠ 0)
  mem_support_toFun := by
    intro v
    simp only [Finset.mem_filter, Finsupp.mem_support_iff]
    constructor
    · exact fun hv => hv.2
    · intro hv
      refine ⟨?_, hv⟩
      intro hbound
      have hle :
          H.narrowFiniteConductorExponent v ≤
            H.narrowFiniteConductorBoundingModulus v := by
        simpa only [narrowFiniteConductorBoundingModulus] using
        H.narrowFiniteConductorExponent_le
          H.chosenDefiningModulus_spec v
      rw [hbound] at hle
      exact hv (Nat.eq_zero_of_le_zero hle)

/-- Evaluating the narrow finite conductor returns its finite local
conductor exponent. -/
@[simp]
theorem narrowFiniteConductor_apply
    (H : ConductorialSubgroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    H.narrowFiniteConductor v = H.narrowFiniteConductorExponent v :=
  rfl

/-- The narrow finite conductor divides every defining modulus
(equivalently, its exponents are pointwise no larger). -/
theorem narrowFiniteConductor_le
    (H : ConductorialSubgroup K)
    {m : RayClass.Modulus K}
    (hm : IsDefiningModulus H.1 m) :
    H.narrowFiniteConductor ≤ m.finitePart := by
  intro v
  exact H.narrowFiniteConductorExponent_le hm v

/-- Universal gcd characterization of the narrow finite conductor. -/
theorem le_narrowFiniteConductor_iff
    (H : ConductorialSubgroup K)
    (d : RayClass.FiniteModulus K) :
    d ≤ H.narrowFiniteConductor ↔
      ∀ m, IsDefiningModulus H.1 m → d ≤ m.finitePart := by
  constructor
  · intro hd m hm
    exact hd.trans (H.narrowFiniteConductor_le hm)
  · intro hd v
    obtain ⟨m, hm, hmv⟩ :=
      H.narrowFiniteConductorExponent_spec v
    change d v ≤ H.narrowFiniteConductorExponent v
    rw [← hmv]
    exact hd m hm v

/-- A conductorial subgroup is open because it contains a ray congruence
subgroup. -/
theorem isOpen
    (H : ConductorialSubgroup K) :
    IsOpen ((H.1 : Subgroup (IdeleClassGroup K)) : Set (IdeleClassGroup K)) := by
  obtain ⟨m, hm⟩ := H.2
  exact Subgroup.isOpen_mono hm (RayClass.isOpen_congruenceSubgroup m)

/-- A conductorial subgroup is closed. -/
theorem isClosed
    (H : ConductorialSubgroup K) :
    IsClosed ((H.1 : Subgroup (IdeleClassGroup K)) : Set (IdeleClassGroup K)) :=
  H.1.isClosed_of_isOpen H.isOpen

/-- A conductorial subgroup has finite index. -/
instance finiteIndex
    (H : ConductorialSubgroup K) :
    H.1.FiniteIndex := by
  obtain ⟨m, hm⟩ := H.2
  exact Subgroup.finiteIndex_of_le hm

/-- The narrow finite conductor is the gcd of the finite parts of the
defining full moduli. -/
theorem narrowFiniteConductor_is_gcd
    (H : ConductorialSubgroup K) :
    (∀ m, IsDefiningModulus H.1 m → H.narrowFiniteConductor ≤ m.finitePart) ∧
      (∀ d, (∀ m, IsDefiningModulus H.1 m → d ≤ m.finitePart) →
        d ≤ H.narrowFiniteConductor) := by
  constructor
  · intro m hm
    exact H.narrowFiniteConductor_le hm
  · intro d hd
    exact (H.le_narrowFiniteConductor_iff d).2 hd

end ConductorialSubgroup

/-- A closed finite-index subgroup always has at least one defining
modulus. -/
theorem exists_definingModulus_of_isClosed_finiteIndex
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ∃ m, IsDefiningModulus H m :=
  ⟨RayClass.modulusInsideClosedFiniteIndex H hclosed,
    by
      simpa only [IsDefiningModulus] using
        RayClass.modulusInsideClosedFiniteIndex_spec H hclosed⟩

namespace ConductorialSubgroup

/-- The conductorial subgroup canonically associated to a closed
finite-index idèle-class subgroup. -/
noncomputable def ofClosedFiniteIndex
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ConductorialSubgroup K :=
  ⟨H, exists_definingModulus_of_isClosed_finiteIndex H hclosed⟩

end ConductorialSubgroup

end GlobalClassFields
end GlobalClassFieldTheory

end

end
