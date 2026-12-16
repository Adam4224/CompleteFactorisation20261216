-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0044
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0115
public import Mathlib.GroupTheory.Index
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

-- Begin source: ValuedFieldTheory.Ramification.Herbrand.Tower
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Finite-group sources for Herbrand's theorem

This file isolates the part of the Herbrand quotient theorem which is
independent of valuations.  A discrete nonarchimedean depth has the two
properties of `i(σ) = v(σ(a) - a)` used in the ramification-depth proof: multiplication
does not decrease the minimum depth, and it is exactly the minimum when the
two depths differ.

For a finite group modulo a normal subgroup, every nontrivial quotient fibre
has a representative of maximal (finite) depth.  The main result below proves
the identity

`i(σ τ) = min (i(σ), i(τ))`

for such a representative `σ` and every `τ` in the normal subgroup.  The
remaining valued-field input for the Herbrand quotient theorem is the quotient-depth identity: the depth
on the quotient is the normalized sum of the depths in this fibre.  That
input is deliberately not packaged here as a hypothesis or data field.
-/

noncomputable section

universe u

namespace RamificationTheory.DiscreteValuationField
namespace HerbrandGroupTheory

variable {G : Type u} [Group G]

/-- The purely group-theoretic laws of the discrete depth used in the proof
of Herbrand's theorem.  The value `⊤` occurs exactly at the identity. -/
structure NonarchimedeanDepth (G : Type u) [Group G] where
  /-- The discrete nonarchimedean depth of each group element. -/
  depth : G → WithTop ℕ
  /-- An element has infinite depth exactly when it is the identity. -/
  depth_eq_top_iff : ∀ σ, depth σ = ⊤ ↔ σ = 1
  /-- The depth of a product is at least the minimum depth of its factors. -/
  depth_mul_ge_min : ∀ σ τ, min (depth σ) (depth τ) ≤ depth (σ * τ)
  /-- Factors of unequal depth give a product whose depth is their minimum. -/
  depth_mul_eq_min_of_ne :
    ∀ {σ τ}, depth σ ≠ depth τ → depth (σ * τ) = min (depth σ) (depth τ)
  /-- Depth is invariant under conjugation. -/
  depth_conj : ∀ γ σ, depth (γ * σ * γ⁻¹) = depth σ

namespace NonarchimedeanDepth

variable (D : NonarchimedeanDepth G)

/-- States the theorem `depth_one`. -/
@[simp] theorem depth_one : D.depth 1 = ⊤ :=
  (D.depth_eq_top_iff 1).2 rfl

/-- States the theorem `depth_ne_top_iff`. -/
theorem depth_ne_top_iff {σ : G} : D.depth σ ≠ ⊤ ↔ σ ≠ 1 := by
  rw [not_iff_not]
  exact D.depth_eq_top_iff σ

variable (H : Subgroup G) [H.Normal]

/-- The fibre of the canonical quotient map over `q`. -/
abbrev QuotientFiber (q : G ⧸ H) : Type u :=
  {σ : G // QuotientGroup.mk' H σ = q}

noncomputable local instance subgroupFintype [Finite G] : Fintype H :=
  Fintype.ofFinite H

noncomputable local instance groupFintype [Finite G] : Fintype G :=
  Fintype.ofFinite G

noncomputable local instance quotientFiberFintype [Finite G] (q : G ⧸ H) :
    Fintype (QuotientFiber H q) :=
  Fintype.ofFinite (QuotientFiber H q)

noncomputable local instance quotientFintype [Finite G] : Fintype (G ⧸ H) :=
  Fintype.ofFinite (G ⧸ H)

/-- Provides the instance `quotientFiber_nonempty`. -/
instance quotientFiber_nonempty (q : G ⧸ H) : Nonempty (QuotientFiber H q) := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective H q
  exact ⟨⟨σ, rfl⟩⟩

/-- States the theorem `ne_one_of_mem_quotientFiber`. -/
theorem ne_one_of_mem_quotientFiber {q : G ⧸ H} (hq : q ≠ 1)
    (σ : QuotientFiber H q) : (σ : G) ≠ 1 := by
  intro hσ
  apply hq
  rw [← σ.property, hσ]
  simp

/-- States the theorem `depth_ne_top_of_mem_quotientFiber`. -/
theorem depth_ne_top_of_mem_quotientFiber {q : G ⧸ H} (hq : q ≠ 1)
    (σ : QuotientFiber H q) : D.depth (σ : G) ≠ ⊤ :=
  D.depth_ne_top_iff.2 (ne_one_of_mem_quotientFiber H hq σ)

/-- The finite natural depth of an element in a nontrivial quotient fibre. -/
def quotientFiberDepth {q : G ⧸ H} (hq : q ≠ 1)
    (σ : QuotientFiber H q) : ℕ :=
  (D.depth (σ : G)).untop (D.depth_ne_top_of_mem_quotientFiber H hq σ)

/-- States the theorem `coe_quotientFiberDepth`. -/
theorem coe_quotientFiberDepth {q : G ⧸ H} (hq : q ≠ 1)
    (σ : QuotientFiber H q) :
    (D.quotientFiberDepth H hq σ : WithTop ℕ) = D.depth (σ : G) :=
  WithTop.coe_untop _ _

/-- Every nontrivial fibre of a finite quotient has a representative of
maximal depth.  The conclusion is stated back in `WithTop ℕ`, rather than in
terms of the auxiliary `untop`, so it can be fed directly into the valuation
identity used in the Herbrand quotient theorem. -/
theorem exists_maximal_depth_representative [Finite G]
    {q : G ⧸ H} (hq : q ≠ 1) :
    ∃ σ : G, QuotientGroup.mk' H σ = q ∧
      ∀ γ : G, QuotientGroup.mk' H γ = q → D.depth γ ≤ D.depth σ := by
  classical
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image
    (Finset.univ : Finset (QuotientFiber H q))
    (D.quotientFiberDepth H hq) Finset.univ_nonempty
  refine ⟨σ, σ.property, ?_⟩
  intro γ hγ
  let γ' : QuotientFiber H q := ⟨γ, hγ⟩
  have hnat : D.quotientFiberDepth H hq γ' ≤
      D.quotientFiberDepth H hq σ := hσ γ' (Finset.mem_univ γ')
  rw [← D.coe_quotientFiberDepth H hq γ',
    ← D.coe_quotientFiberDepth H hq σ]
  exact WithTop.coe_le_coe.2 hnat

/-- A right coset is naturally equivalent to the corresponding quotient
fibre.  This is the finite-sum reindexing used after choosing a maximal-depth
representative. -/
def rightCosetEquivQuotientFiber (σ : G) : H ≃ QuotientFiber H (QuotientGroup.mk' H σ) where
  toFun τ := ⟨σ * τ, by
    rw [map_mul]
    simp [(QuotientGroup.eq_one_iff (N := H) (x := (τ : G))).2 τ.property]⟩
  invFun γ := ⟨σ⁻¹ * γ, by
    apply (QuotientGroup.eq_one_iff (N := H) (x := σ⁻¹ * (γ : G))).1
    change QuotientGroup.mk' H (σ⁻¹ * (γ : G)) = 1
    rw [map_mul, map_inv, γ.property]
    simp⟩
  left_inv τ := by
    apply Subtype.ext
    simp
  right_inv γ := by
    apply Subtype.ext
    simp

/-- States the theorem `card_quotientFiber`. -/
theorem card_quotientFiber [Finite G] (σ : G) :
    Fintype.card (QuotientFiber H (QuotientGroup.mk' H σ)) = Fintype.card H := by
  classical
  exact (Fintype.card_congr (rightCosetEquivQuotientFiber H σ)).symm

/-- Reindex a sum over a quotient fibre by multiplication with elements of
the normal subgroup. -/
theorem sum_quotientFiber_eq_sum_subgroup [Finite G]
    {M : Type*} [AddCommMonoid M] (f : G → M) (σ : G) :
    (∑ γ : QuotientFiber H (QuotientGroup.mk' H σ), f (γ : G)) =
      ∑ τ : H, f (σ * τ) := by
  classical
  simpa using Fintype.sum_equiv
    (rightCosetEquivQuotientFiber H σ).symm
    (fun γ : QuotientFiber H (QuotientGroup.mk' H σ) => f (γ : G))
    (fun τ : H => f (σ * τ)) (fun γ => by
      change f (γ : G) = f (σ * (σ⁻¹ * (γ : G)))
      simp)

/-- Partition a finite sum over `G` into the fibres of the quotient map. -/
theorem sum_quotientFiber [Finite G]
    {M : Type*} [AddCommMonoid M] (f : G → M) :
    (∑ q : G ⧸ H, ∑ σ : QuotientFiber H q, f (σ : G)) = ∑ σ : G, f σ := by
  classical
  calc
    (∑ q : G ⧸ H, ∑ σ : QuotientFiber H q, f (σ : G)) =
        ∑ z : (q : G ⧸ H) × QuotientFiber H q, f (z.2 : G) :=
      (Fintype.sum_sigma
        (fun z : (q : G ⧸ H) × QuotientFiber H q => f (z.2 : G))).symm
    _ = ∑ σ : G, f σ := Fintype.sum_equiv
      (Equiv.sigmaFiberEquiv (QuotientGroup.mk' H))
      (fun z : (q : G ⧸ H) × QuotientFiber H q => f (z.2 : G))
      f (fun _ => rfl)

/-- The maximal-representative identity in the proof of Herbrand's theorem.
If `σ` has maximal depth in its quotient fibre, then multiplication by every
`τ ∈ H` truncates the depth exactly at `i(σ)`. -/
theorem depth_mul_eq_min_of_maximal_representative
    {σ : G}
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = QuotientGroup.mk' H σ →
      D.depth γ ≤ D.depth σ)
    (τ : H) :
    D.depth (σ * τ) = min (D.depth (τ : G)) (D.depth σ) := by
  have hfiber : QuotientGroup.mk' H (σ * (τ : G)) = QuotientGroup.mk' H σ := by
    rw [map_mul]
    simp [(QuotientGroup.eq_one_iff (N := H) (x := (τ : G))).2 τ.property]
  rcases lt_trichotomy (D.depth (τ : G)) (D.depth σ) with hlt | heq | hgt
  · simpa [min_comm] using D.depth_mul_eq_min_of_ne hlt.ne'
  · rw [heq, min_self]
    apply le_antisymm (hmax _ hfiber)
    simpa [heq] using D.depth_mul_ge_min σ (τ : G)
  · simpa [min_comm] using D.depth_mul_eq_min_of_ne hgt.ne

/-- The fibre-sum form of the maximal-representative identity.  Composing
`f` with a finite-depth cast gives exactly the sum appearing in
the Herbrand quotient theorem, after the quotient-depth identity supplies the quotient-depth average. -/
theorem sum_depth_quotientFiber_eq_sum_min_of_maximal_representative
    [Finite G] {M : Type*} [AddCommMonoid M]
    (f : WithTop ℕ → M) {σ : G}
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = QuotientGroup.mk' H σ →
      D.depth γ ≤ D.depth σ) :
    (∑ γ : QuotientFiber H (QuotientGroup.mk' H σ), f (D.depth (γ : G))) =
      ∑ τ : H, f (min (D.depth (τ : G)) (D.depth σ)) := by
  rw [sum_quotientFiber_eq_sum_subgroup H (fun γ => f (D.depth γ)) σ]
  apply Finset.sum_congr rfl
  intro τ _
  rw [D.depth_mul_eq_min_of_maximal_representative H hmax τ]

/-- Combined existence form used verbatim in the group-theoretic step of
the Herbrand quotient theorem. -/
theorem exists_representative_depth_mul_eq_min [Finite G]
    {q : G ⧸ H} (hq : q ≠ 1) :
    ∃ σ : G, QuotientGroup.mk' H σ = q ∧
      ∀ τ : H, D.depth (σ * τ) = min (D.depth (τ : G)) (D.depth σ) := by
  obtain ⟨σ, hσq, hmax⟩ := D.exists_maximal_depth_representative H hq
  refine ⟨σ, hσq, ?_⟩
  intro τ
  apply D.depth_mul_eq_min_of_maximal_representative H
  intro γ hγ
  exact hmax γ (hγ.trans hσq)

/-- Existence form of the fibre-sum identity for a nontrivial quotient
element. -/
theorem exists_representative_sum_depth_eq_sum_min [Finite G]
    {M : Type*} [AddCommMonoid M] (f : WithTop ℕ → M)
    {q : G ⧸ H} (hq : q ≠ 1) :
    ∃ σ : G, QuotientGroup.mk' H σ = q ∧
      (∑ γ : QuotientFiber H q, f (D.depth (γ : G))) =
        ∑ τ : H, f (min (D.depth (τ : G)) (D.depth σ)) := by
  obtain ⟨σ, hσq, hmax⟩ := D.exists_maximal_depth_representative H hq
  refine ⟨σ, hσq, ?_⟩
  rw [← hσq]
  apply D.sum_depth_quotientFiber_eq_sum_min_of_maximal_representative H f
  intro γ hγ
  exact hmax γ (hγ.trans hσq)

end NonarchimedeanDepth
end HerbrandGroupTheory
end RamificationTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.Ramification.Herbrand.Average
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The fibre average in Herbrand's theorem

This file formalizes the remaining finite-group calculation in
the Herbrand quotient theorem.  For a normal subgroup `H`, the depth on `G`
defines the lower filtration

`H_s = {τ : H | s + 1 ≤ depth τ}`.

For a nonidentity class in `G ⧸ H`, all depths in its fibre are finite, so
their normalized average is a definition rather than an assumed quotient
depth.  The main theorem identifies this average, at a representative of
maximal depth, with the Herbrand function of the above filtration.  The
valued-field equality between this average and the actual quotient depth is
the separate input of the quotient-depth identity.
-/

noncomputable section

universe u

namespace RamificationTheory.DiscreteValuationField
namespace HerbrandGroupTheory
namespace NonarchimedeanDepth

variable {G : Type u} [Group G]

variable (D : NonarchimedeanDepth G)

/-- States the theorem `depth_inv`. -/
theorem depth_inv (σ : G) : D.depth σ⁻¹ = D.depth σ := by
  by_contra h
  have hmin := D.depth_mul_eq_min_of_ne h
  have htop : min (D.depth σ⁻¹) (D.depth σ) = ⊤ := by
    rw [← hmin]
    simp [D.depth_one]
  have hσinv : D.depth σ⁻¹ = ⊤ := (min_eq_top.mp htop).1
  have hσ : D.depth σ = ⊤ := (min_eq_top.mp htop).2
  exact h (hσinv.trans hσ.symm)

variable (H : Subgroup G) [H.Normal]

noncomputable local instance averageSubgroupFintype [Finite G] : Fintype H :=
  Fintype.ofFinite H

noncomputable local instance averageQuotientFiberFintype [Finite G] (q : G ⧸ H) :
    Fintype (QuotientFiber H q) :=
  Fintype.ofFinite (QuotientFiber H q)

/-- The `n`th lower group of `H` cut out by the ambient depth:
`H_n = {τ | n + 1 ≤ depth τ}`. -/
def depthLowerSubgroup (n : ℕ) : Subgroup H where
  carrier := {τ | WithTop.some (n + 1) ≤ D.depth (τ : G)}
  one_mem' := by simp [D.depth_one]
  mul_mem' := by
    intro σ τ hσ hτ
    exact le_trans (le_min hσ hτ) (D.depth_mul_ge_min (σ : G) (τ : G))
  inv_mem' := by
    intro σ hσ
    simpa [D.depth_inv] using hσ

omit [H.Normal] in
/-- States the theorem `mem_depthLowerSubgroup_iff`. -/
@[simp] theorem mem_depthLowerSubgroup_iff (n : ℕ) (τ : H) :
    τ ∈ D.depthLowerSubgroup H n ↔
      WithTop.some (n + 1) ≤ D.depth (τ : G) :=
  Iff.rfl

/-- The exact lower filtration on `H` induced by `D`.  Conjugation
invariance of the depth supplies normality of every level. -/
def depthLowerFiltration : AntitoneNormalSubgroupFiltration H where
  lower := D.depthLowerSubgroup H
  lower_normal := by
    intro n
    constructor
    intro τ hτ σ
    change WithTop.some (n + 1) ≤ D.depth (((σ * τ * σ⁻¹ : H) : G))
    rw [show (((σ * τ * σ⁻¹ : H) : G)) =
        (σ : G) * (τ : G) * (σ : G)⁻¹ by rfl, D.depth_conj]
    exact hτ
  antitone := fun {m n} hmn τ hτ => by
    change WithTop.some (m + 1) ≤ D.depth (τ : G)
    have hmn' : m + 1 ≤ n + 1 := Nat.add_le_add_right hmn 1
    exact le_trans (WithTop.coe_le_coe.2 hmn') hτ

omit [H.Normal] in
/-- States the theorem `depthLowerFiltration_lower`. -/
@[simp] theorem depthLowerFiltration_lower (n : ℕ) :
    (D.depthLowerFiltration H).lower n = D.depthLowerSubgroup H n :=
  rfl

/-- The ramification index in the purely group-theoretic calculation,
namely `|H_0|`. -/
def depthRamificationIndex [Finite G] : ℕ :=
  Nat.card ((D.depthLowerFiltration H).lower 0)

/-- The actual normalized average of the finite depths in a nontrivial
quotient fibre.  No quotient-depth datum is included in this definition. -/
def quotientFiberAverage [Fintype G] {q : G ⧸ H} (hq : q ≠ 1) : ℝ :=
  (∑ γ : QuotientFiber H q, (D.quotientFiberDepth H hq γ : ℝ)) /
    D.depthRamificationIndex H

omit [H.Normal] in
/-- States the theorem `truncatedLowerDepth_add_one`. -/
theorem truncatedLowerDepth_add_one (n : ℕ)
    (τ : (D.depthLowerFiltration H).lower 0) :
    (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth (D.depthLowerFiltration H)) n τ + 1 =
      WithTop.untopD (α := ℕ) 0
        (min (D.depth ((τ : H) : G)) (WithTop.some (n + 1))) := by
  classical
  by_cases htop : D.depth ((τ : H) : G) = ⊤
  · have hfilter :
        (Finset.range n).filter (fun i =>
            (τ : H) ∈ (D.depthLowerFiltration H).lower (i + 1)) =
          Finset.range n := by
      ext i
      simp [depthLowerFiltration, depthLowerSubgroup, htop]
    rw [RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth, hfilter]
    simp only [Finset.card_range, htop, min_eq_right le_top,
      WithTop.untopD_coe]
  · let k := (D.depth ((τ : H) : G)).untop htop
    have hdepth : WithTop.some k = D.depth ((τ : H) : G) :=
      WithTop.coe_untop _ _
    have hk : 1 ≤ k := by
      have hprop := τ.property
      change WithTop.some 1 ≤ D.depth ((τ : H) : G) at hprop
      rw [← hdepth] at hprop
      exact WithTop.coe_le_coe.mp hprop
    have hfilter :
        (Finset.range n).filter (fun i =>
            (τ : H) ∈ (D.depthLowerFiltration H).lower (i + 1)) =
          Finset.range (min n (k - 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range,
        mem_depthLowerSubgroup_iff, depthLowerFiltration_lower]
      rw [← hdepth]
      constructor
      · rintro ⟨hin, hle⟩
        have hle' : i + 1 + 1 ≤ k := WithTop.coe_le_coe.mp hle
        simp only [lt_min_iff]
        omega
      · intro hi
        simp only [lt_min_iff] at hi
        refine ⟨hi.1, WithTop.coe_le_coe.2 ?_⟩
        omega
    rw [RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth, hfilter, ← hdepth]
    rw [← WithTop.coe_min]
    simp only [Finset.card_range, WithTop.untopD_coe]
    omega

omit [H.Normal] in
/-- States the theorem `depth_eq_zero_of_not_mem_lower_zero`. -/
theorem depth_eq_zero_of_not_mem_lower_zero (τ : H)
    (hτ : τ ∉ (D.depthLowerFiltration H).lower 0) :
    D.depth (τ : G) = (0 : ℕ) := by
  have hnot : ¬ (1 : ℕ) ≤ D.depth (τ : G) := hτ
  by_cases htop : D.depth (τ : G) = ⊤
  · rw [htop] at hnot
    simp at hnot
  · let k := (D.depth (τ : G)).untop htop
    have hdepth : WithTop.some k = D.depth (τ : G) :=
      WithTop.coe_untop _ _
    rw [← hdepth] at hnot ⊢
    have hk : ¬ 1 ≤ k := by
      intro hk
      exact hnot (WithTop.coe_le_coe.2 hk)
    have : k = 0 := by omega
    simp [this]

omit [H.Normal] in
/-- The truncation sum over all of `H` is the inertia-cardinality constant
plus the Herbrand depth sum over `H_0`. -/
theorem sum_min_depth_eq_card_add_truncated (n : ℕ) [Fintype G] :
    (∑ τ : H,
        (WithTop.untopD (α := ℕ) 0
          (min (D.depth (τ : G)) (WithTop.some (n + 1))) : ℝ)) =
      D.depthRamificationIndex H +
        ∑ τ : (D.depthLowerFiltration H).lower 0,
          ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth (D.depthLowerFiltration H)) n τ : ℝ) := by
  classical
  let F := D.depthLowerFiltration H
  let p : H → Prop := fun τ => τ ∈ F.lower 0
  let f : H → ℝ := fun τ =>
    (WithTop.untopD (α := ℕ) 0
      (min (D.depth (τ : G)) (WithTop.some (n + 1))) : ℝ)
  have hout : ∀ τ ∈ (Finset.univ : Finset H), τ ∉ Finset.univ.filter p → f τ = 0 := by
    intro τ _ hτ
    have hnot : τ ∉ F.lower 0 := by simpa [p] using hτ
    have hzero : D.depth (τ : G) = (0 : ℕ) := by
      simpa [F] using D.depth_eq_zero_of_not_mem_lower_zero H τ hnot
    simp [f, hzero]
  calc
    (∑ τ : H,
        (WithTop.untopD (α := ℕ) 0
          (min (D.depth (τ : G)) (WithTop.some (n + 1))) : ℝ)) =
        ∑ τ : H, f τ := rfl
    _ = ∑ τ ∈ Finset.univ.filter p, f τ :=
      (Finset.sum_subset (Finset.filter_subset _ _) hout).symm
    _ = ∑ τ : F.lower 0, f (τ : H) := by
      apply Finset.sum_subtype
      intro τ
      simp [p]
    _ = ∑ τ : F.lower 0,
        ((1 : ℝ) + ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth F) n τ : ℝ)) := by
      apply Finset.sum_congr rfl
      intro τ _
      dsimp [f, F]
      exact_mod_cast (by
        simpa [add_comm] using (D.truncatedLowerDepth_add_one H n τ).symm)
    _ = D.depthRamificationIndex H +
        ∑ τ : F.lower 0, ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth F) n τ : ℝ) := by
      rw [Finset.sum_add_distrib]
      congr 1
      calc
        (∑ _τ : F.lower 0, (1 : ℝ)) =
            (Fintype.card (F.lower 0) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        _ = (D.depthRamificationIndex H : ℝ) :=
          congrArg (fun k : ℕ => (k : ℝ))
            (Fintype.card_eq_nat_card (α := F.lower 0))

/-- The natural-argument calculation at the heart of Herbrand's theorem.
For a maximal representative of depth `n + 1`, the normalized fibre
average minus one is the Herbrand function of `H` at `n`.

The proof uses the maximal-representative fibre-sum identity and exactly the
integral Herbrand sum formula. -/
theorem quotientFiberAverage_sub_one_eq_herbrandValueNat_of_depth_eq_succ
    [Fintype G] {q : G ⧸ H} (hq : q ≠ 1) {σ : G}
    (hσq : QuotientGroup.mk' H σ = q)
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = q →
      D.depth γ ≤ D.depth σ)
    (n : ℕ) (hdepth : D.depth σ = WithTop.some (n + 1)) :
    D.quotientFiberAverage H hq - 1 =
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandValueNat (D.depthLowerFiltration H)) n := by
  classical
  let F := D.depthLowerFiltration H
  let f : WithTop ℕ → ℝ := fun d =>
    (WithTop.untopD (α := ℕ) 0 d : ℝ)
  have hsum0 := D.sum_depth_quotientFiber_eq_sum_min_of_maximal_representative
    H f (σ := σ) (by
      intro γ hγ
      exact hmax γ (hγ.trans hσq))
  rw [hσq] at hsum0
  have hsumLeft :
      (∑ γ : QuotientFiber H q, f (D.depth (γ : G))) =
        ∑ γ : QuotientFiber H q,
          (D.quotientFiberDepth H hq γ : ℝ) := by
    apply Finset.sum_congr rfl
    intro γ _
    dsimp [f]
    rw [← D.coe_quotientFiberDepth H hq γ]
    exact_mod_cast WithTop.untopD_coe 0 (D.quotientFiberDepth H hq γ)
  have hsum :
      (∑ γ : QuotientFiber H q,
          (D.quotientFiberDepth H hq γ : ℝ)) =
        ∑ τ : H,
          (WithTop.untopD (α := ℕ) 0
            (min (D.depth (τ : G)) (WithTop.some (n + 1))) : ℝ) := by
    rw [← hsumLeft, hsum0]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [f, hdepth]
  have hdecomp := D.sum_min_depth_eq_card_add_truncated H n
  rw [← hsum] at hdecomp
  rw [quotientFiberAverage, hdecomp]
  rw [show (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandValueNat (D.depthLowerFiltration H)) n =
      (∑ τ : (D.depthLowerFiltration H).lower 0,
          ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth (D.depthLowerFiltration H)) n τ : ℝ)) /
        D.depthRamificationIndex H by
    simpa [depthRamificationIndex] using
      RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandValueNat_eq_depth_sum (D.depthLowerFiltration H) n]
  have he : (D.depthRamificationIndex H : ℝ) ≠ 0 := by
    exact_mod_cast
      (show 0 < Nat.card ((D.depthLowerFiltration H).lower 0) from
        Finite.card_pos).ne'
  field_simp
  ring

/-- The missing `m = 0` endpoint of the fibre calculation.  If a maximal
representative has depth zero, every element of its fibre has depth zero,
so the actual normalized average is zero. -/
theorem quotientFiberAverage_eq_zero_of_maximal_depth_zero
    [Fintype G] {q : G ⧸ H} (hq : q ≠ 1) {σ : G}
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = q →
      D.depth γ ≤ D.depth σ)
    (hdepth : D.depth σ = WithTop.some 0) :
    D.quotientFiberAverage H hq = 0 := by
  classical
  have hzero : ∀ γ : QuotientFiber H q,
      D.quotientFiberDepth H hq γ = 0 := by
    intro γ
    have hle : D.depth (γ : G) ≤ WithTop.some 0 := by
      rw [← hdepth]
      exact hmax γ γ.property
    have hdepthγ : D.depth (γ : G) = WithTop.some 0 :=
      le_antisymm hle (bot_le : WithTop.some 0 ≤ D.depth (γ : G))
    apply WithTop.coe_injective
    calc
      WithTop.some (D.quotientFiberDepth H hq γ) = D.depth (γ : G) :=
        D.coe_quotientFiberDepth H hq γ
      _ = WithTop.some 0 := hdepthγ
  simp [quotientFiberAverage, hzero]

/-- The fibre-average identity in the exact form used in the Herbrand quotient theorem.
The finite natural depth of the chosen maximal representative is used in the
real argument `m - 1`, including the endpoint `m = 0`. -/
theorem quotientFiberAverage_sub_one_eq_herbrandFunction_of_maximal
    [Fintype G] {q : G ⧸ H} (hq : q ≠ 1) {σ : G}
    (hσq : QuotientGroup.mk' H σ = q)
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = q →
      D.depth γ ≤ D.depth σ) :
    D.quotientFiberAverage H hq - 1 =
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (D.depthLowerFiltration H))
        ((D.quotientFiberDepth H hq ⟨σ, hσq⟩ : ℝ) - 1) := by
  by_cases hm : D.quotientFiberDepth H hq ⟨σ, hσq⟩ = 0
  · have hdepth : D.depth σ = WithTop.some 0 := by
      calc
        D.depth σ = WithTop.some (D.quotientFiberDepth H hq ⟨σ, hσq⟩) :=
          (D.coe_quotientFiberDepth H hq ⟨σ, hσq⟩).symm
        _ = WithTop.some 0 := congrArg WithTop.some hm
    have havg := D.quotientFiberAverage_eq_zero_of_maximal_depth_zero
      H hq hmax hdepth
    rw [havg, hm]
    norm_num
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hdepth : D.depth σ = WithTop.some (n + 1) := by
      calc
        D.depth σ = WithTop.some (D.quotientFiberDepth H hq ⟨σ, hσq⟩) :=
          (D.coe_quotientFiberDepth H hq ⟨σ, hσq⟩).symm
        _ = WithTop.some n.succ := congrArg WithTop.some hn
        _ = WithTop.some (n + 1) := by rw [Nat.succ_eq_add_one]
    have hnat :=
      D.quotientFiberAverage_sub_one_eq_herbrandValueNat_of_depth_eq_succ
        H hq hσq hmax n hdepth
    rw [hn]
    norm_num
    exact hnat

/-- Natural-threshold form of the last equivalence in the proof of
Herbrand's theorem.  The normalized average is at least `η_H(s) + 1`
exactly when its quotient fibre contains an element of depth at least
`s + 1`. -/
theorem quotientFiberAverage_ge_herbrandFunction_add_one_iff_exists
    [Fintype G] {q : G ⧸ H} (hq : q ≠ 1) {σ : G}
    (hσq : QuotientGroup.mk' H σ = q)
    (hmax : ∀ γ : G, QuotientGroup.mk' H γ = q →
      D.depth γ ≤ D.depth σ)
    (s : ℕ) :
    D.quotientFiberAverage H hq ≥
        (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (D.depthLowerFiltration H)) s + 1 ↔
      ∃ γ : QuotientFiber H q,
        WithTop.some (s + 1) ≤ D.depth (γ : G) := by
  let F := D.depthLowerFiltration H
  let m := D.quotientFiberDepth H hq ⟨σ, hσq⟩
  have hdepth : D.depth σ = WithTop.some m :=
    (D.coe_quotientFiberDepth H hq ⟨σ, hσq⟩).symm
  have havg := D.quotientFiberAverage_sub_one_eq_herbrandFunction_of_maximal
    H hq hσq hmax
  have hfiber :
      (∃ γ : QuotientFiber H q,
          WithTop.some (s + 1) ≤ D.depth (γ : G)) ↔
        WithTop.some (s + 1) ≤ D.depth σ := by
    constructor
    · rintro ⟨γ, hγ⟩
      exact hγ.trans (hmax γ γ.property)
    · intro hσ
      exact ⟨⟨σ, hσq⟩, hσ⟩
  have hrealNat :
      (s : ℝ) ≤ (m : ℝ) - 1 ↔ s + 1 ≤ m := by
    constructor
    · intro h
      have h' : (s + 1 : ℕ) ≤ (m : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h'
    · intro h
      have h' : (s + 1 : ℝ) ≤ m := by exact_mod_cast h
      linarith
  have hwithTopNat :
      WithTop.some (s + 1) ≤ D.depth σ ↔ s + 1 ≤ m := by
    rw [hdepth]
    exact WithTop.coe_le_coe
  rw [hfiber, hwithTopNat, ← hrealNat]
  change D.quotientFiberAverage H hq ≥ (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction F) s + 1 ↔ _
  rw [show D.quotientFiberAverage H hq ≥ (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction F) s + 1 ↔
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction F) s ≤ D.quotientFiberAverage H hq - 1 by
    constructor <;> intro h <;> linarith]
  rw [havg]
  exact (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_strictMono F).le_iff_le

/-- Every nontrivial quotient fibre admits a maximal representative for
which the Herbrand fibre-average identity holds. -/
theorem exists_maximal_representative_quotientFiberAverage [Fintype G]
    {q : G ⧸ H} (hq : q ≠ 1) :
    ∃ σ : G, ∃ hσq : QuotientGroup.mk' H σ = q,
      (∀ γ : G, QuotientGroup.mk' H γ = q →
        D.depth γ ≤ D.depth σ) ∧
      D.quotientFiberAverage H hq - 1 =
        (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (D.depthLowerFiltration H))
          ((D.quotientFiberDepth H hq ⟨σ, hσq⟩ : ℝ) - 1) := by
  obtain ⟨σ, hσq, hmax⟩ := D.exists_maximal_depth_representative H hq
  refine ⟨σ, hσq, hmax, ?_⟩
  exact D.quotientFiberAverage_sub_one_eq_herbrandFunction_of_maximal
    H hq hσq hmax

end NonarchimedeanDepth
end HerbrandGroupTheory
end RamificationTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.Ramification.Herbrand.Quotient
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Pure group theory for Herbrand towers

This file contains the completion-free finite-group bookkeeping used in
the Herbrand quotient theorem and the quotient and tower filtration theorems.  It packages
the filtrations induced on a subgroup and on its quotient image, proves the
exact cardinality factorization at every level, and records compatibility of
Herbrand functions with transport along group equivalences.

The valued-field inputs of the quotient-depth and upper-numbering identities do not occur here.
Valued-field endpoints combine these structural lemmas with ramification-number
averaging; the inverse-function and upper-numbering statements are proved directly
in the Hilbert-ramification Herbrand theorem module.
-/

noncomputable section

universe u v

namespace RamificationTheory.DiscreteValuationField
namespace AntitoneNormalSubgroupFiltration

variable {G : Type u} [Group G]

/-- The filtration induced on a subgroup by intersection with every ambient
lower group. -/
def subgroupFiltration (F : AntitoneNormalSubgroupFiltration G) (H : Subgroup G) :
    AntitoneNormalSubgroupFiltration H where
  lower n := (F.lower n).comap H.subtype
  lower_normal n := (F.lower_normal n).comap H.subtype
  antitone := by
    intro m n hmn
    exact Subgroup.comap_mono (F.antitone hmn)

/-- States the theorem `subgroupFiltration_lower`. -/
@[simp] theorem subgroupFiltration_lower
    (F : AntitoneNormalSubgroupFiltration G) (H : Subgroup G) (n : ℕ) :
    (subgroupFiltration F H).lower n = (F.lower n).comap H.subtype :=
  rfl

/-- States the theorem `mem_subgroupFiltration_lower_iff`. -/
@[simp] theorem mem_subgroupFiltration_lower_iff
    (F : AntitoneNormalSubgroupFiltration G) (H : Subgroup G)
    (n : ℕ) (h : H) :
    h ∈ (subgroupFiltration F H).lower n ↔ (h : G) ∈ F.lower n :=
  Iff.rfl

/-- The pointwise image filtration on a quotient by a normal subgroup.  This
is not asserted to be the actual lower filtration of a valued quotient; that
identification is precisely the content supplied by Herbrand's theorem. -/
def quotientImageFiltration (F : AntitoneNormalSubgroupFiltration G)
    (H : Subgroup G) [H.Normal] :
    AntitoneNormalSubgroupFiltration (G ⧸ H) where
  lower n := (F.lower n).map (QuotientGroup.mk' H)
  lower_normal n := (F.lower_normal n).map
    (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  antitone := by
    intro m n hmn
    exact Subgroup.map_mono (F.antitone hmn)

/-- States the theorem `quotientImageFiltration_lower`. -/
@[simp] theorem quotientImageFiltration_lower
    (F : AntitoneNormalSubgroupFiltration G) (H : Subgroup G) [H.Normal]
    (n : ℕ) :
    (quotientImageFiltration F H).lower n =
      (F.lower n).map (QuotientGroup.mk' H) :=
  rfl

/-- At each level, the subgroup filtration is the kernel of the quotient map
restricted to the corresponding ambient lower group. -/
def lowerToQuotientImageHom (F : AntitoneNormalSubgroupFiltration G)
    (H : Subgroup G) [H.Normal] (n : ℕ) :
    F.lower n →* (quotientImageFiltration F H).lower n where
  toFun sigma :=
    ⟨QuotientGroup.mk' H (sigma : G), ⟨sigma, sigma.property, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' sigma tau := by
    apply Subtype.ext
    change QuotientGroup.mk' H (((sigma * tau : F.lower n) : G)) =
      QuotientGroup.mk' H (sigma : G) * QuotientGroup.mk' H (tau : G)
    rw [show (((sigma * tau : F.lower n) : G)) =
      (sigma : G) * (tau : G) by rfl, map_mul]

/-- States the theorem `lowerToQuotientImageHom_surjective`. -/
theorem lowerToQuotientImageHom_surjective
    (F : AntitoneNormalSubgroupFiltration G)
    (H : Subgroup G) [H.Normal] (n : ℕ) :
    Function.Surjective (lowerToQuotientImageHom F H n) := by
  rintro ⟨q, hq⟩
  rcases hq with ⟨sigma, hsigma, hsigmaq⟩
  refine ⟨⟨sigma, hsigma⟩, ?_⟩
  apply Subtype.ext
  exact hsigmaq

/-- The kernel of the restricted quotient map is canonically the intersection
filtration on `H`. -/
def lowerToQuotientImageKerEquiv (F : AntitoneNormalSubgroupFiltration G)
    (H : Subgroup G) [H.Normal] (n : ℕ) :
    (lowerToQuotientImageHom F H n).ker ≃
      (subgroupFiltration F H).lower n where
  toFun sigma := by
    let sigmaLower : F.lower n := sigma
    have hmk : QuotientGroup.mk' H ((sigma : F.lower n) : G) = 1 := by
      exact congrArg Subtype.val sigma.property
    have hsigmaH : ((sigma : F.lower n) : G) ∈ H :=
      (QuotientGroup.eq_one_iff (N := H)
        (x := ((sigma : F.lower n) : G))).1 hmk
    exact ⟨⟨((sigma : F.lower n) : G), hsigmaH⟩, sigmaLower.property⟩
  invFun h := by
    refine ⟨⟨((h : H) : G), h.property⟩, ?_⟩
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff (N := H) (x := ((h : H) : G))).2 h.val.property
  left_inv sigma := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Exact level-cardinality factorization
`|F_n| = |F_n ∩ H| * |image(F_n)|`. -/
theorem card_subgroupFiltration_mul_card_quotientImageFiltration
    [Finite G] (F : AntitoneNormalSubgroupFiltration G)
    (H : Subgroup G) [H.Normal] (n : ℕ) :
    Nat.card ((subgroupFiltration F H).lower n) *
        Nat.card ((quotientImageFiltration F H).lower n) =
      Nat.card (F.lower n) := by
  let f := lowerToQuotientImageHom F H n
  have hker : Nat.card f.ker =
      Nat.card ((subgroupFiltration F H).lower n) :=
    Nat.card_congr (lowerToQuotientImageKerEquiv F H n)
  have hrange : Nat.card f.range =
      Nat.card ((quotientImageFiltration F H).lower n) := by
    rw [MonoidHom.range_eq_top.mpr
      (lowerToQuotientImageHom_surjective F H n)]
    exact Subgroup.card_top
  rw [← hker, ← hrange, ← Subgroup.index_ker]
  exact Subgroup.card_mul_index f.ker

variable {G' : Type v} [Group G']

/-- Transport a lower ramification filtration across a group equivalence. -/
def transportEquiv (F : AntitoneNormalSubgroupFiltration G) (e : G ≃* G') :
    AntitoneNormalSubgroupFiltration G' where
  lower n := (F.lower n).comap e.symm.toMonoidHom
  lower_normal n := (F.lower_normal n).comap e.symm.toMonoidHom
  antitone := by
    intro m n hmn
    exact Subgroup.comap_mono (F.antitone hmn)

/-- States the theorem `transportEquiv_lower`. -/
@[simp] theorem transportEquiv_lower
    (F : AntitoneNormalSubgroupFiltration G) (e : G ≃* G') (n : ℕ) :
    (transportEquiv F e).lower n =
      (F.lower n).comap e.symm.toMonoidHom :=
  rfl

/-- States the theorem `mem_transportEquiv_lower_iff`. -/
@[simp] theorem mem_transportEquiv_lower_iff
    (F : AntitoneNormalSubgroupFiltration G) (e : G ≃* G')
    (n : ℕ) (sigma : G') :
    sigma ∈ (transportEquiv F e).lower n ↔ e.symm sigma ∈ F.lower n :=
  Iff.rfl

/-- Every integral level is carried to the corresponding transported level. -/
def lowerEquivTransportEquiv
    (F : AntitoneNormalSubgroupFiltration G) (e : G ≃* G') (n : ℕ) :
    F.lower n ≃ (transportEquiv F e).lower n where
  toFun sigma := ⟨e (sigma : G), by simp⟩
  invFun tau := ⟨e.symm (tau : G'), tau.property⟩
  left_inv sigma := by
    apply Subtype.ext
    simp
  right_inv tau := by
    apply Subtype.ext
    simp

/-- States the theorem `card_lower_transportEquiv`. -/
theorem card_lower_transportEquiv
    [Finite G] [Finite G']
    (F : AntitoneNormalSubgroupFiltration G) (e : G ≃* G') (n : ℕ) :
    Nat.card ((transportEquiv F e).lower n) = Nat.card (F.lower n) := by
  exact Nat.card_congr (lowerEquivTransportEquiv F e n).symm

/-- The Herbrand function is invariant under transport across a group
equivalence. -/
theorem herbrandFunction_transportEquiv
    [Finite G] [Finite G']
    (F : AntitoneNormalSubgroupFiltration G) (e : G ≃* G') (s : ℝ) :
    (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (transportEquiv F e)) s = (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction F) s := by
  apply RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_eq_of_card_lower_eq (transportEquiv F e) F
  intro n
  exact card_lower_transportEquiv F e n

/-- The inverse Herbrand function is invariant under transport across a
group equivalence. -/
theorem inverseHerbrandFunction_transportEquiv
    [Finite G] [Finite G']
    (F : AntitoneNormalSubgroupFiltration G) (e : G ≃* G') (t : ℝ) :
    (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction (transportEquiv F e)) t = (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction F) t := by
  apply (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_strictMono (transportEquiv F e)).injective
  rw [RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_inverseHerbrandFunction (transportEquiv F e)]
  rw [(RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_transportEquiv F)]
  rw [(RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_inverseHerbrandFunction F)]

/-- The quotient-image filtration, transported to any isomorphic model of
the quotient group. -/
def quotientImageTransport
    (F : AntitoneNormalSubgroupFiltration G) (H : Subgroup G) [H.Normal]
    (e : (G ⧸ H) ≃* G') : AntitoneNormalSubgroupFiltration G' :=
  transportEquiv (quotientImageFiltration F H) e

/-- States the theorem `quotientImageTransport_lower`. -/
@[simp] theorem quotientImageTransport_lower
    (F : AntitoneNormalSubgroupFiltration G) (H : Subgroup G) [H.Normal]
    (e : (G ⧸ H) ≃* G') (n : ℕ) :
    (quotientImageTransport F H e).lower n =
      ((F.lower n).map (QuotientGroup.mk' H)).comap e.symm.toMonoidHom :=
  rfl

/-- Mapping a subgroup across a group equivalence is inverse to pulling it
back.  This orientation is the one used by the fixed-field quotient map. -/
theorem subgroup_map_equiv_eq_iff_eq_comap
    (e : G ≃* G') (A : Subgroup G) (B : Subgroup G') :
    A.map e.toMonoidHom = B ↔
      A = B.comap e.toMonoidHom := by
  constructor
  · intro h
    rw [← h]
    exact (Subgroup.comap_map_eq_self_of_injective
      (f := e.toMonoidHom) e.injective A).symm
  · intro h
    rw [h]
    exact Subgroup.map_comap_eq_self_of_surjective
      (f := e.toMonoidHom) e.surjective B

/-- States the theorem `transportEquiv_lower_eq_map`. -/
theorem transportEquiv_lower_eq_map
    (F : AntitoneNormalSubgroupFiltration G) (e : G ≃* G') (n : ℕ) :
    (transportEquiv F e).lower n = (F.lower n).map e.toMonoidHom := by
  ext sigma
  constructor
  · intro hsigma
    exact ⟨e.symm sigma, hsigma, e.apply_symm_apply sigma⟩
  · rintro ⟨tau, htau, rfl⟩
    simpa using htau


/-- States the theorem `transportEquiv_lower_eq_iff`. -/
theorem transportEquiv_lower_eq_iff
    (F : AntitoneNormalSubgroupFiltration G) (e : G ≃* G')
    (n : ℕ) (B : Subgroup G') :
    (transportEquiv F e).lower n = B ↔
      F.lower n = B.comap e.toMonoidHom := by
  rw [transportEquiv_lower_eq_map F e n]
  exact subgroup_map_equiv_eq_iff_eq_comap e (F.lower n) B

/-- Equality with a transported quotient-image level is exactly the usual
map/comap formulation of a lower-quotient theorem. -/
theorem quotientImageTransport_lower_eq_iff
    (F : AntitoneNormalSubgroupFiltration G) (H : Subgroup G) [H.Normal]
    (e : (G ⧸ H) ≃* G') (n : ℕ) (B : Subgroup G') :
    (quotientImageTransport F H e).lower n = B ↔
      (F.lower n).map (QuotientGroup.mk' H) =
        B.comap e.toMonoidHom := by
  exact transportEquiv_lower_eq_iff (quotientImageFiltration F H) e n B


/-- Exact level-cardinality factorization after replacing the abstract
quotient by any isomorphic group model. -/
theorem card_subgroupFiltration_mul_card_quotientImageTransport
    [Finite G] [Finite G'] (F : AntitoneNormalSubgroupFiltration G)
    (H : Subgroup G) [H.Normal] (e : (G ⧸ H) ≃* G') (n : ℕ) :
    Nat.card ((subgroupFiltration F H).lower n) *
        Nat.card ((quotientImageTransport F H e).lower n) =
      Nat.card (F.lower n) := by
  change Nat.card ((subgroupFiltration F H).lower n) *
      Nat.card ((transportEquiv (quotientImageFiltration F H) e).lower n) = _
  rw [card_lower_transportEquiv (quotientImageFiltration F H) e n]
  exact card_subgroupFiltration_mul_card_quotientImageFiltration F H n

/-- States the theorem `quotientImageTransport_herbrandFunction`. -/
theorem quotientImageTransport_herbrandFunction
    [Finite G] [Finite G']
    (F : AntitoneNormalSubgroupFiltration G) (H : Subgroup G) [H.Normal]
    (e : (G ⧸ H) ≃* G') (s : ℝ) :
    (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (quotientImageTransport F H e)) s =
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (quotientImageFiltration F H)) s :=
  by
    exact herbrandFunction_transportEquiv (quotientImageFiltration F H) e s

/-- States the theorem `quotientImageTransport_inverseHerbrandFunction`. -/
theorem quotientImageTransport_inverseHerbrandFunction
    [Finite G] [Finite G']
    (F : AntitoneNormalSubgroupFiltration G) (H : Subgroup G) [H.Normal]
    (e : (G ⧸ H) ≃* G') (t : ℝ) :
    (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction (quotientImageTransport F H e)) t =
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction (quotientImageFiltration F H)) t :=
  by
    exact inverseHerbrandFunction_transportEquiv (quotientImageFiltration F H) e t

end AntitoneNormalSubgroupFiltration
end RamificationTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.Ramification.Herbrand.FixedField
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Fixed-field group models for Herbrand towers
-/

noncomputable section

universe u w

namespace RamificationTheory.HilbertRamification
namespace Higher

open RamificationTheory.DiscreteValuationField
open RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L]

/-- The ambient subgroup filtration transported to the actual Galois group
of `L / L^H`. -/
def fixedFieldSubextensionFiltration
    (F : AntitoneNormalSubgroupFiltration Gal(L/K))
    (H : Subgroup Gal(L/K)) :
    AntitoneNormalSubgroupFiltration Gal(L/IntermediateField.fixedField H) :=
  RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.transportEquiv (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.subgroupFiltration F H)
    (IntermediateField.subgroupEquivAlgEquiv H)

omit [IsGalois K L] in
/-- States the theorem `fixedFieldSubextensionFiltration_lower`. -/
@[simp] theorem fixedFieldSubextensionFiltration_lower
    (F : AntitoneNormalSubgroupFiltration Gal(L/K))
    (H : Subgroup Gal(L/K)) (n : ℕ) :
    (fixedFieldSubextensionFiltration F H).lower n =
      ((F.lower n).comap H.subtype).comap
        (IntermediateField.subgroupEquivAlgEquiv H).symm.toMonoidHom :=
  rfl

/-- The quotient-image filtration transported to the actual Galois group
of `L^H / K`. -/
def fixedFieldQuotientImageFiltration
    (F : AntitoneNormalSubgroupFiltration Gal(L/K))
    (H : Subgroup Gal(L/K)) [H.Normal] :
    AntitoneNormalSubgroupFiltration Gal(IntermediateField.fixedField H/K) :=
  (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.quotientImageTransport F H) (IsGalois.normalAutEquivQuotient H)

/-- States the theorem `fixedFieldQuotientImageFiltration_lower`. -/
@[simp] theorem fixedFieldQuotientImageFiltration_lower
    (F : AntitoneNormalSubgroupFiltration Gal(L/K))
    (H : Subgroup Gal(L/K)) [H.Normal] (n : ℕ) :
    (fixedFieldQuotientImageFiltration F H).lower n =
      ((F.lower n).map (QuotientGroup.mk' H)).comap
        (IsGalois.normalAutEquivQuotient H).symm.toMonoidHom :=
  rfl

/-- Exact cardinality factorization in the two actual fixed-field Galois
group models. -/
theorem card_fixedFieldSubextension_mul_card_fixedFieldQuotientImage
    [Finite Gal(L/K)]
    (F : AntitoneNormalSubgroupFiltration Gal(L/K))
    (H : Subgroup Gal(L/K)) [H.Normal] (n : ℕ) :
    Nat.card ((fixedFieldSubextensionFiltration F H).lower n) *
        Nat.card ((fixedFieldQuotientImageFiltration F H).lower n) =
      Nat.card (F.lower n) := by
  change Nat.card ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.transportEquiv (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.subgroupFiltration F H)
      (IntermediateField.subgroupEquivAlgEquiv H)).lower n) *
    Nat.card (((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.quotientImageTransport F H)
      (IsGalois.normalAutEquivQuotient H)).lower n) = _
  rw [RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.card_lower_transportEquiv (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.subgroupFiltration F H)
    (IntermediateField.subgroupEquivAlgEquiv H) n]
  exact RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.card_subgroupFiltration_mul_card_quotientImageTransport F H
    (IsGalois.normalAutEquivQuotient H) n

omit [IsGalois K L] in
/-- States the theorem `fixedFieldSubextension_herbrandFunction`. -/
theorem fixedFieldSubextension_herbrandFunction
    [Fintype Gal(L/K)]
    (F : AntitoneNormalSubgroupFiltration Gal(L/K))
    (H : Subgroup Gal(L/K)) (s : ℝ) :
    (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (fixedFieldSubextensionFiltration F H)) s =
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.subgroupFiltration F H)) s := by
  let : Fintype H := Fintype.ofFinite H
  let : Fintype Gal(L/IntermediateField.fixedField H) :=
    Fintype.ofFinite Gal(L/IntermediateField.fixedField H)
  exact RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_transportEquiv (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.subgroupFiltration F H)
    (IntermediateField.subgroupEquivAlgEquiv H) s

omit [IsGalois K L] in
/-- States the theorem `fixedFieldSubextension_inverseHerbrandFunction`. -/
theorem fixedFieldSubextension_inverseHerbrandFunction
    [Fintype Gal(L/K)]
    (F : AntitoneNormalSubgroupFiltration Gal(L/K))
    (H : Subgroup Gal(L/K)) (t : ℝ) :
    (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction (fixedFieldSubextensionFiltration F H)) t =
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.subgroupFiltration F H)) t := by
  let : Fintype H := Fintype.ofFinite H
  let : Fintype Gal(L/IntermediateField.fixedField H) :=
    Fintype.ofFinite Gal(L/IntermediateField.fixedField H)
  exact RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction_transportEquiv (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.subgroupFiltration F H)
    (IntermediateField.subgroupEquivAlgEquiv H) t

/-- States the theorem `fixedFieldQuotientImage_herbrandFunction`. -/
theorem fixedFieldQuotientImage_herbrandFunction
    [Fintype Gal(L/K)]
    (F : AntitoneNormalSubgroupFiltration Gal(L/K))
    (H : Subgroup Gal(L/K)) [H.Normal] (s : ℝ) :
    (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (fixedFieldQuotientImageFiltration F H)) s =
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.quotientImageFiltration F H)) s := by
  let : Fintype Gal(IntermediateField.fixedField H/K) :=
    Fintype.ofFinite Gal(IntermediateField.fixedField H/K)
  exact RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.quotientImageTransport_herbrandFunction F H
    (IsGalois.normalAutEquivQuotient H) s

/-- States the theorem `fixedFieldQuotientImage_inverseHerbrandFunction`. -/
theorem fixedFieldQuotientImage_inverseHerbrandFunction
    [Fintype Gal(L/K)]
    (F : AntitoneNormalSubgroupFiltration Gal(L/K))
    (H : Subgroup Gal(L/K)) [H.Normal] (t : ℝ) :
    (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction (fixedFieldQuotientImageFiltration F H)) t =
      (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.quotientImageFiltration F H)) t := by
  let : Fintype Gal(IntermediateField.fixedField H/K) :=
    Fintype.ofFinite Gal(IntermediateField.fixedField H/K)
  exact RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.quotientImageTransport_inverseHerbrandFunction F H
    (IsGalois.normalAutEquivQuotient H) t

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.UniformizerGradedHom
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# First ramification-quotient homomorphism over general DVFs

This file constructs the graded uniformizer homomorphism under the standing
hypotheses of ramification-number theory.  Completeness is not assumed.  The
injectivity statement includes the necessary separability hypothesis on the
residue extension; the unconditional printed assertion is false for fiercely
ramified extensions.
-/

noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher

open ValuationTheory.DiscreteValuationField.ResidueField


variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [FiniteDimensional K L] [base.valuation.HasExtension target.valuation]
variable [IsGalois K L]

/-- The principal-unit filtration attached to a general DVF. -/
def dvfHigherPrincipalUnitGroup
    (target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L) (n : ℕ) :
    Subgroup target.valuationSubringˣ where
  carrier := {a | (a : target.valuationSubring) - 1 ∈ target.maximalIdeal ^ n}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have hre :
        ((a * b : target.valuationSubringˣ) : target.valuationSubring) - 1 =
          (a : target.valuationSubring) *
              ((b : target.valuationSubring) - 1) +
            ((a : target.valuationSubring) - 1) := by
      simp
      ring
    change
      ((a * b : target.valuationSubringˣ) : target.valuationSubring) - 1 ∈
        target.maximalIdeal ^ n
    rw [hre]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ hb) ha
  inv_mem' := by
    intro a ha
    have hre :
        ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) - 1 =
          -(((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) *
            ((a : target.valuationSubring) - 1)) := by
      calc
        ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) - 1 =
            ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) -
              ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) *
                (a : target.valuationSubring) := by simp
        _ = _ := by ring
    change
      ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) - 1 ∈
        target.maximalIdeal ^ n
    rw [hre]
    exact (target.maximalIdeal ^ n).neg_mem
      (Ideal.mul_mem_left _ _ ha)

/-- States the theorem `mem_dvfHigherPrincipalUnitGroup_iff`. -/
@[simp] theorem mem_dvfHigherPrincipalUnitGroup_iff
    (target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L)
    (n : ℕ) (a : target.valuationSubringˣ) :
    a ∈ dvfHigherPrincipalUnitGroup target n ↔
      (a : target.valuationSubring) - 1 ∈ target.maximalIdeal ^ n :=
  Iff.rfl

/-- States the theorem `dvfHigherPrincipalUnitGroup_antitone`. -/
theorem dvfHigherPrincipalUnitGroup_antitone
    (target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L) :
    Antitone (dvfHigherPrincipalUnitGroup target) := by
  intro m n hmn a ha
  exact Ideal.pow_le_pow_right hmn ha

/-- The literal target U_L^n/U_L^(n+1). -/
abbrev dvfPrincipalUnitGradedPiece
    (target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L) (n : ℕ) :=
  dvfHigherPrincipalUnitGroup target n ⧸
    (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
      (dvfHigherPrincipalUnitGroup target n)

/-- The literal source G_n/G_(n+1) formed from the real lower groups. -/
abbrev lowerRamificationGradedPiece
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (n : ℕ) :=
  lowerRamificationGroup
      (base := base) (target := target) huniq (n : ℝ) ⧸
    (lowerRamificationGroup
      (base := base) (target := target) huniq ((n + 1 : ℕ) : ℝ)).subgroupOf
      (lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ))

/-- The unique-extension action on target valuation-ring units. -/
abbrev dvfValuationSubringUnitAut
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) :
    target.valuationSubringˣ →* target.valuationSubringˣ :=
  Units.map
    (valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq sigma).toMonoidHom

omit [FiniteDimensional K L] [IsGalois K L] in
/-- States the theorem `dvfValuationSubringUnitAut_apply`. -/
@[simp] theorem dvfValuationSubringUnitAut_apply
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) (a : target.valuationSubringˣ) :
    ((dvfValuationSubringUnitAut
      (base := base) (target := target) huniq sigma a :
        target.valuationSubringˣ) : target.valuationSubring) =
      valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma
        (a : target.valuationSubring) :=
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Every Galois conjugate of a target uniformizer differs from it by a
valuation-ring unit. -/
theorem exists_dvfUniformizerQuotientUnit
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma : Gal(L/K)) :
    ∃ a : target.valuationSubringˣ,
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma pi =
        (a : target.valuationSubring) * pi := by
  let sigmaPi :=
    valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq sigma pi
  have hpiMem : pi ∈ target.maximalIdeal :=
    target.uniformizer_mem_maximalIdeal hpi
  have hpiDvd : pi ∣ sigmaPi := by
    have hsigmaMem : sigmaPi ∈ target.maximalIdeal ^ 1 := by
      exact
        (valuationSubringAutOfUniqueExtension_mem_maximalIdeal_pow_iff
          (base := base) (target := target) huniq sigma 1 pi).2
          (by simpa using hpiMem)
    rw [← Ideal.mem_span_singleton]
    have hsigmaMem' : sigmaPi ∈ target.maximalIdeal := by
      simpa using hsigmaMem
    rw [target.maximalIdeal_eq_span_uniformizer hpi] at hsigmaMem'
    exact hsigmaMem'
  have hsigmaDvd : sigmaPi ∣ pi := by
    have hinvMem :
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma⁻¹ pi ∈
          target.maximalIdeal ^ 1 :=
      (valuationSubringAutOfUniqueExtension_mem_maximalIdeal_pow_iff
        (base := base) (target := target) huniq sigma⁻¹ 1 pi).2
        (by simpa using hpiMem)
    have hdiv :
        pi ∣ valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma⁻¹ pi := by
      rw [← Ideal.mem_span_singleton]
      have hinvMem' :
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma⁻¹ pi ∈
            target.maximalIdeal := by
        simpa using hinvMem
      rw [target.maximalIdeal_eq_span_uniformizer hpi] at hinvMem'
      exact hinvMem'
    rcases hdiv with ⟨b, hb⟩
    refine
      ⟨valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma b, ?_⟩
    calc
      pi =
          valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma⁻¹ pi) := by
        rw [valuationSubringAutOfUniqueExtension_apply_inv_apply]
      _ = valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma (pi * b) := by
        rw [hb]
      _ = sigmaPi *
          valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma b := by
        simp [sigmaPi]
  rcases hpiDvd with ⟨a, ha⟩
  rcases hsigmaDvd with ⟨b, hb⟩
  have hpi0 : pi ≠ 0 := by
    intro hzero
    have hzeroL :=
      congrArg (fun z : target.valuationSubring => (z : L)) hzero
    exact hpi.ne_zero (by simpa using hzeroL)
  have hab : a * b = 1 := by
    apply mul_left_cancel₀ hpi0
    calc
      pi * (a * b) = (pi * a) * b := by rw [mul_assoc]
      _ = sigmaPi * b := by rw [← ha]
      _ = pi := hb.symm
      _ = pi * 1 := by rw [mul_one]
  refine ⟨⟨a, b, hab, ?_⟩, ?_⟩
  · simpa [mul_comm] using hab
  · change sigmaPi = a * pi
    simpa [mul_comm] using ha

/-- The chosen unit sigma(pi)/pi. -/
noncomputable def dvfUniformizerQuotientUnit
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma : Gal(L/K)) : target.valuationSubringˣ :=
  Classical.choose
    (exists_dvfUniformizerQuotientUnit
      (base := base) (target := target) huniq hpi sigma)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- States the theorem `dvfUniformizerQuotientUnit_mul_uniformizer`. -/
@[simp] theorem dvfUniformizerQuotientUnit_mul_uniformizer
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma : Gal(L/K)) :
    valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma pi =
      (dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi sigma :
          target.valuationSubring) * pi :=
  Classical.choose_spec
    (exists_dvfUniformizerQuotientUnit
      (base := base) (target := target) huniq hpi sigma)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Exact cocycle identity for the chosen quotient units. -/
theorem dvfUniformizerQuotientUnit_mul_eq
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma tau : Gal(L/K)) :
    dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi (sigma * tau) =
      dvfValuationSubringUnitAut
          (base := base) (target := target) huniq sigma
          (dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq pi hpi tau) *
        dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi sigma := by
  apply Units.ext
  have hpi0 : pi ≠ 0 := by
    intro hzero
    have hzeroL :=
      congrArg (fun z : target.valuationSubring => (z : L)) hzero
    exact hpi.ne_zero (by simpa using hzeroL)
  apply mul_right_cancel₀ hpi0
  calc
    ((dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi (sigma * tau) :
          target.valuationSubringˣ) : target.valuationSubring) * pi =
        valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq (sigma * tau) pi := by
      rw [dvfUniformizerQuotientUnit_mul_uniformizer
        (base := base) (target := target) huniq pi hpi (sigma * tau)]
    _ = valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq tau pi) := by
      rw [valuationSubringAutOfUniqueExtension_mul_apply]
    _ = valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          ((dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi tau :
                target.valuationSubringˣ) : target.valuationSubring) *
            valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma pi := by
      rw [dvfUniformizerQuotientUnit_mul_uniformizer
        (base := base) (target := target) huniq pi hpi tau]
      simp
    _ =
        ((dvfValuationSubringUnitAut
              (base := base) (target := target) huniq sigma
              (dvfUniformizerQuotientUnit
                (base := base) (target := target) huniq pi hpi tau) *
            dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi sigma :
            target.valuationSubringˣ) : target.valuationSubring) * pi := by
      rw [dvfUniformizerQuotientUnit_mul_uniformizer
        (base := base) (target := target) huniq pi hpi sigma]
      simp [mul_assoc]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Quotient-unit membership is equivalent to one-deeper displacement of the
uniformizer. -/
theorem dvfUniformizerQuotientUnit_mem_iff_uniformizer_sub_mem
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ) (sigma : Gal(L/K)) :
    dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi sigma ∈
      dvfHigherPrincipalUnitGroup target n ↔
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma pi - pi ∈
        target.maximalIdeal ^ (n + 1) := by
  let a : target.valuationSubring :=
    (dvfUniformizerQuotientUnit
      (base := base) (target := target) huniq pi hpi sigma :
        target.valuationSubring)
  change a - 1 ∈ target.maximalIdeal ^ n ↔ _
  have hmul :
      (a - 1) * pi =
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma pi - pi := by
    dsimp [a]
    rw [dvfUniformizerQuotientUnit_mul_uniformizer
      (base := base) (target := target) huniq pi hpi sigma]
    ring
  constructor
  · intro ha
    rw [← hmul]
    rw [target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
      (pi := pi) (x := (a - 1) * pi) hpi (n + 1)]
    rw [target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
      (pi := pi) (x := a - 1) hpi n] at ha
    rcases ha with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    calc
      (a - 1) * pi = (pi ^ n * b) * pi := by rw [hb]
      _ = pi ^ (n + 1) * b := by rw [pow_succ]; ring
  · intro hdiff
    rw [← hmul] at hdiff
    rw [target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
      (pi := pi) (x := (a - 1) * pi) hpi (n + 1)] at hdiff
    rw [target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd
      (pi := pi) (x := a - 1) hpi n]
    rcases hdiff with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    have hpi0 : pi ≠ 0 := by
      intro hzero
      have hzeroL :=
        congrArg (fun z : target.valuationSubring => (z : L)) hzero
      exact hpi.ne_zero (by simpa using hzeroL)
    apply mul_right_cancel₀ hpi0
    calc
      (a - 1) * pi = pi ^ (n + 1) * b := hb
      _ = (pi ^ n * b) * pi := by rw [pow_succ]; ring

omit [FiniteDimensional K L] [IsGalois K L] in
/-- If sigma lies in G_n, then sigma(pi)/pi lies in U_L^n. -/
theorem dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    {n : ℕ} {sigma : Gal(L/K)}
    (hsigma :
      sigma ∈ lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)) :
    dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi sigma ∈
      dvfHigherPrincipalUnitGroup target n := by
  exact
    (dvfUniformizerQuotientUnit_mem_iff_uniformizer_sub_mem
      (base := base) (target := target) huniq hpi n sigma).2
      ((mem_lowerRamificationGroup_nat_iff
        (base := base) (target := target) huniq n sigma).1 hsigma pi)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- A G_n automorphism acts trivially on every unit modulo U_L^(n+1). -/
theorem dvfValuationSubringUnitAut_div_mem_succ
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {n : ℕ} {sigma : Gal(L/K)}
    (hsigma :
      sigma ∈ lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ))
    (a : target.valuationSubringˣ) :
    dvfValuationSubringUnitAut
        (base := base) (target := target) huniq sigma a / a ∈
      dvfHigherPrincipalUnitGroup target (n + 1) := by
  rw [mem_dvfHigherPrincipalUnitGroup_iff]
  have hdiff :
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          (a : target.valuationSubring) -
        (a : target.valuationSubring) ∈
      target.maximalIdeal ^ (n + 1) :=
    (mem_lowerRamificationGroup_nat_iff
      (base := base) (target := target) huniq n sigma).1 hsigma a
  have hre :
      ((dvfValuationSubringUnitAut
          (base := base) (target := target) huniq sigma a / a :
            target.valuationSubringˣ) : target.valuationSubring) - 1 =
        ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) *
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma
              (a : target.valuationSubring) -
            (a : target.valuationSubring)) := by
    simp [div_eq_mul_inv]
    have hinv :
        ((a⁻¹ : target.valuationSubringˣ) : target.valuationSubring) *
          (a : target.valuationSubring) = 1 := by
      exact_mod_cast Units.inv_mul a
    rw [mul_sub, hinv]
    ring
  rw [hre]
  exact Ideal.mul_mem_left _ _ hdiff

/-- Any two target uniformizers differ by a valuation-ring unit. -/
theorem exists_dvf_unit_mul_uniformizer_eq_uniformizer
    {pi pi' : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hpi' : target.valuation.IsUniformizer (pi' : L)) :
    ∃ a : target.valuationSubringˣ,
      pi' = (a : target.valuationSubring) * pi := by
  rcases Valuation.associated_of_isUniformizer
      (v := target.valuation) hpi hpi' with
    ⟨a, ha⟩
  exact ⟨a, by rw [← ha, mul_comm]⟩

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Exact change-of-uniformizer formula. -/
theorem dvfUniformizerQuotientUnit_eq_of_uniformizer_eq_unit_mul
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi pi' : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hpi' : target.valuation.IsUniformizer (pi' : L))
    (a : target.valuationSubringˣ)
    (hpiA : pi' = (a : target.valuationSubring) * pi)
    (sigma : Gal(L/K)) :
    dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi' hpi' sigma =
      dvfValuationSubringUnitAut
          (base := base) (target := target) huniq sigma a *
        dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi sigma * a⁻¹ := by
  apply Units.ext
  have hpi'0 : pi' ≠ 0 := by
    intro hzero
    have hzeroL :=
      congrArg (fun z : target.valuationSubring => (z : L)) hzero
    exact hpi'.ne_zero (by simpa using hzeroL)
  apply mul_right_cancel₀ hpi'0
  calc
    ((dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi' hpi' sigma :
          target.valuationSubringˣ) : target.valuationSubring) * pi' =
        valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma pi' := by
      rw [dvfUniformizerQuotientUnit_mul_uniformizer
        (base := base) (target := target) huniq pi' hpi' sigma]
    _ = valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          ((a : target.valuationSubring) * pi) := by
      rw [hpiA]
    _ =
        (dvfValuationSubringUnitAut
            (base := base) (target := target) huniq sigma a :
            target.valuationSubringˣ) *
          valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma pi := by
      simp
    _ =
        (dvfValuationSubringUnitAut
            (base := base) (target := target) huniq sigma a :
            target.valuationSubringˣ) *
          ((dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq pi hpi sigma :
              target.valuationSubringˣ) : target.valuationSubring) * pi := by
      rw [dvfUniformizerQuotientUnit_mul_uniformizer
        (base := base) (target := target) huniq pi hpi sigma]
      ring
    _ =
        ((dvfValuationSubringUnitAut
              (base := base) (target := target) huniq sigma a *
            dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi sigma * a⁻¹ :
            target.valuationSubringˣ) : target.valuationSubring) * pi' := by
      rw [hpiA]
      simp [mul_assoc, mul_comm]

/-- Representative homomorphism from G_n to the literal principal-unit
graded quotient. -/
noncomputable def dvfUniformizerRepresentativeHom
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ) :
    lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ) →*
      dvfPrincipalUnitGradedPiece target n where
  toFun sigma :=
    QuotientGroup.mk'
      ((dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
        (dvfHigherPrincipalUnitGroup target n))
      ⟨dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (sigma : Gal(L/K)),
        dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
          (base := base) (target := target) huniq hpi sigma.property⟩
  map_one' := by
    let oneN :
        lowerRamificationGroup
          (base := base) (target := target) huniq (n : ℝ) := 1
    let u1 : dvfHigherPrincipalUnitGroup target n :=
      ⟨dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi 1,
        dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
          (base := base) (target := target) huniq hpi oneN.property⟩
    change
      QuotientGroup.mk'
          ((dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
            (dvfHigherPrincipalUnitGroup target n)) u1 = 1
    apply
      (QuotientGroup.eq_one_iff
        (N := (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
          (dvfHigherPrincipalUnitGroup target n)) u1).2
    change
      dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi 1 ∈
        dvfHigherPrincipalUnitGroup target (n + 1)
    exact
      dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
        (base := base) (target := target) huniq hpi
        (lowerRamificationGroup
          (base := base) (target := target) huniq
          ((n + 1 : ℕ) : ℝ)).one_mem
  map_mul' := by
    intro sigma tau
    apply
      (QuotientGroup.eq_iff_div_mem
        (N := (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
          (dvfHigherPrincipalUnitGroup target n))).2
    change
      dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq pi hpi
            ((sigma : Gal(L/K)) * (tau : Gal(L/K))) /
          (dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi
              (sigma : Gal(L/K)) *
            dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi
              (tau : Gal(L/K))) ∈
        dvfHigherPrincipalUnitGroup target (n + 1)
    have hact :=
      dvfValuationSubringUnitAut_div_mem_succ
        (base := base) (target := target) huniq sigma.property
        (dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (tau : Gal(L/K)))
    rw [dvfUniformizerQuotientUnit_mul_eq
      (base := base) (target := target) huniq pi hpi
      (sigma : Gal(L/K)) (tau : Gal(L/K))]
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hact

omit [FiniteDimensional K L] [IsGalois K L] in
/-- States the theorem `dvfUniformizerRepresentativeHom_apply`. -/
@[simp] theorem dvfUniformizerRepresentativeHom_apply
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ)
    (sigma :
      lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)) :
    dvfUniformizerRepresentativeHom
        (base := base) (target := target) huniq pi hpi n sigma =
      QuotientGroup.mk'
        ((dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
          (dvfHigherPrincipalUnitGroup target n))
        ⟨dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq pi hpi
            (sigma : Gal(L/K)),
          dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
            (base := base) (target := target) huniq hpi sigma.property⟩ :=
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Representative-level independence of the chosen uniformizer. -/
theorem dvfUniformizerRepresentativeHom_apply_eq_of_uniformizers
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi pi' : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hpi' : target.valuation.IsUniformizer (pi' : L))
    (n : ℕ)
    (sigma :
      lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)) :
    dvfUniformizerRepresentativeHom
        (base := base) (target := target) huniq pi' hpi' n sigma =
      dvfUniformizerRepresentativeHom
        (base := base) (target := target) huniq pi hpi n sigma := by
  rcases exists_dvf_unit_mul_uniformizer_eq_uniformizer
      (target := target) hpi hpi' with
    ⟨a, hpiA⟩
  apply
    (QuotientGroup.eq_iff_div_mem
      (N := (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
        (dvfHigherPrincipalUnitGroup target n))).2
  change
    dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi' hpi'
          (sigma : Gal(L/K)) /
        dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (sigma : Gal(L/K)) ∈
      dvfHigherPrincipalUnitGroup target (n + 1)
  have hact :=
    dvfValuationSubringUnitAut_div_mem_succ
      (base := base) (target := target) huniq sigma.property a
  rw [dvfUniformizerQuotientUnit_eq_of_uniformizer_eq_unit_mul
    (base := base) (target := target) huniq hpi hpi' a hpiA
    (sigma : Gal(L/K))]
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hact

/-- The first ramification-quotient homomorphism: the uniformizer quotient descends
to G_n/G_(n+1) with values in U_L^n/U_L^(n+1). -/
noncomputable def uniformizerGradedHom
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ) :
    lowerRamificationGradedPiece (base := base) (target := target) huniq n →*
      dvfPrincipalUnitGradedPiece target n :=
  QuotientGroup.lift
    ((lowerRamificationGroup
      (base := base) (target := target) huniq
      ((n + 1 : ℕ) : ℝ)).subgroupOf
      (lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)))
    (dvfUniformizerRepresentativeHom
      (base := base) (target := target) huniq pi hpi n)
    (by
      intro sigma hsigma
      rw [MonoidHom.mem_ker]
      change
        QuotientGroup.mk'
            ((dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
              (dvfHigherPrincipalUnitGroup target n))
            ⟨dvfUniformizerQuotientUnit
                (base := base) (target := target) huniq pi hpi
                (sigma : Gal(L/K)),
              dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
                (base := base) (target := target) huniq hpi sigma.property⟩ =
          1
      apply
        (QuotientGroup.eq_one_iff
          (N := (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
            (dvfHigherPrincipalUnitGroup target n))
          ⟨dvfUniformizerQuotientUnit
              (base := base) (target := target) huniq pi hpi
              (sigma : Gal(L/K)),
            dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
              (base := base) (target := target) huniq hpi sigma.property⟩).2
      change
        dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq pi hpi
            (sigma : Gal(L/K)) ∈
          dvfHigherPrincipalUnitGroup target (n + 1)
      exact
        dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
          (base := base) (target := target) huniq hpi
          (by simpa [Subgroup.mem_subgroupOf] using hsigma))

omit [FiniteDimensional K L] [IsGalois K L] in
/-- States the theorem `uniformizerGradedHom_mk`. -/
@[simp] theorem uniformizerGradedHom_mk
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ)
    (sigma :
      lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)) :
    uniformizerGradedHom
        (base := base) (target := target) huniq pi hpi n
        (QuotientGroup.mk'
          ((lowerRamificationGroup
            (base := base) (target := target) huniq
            ((n + 1 : ℕ) : ℝ)).subgroupOf
            (lowerRamificationGroup
              (base := base) (target := target) huniq (n : ℝ))) sigma) =
      dvfUniformizerRepresentativeHom
        (base := base) (target := target) huniq pi hpi n sigma :=
  rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The graded homomorphism is independent of the chosen uniformizer. -/
theorem uniformizerGradedHom_eq_of_uniformizers
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {pi pi' : target.valuationSubring}
    (hpi : target.valuation.IsUniformizer (pi : L))
    (hpi' : target.valuation.IsUniformizer (pi' : L))
    (n : ℕ) :
    uniformizerGradedHom
        (base := base) (target := target) huniq pi' hpi' n =
      uniformizerGradedHom
        (base := base) (target := target) huniq pi hpi n := by
  apply MonoidHom.ext
  intro q
  obtain ⟨sigma, rfl⟩ :=
    QuotientGroup.mk'_surjective
      ((lowerRamificationGroup
        (base := base) (target := target) huniq
        ((n + 1 : ℕ) : ℝ)).subgroupOf
        (lowerRamificationGroup
          (base := base) (target := target) huniq (n : ℝ))) q
  exact
    dvfUniformizerRepresentativeHom_apply_eq_of_uniformizers
      (base := base) (target := target) huniq hpi hpi' n sigma

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Kernel criterion at a representative. -/
theorem uniformizerGradedHom_mk_eq_one_iff
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ)
    (sigma :
      lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ)) :
    uniformizerGradedHom
        (base := base) (target := target) huniq pi hpi n
        (QuotientGroup.mk'
          ((lowerRamificationGroup
            (base := base) (target := target) huniq
            ((n + 1 : ℕ) : ℝ)).subgroupOf
            (lowerRamificationGroup
              (base := base) (target := target) huniq (n : ℝ))) sigma) = 1 ↔
      dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (sigma : Gal(L/K)) ∈
        dvfHigherPrincipalUnitGroup target (n + 1) := by
  rw [uniformizerGradedHom_mk]
  exact
    QuotientGroup.eq_one_iff
      (N := (dvfHigherPrincipalUnitGroup target (n + 1)).subgroupOf
        (dvfHigherPrincipalUnitGroup target n))
      ⟨dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (sigma : Gal(L/K)),
        dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
          (base := base) (target := target) huniq hpi sigma.property⟩

/-- The unique-extension ring automorphism as an algebra automorphism over
the base valuation ring. -/
def valuationSubringAlgEquivOfUniqueExtension
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (sigma : Gal(L/K)) :
    target.valuationSubring ≃ₐ[base.valuationSubring]
      target.valuationSubring :=
  { valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq sigma with
    commutes' := by
      intro a
      apply Subtype.ext
      simp [valuationSubringAutOfUniqueExtension] }

/-- Taylor's one-step argument over a general DVF. -/
theorem polynomial_argument_sub_mem_succ_dvf
    {P : Polynomial target.valuationSubring}
    {a b : target.valuationSubring} {n : ℕ}
    (hderiv : IsUnit (P.derivative.eval a))
    (hab : b - a ∈ target.maximalIdeal ^ (n + 1))
    (hP : P.eval b - P.eval a ∈ target.maximalIdeal ^ (n + 2)) :
    b - a ∈ target.maximalIdeal ^ (n + 2) := by
  let q : Polynomial target.valuationSubring :=
    P /ₘ (Polynomial.X - Polynomial.C a)
  have hdecomp :
      P = Polynomial.C (P.eval a) +
        (Polynomial.X - Polynomial.C a) * q := by
    dsimp [q]
    calc
      P = P %ₘ (Polynomial.X - Polynomial.C a) +
          (Polynomial.X - Polynomial.C a) *
            (P /ₘ (Polynomial.X - Polynomial.C a)) :=
        (Polynomial.modByMonic_add_div P
          (Polynomial.X - Polynomial.C a)).symm
      _ = Polynomial.C (P.eval a) +
          (Polynomial.X - Polynomial.C a) *
            (P /ₘ (Polynomial.X - Polynomial.C a)) := by
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval]
  have hEval :
      P.eval b - P.eval a = (b - a) * q.eval b := by
    rw [hdecomp]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub]
  have hqEval : q.eval a = P.derivative.eval a := by
    simpa [q] using
      ValuationTheory.DiscreteValuationField.divByMonic_X_sub_C_eval_eq_derivative_eval
        (p := P) a
  have hqUnitA : IsUnit (q.eval a) := by
    simpa [hqEval] using hderiv
  have hqdiff :
      q.eval b - q.eval a ∈ target.maximalIdeal ^ (n + 1) := by
    simpa using
      polynomial_eval₂_sub_mem_of_sub_mem
        (f := RingHom.id target.valuationSubring)
        (I := target.maximalIdeal ^ (n + 1))
        (x := b) (y := a) hab q
  have hqdiffM : q.eval b - q.eval a ∈ target.maximalIdeal := by
    simpa using
      Ideal.pow_le_pow_right (Nat.succ_pos n) hqdiff
  have hres :
      target.residueMap (q.eval b) =
        target.residueMap (q.eval a) := by
    rw [residue_eq_residue_iff_sub_mem_maximalIdeal
      (R := target.valuationSubring)]
    exact hqdiffM
  have hresA : target.residueMap (q.eval a) ≠ 0 :=
    (target.residue_ne_zero_iff_isUnit (q.eval a)).2 hqUnitA
  have hresB : target.residueMap (q.eval b) ≠ 0 := by
    rw [hres]
    exact hresA
  have hqUnitB : IsUnit (q.eval b) :=
    (target.residue_ne_zero_iff_isUnit (q.eval b)).1 hresB
  have hmul :
      q.eval b * (b - a) ∈ target.maximalIdeal ^ (n + 2) := by
    simpa [hEval, mul_comm] using hP
  exact
    ((target.maximalIdeal ^ (n + 2)).unit_mul_mem_iff_mem hqUnitB).1
      hmul

omit [FiniteDimensional K L] [IsGalois K L] in
/-- A displacement bound on an algebra generator propagates to the algebra
it generates. -/
theorem valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin_graded
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {generator : target.valuationSubring} {r : ℕ} {sigma : Gal(L/K)}
    (hgenerator :
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma generator -
        generator ∈ target.maximalIdeal ^ r)
    {a : target.valuationSubring}
    (ha :
      a ∈ Algebra.adjoin base.valuationSubring
        ({generator} : Set target.valuationSubring)) :
    valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma a -
        a ∈ target.maximalIdeal ^ r := by
  let e :=
    valuationSubringAlgEquivOfUniqueExtension
      (base := base) (target := target) huniq sigma
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
      rw [Set.mem_singleton_iff] at ha
      subst a
      exact hgenerator
  | algebraMap a =>
      rw [show
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma
            (algebraMap base.valuationSubring target.valuationSubring a) =
          algebraMap base.valuationSubring target.valuationSubring a from
        e.commutes a, sub_self]
      exact Ideal.zero_mem _
  | add a b _ha _hb ha hb =>
      have hre :
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma (a + b) -
            (a + b) =
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma a - a) +
          (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma b - b) := by
        simp
        ring
      rw [hre]
      exact Ideal.add_mem _ ha hb
  | mul a b _ha _hb ha hb =>
      have hre :
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma (a * b) -
            a * b =
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma a *
              (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq sigma b - b) +
            (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq sigma a - a) * b := by
        simp
        ring
      rw [hre]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ hb)
        (Ideal.mul_mem_right _ _ ha)

/-- Corrected maximal form of the first ramification-quotient homomorphism over
general DVFs.  Residue separability is essential: the unconditional
injectivity without additional hypotheses fails for fiercely ramified extensions. -/
theorem uniformizerGradedHom_injective_of_residue_isSeparable
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    [Algebra.IsSeparable base.residueField target.residueField]
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (n : ℕ) :
    Function.Injective
      (uniformizerGradedHom
        (base := base) (target := target) huniq pi hpi n) := by
  rcases exists_valuationSubring_generator_data_of_uniqueExtension
      (base := base) (target := target) huniq with
    ⟨P, generator, _hprim, hpiGenerator, hderiv, hgenerator⟩
  let piGenerator : target.valuationSubring :=
    Polynomial.aeval generator P
  rw [← MonoidHom.ker_eq_bot_iff]
  apply le_antisymm
  · intro q hq
    obtain ⟨sigma, rfl⟩ :=
      QuotientGroup.mk'_surjective
        ((lowerRamificationGroup
          (base := base) (target := target) huniq
          ((n + 1 : ℕ) : ℝ)).subgroupOf
          (lowerRamificationGroup
            (base := base) (target := target) huniq (n : ℝ))) q
    have hmapPi :
        uniformizerGradedHom
            (base := base) (target := target) huniq pi hpi n
            (QuotientGroup.mk'
              ((lowerRamificationGroup
                (base := base) (target := target) huniq
                ((n + 1 : ℕ) : ℝ)).subgroupOf
                (lowerRamificationGroup
                  (base := base) (target := target) huniq (n : ℝ))) sigma) =
          1 :=
      MonoidHom.mem_ker.mp hq
    have hmapGenerator :
        uniformizerGradedHom
            (base := base) (target := target) huniq
            piGenerator hpiGenerator n
            (QuotientGroup.mk'
              ((lowerRamificationGroup
                (base := base) (target := target) huniq
                ((n + 1 : ℕ) : ℝ)).subgroupOf
                (lowerRamificationGroup
                  (base := base) (target := target) huniq (n : ℝ))) sigma) =
          1 := by
      rw [uniformizerGradedHom_eq_of_uniformizers
        (base := base) (target := target) huniq hpi hpiGenerator n]
      exact hmapPi
    have hu :
        dvfUniformizerQuotientUnit
            (base := base) (target := target) huniq
            piGenerator hpiGenerator (sigma : Gal(L/K)) ∈
          dvfHigherPrincipalUnitGroup target (n + 1) :=
      (uniformizerGradedHom_mk_eq_one_iff
        (base := base) (target := target) huniq
        piGenerator hpiGenerator n sigma).1 hmapGenerator
    let e :=
      valuationSubringAlgEquivOfUniqueExtension
        (base := base) (target := target) huniq (sigma : Gal(L/K))
    let Q : Polynomial target.valuationSubring :=
      P.map (algebraMap base.valuationSubring target.valuationSubring)
    have hx :
        e generator - generator ∈ target.maximalIdeal ^ (n + 1) :=
      (mem_lowerRamificationGroup_nat_iff
        (base := base) (target := target) huniq n (sigma : Gal(L/K))).1
        sigma.property generator
    have hpiDeep :
        e piGenerator - piGenerator ∈ target.maximalIdeal ^ (n + 2) := by
      exact
        (dvfUniformizerQuotientUnit_mem_iff_uniformizer_sub_mem
          (base := base) (target := target) huniq
          hpiGenerator (n + 1) (sigma : Gal(L/K))).1 hu
    have hmap :
        e (Polynomial.aeval generator P) =
          Polynomial.aeval (e generator) P := by
      simpa [e] using
        (Polynomial.aeval_algHom_apply e.toAlgHom generator P).symm
    have hQeval :
        Q.eval (e generator) - Q.eval generator =
          e piGenerator - piGenerator := by
      calc
        Q.eval (e generator) - Q.eval generator =
            Polynomial.aeval (e generator) P -
              Polynomial.aeval generator P := by
          simp [Q, Polynomial.aeval_def]
        _ = e (Polynomial.aeval generator P) -
              Polynomial.aeval generator P := by
          rw [← hmap]
        _ = e piGenerator - piGenerator := rfl
    have hQdeep :
        Q.eval (e generator) - Q.eval generator ∈
          target.maximalIdeal ^ (n + 2) := by
      rw [hQeval]
      exact hpiDeep
    have hxDeep :
        e generator - generator ∈ target.maximalIdeal ^ (n + 2) :=
      polynomial_argument_sub_mem_succ_dvf
        (target := target) (P := Q)
        (a := generator) (b := e generator) (n := n)
        (by simpa [Q] using hderiv) hx hQdeep
    have hnext :
        (sigma : Gal(L/K)) ∈
          lowerRamificationGroup
            (base := base) (target := target) huniq ((n + 1 : ℕ) : ℝ) := by
      rw [mem_lowerRamificationGroup_nat_iff]
      intro a
      apply
        valuationSubringAutOfUniqueExtension_sub_mem_of_mem_adjoin_graded
          (base := base) (target := target) huniq
          (generator := generator) (r := n + 2)
          (sigma := (sigma : Gal(L/K)))
      · exact hxDeep
      · rw [hgenerator]
        simp
    exact
      (QuotientGroup.eq_one_iff
        (N := (lowerRamificationGroup
          (base := base) (target := target) huniq
          ((n + 1 : ℕ) : ℝ)).subgroupOf
          (lowerRamificationGroup
            (base := base) (target := target) huniq (n : ℝ)))
        sigma).2 (by
          simpa [Subgroup.mem_subgroupOf] using hnext)
  · exact bot_le

end Higher
end RamificationTheory.HilbertRamification

end

end
