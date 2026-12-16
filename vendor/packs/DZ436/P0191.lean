-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0171
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import DZ436.P0180
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Finset.Interval
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.Logic.Function.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.Extension

@[expose] public section

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.GlobalHilbertPairingFamily
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Families of finite-place Hilbert pairings
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTheory

universe u

/-- A choice of power-class pairing on the completion of `F` at every finite
place.  No reciprocity law is hidden in this data type. -/
abbrev GlobalHilbertPairingFamily
    (F : Type u) [Field F] [NumberField F] (n : ℕ+) :=
  ∀ v : HeightOneSpectrum (𝓞 F), HilbertPairing (v.adicCompletion F) n

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.GlobalHilbertPairingFiniteFactor
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finite-place factors of a global Hilbert pairing family
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory.GlobalHilbertPairingFamily

universe u

/-- Evaluate a local pairing on two nonzero elements of the number field and
transport the resulting root of unity back to the number field. -/
def finiteFactor
    (F : Type u) [Field F] [NumberField F]
    {n : ℕ+} (B : GlobalHilbertPairingFamily F n)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty)
    (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) :
    rootsOfUnity (n : ℕ) F := by
  letI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let e : rootsOfUnity (n : ℕ) F ≃* rootsOfUnity (n : ℕ) (v.adicCompletion F) :=
    rootsOfUnityEquivOfPrimitiveRoots
      (algebraMap F (v.adicCompletion F)).injective hmu
  exact e.symm
    (B v
      (powerClass (v.adicCompletion F) n
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a))
      (powerClass (v.adicCompletion F) n
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)))

end ClassFieldTheory.GlobalHilbertPairingFamily

end

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.GlobalHilbertPairingProperties
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Locality and support conditions for global Hilbert pairing families
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTheory.GlobalHilbertPairingFamily

universe u

/-- Every finite-place member of the family is a local Hilbert pairing. -/
def IsLocallyHilbert
    (F : Type u) [Field F] [NumberField F]
    {n : ℕ+} (B : GlobalHilbertPairingFamily F n) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F),
    HilbertPairing.IsLocalHilbertPairing (B v)

/-- For each pair of nonzero elements of the number field, only finitely many
finite-place factors are nontrivial. -/
def HasFiniteSupport
    (F : Type u) [Field F] [NumberField F]
    {n : ℕ+} (B : GlobalHilbertPairingFamily F n)
    (hmu : (primitiveRoots (n : ℕ) F).Nonempty) : Prop :=
  ∀ a b : Fˣ,
    Function.HasFiniteMulSupport (fun v : HeightOneSpectrum (𝓞 F) ↦
      finiteFactor F B hmu v a b)

end ClassFieldTheory.GlobalHilbertPairingFamily

end

-- Begin source: ClassFieldTheory.Definitions.HasseArf.LowerRamificationGroup
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Lower ramification groups
-/

noncomputable section

namespace ClassFieldTheory

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]

 lemma smul_mem_maximalIdeal_pow
    (A : ValuationSubring L) (n : ℕ)
    (σ : A.decompositionSubgroup K) {x : A}
    (hx : x ∈ (IsLocalRing.maximalIdeal A) ^ n) :
    σ • x ∈ (IsLocalRing.maximalIdeal A) ^ n := by
  let e : A ≃+* A :=
    MulSemiringAction.toRingAut (A.decompositionSubgroup K) A σ
  have hx' : e x ∈ ((IsLocalRing.maximalIdeal A) ^ n).map e :=
    Ideal.mem_map_of_mem e hx
  rwa [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal] at hx'

/-- The `n`-th ramification group in lower numbering for the valuation
subring `A`.  Its elements act trivially on `A / m^(n + 1)`. -/
def lowerRamificationGroup (A : ValuationSubring L) (n : ℕ) :
    Subgroup (A.decompositionSubgroup K) where
  carrier := {σ | ∀ x : A,
    σ • x - x ∈ (IsLocalRing.maximalIdeal A) ^ (n + 1)}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ x
    have hτ' := smul_mem_maximalIdeal_pow K A (n + 1) σ (hτ x)
    have hsum :=
      (IsLocalRing.maximalIdeal A ^ (n + 1)).add_mem hτ' (hσ x)
    simpa [mul_smul, smul_sub, sub_eq_add_neg, add_assoc] using hsum
  inv_mem' := by
    intro σ hσ x
    simpa [smul_smul] using
      (IsLocalRing.maximalIdeal A ^ (n + 1)).neg_mem (hσ (σ⁻¹ • x))

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HasseArf.HerbrandFunctionAtLowerIndex
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The Herbrand function at integral lower indices
-/

open scoped BigOperators

noncomputable section

namespace ClassFieldTheory

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]

/-- The Herbrand value at a nonnegative integral lower index:
`φ(n) = (1 / |G₀|) · ∑_{i=1}^{n} |Gᵢ|`.

Its ramification-theoretic interpretation requires the lower groups to be
finite.  The definition alone does not impose that hypothesis. -/
def herbrandFunctionAtLowerIndex (A : ValuationSubring L) (n : ℕ) : ℚ :=
  (∑ i ∈ Finset.Icc 1 n,
      (Nat.card (lowerRamificationGroup K A i) : ℚ)) /
    (Nat.card (lowerRamificationGroup K A 0) : ℚ)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HasseArf.RealLowerRamificationGroup
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Real-index lower ramification groups

The ideal exponent at a real index `s` is `max(0, ceil(s + 1))`.
Consequently, indices at or below `-1` give the whole decomposition group,
and natural indices recover the usual `m^(n+1)` displacement condition.
-/

noncomputable section

namespace ClassFieldTheory

universe u v

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

 lemma smul_mem_maximalIdeal_pow_real
    (A : ValuationSubring L) (k : ℕ)
    (σ : A.decompositionSubgroup K) {x : A}
    (hx : x ∈ (IsLocalRing.maximalIdeal A) ^ k) :
    σ • x ∈ (IsLocalRing.maximalIdeal A) ^ k := by
  let e : A ≃+* A :=
    MulSemiringAction.toRingAut (A.decompositionSubgroup K) A σ
  have hx' : e x ∈ ((IsLocalRing.maximalIdeal A) ^ k).map e :=
    Ideal.mem_map_of_mem e hx
  rwa [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal] at hx'

/-- The real-index lower ramification group of a valuation subring. Its
elements act trivially modulo `m ^ max(0, ceil(s + 1))`. -/
def realLowerRamificationGroup (A : ValuationSubring L) (s : ℝ) :
    Subgroup (A.decompositionSubgroup K) where
  carrier := {σ | ∀ x : A,
    σ • x - x ∈
      (IsLocalRing.maximalIdeal A) ^ (Int.ceil (s + 1)).toNat}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ x
    have hτ' := smul_mem_maximalIdeal_pow_real K A
      (Int.ceil (s + 1)).toNat σ (hτ x)
    have hsum :=
      (IsLocalRing.maximalIdeal A ^ (Int.ceil (s + 1)).toNat).add_mem
        hτ' (hσ x)
    simpa [mul_smul, smul_sub, sub_eq_add_neg, add_assoc] using hsum
  inv_mem' := by
    intro σ hσ x
    simpa [smul_smul] using
      (IsLocalRing.maximalIdeal A ^ (Int.ceil (s + 1)).toNat).neg_mem
        (hσ (σ⁻¹ • x))

/-- At or below index `-1`, the real lower ramification group is the full
decomposition group. -/
theorem realLowerRamificationGroup_eq_top_of_le_neg_one
    (A : ValuationSubring L) {s : ℝ} (hs : s ≤ -1) :
    realLowerRamificationGroup K A s = ⊤ := by
  have hzero : (Int.ceil (s + 1)).toNat = 0 := by
    rw [Int.toNat_eq_zero]
    exact Int.ceil_nonpos.mpr (by linarith)
  apply (Subgroup.eq_top_iff' _).2
  intro σ
  change ∀ x : A,
    σ • x - x ∈ (IsLocalRing.maximalIdeal A) ^ (Int.ceil (s + 1)).toNat
  intro x
  rw [hzero, pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HasseArf.IsLowerRamificationJump
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Lower ramification jumps
-/

namespace ClassFieldTheory

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]

/-- A nonnegative integer `n` is a lower ramification jump when the lower
ramification filtration strictly changes after index `n`. -/
def IsLowerRamificationJump (A : ValuationSubring L) (n : ℕ) : Prop :=
  lowerRamificationGroup K A n ≠ lowerRamificationGroup K A (n + 1)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.LowerRamificationGroupAntitone
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The lower ramification filtration decreases

The definition uses powers of the maximal ideal of a valuation subring.
The inclusion below holds without local-field or finiteness hypotheses.
-/

namespace ClassFieldTheory

universe u v

/-- A larger lower index gives a smaller ramification subgroup. -/
theorem lowerRamificationGroup_antitone
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) :
    Antitone (lowerRamificationGroup K A) := by
  intro m n hmn σ hσ x
  exact (Ideal.pow_le_pow_right (I := IsLocalRing.maximalIdeal A)
    (Nat.add_le_add_right hmn 1)) (hσ x)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.LowerRamificationGroupEventuallyBot
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Eventual triviality of lower ramification groups

For a finite field extension and a Noetherian valuation subring, each
nonidentity automorphism moves an element of the valuation ring by a nonzero
amount. Krull's intersection theorem then excludes that automorphism from
some lower group. Finiteness gives a common bound for all automorphisms.
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- All sufficiently high lower ramification groups are trivial. -/
theorem lowerRamificationGroup_eventually_bot
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (A : ValuationSubring L) [IsNoetherianRing A] :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → lowerRamificationGroup K A n = ⊥ := by
  classical
  let G := A.decompositionSubgroup K
  let m : Ideal A := IsLocalRing.maximalIdeal A
  have hm : m ≠ ⊤ := Ideal.IsPrime.ne_top'
  have hseparated (σ : G)
      (hall : ∀ n : ℕ, σ ∈ lowerRamificationGroup K A n) : σ = 1 := by
    have hfix (x : A) : σ • x = x := by
      have hmem : σ • x - x ∈ ⨅ n : ℕ, m ^ n := by
        rw [Ideal.mem_iInf]
        intro n
        cases n with
        | zero =>
            simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top]
        | succ n =>
            simpa only [Nat.succ_eq_add_one] using hall n x
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing m hm] at hmem
      exact sub_eq_zero.mp ((Submodule.mem_bot A).mp hmem)
    have hring :
        (σ.1 : L ≃ₐ[K] L).toRingHom =
          (1 : L ≃ₐ[K] L).toRingHom := by
      apply IsFractionRing.ringHom_ext (A := A)
      intro x
      have hx := congrArg (fun y : A => (y : L)) (hfix x)
      change (σ.1 : L ≃ₐ[K] L) (x : L) = (x : L) at hx
      exact hx
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    exact RingHom.congr_fun hring x
  have hcutoff (σ : G) (hσ : σ ≠ 1) :
      ∃ n : ℕ, σ ∉ lowerRamificationGroup K A n := by
    by_contra hnone
    apply hσ
    apply hseparated σ
    intro n
    by_contra hn
    exact hnone ⟨n, hn⟩
  let cutoff (σ : G) : ℕ :=
    if hσ : σ = 1 then 0 else (hcutoff σ hσ).choose
  let N : ℕ := Finset.univ.sup cutoff
  have hbot : lowerRamificationGroup K A N = ⊥ := by
    apply le_antisymm _ bot_le
    intro σ hσ
    have hσone : σ = 1 := by
      by_contra hne
      have hcut : σ ∉ lowerRamificationGroup K A (cutoff σ) := by
        simpa only [cutoff, dite_eq_right hne] using (hcutoff σ hne).choose_spec
      have hle : cutoff σ ≤ N := Finset.le_sup (Finset.mem_univ σ)
      exact hcut (lowerRamificationGroup_antitone K A hle hσ)
    exact Subgroup.mem_bot.mpr hσone
  refine ⟨N, fun n hn => ?_⟩
  apply le_antisymm _ bot_le
  exact (lowerRamificationGroup_antitone K A hn).trans (le_of_eq hbot)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.LowerRamificationGroupNormal
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Normality of lower ramification groups

Every level of the lower ramification filtration is normal in the
decomposition group: conjugation preserves the maximal-ideal powers that
define the filtration.
-/

namespace ClassFieldTheory

universe u v

/-- Each lower ramification group is normal in the decomposition group. -/
theorem lowerRamificationGroup_normal
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (n : ℕ) :
    (lowerRamificationGroup K A n).Normal where
  conj_mem := by
    intro σ hσ γ
    change ∀ x : A,
      (γ * σ * γ⁻¹) • x - x ∈ (IsLocalRing.maximalIdeal A) ^ (n + 1)
    intro x
    let e : A ≃+* A :=
      MulSemiringAction.toRingAut (A.decompositionSubgroup K) A γ
    have hmap :
        e (σ • (γ⁻¹ • x) - (γ⁻¹ • x)) ∈
          ((IsLocalRing.maximalIdeal A) ^ (n + 1)).map e :=
      Ideal.mem_map_of_mem e (hσ (γ⁻¹ • x))
    have hstable :
        γ • (σ • (γ⁻¹ • x) - (γ⁻¹ • x)) ∈
          (IsLocalRing.maximalIdeal A) ^ (n + 1) := by
      change γ • (σ • (γ⁻¹ • x) - (γ⁻¹ • x)) ∈
        ((IsLocalRing.maximalIdeal A) ^ (n + 1)).map e at hmap
      rwa [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal] at hmap
    simpa only [smul_sub, mul_smul, smul_inv_smul] using hstable

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.LowerRamificationGroupZeroEqInertia
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The zeroth lower group is the inertia group

Mathlib defines inertia through the action on the residue field.  The
valuation-subring definition of `G₀` uses the equivalent condition that
every difference `σ • x - x` belongs to the maximal ideal.
-/

namespace ClassFieldTheory

universe u v

/-- The zeroth lower ramification group agrees with Mathlib's inertia
subgroup of the decomposition group. -/
theorem lowerRamificationGroup_zero_eq_inertiaSubgroup
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) :
    lowerRamificationGroup K A 0 = A.inertiaSubgroup K := by
  ext σ
  constructor
  · intro hσ
    change (MulSemiringAction.toRingAut
      (A.decompositionSubgroup K) (IsLocalRing.ResidueField A) σ) = 1
    apply RingEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    change σ • IsLocalRing.residue A x = IsLocalRing.residue A x
    have hx : σ • x - x ∈ IsLocalRing.maximalIdeal A := by
      simpa only [zero_add, pow_one] using hσ x
    have hz : IsLocalRing.residue A (σ • x - x) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 hx
    have heq : IsLocalRing.residue A (σ • x) = IsLocalRing.residue A x :=
      sub_eq_zero.mp (by simpa only [map_sub] using hz)
    simpa only [IsLocalRing.ResidueField.residue_smul] using heq
  · intro hσ x
    change (MulSemiringAction.toRingAut
      (A.decompositionSubgroup K) (IsLocalRing.ResidueField A) σ) = 1 at hσ
    have hfix : σ • IsLocalRing.residue A x = IsLocalRing.residue A x := by
      have h := congrArg
        (fun e : RingAut (IsLocalRing.ResidueField A) =>
          e (IsLocalRing.residue A x)) hσ
      simpa using h
    have hz : IsLocalRing.residue A (σ • x - x) = 0 := by
      rw [map_sub, IsLocalRing.ResidueField.residue_smul, hfix, sub_self]
    simpa only [zero_add, pow_one] using (IsLocalRing.residue_eq_zero_iff _).1 hz

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.HasseArf.HerbrandFunction
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The real Herbrand function from integral lower groups

Between consecutive nonnegative integers, the function interpolates linearly
between the rational Herbrand values. On the negative half-line it is the
identity. Its slope on `(m, m + 1)` is `|G_(m+1)| / |G_0|`.
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The piecewise-linear Herbrand function attached to the lower ramification
groups of a valuation subring. This definition itself does not require the
extension to be finite. -/
def herbrandFunction
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (s : ℝ) : ℝ :=
  if 0 ≤ s then
    let m := ⌊s⌋₊
    (herbrandFunctionAtLowerIndex K A m : ℝ) +
      (s - (m : ℝ)) *
        ((Nat.card (lowerRamificationGroup K A (m + 1)) : ℝ) /
          Nat.card (lowerRamificationGroup K A 0))
  else
    s

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HasseArf.InverseHerbrandFunction
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The inverse Herbrand function for a canonical local extension

The defining choice is verified to be a two-sided inverse for finite Abelian
local extensions in the theorem layer.
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The inverse of the public real Herbrand function for the canonical
valuation ring of a finite Abelian local extension. -/
def inverseHerbrandFunction
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (t : ℝ) : ℝ :=
  Function.invFun
    (herbrandFunction K (ValuativeRel.valuation L).valuationSubring) t

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HasseArf.UpperRamificationGroup
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Real-index upper ramification groups

The upper group at `t` is the public real lower group at the inverse
Herbrand index `ψ(t)`.
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The upper ramification group of the canonical valuation ring of a
finite Abelian local extension, using the inverse public Herbrand function. -/
def upperRamificationGroup
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (t : ℝ) :
    Subgroup (((ValuativeRel.valuation L).valuationSubring).decompositionSubgroup K) :=
  realLowerRamificationGroup K
    (ValuativeRel.valuation L).valuationSubring
    (inverseHerbrandFunction K L t)

end ClassFieldTheory

end

end
