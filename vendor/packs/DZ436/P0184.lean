-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0175
public import DZ436.P0069
public import DZ436.P0034
public import DZ436.P0046
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import DZ436.P0170
public import DZ436.P0061
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.GroupTheory.Sylow
public import DZ436.P0128
public import DZ436.P0090
public import DZ436.P0052
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

-- Begin source: ValuedFieldTheory.Ramification.LocalField.BaseChange
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Transport of upper ramification groups under an equivalent base field

The target field can carry two algebra structures whose base fields are
identified by a valuation-preserving field equivalence.  This file proves
that the resulting Galois groups have the same upper filtration, after
identifying their automorphisms by their common action on the target.
-/

noncomputable section

namespace RamificationTheory.LocalField

open LocalFieldTheory
open RamificationTheory.HilbertRamification
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open scoped ValuativeRel

/-- If two base fields have the same image in a common extension, their
Galois groups are identified by leaving the underlying target automorphism
unchanged. -/
noncomputable def galoisGroupEquivOfBaseRingEquiv
    (B K E : Type)
    [Field B] [Field K] [Field E]
    [Algebra B E] [Algebra K E]
    (e : B ≃+* K)
    (he : ∀ b, algebraMap K E (e b) = algebraMap B E b) :
    Gal(E / B) ≃* Gal(E / K) where
  toFun σ :=
    { σ.toRingEquiv with
      commutes' := by
        intro k
        rw [← e.apply_symm_apply k, he]
        exact σ.commutes (e.symm k) }
  invFun τ :=
    { τ.toRingEquiv with
      commutes' := by
        intro b
        rw [← he b]
        exact τ.commutes (e b) }
  left_inv σ := by
    ext x
    rfl
  right_inv τ := by
    ext x
    rfl
  map_mul' σ τ := by
    ext x
    rfl

@[simp]
theorem galoisGroupEquivOfBaseRingEquiv_apply
    (B K E : Type)
    [Field B] [Field K] [Field E]
    [Algebra B E] [Algebra K E]
    (e : B ≃+* K)
    (he : ∀ b, algebraMap K E (e b) = algebraMap B E b)
    (σ : Gal(E / B)) (x : E) :
    galoisGroupEquivOfBaseRingEquiv B K E e he σ x = σ x :=
  rfl

private theorem upperRamificationGroup_map_baseChange
    (B K E : Type)
    [Field B] [Field K] [Field E]
    [Algebra B E] [Algebra K E]
    [FiniteDimensional B E] [FiniteDimensional K E]
    (baseB : DVF.{0, 0} B)
    (baseK : DVF.{0, 0} K)
    (target : DVF.{0, 0} E)
    [baseB.valuation.HasExtension target.valuation]
    [baseK.valuation.HasExtension target.valuation]
    (huniqB :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        (base := baseB) (target := target))
    (huniqK :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        (base := baseK) (target := target))
    (q : Gal(E / B) ≃* Gal(E / K))
    (hq : ∀ σ x, q σ x = σ x)
    (t : ℝ) :
    Subgroup.map q.toMonoidHom
        (upperRamificationGroupOfUniqueExtension
          (base := baseB) (target := target) huniqB t) =
      upperRamificationGroupOfUniqueExtension
        (base := baseK) (target := target) huniqK t := by
  have hdisplacement
      (σ : Gal(E / B)) (a : target.valuationSubring) :
      valuationSubringAutOfUniqueExtension
            (base := baseK) (target := target)
            huniqK (q σ) a - a =
        valuationSubringAutOfUniqueExtension
            (base := baseB) (target := target)
            huniqB σ a - a := by
    apply Subtype.ext
    change q σ (a : E) - (a : E) = σ (a : E) - (a : E)
    rw [hq σ (a : E)]
  have hmem (s : ℝ) (σ : Gal(E / B)) :
      σ ∈ lowerRamificationGroup
            (base := baseB) (target := target) huniqB s ↔
        q σ ∈ lowerRamificationGroup
            (base := baseK) (target := target) huniqK s := by
    constructor
    · intro hσ a
      rw [hdisplacement]
      exact hσ a
    · intro hσ a
      rw [← hdisplacement]
      exact hσ a
  have hlower (s : ℝ) :
      Subgroup.map q.toMonoidHom
          (lowerRamificationGroup
            (base := baseB) (target := target) huniqB s) =
        lowerRamificationGroup
          (base := baseK) (target := target) huniqK s := by
    ext τ
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact (hmem s σ).1 hσ
    · intro hτ
      refine ⟨q.symm τ, (hmem s (q.symm τ)).2 ?_, by simp⟩
      simpa using hτ
  have hcard (n : ℕ) :
      Nat.card
          ((lowerRamificationFiltrationOfUniqueExtension
            (base := baseB) (target := target) huniqB).lower n) =
        Nat.card
          ((lowerRamificationFiltrationOfUniqueExtension
            (base := baseK) (target := target) huniqK).lower n) := by
    let H :=
      lowerRamificationGroup
        (base := baseB) (target := target) huniqB (n : ℝ)
    let qH :=
      (q.subgroupMap H).trans
        (MulEquiv.subgroupCongr (hlower (n : ℝ)))
    exact Nat.card_congr qH.toEquiv
  have hherbrand (s : ℝ) :
      herbrandFunctionOfUniqueExtension
          (base := baseB) (target := target) huniqB s =
        herbrandFunctionOfUniqueExtension
          (base := baseK) (target := target) huniqK s := by
    exact
      RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_eq_of_card_lower_eq
        _ _ hcard s
  have hinverse (u : ℝ) :
      inverseHerbrandFunctionOfUniqueExtension
          (base := baseB) (target := target) huniqB u =
        inverseHerbrandFunctionOfUniqueExtension
          (base := baseK) (target := target) huniqK u := by
    apply
      (herbrandFunctionOfUniqueExtension_strictMono
        (base := baseK) (target := target) huniqK).injective
    rw [herbrandFunctionOfUniqueExtension_psi]
    rw [← hherbrand]
    rw [herbrandFunctionOfUniqueExtension_psi]
  change
    Subgroup.map q.toMonoidHom
        (lowerRamificationGroup
          (base := baseB) (target := target) huniqB
          (inverseHerbrandFunctionOfUniqueExtension
            (base := baseB) (target := target) huniqB t)) =
      lowerRamificationGroup
        (base := baseK) (target := target) huniqK
        (inverseHerbrandFunctionOfUniqueExtension
          (base := baseK) (target := target) huniqK t)
  rw [hinverse]
  exact hlower _

/-- A valuation-preserving base-field equivalence transports every actual
local upper ramification group to the group for the transported algebra
structure on the same target field. -/
theorem localUpperRamificationGroup_map_baseRingEquiv
    (B K E : Type)
    [Field B] [Field K] [Field E]
    [Algebra B E] [Algebra K E]
    [FiniteDimensional B E] [FiniteDimensional K E]
    [IsGalois B E] [IsGalois K E]
    [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (e : B ≃+* K)
    (he : ∀ b, algebraMap K E (e b) = algebraMap B E b)
    (hvaluation : ∀ b,
      ValuativeRel.valuation B b ≤ 1 ↔
        ValuativeRel.valuation K (e b) ≤ 1)
    (t : ℝ) :
    Subgroup.map
        (galoisGroupEquivOfBaseRingEquiv B K E e he).toMonoidHom
        (localUpperRamificationGroup B E t) =
      localUpperRamificationGroup K E t := by
  let baseB := localCompleteDVF B
  let baseK := localCompleteDVF K
  let targetB := chosenLocalExtensionCompleteDVF B E
  let targetK := chosenLocalExtensionCompleteDVF K E
  let q := galoisGroupEquivOfBaseRingEquiv B K E e he
  let hExtB : baseB.valuation.HasExtension targetB.valuation :=
    chosenLocalExtensionCompleteDVF_hasExtension B E
  let hExtK : baseK.valuation.HasExtension targetK.valuation :=
    chosenLocalExtensionCompleteDVF_hasExtension K E
  let hExtBK : baseB.valuation.HasExtension targetK.valuation := by
    refine { val_isEquiv_comap := ?_ }
    rw [_root_.Valuation.isEquiv_iff_val_le_one]
    intro b
    change
      baseB.valuation b ≤ 1 ↔
        targetK.valuation (algebraMap B E b) ≤ 1
    rw [← he b]
    exact
      (hvaluation b).trans
        ((_root_.Valuation.HasExtension.val_map_le_one_iff
          (vR := baseK.valuation) (vA := targetK.valuation) (e b)).symm)
  let huniqB :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        (base := baseB.toDVF) (target := targetB.toDVF) :=
    chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension B E
  let huniqK :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        (base := baseK.toDVF) (target := targetK.toDVF) :=
    chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E
  let huniqBK :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        (base := baseB.toDVF) (target := targetK.toDVF) :=
    hasUniqueValuationExtension_of_finite_separable baseB targetK
  have hvaluationSubring :
      targetB.valuation.valuationSubring =
        targetK.valuation.valuationSubring := by
    exact
      (_root_.Valuation.isEquiv_iff_valuationSubring
        targetB.valuation targetK.valuation).1
        (huniqB targetK.valuation)
  have hchosen :
      upperRamificationGroupOfUniqueExtension
          (base := baseB.toDVF) (target := targetB.toDVF)
          huniqB t =
        upperRamificationGroupOfUniqueExtension
          (base := baseB.toDVF) (target := targetK.toDVF)
          huniqBK t :=
    upperRamificationGroup_eq_of_valuationSubring_eq
      huniqB huniqBK hvaluationSubring t
  change
    Subgroup.map q.toMonoidHom
        (upperRamificationGroupOfUniqueExtension
          (base := baseB.toDVF) (target := targetB.toDVF)
          huniqB t) =
      upperRamificationGroupOfUniqueExtension
        (base := baseK.toDVF) (target := targetK.toDVF)
        huniqK t
  rw [hchosen]
  exact
    upperRamificationGroup_map_baseChange
      B K E baseB.toDVF baseK.toDVF targetK.toDVF
      huniqBK huniqK q
      (fun σ x => galoisGroupEquivOfBaseRingEquiv_apply
        B K E e he σ x) t

end RamificationTheory.LocalField

end

end

-- Begin source: ValuedFieldTheory.Ramification.LocalField.Unramified
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Ramification groups of unramified local extensions

This file connects the concrete unramified-valued-extension predicate with
the actual upper ramification groups of a finite local extension.
-/

noncomputable section

namespace RamificationTheory.LocalField

open LocalFieldTheory
open RamificationTheory
open RamificationTheory.HilbertRamification
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open scoped ValuativeRel

/-- The complete-DVF package used by local reciprocity contains the canonical
valuation of the local field. -/
private theorem localCompleteDVF_valuation_eq_valuativeRel
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (localCompleteDVF K).valuation = ValuativeRel.valuation K := by
  unfold localCompleteDVF
  unfold ValuationTheory.Valuations.completeDVFOfCompleteValuedField
  rfl

/-- The inertia group, equivalently the lower ramification group at zero, is
trivial for an actual finite unramified Galois extension of local fields. -/
private theorem localLowerRamificationGroup_zero_eq_bot_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    localLowerRamificationGroup K L 0 = ⊥ := by
  let base := localCompleteDVF K
  let target := localCompleteDVF L
  let chosenTarget := chosenLocalExtensionCompleteDVF K L
  let hExtTarget : base.valuation.HasExtension target.valuation := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    change
      target.valuation (algebraMap K L x) ≤ 1 ↔
        base.valuation x ≤ 1
    dsimp only [base, target]
    rw [localCompleteDVF_valuation_eq_valuativeRel K,
      localCompleteDVF_valuation_eq_valuativeRel L]
    exact
      Valuation.HasExtension.val_map_le_one_iff
        (ValuativeRel.valuation K) (ValuativeRel.valuation L) x
  let huniqChosen :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base.toDVF chosenTarget.toDVF :=
    chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K L
  let huniqTarget :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension
        base.toDVF target.toDVF :=
    hasUniqueValuationExtension_of_finite_separable base target
  have hvaluationSubring :
      chosenTarget.valuation.valuationSubring =
        target.valuation.valuationSubring := by
    rw [← _root_.Valuation.isEquiv_iff_valuationSubring]
    exact
      chosenLocalExtensionCompleteDVF_hasUniqueValuationExtension K L
        target.valuation
  rw [show localLowerRamificationGroup K L 0 =
      lowerRamificationGroup
        (base := base.toDVF) (target := chosenTarget.toDVF)
        huniqChosen 0 by rfl]
  rw [lowerRamificationGroup_eq_of_valuationSubring_eq
    huniqChosen huniqTarget hvaluationSubring 0]
  ext σ
  constructor
  · intro hσ
    have hker :
        σ ∈
          (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).ker := by
      rw [
        galoisGroupResidueAlgEquivHomOfIsIntegralClosure_mem_ker_iff_sub_mem_maximalIdeal
          K L σ]
      intro x
      have hInteger :
          target.valuation.valuationSubring.toSubring =
            (ValuativeRel.valuation L).integer := by
        dsimp only [target]
        unfold localCompleteDVF
        unfold ValuationTheory.Valuations.completeDVFOfCompleteValuedField
        rfl
      let eInteger : target.valuationSubring ≃+* 𝒪[L] :=
        RingEquiv.subringCongr hInteger
      let y := eInteger.symm x
      have hσ' :
          σ ∈
            lowerRamificationGroup
              (base := base.toDVF) (target := target.toDVF)
              huniqTarget ((0 : ℕ) : ℝ) := by
        simpa using hσ
      have hx :=
        (mem_lowerRamificationGroup_nat_iff
          (base := base.toDVF) (target := target.toDVF)
          huniqTarget 0 σ).1 hσ' y
      have hxMaximal :
          valuationSubringAutOfUniqueExtension
                (base := base.toDVF) (target := target.toDVF)
                huniqTarget σ y - y ∈
            target.maximalIdeal := by
        simpa only [Nat.zero_add, pow_one] using hx
      have hxMapped :
          eInteger
                (valuationSubringAutOfUniqueExtension
                    (base := base.toDVF) (target := target.toDVF)
                    huniqTarget σ y - y) ∈
            (𝓂[L] : Ideal 𝒪[L]) := by
        rw [IsLocalRing.mem_maximalIdeal,
          map_mem_nonunits_iff eInteger,
          ← IsLocalRing.mem_maximalIdeal]
        exact hxMaximal
      have hunderlying :
          eInteger
                (valuationSubringAutOfUniqueExtension
                    (base := base.toDVF) (target := target.toDVF)
                    huniqTarget σ y - y) =
            galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x - x := by
        apply Subtype.ext
        rfl
      rw [← hunderlying]
      exact hxMapped
    have hinjective :=
      galoisGroupResidueAlgEquivHomOfIsIntegralClosure_injective_of_unramifiedValuation
        K L
    have hσone : σ = 1 := by
      apply hinjective
      rw [MonoidHom.mem_ker.mp hker, map_one]
    change σ = 1
    exact hσone
  · intro hσ
    change σ = 1 at hσ
    subst σ
    exact Subgroup.one_mem _

/-- Every nonnegative upper ramification group of an actual finite
unramified Galois extension of local fields is trivial. -/
theorem localUpperRamificationGroup_eq_bot_of_unramifiedValuation
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (t : ℝ) (ht : 0 ≤ t) :
    localUpperRamificationGroup K L t = ⊥ := by
  apply le_antisymm
  · calc
      localUpperRamificationGroup K L t ≤
          localUpperRamificationGroup K L 0 :=
        localUpperRamificationGroup_antitone K L ht
      _ = localLowerRamificationGroup K L 0 :=
        localUpperRamificationGroup_eq_localLowerRamificationGroup_of_nonpos
          K L 0 (by norm_num)
      _ = ⊥ :=
        localLowerRamificationGroup_zero_eq_bot_of_unramifiedValuation K L
  · exact bot_le

end RamificationTheory.LocalField

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.FiniteRamificationPrimary
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Finite ramification groups in positive and zero residue characteristic

In positive residue characteristic p, factoring a finite annihilating order
as p^a times a prime-to-p integer reduces the assertion to prime-to-residue
torsion triviality. In residue characteristic zero, every positive finite
order is nonzero in the residue field, so the ramification group is trivial.

All groups and principal-unit conditions are the actual valuation-subring
constructions. Only finiteness of the ramification group is used;
no normality, Henselianity, discreteness, perfectness, or finite residue field
is required.
-/

namespace RamificationTheory.HilbertRamification.ValuationSubring

universe u v

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The actual finite ramification group is a p-group in residue characteristic p. -/
theorem ramificationGroup_isPGroup_of_residueChar
    (A : _root_.ValuationSubring L) (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField A) p] [Finite (ramificationGroup K A)] :
    IsPGroup p (ramificationGroup K A) := by
  intro σ
  obtain ⟨a, m, hm, hfactor⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos σ).ne' p (Fact.out : p.Prime).ne_one
  refine ⟨a, ?_⟩
  apply ramificationGroup_eq_one_of_pow_eq_one_of_residue_natCast_ne_zero K A
    (σ ^ (p ^ a)) m ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p m).not.mpr hm)
  rw [← pow_mul, ← hfactor]
  exact pow_orderOf_eq_one σ

/-- The actual finite ramification group is trivial in residue characteristic zero. -/
theorem ramificationGroup_eq_bot_of_residueCharZero
    (A : _root_.ValuationSubring L) [CharZero (IsLocalRing.ResidueField A)]
    [Finite (ramificationGroup K A)] :
    ramificationGroup K A = ⊥ := by
  apply bot_unique
  intro σ hσ
  change σ = 1
  let τ : ramificationGroup K A := ⟨σ, hσ⟩
  have hτ : τ = 1 :=
    ramificationGroup_eq_one_of_pow_eq_one_of_residue_natCast_ne_zero K A
      τ (orderOf τ) (Nat.cast_ne_zero.mpr (orderOf_pos τ).ne') (pow_orderOf_eq_one τ)
  exact congrArg (fun t : ramificationGroup K A => (t : inertiaGroup K A)) hτ

end RamificationTheory.HilbertRamification.ValuationSubring

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.FiniteInertiaStructure
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Structure of finite inertia

The actual residue-unit character has ramification kernel. Finite inertia fixes
values, so this character is defined on all inertia. In residue characteristic
zero its kernel is trivial and inertia is commutative. In residue characteristic
p every p-subgroup lies in the ramification kernel, which is itself a p-group.
-/

namespace RamificationTheory.HilbertRamification.ValuationSubring

universe u v

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- Finite inertia is commutative in residue characteristic zero. -/
theorem inertiaGroup_isMulCommutative_of_residueCharZero
    (A : _root_.ValuationSubring L) [Finite (inertiaGroup K A)]
    [CharZero (IsLocalRing.ResidueField A)] :
    IsMulCommutative (inertiaGroup K A) := by
  have htop := valueTrivialInertiaGroup_eq_top_of_finite K A
  have hinj : Function.Injective (valueTrivialInertiaCharacterHom K A) := by
    apply (injective_iff_map_eq_one (valueTrivialInertiaCharacterHom K A)).mpr
    intro σ hσ
    apply Subtype.ext
    have hmem : (σ : inertiaGroup K A) ∈ ramificationGroup K A :=
      (valueTrivialInertiaCharacterHom_mem_ker_iff K A σ).mp hσ
    rw [ramificationGroup_eq_bot_of_residueCharZero K A] at hmem
    exact hmem
  apply IsMulCommutative.of_comm
  intro σ τ
  let s : valueTrivialInertiaGroup K A := ⟨σ, htop.symm ▸ Subgroup.mem_top σ⟩
  let t : valueTrivialInertiaGroup K A := ⟨τ, htop.symm ▸ Subgroup.mem_top τ⟩
  have hst : s * t = t * s := hinj (by
    apply MonoidHom.ext
    intro x
    simp only [map_mul, MonoidHom.mul_apply]
    exact mul_comm _ _)
  exact congrArg (fun a : valueTrivialInertiaGroup K A => (a : inertiaGroup K A)) hst

/-- Every p-subgroup of inertia lies in the actual ramification group. -/
theorem pSubgroup_le_ramificationGroup_of_residueChar
    (A : _root_.ValuationSubring L) (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField A) p]
    (P : Subgroup (inertiaGroup K A)) (hP : IsPGroup p P) :
    P ≤ ramificationGroup K A := by
  intro σ hσ
  obtain ⟨a, ha⟩ := hP ⟨σ, hσ⟩
  have hpow : σ ^ (p ^ a) = 1 :=
    congrArg (fun x : P => (x : inertiaGroup K A)) ha
  have hfinite : IsOfFinOrder σ :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨p ^ a, pow_pos (Fact.out : p.Prime).pos a, hpow⟩
  let s : valueTrivialInertiaGroup K A :=
    ⟨σ, mem_valueTrivialInertiaGroup_of_isOfFinOrder K A σ hfinite⟩
  have hs : s ^ (p ^ a) = 1 := Subtype.ext hpow
  apply (valueTrivialInertiaCharacterHom_mem_ker_iff K A s).mp
  change valueTrivialInertiaCharacterHom K A s = 1
  apply MonoidHom.ext
  intro x
  apply Units.ext
  have hchar : (valueTrivialInertiaCharacterHom K A s x :
      IsLocalRing.ResidueField A) ^ (p ^ a) = 1 := by
    have h := congrArg (fun f => (f x : IsLocalRing.ResidueField A))
      (congrArg (valueTrivialInertiaCharacterHom K A) hs)
    simpa only [map_pow, map_one, MonoidHom.pow_apply, MonoidHom.one_apply,
      Units.val_pow_eq_pow_val, Units.val_one] using h
  have h := (ExpChar.pow_prime_pow_mul_eq_one_iff p a 1
    (valueTrivialInertiaCharacterHom K A s x : IsLocalRing.ResidueField A)).mp
    (by simpa only [mul_one] using hchar)
  simpa only [pow_one, MonoidHom.one_apply, Units.val_one] using h

/-- The actual ramification group is the unique Sylow p-subgroup of finite inertia. -/
theorem sylow_eq_ramificationGroup_of_residueChar
    (A : _root_.ValuationSubring L) (p : ℕ) [Fact p.Prime]
    [Finite (inertiaGroup K A)] [CharP (IsLocalRing.ResidueField A) p]
    (P : Sylow p (inertiaGroup K A)) :
    (P : Subgroup (inertiaGroup K A)) = ramificationGroup K A := by
  exact (P.maximal_isPGroup.eq_of_ge (ramificationGroup_isPGroup_of_residueChar K A p)
    (pSubgroup_le_ramificationGroup_of_residueChar K A p P P.isPGroup)).symm

/-- In positive residue characteristic, the actual finite ramification group
is trivial exactly when the residue characteristic does not divide the order
of inertia. -/
theorem ramificationGroup_eq_bot_iff_residueChar_not_dvd_inertia_card
    (A : _root_.ValuationSubring L) (p : ℕ) [Fact p.Prime]
    [Finite (inertiaGroup K A)]
    [CharP (IsLocalRing.ResidueField A) p] :
    ramificationGroup K A = ⊥ ↔
      ¬ p ∣ Nat.card (inertiaGroup K A) := by
  classical
  let P : Sylow p (inertiaGroup K A) :=
    Classical.choice (inferInstance : Nonempty (Sylow p (inertiaGroup K A)))
  have hP : (P : Subgroup (inertiaGroup K A)) = ramificationGroup K A :=
    sylow_eq_ramificationGroup_of_residueChar K A p P
  rw [← hP]
  constructor
  · intro hbot hp
    exact (Sylow.ne_bot_of_dvd_card P hp) hbot
  · intro hp
    apply Subgroup.eq_bot_of_card_eq
    rw [P.card_eq_multiplicity,
      Nat.factorization_eq_zero_of_not_dvd hp, pow_zero]

end RamificationTheory.HilbertRamification.ValuationSubring

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.FirstRamificationComparison
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Comparing first principal units in the two ramification conventions

The DVF filtration uses units of the valuation ring, whereas Hilbert's
ramification group uses the principal-unit subgroup of the field units.
This file identifies their first levels before comparing group actions.
-/

noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification

open ValuationTheory.DiscreteValuationField

variable {L : Type u} [Field L]

/-- A valuation-ring unit belongs to the first DVF principal-unit group
exactly when its image among field units is principal in Hilbert's sense. -/
theorem mem_dvfHigherPrincipalUnitGroup_one_iff_principalUnitGroup
    (target : DVF.{u, v} L) (a : target.valuationSubringˣ) :
    a ∈ Higher.dvfHigherPrincipalUnitGroup target 1 ↔
      ((target.valuation.valuationSubring.unitGroupMulEquiv.symm a :
        target.valuation.valuationSubring.unitGroup) : Lˣ) ∈
          target.valuation.valuationSubring.principalUnitGroup := by
  rw [Higher.mem_dvfHigherPrincipalUnitGroup_iff, pow_one,
    target.mem_maximalIdeal_iff,
    target.valuation.valuationSubring.mem_principalUnitGroup_iff]
  simpa using
    (_root_.Valuation.isEquiv_valuation_valuationSubring
      target.valuation).lt_one_iff_lt_one
        (x := (((a : target.valuationSubring) : L) - 1))

/-- The DVF unit `σ(π)/π` and Hilbert's field-unit quotient are the same
after the canonical embedding of valuation-ring units into field units. -/
theorem coe_dvfUniformizerQuotientUnit_eq_automorphismUnitQuotient
    {K : Type w} [Field K] [Algebra K L]
    {base : DVF.{w, x} K} {target : DVF.{u, v} L}
    [base.valuation.HasExtension target.valuation]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{w, x, u, v, v}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma : ValuationSubring.decompositionGroup K
      target.valuation.valuationSubring) :
    ((target.valuation.valuationSubring.unitGroupMulEquiv.symm
        (Higher.dvfUniformizerQuotientUnit
          (base := base) (target := target) huniq pi hpi
          (sigma : Gal(L/K))) :
        target.valuation.valuationSubring.unitGroup) : Lˣ) =
      ValuationSubring.automorphismUnitQuotient K
        target.valuation.valuationSubring sigma
        (Units.mk0 (pi : L) hpi.ne_zero) := by
  let q := Higher.dvfUniformizerQuotientUnit
    (base := base) (target := target) huniq pi hpi (sigma : Gal(L/K))
  have hq : (sigma : L ≃ₐ[K] L) (pi : L) =
      ((q : target.valuationSubring) : L) * (pi : L) := by
    have h := Higher.dvfUniformizerQuotientUnit_mul_uniformizer
      (base := base) (target := target) huniq pi hpi (sigma : Gal(L/K))
    have h' := congrArg (fun z : target.valuationSubring => (z : L)) h
    simpa [q] using h'
  apply Units.ext
  rw [_root_.ValuationSubring.coe_unitGroupMulEquiv_symm_apply]
  simp only [ValuationSubring.automorphismUnitQuotient,
    Units.val_div_eq_div_val, Units.val_mk0]
  change ((q : target.valuationSubring) : L) =
    (sigma : L ≃ₐ[K] L) (pi : L) / (pi : L)
  exact (eq_div_iff hpi.ne_zero).2 hq.symm

/-- For an inertia element of a discretely valued field, Hilbert's
principal-unit condition on every field unit is determined by one
uniformizer. -/
theorem inertia_forall_automorphismUnitQuotient_mem_principal_iff_uniformizer
    {K : Type w} [Field K] [Algebra K L]
    (target : DVF.{u, v} L)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma : ValuationSubring.inertiaGroup K
      target.valuation.valuationSubring) :
    (∀ y : Lˣ,
      ValuationSubring.automorphismUnitQuotient K
        target.valuation.valuationSubring
        (sigma : ValuationSubring.decompositionGroup K
          target.valuation.valuationSubring) y ∈
        target.valuation.valuationSubring.principalUnitGroup) ↔
      ValuationSubring.automorphismUnitQuotient K
        target.valuation.valuationSubring
        (sigma : ValuationSubring.decompositionGroup K
          target.valuation.valuationSubring)
        (Units.mk0 (pi : L) hpi.ne_zero) ∈
          target.valuation.valuationSubring.principalUnitGroup := by
  let A := target.valuation.valuationSubring
  let piUnit : Lˣ := Units.mk0 (pi : L) hpi.ne_zero
  let qHom : Lˣ →* Lˣ :=
    { toFun := ValuationSubring.automorphismUnitQuotient K A
        (sigma : ValuationSubring.decompositionGroup K A)
      map_one' := ValuationSubring.automorphismUnitQuotient_one_arg
        (K := K) A (sigma : ValuationSubring.decompositionGroup K A)
      map_mul' := ValuationSubring.automorphismUnitQuotient_mul_arg
        (K := K) A (sigma : ValuationSubring.decompositionGroup K A) }
  let S : Subgroup Lˣ := A.principalUnitGroup.comap qHom
  constructor
  · intro h
    exact h piUnit
  · intro hpiPrincipal y
    have hpiS : piUnit ∈ S := hpiPrincipal
    have hunit (z : A.unitGroup) : (z : Lˣ) ∈ S :=
      ValuationSubring.inertia_automorphismUnitQuotient_mem_principalUnitGroup_of_mem_unitGroup
        (K := K) A sigma z.property
    have hintegral (z : Lˣ) (hz : (z : L) ∈ A) : z ∈ S := by
      let r : A := ⟨(z : L), hz⟩
      have hr : r ≠ 0 := by
        intro hr0
        apply z.ne_zero
        exact congrArg (fun a : A => (a : L)) hr0
      rcases _root_.Valuation.exists_pow_Uniformizer
          (v := target.valuation) hr ⟨pi, hpi⟩ with ⟨n, unit, hfactor⟩
      let unitField : A.unitGroup := A.unitGroupMulEquiv.symm unit
      have hzfactor : z = piUnit ^ n * (unitField : Lˣ) := by
        apply Units.ext
        simpa [r, piUnit, unitField] using hfactor
      rw [hzfactor]
      exact S.mul_mem (S.pow_mem hpiS n) (hunit unitField)
    rcases A.mem_or_inv_mem (y : L) with hy | hy
    · exact hintegral y hy
    · have hyinv : y⁻¹ ∈ S := hintegral y⁻¹ (by simpa using hy)
      have hyS : y ∈ S := by simpa only [inv_inv] using S.inv_mem hyinv
      exact hyS

/-- The zeroth lower group is the inertia group for a finite separable
extension of complete DVFs, under the canonical identification of the
Galois and decomposition groups. -/
theorem mem_lowerRamificationGroup_zero_iff_completeDVF_inertiaGroup
    {K : Type w} [Field K] [Algebra K L]
    (base : CompleteDVF.{w, x} K) (target : CompleteDVF.{u, v} L)
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [base.valuation.HasExtension target.valuation]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{w, x, u, v, v}
        base.toDVF target.toDVF)
    (sigma : Gal(L/K)) :
    sigma ∈ Higher.lowerRamificationGroup
        (base := base.toDVF) (target := target.toDVF) huniq (0 : ℝ) ↔
      sigma ∈ CompleteDVF.inertiaGroup (base := base) (target := target) := by
  have hact (a : target.valuationSubring) :
      Higher.valuationSubringAutOfUniqueExtension
          (base := base.toDVF) (target := target.toDVF) huniq sigma a =
        (CompleteDVF.galEquivDecompositionGroup
          (base := base) (target := target) sigma) • a := by
    apply Subtype.ext
    rfl
  have hG0 :
      sigma ∈ Higher.lowerRamificationGroup
          (base := base.toDVF) (target := target.toDVF) huniq (0 : ℝ) ↔
        ∀ a : target.valuationSubring,
          Higher.valuationSubringAutOfUniqueExtension
              (base := base.toDVF) (target := target.toDVF) huniq sigma a - a ∈
            target.maximalIdeal := by
    simpa only [Nat.cast_zero, zero_add, pow_one] using
      (Higher.mem_lowerRamificationGroup_nat_iff
        (base := base.toDVF) (target := target.toDVF) huniq 0 sigma)
  rw [hG0, CompleteDVF.mem_inertiaGroup_iff
      (base := base) (target := target) sigma,
    ← CompleteDVF.maximalIdealInertia_eq_decompositionInertia
      (K := K) (target := target),
    AddSubgroup.mem_inertia]
  simp only [hact, Submodule.mem_toAddSubgroup]

/-- Under separable residue extension, the uniformizer quotient detects the
first lower ramification subgroup inside the zeroth one. -/
theorem mem_lowerRamificationGroup_one_of_uniformizerQuotient_mem
    {K : Type w} [Field K] [Algebra K L]
    {base : DVF.{w, x} K} {target : DVF.{u, v} L}
    [FiniteDimensional K L] [IsGalois K L]
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{w, x, u, v, v}
        base target)
    (pi : target.valuationSubring)
    (hpi : target.valuation.IsUniformizer (pi : L))
    (sigma : Gal(L/K))
    (hzero : sigma ∈ Higher.lowerRamificationGroup
      (base := base) (target := target) huniq (0 : ℝ))
    (hpiUnit : Higher.dvfUniformizerQuotientUnit
        (base := base) (target := target) huniq pi hpi sigma ∈
      Higher.dvfHigherPrincipalUnitGroup target 1) :
    sigma ∈ Higher.lowerRamificationGroup
      (base := base) (target := target) huniq (1 : ℝ) := by
  let sigmaZero : Higher.lowerRamificationGroup
      (base := base) (target := target) huniq ((0 : ℕ) : ℝ) :=
    ⟨sigma, by simpa only [Nat.cast_zero] using hzero⟩
  have hgraded :
      Higher.uniformizerGradedHom
          (base := base) (target := target) huniq pi hpi 0
          (QuotientGroup.mk' _ sigmaZero) = 1 :=
    (Higher.uniformizerGradedHom_mk_eq_one_iff
      (base := base) (target := target) huniq pi hpi 0 sigmaZero).2
        (by simpa only [zero_add] using hpiUnit)
  have hinj := Higher.uniformizerGradedHom_injective_of_residue_isSeparable
    (base := base) (target := target) huniq pi hpi 0
  have hone :
      (QuotientGroup.mk' _ sigmaZero :
        Higher.lowerRamificationGradedPiece
          (base := base) (target := target) huniq 0) = 1 := by
    apply hinj
    simpa using hgraded
  have hnext :=
    (QuotientGroup.eq_one_iff
      (N := (Higher.lowerRamificationGroup
          (base := base) (target := target) huniq ((0 + 1 : ℕ) : ℝ)).subgroupOf
        (Higher.lowerRamificationGroup
          (base := base) (target := target) huniq ((0 : ℕ) : ℝ)))
      sigmaZero).1 hone
  change sigma ∈ Higher.lowerRamificationGroup
    (base := base) (target := target) huniq ((0 + 1 : ℕ) : ℝ) at hnext
  simpa only [zero_add, Nat.cast_one] using hnext

/-- For a finite Galois extension of complete DVFs with separable residue
extension, the first lower ramification group is Hilbert's ramification
group, transported from the decomposition group to the full Galois group. -/
theorem lowerRamificationGroup_one_eq_hilbertRamificationGroup
    {K : Type w} [Field K] [Algebra K L]
    (base : CompleteDVF.{w, x} K) (target : CompleteDVF.{u, v} L)
    [FiniteDimensional K L] [IsGalois K L] [Algebra.IsSeparable K L]
    [base.valuation.HasExtension target.valuation]
    [Algebra.IsSeparable base.residueField target.residueField]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{w, x, u, v, v}
        base.toDVF target.toDVF) :
    Higher.lowerRamificationGroup
        (base := base.toDVF) (target := target.toDVF) huniq (1 : ℝ) =
      Subgroup.comap
        (CompleteDVF.galEquivDecompositionGroup
          (base := base) (target := target)).toMonoidHom
        (ValuationSubring.ramificationGroupInDecomposition K
          target.valuation.valuationSubring) := by
  let A := target.valuation.valuationSubring
  obtain ⟨pi, hpi⟩ := target.exists_uniformizer
  ext sigma
  let dSigma : ValuationSubring.decompositionGroup K A :=
    CompleteDVF.galEquivDecompositionGroup
      (base := base) (target := target) sigma
  change sigma ∈ Higher.lowerRamificationGroup
      (base := base.toDVF) (target := target.toDVF) huniq (1 : ℝ) ↔
    dSigma ∈ ValuationSubring.ramificationGroupInDecomposition K A
  rw [ValuationSubring.mem_ramificationGroupInDecomposition_iff]
  constructor
  · intro hOne
    have hZero : sigma ∈ Higher.lowerRamificationGroup
        (base := base.toDVF) (target := target.toDVF) huniq (0 : ℝ) :=
      (Higher.lowerRamificationGroup_antitone
        (base := base.toDVF) (target := target.toDVF) huniq
        (show (0 : ℝ) ≤ 1 by norm_num)) hOne
    have hInertia : dSigma ∈ ValuationSubring.inertiaGroup K A :=
      (CompleteDVF.mem_inertiaGroup_iff
        (base := base) (target := target) sigma).mp
        ((mem_lowerRamificationGroup_zero_iff_completeDVF_inertiaGroup
          (base := base) (target := target) huniq sigma).mp hZero)
    let iSigma : ValuationSubring.inertiaGroup K A := ⟨dSigma, hInertia⟩
    have hUone : Higher.dvfUniformizerQuotientUnit
        (base := base.toDVF) (target := target.toDVF) huniq pi hpi sigma ∈
        Higher.dvfHigherPrincipalUnitGroup target.toDVF 1 :=
      Higher.dvfUniformizerQuotientUnit_mem_of_mem_lowerRamificationGroup
        (base := base.toDVF) (target := target.toDVF) huniq hpi
        (by simpa only [Nat.cast_one] using hOne)
    have hPiPrincipal :
        ValuationSubring.automorphismUnitQuotient K A dSigma
          (Units.mk0 (pi : L) hpi.ne_zero) ∈ A.principalUnitGroup := by
      rw [← coe_dvfUniformizerQuotientUnit_eq_automorphismUnitQuotient
        (base := base.toDVF) (target := target.toDVF) huniq pi hpi dSigma]
      exact (mem_dvfHigherPrincipalUnitGroup_one_iff_principalUnitGroup
        target.toDVF _).mp (by simpa [dSigma] using hUone)
    exact (inertia_forall_automorphismUnitQuotient_mem_principal_iff_uniformizer
      (K := K) target.toDVF pi hpi iSigma).mpr hPiPrincipal
  · intro hAll
    have hInertia : dSigma ∈ ValuationSubring.inertiaGroup K A :=
      ValuationSubring.ramificationCondition_mem_inertiaGroup
        (K := K) A dSigma hAll
    have hZero : sigma ∈ Higher.lowerRamificationGroup
        (base := base.toDVF) (target := target.toDVF) huniq (0 : ℝ) :=
      (mem_lowerRamificationGroup_zero_iff_completeDVF_inertiaGroup
        (base := base) (target := target) huniq sigma).mpr
        ((CompleteDVF.mem_inertiaGroup_iff
          (base := base) (target := target) sigma).mpr hInertia)
    have hPiPrincipal :
        ((A.unitGroupMulEquiv.symm
          (Higher.dvfUniformizerQuotientUnit
            (base := base.toDVF) (target := target.toDVF)
            huniq pi hpi (dSigma : Gal(L/K))) : A.unitGroup) : Lˣ) ∈
          A.principalUnitGroup := by
      rw [coe_dvfUniformizerQuotientUnit_eq_automorphismUnitQuotient
        (base := base.toDVF) (target := target.toDVF) huniq pi hpi dSigma]
      exact hAll (Units.mk0 (pi : L) hpi.ne_zero)
    have hUone : Higher.dvfUniformizerQuotientUnit
        (base := base.toDVF) (target := target.toDVF) huniq pi hpi sigma ∈
        Higher.dvfHigherPrincipalUnitGroup target.toDVF 1 := by
      have h := (mem_dvfHigherPrincipalUnitGroup_one_iff_principalUnitGroup
        target.toDVF _).mpr hPiPrincipal
      simpa [dSigma] using h
    exact mem_lowerRamificationGroup_one_of_uniformizerQuotient_mem
      (base := base.toDVF) (target := target.toDVF)
      huniq pi hpi sigma hZero hUone

end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.LocalField.FirstRamificationComparison
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The first lower ramification group of a local field extension

The canonical complete-DVF valuation on a finite local extension specializes
the general comparison between the first lower group and Hilbert's
ramification group. The latter is transported from the decomposition group
back to the full Galois group.
-/

noncomputable section

open scoped ValuativeRel
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

namespace RamificationTheory.LocalField

open LocalFieldTheory

/-- The first lower group of the chosen local extension is Hilbert's
ramification group for its canonical valuation ring. -/
theorem localLowerRamificationGroup_one_eq_hilbertRamificationGroup
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    localLowerRamificationGroup K L 1 =
      Subgroup.comap
        (RamificationTheory.HilbertRamification.CompleteDVF.galEquivDecompositionGroup
          (base := localCompleteDVF K)
          (target := chosenLocalExtensionCompleteDVF K L)).toMonoidHom
        (RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroupInDecomposition K
          (chosenLocalExtensionCompleteDVF K L).valuation.valuationSubring) := by
  let base := localCompleteDVF K
  let target := chosenLocalExtensionCompleteDVF K L
  let : base.valuation.HasExtension target.valuation :=
    chosenLocalExtensionCompleteDVF_hasExtension K L
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : FiniteDimensional base.residueField target.residueField :=
    residueField_finiteDimensional_of_moduleFinite base target
  let : Finite base.residueField := by
    change Finite 𝓀[K]
    infer_instance
  let : Algebra.IsAlgebraic base.residueField target.residueField :=
    Algebra.IsAlgebraic.of_finite _ _
  let : Algebra.IsSeparable base.residueField target.residueField :=
    inferInstance
  exact RamificationTheory.HilbertRamification.lowerRamificationGroup_one_eq_hilbertRamificationGroup
    base target (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K L)

/-- Triviality of the first lower group is exactly triviality of Hilbert's
ramification group; the two transports above are both injective. -/
theorem localLowerRamificationGroup_one_eq_bot_iff_hilbertRamificationGroup_eq_bot
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    localLowerRamificationGroup K L 1 = ⊥ ↔
      RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroup K
        (chosenLocalExtensionCompleteDVF K L).valuation.valuationSubring = ⊥ := by
  let A := (chosenLocalExtensionCompleteDVF K L).valuation.valuationSubring
  let e := RamificationTheory.HilbertRamification.CompleteDVF.galEquivDecompositionGroup
    (base := localCompleteDVF K) (target := chosenLocalExtensionCompleteDVF K L)
  let H := RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroup K A
  let f := (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K A).subtype
  rw [localLowerRamificationGroup_one_eq_hilbertRamificationGroup]
  change (H.map f).comap e.toMonoidHom = ⊥ ↔ H = ⊥
  have hrecover :
      ((H.map f).comap e.toMonoidHom).map e.toMonoidHom = H.map f :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective (H.map f)
  calc
    (H.map f).comap e.toMonoidHom = ⊥ ↔
        ((H.map f).comap e.toMonoidHom).map e.toMonoidHom = ⊥ :=
      (Subgroup.map_eq_bot_iff_of_injective
        (H := (H.map f).comap e.toMonoidHom)
        (f := e.toMonoidHom) e.injective).symm
    _ ↔ H.map f = ⊥ := by rw [hrecover]
    _ ↔ H = ⊥ :=
      Subgroup.map_eq_bot_iff_of_injective (H := H) (f := f) (by
        intro x y hxy
        exact Subtype.ext hxy)

end RamificationTheory.LocalField

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.InertiaRamificationCard
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Inertia cardinality and the ramification index

For a finite Galois extension of complete discrete valuation fields, the
decomposition-side inertia subgroup has cardinality equal to the canonical
ramification index.
-/

noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification.CompleteDVF

open ValuationTheory.DiscreteValuationField

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable [FiniteDimensional K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

/-- In a finite Galois extension of complete discrete valued fields, the
decomposition-side inertia subgroup has cardinality equal to the canonical
ramification index. -/
theorem natCard_decompositionInertiaSubgroup_eq_ramificationIndex
    [IsGalois K L]
    [Algebra.IsSeparable
      (base.valuationSubring ⧸ base.maximalIdeal)
      (target.valuationSubring ⧸ target.maximalIdeal)] :
    Nat.card (target.valuation.valuationSubring.inertiaSubgroup K) =
      ValuedExtension.ramificationIndex base.toDVF target.toDVF := by
  let : IsScalarTower base.valuationSubring target.valuationSubring L :=
    Valuation.valuationSubring_isScalarTower_of_hasExtension
      base.valuation target.valuation
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      base target
  let : MulSemiringAction (L ≃ₐ[K] L) target.valuationSubring := by
    change MulSemiringAction (L ≃ₐ[K] L) target.valuation.valuationSubring
    exact MulSemiringAction.compHom (R := target.valuation.valuationSubring)
      (galEquivDecompositionGroup
        (base := base) (target := target)).toMonoidHom
  let : SMulDistribClass (L ≃ₐ[K] L) target.valuationSubring L :=
    { smul_distrib_smul := by
        intro sigma r z
        change sigma ((r : L) * z) = sigma (r : L) * sigma z
        rw [map_mul] }
  let : IsGaloisGroup (L ≃ₐ[K] L)
      base.valuationSubring target.valuationSubring :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L)
      base.valuationSubring target.valuationSubring K L
  have hIdealInertia :
      target.maximalIdeal.toAddSubgroup.inertia (L ≃ₐ[K] L) =
        inertiaGroup (K := K) (base := base) (target := target) := by
    ext sigma
    rw [mem_inertiaGroup_iff]
    rw [← maximalIdealInertia_eq_decompositionInertia
      (K := K) (target := target)]
    rfl
  have hFullCard :
      Nat.card (inertiaGroup (K := K) (base := base) (target := target)) =
        ValuedExtension.ramificationIndex base.toDVF target.toDVF := by
    rw [← hIdealInertia]
    exact
      ValuedExtension.card_inertia_eq_ramificationIndex_of_finite_separable
        base target (L ≃ₐ[K] L)
  have hMap :=
    inertiaGroup_map_galEquivDecompositionGroup
      (K := K) (base := base) (target := target)
  calc
    Nat.card (target.valuation.valuationSubring.inertiaSubgroup K) =
        Nat.card
          (Subgroup.map
            (galEquivDecompositionGroup
              (base := base) (target := target)).toMonoidHom
            (inertiaGroup (K := K) (base := base) (target := target))) := by
      rw [hMap]
    _ = Nat.card
        (inertiaGroup (K := K) (base := base) (target := target)) :=
      Subgroup.card_map_of_injective
        (galEquivDecompositionGroup
          (base := base) (target := target)).injective
    _ = ValuedExtension.ramificationIndex base.toDVF target.toDVF := hFullCard

end RamificationTheory.HilbertRamification.CompleteDVF

end

end

-- Begin source: ValuedFieldTheory.Ramification.LocalField.InertiaCard
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Inertia order and ramification index for a chosen local extension

The residue field of a nonarchimedean local field is finite.  A finite
extension of its chosen complete discrete valuation has finite-dimensional
residue field, hence a separable residue extension.  This supplies the
residue-separability hypothesis of the general inertia-cardinality theorem.
-/

noncomputable section

open scoped ValuativeRel
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

namespace RamificationTheory.LocalField

open LocalFieldTheory
open RamificationTheory.HilbertRamification.CompleteDVF

/-- The inertia group of the chosen valuation ring has order equal to the
ramification index of the chosen finite Galois local extension. -/
theorem chosenLocalExtension_inertia_card_eq_ramificationIndex
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Nat.card
        ((chosenLocalExtensionCompleteDVF K L).valuation.valuationSubring.inertiaSubgroup K) =
      ramificationIndex (localCompleteDVF K).toDVF
        (chosenLocalExtensionCompleteDVF K L).toDVF := by
  let base := localCompleteDVF K
  let target := chosenLocalExtensionCompleteDVF K L
  let : base.valuation.HasExtension target.valuation :=
    chosenLocalExtensionCompleteDVF_hasExtension K L
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base target
  let : FiniteDimensional base.residueField target.residueField :=
    residueField_finiteDimensional_of_moduleFinite base target
  let : Finite base.residueField := by
    change Finite 𝓀[K]
    infer_instance
  let : Algebra.IsAlgebraic base.residueField target.residueField :=
    Algebra.IsAlgebraic.of_finite _ _
  let : Algebra.IsSeparable base.residueField target.residueField :=
    inferInstance
  let : Algebra.IsSeparable
      (base.valuationSubring ⧸ base.maximalIdeal)
      (target.valuationSubring ⧸ target.maximalIdeal) := by
    change Algebra.IsSeparable base.residueField target.residueField
    infer_instance
  exact natCard_decompositionInertiaSubgroup_eq_ramificationIndex base target

end RamificationTheory.LocalField

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.FixedFieldUnramified
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Global cyclotomic inertia argument: the inertia-generated fixed field is unramified

This file records the ramification-theoretic step in the proof of the global
Kronecker--Weber theorem.  If a subgroup of a finite Galois group contains
the inertia group at every prime of the top field, then its fixed field is
unramified at every finite prime.
-/

noncomputable section

namespace HilbertRamification.Dedekind

open NumberField
open scoped NumberField

attribute [local instance] Ideal.Quotient.field

variable {G M : Type*}
variable [Group G]
variable [Field M] [NumberField M]
variable [MulSemiringAction G M]
variable [IsGaloisGroup G ℚ M]

/-- Fixed-field unramifiedness from the global cyclotomic inertia argument.

If `H` contains every inertia group of `M / ℚ`, then every finite prime of
the fixed field `Mᴴ` is unramified over `ℤ`.  For a prime `P` of the fixed
field, choose a prime `Q` of `M` above it.  The inertia group of `Q` for
`M / Mᴴ` has the same cardinality as the inertia group for `M / ℚ`, because
the latter is contained in `H`.  prime-decomposition theory identifies these cardinalities
with the two upper ramification indices.  Multiplicativity of ramification
indices in the tower then forces the lower ramification index to be one. -/
theorem fixedFieldOfSubgroup_forall_isUnramifiedAt_of_inertiaGroup_le
    (H : Subgroup G)
    (hI : ∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.IsMaximal],
      inertiaGroup Q G ≤ H) :
    ∀ (P : Ideal
        (𝓞 (fixedFieldOfSubgroup (K := ℚ) (L := M) G H)))
      [P.IsPrime],
      Algebra.IsUnramifiedAt ℤ P := by
  intro P _
  let F : IntermediateField ℚ M :=
    fixedFieldOfSubgroup (K := ℚ) (L := M) G H
  change Algebra.IsUnramifiedAt ℤ (show Ideal (𝓞 F) from P)
  let : Finite G := IsGaloisGroup.finite G ℚ M
  let : IsGaloisGroup H F M := by
    dsimp only [F, fixedFieldOfSubgroup]
    infer_instance
  let : IsGaloisGroup H (𝓞 F) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing H (𝓞 F) (𝓞 M) F M
  by_cases hP0 : P = ⊥
  · subst P
    rw [← not_dvd_differentIdeal_iff]
    simp_rw [← Ideal.zero_eq_bot, zero_dvd_iff]
    simpa only [Submodule.zero_eq_bot] using
      (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  let : P.IsMaximal :=
    (inferInstance : P.IsPrime).isMaximal hP0
  obtain ⟨⟨Q, hQprime, hQP⟩⟩ :=
    P.nonempty_primesOver (S := 𝓞 M)
  let : Q.IsPrime := hQprime
  let : Q.LiesOver P := hQP
  have hQ0 : Q ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot hP0 Q
  let : Q.IsMaximal :=
    (inferInstance : Q.IsPrime).isMaximal hQ0

  let p : Ideal ℤ := P.under ℤ
  let : p.IsPrime := inferInstance
  let : P.LiesOver p := ⟨rfl⟩
  let : Q.LiesOver p := Ideal.LiesOver.trans Q P p
  have hp0 : p ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := p) inferInstance Int.not_isField

  let : Module.Finite (𝓞 F) (𝓞 M) :=
    ringOfIntegers_moduleFinite (K := F) (L := M)
  let : Finite (ℤ ⧸ p) :=
    Ring.HasFiniteQuotients.finiteQuotient hp0
  let : PerfectField (ℤ ⧸ p) := PerfectField.ofFinite
  let : Algebra.IsSeparable (ℤ ⧸ p) ((𝓞 M) ⧸ Q) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  let : Finite ((𝓞 F) ⧸ P) :=
    inferInstance
  let : PerfectField ((𝓞 F) ⧸ P) := PerfectField.ofFinite
  let : Algebra.IsSeparable ((𝓞 F) ⧸ P) ((𝓞 M) ⧸ Q) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField

  have hIH :
      inertiaGroup Q H = (inertiaGroup Q G).subgroupOf H := by
    ext σ
    rfl
  have hcard :
      Nat.card (inertiaGroup Q H) = Nat.card (inertiaGroup Q G) := by
    rw [hIH]
    exact Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (hI Q)).toEquiv

  have hcard_base :
      Nat.card (inertiaGroup Q G) =
        Q.ramificationIdx ℤ :=
    inertia_card_eq_ramificationIdx
      (A := ℤ) (B := 𝓞 M) p Q G hp0
  have hcard_relative :
      Nat.card (inertiaGroup Q H) =
        Q.ramificationIdx (𝓞 F) :=
    inertia_card_eq_ramificationIdx
      (A := 𝓞 F) (B := 𝓞 M) P Q H hP0
  have heq :
      Q.ramificationIdx ℤ = Q.ramificationIdx (𝓞 F) := by
    exact hcard_base.symm.trans (hcard.symm.trans hcard_relative)

  have htower :
      Q.ramificationIdx ℤ =
        P.ramificationIdx ℤ * Q.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (R := ℤ) P Q
  have hrelative0 :
      Q.ramificationIdx (𝓞 F) ≠ 0 :=
    (Ideal.ramificationIdx_pos (R := 𝓞 F) (q := Q)).ne'
  have hlower :
      P.ramificationIdx ℤ = 1 := by
    apply Eq.symm
    apply Nat.mul_right_cancel (Nat.pos_of_ne_zero hrelative0)
    calc
      1 * Q.ramificationIdx (𝓞 F) =
          Q.ramificationIdx (𝓞 F) := by simp
      _ = Q.ramificationIdx ℤ := heq.symm
      _ = P.ramificationIdx ℤ * Q.ramificationIdx (𝓞 F) := htower
  exact
    (Ideal.ramificationIdx_eq_one_iff
      (R := ℤ) (S := 𝓞 F) (q := P)).1 hlower

end HilbertRamification.Dedekind

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.InertiaRestrictionCard
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Cardinality under inertia scalar restriction

This is the finite-cardinality consequence of the inertia-subgroup cardinality formula used when
the base completion is identified with a concrete local field.
-/

noncomputable section

universe u v w

namespace HilbertRamification
namespace ValuationSubring

open RamificationTheory.HilbertRamification.ValuationSubring

variable {K : Type u} {M : Type v} {L : Type w}
variable [Field K] [Field M] [Field L]
variable [Algebra K M] [Algebra M L] [Algebra K L]
variable [IsScalarTower K M L]

/-- Restriction of scalars embeds the inertia group over an intermediate
base into the inertia group over the smaller base. -/
theorem inertiaGroupRestrictScalars_injective
    (A : _root_.ValuationSubring L) :
    Function.Injective
      (inertiaGroupRestrictScalars (K := K) (M := M) A) := by
  intro σ τ hστ
  apply Subtype.ext
  apply Subtype.ext
  apply decompositionGroupRestriction_restrictAutomorphismScalars_injective
    (K := K) (M := M) (L := L)
  simpa [inertiaGroupRestrictScalars, decompositionGroupRestrictScalars] using
    congrArg
      (fun ρ : inertiaGroup K A ↦
        (((ρ : decompositionGroup K A) : L ≃ₐ[K] L))) hστ

/-- The inertia cardinality cannot increase when restricting scalars from
an intermediate base field. -/
theorem natCard_inertiaGroup_le_restrictScalars
    [FiniteDimensional K L]
    (A : _root_.ValuationSubring L) :
    Nat.card (inertiaGroup M A) ≤ Nat.card (inertiaGroup K A) := by
  let : Finite (L ≃ₐ[K] L) := inferInstance
  let : Finite (decompositionGroup K A) := inferInstance
  let : Finite (inertiaGroup K A) := inferInstance
  exact Nat.card_le_card_of_injective
    (inertiaGroupRestrictScalars (K := K) (M := M) A)
    (inertiaGroupRestrictScalars_injective (K := K) (M := M) A)

end ValuationSubring
end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.InertiaCardinality
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The finite-group count in the global cyclotomic inertia argument

The global Kronecker--Weber proof generates the full Galois group by the
inertia groups at the finitely many ramified primes.  Since the group is
abelian, the cardinality of the subgroup that they generate is at most the
product of their cardinalities.  This file isolates that elementary count
from the arithmetic part of the proof.
-/

noncomputable section

namespace RamificationTheory

open scoped BigOperators

variable {G ι : Type*} [CommGroup G] [Finite G]

/-- In a finite abelian group, the supremum of two subgroups has cardinality
at most the product of their cardinalities. -/
theorem natCard_sup_le_mul_natCard (H J : Subgroup G) :
    Nat.card ↥(H ⊔ J : Subgroup G) ≤ Nat.card H * Nat.card J := by
  let : Finite H := Finite.of_injective (fun x : H ↦ (x : G))
    (fun _ _ h ↦ Subtype.ext h)
  let : Finite J := Finite.of_injective (fun x : J ↦ (x : G))
    (fun _ _ h ↦ Subtype.ext h)
  let : Fintype H := Fintype.ofFinite H
  let : Fintype J := Fintype.ofFinite J
  let f : H × J → ↥(H ⊔ J : Subgroup G) := fun x ↦
    ⟨x.1.1 * x.2.1, (H ⊔ J).mul_mem (show x.1.1 ∈ H ⊔ J from
      (show H ≤ H ⊔ J from le_sup_left) x.1.2)
      (show x.2.1 ∈ H ⊔ J from
        (show J ≤ H ⊔ J from le_sup_right) x.2.2)⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rcases Subgroup.mem_sup.mp hx with ⟨h, hh, j, hj, rfl⟩
    exact ⟨(⟨h, hh⟩, ⟨j, hj⟩), rfl⟩
  simpa [Nat.card_prod] using Nat.card_le_card_of_surjective f hf

/-- Finite-family form of the inertia-group cardinality bound used in the
proof of the global cyclotomic inertia argument. -/
theorem natCard_finsetSup_le_prod_natCard
    (s : Finset ι) (I : ι → Subgroup G) :
    Nat.card ↥(s.sup I : Subgroup G) ≤ ∏ i ∈ s, Nat.card (I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sup_insert, Finset.prod_insert ha]
      exact (natCard_sup_le_mul_natCard (I a) (s.sup I)).trans
        (Nat.mul_le_mul_left _ ih)

end RamificationTheory

end

end
