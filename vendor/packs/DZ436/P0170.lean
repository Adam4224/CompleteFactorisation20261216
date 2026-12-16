-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0115
public import DZ436.P0009
public import Mathlib.FieldTheory.Galois.Profinite
public import DZ436.P0052
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0128
public import DZ436.P0133
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Iterate
public import DZ436.P0061

@[expose] public section

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.HerbrandFunction
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Herbrand functions for a general discretely valued field

This file attaches the group-theoretic Herbrand functions directly to the
real lower ramification groups of `RealLowerGroups`.  The only valued-field
input is the stated unique-extension hypothesis that the chosen valuation on the top
field is the unique extension of the base valuation.  In particular, none of
the definitions or elementary inverse-function facts below assumes that either
field is complete.
-/

noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField
namespace Higher


variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]

/-- The integral levels of the real lower-ramification groups, packaged as a
`AntitoneNormalSubgroupFiltration`.  This is the general-DVF replacement for the
complete-only `toLowerRamificationFiltration`. -/
def lowerRamificationFiltrationOfUniqueExtension
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) :
    RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration Gal(L/K) where
  lower n := lowerRamificationGroup
    (base := base) (target := target) huniq (n : ℝ)
  lower_normal n := lowerRamificationGroup_normal
    (base := base) (target := target) huniq (n : ℝ)
  antitone := by
    intro m n hmn
    apply lowerRamificationGroup_antitone
      (base := base) (target := target) huniq
    exact_mod_cast hmn

/-- States the theorem `lowerRamificationFiltrationOfUniqueExtension_lower`. -/
@[simp] theorem lowerRamificationFiltrationOfUniqueExtension_lower
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (n : ℕ) :
    (lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq).lower n =
      lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ) :=
  rfl

variable [FiniteDimensional K L]

noncomputable local instance generalDVFGalFintype : Fintype Gal(L/K) :=
  Fintype.ofFinite Gal(L/K)

/-- The Herbrand-function sum formula, defined under the stated unique-extension and separable-residue assumptions:
the Herbrand function attached to the actual lower groups. -/
noncomputable def herbrandFunctionOfUniqueExtension
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) (s : ℝ) : ℝ :=
  RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction
    (lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq) s

/-- The inverse Herbrand function in the general-DVF setting. -/
noncomputable def inverseHerbrandFunctionOfUniqueExtension
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) (t : ℝ) : ℝ :=
  RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction
    (lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq) t

omit [FiniteDimensional K L] in
/-- States the theorem `herbrandFunctionOfUniqueExtension_apply`. -/
@[simp] theorem herbrandFunctionOfUniqueExtension_apply
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) (s : ℝ) :
    herbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq s =
      RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction
        (lowerRamificationFiltrationOfUniqueExtension
          (base := base) (target := target) huniq) s :=
  rfl

omit [FiniteDimensional K L] in
/-- States the theorem `inverseHerbrandFunctionOfUniqueExtension_apply`. -/
@[simp] theorem inverseHerbrandFunctionOfUniqueExtension_apply
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) (t : ℝ) :
    inverseHerbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq t =
      RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction
        (lowerRamificationFiltrationOfUniqueExtension
          (base := base) (target := target) huniq) t :=
  rfl

/-- States the theorem `herbrandFunctionOfUniqueExtension_psi`. -/
@[simp] theorem herbrandFunctionOfUniqueExtension_psi
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) (t : ℝ) :
    herbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq
        (inverseHerbrandFunctionOfUniqueExtension
          (base := base) (target := target) huniq t) = t :=
  RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_inverseHerbrandFunction
    (lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq) t

/-- States the theorem `inverseHerbrandFunctionOfUniqueExtension_eta`. -/
@[simp] theorem inverseHerbrandFunctionOfUniqueExtension_eta
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) (s : ℝ) :
    inverseHerbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq
        (herbrandFunctionOfUniqueExtension
          (base := base) (target := target) huniq s) = s :=
  RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction_herbrandFunction
    (lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq) s

/-- States the theorem `herbrandFunctionOfUniqueExtension_strictMono`. -/
theorem herbrandFunctionOfUniqueExtension_strictMono
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) :
    StrictMono (herbrandFunctionOfUniqueExtension
      (base := base) (target := target) huniq) :=
  RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_strictMono
    (lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq)

/-- States the theorem `inverseHerbrandFunctionOfUniqueExtension_strictMono`. -/
theorem inverseHerbrandFunctionOfUniqueExtension_strictMono
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) :
    StrictMono (inverseHerbrandFunctionOfUniqueExtension
      (base := base) (target := target) huniq) :=
  RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction_strictMono
    (lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq)

/-- The upper ramification group defined through the inverse Herbrand function
under the noncomplete standing assumptions: `G^t = G_{psi(t)}`. -/
def upperRamificationGroupOfUniqueExtension
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) (t : ℝ) : Subgroup Gal(L/K) :=
  lowerRamificationGroup
    (base := base) (target := target) huniq
    (inverseHerbrandFunctionOfUniqueExtension
      (base := base) (target := target) huniq t)

/-- States the theorem `upperRamificationGroupOfUniqueExtension_herbrandFunction`. -/
@[simp] theorem upperRamificationGroupOfUniqueExtension_herbrandFunction
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) (s : ℝ) :
    upperRamificationGroupOfUniqueExtension
        (base := base) (target := target) huniq
        (herbrandFunctionOfUniqueExtension
          (base := base) (target := target) huniq s) =
      lowerRamificationGroup
        (base := base) (target := target) huniq s := by
  exact congrArg
    (lowerRamificationGroup (base := base) (target := target) huniq)
    (inverseHerbrandFunctionOfUniqueExtension_eta
      (base := base) (target := target) huniq s)

/-- States the theorem `inverseHerbrandFunctionOfUniqueExtension_ge_neg_one_iff`. -/
theorem inverseHerbrandFunctionOfUniqueExtension_ge_neg_one_iff
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
      base target) {t : ℝ} :
    -1 ≤ inverseHerbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq t ↔ -1 ≤ t :=
  RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction_mem_Ici_neg_one_iff
    (lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq)

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.FiniteGaloisLevel
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Chosen integral-closure ramification filtrations at finite Galois levels

For a complete discretely valued field `K` and a finite Galois intermediate
field `E` of an algebraic closure, an existence theorem for the integral
closure of the valuation ring of `K` supplies complete-DVF structures on
`E`.  This file makes one noncomputable choice of such data.  Completeness
then gives uniqueness of the extended valuation, so real lower groups and
Herbrand upper groups can be formed without asking a caller to provide a
filtration. Choice independence is proved in the companion module.
-/

noncomputable section

universe u v y

namespace RamificationTheory.HilbertRamification.FiniteGaloisLevel

open ValuationTheory
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} [Field K]

 theorem chosenIntegralClosureData_exists
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    ∃ target : CompleteDVF.{u, 0} E,
      ∃ hExt : base.valuation.HasExtension target.valuation,
        letI : base.valuation.HasExtension target.valuation := hExt
        IsIntegralClosure target.valuationSubring
          base.valuationSubring E ∧
          degree base.toDVF target.toDVF =
            ramificationIndex base.toDVF target.toDVF *
              residueDegree base.toDVF target.toDVF :=
  exists_integralClosure_standard_fundamental_identity
    (K := K) (L := E) base

/-- A complete-DVF structure on a finite Galois level, chosen from the
integral-closure existence theorem. -/
noncomputable def chosenIntegralClosureTarget
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    CompleteDVF.{u, 0} E :=
  Classical.choose (chosenIntegralClosureData_exists base E)

/-- The valuation on `chosenIntegralClosureTarget` extends the valuation on the base
complete DVF. -/
theorem chosenIntegralClosureTargetHasExtension
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    base.valuation.HasExtension (chosenIntegralClosureTarget base E).valuation :=
  Classical.choose (Classical.choose_spec (chosenIntegralClosureData_exists base E))

/-- Provides the instance `instChosenIntegralClosureTargetHasExtension`. -/
noncomputable instance instChosenIntegralClosureTargetHasExtension
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    base.valuation.HasExtension (chosenIntegralClosureTarget base E).valuation :=
  chosenIntegralClosureTargetHasExtension base E

/-- The valuation ring of the chosen finite-level target is the integral
closure of the base valuation ring. -/
theorem chosenIntegralClosureTarget_isIntegralClosure
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    IsIntegralClosure (chosenIntegralClosureTarget base E).valuationSubring
      base.valuationSubring E :=
  (Classical.choose_spec
    (Classical.choose_spec (chosenIntegralClosureData_exists base E))).1

/-- The chosen target satisfies the fundamental equality; no auxiliary
extension marker is selected. -/
theorem chosenIntegralClosureTarget_isDefectless
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    IsDefectless base.toDVF (chosenIntegralClosureTarget base E).toDVF :=
  (Classical.choose_spec
    (Classical.choose_spec (chosenIntegralClosureData_exists base E))).2

/-- Uniqueness of the extended valuation at a finite Galois level, in the
complete-DVF formulation. -/
theorem chosenIntegralClosureTarget_hasUniqueValuationExtension
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    ValuedExtension.HasUniqueValuationExtension.{u, v, u, 0, y}
      (base := base) (target := chosenIntegralClosureTarget base E) :=
  hasUniqueValuationExtension_of_finite_separable
    base (chosenIntegralClosureTarget base E)

/-- Uniqueness after forgetting completeness, in the precise universe needed
by the real lower ramification groups. -/
theorem chosenIntegralClosureTarget_hasUniqueDVFValuationExtension
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, u, 0, y}
      base.toDVF (chosenIntegralClosureTarget base E).toDVF :=
  chosenIntegralClosureTarget_hasUniqueValuationExtension base E

/-- The finite-level lower ramification filtration attached to the chosen
integral-closure valuation. -/
noncomputable def chosenLowerRamificationFiltration
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration
      Gal(E / K) :=
  Higher.lowerRamificationFiltrationOfUniqueExtension
    (base := base.toDVF) (target := (chosenIntegralClosureTarget base E).toDVF)
    (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E)

/-- The finite-level real upper ramification filtration attached to the chosen
integral-closure valuation. -/
noncomputable def chosenUpperRamificationFiltration
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K)) :
    ℝ → Subgroup Gal(E / K) := fun t =>
  Higher.upperRamificationGroupOfUniqueExtension
    (base := base.toDVF) (target := (chosenIntegralClosureTarget base E).toDVF)
    (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E) t

/-- The chosen upper ramification group at a real index. -/
noncomputable abbrev chosenUpperRamificationGroup
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (t : ℝ) : Subgroup Gal(E / K) :=
  chosenUpperRamificationFiltration base E t

/-- States the theorem `chosenUpperRamificationFiltration_apply`. -/
@[simp]
theorem chosenUpperRamificationFiltration_apply
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (t : ℝ) :
    chosenUpperRamificationFiltration base E t =
      Higher.upperRamificationGroupOfUniqueExtension
        (base := base.toDVF) (target := (chosenIntegralClosureTarget base E).toDVF)
        (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E) t :=
  rfl

/-- States the theorem `chosenLowerRamificationGroup_normal`. -/
theorem chosenLowerRamificationGroup_normal
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (n : ℕ) :
    ((chosenLowerRamificationFiltration base E).lower n).Normal :=
  (chosenLowerRamificationFiltration base E).lower_normal n

/-- Every chosen finite-level integral lower ramification group is closed. -/
theorem chosenLowerRamificationGroup_isClosed
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (n : ℕ) :
    IsClosed
      ((chosenLowerRamificationFiltration base E).lower n : Set Gal(E / K)) :=
  ((chosenLowerRamificationFiltration base E).lower n : Set Gal(E / K)).toFinite.isClosed

/-- States the theorem `chosenUpperRamificationGroup_normal`. -/
theorem chosenUpperRamificationGroup_normal
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (t : ℝ) :
    (chosenUpperRamificationGroup base E t).Normal := by
  exact Higher.lowerRamificationGroup_normal
    (base := base.toDVF) (target := (chosenIntegralClosureTarget base E).toDVF)
    (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E)
    (Higher.inverseHerbrandFunctionOfUniqueExtension
      (base := base.toDVF) (target := (chosenIntegralClosureTarget base E).toDVF)
      (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E) t)

/-- Every chosen finite-level upper ramification group is closed. -/
theorem chosenUpperRamificationGroup_isClosed
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (t : ℝ) :
    IsClosed (chosenUpperRamificationGroup base E t : Set Gal(E / K)) :=
  (chosenUpperRamificationGroup base E t : Set Gal(E / K)).toFinite.isClosed

end RamificationTheory.HilbertRamification.FiniteGaloisLevel

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.RamificationNumberFormula
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Herbrand-function sum formula for a general discretely valued field

This is the field-facing, noncomplete form of
the Herbrand-function sum formula.  The monogenic integral-generator theorem
supplies the generator hidden inside
`intrinsicRamificationNumberOfUniqueExtension`; the public endpoint therefore
uses exactly the canonical standing hypotheses and has no generator parameter.
-/

noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher


variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [FiniteDimensional K L] [base.valuation.HasExtension target.valuation]
variable [IsGalois K L]
variable [Algebra.IsSeparable base.residueField target.residueField]

local instance galoisFintype : Fintype Gal(L/K) :=
  Fintype.ofFinite Gal(L/K)

local instance subgroupFintype (H : Subgroup Gal(L/K)) : Fintype H :=
  Fintype.ofFinite H

local instance subgroupMembershipDecidable
    (H : Subgroup Gal(L/K)) (sigma : Gal(L/K)) : Decidable (sigma ∈ H) :=
  Classical.propDecidable _

/-- `min {i,r}`, with the extended value `infinity` truncated to `r`. -/
def truncateENatAtDVF (i : ℕ∞) (r : ℝ) : ℝ :=
  ENat.recTopCoe r (fun n => min (n : ℝ) r) i

/-- States the theorem `truncateENatAtDVF_top`. -/
@[simp] theorem truncateENatAtDVF_top (r : ℝ) :
    truncateENatAtDVF ⊤ r = r := by
  simp [truncateENatAtDVF]

/-- States the theorem `truncateENatAtDVF_coe`. -/
@[simp] theorem truncateENatAtDVF_coe (n : ℕ) (r : ℝ) :
    truncateENatAtDVF (n : ℕ∞) r = min (n : ℝ) r := by
  simp [truncateENatAtDVF]

/-- States the theorem `truncateENatAtDVF_eq_right_of_natCast_le`. -/
theorem truncateENatAtDVF_eq_right_of_natCast_le
    {i : ℕ∞} {m : ℕ} {r : ℝ} (hr : r ≤ m) (hi : (m : ℕ∞) ≤ i) :
    truncateENatAtDVF i r = r := by
  induction i using ENat.recTopCoe with
  | top => simp
  | coe n =>
      simp only [truncateENatAtDVF_coe]
      rw [min_eq_right]
      have hmn : m ≤ n := by exact_mod_cast hi
      exact hr.trans (by exact_mod_cast hmn)

/-- Pointwise ramification-number contribution for an element of inertia. -/
theorem truncate_intrinsicRamificationNumberOfUniqueExtension_eq_intrinsic_summand
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (m : ℕ) {s : ℝ} (hms : (m : ℝ) ≤ s) (hsm : s ≤ m + 1)
    (sigma : (lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq).lower 0) :
    truncateENatAtDVF
        (intrinsicRamificationNumberOfUniqueExtension
          (base := base) (target := target) huniq (sigma : Gal(L/K)))
        (s + 1) =
      1 + ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth (lowerRamificationFiltrationOfUniqueExtension (base := base) (target := target) huniq)) m sigma : ℝ) +
      (s - m) *
        (if (sigma : Gal(L/K)) ∈ (lowerRamificationFiltrationOfUniqueExtension
          (base := base) (target := target) huniq).lower (m + 1)
        then 1 else 0) := by
  classical
  let F := lowerRamificationFiltrationOfUniqueExtension
    (base := base) (target := target) huniq
  let i := intrinsicRamificationNumberOfUniqueExtension
    (base := base) (target := target) huniq (sigma : Gal(L/K))
  change truncateENatAtDVF i (s + 1) =
    1 + ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth F) m sigma : ℝ) +
      (s - m) * (if (sigma : Gal(L/K)) ∈ F.lower (m + 1) then 1 else 0)
  have hi_one : (1 : ℕ∞) ≤ i := by
    exact (mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
      (base := base) (target := target) huniq 0 (sigma : Gal(L/K))).1 sigma.property
  by_cases hhigh : ((m + 2 : ℕ) : ℕ∞) ≤ i
  · have hmem : (sigma : Gal(L/K)) ∈ F.lower (m + 1) := by
      exact (mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
        (base := base) (target := target) huniq (m + 1)
          (sigma : Gal(L/K))).2 (by simpa [i, Nat.add_assoc] using hhigh)
    have hdepth : (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth F) m sigma = m := by
      rw [RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth]
      rw [Finset.filter_eq_self.2]
      · simp
      · intro j hj
        exact (mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
          (base := base) (target := target) huniq (j + 1)
            (sigma : Gal(L/K))).2 (by
              have hjm : j < m := Finset.mem_range.1 hj
              have : ((j + 2 : ℕ) : ℕ∞) ≤ (m + 2 : ℕ) := by
                exact_mod_cast (by omega : j + 2 ≤ m + 2)
              exact (by simpa [i, Nat.add_assoc] using this.trans hhigh))
    have htrunc : truncateENatAtDVF i (s + 1) = s + 1 := by
      exact truncateENatAtDVF_eq_right_of_natCast_le
        (m := m + 2) (by
          norm_num [Nat.cast_add, Nat.cast_ofNat] at hsm ⊢
          linarith) hhigh
    rw [htrunc, hdepth]
    simp [hmem]
    ring
  · have hlt : i < ((m + 2 : ℕ) : ℕ∞) := lt_of_not_ge hhigh
    have hine : i ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hine
    have hk_one : 1 ≤ k := by
      exact_mod_cast (hi_one.trans_eq hk.symm)
    have hk_upper : k ≤ m + 1 := by
      have : k < m + 2 := by exact_mod_cast (hk.symm ▸ hlt)
      omega
    have hmem : (sigma : Gal(L/K)) ∉ F.lower (m + 1) := by
      intro hmem
      have hge :=
        (mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
          (base := base) (target := target) huniq (m + 1)
            (sigma : Gal(L/K))).1 hmem
      exact hhigh (by simpa [i, Nat.add_assoc] using hge)
    have hdepth : (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth F) m sigma = k - 1 := by
      rw [RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth]
      have hfilter :
          (Finset.range m).filter
              (fun j => (sigma : Gal(L/K)) ∈ F.lower (j + 1)) =
            Finset.range (k - 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        have hthreshold :
            ((sigma : Gal(L/K)) ∈ F.lower (j + 1)) ↔ j + 2 ≤ k := by
          change
            ((sigma : Gal(L/K)) ∈ lowerRamificationGroup
              (base := base) (target := target) huniq ((j + 1 : ℕ) : ℝ)) ↔
                j + 2 ≤ k
          rw [mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
            (base := base) (target := target) huniq]
          change (((j + 1 + 1 : ℕ) : ℕ∞) ≤ i) ↔ j + 2 ≤ k
          rw [← hk]
          norm_cast
        rw [hthreshold]
        omega
      rw [hfilter, Finset.card_range]
    have htrunc : truncateENatAtDVF i (s + 1) = k := by
      rw [← hk, truncateENatAtDVF_coe, min_eq_left]
      have : (k : ℝ) ≤ m + 1 := by exact_mod_cast hk_upper
      linarith
    rw [htrunc, hdepth]
    simp [hmem]
    exact_mod_cast (by omega : k = 1 + (k - 1))

/-- States the theorem `truncate_intrinsicRamificationNumberOfUniqueExtension_eq_zero_of_not_mem_inertia`. -/
theorem truncate_intrinsicRamificationNumberOfUniqueExtension_eq_zero_of_not_mem_inertia
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {s : ℝ} (hs : -1 ≤ s) {sigma : Gal(L/K)}
    (hsigma : sigma ∉ (lowerRamificationFiltrationOfUniqueExtension
      (base := base) (target := target) huniq).lower 0) :
    truncateENatAtDVF
        (intrinsicRamificationNumberOfUniqueExtension
          (base := base) (target := target) huniq sigma) (s + 1) = 0 := by
  have hi : intrinsicRamificationNumberOfUniqueExtension
      (base := base) (target := target) huniq sigma < 1 := by
    rw [← not_le]
    intro hi
    exact hsigma
      ((mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
        (base := base) (target := target) huniq 0 sigma).2 hi)
  have hi0 : intrinsicRamificationNumberOfUniqueExtension
      (base := base) (target := target) huniq sigma = 0 :=
    Order.lt_one_iff.1 hi
  rw [hi0]
  simp [truncateENatAtDVF,
    min_eq_left (show (0 : ℝ) ≤ s + 1 by linarith)]

/-- States the theorem `sum_truncate_intrinsicRamificationNumberOfUniqueExtension_eq_sum_inertia`. -/
theorem sum_truncate_intrinsicRamificationNumberOfUniqueExtension_eq_sum_inertia
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {s : ℝ} (hs : -1 ≤ s) :
    (∑ sigma : Gal(L/K), truncateENatAtDVF
      (intrinsicRamificationNumberOfUniqueExtension
        (base := base) (target := target) huniq sigma) (s + 1)) =
    ∑ sigma : (lowerRamificationFiltrationOfUniqueExtension
        (base := base) (target := target) huniq).lower 0,
      truncateENatAtDVF
        (intrinsicRamificationNumberOfUniqueExtension
          (base := base) (target := target) huniq (sigma : Gal(L/K))) (s + 1) := by
  classical
  let H := (lowerRamificationFiltrationOfUniqueExtension
    (base := base) (target := target) huniq).lower 0
  let q : Gal(L/K) → ℝ := fun sigma => truncateENatAtDVF
    (intrinsicRamificationNumberOfUniqueExtension
      (base := base) (target := target) huniq sigma) (s + 1)
  calc
    ∑ sigma : Gal(L/K), q sigma =
        ∑ sigma : Gal(L/K), if sigma ∈ H then q sigma else 0 := by
      apply Finset.sum_congr rfl
      intro sigma _
      by_cases hsigma : sigma ∈ H
      · simp [hsigma]
      · rw [ite_eq_right hsigma]
        exact truncate_intrinsicRamificationNumberOfUniqueExtension_eq_zero_of_not_mem_inertia
          (base := base) (target := target) huniq hs hsigma
    _ = ∑ sigma : H, q (sigma : Gal(L/K)) := by
      rw [← Finset.sum_filter (p := fun sigma : Gal(L/K) => sigma ∈ H)]
      simpa only [Finset.subtype_univ] using
          (Finset.sum_subtype_eq_sum_filter
            (s := (Finset.univ : Finset Gal(L/K))) q
            (p := fun sigma : Gal(L/K) => sigma ∈ H)).symm

/-- States the theorem `sum_inertia_truncate_intrinsicRamificationNumberOfUniqueExtension_eq_intrinsic`. -/
theorem sum_inertia_truncate_intrinsicRamificationNumberOfUniqueExtension_eq_intrinsic
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (m : ℕ) {s : ℝ} (hms : (m : ℝ) ≤ s) (hsm : s ≤ m + 1) :
    (∑ sigma : (lowerRamificationFiltrationOfUniqueExtension
        (base := base) (target := target) huniq).lower 0,
      truncateENatAtDVF
        (intrinsicRamificationNumberOfUniqueExtension
          (base := base) (target := target) huniq (sigma : Gal(L/K))) (s + 1)) =
      Nat.card ((lowerRamificationFiltrationOfUniqueExtension
        (base := base) (target := target) huniq).lower 0) +
      (∑ sigma : (lowerRamificationFiltrationOfUniqueExtension
          (base := base) (target := target) huniq).lower 0,
        ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth (lowerRamificationFiltrationOfUniqueExtension (base := base) (target := target) huniq)) m sigma : ℝ)) +
      (s - m) * Nat.card ((lowerRamificationFiltrationOfUniqueExtension
        (base := base) (target := target) huniq).lower (m + 1)) := by
  classical
  let F := lowerRamificationFiltrationOfUniqueExtension
    (base := base) (target := target) huniq
  change (∑ sigma : F.lower 0, truncateENatAtDVF
      (intrinsicRamificationNumberOfUniqueExtension
        (base := base) (target := target) huniq (sigma : Gal(L/K))) (s + 1)) =
    (Nat.card (F.lower 0) : ℝ) +
      (∑ sigma : F.lower 0, ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth F) m sigma : ℝ)) +
      (s - m) * Nat.card (F.lower (m + 1))
  simp_rw [truncate_intrinsicRamificationNumberOfUniqueExtension_eq_intrinsic_summand
    (base := base) (target := target) huniq m hms hsm]
  have hindicator :
      (∑ sigma : F.lower 0,
        (if (sigma : Gal(L/K)) ∈ F.lower (m + 1) then (1 : ℝ) else 0)) =
        Nat.card (F.lower (m + 1)) := by
    exact_mod_cast ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.card_lower_succ_eq_sum_indicator F) m).symm
  change Finset.sum Finset.univ (fun sigma : F.lower 0 =>
      (1 : ℝ) + ((RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.truncatedLowerDepth F) m sigma : ℝ) +
        (s - m) *
          (if (sigma : Gal(L/K)) ∈ F.lower (m + 1) then 1 else 0)) = _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  rw [hindicator]
  simp

/-- The Herbrand-function sum formula under the stated discretely valued field
assumptions.  The generator from the monogenic integral-generator theorem is internal to the canonical
ramification number, so this endpoint has no generator hypothesis. -/
theorem herbrandFunctionOfUniqueExtension_eq_intrinsicRamificationNumber_sum
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {s : ℝ} (hs : -1 ≤ s) :
    herbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq s =
      (1 / Nat.card ((lowerRamificationFiltrationOfUniqueExtension
        (base := base) (target := target) huniq).lower 0) : ℝ) *
        (∑ sigma : Gal(L/K), truncateENatAtDVF
          (intrinsicRamificationNumberOfUniqueExtension
            (base := base) (target := target) huniq sigma) (s + 1)) - 1 := by
  classical
  let F := lowerRamificationFiltrationOfUniqueExtension
    (base := base) (target := target) huniq
  change (RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction F) s =
    (1 / Nat.card (F.lower 0) : ℝ) *
      (∑ sigma : Gal(L/K), truncateENatAtDVF
        (intrinsicRamificationNumberOfUniqueExtension
          (base := base) (target := target) huniq sigma) (s + 1)) - 1
  have hcard : (Nat.card (F.lower 0) : ℝ) ≠ 0 := by
    exact_mod_cast
      (ne_of_gt (show 0 < Nat.card (F.lower 0) from Finite.card_pos))
  rw [sum_truncate_intrinsicRamificationNumberOfUniqueExtension_eq_sum_inertia
    (base := base) (target := target) huniq hs]
  by_cases hs0 : 0 ≤ s
  · let m := ⌊s⌋₊
    have hms : (m : ℝ) ≤ s := Nat.floor_le hs0
    have hsm : s ≤ m + 1 := (Nat.lt_floor_add_one s).le
    rw [sum_inertia_truncate_intrinsicRamificationNumberOfUniqueExtension_eq_intrinsic
      (base := base) (target := target) huniq m hms hsm]
    rw [(RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_eq_depth_sum_of_mem_Icc F) m hms hsm]
    field_simp
    ring
  · have hsle : s ≤ 0 := le_of_not_ge hs0
    rw [(RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_of_nonpos F) hsle]
    have hpoint : ∀ sigma : F.lower 0,
        truncateENatAtDVF
          (intrinsicRamificationNumberOfUniqueExtension
            (base := base) (target := target) huniq (sigma : Gal(L/K)))
          (s + 1) = s + 1 := by
      intro sigma
      have hi : (1 : ℕ∞) ≤ intrinsicRamificationNumberOfUniqueExtension
          (base := base) (target := target) huniq (sigma : Gal(L/K)) :=
        (mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge
          (base := base) (target := target) huniq 0
            (sigma : Gal(L/K))).1 sigma.property
      exact truncateENatAtDVF_eq_right_of_natCast_le
        (m := 1) (by
          norm_num at hsle ⊢
          linarith) hi
    simp_rw [hpoint]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    field_simp
    ring

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.FiniteGaloisLevelIndependence
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Choice independence at finite Galois levels

The ramification filtration of a finite extension depends only on its
valuation ring.  For a finite Galois level over a complete discretely valued
field, uniqueness of the extended valuation therefore identifies the
filtration formed from the chosen integral-closure target with the filtration
formed from any other complete-DVF target extending the base valuation.
-/

noncomputable section

universe u v w x y z

namespace RamificationTheory.HilbertRamification.Higher

open ValuationTheory
open ValuationTheory.DiscreteValuationField


variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : DVF.{u, v} K}
variable {target : DVF.{w, x} L} {target' : DVF.{w, y} L}
variable [base.valuation.HasExtension target.valuation]
variable [base.valuation.HasExtension target'.valuation]

private theorem lowerRamificationFiltration_ext
    {G : Type z} [Group G]
    {F F' :
      RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration G}
    (h : F.lower = F'.lower) :
    F = F' := by
  cases F
  cases F'
  cases h
  rfl

/-- Real lower ramification groups are unchanged when the two target
valuations have the same valuation ring. -/
theorem lowerRamificationGroup_eq_of_valuationSubring_eq
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x} base target)
    (huniq' : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, y, y} base target')
    (hvaluationSubring :
      target.valuation.valuationSubring = target'.valuation.valuationSubring)
    (s : ℝ) :
    lowerRamificationGroup
        (base := base) (target := target) huniq s =
      lowerRamificationGroup
        (base := base) (target := target') huniq' s := by
  let e : target.valuationSubring ≃+* target'.valuationSubring :=
    { toFun := fun a => ⟨(a : L), by
        rw [← hvaluationSubring]
        exact a.property⟩
      invFun := fun a => ⟨(a : L), by
        rw [hvaluationSubring]
        exact a.property⟩
      left_inv := by
        intro a
        apply Subtype.ext
        rfl
      right_inv := by
        intro a
        apply Subtype.ext
        rfl
      map_mul' := by
        intro a b
        apply Subtype.ext
        rfl
      map_add' := by
        intro a b
        apply Subtype.ext
        rfl }
  let : IsLocalHom
      (e : target.valuationSubring →+* target'.valuationSubring) :=
    e.surjective.isLocalHom
  have hcomap :
      Ideal.comap
          (e : target.valuationSubring →+* target'.valuationSubring)
          target'.maximalIdeal =
        target.maximalIdeal := by
    ext a
    change e a ∈ target'.maximalIdeal ↔ a ∈ target.maximalIdeal
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  have hmap :
      Ideal.map
          (e : target.valuationSubring →+* target'.valuationSubring)
          target.maximalIdeal =
        target'.maximalIdeal := by
    rw [← hcomap]
    exact target'.maximalIdeal.map_comap_of_surjective
      (e : target.valuationSubring →+* target'.valuationSubring)
      e.surjective
  have hmap_real :
      Ideal.map
          (e : target.valuationSubring →+* target'.valuationSubring)
          (realRamificationIdeal target s) =
        realRamificationIdeal target' s := by
    simp only [realRamificationIdeal, Ideal.map_pow, hmap]
  have he_aut (σ : Gal(L/K)) (a : target.valuationSubring) :
      e (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq σ a) =
        valuationSubringAutOfUniqueExtension
          (base := base) (target := target') huniq' σ (e a) := by
    ext
    rfl
  ext σ
  rw [mem_lowerRamificationGroup_iff, mem_lowerRamificationGroup_iff]
  constructor
  · intro hσ a'
    obtain ⟨a, rfl⟩ := e.surjective a'
    have ha := hσ a
    have hemap :
        e (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - a) ∈
          Ideal.map
            (e : target.valuationSubring →+* target'.valuationSubring)
            (realRamificationIdeal target s) :=
      Ideal.mem_map_of_mem _ ha
    rw [hmap_real] at hemap
    simpa only [map_sub, he_aut] using hemap
  · intro hσ a
    have ha' := hσ (e a)
    have hemap :
        e (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - a) ∈
          realRamificationIdeal target' s := by
      simpa only [map_sub, he_aut] using ha'
    rw [← hmap_real] at hemap
    rcases (Ideal.mem_map_iff_of_surjective
      (e : target.valuationSubring →+* target'.valuationSubring)
      e.surjective).1 hemap with ⟨b, hb, hbe⟩
    have hba :
        b = valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - a :=
      e.injective hbe
    simpa only [hba] using hb

/-- Integral lower ramification filtrations are unchanged when the two target
valuations have the same valuation ring. -/
theorem lowerRamificationFiltration_eq_of_valuationSubring_eq
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x} base target)
    (huniq' : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, y, y} base target')
    (hvaluationSubring :
      target.valuation.valuationSubring = target'.valuation.valuationSubring) :
    lowerRamificationFiltrationOfUniqueExtension
        (base := base) (target := target) huniq =
      lowerRamificationFiltrationOfUniqueExtension
        (base := base) (target := target') huniq' := by
  apply lowerRamificationFiltration_ext
  funext n
  exact lowerRamificationGroup_eq_of_valuationSubring_eq
    huniq huniq' hvaluationSubring (n : ℝ)


/-- Herbrand functions are unchanged when the two target valuations have the
same valuation ring. -/
theorem herbrandFunction_eq_of_valuationSubring_eq
    [FiniteDimensional K L]
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x} base target)
    (huniq' : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, y, y} base target')
    (hvaluationSubring :
      target.valuation.valuationSubring = target'.valuation.valuationSubring) :
    herbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq =
      herbrandFunctionOfUniqueExtension
        (base := base) (target := target') huniq' := by
  have hF :=
    lowerRamificationFiltration_eq_of_valuationSubring_eq
      huniq huniq' hvaluationSubring
  exact congrArg
    (fun F =>
      RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction F)
    hF

/-- Inverse Herbrand functions are unchanged when the two target valuations
have the same valuation ring. -/
theorem inverseHerbrandFunction_eq_of_valuationSubring_eq
    [FiniteDimensional K L]
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x} base target)
    (huniq' : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, y, y} base target')
    (hvaluationSubring :
      target.valuation.valuationSubring = target'.valuation.valuationSubring) :
    inverseHerbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq =
      inverseHerbrandFunctionOfUniqueExtension
        (base := base) (target := target') huniq' := by
  have hF :=
    lowerRamificationFiltration_eq_of_valuationSubring_eq
      huniq huniq' hvaluationSubring
  exact congrArg
    (fun F =>
      RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration.inverseHerbrandFunction F)
    hF

/-- Upper ramification groups are unchanged when the two target valuations
have the same valuation ring. -/
theorem upperRamificationGroup_eq_of_valuationSubring_eq
    [FiniteDimensional K L]
    (huniq : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x} base target)
    (huniq' : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, y, y} base target')
    (hvaluationSubring :
      target.valuation.valuationSubring = target'.valuation.valuationSubring)
    (t : ℝ) :
    upperRamificationGroupOfUniqueExtension
        (base := base) (target := target) huniq t =
      upperRamificationGroupOfUniqueExtension
        (base := base) (target := target') huniq' t := by
  change lowerRamificationGroup (base := base) (target := target) huniq
      (inverseHerbrandFunctionOfUniqueExtension
        (base := base) (target := target) huniq t) =
    lowerRamificationGroup (base := base) (target := target') huniq'
      (inverseHerbrandFunctionOfUniqueExtension
        (base := base) (target := target') huniq' t)
  rw [inverseHerbrandFunction_eq_of_valuationSubring_eq
    huniq huniq' hvaluationSubring]
  exact lowerRamificationGroup_eq_of_valuationSubring_eq
    huniq huniq' hvaluationSubring _

end RamificationTheory.HilbertRamification.Higher

namespace RamificationTheory.HilbertRamification.FiniteGaloisLevel

open ValuationTheory
open ValuationTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The valuation on the chosen integral-closure target is equivalent to the
valuation on every other complete-DVF target extending the base valuation. -/
theorem chosenIntegralClosureTarget_valuation_isEquiv
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (target : CompleteDVF.{u, x} E)
    [base.valuation.HasExtension target.valuation] :
    (chosenIntegralClosureTarget base E).valuation.IsEquiv target.valuation :=
  chosenIntegralClosureTarget_hasUniqueValuationExtension base E target.valuation

/-- The chosen integral-closure valuation ring equals the valuation ring of
every other complete-DVF target extending the base valuation. -/
theorem chosenIntegralClosureTarget_valuationSubring_eq
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (target : CompleteDVF.{u, x} E)
    [base.valuation.HasExtension target.valuation] :
    (chosenIntegralClosureTarget base E).valuation.valuationSubring =
      target.valuation.valuationSubring :=
  (_root_.Valuation.isEquiv_iff_valuationSubring
    (chosenIntegralClosureTarget base E).valuation target.valuation).1
      (chosenIntegralClosureTarget_valuation_isEquiv base E target)

/-- Every complete-DVF target at the same finite Galois level inherits unique
valuation extension from the chosen target. -/
theorem hasUniqueValuationExtension_of_finiteGaloisLevel
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (target : CompleteDVF.{u, x} E)
    [base.valuation.HasExtension target.valuation] :
    ValuedExtension.HasUniqueValuationExtension.{u, v, u, x, y}
      (base := base) (target := target) := by
  intro Gamma' _ valuation' _
  exact
    (chosenIntegralClosureTarget_valuation_isEquiv base E target).symm.trans
      (chosenIntegralClosureTarget_hasUniqueValuationExtension base E valuation')

/-- The preceding uniqueness statement after forgetting completeness. -/
theorem hasUniqueDVFValuationExtension_of_finiteGaloisLevel
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (target : CompleteDVF.{u, x} E)
    [base.valuation.HasExtension target.valuation] :
    RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, u, x, y}
      base.toDVF target.toDVF :=
  hasUniqueValuationExtension_of_finiteGaloisLevel base E target

/-- The chosen real lower ramification groups agree with those formed from
any other complete-DVF target at the same finite Galois level. -/
theorem chosenLowerRamificationGroup_eq
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (target : CompleteDVF.{u, x} E)
    [base.valuation.HasExtension target.valuation]
    (s : ℝ) :
    Higher.lowerRamificationGroup
        (base := base.toDVF)
        (target := (chosenIntegralClosureTarget base E).toDVF)
        (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E) s =
      Higher.lowerRamificationGroup
        (base := base.toDVF) (target := target.toDVF)
        (hasUniqueDVFValuationExtension_of_finiteGaloisLevel base E target) s :=
  Higher.lowerRamificationGroup_eq_of_valuationSubring_eq
    (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E)
    (hasUniqueDVFValuationExtension_of_finiteGaloisLevel base E target)
    (chosenIntegralClosureTarget_valuationSubring_eq base E target) s

/-- The chosen integral lower filtration agrees with that formed from any
other complete-DVF target at the same finite Galois level. -/
theorem chosenLowerRamificationFiltration_eq
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (target : CompleteDVF.{u, x} E)
    [base.valuation.HasExtension target.valuation] :
    chosenLowerRamificationFiltration base E =
      Higher.lowerRamificationFiltrationOfUniqueExtension
        (base := base.toDVF) (target := target.toDVF)
        (hasUniqueDVFValuationExtension_of_finiteGaloisLevel base E target) :=
  Higher.lowerRamificationFiltration_eq_of_valuationSubring_eq
    (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E)
    (hasUniqueDVFValuationExtension_of_finiteGaloisLevel base E target)
    (chosenIntegralClosureTarget_valuationSubring_eq base E target)

/-- The chosen Herbrand function agrees with that formed from any other
complete-DVF target at the same finite Galois level. -/
theorem chosenHerbrandFunction_eq
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (target : CompleteDVF.{u, x} E)
    [base.valuation.HasExtension target.valuation] :
    Higher.herbrandFunctionOfUniqueExtension
        (base := base.toDVF)
        (target := (chosenIntegralClosureTarget base E).toDVF)
        (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E) =
      Higher.herbrandFunctionOfUniqueExtension
        (base := base.toDVF) (target := target.toDVF)
        (hasUniqueDVFValuationExtension_of_finiteGaloisLevel base E target) :=
  Higher.herbrandFunction_eq_of_valuationSubring_eq
    (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E)
    (hasUniqueDVFValuationExtension_of_finiteGaloisLevel base E target)
    (chosenIntegralClosureTarget_valuationSubring_eq base E target)

/-- The chosen inverse Herbrand function agrees with that formed from any
other complete-DVF target at the same finite Galois level. -/
theorem chosenInverseHerbrandFunction_eq
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (target : CompleteDVF.{u, x} E)
    [base.valuation.HasExtension target.valuation] :
    Higher.inverseHerbrandFunctionOfUniqueExtension
        (base := base.toDVF)
        (target := (chosenIntegralClosureTarget base E).toDVF)
        (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E) =
      Higher.inverseHerbrandFunctionOfUniqueExtension
        (base := base.toDVF) (target := target.toDVF)
        (hasUniqueDVFValuationExtension_of_finiteGaloisLevel base E target) :=
  Higher.inverseHerbrandFunction_eq_of_valuationSubring_eq
    (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E)
    (hasUniqueDVFValuationExtension_of_finiteGaloisLevel base E target)
    (chosenIntegralClosureTarget_valuationSubring_eq base E target)

/-- The chosen upper ramification groups agree with those formed from any
other complete-DVF target at the same finite Galois level. -/
theorem chosenUpperRamificationGroup_eq
    (base : CompleteDVF.{u, v} K)
    (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    (target : CompleteDVF.{u, x} E)
    [base.valuation.HasExtension target.valuation]
    (t : ℝ) :
    chosenUpperRamificationGroup base E t =
      Higher.upperRamificationGroupOfUniqueExtension
        (base := base.toDVF) (target := target.toDVF)
        (hasUniqueDVFValuationExtension_of_finiteGaloisLevel base E target) t :=
  Higher.upperRamificationGroup_eq_of_valuationSubring_eq
    (chosenIntegralClosureTarget_hasUniqueDVFValuationExtension base E)
    (hasUniqueDVFValuationExtension_of_finiteGaloisLevel base E target)
    (chosenIntegralClosureTarget_valuationSubring_eq base E target) t


end RamificationTheory.HilbertRamification.FiniteGaloisLevel

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.OrbitPolynomialIdeal
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Quotient-depth identity over a general DVF

This file proves the orbit-polynomial ideal identity before normalization of
the fixed-field valuation.  It uses the literal fixed field and its literal
restricted valuation ring; no completeness or Henselian hypothesis occurs.
-/

noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher

open scoped Polynomial

/-- A polynomial vanishing at every point of a finite set is divisible by
the product of the corresponding distinct linear factors. -/
theorem prod_X_sub_C_dvd_of_eval_eq_zero_dvf
    {R : Type*} [CommRing R] [IsDomain R]
    (s : Finset R) (p : Polynomial R)
    (hp : ∀ a ∈ s, p.eval a = 0) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) ∣ p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
      have hroot : p.IsRoot a := hp a (Finset.mem_insert_self a s)
      rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨q, hq⟩
      have hqzero : ∀ z ∈ s, q.eval z = 0 := by
        intro z hz
        have hzroot : p.eval z = 0 := hp z (Finset.mem_insert_of_mem hz)
        have hmul : (z - a) * q.eval z = 0 := by
          rw [hq, Polynomial.eval_mul] at hzroot
          simpa using hzroot
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (by
          intro hza
          subst z
          exact ha hz))
      rcases ih q hqzero with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hq, hr]
      simp only [Finset.prod_insert, ha, not_false_eq_true]
      ring

/-- States the theorem `fintype_prod_X_sub_C_dvd_of_eval_eq_zero_of_injective_dvf`. -/
theorem fintype_prod_X_sub_C_dvd_of_eval_eq_zero_of_injective_dvf
    {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι]
    (r : ι → R) (hr : Function.Injective r) (p : Polynomial R)
    (hp : ∀ i, p.eval (r i) = 0) :
    (∏ i, (Polynomial.X - Polynomial.C (r i))) ∣ p := by
  classical
  have hdiv := prod_X_sub_C_dvd_of_eval_eq_zero_dvf
    (Finset.univ.image r) p (by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _hi, rfl⟩
      exact hp i)
  have hprod :
      (∏ a ∈ Finset.univ.image r, (Polynomial.X - Polynomial.C a)) =
        ∏ i : ι, (Polynomial.X - Polynomial.C (r i)) := by
    rw [Finset.prod_image]
    intro i _hi j _hj hij
    exact hr hij
  rwa [hprod] at hdiv

/-- States the theorem `polynomial_eval_mem_ideal_of_coeff_mem_dvf`. -/
theorem polynomial_eval_mem_ideal_of_coeff_mem_dvf
    {R : Type*} [CommRing R] (I : Ideal R) (p : Polynomial R) (z : R)
    (hp : ∀ n, p.coeff n ∈ I) : p.eval z ∈ I := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  exact sum_mem fun n _hn => I.mul_mem_right (z ^ n) (hp n)

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]
variable [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- A generator of the top valuation ring has a faithful Galois orbit. -/
theorem valuationSubringAutOfUniqueExtension_generator_injective
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    {z : target.valuationSubring}
    (hz : Algebra.adjoin base.valuationSubring
      ({z} : Set target.valuationSubring) = ⊤) :
    Function.Injective
      (fun sigma : Gal(L/K) =>
        valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma z) := by
  intro sigma tau hst
  have hring :
      (valuationSubringAlgEquivOfUniqueExtension
        (base := base) (target := target) huniq sigma).toAlgHom =
      (valuationSubringAlgEquivOfUniqueExtension
        (base := base) (target := target) huniq tau).toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top hz
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    exact hst
  have hfix (a : target.valuationSubring) :
      sigma (algebraMap target.valuationSubring L a) =
        tau (algebraMap target.valuationSubring L a) := by
    change sigma (a : L) = tau (a : L)
    have ha := congrArg Subtype.val (DFunLike.congr_fun hring a)
    change sigma (a : L) = tau (a : L) at ha
    exact ha
  apply AlgEquiv.ext
  intro a
  let : IsFractionRing target.valuationSubring L :=
    target.valuationSubring_isFractionRing
  obtain ⟨b, c, _hc, ha⟩ :=
    IsFractionRing.div_surjective (A := target.valuationSubring) a
  rw [← ha, map_div₀, map_div₀, hfix b, hfix c]

/-- The polynomial whose roots are the `H`-orbit of the top generator. -/
def subgroupOrbitPolynomialDVF
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (z : target.valuationSubring) :
    Polynomial target.valuationSubring := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  exact ∏ tau : H,
    (Polynomial.X - Polynomial.C
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq tau z))

omit [IsGalois K L] in
/-- States the theorem `subgroupOrbitPolynomialDVF_map_aut`. -/
theorem subgroupOrbitPolynomialDVF_map_aut
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (z : target.valuationSubring) (rho : H) :
    (subgroupOrbitPolynomialDVF
        (base := base) (target := target) huniq H z).map
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq rho).toRingHom =
      subgroupOrbitPolynomialDVF
        (base := base) (target := target) huniq H z := by
  classical
  let : Fintype H := Fintype.ofFinite H
  change
    (∏ tau : H, (Polynomial.X - Polynomial.C
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq tau z))).map
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq rho).toRingHom =
    ∏ tau : H, (Polynomial.X - Polynomial.C
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq tau z))
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact Fintype.prod_equiv (Equiv.mulLeft rho)
    (fun tau : H => Polynomial.X - Polynomial.C
      ((valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq rho).toRingHom
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq tau z)))
    (fun tau : H => Polynomial.X - Polynomial.C
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq tau z))
    (fun _ => by congr 2)

/-- Every orbit-polynomial coefficient, packaged in the literal restricted
valuation ring of the actual fixed field. -/
def subgroupOrbitPolynomialCoeffFixedFieldDVF
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (z : target.valuationSubring) (n : ℕ) :
    fixedFieldValuationSubringDVF (K := K) (target := target) H := by
  let c := (subgroupOrbitPolynomialDVF
    (base := base) (target := target) huniq H z).coeff n
  refine ⟨⟨(c : L), ?_⟩, c.property⟩
  intro rho
  have hmap := congrArg
    (fun p : Polynomial target.valuationSubring => p.coeff n)
    (subgroupOrbitPolynomialDVF_map_aut
      (base := base) (target := target) huniq H z rho)
  have hfixed : valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq rho c = c := by
    simpa [c] using hmap
  exact congrArg (Subtype.val : target.valuationSubring → L) hfixed

/-- Product of generator displacements over the right coset `sigma H`. -/
def cosetGeneratorDisplacementProductDVF
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (sigma : Gal(L/K))
    (z : target.valuationSubring) : target.valuationSubring := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  exact ∏ tau : H,
    (valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq (sigma * tau) z - z)

omit [IsGalois K L] in
/-- States the theorem `subgroupOrbitPolynomialDVF_eval_self`. -/
theorem subgroupOrbitPolynomialDVF_eval_self
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (z : target.valuationSubring) :
    (subgroupOrbitPolynomialDVF
      (base := base) (target := target) huniq H z).eval z = 0 := by
  classical
  let : Fintype H := Fintype.ofFinite H
  simp only [subgroupOrbitPolynomialDVF, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.prod_eq_zero (Finset.mem_univ (⟨1, H.one_mem⟩ : H))
  simp

omit [IsGalois K L] in
/-- States the theorem `subgroupOrbitPolynomialDVF_map_eval_eq_sign_mul_cosetProduct`. -/
theorem subgroupOrbitPolynomialDVF_map_eval_eq_sign_mul_cosetProduct
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (sigma : Gal(L/K))
    (z : target.valuationSubring) :
    ((subgroupOrbitPolynomialDVF
        (base := base) (target := target) huniq H z).map
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma).toRingHom).eval z =
      (-1) ^ Nat.card H * cosetGeneratorDisplacementProductDVF
        (base := base) (target := target) huniq H sigma z := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let es := valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq sigma
  simp only [subgroupOrbitPolynomialDVF, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  change (∏ tau : H,
    (z - es (valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq tau z))) = _
  change (∏ tau : H,
      (z - es (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq tau z))) =
    (-1) ^ Nat.card H * ∏ tau : H,
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq (sigma * tau) z - z)
  calc
    (∏ tau : H,
      (z - es (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq tau z))) =
        ∏ tau : H, -(valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq (sigma * tau) z - z) := by
      apply Finset.prod_congr rfl
      intro tau _
      rw [show es (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq tau z) =
        valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq (sigma * tau) z by
        simp [es]]
      ring
    _ = (-1) ^ Nat.card H * ∏ tau : H,
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq (sigma * tau) z - z) := by
      simpa only [Nat.card_eq_fintype_card, Finset.card_univ] using
        (Finset.prod_neg (s := Finset.univ)
          (fun tau : H => valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq (sigma * tau) z - z))

/-- Inclusion into `O_L` intertwines the quotient automorphism with any chosen top lift. -/
theorem fixedFieldToTarget_quotientAut_apply_dvf
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal]
    (sigma : Gal(L/K))
    (a : fixedFieldValuationSubringDVF (K := K) (target := target) H) :
    fixedFieldValuationSubringDVFToTarget
        (K := K) (target := target) H
        (fixedFieldValuationSubringAutDVF
          (base := base) (target := target) huniq H
          (IsGalois.normalAutEquivQuotient H sigma) a) =
      valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq sigma
        (fixedFieldValuationSubringDVFToTarget
          (K := K) (target := target) H a) := by
  rw [fixedFieldValuationSubringAutDVF_normalAutEquivQuotient]
  exact fixedFieldValuationSubringDVFToTarget_aut_apply
    (base := base) (target := target) huniq H sigma a

omit [IsGalois K L] in
/-- The coset product divides every top displacement coming from the actual
fixed valuation ring. -/
theorem cosetGeneratorDisplacementProductDVF_dvd_fixed_displacement
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (sigma : Gal(L/K))
    {z : target.valuationSubring}
    (hz : Algebra.adjoin base.valuationSubring
      ({z} : Set target.valuationSubring) = ⊤)
    (a : fixedFieldValuationSubringDVF (K := K) (target := target) H) :
    cosetGeneratorDisplacementProductDVF
        (base := base) (target := target) huniq H sigma z ∣
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma
          (fixedFieldValuationSubringDVFToTarget
            (K := K) (target := target) H a) -
        fixedFieldValuationSubringDVFToTarget
          (K := K) (target := target) H a := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let aL := fixedFieldValuationSubringDVFToTarget
    (K := K) (target := target) H a
  have ha_adjoin : aL ∈ Algebra.adjoin base.valuationSubring
      ({z} : Set target.valuationSubring) := by rw [hz]; simp
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha_adjoin
  rcases ha_adjoin with ⟨g, hg⟩
  have hg' : Polynomial.aeval z g = aL := by simpa using hg
  let p : Polynomial target.valuationSubring :=
    g.map (algebraMap base.valuationSubring target.valuationSubring) -
      Polynomial.C aL
  let r : H → target.valuationSubring := fun tau =>
    valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq tau z
  have hr : Function.Injective r := by
    intro tau upsilon htu
    apply Subtype.ext
    exact valuationSubringAutOfUniqueExtension_generator_injective
      (base := base) (target := target) huniq hz htu
  have hp : ∀ tau : H, p.eval (r tau) = 0 := by
    intro tau
    have hmap :
        valuationSubringAlgEquivOfUniqueExtension
            (base := base) (target := target) huniq tau
            (Polynomial.aeval z g) =
          Polynomial.aeval
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq tau z) g := by
      calc
        valuationSubringAlgEquivOfUniqueExtension
              (base := base) (target := target) huniq tau
              (Polynomial.aeval z g) =
            Polynomial.aeval
              (valuationSubringAlgEquivOfUniqueExtension
                (base := base) (target := target) huniq tau z) g :=
          (Polynomial.aeval_algHom_apply
            (valuationSubringAlgEquivOfUniqueExtension
              (base := base) (target := target) huniq tau).toAlgHom z g).symm
        _ = Polynomial.aeval
              (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq tau z) g :=
          congrArg (fun t : target.valuationSubring => Polynomial.aeval t g)
            (show valuationSubringAlgEquivOfUniqueExtension
                (base := base) (target := target) huniq tau z =
              valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq tau z by rfl)
    have hfixed :
        valuationSubringAlgEquivOfUniqueExtension
            (base := base) (target := target) huniq tau aL = aL := by
      apply Subtype.ext
      exact (a : fixedFieldDVF (K := K) H).property tau
    simp only [p, r, Polynomial.eval_sub, Polynomial.eval_map_algebraMap,
      Polynomial.eval_C]
    change Polynomial.aeval
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq tau z) g - aL = 0
    rw [← hmap, hg', hfixed, sub_self]
  have horbit_dvd : subgroupOrbitPolynomialDVF
      (base := base) (target := target) huniq H z ∣ p :=
    fintype_prod_X_sub_C_dvd_of_eval_eq_zero_of_injective_dvf r hr p hp
  let es := valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq sigma
  have hmap_dvd := Polynomial.map_dvd es.toRingHom horbit_dvd
  have heval_dvd := map_dvd (Polynomial.evalRingHom z) hmap_dvd
  have hproduct_dvd_eval :
      cosetGeneratorDisplacementProductDVF
          (base := base) (target := target) huniq H sigma z ∣
        (p.map es.toRingHom).eval z := by
    apply dvd_trans
      (b := (-1) ^ Nat.card H *
        cosetGeneratorDisplacementProductDVF
          (base := base) (target := target) huniq H sigma z)
    · exact dvd_mul_left _ _
    · rw [← subgroupOrbitPolynomialDVF_map_eval_eq_sign_mul_cosetProduct
        (base := base) (target := target) huniq H sigma z]
      exact heval_dvd
  have heval_p : (p.map es.toRingHom).eval z =
      -(valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq sigma aL - aL) := by
    have hcoeffmap :
        (g.map (algebraMap base.valuationSubring target.valuationSubring)).map
            es.toRingHom =
          g.map (algebraMap base.valuationSubring target.valuationSubring) := by
      ext n
      simp [es]
    simp only [p, Polynomial.map_sub, hcoeffmap, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_map_algebraMap, Polynomial.eval_C]
    rw [hg']
    change aL - es aL = -(es aL - aL)
    ring
  rw [heval_p] at hproduct_dvd_eval
  exact dvd_neg.mp hproduct_dvd_eval

/-- The coset product belongs to the image of the actual fixed-field
displacement ideal. -/
theorem cosetGeneratorDisplacementProductDVF_mem_map_fixedFieldDisplacementIdeal
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal]
    (sigma : Gal(L/K)) (z : target.valuationSubring) :
    cosetGeneratorDisplacementProductDVF
        (base := base) (target := target) huniq H sigma z ∈
      Ideal.map (fixedFieldValuationSubringDVFToTarget
        (K := K) (target := target) H)
        (fixedFieldDisplacementIdealDVF
          (base := base) (target := target) huniq H
          (IsGalois.normalAutEquivQuotient H sigma)) := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let f := subgroupOrbitPolynomialDVF
    (base := base) (target := target) huniq H z
  let es := valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq sigma
  let q : Polynomial target.valuationSubring :=
    f.map es.toRingHom - f
  let I := Ideal.map (fixedFieldValuationSubringDVFToTarget
    (K := K) (target := target) H)
    (fixedFieldDisplacementIdealDVF
      (base := base) (target := target) huniq H
      (IsGalois.normalAutEquivQuotient H sigma))
  have hcoeff : ∀ n, q.coeff n ∈ I := by
    intro n
    let c := subgroupOrbitPolynomialCoeffFixedFieldDVF
      (base := base) (target := target) huniq H z n
    have hgen :
        fixedFieldValuationSubringAutDVF
              (base := base) (target := target) huniq H
              (IsGalois.normalAutEquivQuotient H sigma) c - c ∈
          fixedFieldDisplacementIdealDVF
            (base := base) (target := target) huniq H
            (IsGalois.normalAutEquivQuotient H sigma) :=
      Ideal.subset_span ⟨c, rfl⟩
    have hmap := Ideal.mem_map_of_mem
      (fixedFieldValuationSubringDVFToTarget
        (K := K) (target := target) H) hgen
    have hc :
        fixedFieldValuationSubringDVFToTarget
            (K := K) (target := target) H c =
          (subgroupOrbitPolynomialDVF
            (base := base) (target := target) huniq H z).coeff n :=
      rfl
    have hmap' :
        valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma
              (fixedFieldValuationSubringDVFToTarget
                (K := K) (target := target) H c) -
            fixedFieldValuationSubringDVFToTarget
              (K := K) (target := target) H c ∈
          Ideal.map (fixedFieldValuationSubringDVFToTarget
            (K := K) (target := target) H)
            (fixedFieldDisplacementIdealDVF
              (base := base) (target := target) huniq H
              (IsGalois.normalAutEquivQuotient H sigma)) := by
      simpa only [map_sub, fixedFieldToTarget_quotientAut_apply_dvf] using hmap
    rw [hc] at hmap'
    simpa [q, f, es, I, Polynomial.coeff_map] using hmap'
  have hqeval : q.eval z ∈ I :=
    polynomial_eval_mem_ideal_of_coeff_mem_dvf I q z hcoeff
  have hqeval_eq : q.eval z = (-1) ^ Nat.card H *
      cosetGeneratorDisplacementProductDVF
        (base := base) (target := target) huniq H sigma z := by
    rw [show q = (subgroupOrbitPolynomialDVF
        (base := base) (target := target) huniq H z).map
          es.toRingHom -
        subgroupOrbitPolynomialDVF
          (base := base) (target := target) huniq H z by rfl]
    rw [Polynomial.eval_sub,
      subgroupOrbitPolynomialDVF_map_eval_eq_sign_mul_cosetProduct,
      subgroupOrbitPolynomialDVF_eval_self, sub_zero]
  have hsign : (-1) ^ Nat.card H *
      cosetGeneratorDisplacementProductDVF
        (base := base) (target := target) huniq H sigma z ∈ I := by
    rwa [← hqeval_eq]
  exact (I.unit_mul_mem_iff_mem (by simp :
    IsUnit ((-1 : target.valuationSubring) ^ Nat.card H))).mp hsign

/-- The quotient-depth identity, ideal-level form. -/
theorem span_cosetGeneratorDisplacementProduct_eq_map_fixedFieldDisplacementIdeal
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal]
    (sigma : Gal(L/K)) {z : target.valuationSubring}
    (hz : Algebra.adjoin base.valuationSubring
      ({z} : Set target.valuationSubring) = ⊤) :
    Ideal.span (Set.singleton (cosetGeneratorDisplacementProductDVF
        (base := base) (target := target) huniq H sigma z) :
      Set target.valuationSubring) =
      Ideal.map (fixedFieldValuationSubringDVFToTarget
        (K := K) (target := target) H)
        (fixedFieldDisplacementIdealDVF
          (base := base) (target := target) huniq H
          (IsGalois.normalAutEquivQuotient H sigma)) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro d hd
    change d = cosetGeneratorDisplacementProductDVF
      (base := base) (target := target) huniq H sigma z at hd
    subst d
    exact cosetGeneratorDisplacementProductDVF_mem_map_fixedFieldDisplacementIdeal
      (base := base) (target := target) huniq H sigma z
  · rw [Ideal.map_le_iff_le_comap]
    change Ideal.span
      {d | ∃ a : fixedFieldValuationSubringDVF
          (K := K) (target := target) H,
        d = fixedFieldValuationSubringAutDVF
          (base := base) (target := target) huniq H
          (IsGalois.normalAutEquivQuotient H sigma) a - a} ≤ _
    rw [Ideal.span_le]
    rintro d ⟨a, rfl⟩
    change fixedFieldValuationSubringDVFToTarget
        (K := K) (target := target) H
        (fixedFieldValuationSubringAutDVF
          (base := base) (target := target) huniq H
          (IsGalois.normalAutEquivQuotient H sigma) a - a) ∈
      Ideal.span (Set.singleton (cosetGeneratorDisplacementProductDVF
        (base := base) (target := target) huniq H sigma z) :
          Set target.valuationSubring)
    rw [map_sub, fixedFieldToTarget_quotientAut_apply_dvf]
    apply Ideal.mem_span_singleton.mpr
    exact cosetGeneratorDisplacementProductDVF_dvd_fixed_displacement
      (base := base) (target := target) huniq H sigma hz a

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.RamificationNumberRestriction
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# quotient-depth identity over a general DVF

The public endpoint has no generator argument.  The monogenic integral-generator theorem supplies the top
integral generator internally, while the fixed-field ramification number is
the intrinsic value of its displacement ideal.
-/

noncomputable section

universe u v w x

namespace RamificationTheory.HilbertRamification
namespace Higher


variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]
variable [FiniteDimensional K L] [IsGalois K L]

/-- Sum of ramification numbers over the right coset `sigma H`, for a
specified top generator. -/
def cosetRamificationNumberSum
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (sigma : Gal(L/K))
    (z : target.valuationSubring) : ℕ∞ := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  exact ∑ tau : H, ramificationNumberOfUniqueExtension
    (base := base) (target := target) huniq z (sigma * tau)

omit [IsGalois K L] in
/-- The valuation of the coset displacement product is the corresponding
sum of ramification numbers. -/
theorem addVal_cosetGeneratorDisplacementProduct
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (sigma : Gal(L/K))
    (z : target.valuationSubring) :
    IsDiscreteValuationRing.addVal target.valuationSubring
        (cosetGeneratorDisplacementProductDVF
          (base := base) (target := target) huniq H sigma z) =
      cosetRamificationNumberSum
        (base := base) (target := target) huniq H sigma z := by
  classical
  let : Fintype H := Fintype.ofFinite H
  unfold cosetGeneratorDisplacementProductDVF
  simp only [cosetRamificationNumberSum,
    ramificationNumberOfUniqueExtension]
  have hprod : ∀ s : Finset H,
      IsDiscreteValuationRing.addVal target.valuationSubring
          (∏ tau ∈ s,
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq (sigma * tau) z - z)) =
        ∑ tau ∈ s,
          IsDiscreteValuationRing.addVal target.valuationSubring
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq (sigma * tau) z - z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert tau s htau ih =>
        rw [Finset.prod_insert htau, Finset.sum_insert htau,
          IsDiscreteValuationRing.addVal_mul, ih]
  simpa using hprod Finset.univ

variable [Algebra.IsSeparable base.residueField target.residueField]

/-- The canonical coset sum, with its monogenic integral generator hidden. -/
def intrinsicCosetRamificationNumberSum
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (sigma : Gal(L/K)) : ℕ∞ := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  exact ∑ tau : H, intrinsicRamificationNumberOfUniqueExtension
    (base := base) (target := target) huniq (sigma * tau)

/-- States the theorem `cosetRamificationNumberSum_eq_intrinsic`. -/
theorem cosetRamificationNumberSum_eq_intrinsic
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) (sigma : Gal(L/K))
    {z : target.valuationSubring}
    (hz : Algebra.adjoin base.valuationSubring
      ({z} : Set target.valuationSubring) = ⊤) :
    cosetRamificationNumberSum
        (base := base) (target := target) huniq H sigma z =
      intrinsicCosetRamificationNumberSum
        (base := base) (target := target) huniq H sigma := by
  classical
  let : Fintype H := Fintype.ofFinite H
  simp only [cosetRamificationNumberSum,
    intrinsicCosetRamificationNumberSum,
    intrinsicRamificationNumberOfUniqueExtension]
  apply Finset.sum_congr rfl
  intro tau _
  exact ramificationNumberOfUniqueExtension_eq_of_adjoin_eq_top
    (base := base) (target := target) huniq hz
    (chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top
      (base := base) (target := target) huniq) (sigma * tau)

/-- The quotient-depth identity (division-free normalized form).

For `M = L ^ H` and `sigma' = sigma|_M`,

`e(L/M) * i_(M/K)(sigma') = sum_(tau in H) i_(L/K)(sigma tau)`.

The statement also covers the identity, where both sides are infinite. -/
theorem ramificationIndex_nsmul_fixedFieldRamificationNumber_eq_cosetSum
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, w, x, x}
        base target)
    (H : Subgroup Gal(L/K)) [H.Normal]
    (sigma : Gal(L/K)) :
    fixedFieldRamificationIndex
          (target := target) H •
        fixedFieldRamificationNumber
          (base := base) (target := target) huniq H
          (IsGalois.normalAutEquivQuotient H sigma) =
      intrinsicCosetRamificationNumberSum
        (base := base) (target := target) huniq H sigma := by
  let B := fixedFieldValuationSubringDVF (K := K) (target := target) H
  let j := fixedFieldValuationSubringDVFToTarget
    (K := K) (target := target) H
  let q := IsGalois.normalAutEquivQuotient H sigma
  let J := fixedFieldDisplacementIdealDVF
    (base := base) (target := target) huniq H q
  let z := chosenRamificationGeneratorOfUniqueExtension
    (base := base) (target := target) huniq
  let : IsDiscreteValuationRing B :=
    fixedFieldValuationSubringDVF_isDiscreteValuationRing
      (base := base) (target := target) huniq H
  let g : B := Submodule.IsPrincipal.generator J
  have hz : Algebra.adjoin base.valuationSubring
      ({z} : Set target.valuationSubring) = ⊤ :=
    chosenRamificationGeneratorOfUniqueExtension_adjoin_eq_top
      (base := base) (target := target) huniq
  have hspanJ : Ideal.span ({g} : Set B) = J :=
    Submodule.IsPrincipal.span_singleton_generator J
  have hmapJ : Ideal.map j J =
      Ideal.span ({j g} : Set target.valuationSubring) := by
    rw [← hspanJ, Ideal.map_span, Set.image_singleton]
  have hideal :
      Ideal.span (Set.singleton (cosetGeneratorDisplacementProductDVF
          (base := base) (target := target) huniq H sigma z) :
        Set target.valuationSubring) =
        Ideal.span ({j g} : Set target.valuationSubring) := by
    rw [span_cosetGeneratorDisplacementProduct_eq_map_fixedFieldDisplacementIdeal
      (base := base) (target := target) huniq H sigma hz]
    exact hmapJ
  have hadd :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (cosetGeneratorDisplacementProductDVF
            (base := base) (target := target) huniq H sigma z) =
        IsDiscreteValuationRing.addVal target.valuationSubring (j g) :=
    (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).2
      (Ideal.span_singleton_eq_span_singleton.mp hideal)
  have hfixed :
      fixedFieldRamificationNumber
          (base := base) (target := target) huniq H q =
        IsDiscreteValuationRing.addVal B g := by
    unfold fixedFieldRamificationNumber
    dsimp only
  calc
    fixedFieldRamificationIndex
          (target := target) H •
        fixedFieldRamificationNumber
          (base := base) (target := target) huniq H q =
        IsDiscreteValuationRing.addVal target.valuationSubring (j g) := by
      rw [hfixed]
      exact (addVal_fixedFieldValuationSubringToTarget_eq_ramificationIndex_nsmul
        (base := base) (target := target) huniq H g).symm
    _ = IsDiscreteValuationRing.addVal target.valuationSubring
        (cosetGeneratorDisplacementProductDVF
          (base := base) (target := target) huniq H sigma z) := hadd.symm
    _ = cosetRamificationNumberSum
        (base := base) (target := target) huniq H sigma z :=
      addVal_cosetGeneratorDisplacementProduct
        (base := base) (target := target) huniq H sigma z
    _ = intrinsicCosetRamificationNumberSum
        (base := base) (target := target) huniq H sigma :=
      cosetRamificationNumberSum_eq_intrinsic
        (base := base) (target := target) huniq H sigma hz

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.Filtration
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Natural-ceiling subgroup filtrations

Generic order-theoretic infrastructure for extending a natural-number-indexed
subgroup filtration to the real line by the natural-number ceiling.
-/

noncomputable section

namespace RamificationTheory

section IntegerStepFiltration

variable {G : Type*} [Group G]

/-- Extend a subgroup filtration indexed by natural numbers to the real line
by taking the natural-number ceiling.  This is the ceiling-indexed step
filtration relevant to the principal-unit filtration. -/
def natCeilStepFiltration
    (F : ℕ → Subgroup G) (t : ℝ) : Subgroup G :=
  F ⌈t⌉₊

/-- The right-limit subgroup of a natural-ceiling step filtration. -/
def natCeilStepFiltrationAfter
    (F : ℕ → Subgroup G) (t : ℝ) : Subgroup G :=
  ⨆ s : {s : ℝ // t < s}, natCeilStepFiltration F s

/-- A jump of a natural-ceiling step filtration is a strict drop from the
group at the index to its right-limit subgroup. -/
def IsNatCeilStepFiltrationJump
    (F : ℕ → Subgroup G) (t : ℝ) : Prop :=
  natCeilStepFiltration F t ≠ natCeilStepFiltrationAfter F t

/-- An antitone natural-number filtration remains antitone after extension by
the natural-number ceiling. -/
theorem natCeilStepFiltration_antitone
    {F : ℕ → Subgroup G} (hF : Antitone F) :
    Antitone (natCeilStepFiltration F) := by
  intro s t hst
  exact hF (Nat.ceil_mono hst)

/-- The right-limit subgroup of an antitone natural-ceiling filtration lies
in the group at the limiting index. -/
theorem natCeilStepFiltrationAfter_le
    {F : ℕ → Subgroup G} (hF : Antitone F) (t : ℝ) :
    natCeilStepFiltrationAfter F t ≤ natCeilStepFiltration F t := by
  apply iSup_le
  intro s
  exact natCeilStepFiltration_antitone hF (le_of_lt s.property)

/-- At a natural-number index, the right-limit of a ceiling-indexed
antitone filtration is exactly the next group. -/
theorem natCeilStepFiltrationAfter_natCast
    {F : ℕ → Subgroup G} (hF : Antitone F) (n : ℕ) :
    natCeilStepFiltrationAfter F (n : ℝ) = F (n + 1) := by
  apply le_antisymm
  · apply iSup_le
    intro s
    exact hF (Nat.add_one_le_ceil_iff.mpr s.property)
  · let s : {s : ℝ // (n : ℝ) < s} :=
      ⟨((n + 1 : ℕ) : ℝ), by exact_mod_cast Nat.lt_succ_self n⟩
    exact le_iSup_of_le s (by
      simp only [natCeilStepFiltration]
      have hs : (s : ℝ) = (n : ℝ) + 1 := by
        simp [s]
      have hnat : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by
        norm_num
      rw [hs, hnat, Nat.ceil_natCast])

/-- At a natural-number index, being a jump is equivalent to a strict change
between two consecutive groups. -/
theorem isNatCeilStepFiltrationJump_natCast_iff
    {F : ℕ → Subgroup G} (hF : Antitone F) (n : ℕ) :
    IsNatCeilStepFiltrationJump F (n : ℝ) ↔
      F n ≠ F (n + 1) := by
  simp [IsNatCeilStepFiltrationJump, natCeilStepFiltration,
    natCeilStepFiltrationAfter_natCast hF n]

/-- Every jump of an antitone natural-ceiling step filtration is a
nonnegative rational integer. -/
theorem isNatCeilStepFiltrationJump_integer
    {F : ℕ → Subgroup G} (hF : Antitone F) {t : ℝ}
    (ht : IsNatCeilStepFiltrationJump F t) :
    ∃ n : ℕ, t = n := by
  let n : ℕ := ⌈t⌉₊
  by_cases htn : t = (n : ℝ)
  · exact ⟨n, htn⟩
  · have ht_lt_n : t < (n : ℝ) :=
      lt_of_le_of_ne (Nat.le_ceil t) htn
    let s : ℝ := (t + n) / 2
    have hts : t < s := by
      dsimp [s]
      linarith
    have hs_lt_n : s < (n : ℝ) := by
      dsimp [s]
      linarith
    have hceil : ⌈s⌉₊ = n := by
      apply le_antisymm
      · exact Nat.ceil_le.mpr hs_lt_n.le
      · change ⌈t⌉₊ ≤ ⌈s⌉₊
        exact Nat.ceil_mono hts.le
    have hstep :
        natCeilStepFiltration F s = natCeilStepFiltration F t := by
      simp [natCeilStepFiltration, n, hceil]
    exfalso
    apply ht
    apply le_antisymm
    · exact le_iSup_of_le (⟨s, hts⟩ :
        {u : ℝ // t < u}) hstep.symm.le
    · exact natCeilStepFiltrationAfter_le hF t

end IntegerStepFiltration

end RamificationTheory

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.FiniteOrderValuation
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

namespace RamificationTheory.HilbertRamification.ValuationSubring

noncomputable section

universe u v

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- A finite-order element of the valuation-subring decomposition group fixes
all values. The induced map on the canonical value group is monotone, and a
positive iterate equal to the identity forces a monotone map to be the identity. -/
theorem valuation_decomposition_apply_eq_of_isOfFinOrder
    (A : _root_.ValuationSubring L) (σ : decompositionGroup K A)
    (hσ : IsOfFinOrder σ) (x : L) :
    A.valuation ((σ : L ≃ₐ[K] L) x) = A.valuation x := by
  have hle {a b : L} (hab : A.valuation a ≤ A.valuation b) :
      A.valuation ((σ : L ≃ₐ[K] L) a) ≤
        A.valuation ((σ : L ≃ₐ[K] L) b) := by
    obtain ⟨c, hc⟩ := (A.valuation_le_iff a b).1 hab
    apply (A.valuation_le_iff _ _).2
    refine ⟨σ • c, ?_⟩
    change (σ : L ≃ₐ[K] L) (c : L) * (σ : L ≃ₐ[K] L) b =
      (σ : L ≃ₐ[K] L) a
    rw [← map_mul, hc]
  let f : A.ValueGroup → A.ValueGroup := fun γ =>
    A.valuation ((σ : L ≃ₐ[K] L)
      (Function.surjInv A.valuation_surjective γ))
  have hfv (a : L) :
      f (A.valuation a) = A.valuation ((σ : L ≃ₐ[K] L) a) := by
    dsimp only [f]
    apply le_antisymm
    · apply hle
      exact le_of_eq (Function.surjInv_eq A.valuation_surjective _)
    · apply hle
      exact le_of_eq (Function.surjInv_eq A.valuation_surjective _).symm
  have hf : Monotone f := by
    intro a b hab
    apply hle
    simpa only [Function.surjInv_eq] using hab
  have hiter (n : ℕ) (a : L) :
      f^[n] (A.valuation a) = A.valuation (((σ : L ≃ₐ[K] L) ^ n) a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih, hfv, pow_succ', AlgEquiv.mul_apply]
  obtain ⟨n, hn, hσn⟩ := hσ.exists_pow_eq_one
  have hσn' : (σ : L ≃ₐ[K] L) ^ n = 1 :=
    congrArg (fun τ : decompositionGroup K A => (τ : L ≃ₐ[K] L)) hσn
  have hperiod : f^[n] (A.valuation x) = A.valuation x := by
    rw [hiter, hσn', AlgEquiv.one_apply]
  have hcomm : Function.Commute f id := fun _ => rfl
  have hfixed : f (A.valuation x) = A.valuation x :=
    (hcomm.iterate_pos_eq_iff_map_eq hf strictMono_id hn).1 (by simpa only [Function.iterate_id, id_eq] using hperiod)
  rwa [hfv] at hfixed

/-- Each finite-order inertia element lies in the actual value-trivial subgroup. -/
theorem mem_valueTrivialInertiaGroup_of_isOfFinOrder
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A)
    (hσ : IsOfFinOrder σ) : σ ∈ valueTrivialInertiaGroup K A := by
  change ∀ x : Lˣ,
    valueDisplacementClass K A (σ : decompositionGroup K A) x = 1
  intro x
  rw [valueDisplacementClass_eq_one_iff, A.mem_unitGroup_iff]
  simp only [automorphismUnitQuotient, Units.val_div_eq_div_val]
  change A.valuation
    ((((σ : decompositionGroup K A) : L ≃ₐ[K] L) (x : L)) / (x : L)) = 1
  rw [map_div₀, valuation_decomposition_apply_eq_of_isOfFinOrder K A
    (σ : decompositionGroup K A)
    ((inertiaGroup K A).subtype.isOfFinOrder hσ)]
  exact div_self (A.valuation.ne_zero_iff.mpr x.ne_zero)

/-- Finite inertia acts trivially on the actual value group, without any
finiteness assumption on the full group of field automorphisms. -/
theorem valueTrivialInertiaGroup_eq_top_of_finite
    (A : _root_.ValuationSubring L) [Finite (inertiaGroup K A)] :
    valueTrivialInertiaGroup K A = ⊤ := by
  apply top_unique
  intro σ _
  exact mem_valueTrivialInertiaGroup_of_isOfFinOrder K A σ (isOfFinOrder_of_finite σ)

end

end RamificationTheory.HilbertRamification.ValuationSubring

end
