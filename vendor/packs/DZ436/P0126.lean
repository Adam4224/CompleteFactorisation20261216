-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0071
public import DZ436.P0075
public import Mathlib.NumberTheory.Padics.RingHoms
public import DZ436.P0052
public import DZ436.P0104

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PowerIndex
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Power-index computations for complete discrete valuation fields

This LubinTate consumer specializes the public commutative-group power-index
API to the unit and principal-unit decompositions of a complete discrete
valuation field.
-/

noncomputable section

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory

namespace LocalFieldTheory.DiscreteValuationField

section CompleteDVF

universe u v

variable {K : Type u} [Field K]

/-- The Teichmüller root factor is finite because it is equivalent to the
unit group of the finite residue field. -/
noncomputable instance finite_residueRootsOfUnityGroup
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] :
    Finite
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :=
  Finite.of_equiv F.residueFieldˣ
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits
      F).symm.toEquiv

/-- A nonzero power has only finitely many roots in the valuation-ring unit
group, by injectivity of `O_Kˣ → Kˣ`. -/
noncomputable instance finite_valuationSubringUnits_nthPowerKernel
    (F : CompleteDVF.{u, v} K) (n : ℕ) [NeZero n] :
    Finite ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) := by
  apply LocalFieldTheory.finite_nthPowerKernel_of_injective F.valuationSubringˣ Kˣ n
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.valuationSubringUnitsToFieldUnits F)
  intro a b hab
  apply Units.ext
  apply Subtype.ext
  simpa only [CompleteDVF.coe_valuationSubringUnitsToFieldUnits_apply] using
    congrArg (fun z : Kˣ => (z : K)) hab

/-- A nonzero power has finite kernel on the first principal-unit subgroup. -/
noncomputable instance finite_principalUnits_nthPowerKernel
    (F : CompleteDVF.{u, v} K) (n : ℕ) [NeZero n] :
    Finite
      ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) := by
  apply LocalFieldTheory.finite_nthPowerKernel_of_injective
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)
    F.valuationSubringˣ n
    ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1).subtype
  exact Subtype.val_injective

/-- Finiteness of the principal-unit power quotient implies finiteness of
the full valuation-ring unit quotient through the root/principal product
decomposition. -/
noncomputable instance finite_valuationSubringUnits_nthPowerQuotient
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] (n : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)] :
    Finite (F.valuationSubringˣ ⧸ (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) := by
  let e :
      F.valuationSubringˣ ≃*
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F).symm
  exact LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv
    F.valuationSubringˣ
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)
    n e

/-- Finiteness of the principal-unit power quotient, together with a chosen
uniformizer, explicitly yields finiteness of the full field-unit quotient.
This remains a constructor rather than a global instance so the analytic
finite boundary stays visible to callers. -/
theorem finite_fieldUnits_nthPowerQuotient_of_finite_principalUnits
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (n : ℕ) [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)] :
    Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) := by
  let eField :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃*
        Kˣ :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ
  let eUnits :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
        F.valuationSubringˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F
  let e :
      Kˣ ≃* F.valuationSubringˣ × Multiplicative ℤ :=
    eField.symm.trans
      (MulEquiv.prodCongr eUnits (MulEquiv.refl (Multiplicative ℤ)))
  exact LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv_units_prod_int
    Kˣ F.valuationSubringˣ e

/-- The local-field power-index formula, first equality: after choosing a
uniformizer, the field-unit `n`-th-power quotient has the unit quotient as a
factor and the uniformizer direction contributes exactly `n`. -/
theorem card_fieldUnits_nthPowerQuotient_eq_mul_unit_nthPowerQuotient
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (n : ℕ) [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite (F.valuationSubringˣ ⧸ (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range)] :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) := by
  let eField :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃*
        Kˣ :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ
  let eUnits :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
        F.valuationSubringˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F
  let e :
      Kˣ ≃* F.valuationSubringˣ × Multiplicative ℤ :=
    eField.symm.trans
      (MulEquiv.prodCongr eUnits (MulEquiv.refl (Multiplicative ℤ)))
  exact
    LocalFieldTheory.card_nthPowerQuotient_eq_mul_of_mulEquiv_units_prod_int
      Kˣ F.valuationSubringˣ (NeZero.ne n) e

/-- The local-field power-index formula, unit-decomposition reduction: the unit
`n`-th-power quotient splits into the residue root-of-unity factor and the
first principal-unit factor. -/
theorem card_unit_nthPowerQuotient_eq_mul_roots_principalUnit_nthPowerQuotient
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] (n : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)] :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ⧸
            (powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).range) *
        Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) := by
  let e :
      F.valuationSubringˣ ≃*
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F).symm
  exact
    LocalFieldTheory.card_nthPowerQuotient_eq_mul_of_mulEquiv_prod
      F.valuationSubringˣ
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) n e

/-- On the finite Teichmuller root factor, the `n`-th-power quotient has the
same size as the subgroup killed by `n`. -/
theorem card_residueRoots_nthPowerQuotient_eq_nthPowerKernel
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] (n : ℕ) :
    Nat.card
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ⧸
          (powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).range) =
      Nat.card
        ((powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).ker) := by
  classical
  let e :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ≃*
        F.residueFieldˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits
      F
  have :
      Finite (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :=
    Finite.of_equiv F.residueFieldˣ e.symm.toEquiv
  exact
    LocalFieldTheory.card_nthPowerQuotient_eq_nthPowerKernel
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) n

/-- The `n`-torsion kernel of the full unit group splits into the finite
Teichmuller root factor and the first principal-unit factor. -/
theorem card_unit_nthPowerKernel_eq_mul_roots_principalUnit_nthPowerKernel
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] (n : ℕ) [NeZero n] :
    Nat.card
        ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) =
      Nat.card
          ((powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).ker) *
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) := by
  let e :
      F.valuationSubringˣ ≃*
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 :=
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F).symm
  exact
    LocalFieldTheory.card_nthPowerKernel_eq_mul_of_mulEquiv_prod
      F.valuationSubringˣ
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) n e

/-- For nonzero `n`, the field-unit `n`-torsion kernel is the unit
`n`-torsion kernel; the uniformizer direction has no nontrivial finite
`n`-torsion. -/
theorem card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (n : ℕ) [NeZero n] :
    Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) := by
  let eField :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃*
        Kˣ :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
      F hπ
  let eUnits :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
        F.valuationSubringˣ :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
      F
  let e :
      Kˣ ≃* F.valuationSubringˣ × Multiplicative ℤ :=
    eField.symm.trans
      (MulEquiv.prodCongr eUnits (MulEquiv.refl (Multiplicative ℤ)))
  exact
    LocalFieldTheory.card_nthPowerKernel_eq_of_mulEquiv_units_prod_int
      Kˣ F.valuationSubringˣ (NeZero.ne n) e

/-- For nonzero `n`, the field-unit `n`-torsion kernel is the product of the
Teichmuller `n`-torsion kernel and the first principal-unit `n`-torsion
kernel.  This is the group-theoretic `μ_n(K)` decomposition behind
the local-field power-index formula. -/
theorem card_fieldUnits_nthPowerKernel_eq_mul_roots_principalUnit_nthPowerKernel
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (n : ℕ) [NeZero n] :
    Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) =
      Nat.card
          ((powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).ker) *
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) := by
  rw [card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F := F) hπ n]
  rw [card_unit_nthPowerKernel_eq_mul_roots_principalUnit_nthPowerKernel
    (F := F) n]

/-- The local-field power-index formula, unit-index reduction after identifying the finite
root-of-unity quotient with its `n`-torsion kernel.  The remaining analytic
input is the principal-unit factor, supplied by the field-unit structure theorem. -/
theorem card_unit_nthPowerQuotient_eq_mul_rootsKernel_principalUnit_nthPowerQuotient
    (F : CompleteDVF.{u, v} K) [Finite F.residueField] (n : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)] :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card
          ((powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).ker) *
        Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) := by
  rw [card_unit_nthPowerQuotient_eq_mul_roots_principalUnit_nthPowerQuotient,
    card_residueRoots_nthPowerQuotient_eq_nthPowerKernel]

/-- The local-field power-index formula, unit-index form reduced to the analytic principal-unit
input.  If the field-unit structure theorem supplies the principal-unit quotient as its
`n`-torsion kernel times a defect factor `c`, then the same defect multiplies
the full unit `n`-torsion kernel. -/
theorem card_unit_nthPowerQuotient_eq_mul_unitKernel_of_principalUnit_index
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {n c : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) * c) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) * c := by
  rw [card_unit_nthPowerQuotient_eq_mul_rootsKernel_principalUnit_nthPowerQuotient]
  rw [hprincipal]
  rw [card_unit_nthPowerKernel_eq_mul_roots_principalUnit_nthPowerKernel]
  ring

/-- The local-field power-index formula, unit-index residue-power specialization.  This is the
unit-index formula once the analytic principal-unit input identifies the
defect factor with the appropriate residue-cardinality power. -/
theorem card_unit_nthPowerQuotient_eq_mul_unitKernel_residue_pow
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {n a : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) *
          Nat.card F.residueField ^ a) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) *
        Nat.card F.residueField ^ a :=
  card_unit_nthPowerQuotient_eq_mul_unitKernel_of_principalUnit_index
    (F := F) hprincipal

/-- Unit-index form with the kernel rewritten as the full field-unit
`n`-torsion kernel.  For nonzero `n`, the uniformizer direction contributes no
torsion, so this is the exact kernel appearing in the local-field power-index formula. -/
theorem card_unit_nthPowerQuotient_eq_mul_fieldKernel_of_principalUnit_index
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n c : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) * c) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) * c := by
  rw [card_unit_nthPowerQuotient_eq_mul_unitKernel_of_principalUnit_index
    (F := F) hprincipal]
  rw [card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F := F) hπ n]

/-- Residue-power specialization of the unit-index formula with the kernel
written as the full field-unit `n`-torsion kernel. -/
theorem card_unit_nthPowerQuotient_eq_mul_fieldKernel_residue_pow
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n a : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) *
          Nat.card F.residueField ^ a) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
        Nat.card F.residueField ^ a :=
  card_unit_nthPowerQuotient_eq_mul_fieldKernel_of_principalUnit_index
    (F := F) hπ hprincipal

/-- The local-field power-index formula, field-unit index reduced to the finite root factor and the
principal-unit factor.  The uniformizer contributes `n`; the finite
root-of-unity factor is already expressed as its `n`-torsion kernel. -/
theorem card_fieldUnits_nthPowerQuotient_eq_mul_rootsKernel_principalUnit_nthPowerQuotient
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (n : ℕ) [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)] :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n *
        (Nat.card
            ((powMonoidHom n : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) →* (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)).ker) *
          Nat.card
            ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
              (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)) := by
  rw [card_fieldUnits_nthPowerQuotient_eq_mul_unit_nthPowerQuotient
    (F := F) hπ n]
  rw [card_unit_nthPowerQuotient_eq_mul_rootsKernel_principalUnit_nthPowerQuotient
    (F := F) n]

/-- Principal-unit index reduction from an explicit `n`-th-power image level:
if the `n`-th powers in `U^1` are exactly `U^m`, then the principal-unit
`n`-th-power quotient has the same cardinality as `U^1/U^m`. -/
theorem card_principalUnit_nthPowerQuotient_eq_subquotient_of_image_eq
    (F : CompleteDVF.{u, v} K) (n m : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotient
        1 m)]
    (hpow :
      (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range =
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) m).subgroupOf ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotient
          1 m) := by
  let U :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration
      F
  let : Finite
      (U.principalUnitSubgroup 1 ⧸
        (U.principalUnitSubgroup m).subgroupOf
          (U.principalUnitSubgroup 1)) :=
    Finite.of_equiv (U.principalUnitSubquotient 1 m)
      (U.principalUnitSubquotientConcreteEquiv 1 m).toEquiv
  calc
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          (U.principalUnitSubgroup 1 ⧸
            (U.principalUnitSubgroup m).subgroupOf
              (U.principalUnitSubgroup 1)) := by
      exact Nat.card_congr
        (QuotientGroup.quotientMulEquivOfEq hpow).toEquiv
    _ = Nat.card (U.principalUnitSubquotient 1 m) :=
      Nat.card_congr
        (U.principalUnitSubquotientConcreteEquiv 1 m).symm.toEquiv

/-- Cardinality form of the preceding reduction after the finite-filtration
counting of `U^1/U^m`: once the analytic input identifies the image of the
`n`-th-power map on `U^1` with `U^m`, the quotient has size `#k^(m-1)`. -/
theorem card_principalUnit_nthPowerQuotient_eq_residue_pow_of_image_eq
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n m : ℕ} (hm : 1 ≤ m)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hpow :
      (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range =
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) m).subgroupOf ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
      Nat.card F.residueField ^ (m - 1) := by
  let : Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotient
        1 m) :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.finite_principalUnitSubquotient_of_finite_residue
      F 1 m
  rw [card_principalUnit_nthPowerQuotient_eq_subquotient_of_image_eq
    (F := F) n m hpow]
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.card_principalUnitSubquotient_one_eq_residue_pow_of_uniformizer
      F hπ hm

/-- The field-unit structure theorem logarithmic transport, principal-unit form: any
multiplicative logarithm equivalence from `U¹` to an additive group identifies
the principal-unit `n`-th-power quotient with the additive quotient by
`n`-fold multiples. -/
theorem card_principalUnit_nthPowerQuotient_eq_additive_nsmulQuotient_of_logEquiv
    (F : CompleteDVF.{u, v} K)
    (A : Type*) [AddCommGroup A]
    (n : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) :=
  LocalFieldTheory.card_nthPowerQuotient_eq_additive_nsmulQuotient_of_mulEquiv
    (A := A) (G := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) n e

/-- The field-unit structure theorem logarithmic transport, kernel form: under the same
principal-unit logarithm equivalence, the principal-unit `n`-torsion kernel
has the same cardinality as the additive kernel of `x ↦ n • x`. -/
theorem card_principalUnit_nthPowerKernel_eq_additive_nsmulKernel_of_logEquiv
    (F : CompleteDVF.{u, v} K)
    (A : Type*) [AddCommGroup A]
    (n : ℕ) [NeZero n]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A) :
    Nat.card ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) =
      Nat.card (LocalFieldTheory.nsmulAddKernel A n) :=
  LocalFieldTheory.card_nthPowerKernel_eq_additive_nsmulKernel_of_mulEquiv
    (A := A) (G := (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) n e

/-- The field-unit structure theorem logarithmic transport with a named additive image:
if additive `n`-fold multiples are identified with a subgroup `B`, then the
principal-unit quotient is the corresponding additive quotient. -/
theorem card_principalUnit_nthPowerQuotient_eq_additive_quotient_of_logEquiv_nsmulAddSubgroup_eq
    (F : CompleteDVF.{u, v} K)
    (A : Type*) [AddCommGroup A]
    (n : ℕ)
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (B : AddSubgroup A)
    [Finite (A ⧸ B)]
    (hB : LocalFieldTheory.nsmulAddSubgroup A n = B) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
      Nat.card (A ⧸ B) := by
  rw [card_principalUnit_nthPowerQuotient_eq_additive_nsmulQuotient_of_logEquiv
    (F := F) (A := A) n e]
  rw [hB]

/-- The field-unit structure theorem logarithmic transport in kernel-factor form: after a
principal-unit logarithm equivalence, a finite additive kernel/cokernel
calculation immediately supplies the kernel times defect factor used by
the local-field power-index formula. -/
theorem card_principalUnit_nthPowerQuotient_eq_mul_kernel_of_logEquiv
    (F : CompleteDVF.{u, v} K)
    (A : Type*) [AddCommGroup A]
    (n c : ℕ) [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * c) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
      Nat.card ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) * c := by
  rw [card_principalUnit_nthPowerQuotient_eq_additive_nsmulQuotient_of_logEquiv
    (F := F) (A := A) n e]
  rw [hadd]
  rw [card_principalUnit_nthPowerKernel_eq_additive_nsmulKernel_of_logEquiv
    (F := F) (A := A) n e]

/-- The field-unit structure theorem logarithmic transport in the residue-defect form used in
the local-field power-index formula: after a logarithm identifies `U¹` with an additive group, an
additive kernel/cokernel calculation with defect `#k^a` gives the
principal-unit kernel times the same residue-power defect. -/
theorem card_principalUnit_nthPowerQuotient_eq_mul_kernel_residue_pow_of_logEquiv
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    (A : Type*) [AddCommGroup A]
    (n a : ℕ) [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * Nat.card F.residueField ^ a) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
      Nat.card ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) *
        Nat.card F.residueField ^ a :=
  card_principalUnit_nthPowerQuotient_eq_mul_kernel_of_logEquiv
    (F := F) (A := A) n (Nat.card F.residueField ^ a) e hadd

/-- The field-unit structure theorem defect-level wrapper in the kernel-factor form needed by
the local-field power-index formula, in the common case where the principal-unit `n`-torsion kernel
is trivial.  The remaining input is the analytic image calculation
`(U¹)^n = U^(a+1)`. -/
theorem card_principalUnit_nthPowerQuotient_eq_mul_kernel_residue_pow_of_image_eq_succ_of_kernel_one
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n a : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hkernel :
      Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) = 1)
    (hpow :
      (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range =
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (a + 1)).subgroupOf
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    Nat.card
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
          (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) *
        Nat.card F.residueField ^ a := by
  rw [hkernel, one_mul]
  simpa using
    card_principalUnit_nthPowerQuotient_eq_residue_pow_of_image_eq
      (F := F) hπ (n := n) (m := a + 1)
      (Nat.succ_le_succ (Nat.zero_le a)) hpow

/-- The local-field power-index formula unit-index specialization from an explicit principal-unit
image level and a trivial principal-unit `n`-torsion kernel. -/
theorem PowerIndex.unitQuotient_residuePow_of_principalImage
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n a : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hkernel :
      Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) = 1)
    (hpow :
      (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range =
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (a + 1)).subgroupOf
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) *
        Nat.card F.residueField ^ a :=
  card_unit_nthPowerQuotient_eq_mul_unitKernel_residue_pow
    (F := F)
    (hprincipal :=
      card_principalUnit_nthPowerQuotient_eq_mul_kernel_residue_pow_of_image_eq_succ_of_kernel_one
        (F := F) hπ (n := n) (a := a) hkernel hpow)

/-- The local-field power-index formula, unit-index form fed directly by a principal-unit logarithm
equivalence and an additive kernel/cokernel calculation. -/
theorem card_unit_nthPowerQuotient_eq_mul_unitKernel_of_logEquiv
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    (A : Type*) [AddCommGroup A]
    {n c : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * c) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) * c :=
  card_unit_nthPowerQuotient_eq_mul_unitKernel_of_principalUnit_index
    (F := F)
    (hprincipal :=
      card_principalUnit_nthPowerQuotient_eq_mul_kernel_of_logEquiv
        (F := F) (A := A) n c e hadd)

/-- The local-field power-index formula, residue-power unit-index form fed directly by a
principal-unit logarithm equivalence. -/
theorem card_unit_nthPowerQuotient_eq_mul_unitKernel_residue_pow_of_logEquiv
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    (A : Type*) [AddCommGroup A]
    {n a : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * Nat.card F.residueField ^ a) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) *
        Nat.card F.residueField ^ a :=
  card_unit_nthPowerQuotient_eq_mul_unitKernel_of_logEquiv
    (F := F) (A := A) (n := n) (c := Nat.card F.residueField ^ a) e hadd

/-- The local-field power-index formula reduced to the analytic principal-unit index statement.
If the field-unit structure theorem supplies the principal-unit quotient as its `n`-torsion
kernel times a defect factor `c`, then the field-unit quotient is `n` times
the field-unit `n`-torsion kernel times the same defect. -/
theorem card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_principalUnit_index
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n c : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) * c) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) * c) := by
  rw [card_fieldUnits_nthPowerQuotient_eq_mul_rootsKernel_principalUnit_nthPowerQuotient
    (F := F) hπ n]
  rw [hprincipal]
  rw [card_fieldUnits_nthPowerKernel_eq_mul_roots_principalUnit_nthPowerKernel
    (F := F) hπ n]
  ring

/-- The local-field power-index formula, field-index form fed directly by a principal-unit logarithm
equivalence and an additive kernel/cokernel calculation. -/
theorem card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_logEquiv
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (A : Type*) [AddCommGroup A]
    {n c : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * c) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) * c) :=
  card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_principalUnit_index
    (F := F) hπ
    (hprincipal :=
      card_principalUnit_nthPowerQuotient_eq_mul_kernel_of_logEquiv
        (F := F) (A := A) n c e hadd)

/-- The local-field power-index formula in the residue-power defect form expected from
the field-unit structure theorem: once the principal-unit quotient is known to be its
`n`-torsion kernel times `#k^a`, the field-unit quotient has the same defect
factor and the additional uniformizer factor `n`. -/
theorem card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_residue_pow
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n a : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hprincipal :
      Nat.card
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
            (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range) =
        Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) *
          Nat.card F.residueField ^ a) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n *
        (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
          Nat.card F.residueField ^ a) :=
  card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_principalUnit_index
    (F := F) hπ hprincipal

/-- The local-field power-index formula, residue-power field-index form fed directly by a
principal-unit logarithm equivalence.  This is the public bridge from the
additive principal-unit calculation to the final field-unit index formula. -/
theorem card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_residue_pow_of_logEquiv
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (A : Type*) [AddCommGroup A]
    {n a : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃* Multiplicative A)
    (hadd :
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) =
        Nat.card (LocalFieldTheory.nsmulAddKernel A n) * Nat.card F.residueField ^ a) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n *
        (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
          Nat.card F.residueField ^ a) :=
  card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_logEquiv
    (F := F) hπ (A := A) (n := n) (c := Nat.card F.residueField ^ a)
    e hadd

/-- The local-field power-index formula field-index specialization from an explicit principal-unit
image level and a trivial principal-unit `n`-torsion kernel. -/
theorem PowerIndex.fieldQuotient_residuePow_of_principalImage
    (F : CompleteDVF.{u, v} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {n a : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (hkernel :
      Nat.card
          ((powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).ker) = 1)
    (hpow :
      (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range =
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) (a + 1)).subgroupOf
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n *
        (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
          Nat.card F.residueField ^ a) :=
  card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_residue_pow
    (F := F) hπ
    (hprincipal :=
      card_principalUnit_nthPowerQuotient_eq_mul_kernel_residue_pow_of_image_eq_succ_of_kernel_one
        (F := F) hπ (n := n) (a := a) hkernel hpow)

end CompleteDVF

end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PadicPowerIndex
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The `n`-fold multiple quotient of `Z_p`

This is the free p-adic factor in the local-field structure theory, the local-field power-index formula.
-/

noncomputable section

universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory

namespace LocalFieldTheory.DiscreteValuationField

variable {p : ℕ} [Fact p.Prime]

/-- The normalized local absolute value of a natural number in a degree-`d`
mixed-characteristic local field.  Since `d = ef` and `q = p^f`, this is
exactly `q^(-e v_p(n))`, the normalized factor `|n|_𝔭`. -/
def normalizedLocalNatAbs (p d n : ℕ) : ℚ :=
  (p : ℚ) ^ (-(d * padicValNat p n : ℕ) : ℤ)

omit [Fact p.Prime] in
/-- The reciprocal of the normalized local absolute value is the integral
defect factor occurring in the local-field power-index formula. -/
theorem one_div_normalizedLocalNatAbs (d n : ℕ) :
    1 / normalizedLocalNatAbs p d n =
      (p ^ (d * padicValNat p n) : ℕ) := by
  simp [normalizedLocalNatAbs, div_eq_mul_inv]
  norm_cast

/-- Additive `n`-fold multiples in `Z_p` are the principal ideal generated
by the natural number `n`. -/
theorem nsmulAddSubgroup_padicInt_eq_span (n : ℕ) :
    LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n =
      (Ideal.span ({(n : ℤ_[p])} : Set ℤ_[p])).toAddSubgroup := by
  ext x
  rw [LocalFieldTheory.mem_nsmulAddSubgroup_iff]
  change (∃ y : ℤ_[p], n • y = x) ↔
    x ∈ Ideal.span ({(n : ℤ_[p])} : Set ℤ_[p])
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    simp [nsmul_eq_mul]
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    simp [nsmul_eq_mul]

/-- The valuation of a nonzero natural number in `Z_p` is `v_p(n)`. -/
theorem padicInt_valuation_natCast (n : ℕ) :
    (n : ℤ_[p]).valuation = padicValNat p n := by
  have h : (((n : ℤ_[p]) : ℚ_[p])).valuation =
      (padicValNat p n : ℤ) := by
    simpa only [PadicInt.coe_natCast, Nat.padicValNat_def] using
      Padic.valuation_natCast (p := p) n
  rw [PadicInt.valuation_coe] at h
  exact_mod_cast h

/-- A nonzero natural number generates the same ideal in `Z_p` as the
corresponding power of `p`. -/
theorem padicInt_span_natCast_eq_span_p_pow_padicValNat
    (n : ℕ) (hn : n ≠ 0) :
    Ideal.span ({(n : ℤ_[p])} : Set ℤ_[p]) =
      Ideal.span ({(p : ℤ_[p]) ^ padicValNat p n} : Set ℤ_[p]) := by
  rw [Ideal.span_singleton_eq_span_singleton]
  have hnZ : (n : ℤ_[p]) ≠ 0 := by exact_mod_cast hn
  have hfactor := PadicInt.unitCoeff_spec hnZ
  rw [padicInt_valuation_natCast] at hfactor
  rw [hfactor]
  exact associated_unit_mul_left _ _ (PadicInt.unitCoeff hnZ).isUnit

/-- The subgroup of `n`-fold multiples is the kernel of reduction modulo
`p ^ v_p(n)`. -/
theorem nsmulAddSubgroup_padicInt_eq_ker_toZModPow
    (n : ℕ) (hn : n ≠ 0) :
    LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n =
      (PadicInt.toZModPow (p := p) (padicValNat p n)).toAddMonoidHom.ker := by
  rw [nsmulAddSubgroup_padicInt_eq_span,
    padicInt_span_natCast_eq_span_p_pow_padicValNat n hn,
    ← PadicInt.ker_toZModPow]
  rfl

/-- The additive quotient `Z_p / n Z_p` is the expected finite cyclic
group of order `p ^ v_p(n)`. -/
noncomputable def padicIntNsmulQuotientEquivZMod
    (n : ℕ) (hn : n ≠ 0) :
    ℤ_[p] ⧸ LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n ≃+
      ZMod (p ^ padicValNat p n) := by
  let f : ℤ_[p] →+ ZMod (p ^ padicValNat p n) :=
    (PadicInt.toZModPow (p := p) (padicValNat p n)).toAddMonoidHom
  have hf : Function.Surjective f :=
    ZMod.ringHom_surjective
      (PadicInt.toZModPow (p := p) (padicValNat p n))
  have hker : LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n = f.ker := by
    simpa [f] using nsmulAddSubgroup_padicInt_eq_ker_toZModPow
      (p := p) n hn
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

/-- The quotient `Z_p / n Z_p` is finite for nonzero `n`, transported from
its canonical `ZMod` model. -/
noncomputable instance finite_padicInt_nsmulQuotient
    (n : ℕ) [NeZero n] :
    Finite (ℤ_[p] ⧸ LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n) :=
  Finite.of_equiv (ZMod (p ^ padicValNat p n))
    (padicIntNsmulQuotientEquivZMod (p := p) n (NeZero.ne n)).symm.toEquiv

/-- Cardinality of the one-dimensional p-adic free-factor quotient. -/
theorem card_padicInt_nsmulQuotient
    (n : ℕ) [NeZero n] :
    Nat.card (ℤ_[p] ⧸ LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n) =
      p ^ padicValNat p n := by
  rw [Nat.card_congr (padicIntNsmulQuotientEquivZMod
    (p := p) n (NeZero.ne n)).toEquiv, Nat.card_zmod]

/-- Coordinatewise reduction identifies the quotient of an arbitrary product
of copies of `Z_p` by `n`-fold multiples with a product of finite cyclic
groups. -/
noncomputable def padicIntPiNsmulQuotientEquiv
    {ι : Type u} (n : ℕ) (hn : n ≠ 0) :
    (ι → ℤ_[p]) ⧸ LocalFieldTheory.nsmulAddSubgroup (ι → ℤ_[p]) n ≃+
      (ι → ZMod (p ^ padicValNat p n)) := by
  let a := padicValNat p n
  let f : (ι → ℤ_[p]) →+ (ι → ZMod (p ^ a)) :=
    { toFun := fun x i => PadicInt.toZModPow a (x i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  have hf : Function.Surjective f := by
    intro y
    have hcoord : ∀ i : ι, ∃ x : ℤ_[p],
        PadicInt.toZModPow a x = y i := by
      intro i
      exact ZMod.ringHom_surjective (PadicInt.toZModPow a) (y i)
    choose x hx using hcoord
    refine ⟨x, ?_⟩
    ext i
    exact hx i
  have hkerOne : LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n =
      (PadicInt.toZModPow (p := p) a).toAddMonoidHom.ker := by
    simpa [a] using nsmulAddSubgroup_padicInt_eq_ker_toZModPow
      (p := p) n hn
  have hker : LocalFieldTheory.nsmulAddSubgroup (ι → ℤ_[p]) n = f.ker := by
    ext x
    constructor
    · intro hx
      rw [LocalFieldTheory.mem_nsmulAddSubgroup_iff] at hx
      rcases hx with ⟨y, rfl⟩
      change f (n • y) = 0
      ext i
      have hi : n • y i ∈ LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n :=
        (LocalFieldTheory.mem_nsmulAddSubgroup_iff (A := ℤ_[p])).2 ⟨y i, rfl⟩
      rw [hkerOne] at hi
      exact hi
    · intro hx
      change f x = 0 at hx
      have hcoord : ∀ i : ι, ∃ y : ℤ_[p], n • y = x i := by
        intro i
        rw [← LocalFieldTheory.mem_nsmulAddSubgroup_iff]
        rw [hkerOne]
        change PadicInt.toZModPow a (x i) = 0
        exact congrFun hx i
      choose y hy using hcoord
      rw [LocalFieldTheory.mem_nsmulAddSubgroup_iff]
      refine ⟨y, ?_⟩
      funext i
      exact hy i
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

/-- A finite product of nonzero scalar quotients of `Z_p` is finite. -/
noncomputable instance finite_padicInt_finPi_nsmulQuotient
    (d n : ℕ) [NeZero n] :
    Finite ((Fin d → ℤ_[p]) ⧸
      LocalFieldTheory.nsmulAddSubgroup (Fin d → ℤ_[p]) n) :=
  Finite.of_equiv
    (Fin d → ZMod (p ^ padicValNat p n))
    (padicIntPiNsmulQuotientEquiv
      (p := p) (ι := Fin d) n (NeZero.ne n)).symm.toEquiv

/-- A finite product of `d` copies contributes the expected
`p^(d v_p(n))` factor. -/
theorem card_padicInt_finPi_nsmulQuotient
    (d n : ℕ) [NeZero n] :
    Nat.card ((Fin d → ℤ_[p]) ⧸
        LocalFieldTheory.nsmulAddSubgroup (Fin d → ℤ_[p]) n) =
      p ^ (d * padicValNat p n) := by
  rw [Nat.card_congr
    (padicIntPiNsmulQuotientEquiv
      (p := p) (ι := Fin d) n (NeZero.ne n)).toEquiv,
    Nat.card_pi]
  simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← pow_mul, Nat.mul_comm]

/-- If `n` is nonzero and prime to `p`, the quotient of an arbitrary product
of copies of `Z_p` is finite (indeed, a singleton). -/
noncomputable instance finite_padicInt_pi_nsmulQuotient_of_coprime
    {ι : Type u} (n : ℕ) [NeZero n] [Fact (Nat.Coprime n p)] :
    Finite ((ι → ℤ_[p]) ⧸ LocalFieldTheory.nsmulAddSubgroup (ι → ℤ_[p]) n) := by
  have hpnd : ¬ p ∣ n :=
    (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp
      (Fact.out : Nat.Coprime n p).symm
  have hv : padicValNat p n = 0 := by
    simpa only [Nat.padicValNat_def] using (multiplicity_eq_zero_of_not_dvd hpnd)
  let target := ι → ZMod (p ^ padicValNat p n)
  let toUnit : target → PUnit := fun _ => PUnit.unit
  have hsub : Subsingleton target := by
    dsimp only [target]
    rw [hv, pow_zero]
    infer_instance
  let : Finite target :=
    Finite.of_injective toUnit fun x y _ => hsub.elim x y
  exact Finite.of_equiv target
    (padicIntPiNsmulQuotientEquiv
      (p := p) (ι := ι) n (NeZero.ne n)).symm.toEquiv

/-- If `n` is prime to `p`, multiplication by `n` is surjective on an
arbitrary product of copies of `Z_p`; hence the quotient is trivial. -/
theorem card_padicInt_pi_nsmulQuotient_of_coprime
    {ι : Type u} (n : ℕ) [NeZero n] [Fact (Nat.Coprime n p)] :
    Nat.card ((ι → ℤ_[p]) ⧸
        LocalFieldTheory.nsmulAddSubgroup (ι → ℤ_[p]) n) = 1 := by
  rw [Nat.card_congr
    (padicIntPiNsmulQuotientEquiv (p := p) (ι := ι) n (NeZero.ne n)).toEquiv]
  have hpnd : ¬ p ∣ n :=
    (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp
      (Fact.out : Nat.Coprime n p).symm
  have hv : padicValNat p n = 0 := by
    simpa only [Nat.padicValNat_def] using (multiplicity_eq_zero_of_not_dvd hpnd)
  rw [hv, pow_zero]
  exact Nat.card_unique

/-- A nonzero natural scalar has trivial kernel on any product of `Z_p`. -/
theorem nsmulAddKernel_padicInt_pi_eq_bot
    {ι : Type u} (n : ℕ) (hn : n ≠ 0) :
    LocalFieldTheory.nsmulAddKernel (ι → ℤ_[p]) n = ⊥ := by
  have hnZ : (n : ℤ_[p]) ≠ 0 := by exact_mod_cast hn
  ext x
  rw [LocalFieldTheory.mem_nsmulAddKernel_iff]
  simp only [AddSubgroup.mem_bot]
  constructor
  · intro hx
    funext i
    have hi := congrFun hx i
    change n • x i = 0 at hi
    rw [nsmul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hnZ
  · rintro rfl
    simp

/-- Nonzero scalar multiplication has a finite (trivial) kernel on any
product of copies of `Z_p`. -/
noncomputable instance finite_nsmulAddKernel_padicInt_pi
    {ι : Type u} (n : ℕ) [NeZero n] :
    Finite (LocalFieldTheory.nsmulAddKernel (ι → ℤ_[p]) n) := by
  rw [nsmulAddKernel_padicInt_pi_eq_bot (p := p) n (NeZero.ne n)]
  infer_instance

/-- Cardinal form of the preceding torsion-freeness statement. -/
theorem card_nsmulAddKernel_padicInt_pi
    {ι : Type u} (n : ℕ) [NeZero n] :
    Nat.card (LocalFieldTheory.nsmulAddKernel (ι → ℤ_[p]) n) = 1 := by
  rw [nsmulAddKernel_padicInt_pi_eq_bot (p := p) n (NeZero.ne n)]
  exact Nat.card_unique

section Product

variable (A B : Type*) [AddCommGroup A] [AddCommGroup B]

/-- Additive quotients by `n`-fold multiples commute with binary products at
the level of cardinality. -/
theorem card_nsmulAddQuotient_product (n : ℕ)
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (B ⧸ LocalFieldTheory.nsmulAddSubgroup B n)] :
    Nat.card ((A × B) ⧸ LocalFieldTheory.nsmulAddSubgroup (A × B) n) =
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) *
        Nat.card (B ⧸ LocalFieldTheory.nsmulAddSubgroup B n) := by
  calc
    Nat.card ((A × B) ⧸ LocalFieldTheory.nsmulAddSubgroup (A × B) n) =
        Nat.card (Multiplicative (A × B) ⧸
          (powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).range) :=
      (LocalFieldTheory.card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient
        (A × B) n).symm
    _ = Nat.card (Multiplicative A ⧸
          (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) *
        Nat.card (Multiplicative B ⧸
          (powMonoidHom n : (Multiplicative B) →* (Multiplicative B)).range) :=
      LocalFieldTheory.card_nthPowerQuotient_eq_mul_of_mulEquiv_prod
        (Multiplicative (A × B)) (Multiplicative A) (Multiplicative B) n
        (MulEquiv.prodMultiplicative A B)
    _ = Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) *
        Nat.card (B ⧸ LocalFieldTheory.nsmulAddSubgroup B n) := by
      rw [LocalFieldTheory.card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient,
        LocalFieldTheory.card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient]

/-- Kernels of `n`-fold multiplication commute with binary products at the
level of cardinality. -/
theorem card_nsmulAddKernel_product (n : ℕ)
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel B n)] :
    Nat.card (LocalFieldTheory.nsmulAddKernel (A × B) n) =
      Nat.card (LocalFieldTheory.nsmulAddKernel A n) * Nat.card (LocalFieldTheory.nsmulAddKernel B n) := by
  calc
    Nat.card (LocalFieldTheory.nsmulAddKernel (A × B) n) =
        Nat.card ((powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).ker) :=
      (LocalFieldTheory.card_multiplicative_nthPowerKernel_eq_nsmulAddKernel
        (A × B) n).symm
    _ = Nat.card ((powMonoidHom n : (Multiplicative A × Multiplicative B) →* (Multiplicative A × Multiplicative B)).ker) := by
      rw [Nat.card_congr
        (LocalFieldTheory.nthPowerKernelEquivOfMulEquiv
          (Multiplicative (A × B))
          (Multiplicative A × Multiplicative B) n
          (MulEquiv.prodMultiplicative A B)).toEquiv]
    _ = Nat.card ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker) *
        Nat.card ((powMonoidHom n : (Multiplicative B) →* (Multiplicative B)).ker) :=
      LocalFieldTheory.card_nthPowerKernelProduct (Multiplicative A) (Multiplicative B) n
    _ = Nat.card (LocalFieldTheory.nsmulAddKernel A n) * Nat.card (LocalFieldTheory.nsmulAddKernel B n) := by
      rw [LocalFieldTheory.card_multiplicative_nthPowerKernel_eq_nsmulAddKernel,
        LocalFieldTheory.card_multiplicative_nthPowerKernel_eq_nsmulAddKernel]

end Product

/-- Mixed-characteristic free-factor calculation in the exact kernel-times-
defect form used by the local-field power-index formula. -/
theorem card_finite_prod_padicInt_finPi_nsmulQuotient_eq_kernel_mul
    (T : Type*) [AddCommGroup T] [Finite T]
    (d n : ℕ) [NeZero n] :
    Nat.card ((T × (Fin d → ℤ_[p])) ⧸
        LocalFieldTheory.nsmulAddSubgroup (T × (Fin d → ℤ_[p])) n) =
      Nat.card (LocalFieldTheory.nsmulAddKernel (T × (Fin d → ℤ_[p])) n) *
        p ^ (d * padicValNat p n) := by
  rw [card_nsmulAddQuotient_product,
    LocalFieldTheory.card_additive_nsmulQuotient_eq_nsmulKernel,
    card_padicInt_finPi_nsmulQuotient (p := p) d n,
    card_nsmulAddKernel_product,
    card_nsmulAddKernel_padicInt_pi (p := p) n]
  simp

/-- Equal-characteristic free-factor calculation: when `p ∤ n`, an arbitrary
product of copies of `Z_p` contributes neither kernel nor cokernel. -/
theorem card_finite_prod_padicInt_pi_nsmulQuotient_eq_kernel_of_coprime
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    (n : ℕ) [NeZero n] [Fact (Nat.Coprime n p)] :
    Nat.card ((T × (ι → ℤ_[p])) ⧸
        LocalFieldTheory.nsmulAddSubgroup (T × (ι → ℤ_[p])) n) =
      Nat.card (LocalFieldTheory.nsmulAddKernel (T × (ι → ℤ_[p])) n) := by
  rw [card_nsmulAddQuotient_product,
    LocalFieldTheory.card_additive_nsmulQuotient_eq_nsmulKernel,
    card_padicInt_pi_nsmulQuotient_of_coprime (p := p) n,
    card_nsmulAddKernel_product,
    card_nsmulAddKernel_padicInt_pi (p := p) n]

section LocalFieldIndex

variable {K : Type u} [Field K]

/-- The local-field power-index formula, mixed-characteristic field-index formula supplied directly
by a principal-unit structure theorem. -/
theorem card_fieldUnits_nthPowerQuotient_of_mixedPrincipalUnitStructure
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (T : Type*) [AddCommGroup T] [Finite T]
    (d : ℕ) {n : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (Fin d → ℤ_[p]))) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
        p ^ (d * padicValNat p n)) := by
  exact card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_logEquiv
    (F := F) hπ (A := T × (Fin d → ℤ_[p])) e
      (card_finite_prod_padicInt_finPi_nsmulQuotient_eq_kernel_mul
        (p := p) T d n)

/-- Literal rational form of the mixed-characteristic field formula:
`(Kˣ : Kˣⁿ) = n #μ_n(K) / |n|_𝔭`. -/
theorem card_fieldUnits_nthPowerQuotient_of_mixedPrincipalUnitStructure_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (T : Type*) [AddCommGroup T] [Finite T]
    (d : ℕ) {n : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (Fin d → ℤ_[p]))) :
    (Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) : ℚ) =
      (n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) : ℕ) /
        normalizedLocalNatAbs p d n := by
  rw [card_fieldUnits_nthPowerQuotient_of_mixedPrincipalUnitStructure
    (p := p) (F := F) hπ T d e]
  push_cast
  have hdefect :
      (p : ℚ) ^ (d * padicValNat p n) =
        1 / normalizedLocalNatAbs p d n := by
    calc
      (p : ℚ) ^ (d * padicValNat p n) =
          ((p ^ (d * padicValNat p n) : ℕ) : ℚ) := by norm_cast
      _ = 1 / normalizedLocalNatAbs p d n :=
        (one_div_normalizedLocalNatAbs (p := p) d n).symm
  rw [hdefect]
  ring

/-- The local-field power-index formula, mixed-characteristic unit-index formula from the same
principal-unit structure theorem. -/
theorem card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    (T : Type*) [AddCommGroup T] [Finite T]
    (d : ℕ) {n : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (Fin d → ℤ_[p]))) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) *
        p ^ (d * padicValNat p n) := by
  exact card_unit_nthPowerQuotient_eq_mul_unitKernel_of_logEquiv
    (F := F) (A := T × (Fin d → ℤ_[p])) e
      (card_finite_prod_padicInt_finPi_nsmulQuotient_eq_kernel_mul
        (p := p) T d n)

/-- The same mixed-characteristic unit formula with the finite kernel written
as the full field root group `μ_n(K)`. -/
theorem card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure_fieldKernel
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (T : Type*) [AddCommGroup T] [Finite T]
    (d : ℕ) {n : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (Fin d → ℤ_[p]))) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
        p ^ (d * padicValNat p n) := by
  rw [card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure
    (p := p) (F := F) T d e]
  rw [card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F := F) hπ n]

/-- Literal rational form of the mixed-characteristic unit formula:
`(U : Uⁿ) = #μ_n(K) / |n|_𝔭`. -/
theorem card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (T : Type*) [AddCommGroup T] [Finite T]
    (d : ℕ) {n : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (Fin d → ℤ_[p]))) :
    (Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) : ℚ) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) /
        normalizedLocalNatAbs p d n := by
  rw [card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure_fieldKernel
    (p := p) (F := F) hπ T d e]
  push_cast
  have hdefect :
      (p : ℚ) ^ (d * padicValNat p n) =
        1 / normalizedLocalNatAbs p d n := by
    calc
      (p : ℚ) ^ (d * padicValNat p n) =
          ((p ^ (d * padicValNat p n) : ℕ) : ℚ) := by norm_cast
      _ = 1 / normalizedLocalNatAbs p d n :=
        (one_div_normalizedLocalNatAbs (p := p) d n).symm
  rw [hdefect]
  ring

/-- The local-field power-index formula obtained in equal characteristic from the
field-unit structure theorem, the principal-unit product, and the hypothesis `p ∤ n`. -/
theorem card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitStructure
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (ι → ℤ_[p]))) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  simpa only [Nat.mul_one] using
    card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_logEquiv
      (F := F) hπ (A := T × (ι → ℤ_[p])) (c := 1) e
        (by
          rw [Nat.mul_one]
          exact
            card_finite_prod_padicInt_pi_nsmulQuotient_eq_kernel_of_coprime
              (p := p) (ι := ι) T n)

/-- Literal rational form of the equal-characteristic field formula.  Here
the permitted hypothesis `(n,p)=1` makes the local absolute value equal to
one, represented uniformly as `normalizedLocalNatAbs p 0 n`. -/
theorem card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitStructure_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (ι → ℤ_[p]))) :
    (Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) : ℚ) =
      (n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) : ℕ) /
        normalizedLocalNatAbs p 0 n := by
  rw [card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitStructure
    (p := p) (F := F) hπ T e]
  simp [normalizedLocalNatAbs]

/-- The local-field power-index formula, equal-characteristic unit-index formula. -/
theorem card_units_nthPowerQuotient_of_equalPrincipalUnitStructure
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (ι → ℤ_[p]))) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) := by
  simpa only [Nat.mul_one] using
    card_unit_nthPowerQuotient_eq_mul_unitKernel_of_logEquiv
      (F := F) (A := T × (ι → ℤ_[p])) (c := 1) e
        (by
          rw [Nat.mul_one]
          exact
            card_finite_prod_padicInt_pi_nsmulQuotient_eq_kernel_of_coprime
              (p := p) (ι := ι) T n)

/-- The equal-characteristic unit formula with its kernel written as
`μ_n(K)`. -/
theorem card_units_nthPowerQuotient_of_equalPrincipalUnitStructure_fieldKernel
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (ι → ℤ_[p]))) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  rw [card_units_nthPowerQuotient_of_equalPrincipalUnitStructure
    (p := p) (F := F) T e]
  rw [card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F := F) hπ n]

/-- Literal rational form of the equal-characteristic unit formula. -/
theorem card_units_nthPowerQuotient_of_equalPrincipalUnitStructure_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (ι → ℤ_[p]))) :
    (Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) : ℚ) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) /
        normalizedLocalNatAbs p 0 n := by
  rw [card_units_nthPowerQuotient_of_equalPrincipalUnitStructure_fieldKernel
    (p := p) (F := F) hπ T e]
  simp [normalizedLocalNatAbs]

/-! The exact equal-characteristic specialization, with no artificial finite
factor in the principal-unit product. -/

/-- Equal-characteristic field index from the literal the field-unit structure theorem
product `U^1 ≃ Z_p^ι`. -/
theorem card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitProduct
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (ι → ℤ_[p])) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  simpa only [Nat.mul_one] using
    card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_logEquiv
      (F := F) hπ (A := ι → ℤ_[p]) (c := 1) e
        (by
          rw [card_padicInt_pi_nsmulQuotient_of_coprime
              (p := p) n,
            card_nsmulAddKernel_padicInt_pi (p := p) n])

/-- Equal-characteristic unit index from the literal principal-unit product,
with its torsion kernel written as the field root group `μ_n(K)`. -/
theorem card_units_nthPowerQuotient_of_equalPrincipalUnitProduct
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (ι → ℤ_[p])) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  have hunit :
      Nat.card (F.valuationSubringˣ ⧸
          (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
        Nat.card
          ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) := by
    simpa only [Nat.mul_one] using
      card_unit_nthPowerQuotient_eq_mul_unitKernel_of_logEquiv
        (F := F) (A := ι → ℤ_[p]) (c := 1) e
          (by
            rw [card_padicInt_pi_nsmulQuotient_of_coprime
                (p := p) n,
              card_nsmulAddKernel_padicInt_pi (p := p) n])
  rw [hunit]
  exact (card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F := F) hπ n).symm

/-- Literal rational field formula in equal characteristic. -/
theorem card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitProduct_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (ι → ℤ_[p])) :
    (Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) : ℚ) =
      (n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) : ℕ) /
        normalizedLocalNatAbs p 0 n := by
  rw [card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitProduct
    (p := p) (F := F) hπ e]
  simp [normalizedLocalNatAbs]

/-- Literal rational unit formula in equal characteristic. -/
theorem card_units_nthPowerQuotient_of_equalPrincipalUnitProduct_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (ι → ℤ_[p])) :
    (Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) : ℚ) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) /
        normalizedLocalNatAbs p 0 n := by
  rw [card_units_nthPowerQuotient_of_equalPrincipalUnitProduct
    (p := p) (F := F) hπ e]
  simp [normalizedLocalNatAbs]

end LocalFieldIndex

end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PowerClassFiniteness
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finiteness of local power-class groups

The multiplicative power-class group `Kˣ / Kˣⁿ` of a nonarchimedean local
field is finite whenever `n` is nonzero in `K`.  This is the finiteness input
for maximal Kummer extensions and the characteristic-zero local existence
theorem.
-/

noncomputable section

namespace LocalFieldTheory

open scoped ValuativeRel
open LocalFieldTheory.DiscreteValuationField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The local power-class group is finite whenever the exponent is nonzero
in the field. -/
theorem finite_nthPowerQuotient_of_natCast_ne_zero
    (n : ℕ) (hnK : (n : K) ≠ 0) :
    Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) := by
  have hn : n ≠ 0 := by
    intro hn
    apply hnK
    simp [hn]
  let : NeZero n := ⟨hn⟩
  let v := localIntegerValuation K
  let F : LocalFieldTheory.DiscreteValuationField.LocalField K :=
    LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation v
  rcases CharP.exists' K with hcharZero | ⟨p, hp, hcharP⟩
  · let : CharZero K := hcharZero
    let :
        LocalFieldTheory.DiscreteValuationField.LocalField.MixedWithZeroValuationContext v :=
      LocalFieldTheory.DiscreteValuationField.LocalField.mixedWithZeroValuationContext v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    obtain ⟨a, e⟩ :=
      LocalFieldTheory.DiscreteValuationField.LocalField.chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
        v (localIntegerValuation_surjective K)
    let U1 :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
        F.toCompleteDVF 1
    let A :=
      ZMod (F.residueCharacteristic ^ a) ×
        (Fin d → ℤ_[F.residueCharacteristic])
    let : Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) := by
      infer_instance
    let emul : U1 ≃* Multiplicative A := by
      letI valuedK : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      letI : TopologicalSpace K := valuedK.toTopologicalSpace
      exact e.symm.toMulEquiv
    let : Finite (U1 ⧸ (powMonoidHom n : U1 →* U1).range) :=
      LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv U1 (Multiplicative A) n
        emul
    let hex := F.toCompleteDVF.exists_uniformizer
    let π := Classical.choose hex
    have hπ :
        F.toCompleteDVF.valuation.IsUniformizer (π : K) :=
      Classical.choose_spec hex
    exact
      LocalFieldTheory.DiscreteValuationField.finite_fieldUnits_nthPowerQuotient_of_finite_principalUnits
        F.toCompleteDVF hπ n
  · let : CharP K p := hcharP
    have hpne : p ≠ 0 := hp.out.ne_zero
    have hres : F.residueCharacteristic = p :=
      F.residueCharacteristic_eq_of_charP p hpne
    let : CharP K F.residueCharacteristic := by
      rw [hres]
      infer_instance
    have hpn : ¬ F.residueCharacteristic ∣ n := by
      intro hdiv
      apply hnK
      exact (CharP.cast_eq_zero_iff K F.residueCharacteristic n).2 hdiv
    let : Fact (Nat.Coprime n F.residueCharacteristic) :=
      ⟨(F.residueCharacteristic_prime.coprime_iff_not_dvd.mpr hpn).symm⟩
    let valuedK : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let e :=
      LocalFieldTheory.DiscreteValuationField.LocalField.chosenFirstPrincipalUnitStructure_equalCharacteristic
        v
    let U1 :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
        F.toCompleteDVF 1
    let A := ℕ → ℤ_[F.residueCharacteristic]
    let : Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) := by
      infer_instance
    let emul : U1 ≃* Multiplicative A := by
      letI : TopologicalSpace K := valuedK.toTopologicalSpace
      exact e.symm.toMulEquiv
    let : Finite (U1 ⧸ (powMonoidHom n : U1 →* U1).range) :=
      LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv U1 (Multiplicative A) n
        emul
    let hex := F.toCompleteDVF.exists_uniformizer
    let π := Classical.choose hex
    have hπ :
        F.toCompleteDVF.valuation.IsUniformizer (π : K) :=
      Classical.choose_spec hex
    exact
      LocalFieldTheory.DiscreteValuationField.finite_fieldUnits_nthPowerQuotient_of_finite_principalUnits
        F.toCompleteDVF hπ n

end LocalFieldTheory

end

end
