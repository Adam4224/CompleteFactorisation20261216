-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import DZ436.P0126
public import DZ436.P0104
public import DZ436.P0027
public import DZ436.P0092
public import DZ436.P0086
public import DZ436.P0034
public import DZ436.P0036
public import DZ436.P0030
public import Mathlib.NumberTheory.Padics.ValuativeRel
public import Mathlib.NumberTheory.Padics.ProperSpace
public import DZ436.P0033
public import DZ436.P0040
public import DZ436.P0055
public import DZ436.P0032

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.FieldUnitPowerIndexFormulas
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Power indices in local-field unit groups

The index formulas below use the actual principal-unit structures from
the field-unit structure theorem.  Both the natural-cardinality form and the literal rational
form involving the normalized local absolute value are recorded.
-/

noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

variable {K : Type u} [Field K]

/-- Reindex the countable p-adic product into the universe of the ambient
field.  This is algebraically invisible, but lets the generic product-index
calculation be instantiated without restricting the universe of `K`. -/
 noncomputable def padicIntNatPiMulEquivULift
    (p : ℕ) [Fact p.Prime] :
    Multiplicative (ℕ → ℤ_[p]) ≃*
      Multiplicative (ULift.{u, 0} ℕ → ℤ_[p]) := by
  let r : (ULift.{u, 0} ℕ → ℤ_[p]) ≃+ (ℕ → ℤ_[p]) :=
    { Equiv.piCongrLeft (fun _ : ℕ => ℤ_[p])
        (Equiv.ulift : ULift.{u, 0} ℕ ≃ ℕ) with
      map_add' := by
        intro x y
        rfl }
  exact AddEquiv.toMultiplicative r.symm

/-- The local-field power-index formula, first equality.  The uniformizer factor contributes
exactly `n`, independently of the characteristic. -/
theorem fieldIndex_eq_mul_unitIndex
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    (n : ℕ) [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubringˣ ⧸
        (powMonoidHom n :
          (MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubringˣ →*
          (MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubringˣ).range)] :
    let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
      MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) := by
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K :=
    MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
  have : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  let hex := F.exists_uniformizer
  let π := Classical.choose hex
  have hπ : F.valuation.IsUniformizer (π : K) := Classical.choose_spec hex
  exact card_fieldUnits_nthPowerQuotient_eq_mul_unit_nthPowerQuotient
    F hπ n

/-- The local-field power-index formula in mixed characteristic, in natural-cardinality form for
the full field-unit group. -/
theorem mixed_fieldIndex
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    {n : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
        F.residueCharacteristic ^
          (d * padicValNat F.residueCharacteristic n)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let d := Module.finrank ℚ_[F.residueCharacteristic] K
  let hex :=
    WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
      v hv
  let π := Classical.choose hex
  have hπval : v (π : K) = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec hex
  have hπ : v.IsUniformizer (π : K) :=
    WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
      v (π : K) hπval
  obtain ⟨a, e⟩ :=
    chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      v hv
  exact
    card_fieldUnits_nthPowerQuotient_of_mixedPrincipalUnitStructure
      (p := F.residueCharacteristic) (F := F.toCompleteDVF) hπ
      (ZMod (F.residueCharacteristic ^ a)) d e.symm.toMulEquiv

/-- The local-field power-index formula in mixed characteristic, in natural-cardinality form for
the valuation-ring unit group.  Its finite kernel is written as the canonical
field root group `μ_n(K)`. -/
theorem mixed_unitIndex
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    {n : ℕ} [NeZero n]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
        F.residueCharacteristic ^
          (d * padicValNat F.residueCharacteristic n) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let d := Module.finrank ℚ_[F.residueCharacteristic] K
  let hex :=
    WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
      v hv
  let π := Classical.choose hex
  have hπval : v (π : K) = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec hex
  have hπ : v.IsUniformizer (π : K) :=
    WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
      v (π : K) hπval
  obtain ⟨a, e⟩ :=
    chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      v hv
  exact
    card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure_fieldKernel
      (p := F.residueCharacteristic) (F := F.toCompleteDVF) hπ
      (ZMod (F.residueCharacteristic ^ a)) d e.symm.toMulEquiv

/-- In mixed characteristic, an exponent prime to the residue characteristic
has no principal-unit defect.  Thus the valuation-ring unit power index is
the cardinality of the canonical field root group `μ_n(K)`.  Finiteness of
the principal-unit quotient is obtained internally from the mixed
principal-unit structure. -/
theorem mixed_unitIndex_of_coprime
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    {n : ℕ} [NeZero n]
    [Fact
      (Nat.Coprime n
        (ofWithZeroValuation v).residueCharacteristic)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let d := Module.finrank ℚ_[F.residueCharacteristic] K
  obtain ⟨a, e⟩ :=
    chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      v hv
  let U :=
    CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1
  let A :=
    ZMod (F.residueCharacteristic ^ a) ×
      (Fin d → ℤ_[F.residueCharacteristic])
  let : NeZero (F.residueCharacteristic ^ a) :=
    ⟨pow_ne_zero _ F.residueCharacteristic_prime.ne_zero⟩
  let : Finite
      (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) := by
    infer_instance
  let : Finite
      (U ⧸ (powMonoidHom n : U →* U).range) :=
    LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv
      U (Multiplicative A) n e.symm.toMulEquiv
  have hpnd : ¬ F.residueCharacteristic ∣ n :=
    F.residueCharacteristic_prime.coprime_iff_not_dvd.mp
      (Fact.out : Nat.Coprime n F.residueCharacteristic).symm
  have hpadic :
      padicValNat F.residueCharacteristic n = 0 := by
    simpa only [Nat.padicValNat_def] using (multiplicity_eq_zero_of_not_dvd hpnd)
  simpa only [F, hpadic, Nat.mul_zero, pow_zero, Nat.mul_one] using
    (mixed_unitIndex v hv (n := n))

/-- Literal mixed-characteristic field formula from the local-field power-index formula:
`(Kˣ : Kˣⁿ) = n #μ_n(K) / |n|_p`. -/
theorem mixed_fieldIndex_rationalFormula
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    {n : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    (Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) : ℚ) =
      (n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) : ℕ) /
        normalizedLocalNatAbs F.residueCharacteristic d n := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let d := Module.finrank ℚ_[F.residueCharacteristic] K
  let hex :=
    WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
      v hv
  let π := Classical.choose hex
  have hπval : v (π : K) = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec hex
  have hπ : v.IsUniformizer (π : K) :=
    WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
      v (π : K) hπval
  obtain ⟨a, e⟩ :=
    chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      v hv
  exact
    card_fieldUnits_nthPowerQuotient_of_mixedPrincipalUnitStructure_rationalFormula
      (p := F.residueCharacteristic) (F := F.toCompleteDVF) hπ
      (ZMod (F.residueCharacteristic ^ a)) d e.symm.toMulEquiv

/-- Literal mixed-characteristic unit formula from the local-field power-index formula:
`(U : Uⁿ) = #μ_n(K) / |n|_p`. -/
theorem mixed_unitIndex_rationalFormula
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    {n : ℕ} [NeZero n]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    (Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) : ℚ) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) /
        normalizedLocalNatAbs F.residueCharacteristic d n := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let d := Module.finrank ℚ_[F.residueCharacteristic] K
  let hex :=
    WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
      v hv
  let π := Classical.choose hex
  have hπval : v (π : K) = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec hex
  have hπ : v.IsUniformizer (π : K) :=
    WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
      v (π : K) hπval
  obtain ⟨a, e⟩ :=
    chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      v hv
  exact
    card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure_rationalFormula
      (p := F.residueCharacteristic) (F := F.toCompleteDVF) hπ
      (ZMod (F.residueCharacteristic ^ a)) d e.symm.toMulEquiv

/-- The local-field power-index formula in equal characteristic.  The canonical
`NeZero n` and `Fact (Nat.Coprime n p)` instances state exactly the
hypotheses needed for multiplication by `n` on `ℤ_p`. -/
theorem equal_fieldIndex
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic]
    {n : ℕ} [NeZero n]
    [Fact (Nat.Coprime n (ofWithZeroValuation v).residueCharacteristic)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let e := chosenFirstPrincipalUnitStructure_equalCharacteristic v
  exact
    card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitProduct
      (p := F.residueCharacteristic) (F := F.toCompleteDVF)
      (ι := ULift.{u, 0} ℕ) hπ
      (e.symm.toMulEquiv.trans
        (padicIntNatPiMulEquivULift F.residueCharacteristic))

/-- Equal-characteristic unit-index formula, with the kernel written as the
full field root group `μ_n(K)`. -/
theorem equal_unitIndex
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic]
    {n : ℕ} [NeZero n]
    [Fact (Nat.Coprime n (ofWithZeroValuation v).residueCharacteristic)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let e := chosenFirstPrincipalUnitStructure_equalCharacteristic v
  exact
    card_units_nthPowerQuotient_of_equalPrincipalUnitProduct
      (p := F.residueCharacteristic) (F := F.toCompleteDVF)
      (ι := ULift.{u, 0} ℕ) hπ
      (e.symm.toMulEquiv.trans
        (padicIntNatPiMulEquivULift F.residueCharacteristic))

/-- Literal equal-characteristic field formula from the local-field power-index formula.  Under
`Nat.Coprime n p` the normalized local absolute value of `n` is one. -/
theorem equal_fieldIndex_rationalFormula
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic]
    {n : ℕ} [NeZero n]
    [Fact (Nat.Coprime n (ofWithZeroValuation v).residueCharacteristic)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    (Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) : ℚ) =
      (n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) : ℕ) /
        normalizedLocalNatAbs F.residueCharacteristic 0 n := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let e := chosenFirstPrincipalUnitStructure_equalCharacteristic v
  exact
    card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitProduct_rationalFormula
      (p := F.residueCharacteristic) (F := F.toCompleteDVF)
      (ι := ULift.{u, 0} ℕ) hπ
      (e.symm.toMulEquiv.trans
        (padicIntNatPiMulEquivULift F.residueCharacteristic))

/-- Literal equal-characteristic unit formula from the local-field power-index formula. -/
theorem equal_unitIndex_rationalFormula
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [CharP K (ofWithZeroValuation v).residueCharacteristic]
    {n : ℕ} [NeZero n]
    [Fact (Nat.Coprime n (ofWithZeroValuation v).residueCharacteristic)]
    [Finite
      ((CompleteDVF.higherPrincipalUnitGroup
        (ofWithZeroValuation v).toCompleteDVF) 1 ⧸
        (powMonoidHom n : ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1) →* ((CompleteDVF.higherPrincipalUnitGroup
            (ofWithZeroValuation v).toCompleteDVF) 1)).range)] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    (Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) : ℚ) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) /
        normalizedLocalNatAbs F.residueCharacteristic 0 n := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ : v.IsUniformizer (π : K) := Classical.choose_spec hex
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let e := chosenFirstPrincipalUnitStructure_equalCharacteristic v
  exact
    card_units_nthPowerQuotient_of_equalPrincipalUnitProduct_rationalFormula
      (p := F.residueCharacteristic) (F := F.toCompleteDVF)
      (ι := ULift.{u, 0} ℕ) hπ
      (e.symm.toMulEquiv.trans
        (padicIntNatPiMulEquivULift F.residueCharacteristic))

end LocalField
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.PrincipalUnits
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Principal units of the p-adic field

This file identifies the standard p-adic integer and complete-DVF models,
computes their principal-unit quotients, and records the logarithm/exponential
power formulas used by local cyclotomic norm calculations.
-/

noncomputable section

open scoped ValuativeRel WithZero

namespace LocalFieldTheory.Padic

open LocalFieldTheory
open ValuationTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (p : ℕ) [Fact p.Prime]

/-- The valuative integer ring of `ℚ_p` is canonically equivalent to
`ℤ_p`. -/
noncomputable def integerRingEquivPadicInt :
    𝒪[ℚ_[p]] ≃+* ℤ_[p] where
  toFun x := ⟨x, (integer_mem_iff_norm_le_one p x).1 x.property⟩
  invFun x := ⟨x, (integer_mem_iff_norm_le_one p x).2 x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- The equivalence with `ℤ_p` preserves the underlying element of `ℚ_p`. -/
@[simp] theorem integerRingEquivPadicInt_coe (x : 𝒪[ℚ_[p]]) :
    ((integerRingEquivPadicInt p x : ℤ_[p]) : ℚ_[p]) = (x : ℚ_[p]) := rfl

/-- The valuative integer ring of `ℚ_p` is canonically equivalent to the
valuation subring of the bundled p-adic complete discrete valuation field. -/
noncomputable def integerRingEquivPadicDVRValuationSubring :
    𝒪[ℚ_[p]] ≃+*
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring :=
  (integerRingEquivPadicInt p).trans
    (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p)

/-- The equivalence with the bundled p-adic valuation subring preserves the
underlying field element. -/
@[simp] theorem integerRingEquivPadicDVRValuationSubring_coe
    (x : 𝒪[ℚ_[p]]) :
    ((integerRingEquivPadicDVRValuationSubring p x :
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring) :
      ℚ_[p]) = (x : ℚ_[p]) := by
  rfl

/-- Transport to the bundled p-adic valuation ring identifies the two
definitions of the `n`-th principal-unit group. -/
theorem unitsMapEquiv_mem_higherPrincipalUnitGroup_iff
    (n : ℕ) (u : 𝒪[ℚ_[p]]ˣ) :
    Units.mapEquiv (integerRingEquivPadicDVRValuationSubring p).toMulEquiv u ∈
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p) n ↔
      u ∈ principalUnits ℚ_[p] n := by
  rw [LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff,
    mem_principalUnits_iff]
  change integerRingEquivPadicDVRValuationSubring p
      ((u : 𝒪[ℚ_[p]]) - 1) ∈
        IsLocalRing.maximalIdeal
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring ^ n ↔
    (u : 𝒪[ℚ_[p]]) - 1 ∈ IsLocalRing.maximalIdeal 𝒪[ℚ_[p]] ^ n
  exact ringEquiv_mem_maximalIdeal_pow_iff
    (integerRingEquivPadicDVRValuationSubring p) n ((u : 𝒪[ℚ_[p]]) - 1)

/-- The image of p-adic principal units is the bundled complete-DVF
higher-principal-unit group. -/
theorem principalUnits_map_eq_higherPrincipalUnitGroup (n : ℕ) :
    (principalUnits ℚ_[p] n).map
        (Units.mapEquiv
          (integerRingEquivPadicDVRValuationSubring p).toMulEquiv).toMonoidHom =
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p) n := by
  let E := Units.mapEquiv
    (integerRingEquivPadicDVRValuationSubring p).toMulEquiv
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (unitsMapEquiv_mem_higherPrincipalUnitGroup_iff p n v).2 hv
  · intro hu
    refine ⟨E.symm u, ?_, ?_⟩
    · exact (unitsMapEquiv_mem_higherPrincipalUnitGroup_iff p n (E.symm u)).1
        (by simpa [E] using hu)
    · change E (E.symm u) = u
      exact E.apply_symm_apply u

/-- The quotient of p-adic integer units by principal units is equivalent to
the corresponding quotient in the bundled complete-DVF model. -/
noncomputable def integerUnitsPrincipalQuotEquivPadicDVR (n : ℕ) :
    IntegerUnitsPrincipalQuot ℚ_[p] n ≃*
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubringˣ ⧸
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p) n :=
  QuotientGroup.congr _ _
    (Units.mapEquiv
      (integerRingEquivPadicDVRValuationSubring p).toMulEquiv)
    (principalUnits_map_eq_higherPrincipalUnitGroup p n)

/-- Reduction modulo the `n`-th maximal-ideal power in the bundled p-adic
valuation ring is canonically `ZMod (p ^ n)`. -/
noncomputable def padicDVRQuotientEquivZMod (n : ℕ) :
    (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).valuationSubring ⧸
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).maximalIdeal ^ n ≃+*
      ZMod (p ^ n) := by
  let F := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let e : F.valuationSubring ≃+* ℤ_[p] :=
    (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p).symm
  have hmap : Ideal.map e.toRingHom (F.maximalIdeal ^ n) =
      Ideal.span ({(p : ℤ_[p]) ^ n} : Set ℤ_[p]) := by
    rw [ringEquiv_map_maximalIdeal_pow, PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow]
  exact (Ideal.quotientEquiv (F.maximalIdeal ^ n)
      (Ideal.span ({(p : ℤ_[p]) ^ n} : Set ℤ_[p])) e hmap.symm).trans
    ((Ideal.quotEquivOfEq (PadicInt.ker_toZModPow n).symm).trans
      (RingHom.quotientKerEquivOfSurjective
        (ZMod.ringHom_surjective (PadicInt.toZModPow n))))

/-- The quotient of p-adic integer units by `U^(k+1)` has cardinality
`(p - 1) * p ^ k`. -/
theorem nat_card_integerUnitsPrincipalQuot_padic_succ (k : ℕ) :
    Nat.card (IntegerUnitsPrincipalQuot ℚ_[p] (k + 1)) =
      (p - 1) * p ^ k := by
  let F := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let : Finite F.residueField :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF_residueField_finite p
  calc
    Nat.card (IntegerUnitsPrincipalQuot ℚ_[p] (k + 1)) =
        Nat.card (F.valuationSubringˣ ⧸ LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F (k + 1)) :=
      Nat.card_congr (integerUnitsPrincipalQuotEquivPadicDVR p (k + 1)).toEquiv
    _ = Nat.card ((F.valuationSubring ⧸ F.maximalIdeal ^ (k + 1))ˣ) :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.card_unitsModHigherPrincipalUnitGroup_eq_quotientUnits
        F (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    _ = Nat.card (ZMod (p ^ (k + 1)))ˣ :=
      Nat.card_congr
        (Units.mapEquiv (padicDVRQuotientEquivZMod p (k + 1)).toMulEquiv).toEquiv
    _ = Nat.totient (p ^ (k + 1)) := by
      rw [← Fintype.card_eq_nat_card, ZMod.card_units_eq_totient]
    _ = (p - 1) * p ^ k := by
      rw [Nat.totient_prime_pow (Fact.out : Nat.Prime p) (Nat.succ_pos k)]
      simp [Nat.mul_comm]

/-- The rational prime `p`, regarded as a unit of the field `ℚ_p`. -/
noncomputable def padicPrimeUnit : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)

/-- The rational prime `p`, regarded as an element of the p-adic integer
ring. -/
noncomputable def padicPrimeInteger : 𝒪[ℚ_[p]] :=
  (integerRingEquivPadicInt p).symm (p : ℤ_[p])

/-- Coercing the p-adic prime integer back to `ℚ_p` gives `p`. -/
@[simp] theorem padicPrimeInteger_coe :
    ((padicPrimeInteger p : 𝒪[ℚ_[p]]) : ℚ_[p]) = (p : ℚ_[p]) := rfl

/-- The p-adic prime integer is irreducible. -/
theorem padicPrimeInteger_irreducible :
    Irreducible (padicPrimeInteger p) := by
  exact (MulEquiv.irreducible_iff
    (integerRingEquivPadicInt p).symm.toMulEquiv).2
      ((PadicInt.prime_p : Prime (p : ℤ_[p])).irreducible)

/-- The normalized additive valuation of the field unit `p` is `-1` in the
field-unit convention used by local class field theory. -/
theorem valuationMap_padicPrimeUnit :
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap ℚ_[p]
        (Additive.ofMul (padicPrimeUnit p)) = -1 := by
  simpa [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply] using
    (v_integerRingIrreducibleFieldUnit ℚ_[p]
      (padicPrimeInteger p) (padicPrimeInteger_irreducible p)
      (padicPrimeUnit p) rfl)

/-- The inverse of the p-adic prime unit is a normalized uniformizer of
additive valuation one. -/
theorem valuationMap_padicPrimeUnit_inv :
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap ℚ_[p]
        (Additive.ofMul (padicPrimeUnit p)⁻¹) = 1 := by
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_inv,
    valuationMap_padicPrimeUnit]
  norm_num

/-- The standard field-unit quotient generated by `p⁻¹` and `U^(k+1)` has
cardinality `(p - 1) * p ^ k`. -/
theorem nat_card_fieldUnitsUniformizerPrincipalQuot_padic_succ
    (k : ℕ) :
    Nat.card (ℚ_[p]ˣ ⧸ LocalFieldTheory.uniformizerPrincipalSubgroup ℚ_[p]
      (padicPrimeUnit p)⁻¹ 1 (k + 1)) = (p - 1) * p ^ k := by
  let := padicIsNonarchimedeanLocalField p
  calc
    Nat.card (ℚ_[p]ˣ ⧸ LocalFieldTheory.uniformizerPrincipalSubgroup ℚ_[p]
        (padicPrimeUnit p)⁻¹ 1 (k + 1)) =
        Nat.card (IntegerUnitsPrincipalQuot ℚ_[p] (k + 1)) :=
      Nat.card_congr
        (LocalFieldTheory.uniformizerPrincipalQuotientEquivIntegerUnitsPrincipalQuotient ℚ_[p]
          (padicPrimeUnit p)⁻¹
          (valuationMap_padicPrimeUnit_inv p) (k + 1)).toEquiv
    _ = (p - 1) * p ^ k :=
      nat_card_integerUnitsPrincipalQuot_padic_succ p k

/-- Every element of the `(k+1)`-st p-adic maximal-ideal power is the
`((p-1) * p^k)`-fold additive multiple of an element of the maximal ideal. -/
theorem padicInt_exists_degree_root_of_mem_maximalIdeal_pow_succ
    (k : ℕ) (z : ℤ_[p])
    (hz : z ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ (k + 1)) :
    ∃ b : ℤ_[p],
      b ∈ IsLocalRing.maximalIdeal ℤ_[p] ∧
      ((p - 1) * p ^ k) • b = z := by
  have hpone : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  have hptwo : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hpred_ne : p - 1 ≠ 0 := by omega
  have hp_not_dvd_pred : ¬ p ∣ p - 1 := by
    intro h
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) h
    omega
  have hvalpred : (p - 1 : ℤ_[p]).valuation = 0 := by
    have hvalNat : (((p - 1 : ℕ) : ℤ_[p])).valuation = 0 := by
      rw [LocalFieldTheory.DiscreteValuationField.padicInt_valuation_natCast,
        Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hp_not_dvd_pred]
    rw [Nat.cast_sub hpone, Nat.cast_one] at hvalNat
    exact hvalNat
  have hpred_qp_ne : (p - 1 : ℤ_[p]) ≠ 0 := by exact_mod_cast hpred_ne
  have hpred_unit : IsUnit (p - 1 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_valuation hpred_qp_ne,
      hvalpred]
    simp
  let u : ℤ_[p]ˣ := hpred_unit.unit
  have hu : (u : ℤ_[p]) = (p - 1 : ℤ_[p]) := hpred_unit.unit_spec
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hz
  obtain ⟨c, rfl⟩ := hz
  let b : ℤ_[p] := c * p * ((↑(u⁻¹) : ℤ_[p]))
  refine ⟨b, ?_, ?_⟩
  · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    refine ⟨c * (↑(u⁻¹) : ℤ_[p]), ?_⟩
    simp [b, mul_left_comm, mul_assoc]
  · simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hpone,
      Nat.cast_one, Nat.cast_pow]
    rw [← hu]
    simp [b, pow_succ, mul_comm, mul_left_comm, mul_assoc]

/-- The residue field of the canonical p-adic discrete valuation is finite. -/
noncomputable instance padicDVR_residueField_finite :
    Finite (IsLocalRing.ResidueField
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p).valuationSubring) := by
  simpa [LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF,
    ValuationTheory.DiscreteValuationField.CompleteDVF.residueField,
    ValuationTheory.DiscreteValuationField.CompleteDVF.valuationSubring,
    ValuationTheory.DiscreteValuationField.CompleteDVF.toDVF] using
      LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF_residueField_finite p

/-- The residue characteristic of the canonical p-adic discrete valuation
is `p`. -/
theorem padicDVR_residueCharacteristic :
    (LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p)).residueCharacteristic = p := by
  let v := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p
  let eO : ℤ_[p] ≃+* v.valuationSubring :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p
  let eRes : IsLocalRing.ResidueField v.valuationSubring ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv eO).symm.trans
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntResidueFieldEquivZMod p)
  let : CharP (IsLocalRing.ResidueField v.valuationSubring) p :=
    charP_of_injective_ringHom (f := eRes.symm.toRingHom) eRes.symm.injective p
  change ringChar (IsLocalRing.ResidueField v.valuationSubring) = p
  exact ringChar.eq (IsLocalRing.ResidueField v.valuationSubring) p

/-- The canonical multiplicative discrete valuation sends `p` to
`exp (-1)`. -/
theorem padicDVR_valuation_p :
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p (p : ℚ_[p]) =
      WithZero.exp (-1 : ℤ) := by
  change (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
      (((p : ℤ_[p]) : ℚ_[p])) = WithZero.exp (-1 : ℤ)
  calc
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
        (((p : ℤ_[p]) : ℚ_[p])) =
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation (p : ℤ_[p]) := by
      simpa using
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_of_algebraMap
          (K := ℚ_[p]) (p : ℤ_[p])
    _ = WithZero.exp (-1 : ℤ) :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_singleton
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
        (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
        PadicInt.maximalIdeal_eq_span_p

/-- The absolute ramification index of the canonical valuation on `ℚ_p` is
one. -/
theorem padicDVR_ramificationIndex_eq_one :
    LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p) = 1 := by
  let v := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p
  have h := LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation_intCast v
  rw [padicDVR_residueCharacteristic p, padicDVR_valuation_p p] at h
  simp only [WithZero.log_exp, neg_neg] at h
  exact_mod_cast h

/-- For odd `p`, depth one lies in the convergence range of the p-adic
logarithm and exponential. -/
theorem padicDVR_logExp_level_one_of_odd (hp2 : p ≠ 2) :
    (LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p) : ℚ) /
        (((LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p)).residueCharacteristic : ℚ) - 1) <
      (1 : ℚ) := by
  rw [padicDVR_ramificationIndex_eq_one p,
    padicDVR_residueCharacteristic p]
  have hp3 : 3 ≤ p := by
    have hp2le : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    omega
  have hden : (0 : ℚ) < (p : ℚ) - 1 := by
    have hp1 : (1 : ℚ) < (p : ℚ) := by
      exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    linarith
  rw [div_lt_one hden]
  have hi : (1 : ℤ) < Int.subNatNat p 1 := by
    rw [Int.subNatNat_eq_coe]
    omega
  exact_mod_cast hi

/-- For odd `p`, every positive depth lies in the convergence range of the
p-adic logarithm and exponential. -/
theorem padicDVR_logExp_level_succ_of_odd
    (hp2 : p ≠ 2) (k : ℕ) :
    (LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p) : ℚ) /
        (((LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p)).residueCharacteristic : ℚ) - 1) <
      (k + 1 : ℚ) := by
  apply lt_of_lt_of_le (padicDVR_logExp_level_one_of_odd p hp2)
  exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))

/-- At a depth in the convergence range, exponential and logarithm identify
the multiplicative maximal-ideal power with the higher principal units. -/
noncomputable def expLogMulEquivOfWithZeroValuation
    {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v) (n : ℕ)
    (hlevel :
      (LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation v : ℚ) /
          (((LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    Multiplicative
        ((LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
          Ideal (LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubring) ≃*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v) n := by
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let P :=
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.chosenExpLogContinuousMulEquiv
      v hv n hlevel
  refine
    { toFun := fun a => P a
      invFun := fun u => P.symm u
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · exact P.left_inv
  · exact P.right_inv
  · exact P.map_mul

/-- The underlying field value of the exponential/logarithm equivalence is
given by the evaluated exponential series. -/
theorem expLogMulEquivOfWithZeroValuation_fieldVal
    {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v) (n : ℕ)
    (hlevel :
      (LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation v : ℚ) /
          (((LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ))
    (a : Multiplicative
      ((LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v).valuationSubring)) :
    let F :=
      LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
    let E := expLogMulEquivOfWithZeroValuation v hv n hlevel
    ((((E a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) : F.valuationSubringˣ) :
        F.valuationSubring) : K) =
      LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.expSeriesFieldOfWithZeroValuation
        v (((a.toAdd : F.valuationSubring) : K))
          (fun m =>
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let p : ℕ :=
    (LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation v).residueCharacteristic
  let _ : Fact p.Prime := by
    dsimp [p]
    infer_instance
  simp only [expLogMulEquivOfWithZeroValuation]
  simp only [
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.chosenExpLogContinuousMulEquiv,
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.principalUnitExpLogContinuousMulEquivOfExact_ofWithZeroValuationScaled,
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.principalUnitExpLogMulEquivOfExact_ofWithZeroValuationScaled]
  apply
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.principalUnitExpSeries_maximalIdealPow_val_ofWithZeroValuationScaled
      (v := v) (p := p)
      (LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation v)
      n
  case hπval =>
    exact Classical.choose_spec
      (LocalFieldTheory.DiscreteValuationField.WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
        v hv)
  case hπ =>
    exact
      LocalFieldTheory.DiscreteValuationField.WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
        v _
        (Classical.choose_spec
          (LocalFieldTheory.DiscreteValuationField.WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
            v hv))
  case hlevel => exact hlevel
  case hnval =>
    intro m
    exact
      LocalFieldTheory.DiscreteValuationField.LocalField.valuation_natCast_factorial_eq_exp_neg_ramificationIndex_mul_padicValNat
        v m
  case hcomplete =>
    exact
      LocalFieldTheory.DiscreteValuationField.WithZeroValuationTopology.completeSpace_ofWithZeroValuation
        v

/-- For odd `p`, every element of `U^(k+1)` is a
`((p-1) * p^k)`-th power of an element of `U¹`. -/
theorem padicDVR_higherPrincipalUnit_degree_is_power_odd
    (hp2 : p ≠ 2) (k : ℕ) :
    let v := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p
    let F :=
      LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
    ∀ u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F (k + 1),
      ∃ r : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1,
        (r : F.valuationSubringˣ) ^ ((p - 1) * p ^ k) =
          (u : F.valuationSubringˣ) := by
  let v := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p
  let F :=
    LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.completeDVFOfWithZeroValuation v
  change ∀ u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F (k + 1),
    ∃ r : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1,
      (r : F.valuationSubringˣ) ^ ((p - 1) * p ^ k) =
        (u : F.valuationSubringˣ)
  have hv : Function.Surjective v :=
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_surjective ℚ_[p]
  let E1 := expLogMulEquivOfWithZeroValuation v hv 1
    (padicDVR_logExp_level_one_of_odd p hp2)
  let En := expLogMulEquivOfWithZeroValuation v hv (k + 1) (by
        simpa [Nat.cast_add, Nat.cast_one] using
          padicDVR_logExp_level_succ_of_odd p hp2 k)
  let eO : ℤ_[p] ≃+* F.valuationSubring :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring p
  intro u
  let a : Multiplicative (F.maximalIdeal ^ (k + 1) : Ideal F.valuationSubring) :=
    En.symm u
  let z : ℤ_[p] := eO.symm (a.toAdd : F.valuationSubring)
  have hz : z ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ (k + 1) := by
    apply (ringEquiv_mem_maximalIdeal_pow_iff eO (k + 1) z).1
    simp [z]
  obtain ⟨b, hb, hdb⟩ :=
    padicInt_exists_degree_root_of_mem_maximalIdeal_pow_succ p k z hz
  have hbO : eO b ∈ F.maximalIdeal := by
    rw [← pow_one F.maximalIdeal]
    exact (ringEquiv_mem_maximalIdeal_pow_iff eO 1 b).2 (by simpa using hb)
  let b1 : (F.maximalIdeal ^ 1 : Ideal F.valuationSubring) :=
    ⟨eO b, by simpa using hbO⟩
  have hdbO : ((p - 1) * p ^ k) • (eO b) = (a.toAdd : F.valuationSubring) := by
    rw [← map_nsmul eO ((p - 1) * p ^ k) b, hdb]
    simp [z]
  let r : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1 := E1 (Multiplicative.ofAdd b1)
  refine ⟨r, ?_⟩
  have hua : En a = u := En.apply_symm_apply u
  have hrpow :
      r ^ ((p - 1) * p ^ k) =
        E1 ((Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k)) := by
    change E1 (Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k) =
      E1 ((Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k))
    exact (map_pow E1 (Multiplicative.ofAdd b1) ((p - 1) * p ^ k)).symm
  change ((r ^ ((p - 1) * p ^ k) : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1) :
      F.valuationSubringˣ) = (u : F.valuationSubringˣ)
  rw [hrpow, ← hua]
  apply Units.ext
  apply Subtype.ext
  have hleft := expLogMulEquivOfWithZeroValuation_fieldVal v hv 1
    (padicDVR_logExp_level_one_of_odd p hp2)
    ((Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k))
  have hright := expLogMulEquivOfWithZeroValuation_fieldVal v hv (k + 1)
    (by
      simpa [Nat.cast_add, Nat.cast_one] using
        padicDVR_logExp_level_succ_of_odd p hp2 k) a
  have hleft' :
      ((((E1 ((Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k)) :
          LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1) : F.valuationSubringˣ) :
          F.valuationSubring) : ℚ_[p]) =
        LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.expSeriesFieldOfWithZeroValuation
          v ((((Multiplicative.ofAdd b1) ^ ((p - 1) * p ^ k)).toAdd :
            F.valuationSubring) : ℚ_[p])
            (fun m =>
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) := by
    exact hleft
  have hright' :
      ((((En a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F (k + 1)) : F.valuationSubringˣ) :
          F.valuationSubring) : ℚ_[p]) =
        LocalFieldTheory.DiscreteValuationField.MultiplicativeIntegerValuation.expSeriesFieldOfWithZeroValuation
          v ((a.toAdd : F.valuationSubring) : ℚ_[p])
            (fun m =>
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) := by
    exact hright
  rw [hleft', hright']
  congr 2

end LocalFieldTheory.Padic

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.HenselReduction
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# the unramified base-change theorem: irreducible reduction source

The base-change proof uses the following exact Hensel step.  If a
monic polynomial over a Henselian valuation ring is irreducible over the
fraction field and its reduction is separable, then that reduction is already
irreducible.  Otherwise a nontrivial residual factorization is coprime and
Hensel lifting contradicts irreducibility upstairs.
-/

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

/-- A monic polynomial irreducible over the valued field has irreducible
reduction whenever that reduction is separable. -/
theorem irreducible_residue_of_irreducible_of_separable_of_henselian
    {K : Type*} [Field K]
    (V : ValuationSubring K)
    (hhens : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty V)
    {f : V[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap V K)))
    (hsep : (f.map (IsLocalRing.residue V)).Separable) :
    Irreducible (f.map (IsLocalRing.residue V)) := by
  let qbar := f.map (IsLocalRing.residue V)
  have hqmonic : qbar.Monic := hf.map (IsLocalRing.residue V)
  have hinj : Function.Injective (algebraMap V K) := by
    intro a b hab
    exact Subtype.ext hab
  have hfFieldDegree :
      (f.map (algebraMap V K)).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hinj f
  have hfpos : 0 < f.natDegree := by
    rw [← hfFieldDegree]
    exact hirr.natDegree_pos
  have hqne : qbar ≠ 1 := by
    intro hq
    have hfzero : f.natDegree = 0 := by
      rw [← hf.natDegree_map (IsLocalRing.residue V), show
        f.map (IsLocalRing.residue V) = qbar from rfl, hq]
      simp
    exact (Nat.ne_of_gt hfpos) hfzero
  rw [Polynomial.irreducible_of_monic hqmonic hqne]
  intro gbar hbar hgmonic hhmonic hfactor
  have hprodSep : (gbar * hbar).Separable := by
    rw [hfactor]
    exact hsep
  have hcoprime : IsCoprime gbar hbar := hprodSep.isCoprime
  have hlift : DiscreteValuationField.MonicResidualCoprimeFactorLifting V :=
    DiscreteValuationField.monicResidualCoprimeFactorLifting_of_henselFactorization
      hhens
  have hdegree :=
    hlift.irreducible_monic_reduction_coprime_factor_degree_zero
      hf hirr hgmonic hhmonic (by simpa [qbar] using hfactor.symm) hcoprime
  exact hdegree.imp hgmonic.natDegree_eq_zero.mp
    hhmonic.natDegree_eq_zero.mp

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Unramified.BaseChangeCore
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# the unramified base-change theorem: primitive Hensel base-change core

This file proves the polynomial core of the unramified base-change argument.  A
primitive integral generator whose monic model has separable reduction gives
a finite unramified extension.  The proof takes the actual integral minimal
polynomial, proves its reduction irreducible by Hensel's lemma, and compares
the resulting residue subfield degree with the fundamental inequality.
-/

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

/-! The private core retains both conclusions produced by the same degree
comparison: finite unramifiedness and generation of the target residue field
by the supplied generator's residue. -/
private theorem primitive_separable_integral_model_core
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (a : LubinTate.Valuations.exponentialValuationSubring w)
    (F : (LubinTate.Valuations.exponentialValuationSubring v)[X])
    (hFmonic : F.Monic)
    (hFroot :
      (F.map ((algebraMap K L).comp
        (LubinTate.Valuations.exponentialValuationSubring v).subtype)).eval (a : L) = 0)
    (hFreduction :
      (F.map (IsLocalRing.residue
        (LubinTate.Valuations.exponentialValuationSubring v))).Separable)
    (haGen : Algebra.adjoin K ({(a : L)} : Set L) = ⊤) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    letI : Algebra V W := i.toAlgebra
    letI : Algebra (IsLocalRing.ResidueField V)
        (IsLocalRing.ResidueField W) :=
      (IsLocalRing.ResidueField.map i).toAlgebra
    FiniteUnramifiedExtension v w hExt ∧
      IntermediateField.adjoin (IsLocalRing.ResidueField V)
          ({IsLocalRing.residue W a} :
            Set (IsLocalRing.ResidueField W)) = ⊤ := by
  classical
  let Vv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v
  let Wv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  let : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  let algVW : Algebra V W := i.toAlgebra
  let : Algebra V W := algVW
  let algVL : Algebra V L :=
    ((algebraMap K L).comp V.subtype).toAlgebra
  let : Algebra V L := algVL
  let : SMul V L := algVL.toSMul
  let : SMul V W := algVW.toSMul
  let : Module V L := algVL.toModule
  let : Module V W := algVW.toModule
  let : IsScalarTower V K L := IsScalarTower.of_algebraMap_eq
    (R := V) (S := K) (A := L) (by intro; rfl)
  let : IsScalarTower V W L := IsScalarTower.of_algebraMap_eq
    (R := V) (S := W) (A := L) (by intro; rfl)
  let k := IsLocalRing.ResidueField V
  let ell := IsLocalRing.ResidueField W
  let : Algebra k ell := (IsLocalRing.ResidueField.map i).toAlgebra
  let : IsFractionRing V K := by
    change IsFractionRing Vv K
    have hfr : IsFractionRing Vv.valuation.valuationSubring K :=
      (Valuation.valuationSubring.integers
        (v := Vv.valuation)).isFractionRing
    rw [Vv.valuationSubring_valuation] at hfr
    exact hfr
  let : IsIntegrallyClosed V := by
    change IsIntegrallyClosed Vv
    infer_instance
  let : Module.IsTorsionFree V L :=
    Module.IsTorsionFree.trans_faithfulSMul V K L
  have haIntegralV : IsIntegral V (a : L) := by
    refine ⟨F, hFmonic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    change
      (F.map ((algebraMap K L).comp V.subtype)).eval (a : L) = 0
    exact hFroot
  have haIntegralK : IsIntegral K (a : L) :=
    Algebra.IsIntegral.isIntegral (R := K) (a : L)
  let G : V[X] := minpoly V (a : L)
  let qbar : k[X] := G.map (IsLocalRing.residue V)
  have hGmonic : G.Monic := minpoly.monic haIntegralV
  have hGfield : G.map (algebraMap V K) = minpoly K (a : L) := by
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' K haIntegralV).symm
  have hGirreducible : Irreducible (G.map (algebraMap V K)) := by
    rw [hGfield]
    exact minpoly.irreducible haIntegralK
  have hGdvdF : G ∣ F := by
    apply minpoly.isIntegrallyClosed_dvd haIntegralV
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change
      (F.map ((algebraMap K L).comp V.subtype)).eval (a : L) = 0
    exact hFroot
  have hqSep : qbar.Separable := by
    apply hFreduction.of_dvd
    rcases hGdvdF with ⟨H, hH⟩
    refine ⟨H.map (IsLocalRing.residue V), ?_⟩
    rw [hH, Polynomial.map_mul]
  have hhensV : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty Vv := by
    change ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      Vv.valuation.valuationSubring at hhens
    rw [Vv.valuationSubring_valuation] at hhens
    exact hhens
  have hqIrreducible : Irreducible qbar := by
    exact irreducible_residue_of_irreducible_of_separable_of_henselian
      Vv hhensV hGmonic hGirreducible hqSep
  have hGaW : Polynomial.aeval a G = 0 := by
    have hcompat :
        (algebraMap V L).comp (RingHom.id V) =
          W.subtype.comp (algebraMap V W) := by
      ext x
      rfl
    have hmap := Polynomial.map_aeval_eq_aeval_map
      hcompat G a
    have hmin : Polynomial.aeval (a : L) G = 0 :=
      minpoly.aeval V (a : L)
    apply W.subtype_injective
    change W.subtype (Polynomial.aeval a G) = W.subtype 0
    rw [hmap]
    simpa using hmin
  let alpha : ell := IsLocalRing.residue W a
  have hqRoot : Polynomial.aeval alpha qbar = 0 := by
    have hres := unramifiedValuationRing_polynomial_aeval_residue_eq v w hExt G a
    dsimp only at hres
    rw [hGaW, map_zero] at hres
    simpa [alpha, qbar, Polynomial.aeval_def] using hres.symm
  have hqMinpoly : qbar = minpoly k alpha :=
    minpoly.eq_of_irreducible_of_monic
      hqIrreducible hqRoot (hGmonic.map (IsLocalRing.residue V))
  have halphaSep : IsSeparable k alpha := by
    rw [IsSeparable, ← hqMinpoly]
    exact hqSep
  have halphaIntegral : IsIntegral k alpha := halphaSep.isIntegral
  have hfieldDegree :
      Module.finrank K L = (minpoly K (a : L)).natDegree := by
    have hAdjoin :
        IntermediateField.adjoin K ({(a : L)} : Set L) =
          (⊤ : IntermediateField K L) :=
      (IntermediateField.adjoin_eq_top_iff).2 haGen
    calc
      Module.finrank K L = Module.finrank K
          (IntermediateField.adjoin K ({(a : L)} : Set L)) := by
        rw [hAdjoin]
        simp
      _ = (minpoly K (a : L)).natDegree :=
        IntermediateField.adjoin.finrank haIntegralK
  have hqDegree : qbar.natDegree = Module.finrank K L := by
    calc
      qbar.natDegree = G.natDegree :=
        hGmonic.natDegree_map (IsLocalRing.residue V)
      _ = (G.map (algebraMap V K)).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective
          (show Function.Injective (algebraMap V K) from
            IsFractionRing.injective V K)]
      _ = (minpoly K (a : L)).natDegree := by rw [hGfield]
      _ = Module.finrank K L := hfieldDegree.symm
  have hresfin : FiniteDimensional k ell :=
    residueExtension_finiteDimensional_of_finiteDimensional v w hExt
  let : FiniteDimensional k ell := hresfin
  let residueModule : Module k ell := inferInstance
  let algebraModule : Module k ell :=
    (inferInstance : Algebra k ell).toModule
  have hresidueModule : residueModule = algebraModule := by
    apply Module.ext
    funext r x
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    rfl
  have hresfinAlgebra :
      @FiniteDimensional k ell _ _ algebraModule := by
    rw [← hresidueModule]
    exact hresfin
  have hfinTopAlgebra :
      FiniteDimensional k (⊤ : IntermediateField k ell) :=
    @IntermediateField.finiteDimensional_left
      k ell _ _ _ (⊤ : IntermediateField k ell) hresfinAlgebra
  have hresidueSubDegree :
      Module.finrank k
          (IntermediateField.adjoin k ({alpha} : Set ell)) =
        Module.finrank K L := by
    rw [IntermediateField.adjoin.finrank halphaIntegral, ← hqMinpoly]
    exact hqDegree
  have hsuble :
      Module.finrank K L ≤
        @Module.finrank k ell _ _ residueModule := by
    calc
      Module.finrank K L =
          Module.finrank k
            (IntermediateField.adjoin k ({alpha} : Set ell)) :=
        hresidueSubDegree.symm
      _ ≤ @Module.finrank k ell _ _ algebraModule := by
        simpa using
          (@IntermediateField.finrank_le_of_le_right
            k ell _ _ _
            (IntermediateField.adjoin k ({alpha} : Set ell))
            (⊤ : IntermediateField k ell) hfinTopAlgebra le_top)
      _ = @Module.finrank k ell _ _ residueModule := by
        rw [hresidueModule]
  let : Finite (ExponentialValueGroupQuotient v w) :=
    exponentialValueGroupQuotient_finite_of_finiteDimensional v w hExt
  have hepos : 0 < exponentialRamificationIndex v w := by
    let : Nonempty (ExponentialValueGroupQuotient v w) :=
      ⟨QuotientAddGroup.mk (0 : exponentialValueSubgroup w)⟩
    rw [exponentialRamificationIndex]
    exact Nat.card_pos
  have hfundamental := ramificationInvariants_fundamental_inequality v w hExt
  have hresle :
      @Module.finrank k ell _ _ residueModule ≤ Module.finrank K L := by
    change exponentialResidueDegree v w hExt ≤ Module.finrank K L
    nlinarith
  have hdegreeEq :
      Module.finrank K L =
        @Module.finrank k ell _ _ residueModule :=
    Nat.le_antisymm hsuble hresle
  have hdegreeEqAlgebra :
      Module.finrank K L =
        @Module.finrank k ell _ _ algebraModule := by
    calc
      Module.finrank K L =
          @Module.finrank k ell _ _ residueModule := hdegreeEq
      _ = @Module.finrank k ell _ _ algebraModule := by
        rw [hresidueModule]
  have hAdjoinResidue :
      IntermediateField.adjoin k ({alpha} : Set ell) =
        (⊤ : IntermediateField k ell) := by
    refine @IntermediateField.eq_of_le_of_finrank_eq
      k ell _ _ _
      (IntermediateField.adjoin k ({alpha} : Set ell))
      (⊤ : IntermediateField k ell) hfinTopAlgebra le_top ?_
    calc
      Module.finrank k
          (IntermediateField.adjoin k ({alpha} : Set ell)) =
          Module.finrank K L := hresidueSubDegree
      _ = @Module.finrank k ell _ _ algebraModule := hdegreeEqAlgebra
      _ = Module.finrank k (⊤ : IntermediateField k ell) := by
        simp
  have hsepAdjoin : Algebra.IsSeparable k
      (IntermediateField.adjoin k ({alpha} : Set ell)) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable k ell).2 (by
      intro x hx
      have hxalpha : x = alpha := by simpa using hx
      subst x
      exact halphaSep)
  let eTop : IntermediateField.adjoin k ({alpha} : Set ell) ≃ₐ[k] ell :=
    (IntermediateField.equivOfEq hAdjoinResidue).trans
      (IntermediateField.topEquiv :
        (⊤ : IntermediateField k ell) ≃ₐ[k] ell)
  have hsepEll : Algebra.IsSeparable k ell := by
    let : Algebra.IsSeparable k
        (IntermediateField.adjoin k ({alpha} : Set ell)) := hsepAdjoin
    exact AlgEquiv.Algebra.isSeparable eTop
  refine ⟨⟨?_, ?_⟩, hAdjoinResidue⟩
  · exact hsepEll
  · change Module.finrank K L =
      @Module.finrank k ell _ _ residueModule
    exact hdegreeEq

/-- Primitive-generator form of the finite base-change argument in
the unramified base-change theorem.

The data `a` and `F` are concrete outputs of the primitive residue lift for
the original unramified extension: `a` generates the field, `F` is a monic
integral polynomial vanishing at `a`, and its actual reduction is separable.
No unramified conclusion or degree comparison is assumed. -/
theorem finiteUnramifiedExtension_of_primitive_separable_integral_model
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (a : LubinTate.Valuations.exponentialValuationSubring w)
    (F : (LubinTate.Valuations.exponentialValuationSubring v)[X])
    (hFmonic : F.Monic)
    (hFroot :
      (F.map ((algebraMap K L).comp
        (LubinTate.Valuations.exponentialValuationSubring v).subtype)).eval (a : L) = 0)
    (hFreduction :
      (F.map (IsLocalRing.residue
        (LubinTate.Valuations.exponentialValuationSubring v))).Separable)
    (haGen : Algebra.adjoin K ({(a : L)} : Set L) = ⊤) :
    FiniteUnramifiedExtension v w hExt := by
  exact (primitive_separable_integral_model_core
    v w hExt hhens a F hFmonic hFroot hFreduction haGen).1

/-- the unramified base-change theorem, residue-generator endpoint for the primitive integral
model.

Under the same source hypotheses as the finite base-change criterion, the
residue of the supplied primitive generator generates the entire target
residue field over the base residue field. -/
theorem unramifiedBaseChange_residue_adjoin_eq_top_of_primitive_separable_integral_model
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation)
    (a : LubinTate.Valuations.exponentialValuationSubring w)
    (F : (LubinTate.Valuations.exponentialValuationSubring v)[X])
    (hFmonic : F.Monic)
    (hFroot :
      (F.map ((algebraMap K L).comp
        (LubinTate.Valuations.exponentialValuationSubring v).subtype)).eval (a : L) = 0)
    (hFreduction :
      (F.map (IsLocalRing.residue
        (LubinTate.Valuations.exponentialValuationSubring v))).Separable)
    (haGen : Algebra.adjoin K ({(a : L)} : Set L) = ⊤) :
    let V := LubinTate.Valuations.exponentialValuationSubring v
    let W := LubinTate.Valuations.exponentialValuationSubring w
    let i := unramifiedValuationRingValuationRingMap v w hExt
    letI : IsLocalHom i :=
      unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
    letI : Algebra V W := i.toAlgebra
    letI : Algebra (IsLocalRing.ResidueField V)
        (IsLocalRing.ResidueField W) :=
      (IsLocalRing.ResidueField.map i).toAlgebra
    IntermediateField.adjoin (IsLocalRing.ResidueField V)
        ({IsLocalRing.residue W a} :
          Set (IsLocalRing.ResidueField W)) = ⊤ := by
  exact (primitive_separable_integral_model_core
    v w hExt hhens a F hFmonic hFroot hFreduction haGen).2

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.RamificationIndex
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The ramification index of the totally ramified cyclotomic extension

This file maps the Eisenstein unit relation into the target valuation ring and proves `e = [L : ℚ_[p]]`, together with the uniformizer statement.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open Polynomial
open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open scoped Polynomial

universe u

section CyclotomicExtension

variable {p k : ℕ} [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra ℚ_[p] L]

local instance padicCyclotomicTotallyRamifiedRamificationIndexAlgebraPadicInt : Algebra ℤ_[p] L :=
  ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance padicCyclotomicTotallyRamifiedRamificationIndexScalarTowerPadicInt :
    IsScalarTower ℤ_[p] ℚ_[p] L :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The ideal-theoretic core of the totally ramified cyclotomic theorem(i): for the actual
integral-closure valuation, `1 - ζ` is a uniformizer and the Eisenstein
relation forces the ramification index to equal the field degree. -/
theorem padicCyclotomicTotallyRamified_uniformizer_and_ramificationIndex_eq_degree
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤)
    [FiniteDimensional ℚ_[p] L] [Algebra.IsSeparable ℚ_[p] L]
    (target : CompleteDVF.{u, 0} L)
    [hExt : (padicCompleteDVF p).valuation.HasExtension
      target.valuation]
    [hTarget : IsIntegralClosure target.valuationSubring
      (padicCompleteDVF p).valuationSubring L] :
    target.valuation.IsUniformizer (1 - ζ) ∧
      ValuedExtension.ramificationIndex
          (padicCompleteDVF p).toDVF target.toDVF =
        ValuedExtension.degree
          (padicCompleteDVF p).toDVF target.toDVF := by
  let n := p ^ (k + 1)
  let d := Nat.totient n
  let α : L := ζ - 1
  let Aζ := Algebra.adjoin ℤ_[p] ({ζ} : Set L)
  let A := Algebra.adjoin ℤ_[p] ({α} : Set L)
  let a : A := ⟨α, Algebra.self_mem_adjoin_singleton ℤ_[p] α⟩
  have hadjoin : Aζ = A := by
    simpa [Aζ, A, α] using
      (padicCyclotomicTotallyRamified_adjoin_sub_one_eq_adjoin ζ).symm
  let eζα : Aζ ≃+* A := (Subalgebra.equivOfEq Aζ A hadjoin).toRingEquiv
  have hprimeβ : Prime (padicCyclotomicTotallyRamifiedOneSubPrimitiveRootInteger (p := p) ζ) :=
    padicCyclotomicTotallyRamified_one_sub_primitiveRoot_prime ζ hζ hgen
  have hprimeNegA : Prime (-a) := by
    have hmapped : Prime
        (eζα (padicCyclotomicTotallyRamifiedOneSubPrimitiveRootInteger (p := p) ζ)) :=
      (MulEquiv.prime_iff eζα).2 hprimeβ
    convert hmapped using 1
    apply Subtype.ext
    simp [eζα, padicCyclotomicTotallyRamifiedOneSubPrimitiveRootInteger, a, α, Aζ, A]
  have hirrA : Irreducible a := by
    have hassoc : Associated (-a) a :=
      (Associated.refl a).neg_left
    exact hassoc.irreducible hprimeNegA.irreducible
  obtain ⟨y, hyu, hy⟩ :=
    padicCyclotomicTotallyRamified_exists_unit_mul_p_eq_sub_one_pow ζ hζ hgen
  change algebraMap ℤ_[p] A (p : ℤ_[p]) * y = a ^ d at hy
  have hdDegree : d = Module.finrank ℚ_[p] L := by
    exact (padicCyclotomicTotallyRamified_finrank_eq_totient ζ hζ hgen).symm
  let base := padicCompleteDVF p
  let V := base.valuationSubring
  let : Algebra V L := Algebra.ofSubsemiring base.valuation.valuationSubring
  let : IsScalarTower V ℚ_[p] L := IsScalarTower.of_algebraMap_eq' rfl
  let eZV : ℤ_[p] ≃+* V :=
    padicIntEquivValuationSubring p
  let : IsIntegralClosure target.valuationSubring V L := by
    simpa [V] using hTarget
  let : IsScalarTower V target.valuationSubring L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  obtain ⟨q, hq⟩ :=
    padicCyclotomicTotallyRamified_exists_adjoin_sub_one_equiv_valuationSubring
      ζ hζ hgen target
  change A ≃+* target.valuationSubring at q
  change ∀ z : A, algebraMap target.valuationSubring L (q z) =
    algebraMap A L z at hq
  let ϖ : V := eZV (p : ℤ_[p])
  have hϖirr : Irreducible ϖ :=
    (MulEquiv.irreducible_iff eZV).2 PadicInt.irreducible_p
  have hϖ : base.valuation.IsUniformizer (ϖ : ℚ_[p]) :=
    base.valuation.isUniformizer_of_maximalIdeal_eq_span hϖirr.maximalIdeal_eq
  let π : target.valuationSubring := q a
  have hπirr : Irreducible π :=
    (MulEquiv.irreducible_iff q).2 hirrA
  have hπ : target.valuation.IsUniformizer (π : L) :=
    target.valuation.isUniformizer_of_maximalIdeal_eq_span hπirr.maximalIdeal_eq
  have hπcoe : (π : L) = ζ - 1 := by
    calc
      (π : L) = algebraMap A L a := hq a
      _ = ζ - 1 := rfl
  have hone : target.valuation.IsUniformizer (1 - ζ) := by
    rw [show 1 - ζ = -(ζ - 1) by ring, ← hπcoe]
    simpa [Valuation.IsUniformizer] using hπ
  have hpmap : q (algebraMap ℤ_[p] A (p : ℤ_[p])) =
      ValuedExtension.integerMap
        base.toDVF target.toDVF ϖ := by
    apply Subtype.ext
    change algebraMap target.valuationSubring L
      (q (algebraMap ℤ_[p] A (p : ℤ_[p]))) =
        algebraMap target.valuationSubring L
          (ValuedExtension.integerMap
            base.toDVF target.toDVF ϖ)
    rw [hq]
    rfl
  have hyq := congrArg q hy
  simp only [map_mul, map_pow] at hyq
  have hassocQ : Associated
      (q (algebraMap ℤ_[p] A (p : ℤ_[p]))) ((q a) ^ d) := by
    refine ⟨(hyu.map q).unit, ?_⟩
    simpa using hyq
  have ha : Associated
      (ValuedExtension.integerMap
        base.toDVF target.toDVF ϖ)
      (π ^ d) := by
    rw [← hpmap]
    exact hassocQ
  have hmapT : Ideal.map
      (ValuedExtension.integerMap
        base.toDVF target.toDVF)
      base.maximalIdeal =
      target.maximalIdeal ^ d := by
    calc
      _ = Ideal.span
          ({ValuedExtension.integerMap
              base.toDVF target.toDVF ϖ} :
            Set target.valuationSubring) := by
        rw [base.maximalIdeal_eq_span_uniformizer hϖ, Ideal.map_span,
          Set.image_singleton]
      _ = Ideal.span ({π ^ d} : Set target.valuationSubring) :=
        (Ideal.span_singleton_eq_span_singleton).2 ha
      _ = (Ideal.span ({π} : Set target.valuationSubring)) ^ d := by
        rw [Ideal.span_singleton_pow]
      _ = target.maximalIdeal ^ d := by
        rw [← target.maximalIdeal_eq_span_uniformizer hπ]
  have hnot : ¬ Ideal.map
      (ValuedExtension.integerMap base.toDVF target.toDVF)
      base.maximalIdeal ≤ target.maximalIdeal ^ (d + 1) := by
    rw [hmapT]
    exact
      LocalFieldTheory.DiscreteValuationField.ValuedExtension.target_maximalIdeal_pow_not_le_pow_succ
        target hπ d
  have he :
      ValuedExtension.ramificationIndex
        base.toDVF target.toDVF = d := by
    rw [ValuedExtension.ramificationIndex]
    apply Ideal.ramificationIdx'_spec
    · simpa [ValuedExtension.integerMap] using hmapT.le
    · simpa [ValuedExtension.integerMap] using hnot
  have hramDegree :
      ValuedExtension.ramificationIndex
          base.toDVF target.toDVF =
        ValuedExtension.degree
          base.toDVF target.toDVF := by
    calc
      ValuedExtension.ramificationIndex
          base.toDVF target.toDVF = d := he
      _ = Module.finrank ℚ_[p] L := hdDegree
      _ = ValuedExtension.degree
          base.toDVF target.toDVF :=
        (ValuedExtension.degree_eq_finrank
          base.toDVF target.toDVF).symm
  exact ⟨hone, hramDegree⟩

end CyclotomicExtension

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.Existence
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The totally ramified cyclotomic endpoint

This file packages the actual integral-closure complete-DVF model as a totally ramified extension.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open Polynomial
open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open scoped Polynomial

universe u

section CyclotomicExtension

variable {p k : ℕ} [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra ℚ_[p] L]

local instance padicCyclotomicTotallyRamifiedRamificationEndpointAlgebraPadicInt : Algebra ℤ_[p] L :=
  ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance padicCyclotomicTotallyRamifiedRamificationEndpointScalarTowerPadicInt :
    IsScalarTower ℤ_[p] ℚ_[p] L :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- the totally ramified cyclotomic theorem(i), valuative conclusion: the extension
`ℚ_[p](ζ) / ℚ_[p]` is totally ramified.  The target valuation is the
canonical complete discrete valuation supplied by the actual integral
closure of `ℤ_[p]` in `L`. -/
theorem padicCyclotomicTotallyRamified_exists_totallyRamified_extension
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    ∃ hfd : FiniteDimensional ℚ_[p] L,
      letI : FiniteDimensional ℚ_[p] L := hfd
      ∃ target : CompleteDVF.{u, 0} L,
        ∃ hExt :
          (padicCompleteDVF p).valuation.HasExtension
            target.valuation,
          letI :
            (padicCompleteDVF p).valuation.HasExtension
              target.valuation := hExt
          target.valuation.IsUniformizer (1 - ζ) ∧
            ValuedExtension.IsTotallyRamified
              (padicCompleteDVF p).toDVF target.toDVF := by
  let : NeZero (p ^ (k + 1)) :=
    ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let : IsCyclotomicExtension {p ^ (k + 1)} ℚ_[p] L :=
    padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  let hfd : FiniteDimensional ℚ_[p] L :=
    IsCyclotomicExtension.finiteDimensional {p ^ (k + 1)} ℚ_[p] L
  let : FiniteDimensional ℚ_[p] L := hfd
  let : Algebra.IsSeparable ℚ_[p] L := by infer_instance
  let base := padicCompleteDVF p
  obtain ⟨target, hExt, hTarget, _⟩ :=
    ValuedExtension.exists_integralClosure_standard_fundamental_identity
      (K := ℚ_[p]) (L := L) base
  let : base.valuation.HasExtension target.valuation := hExt
  let : IsIntegralClosure target.valuationSubring base.valuationSubring L := hTarget
  let : IsScalarTower base.valuationSubring target.valuationSubring L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  have hsource :=
    padicCyclotomicTotallyRamified_uniformizer_and_ramificationIndex_eq_degree
      ζ hζ hgen target
  exact ⟨hfd, target, hExt, hsource.1,
    (LocalFieldTheory.DiscreteValuationField.ValuedExtension.isTotallyRamified_iff_ramificationIndex_eq_degree_of_finite_separable
        base target).2 hsource.2⟩

end CyclotomicExtension

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.FieldNormEquiv
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Field-norm subgroups under algebra equivalence

An algebra equivalence over the base field preserves the field norm and
therefore identifies the corresponding norm subgroups of the base unit
group.
-/

noncomputable section

universe u v w

namespace LocalFieldTheory.DiscreteValuationField

variable (K : Type u) (L : Type v) (E : Type w)
variable [Field K] [Field L] [Field E]
variable [Algebra K L] [Algebra K E]

/-- Mapping a unit through a base-field algebra equivalence does not change
its field norm. -/
theorem fieldNormUnits_map_algEquiv
    (e : L ≃ₐ[K] E) (z : Lˣ) :
    normUnits K E
        (Units.map e.toRingEquiv.toMonoidHom z) =
      normUnits K L z := by
  apply Units.ext
  change
    Algebra.norm K (e (z : L)) =
      Algebra.norm K (z : L)
  exact Algebra.norm_eq_of_algEquiv e (z : L)

/-- Base-field algebra-equivalent extensions have the same norm subgroup. -/
theorem fieldNormSubgroup_eq_of_algEquiv
    (e : L ≃ₐ[K] E) :
    fieldNormSubgroup K L = fieldNormSubgroup K E := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine
      ⟨Units.map e.toRingEquiv.toMonoidHom z, ?_⟩
    exact fieldNormUnits_map_algEquiv K L E e z
  · rintro ⟨z, rfl⟩
    refine
      ⟨Units.map e.symm.toRingEquiv.toMonoidHom z, ?_⟩
    exact fieldNormUnits_map_algEquiv K E L e.symm z

end LocalFieldTheory.DiscreteValuationField

end

end
