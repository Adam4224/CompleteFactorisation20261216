-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.Module.MinimalAxioms
public import DZ436.P0085
public import DZ436.P0055
public import DZ436.P0082
public import DZ436.P0084
public import DZ436.P0089
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0072
public import Mathlib.Algebra.Module.PID
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.RingHom.Finite
public import DZ436.P0086
public import DZ436.P0052
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.Discriminant
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.RingTheory.IsAdjoinRoot

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.AdicPadicModule
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The p-adic module on adic principal units

The coordinatewise p-adic action is transported across the canonical adic/prodiscrete
comparison, producing its linear and topological forms on first principal units.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

/-- Transport the coordinatewise p-adic scalar multiplication from the
inverse limit to `U^1`. -/
noncomputable instance principalUnitPadicSMul
    (F : LocalField.{u, v} K) :
    SMul ℤ_[F.residueCharacteristic]
      (Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) where
  smul a x :=
    (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).symm
      (a • principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x)

/--
Establishes the identity `a • x = (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).symm
(a • principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x)`.
-/
@[simp] theorem principalUnitPadic_smul_def
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) :
    a • x =
      (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).symm
        (a • principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x) :=
  rfl

/-- The standard `Z_p`-module structure on the first principal units of a
local field. -/
noncomputable instance principalUnitPadicModule
    (F : LocalField.{u, v} K) :
    Module ℤ_[F.residueCharacteristic]
      (Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) :=
  Module.ofMinimalAxioms
    (fun (a : ℤ_[F.residueCharacteristic])
        (x y : Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) => by
      apply (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).injective
      simp only [principalUnitPadic_smul_def, AddEquiv.apply_symm_apply,
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).map_add]
      exact (principalUnitInverseLimitCarrierPadicModule F).smul_add a
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x)
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF y))
    (fun (a b : ℤ_[F.residueCharacteristic])
        (x : Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) => by
      apply (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).injective
      simp only [principalUnitPadic_smul_def, AddEquiv.apply_symm_apply,
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).map_add]
      exact (principalUnitInverseLimitCarrierPadicModule F).add_smul a b
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x))
    (fun (a b : ℤ_[F.residueCharacteristic])
        (x : Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) => by
      apply (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).injective
      simp only [principalUnitPadic_smul_def, AddEquiv.apply_symm_apply]
      exact (principalUnitInverseLimitCarrierPadicModule F).mul_smul a b
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x))
    (fun (x : Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) => by
      apply (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).injective
      simp only [principalUnitPadic_smul_def, AddEquiv.apply_symm_apply]
      exact (principalUnitInverseLimitCarrierPadicModule F).one_smul
        (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x))

/--
Equips the target in `Module ℤ_[F.residueCharacteristic] (AdicPrincipalUnits F.toCompleteDVF)`
with the indicated module structure.
-/
noncomputable instance adicPrincipalUnitsPadicModule
    (F : LocalField.{u, v} K) :
    Module ℤ_[F.residueCharacteristic]
      (AdicPrincipalUnits F.toCompleteDVF) :=
  AddEquiv.module
    (β := Additive
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
        F.toCompleteDVF) 1))
    ℤ_[F.residueCharacteristic]
    (AdicPrincipalUnits.addEquiv F.toCompleteDVF)

/--
Establishes the identity `AdicPrincipalUnits.addEquiv F.toCompleteDVF (a • x) = a •
AdicPrincipalUnits.addEquiv F.toCompleteDVF x`.
-/
@[simp]
theorem AdicPrincipalUnits.addEquiv_map_smul
    (F : LocalField.{u, v} K) (a : ℤ_[F.residueCharacteristic])
    (x : AdicPrincipalUnits F.toCompleteDVF) :
    AdicPrincipalUnits.addEquiv F.toCompleteDVF (a • x) =
      a • AdicPrincipalUnits.addEquiv F.toCompleteDVF x :=
  rfl

/-- The adic wrapper and its underlying principal-unit module are canonically
`Z_p`-linearly equivalent. -/
noncomputable def AdicPrincipalUnits.linearEquivUnderlying
    (F : LocalField.{u, v} K) :
    AdicPrincipalUnits F.toCompleteDVF ≃ₗ[ℤ_[F.residueCharacteristic]]
      Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
          F.toCompleteDVF) 1) :=
  { AdicPrincipalUnits.addEquiv F.toCompleteDVF with
    map_smul' := AdicPrincipalUnits.addEquiv_map_smul F }

/--
Establishes the identity `principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF (a • x) = a •
principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x`.
-/
@[simp] theorem Internal.principalUnitAddEquivInverseLimitCarrier_map_smul
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) :
    principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF (a • x) =
      a • principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x := by
  change
    principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF
        ((principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF).symm
          (a • principalUnitAddEquivInverseLimitCarrier
            F.toCompleteDVF x)) =
      a • principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF x
  exact (principalUnitAddEquivInverseLimitCarrier
    F.toCompleteDVF).apply_symm_apply _

/-- Coordinate formula for the canonical action: the class of `a • x` at
level `n` is obtained by reducing `a` modulo `p^(f*n)` and acting on the class
of `x`. -/
@[simp] theorem Internal.principalUnitPadic_smul_carrier_coordinate
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) (n : ℕ) :
    Additive.ofMul
        ((principalUnitMulEquivInverseLimitCarrier F.toCompleteDVF
          (Additive.toMul (a • Additive.ofMul x))).1 n) =
      principalUnitQuotientCarrierPadicScalar F n a
        (Additive.ofMul
          ((principalUnitMulEquivInverseLimitCarrier F.toCompleteDVF x).1 n)) := by
  rw [principalUnitQuotientCarrierPadicScalar_eq_smul]
  have h := congrArg
    (fun z : Additive
        (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
      Additive.ofMul ((Additive.toMul z).1 n))
      (principalUnitAddEquivInverseLimitCarrier_map_smul
      F a (Additive.ofMul x))
  exact h

/-- The canonical identification of adic principal units with the
prodiscrete limit respects the p-adic action. -/
theorem adicPrincipalUnitsHomeomorphProdiscreteLimit_map_smul
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : AdicPrincipalUnits F.toCompleteDVF) :
    adicPrincipalUnitsHomeomorphProdiscreteLimit F.toCompleteDVF (a • x) =
      a • adicPrincipalUnitsHomeomorphProdiscreteLimit F.toCompleteDVF x := by
  apply (PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).injective
  rw [adicPrincipalUnitsHomeomorphProdiscreteLimit_to_addEquiv,
    PrincipalUnitProdiscreteLimit.addEquiv_map_smul,
    adicPrincipalUnitsHomeomorphProdiscreteLimit_to_addEquiv,
    AdicPrincipalUnits.addEquiv_map_smul,
    Internal.principalUnitAddEquivInverseLimitCarrier_map_smul]

/--
Establishes the identity `adicPrincipalUnitsAddEquivProdiscreteLimit F.toCompleteDVF (a • x) = a •
adicPrincipalUnitsAddEquivProdiscreteLimit F.toCompleteDVF x`.
-/
@[simp]
theorem adicPrincipalUnitsAddEquivProdiscreteLimit_map_smul
    (F : LocalField.{u, v} K)
    (a : ℤ_[F.residueCharacteristic])
    (x : AdicPrincipalUnits F.toCompleteDVF) :
    adicPrincipalUnitsAddEquivProdiscreteLimit F.toCompleteDVF (a • x) =
      a • adicPrincipalUnitsAddEquivProdiscreteLimit F.toCompleteDVF x := by
  apply (PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).injective
  change
    PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF
        ((PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).symm
          (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF
            (AdicPrincipalUnits.addEquiv F.toCompleteDVF (a • x)))) =
      PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF
        (a •
          (PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).symm
            (principalUnitAddEquivInverseLimitCarrier F.toCompleteDVF
              (AdicPrincipalUnits.addEquiv F.toCompleteDVF x)))
  rw [(PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).apply_symm_apply,
    PrincipalUnitProdiscreteLimit.addEquiv_map_smul,
    (PrincipalUnitProdiscreteLimit.addEquiv F.toCompleteDVF).apply_symm_apply,
    AdicPrincipalUnits.addEquiv_map_smul,
    Internal.principalUnitAddEquivInverseLimitCarrier_map_smul]

/-- `Z_p`-linear form of the canonical adic/prodiscrete comparison. -/
noncomputable def adicPrincipalUnitsLinearEquivProdiscreteLimit
    (F : LocalField.{u, v} K) :
    AdicPrincipalUnits F.toCompleteDVF ≃ₗ[ℤ_[F.residueCharacteristic]]
      PrincipalUnitProdiscreteLimit F.toCompleteDVF :=
  { adicPrincipalUnitsAddEquivProdiscreteLimit F.toCompleteDVF with
    map_smul' := adicPrincipalUnitsAddEquivProdiscreteLimit_map_smul F }

/-- Projection from adic first principal units to one wrapped quotient
coordinate. -/
noncomputable def adicPrincipalUnitsCoordinateLinear
    (F : LocalField.{u, v} K) (n : ℕ) :
    AdicPrincipalUnits F.toCompleteDVF →ₗ[ℤ_[F.residueCharacteristic]]
      DiscretePrincipalUnitQuotient F.toCompleteDVF n :=
  (PrincipalUnitProdiscreteLimit.coordinateLinear F n).comp
    (adicPrincipalUnitsLinearEquivProdiscreteLimit F).toLinearMap

/--
The specified map is continuous: `Continuous fun z : ℤ_[F.residueCharacteristic] ×
AdicPrincipalUnits F.toCompleteDVF => z.1 • z.2`.
-/
theorem continuous_adicPrincipalUnitsPadic_smul
    (F : LocalField.{u, v} K) :
    Continuous fun z : ℤ_[F.residueCharacteristic] ×
        AdicPrincipalUnits F.toCompleteDVF =>
      z.1 • z.2 := by
  let e := adicPrincipalUnitsHomeomorphProdiscreteLimit F.toCompleteDVF
  have hpair : Continuous fun z : ℤ_[F.residueCharacteristic] ×
      AdicPrincipalUnits F.toCompleteDVF =>
      (z.1, e z.2) :=
    continuous_fst.prodMk (e.continuous.comp continuous_snd)
  have htransport := e.continuous_symm.comp (continuous_smul.comp hpair)
  exact htransport

/--
The scalar action in `ContinuousSMul ℤ_[F.residueCharacteristic] (AdicPrincipalUnits
F.toCompleteDVF)` is continuous.
-/
noncomputable instance adicPrincipalUnitsContinuousSMul
    (F : LocalField.{u, v} K) :
    ContinuousSMul ℤ_[F.residueCharacteristic]
      (AdicPrincipalUnits F.toCompleteDVF) :=
  ⟨continuous_adicPrincipalUnitsPadic_smul F⟩

/-- Addition on the adic principal-unit model is continuous. -/
noncomputable instance adicPrincipalUnitsContinuousAdd
    (F : LocalField.{u, v} K) :
    ContinuousAdd (AdicPrincipalUnits F.toCompleteDVF) := by
  let e := adicPrincipalUnitsContinuousAddEquivProdiscreteLimit F.toCompleteDVF
  refine ⟨?_⟩
  have hpair : Continuous fun z :
      AdicPrincipalUnits F.toCompleteDVF ×
        AdicPrincipalUnits F.toCompleteDVF =>
      (e z.1, e z.2) :=
    (e.continuous.comp continuous_fst).prodMk
      (e.continuous.comp continuous_snd)
  have h := e.continuous_symm.comp
    (continuous_add.comp hpair)
  convert h using 1
  funext z
  change z.1 + z.2 = e.symm (e z.1 + e z.2)
  apply e.injective
  rw [e.apply_symm_apply]
  exact e.map_add z.1 z.2

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.WithZeroValuationTopology
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Principal-unit topology from a normalized valuation

For a complete discrete valuation with value group `WithZero (Multiplicative ℤ)`, the
inherited topology agrees with the canonical adic model, so the p-adic action and addition are
continuous on the original principal-unit carrier.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

/-- Compare the type-level adic model with the principal-unit carrier under
the canonical topology of a normalized complete discrete valuation. -/
noncomputable def adicPrincipalUnitsContinuousAddEquivUnderlyingOfWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    AdicPrincipalUnits F.toCompleteDVF ≃ₜ+
      Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) := by
  let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  letI : ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete
      (Valued.v : _root_.Valuation K
        (WithZero (Multiplicative ℤ))) := by
    change ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v
    infer_instance
  let π := chosenPrincipalUnitPadicUniformizer F.toCompleteDVF
  have hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K) :=
    chosenPrincipalUnitPadicUniformizer_isUniformizer F.toCompleteDVF
  have hadic :
      (inferInstance : TopologicalSpace F.toCompleteDVF.valuationSubring) =
        (LubinTate.Valuations.uniformizerPowerIdeal π 1).adicTopology := by
    have hmax :
        (inferInstance : TopologicalSpace F.toCompleteDVF.valuationSubring) =
          F.toCompleteDVF.maximalIdeal.adicTopology := by
      exact ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdic
        (K := K) (Gamma := WithZero (Multiplicative ℤ))
    have hideal : LubinTate.Valuations.uniformizerPowerIdeal π 1 =
        F.toCompleteDVF.maximalIdeal := by
      rw [LubinTate.Valuations.uniformizerPowerIdeal, pow_one,
        ← F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ]
    simpa only [hideal] using hmax
  let carrierTopology
      (t : TopologicalSpace F.toCompleteDVF.valuationSubring) :
      TopologicalSpace
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
            F.toCompleteDVF) 1)) :=
    letI : TopologicalSpace F.toCompleteDVF.valuationSubring := t
    inferInstance
  have hcarrier :
      (inferInstance : TopologicalSpace
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
            F.toCompleteDVF) 1))) =
        principalUnitAdicTopology F.toCompleteDVF := by
    change carrierTopology
        (inferInstance : TopologicalSpace F.toCompleteDVF.valuationSubring) =
      carrierTopology
        ((LubinTate.Valuations.uniformizerPowerIdeal π 1).adicTopology)
    exact congrArg carrierTopology hadic
  have hcontinuousAdic :
      @Continuous
        (AdicPrincipalUnits F.toCompleteDVF)
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
            F.toCompleteDVF) 1))
        inferInstance
        (principalUnitAdicTopology F.toCompleteDVF)
        (AdicPrincipalUnits.equiv F.toCompleteDVF) :=
    continuous_induced_dom
  have hcontinuousAdic_symm :
      @Continuous
        (Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
            F.toCompleteDVF) 1))
        (AdicPrincipalUnits F.toCompleteDVF)
        (principalUnitAdicTopology F.toCompleteDVF)
        inferInstance
        (AdicPrincipalUnits.equiv F.toCompleteDVF).symm :=
    continuous_induced_rng.2 (continuous_id_of_le le_rfl)
  have hcontinuous : Continuous
      (AdicPrincipalUnits.equiv F.toCompleteDVF) := by
    exact Eq.mpr
      (congrArg
        (fun t : TopologicalSpace
            (Additive
              ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
                F.toCompleteDVF) 1)) =>
          @Continuous
            (AdicPrincipalUnits F.toCompleteDVF)
            (Additive
              ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
                F.toCompleteDVF) 1))
            inferInstance t
            (AdicPrincipalUnits.equiv F.toCompleteDVF))
        hcarrier)
      hcontinuousAdic
  have hcontinuous_symm : Continuous
      (AdicPrincipalUnits.equiv F.toCompleteDVF).symm := by
    exact Eq.mpr
      (congrArg
        (fun t : TopologicalSpace
            (Additive
              ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
                F.toCompleteDVF) 1)) =>
          @Continuous
            (Additive
              ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
                F.toCompleteDVF) 1))
            (AdicPrincipalUnits F.toCompleteDVF)
            t inferInstance
            (AdicPrincipalUnits.equiv F.toCompleteDVF).symm)
        hcarrier)
      hcontinuousAdic_symm
  exact ContinuousAddEquiv.mk'
    { toEquiv := AdicPrincipalUnits.equiv F.toCompleteDVF
      continuous_toFun := hcontinuous
      continuous_invFun := hcontinuous_symm }
    (fun _ _ => rfl)

/--
The continuous additive comparison from adic principal units to the underlying local-field model
preserves `ℤ_p`-scalar multiplication.
-/
@[simp] theorem adicPrincipalUnitsContinuousAddEquivUnderlyingOfWithZeroValuation_map_smul
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ∀ (a : ℤ_[F.residueCharacteristic])
      (x : AdicPrincipalUnits F.toCompleteDVF),
      adicPrincipalUnitsContinuousAddEquivUnderlyingOfWithZeroValuation v
          (a • x) =
        a • adicPrincipalUnitsContinuousAddEquivUnderlyingOfWithZeroValuation
          v x := by
  let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  dsimp only
  intro a x
  exact (AdicPrincipalUnits.linearEquivUnderlying F).map_smul a x

/-- The same canonical action is jointly continuous for the topology carried
directly by a standard `ℤᵐ⁰`-valued complete discrete valuation.  The bridge
is the equality between the inherited valuation topology on the valuation
ring and its maximal-ideal adic topology. -/
theorem principalUnitPadicContinuousSMulOfWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ContinuousSMul ℤ_[F.residueCharacteristic]
      (Additive ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) := by
  let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let e :=
    adicPrincipalUnitsContinuousAddEquivUnderlyingOfWithZeroValuation v
  refine ⟨?_⟩
  have hpair : Continuous fun z : ℤ_[F.residueCharacteristic] ×
      Additive
        ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) =>
      (z.1, e.symm z.2) :=
    continuous_fst.prodMk (e.continuous_symm.comp continuous_snd)
  have htransport := e.continuous.comp (continuous_smul.comp hpair)
  exact htransport

/-- Continuous addition on `Additive U^1` for the direct normalized
valuation topology. -/
theorem principalUnitPadicContinuousAddOfWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ContinuousAdd (Additive
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)) := by
  let F : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let e :=
    adicPrincipalUnitsContinuousAddEquivUnderlyingOfWithZeroValuation v
  refine ⟨?_⟩
  have hpair : Continuous fun z :
      Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) ×
        Additive
          ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) =>
      (e.symm z.1, e.symm z.2) :=
    (e.continuous_symm.comp continuous_fst).prodMk
      (e.continuous_symm.comp continuous_snd)
  have htransport := e.continuous.comp (continuous_add.comp hpair)
  exact htransport

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.Core
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false
/-!
Assembles the inverse-limit and topological models used to define the `ℤ_[p]`-module structure on
principal units.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace CompleteDVF
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
namespace higherPrincipalUnitGroup

open LubinTate
open LubinTate.Valuations

variable {K : Type u} [Field K]

open Internal

/-- Natural p-adic scalars act by the ordinary group powers. -/
@[simp] theorem principalUnitPadic_natCast_smul
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) :
    (n : ℤ_[F.residueCharacteristic]) • Additive.ofMul x =
      Additive.ofMul (x ^ n) := by
  calc
    (n : ℤ_[F.residueCharacteristic]) • Additive.ofMul x =
        n • Additive.ofMul x :=
      Nat.cast_smul_eq_nsmul ℤ_[F.residueCharacteristic] n (Additive.ofMul x)
    _ = Additive.ofMul (x ^ n) := rfl

/-- Equivalent multiplicative reading of
`principalUnitPadic_natCast_smul`. -/
@[simp] theorem principalUnitPadic_nsmul_eq_pow
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) :
    Additive.toMul
        ((n : ℤ_[F.residueCharacteristic]) • Additive.ofMul x) = x ^ n := by
  exact congrArg Additive.toMul
    (principalUnitPadic_natCast_smul F n x)

/-- Every `U^r`, for `r >= 1`, is stable under the canonical p-adic action
on `U^1`. -/
theorem principalUnitPadic_smul_mem_higher
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r)
    (a : ℤ_[F.residueCharacteristic])
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)
    (hx : (x : F.valuationSubringˣ) ∈
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) r) :
    ((Additive.toMul (a • Additive.ofMul x) :
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) :
      F.valuationSubringˣ) ∈
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) r := by
  let n := r - 1
  have hn : n + 1 = r := Nat.sub_add_cancel hr
  let y : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1 :=
    Additive.toMul (a • Additive.ofMul x)
  have hxq :
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF).principalUnitSubquotientMk
        1 (n + 1) x = 1 := by
    exact ((higherPrincipalUnitGroup.toPrincipalUnitFiltration
      F.toCompleteDVF).principalUnitSubquotient_mk_eq_one_iff x).2
      (by
        change (x : F.valuationSubringˣ) ∈
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
            F.toCompleteDVF) (n + 1)
        rw [hn]
        exact hx)
  have hcoord :
      Additive.ofMul
          (principalUnitInverseLimitCarrierEval F.toCompleteDVF n
            (principalUnitMulEquivInverseLimitCarrier F.toCompleteDVF y)) =
        a • Additive.ofMul
          (principalUnitInverseLimitCarrierEval F.toCompleteDVF n
            (principalUnitMulEquivInverseLimitCarrier F.toCompleteDVF x)) := by
    have h := congrArg
      (fun z : Additive
          (Internal.principalUnitInverseLimitCarrier F.toCompleteDVF) =>
        Additive.ofMul
          (principalUnitInverseLimitCarrierEval F.toCompleteDVF n
            (Additive.toMul z)))
      (principalUnitAddEquivInverseLimitCarrier_map_smul
        F a (Additive.ofMul x))
    exact h
  have hyq :
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF).principalUnitSubquotientMk
        1 (n + 1) y = 1 := by
    apply Additive.ofMul.injective
    calc
      Additive.ofMul
          ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF).principalUnitSubquotientMk
            1 (n + 1) y) =
          a • Additive.ofMul
            ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F.toCompleteDVF).principalUnitSubquotientMk
              1 (n + 1) x) := by
        simpa only [principalUnitMulEquivInverseLimitCarrier_apply] using hcoord
      _ = a • Additive.ofMul (1 :
          Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := by rw [hxq]
      _ = 0 := by
        rw [show Additive.ofMul
          (1 : Internal.principalUnitQuotientCarrier F.toCompleteDVF n) = 0 from rfl]
        exact (principalUnitQuotientCarrierPadicModule F n).smul_zero a
      _ = Additive.ofMul (1 :
          Internal.principalUnitQuotientCarrier F.toCompleteDVF n) := rfl
  change (y : F.valuationSubringˣ) ∈
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) r
  rw [← hn]
  exact ((higherPrincipalUnitGroup.toPrincipalUnitFiltration
    F.toCompleteDVF).principalUnitSubquotient_mk_eq_one_iff y).1 hyq

/-- A p-adic scalar divisible by the residue characteristic kills the leading
graded class: on `U^r` it lands in `U^(r+1)`. -/
theorem principalUnitPadic_residueCharacteristic_mul_smul_mem_succ
    (F : LocalField.{u, v} K) {r : ℕ} (hr : 1 ≤ r)
    (b : ℤ_[F.residueCharacteristic])
    (x : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1)
    (hx : (x : F.valuationSubringˣ) ∈
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) r) :
    ((Additive.toMul
        (((F.residueCharacteristic : ℤ_[F.residueCharacteristic]) * b) •
          Additive.ofMul x) :
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) 1) :
      F.valuationSubringˣ) ∈
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF) (r + 1) := by
  have hscalar :
      ((F.residueCharacteristic : ℤ_[F.residueCharacteristic]) * b) •
          Additive.ofMul x =
        b • Additive.ofMul (x ^ F.residueCharacteristic) := by
    rw [mul_comm, mul_smul, principalUnitPadic_natCast_smul]
  rw [hscalar]
  apply principalUnitPadic_smul_mem_higher F
    (Nat.succ_le_succ (Nat.zero_le r)) b (x ^ F.residueCharacteristic)
  exact higherPrincipalUnitGroup.pow_mem_succ_of_residue_ringChar_eq
    F.toCompleteDVF
    (residueCharacteristic_prime_and_card_eq_pow_residueDegree F).1 hr rfl hx

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitInverseLimitSurjectivity
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Compact surjectivity criterion for the principal-unit inverse limit

This is the compactness step in the local-field structure theory, the equal-characteristic field-unit structure theorem.
For a map from a compact space to the inverse limit
`lim U^1 / U^(n+1)`, surjectivity on every finite coordinate implies
surjectivity on the inverse limit.  Indeed, the fibers over the coordinates
of a fixed target form a decreasing sequence of nonempty compact closed sets.
-/

noncomputable section

universe u v w

open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace CompleteDVF
namespace higherPrincipalUnitGroup

open Internal

variable {K : Type u} [Field K]

/-- A continuous map from a compact space to the principal-unit inverse limit
is surjective as soon as all of its finite-coordinate maps are surjective.

The finite quotients carry the discrete topology.  Compatibility makes the
fiber over coordinate `n + 1` a subset of the fiber over coordinate `n`, so
Cantor's intersection theorem supplies a simultaneous preimage of all
coordinates. -/
theorem Internal.surjective_principalUnitInverseLimitCarrier_of_surjective_coordinates
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {A : Type w} [TopologicalSpace A] [CompactSpace A]
    (g : A → Internal.principalUnitInverseLimitCarrier F) :
    letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
      fun _ => ⊥
    Continuous g →
      (∀ n, Function.Surjective (fun a : A => (g a).1 n)) →
        Function.Surjective g := by
  let : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⊥
  let : (n : ℕ) → DiscreteTopology (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⟨rfl⟩
  intro hg hsur y
  let C : ℕ → Set A := fun n => {a | (g a).1 n = y.1 n}
  have hcoord : ∀ n, Continuous (fun a : A => (g a).1 n) := by
    intro n
    exact ((continuous_apply n).comp continuous_subtype_val).comp hg
  have hclosed : ∀ n, IsClosed (C n) := by
    intro n
    exact isClosed_eq (hcoord n) continuous_const
  have hnonempty : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨a, ha⟩ := hsur n (y.1 n)
    exact ⟨a, ha⟩
  have hdecreasing : ∀ n, C (n + 1) ⊆ C n := by
    intro n a ha
    change (g a).1 n = y.1 n
    calc
      (g a).1 n =
          principalUnitQuotientCarrierTransition F (Nat.le_succ n)
            ((g a).1 (n + 1)) := ((g a).2 (Nat.le_succ n)).symm
      _ = principalUnitQuotientCarrierTransition F (Nat.le_succ n)
            (y.1 (n + 1)) := congrArg
              (principalUnitQuotientCarrierTransition F (Nat.le_succ n)) ha
      _ = y.1 n := y.2 (Nat.le_succ n)
  have hintersection : (⋂ n, C n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      C hdecreasing hnonempty (hclosed 0).isCompact hclosed
  obtain ⟨a, ha⟩ := hintersection
  refine ⟨a, ?_⟩
  apply Subtype.ext
  funext n
  exact Set.mem_iInter.mp ha n

/-- Additive-tag version of
`surjective_principalUnitInverseLimitCarrier_of_surjective_coordinates`, in
the form used by Iwasawa's additive homomorphism in the equal-characteristic field-unit structure theorem. -/
theorem Internal.surjective_additive_principalUnitInverseLimitCarrier_of_surjective_coordinates
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {A : Type w} [TopologicalSpace A] [CompactSpace A]
    (g : A → Additive (Internal.principalUnitInverseLimitCarrier F)) :
    letI : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
      fun _ => ⊥
    Continuous g →
      (∀ n, Function.Surjective (fun a : A =>
        Additive.ofMul ((Additive.toMul (g a)).1 n))) →
        Function.Surjective g := by
  let : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⊥
  intro hg hsur
  let gm : A → Internal.principalUnitInverseLimitCarrier F := fun a =>
    Additive.toMul (g a)
  have hgm : Continuous gm := hg
  have hsurm : ∀ n, Function.Surjective (fun a : A => (gm a).1 n) := by
    intro n y
    obtain ⟨a, ha⟩ := hsur n (Additive.ofMul y)
    exact ⟨a, Additive.ofMul.injective ha⟩
  have hgmSur : Function.Surjective gm :=
    Internal.surjective_principalUnitInverseLimitCarrier_of_surjective_coordinates
      F gm hgm hsurm
  intro y
  obtain ⟨a, ha⟩ := hgmSur (Additive.toMul y)
  exact ⟨a, Additive.toMul.injective ha⟩

/-- Type-safe compact surjectivity criterion for the prodiscrete
principal-unit limit.  Both the inverse-limit topology and the discrete
coordinate topologies are part of the codomain types. -/
theorem Internal.surjective_principalUnitProdiscreteLimit_of_surjective_coordinates
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {A : Type w} [TopologicalSpace A] [CompactSpace A]
    (g : A → PrincipalUnitProdiscreteLimit F)
    (hg : Continuous g)
    (hsur : ∀ n, Function.Surjective fun a : A =>
      PrincipalUnitProdiscreteLimit.coordinate F n (g a)) :
    Function.Surjective g := by
  let : (n : ℕ) → TopologicalSpace (Internal.principalUnitQuotientCarrier F n) :=
    fun _ => ⊥
  let e := Internal.principalUnitProdiscreteLimitHomeomorphUnderlying F
  let gCarrier : A → Additive (Internal.principalUnitInverseLimitCarrier F) := fun a =>
    e (g a)
  have hgCarrier : Continuous gCarrier := e.continuous.comp hg
  have hsurCarrier : ∀ n, Function.Surjective fun a : A =>
      Additive.ofMul ((Additive.toMul (gCarrier a)).1 n) := by
    intro n y
    obtain ⟨a, ha⟩ := hsur n
      (DiscretePrincipalUnitQuotient.of F n y)
    refine ⟨a, ?_⟩
    exact congrArg DiscretePrincipalUnitQuotient.val ha
  have hCarrier : Function.Surjective gCarrier :=
    Internal.surjective_additive_principalUnitInverseLimitCarrier_of_surjective_coordinates
      F gCarrier hgCarrier hsurCarrier
  intro y
  obtain ⟨a, ha⟩ := hCarrier (e y)
  exact ⟨a, e.injective ha⟩

/-- Public type-safe compact surjectivity criterion. -/
theorem surjective_principalUnitProdiscreteLimit_of_surjective_coordinates
    (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)
    {A : Type w} [TopologicalSpace A] [CompactSpace A]
    (g : A → PrincipalUnitProdiscreteLimit F)
    (hg : Continuous g)
    (hsur : ∀ n, Function.Surjective fun a : A =>
      PrincipalUnitProdiscreteLimit.coordinate F n (g a)) :
    Function.Surjective g :=
  Internal.surjective_principalUnitProdiscreteLimit_of_surjective_coordinates
    F g hg hsur

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Analytic.LogExpContinuity
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Topology of exponential and logarithm

This file supplies the topological part of the deep exponential–logarithm equivalence at the sharp
ramified endpoint `n > e / (p - 1)`.  The algebraic construction of the maps is supplied by the preceding modules;
here we prove that the endpoint
exponential and logarithm maps are continuous for the valuation topology.
-/

noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

open Filter
open WithZeroValuation
open scoped Topology

variable {K : Type u} [Field K]

/-- The endpoint exponential of the deep exponential–logarithm equivalence, as a homomorphism from the
additive ideal (written multiplicatively) to the higher principal units. -/
noncomputable def principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring) →*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n := by
  let hπ : v.IsUniformizer (π : K) :=
    isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval
  exact
    { toFun := fun a =>
        principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnK hnval hcomplete a.toAdd
      map_one' := by
        apply Subtype.ext
        apply Units.ext
        apply Subtype.ext
        simp [principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled]
      map_mul' := by
        intro a b
        simpa using
          principalUnitExpSeries_maximalIdealPow_add_eq_mul_ofWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnK hnval hcomplete a.toAdd b.toAdd }

/--
The defining evaluation formula for `principalUnitExpSeriesHomOfMaximalIdealPow` is
`principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled (v := v) (p := p) e n (π :=
π) hπval hn hlevel hnK hnval hcomplete a =
principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled (v := v) (p := p) e n (π := π)
(isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval) hπval hn hlevel hnK hnval hcomplete
a.toAdd`.
-/
@[simp] theorem principalUnitExpSeriesHomOfMaximalIdealPow_apply
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a : Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπval hn hlevel
        hnK hnval hcomplete a =
      principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π)
        (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
        hπval hn hlevel
        hnK hnval hcomplete a.toAdd :=
  rfl

/-- The field value of the endpoint exponential is continuous at the origin.
The proof is the valuation estimate `v(Exp(a) - 1) = v(a)`: membership in `m^n`
puts every nonzero `a` above the ramified convergence threshold. -/
theorem continuousAt_zero_principalUnitExpSeries_maximalIdealPow_fieldVal_ofWithZeroValuationScaled
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ContinuousAt
      (fun a :
          ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
            Ideal (completeDVFOfWithZeroValuation v).valuationSubring) =>
        ((((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π)
            (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
            hπval hn hlevel
            hnK hnval hcomplete a :
          LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n) :
          (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
          (completeDVFOfWithZeroValuation v).valuationSubring) : K))
      0 := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hπ : v.IsUniformizer (π : K) :=
    isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let E :=
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnK hnval hcomplete
  have hcoe : Continuous
      (fun a : (F.maximalIdeal ^ n : Ideal F.valuationSubring) =>
        ((a : F.valuationSubring) : K)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hEzero : ((((E 0 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) :
      F.valuationSubringˣ) : F.valuationSubring) : K) = 1 := by
    simp [E, principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled]
  rw [ContinuousAt, Filter.tendsto_def]
  intro s hs
  rw [hEzero, Valued.mem_nhds] at hs
  obtain ⟨γ, hγ⟩ := hs
  have hball : {x : K |
      v x < MonoidWithZeroHom.ValueGroup₀.embedding γ.1} ∈
      𝓝 (0 : K) := by
    apply Valued.mem_nhds_zero.mpr
    exact ⟨γ, by
      intro x hx
      change v.restrict x < γ.1 at hx
      rw [Valuation.restrict_lt_iff_lt_embedding] at hx
      exact hx⟩
  have hpre :
      {a : (F.maximalIdeal ^ n : Ideal F.valuationSubring) |
        v (((a : F.valuationSubring) : K)) <
          MonoidWithZeroHom.ValueGroup₀.embedding γ.1} ∈ 𝓝 0 := by
    have ht := (hcoe.tendsto
      (0 : (F.maximalIdeal ^ n : Ideal F.valuationSubring))) hball
    simpa using ht
  refine Filter.mem_of_superset hpre ?_
  intro a ha
  change v (((a : F.valuationSubring) : K)) <
    MonoidWithZeroHom.ValueGroup₀.embedding γ.1 at ha
  apply hγ
  change v.restrict
    (((((E a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) :
      F.valuationSubringˣ) : F.valuationSubring) : K) - 1) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  let x : K := ((a : F.valuationSubring) : K)
  by_cases hx : x = 0
  · simpa [E, principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled,
      x, hx] using
        (MonoidWithZeroHom.ValueGroup₀.embedding_unit_pos γ)
  · have hge :
        (n : ℤ) ≤ (ofWithZeroValuation v).val (Units.mk0 x hx) := by
      simpa [F, x] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n
          (a := (a : F.valuationSubring)) a.property hx
    have hthreshold :
        (e : ℚ) / ((p : ℚ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ) :=
      lt_of_lt_of_le hlevel (by exact_mod_cast hge)
    have hv :=
      valuation_expSeriesField_sub_one_eq_self_ofWithZeroValuation_scaled_of_threshold
        (v := v) (p := p) e (x := x) hx hnK hnval hthreshold hcomplete
    rw [principalUnitExpSeries_maximalIdealPow_val_ofWithZeroValuationScaled,
      hv]
    simpa [x] using ha

/-- The field value of the endpoint exponential is continuous everywhere.
Translation in `m^n`, exponential additivity, and continuity of multiplication
reduce this to the preceding continuity statement at zero. -/
theorem continuous_principalUnitExpSeries_maximalIdealPow_fieldVal_ofWithZeroValuationScaled
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous
      (fun a :
          ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
            Ideal (completeDVFOfWithZeroValuation v).valuationSubring) =>
        ((((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π)
            (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
            hπval hn hlevel
            hnK hnval hcomplete a :
          LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n) :
          (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
          (completeDVFOfWithZeroValuation v).valuationSubring) : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hπ : v.IsUniformizer (π : K) :=
    isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let E :=
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnK hnval hcomplete
  let f : (F.maximalIdeal ^ n : Ideal F.valuationSubring) → K :=
    fun a => ((((E a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) :
      F.valuationSubringˣ) : F.valuationSubring) : K)
  have hzero : ContinuousAt f 0 := by
    simpa [F, E, f] using
      continuousAt_zero_principalUnitExpSeries_maximalIdealPow_fieldVal_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπval hn hlevel
        hnK hnval hcomplete
  rw [continuous_iff_continuousAt]
  intro a
  have hshiftContinuous : Continuous
      (fun b : (F.maximalIdeal ^ n : Ideal F.valuationSubring) => b - a) := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact
      (continuous_subtype_val.comp continuous_subtype_val).sub
        continuous_const
  have hshift : ContinuousAt
      (fun b : (F.maximalIdeal ^ n : Ideal F.valuationSubring) => b - a) a :=
    hshiftContinuous.continuousAt
  have hshiftExp : ContinuousAt (fun b => f (b - a)) a :=
    hzero.comp_of_eq hshift (sub_self a)
  have htranslated : ContinuousAt (fun b => f a * f (b - a)) a :=
    continuousAt_const.mul hshiftExp
  convert htranslated using 1
  funext b
  have hadd :=
    principalUnitExpSeries_maximalIdealPow_add_eq_mul_ofWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnK hnval hcomplete a (b - a)
  have hfield := congrArg
    (fun u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n =>
      ((((u : F.valuationSubringˣ) : F.valuationSubring) : K))) hadd
  simpa [f, E, add_sub_cancel_right] using hfield

/-- The exponential endpoint `m^n → U^n` of the deep exponential–logarithm equivalence is continuous.
The unit topology records both a unit and its inverse; the inverse component is
the same continuous exponential evaluated at `-a`. -/
theorem continuous_principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous
      (principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπval hn hlevel
        hnK hnval hcomplete) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let I : Type u := (F.maximalIdeal ^ n : Ideal F.valuationSubring)
  let H : Multiplicative I →* LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n :=
    principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπval hn hlevel
      hnK hnval hcomplete
  have hFieldAdd : Continuous
      (fun a : I => ((((H (Multiplicative.ofAdd a) :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) : F.valuationSubringˣ) :
        F.valuationSubring) : K)) := by
    simpa [F, I, H] using
      continuous_principalUnitExpSeries_maximalIdealPow_fieldVal_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπval hn hlevel
        hnK hnval hcomplete
  have hField : Continuous
      (fun a : Multiplicative I => ((((H a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) :
        F.valuationSubringˣ) : F.valuationSubring) : K)) := by
    convert hFieldAdd.comp continuous_toAdd using 1
    rfl
  have hVal : Continuous
      (fun a : Multiplicative I =>
        (((H a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) : F.valuationSubringˣ) :
          F.valuationSubring)) := by
    apply Continuous.subtype_mk
    exact hField
  have hNegI : Continuous (fun a : I => -a) := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).neg
  have hNeg : Continuous (fun a : Multiplicative I => -(a.toAdd)) :=
    hNegI.comp continuous_toAdd
  let Hinv : Multiplicative I → F.valuationSubringˣ :=
    fun a => ((H a : F.valuationSubringˣ)⁻¹)
  have hFieldInv : Continuous
      (fun a : Multiplicative I => ((Hinv a : F.valuationSubring) : K)) := by
    have hnegexp := hFieldAdd.comp hNeg
    convert hnegexp using 1
    funext a
    simp [Hinv]
  have hInvVal : Continuous
      (fun a : Multiplicative I => (Hinv a : F.valuationSubring)) := by
    apply Continuous.subtype_mk
    exact hFieldInv
  have hUnits : Continuous
      (fun a : Multiplicative I =>
        ((H a : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n) : F.valuationSubringˣ)) := by
    rw [Units.continuous_iff]
    exact ⟨hVal, by simpa [Hinv] using hInvVal⟩
  change Continuous H
  apply Continuous.subtype_mk
  exact hUnits

/-- The logarithm endpoint `U^n → m^n` of the deep exponential–logarithm equivalence is continuous.
It is the restriction of the continuous logarithm on `U^1`; the two subtype
lifts merely record the already-proved fact that its value lies in `m^n`. -/
theorem continuous_principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous
      (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π)
        (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
        hπval hn hlevel
        hnK hnval hcomplete) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hπ : v.IsUniformizer (π : K) :=
    isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let ι : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n → LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1 :=
    fun u => ⟨(u : F.valuationSubringˣ),
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.antitone F hn u.property⟩
  have hι : Continuous ι := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  let L : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F 1 →* Multiplicative K :=
    principalUnitLogSeriesHomOfWithZeroValuationScaled
      (v := v) (p := p) e hnK hnval hcomplete
  have hL : Continuous L := by
    simpa [F, L] using
      continuous_principalUnitLogSeriesHomOfWithZeroValuationScaled
        (v := v) (p := p) e hnK hnval hcomplete
  have hfield : Continuous
      (fun u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n => (L (ι u)).toAdd) :=
    continuous_toAdd.comp (hL.comp hι)
  have hfieldEndpoint : Continuous
      (fun u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n =>
        (((principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnK hnval hcomplete u :
            (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
          F.valuationSubring) : K)) := by
    convert hfield using 1
    funext u
    change principalUnitLogSeriesOfWithZeroValuation v (ι u) hnK =
      Multiplicative.toAdd (L (ι u))
    exact
      (principalUnitLogSeriesHomOfWithZeroValuationScaled_apply_toAdd
        (v := v) (p := p) e hnK hnval hcomplete (ι u)).symm
  have hValEndpoint : Continuous
      (fun u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n =>
        ((principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnK hnval hcomplete u :
            (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
          F.valuationSubring)) := by
    apply Continuous.subtype_mk
    exact hfieldEndpoint
  apply Continuous.subtype_mk
  exact hValEndpoint

/-- The deep exponential–logarithm equivalence as a topological group isomorphism, once the two exact
series-composition identities have been supplied.  Continuity of both maps is
not an assumption: it is furnished by the endpoint theorems above. -/
noncomputable def principalUnitExpLogContinuousMulEquivOfExact_ofWithZeroValuationScaled
    [Algebra ℚ K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hlog_exp :
      ∀ a :
        ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
          Ideal (completeDVFOfWithZeroValuation v).valuationSubring),
        principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π)
          (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
          hπval hn hlevel
          hnKlog hnvalLog hcomplete
          (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π)
            (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
            hπval hn hlevel
            hnKexp hnvalExp hcomplete a) = a)
    (hexp_log :
      ∀ u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n,
        principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π)
          (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
          hπval hn hlevel
          hnKexp hnvalExp hcomplete
          (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π)
            (isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval)
            hπval hn hlevel
            hnKlog hnvalLog hcomplete u) = u) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring) ≃ₜ*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n := by
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let hπ : v.IsUniformizer (π : K) :=
    isUniformizer_of_valuation_eq_exp_neg_one v (π : K) hπval
  exact
    { __ :=
        principalUnitExpLogMulEquivOfExact_ofWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKexp hnvalExp hnKlog hnvalLog hcomplete hlog_exp hexp_log
      continuous_toFun :=
        continuous_principalUnitExpSeriesHomOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπval hn hlevel
          hnKexp hnvalExp hcomplete
      continuous_invFun :=
        continuous_ofAdd.comp
          (continuous_principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπval hn hlevel
            hnKlog hnvalLog hcomplete) }

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Analytic.PrincipalUnitExpLogEquiv
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Exponential and logarithm on deep principal units

This file combines the two evaluated formal composition identities with the
valuation-theoretic endpoint maps and their continuity.  No finite-quotient
or defect-membership hypothesis remains in the public result.
-/

noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

/-- The local-field structure theory, the deep exponential–logarithm equivalence.  If the normalized valuation has
ramification index `e`, then for every `n > e/(p-1)` the exponential and
logarithm series give mutually inverse topological group isomorphisms
`m^n ≃ U^n` (with the additive source written multiplicatively).
Surjectivity onto the standard value group `ℤᵐ⁰` is the formal normalization
condition; a normalized uniformizer is chosen internally. -/
noncomputable def chosenExpLogContinuousMulEquiv
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (LocalField.ramificationIndexOfWithZeroValuation v : ℚ) /
          (((LocalField.ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring) ≃ₜ*
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v) n := by
  let F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let LF : LocalField.{u, 0} K := LocalField.ofWithZeroValuation v
  let hnormalized :=
    WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
      v hv
  let π : (completeDVFOfWithZeroValuation v).valuationSubring :=
    Classical.choose hnormalized
  have hπval : v (π : K) = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec hnormalized
  let hπ : v.IsUniformizer (π : K) :=
    WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
      v (π : K) hπval
  let p : ℕ := LF.residueCharacteristic
  let e : ℕ := LocalField.ramificationIndexOfWithZeroValuation v
  haveI : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  letI : Fact p.Prime := by
    dsimp [p, LF]
    infer_instance
  have hlevel' : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ) := by
    simpa [e, p, LF] using hlevel
  have hpden : (0 : ℚ) < (p : ℚ) - 1 := by
    have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
    exact sub_pos.mpr (by exact_mod_cast hp)
  have hepos : (0 : ℚ) < (e : ℚ) := by
    exact_mod_cast LocalField.ramificationIndexOfWithZeroValuation_pos v
  have hnpos : 0 < n := by
    have hnq : (0 : ℚ) < (n : ℚ) :=
      lt_trans (div_pos hepos hpden) hlevel'
    exact_mod_cast hnq
  have hn : 1 ≤ n := hnpos
  let hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0) :=
    fun m => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  let hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0) :=
    fun m => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  let hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))) := by
    intro m
    simpa [e, p, LF] using
      LocalField.valuation_natCast_factorial_eq_exp_neg_ramificationIndex_mul_padicValNat
        v m
  let hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))) := by
    intro m
    simpa [e, p, LF] using
      LocalField.valuation_natCast_succ_eq_exp_neg_ramificationIndex_mul_padicValNat
        v m
  have hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K :=
    WithZeroValuationTopology.completeSpace_ofWithZeroValuation v
  have hlevelR : (e : ℝ) / ((p : ℝ) - 1) < (n : ℝ) := by
    exact_mod_cast hlevel'
  have hthreshold_of_mem :
      ∀ (a : F.valuationSubring), a ∈ F.maximalIdeal ^ n →
        ∀ hx : (a : K) ≠ 0,
          (e : ℝ) / ((p : ℝ) - 1) <
            ((ofWithZeroValuation v).val (Units.mk0 (a : K) hx) : ℝ) := by
    intro a ha hx
    have hge :
        (n : ℤ) ≤
          (ofWithZeroValuation v).val (Units.mk0 (a : K) hx) := by
      simpa [F] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n a ha hx
    exact lt_of_lt_of_le hlevelR (by exact_mod_cast hge)
  have hlog_exp :
      ∀ a : (F.maximalIdeal ^ n : Ideal F.valuationSubring),
        principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel'
          hnKlog hnvalLog hcomplete
          (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel'
            hnKexp hnvalExp hcomplete a) = a := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    simpa [principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled,
      principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled, F] using
      logOnePlusSeries_expSeries_sub_one_eq_self_ofWithZeroValuation_scaled_of_threshold
        (v := v) (p := p) e (((a : F.valuationSubring) : K))
        hnKexp hnvalExp hnKlog hnvalLog
        (hthreshold_of_mem (a : F.valuationSubring) a.property) hcomplete
  have hexp_log :
      ∀ u : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F n,
        principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel'
          hnKexp hnvalExp hcomplete
          (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel'
            hnKlog hnvalLog hcomplete u) = u := by
    intro u
    let a : F.valuationSubring :=
      ((u : F.valuationSubringˣ) : F.valuationSubring) - 1
    have ha : a ∈ F.maximalIdeal ^ n := by
      simpa [a] using
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff
          (F := F) n (u : F.valuationSubringˣ)).1 u.property
    have hexact :=
      expSeries_logOnePlusSeries_eq_one_add_ofWithZeroValuation_scaled_of_threshold
        (v := v) (p := p) e (a : K) hnKlog hnvalLog hnKexp hnvalExp
        (hthreshold_of_mem a ha) hcomplete
    apply Subtype.ext
    apply Units.ext
    apply Subtype.ext
    simpa [a,
      principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled,
      principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled, F] using hexact
  exact
    principalUnitExpLogContinuousMulEquivOfExact_ofWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπval hn hlevel'
      hnKexp hnvalExp hnKlog hnvalLog hcomplete hlog_exp hexp_log

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PadicModuleStructure
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Topological structure of a finite p-adic module

This file packages the PID step in the mixed-characteristic proof of
the local-field structure theory, the field-unit structure theorem.  Once the torsion submodule is known to
be a finite cyclic group of order `p^a`, and the torsion-free quotient has
rank `d`, the module is topologically the product of that cyclic factor and
`d` copies of `Z_p`.
-/

noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace CompleteDVF
namespace higherPrincipalUnitGroup

/-- A finite topological `Z_p`-module with cyclic torsion of order `p^a` and
torsion-free quotient of rank `d` is topologically
`ZMod (p^a) × Z_p^d`.

The algebraic splitting is obtained by projectively lifting the quotient map
and applying `lequivProdOfRightSplitExact`.  For continuity, its restriction
to the finite torsion factor is automatic, while its restriction to the free
factor is a linear map out of a finite Cartesian power of `Z_p`. -/
noncomputable def chosenPadicModuleContinuousAddEquivZModProdFinPi
    (p : ℕ) [Fact p.Prime]
    (M : Type u) [TopologicalSpace M] [AddCommGroup M] [Module ℤ_[p] M]
    [ContinuousAdd M] [ContinuousSMul ℤ_[p] M]
    [CompactSpace M] [T2Space M] [Module.Finite ℤ_[p] M]
    (a d : ℕ)
    [Finite (Submodule.torsion ℤ_[p] M)]
    (hcyclic : IsAddCyclic (Submodule.torsion ℤ_[p] M))
    (hcard : Nat.card (Submodule.torsion ℤ_[p] M) = p ^ a)
    (hfinrank : Module.finrank ℤ_[p]
      (M ⧸ Submodule.torsion ℤ_[p] M) = d) :
    (ZMod (p ^ a) × (Fin d → ℤ_[p])) ≃ₜ+ M := by
  let T : Submodule ℤ_[p] M := Submodule.torsion ℤ_[p] M
  let Q := M ⧸ T
  letI : Module.Finite ℤ_[p] Q := Module.Finite.quotient ℤ_[p] T
  letI : Module.IsTorsionFree ℤ_[p] Q :=
    Submodule.QuotientTorsion.instIsTorsionFree
  letI : Module.Free ℤ_[p] Q :=
    Module.free_of_finite_type_torsion_free'
  let b : Module.Basis (Fin d) ℤ_[p] Q :=
    Module.finBasisOfFinrankEq ℤ_[p] Q (by simpa [Q, T] using hfinrank)
  let q : M →ₗ[ℤ_[p]] Q := T.mkQ
  have hliftExists : ∃ lift : Q →ₗ[ℤ_[p]] M,
      q.comp lift = LinearMap.id :=
    Module.projective_lifting_property q LinearMap.id T.mkQ_surjective
  let lift : Q →ₗ[ℤ_[p]] M := Classical.choose hliftExists
  have hlift : q.comp lift = LinearMap.id := Classical.choose_spec hliftExists
  have hexact : LinearMap.range T.subtype = LinearMap.ker q := by
    change LinearMap.range T.subtype = LinearMap.ker T.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  let split : (T × Q) ≃ₗ[ℤ_[p]] M :=
    lequivProdOfRightSplitExact T.injective_subtype hexact hlift
  let torsionEquiv : ZMod (p ^ a) ≃+ T := by
    rw [← hcard]
    exact zmodAddCyclicAddEquiv hcyclic
  let freeEquiv : (Fin d → ℤ_[p]) ≃ₗ[ℤ_[p]] Q := b.equivFun.symm
  let algebraic : (ZMod (p ^ a) × (Fin d → ℤ_[p])) ≃+ M :=
    (torsionEquiv.prodCongr freeEquiv.toAddEquiv).trans split.toAddEquiv
  let freeToM : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] M :=
    split.toLinearMap.comp
      ((LinearMap.inr ℤ_[p] T Q).comp freeEquiv.toLinearMap)
  have hfree : Continuous freeToM :=
    continuous_padicInt_finPi_linearMap d freeToM
  have htorsion : Continuous (fun z : ZMod (p ^ a) =>
      split (torsionEquiv z, (0 : Q))) :=
    continuous_of_discreteTopology
  have halgebraic : Continuous algebraic := by
    have hfun : (fun z : ZMod (p ^ a) × (Fin d → ℤ_[p]) => algebraic z) =
        fun z =>
          split (torsionEquiv z.1, (0 : Q)) +
            freeToM z.2 := by
      funext z
      change split (torsionEquiv z.1, freeEquiv z.2) =
        split (torsionEquiv z.1, 0) + split (0, freeEquiv z.2)
      rw [← split.map_add]
      simp
    change Continuous (fun z => algebraic z)
    rw [hfun]
    exact (htorsion.comp continuous_fst).add (hfree.comp continuous_snd)
  exact continuousAddEquivOfCompactToT2 algebraic halgebraic

end higherPrincipalUnitGroup
end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.FiniteCoefficientLaurent
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Coefficient-field descent for Laurent series

This file starts the remaining equal-characteristic descent in the local-field structure classification: a finite coefficient field `k` of characteristic `p` gives a canonical
coefficientwise map from `F_p((X))` to `k((X))`.
-/

noncomputable section

universe u v

namespace LocalFieldTheory.DiscreteValuationField
namespace FiniteCoefficientLaurent

open scoped LaurentSeries PowerSeries

section PowerSeriesFinite

variable {R : Type u} {A : Type v} [Field R] [Field A] [Algebra R A]

/-- If the coefficient field extension `A/R` is finite-dimensional, then
`A⟦X⟧` is finitely generated over `R⟦X⟧`.  A finite `R`-basis of `A` gives
generators by embedding basis vectors as constant power series. -/
theorem powerSeries_moduleFinite_of_finiteDimensional
    [FiniteDimensional R A] :
    Module.Finite R⟦X⟧ A⟦X⟧ := by
  classical
  let b : Module.Basis (Fin (Module.finrank R A)) R A := Module.finBasis R A
  let gens : Finset A⟦X⟧ :=
    Finset.univ.image fun i : Fin (Module.finrank R A) =>
      PowerSeries.C (b i)
  refine ⟨gens, ?_⟩
  rw [eq_top_iff]
  intro f _hf
  let coord : Fin (Module.finrank R A) → R⟦X⟧ :=
    fun i => PowerSeries.mk fun n => b.repr (PowerSeries.coeff n f) i
  have hsum :
      (∑ i : Fin (Module.finrank R A),
          coord i • PowerSeries.C (b i)) = f := by
    apply PowerSeries.ext
    intro n
    calc
      PowerSeries.coeff n
          (∑ i : Fin (Module.finrank R A),
            coord i • PowerSeries.C (b i)) =
          ∑ i : Fin (Module.finrank R A),
            algebraMap R A (b.repr (PowerSeries.coeff n f) i) * b i := by
        simp [coord, Algebra.smul_def, PowerSeries.algebraMap_apply'',
          PowerSeries.coeff_map]
      _ = PowerSeries.coeff n f := by
        simpa [Algebra.smul_def] using
          (b.sum_repr (PowerSeries.coeff n f))
  rw [← hsum]
  exact
    Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (coord i) <|
        Submodule.subset_span (by
          simp [gens])

end PowerSeriesFinite

variable (p : ℕ) (k : Type u) [Fact p.Prime] [Field k] [CharP k p]

/-- A finite field of characteristic `p` is finite-dimensional over its prime
field `ZMod p`. -/
theorem zmod_finiteDimensional_of_finite [Finite k] :
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    FiniteDimensional (ZMod p) k := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  have : Fintype k := Fintype.ofFinite k
  exact Module.finite_def.2 <| by
    simpa using
    (Submodule.fg_span (R := ZMod p) (M := k)
      (s := Set.univ) (Set.finite_univ : (Set.univ : Set k).Finite))

/-- Finite generation of `k⟦X⟧` over `F_p⟦X⟧`, for a finite coefficient
field `k` of characteristic `p`. -/
theorem zmodPowerSeries_moduleFinite [Finite k] :
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    Module.Finite (ZMod p)⟦X⟧ k⟦X⟧ := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  have : FiniteDimensional (ZMod p) k :=
    zmod_finiteDimensional_of_finite p k
  exact powerSeries_moduleFinite_of_finiteDimensional (R := ZMod p) (A := k)

/-- Coefficientwise map on power series induced by the prime-field embedding
`ZMod p -> k`. -/
noncomputable def zmodPowerSeriesCoeffMap :
    (ZMod p)⟦X⟧ →+* k⟦X⟧ := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  exact PowerSeries.map (algebraMap (ZMod p) k)

/--
Establishes the identity `zmodPowerSeriesCoeffMap p k (PowerSeries.C a) = PowerSeries.C
((ZMod.castHom (m := p) dvd_rfl k) a)`.
-/
@[simp]
theorem zmodPowerSeriesCoeffMap_C (a : ZMod p) :
    zmodPowerSeriesCoeffMap p k (PowerSeries.C a) =
      PowerSeries.C ((ZMod.castHom (m := p) dvd_rfl k) a) := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  rw [zmodPowerSeriesCoeffMap, PowerSeries.map_C]
  change PowerSeries.C ((algebraMap (ZMod p) k) a) =
    PowerSeries.C ((ZMod.castHom (m := p) dvd_rfl k) a)
  rfl

/-- Establishes the identity `zmodPowerSeriesCoeffMap p k PowerSeries.X = PowerSeries.X`. -/
@[simp]
theorem zmodPowerSeriesCoeffMap_X :
    zmodPowerSeriesCoeffMap p k PowerSeries.X = PowerSeries.X := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  simp [zmodPowerSeriesCoeffMap]

/-- The coefficientwise power-series map is finite when the coefficient field
extension `k / F_p` is finite. -/
theorem zmodPowerSeriesCoeffMap_finite [Finite k] :
    (zmodPowerSeriesCoeffMap p k).Finite := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  change Module.Finite (ZMod p)⟦X⟧ k⟦X⟧
  exact zmodPowerSeries_moduleFinite p k

/-- The image of `X` under the coefficientwise power-series map is invertible
after passing to Laurent series. -/
theorem zmodPowerSeriesCoeffMap_X_isUnit :
    IsUnit
      ((algebraMap k⟦X⟧ k⸨X⸩).comp (zmodPowerSeriesCoeffMap p k)
        (PowerSeries.X : (ZMod p)⟦X⟧)) := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  simp [zmodPowerSeriesCoeffMap]

/-- Coefficientwise Laurent-series map induced from `ZMod p -> k`. -/
noncomputable def zmodLaurentCoeffMap :
    (ZMod p)⸨X⸩ →+* k⸨X⸩ := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let φ : ZMod p →+* k := algebraMap (ZMod p) k
  exact
  { toFun := fun f => f.map φ
    map_zero' := by
      change HahnSeries.map (0 : (ZMod p)⸨X⸩) φ.toZeroHom = 0
      exact HahnSeries.map_zero (Γ := ℤ) (R := ZMod p) (S := k) φ.toZeroHom
    map_one' := by
      change HahnSeries.map (1 : (ZMod p)⸨X⸩) φ.toMonoidWithZeroHom = 1
      exact
        HahnSeries.map_one (Γ := ℤ) (R := ZMod p) (S := k)
          φ.toMonoidWithZeroHom
    map_add' := by
      intro x y
      change
        HahnSeries.map (x + y) φ.toAddMonoidHom =
          HahnSeries.map x φ.toAddMonoidHom +
            HahnSeries.map y φ.toAddMonoidHom
      exact
        HahnSeries.map_add (Γ := ℤ) (R := ZMod p) (S := k)
          φ.toAddMonoidHom
    map_mul' := by
      intro x y
      change
        HahnSeries.map (x * y) φ.toNonUnitalRingHom =
          HahnSeries.map x φ.toNonUnitalRingHom *
            HahnSeries.map y φ.toNonUnitalRingHom
      exact
        HahnSeries.map_mul (Γ := ℤ) (R := ZMod p) (S := k)
          φ.toNonUnitalRingHom }

/--
Establishes the identity `(zmodLaurentCoeffMap p k f).coeff n = (ZMod.castHom (m := p) dvd_rfl k)
(f.coeff n)`.
-/
@[simp]
theorem zmodLaurentCoeffMap_coeff (f : (ZMod p)⸨X⸩) (n : ℤ) :
    (zmodLaurentCoeffMap p k f).coeff n =
      (ZMod.castHom (m := p) dvd_rfl k) (f.coeff n) := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  change (HahnSeries.map f (algebraMap (ZMod p) k)).coeff n =
    (ZMod.castHom (m := p) dvd_rfl k) (f.coeff n)
  have hφ :
      algebraMap (ZMod p) k = ZMod.castHom (m := p) dvd_rfl k := rfl
  rw [hφ]
  rfl

/--
Establishes the identity `zmodLaurentCoeffMap p k (HahnSeries.C (Γ := ℤ) a : (ZMod p)⸨X⸩) =
(HahnSeries.C (Γ := ℤ) ((ZMod.castHom (m := p) dvd_rfl k) a) : k⸨X⸩)`.
-/
@[simp]
theorem zmodLaurentCoeffMap_C (a : ZMod p) :
    zmodLaurentCoeffMap p k (HahnSeries.C (Γ := ℤ) a : (ZMod p)⸨X⸩) =
      (HahnSeries.C (Γ := ℤ) ((ZMod.castHom (m := p) dvd_rfl k) a) :
        k⸨X⸩) := by
  let : Algebra (ZMod p) k := ZMod.algebra k p
  change
    HahnSeries.map (HahnSeries.C (Γ := ℤ) a : (ZMod p)⸨X⸩)
        (algebraMap (ZMod p) k) =
      (HahnSeries.C (Γ := ℤ) ((ZMod.castHom (m := p) dvd_rfl k) a) :
        k⸨X⸩)
  rw [HahnSeries.map_C]
  change
    HahnSeries.C ((algebraMap (ZMod p) k) a) =
      (HahnSeries.C ((ZMod.castHom (m := p) dvd_rfl k) a) : k⸨X⸩)
  rfl

/--
Establishes the identity `(zmodLaurentCoeffMap p k).comp (algebraMap (ZMod p)⟦X⟧ (ZMod p)⸨X⸩) =
(algebraMap k⟦X⟧ k⸨X⸩).comp (zmodPowerSeriesCoeffMap p k)`.
-/
theorem zmodLaurentCoeffMap_comp_powerSeries :
    (zmodLaurentCoeffMap p k).comp
        (algebraMap (ZMod p)⟦X⟧ (ZMod p)⸨X⸩) =
      (algebraMap k⟦X⟧ k⸨X⸩).comp
        (zmodPowerSeriesCoeffMap p k) := by
  ext f n
  cases n with
  | ofNat n =>
      simp [zmodLaurentCoeffMap, zmodPowerSeriesCoeffMap,
        LaurentSeries.coe_algebraMap, LaurentSeries.coeff_coe_powerSeries,
        PowerSeries.coeff_map]
  | negSucc n =>
      simp [zmodLaurentCoeffMap, zmodPowerSeriesCoeffMap,
        LaurentSeries.coe_algebraMap, PowerSeries.coeff_coe]

/--
Establishes the identity `zmodLaurentCoeffMap p k ((algebraMap (ZMod p)⟦X⟧ (ZMod p)⸨X⸩)
(PowerSeries.X : (ZMod p)⟦X⟧)) = (algebraMap k⟦X⟧ k⸨X⸩) (PowerSeries.X : k⟦X⟧)`.
-/
@[simp]
theorem zmodLaurentCoeffMap_powerSeries_X :
    zmodLaurentCoeffMap p k
        ((algebraMap (ZMod p)⟦X⟧ (ZMod p)⸨X⸩)
          (PowerSeries.X : (ZMod p)⟦X⟧)) =
      (algebraMap k⟦X⟧ k⸨X⸩) (PowerSeries.X : k⟦X⟧) := by
  change
    ((zmodLaurentCoeffMap p k).comp
        (algebraMap (ZMod p)⟦X⟧ (ZMod p)⸨X⸩))
      (PowerSeries.X : (ZMod p)⟦X⟧) =
    (algebraMap k⟦X⟧ k⸨X⸩) (PowerSeries.X : k⟦X⟧)
  rw [zmodLaurentCoeffMap_comp_powerSeries]
  simp

/-- The induced algebra structure of `k((X))` over `F_p((X))`. -/
@[reducible]
noncomputable def zmodLaurentCoeffAlgebra :
    Algebra ((ZMod p)⸨X⸩) (k⸨X⸩) :=
  RingHom.toAlgebra (zmodLaurentCoeffMap p k)

/-- The algebra map from `F_p((X))` to `k((X))` is the coefficientwise extension map. -/
theorem zmodLaurentCoeffAlgebra_algebraMap :
    letI : Algebra ((ZMod p)⸨X⸩) (k⸨X⸩) :=
      zmodLaurentCoeffAlgebra p k
    algebraMap ((ZMod p)⸨X⸩) (k⸨X⸩) =
      zmodLaurentCoeffMap p k := by
  rfl

/-- The Laurent series whose coefficients are one coordinate of the coefficients
of `f` with respect to a fixed `ZMod p`-basis of `k`. -/
noncomputable def zmodLaurentCoeffCoord {ι : Type*} [Algebra (ZMod p) k]
    (b : Module.Basis ι (ZMod p) k) (f : k⸨X⸩) (i : ι) :
    (ZMod p)⸨X⸩ :=
  HahnSeries.ofSuppBddBelow
    (fun n : ℤ => b.repr (f.coeff n) i)
    (by
      refine ⟨f.order, ?_⟩
      intro n hn
      by_contra hlt
      have hzero : f.coeff n = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (not_le.mp hlt)
      exact hn (by simp [hzero]))

omit [CharP k p] in
/--
Establishes the identity `(zmodLaurentCoeffCoord (p := p) (k := k) b f i).coeff n = b.repr
(f.coeff n) i`.
-/
@[simp]
theorem zmodLaurentCoeffCoord_coeff {ι : Type*} [Algebra (ZMod p) k]
    (b : Module.Basis ι (ZMod p) k) (f : k⸨X⸩) (i : ι) (n : ℤ) :
    (zmodLaurentCoeffCoord (p := p) (k := k) b f i).coeff n =
      b.repr (f.coeff n) i := by
  exact congrFun
    (HahnSeries.coeff_ofSuppBddBelow
      (f := fun m : ℤ => b.repr (f.coeff m) i))
    n

/-- Finite generation of `k((X))` as a module over `F_p((X))`. -/
theorem zmodLaurent_moduleFinite [Finite k] :
    letI : Algebra ((ZMod p)⸨X⸩) (k⸨X⸩) :=
      zmodLaurentCoeffAlgebra p k
    Module.Finite ((ZMod p)⸨X⸩) (k⸨X⸩) := by
  classical
  let : Algebra (ZMod p) k := ZMod.algebra k p
  have : FiniteDimensional (ZMod p) k :=
    zmod_finiteDimensional_of_finite p k
  let : Algebra ((ZMod p)⸨X⸩) (k⸨X⸩) :=
    zmodLaurentCoeffAlgebra p k
  let b : Module.Basis (Fin (Module.finrank (ZMod p) k)) (ZMod p) k :=
    Module.finBasis (ZMod p) k
  let gens : Finset k⸨X⸩ :=
    Finset.univ.image fun i : Fin (Module.finrank (ZMod p) k) =>
      (HahnSeries.C (Γ := ℤ) (b i) : k⸨X⸩)
  refine ⟨gens, ?_⟩
  rw [eq_top_iff]
  intro f _hf
  let coord : Fin (Module.finrank (ZMod p) k) → (ZMod p)⸨X⸩ :=
    fun i => zmodLaurentCoeffCoord (p := p) (k := k) b f i
  have hsum :
      (∑ i : Fin (Module.finrank (ZMod p) k),
          coord i • (HahnSeries.C (Γ := ℤ) (b i) : k⸨X⸩)) = f := by
    ext n
    rw [HahnSeries.coeff_sum]
    calc
      (∑ i : Fin (Module.finrank (ZMod p) k),
          (coord i • (HahnSeries.C (Γ := ℤ) (b i) : k⸨X⸩) :
            k⸨X⸩).coeff n) =
        ∑ i : Fin (Module.finrank (ZMod p) k),
          algebraMap (ZMod p) k (b.repr (f.coeff n) i) * b i := by
          apply Finset.sum_congr rfl
          intro i _
          change
            ((HahnSeries.map
                (zmodLaurentCoeffCoord (p := p) (k := k) b f i)
                (algebraMap (ZMod p) k)) *
              (HahnSeries.C (Γ := ℤ) (b i) : k⸨X⸩)).coeff n = _
          rw [mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
            HahnSeries.map_coeff, zmodLaurentCoeffCoord_coeff]
          exact mul_comm _ _
      _ = f.coeff n := by
        simpa [Algebra.smul_def] using (b.sum_repr (f.coeff n))
  rw [← hsum]
  exact
    Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (coord i) <|
        Submodule.subset_span (by
          change (HahnSeries.C (Γ := ℤ) (b i) : k⸨X⸩) ∈
            (gens : Set k⸨X⸩)
          simp [gens])

/-- The Laurent-series coefficient map `F_p((X)) -> k((X))` is finite when
`k` is finite. -/
theorem zmodLaurentCoeffMap_finite [Finite k] :
    (zmodLaurentCoeffMap p k).Finite := by
  let : Algebra ((ZMod p)⸨X⸩) (k⸨X⸩) :=
    zmodLaurentCoeffAlgebra p k
  change Module.Finite ((ZMod p)⸨X⸩) (k⸨X⸩)
  exact zmodLaurent_moduleFinite p k

/-- Finite-dimensionality of `k((X))` over the literal prime-field Laurent
series `F_p((X))`. -/
theorem zmodLaurent_finiteDimensional [Finite k] :
    letI : Algebra ((ZMod p)⸨X⸩) (k⸨X⸩) :=
      zmodLaurentCoeffAlgebra p k
    FiniteDimensional ((ZMod p)⸨X⸩) (k⸨X⸩) := by
  let : Algebra ((ZMod p)⸨X⸩) (k⸨X⸩) :=
    zmodLaurentCoeffAlgebra p k
  exact zmodLaurent_moduleFinite p k

end FiniteCoefficientLaurent
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Padic.Cyclotomic.TotallyRamified.EisensteinPolynomial
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# The Eisenstein polynomial of the `p`-power cyclotomic extension

For a primitive `p ^ m`-th root of unity `ζ`, with `m > 0`, the local
cyclotomic calculation proves that `ℚ_[p](ζ) / ℚ_[p]` is totally ramified of degree
`φ (p ^ m)`, identifies its Galois group with `(ZMod (p ^ m))ˣ`, identifies
its valuation ring with `ℤ_[p][ζ]`, and shows that `1 - ζ` is a prime
element of norm `p`.

The source is the translated cyclotomic Eisenstein polynomial
`Φ_{p^(k+1)}(X + 1)`.  We first transport its integral Eisenstein criterion
to the actual p-adic integer ring; no irreducibility or ramification
conclusion is assumed.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open Polynomial
open scoped Polynomial

universe u

theorem padicCyclotomicTotallyRamified_norm_isUnit_iff
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A] (x : A) :
    IsUnit (Algebra.norm R x) ↔ IsUnit x := by
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det,
    Algebra.lmul_isUnit_iff]

/-- The translated prime-power cyclotomic polynomial over the actual p-adic
integer ring. -/
def padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt
    (p k : ℕ) [Fact p.Prime] : ℤ_[p][X] :=
  (cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (X + 1)

theorem padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_eq_map
    (p k : ℕ) [Fact p.Prime] :
    padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k =
      (((cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)).map
        (algebraMap ℤ ℤ_[p])) := by
  simp [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt, Polynomial.map_comp]

/-- The translated cyclotomic polynomial remains Eisenstein after
completion from `ℤ` to `ℤ_[p]`. -/
theorem padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_isEisensteinAt
    (p k : ℕ) [Fact p.Prime] :
    (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).IsEisensteinAt
      (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p])) := by
  let F : ℤ[X] := (cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)
  let G : ℤ_[p][X] := padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k
  have hF : F.IsEisensteinAt (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
    simpa [F] using cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p k
  have hGmonic : G.Monic := by
    dsimp [G, padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt]
    exact (cyclotomic.monic _ ℤ_[p]).comp_X_add_C 1
  refine hGmonic.isEisensteinAt_of_mem_of_notMem
    (Ideal.IsPrime.ne_top ((Ideal.span_singleton_prime PadicInt.prime_p.ne_zero).2
      PadicInt.prime_p)) ?_ ?_
  · intro i hi
    have hdeg : G.natDegree = F.natDegree := by
      change (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).natDegree = F.natDegree
      rw [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_eq_map]
      exact Polynomial.Monic.natDegree_map
        ((cyclotomic.monic (p ^ (k + 1)) ℤ).comp_X_add_C 1)
        (algebraMap ℤ ℤ_[p])
    have hmemF : F.coeff i ∈ Ideal.span ({(p : ℤ)} : Set ℤ) :=
      hF.mem (hdeg ▸ hi)
    rw [Ideal.mem_span_singleton] at hmemF ⊢
    change (p : ℤ_[p]) ∣ (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).coeff i
    rw [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_eq_map, coeff_map]
    obtain ⟨a, ha⟩ := hmemF
    refine ⟨(a : ℤ_[p]), ?_⟩
    simpa [F] using congrArg (algebraMap ℤ ℤ_[p]) ha
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hdiv
    change (p : ℤ_[p]) ^ 2 ∣
      (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).coeff 0 at hdiv
    rw [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_eq_map, coeff_map] at hdiv
    have hdivZ : (p : ℤ) ^ 2 ∣ F.coeff 0 :=
      (PadicInt.pow_p_dvd_int_iff 2 (F.coeff 0)).mp hdiv
    exact hF.notMem (by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hdivZ)

/-- The translated polynomial is irreducible over `ℤ_[p]` by Eisenstein. -/
theorem padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_irreducible
    (p k : ℕ) [Fact p.Prime] :
    Irreducible (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k) := by
  have hei := padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_isEisensteinAt p k
  have hprime :
      (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p])).IsPrime :=
    (Ideal.span_singleton_prime PadicInt.prime_p.ne_zero).2 PadicInt.prime_p
  have hmonic : (padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k).Monic :=
    (cyclotomic.monic _ ℤ_[p]).comp_X_add_C 1
  apply hei.irreducible hprime hmonic.isPrimitive
  rw [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt, natDegree_comp,
    show (X + 1 : ℤ_[p][X]) = X + C 1 by simp,
    natDegree_X_add_C, mul_one, natDegree_cyclotomic]
  exact (Nat.totient_pos.mpr (pow_pos (Fact.out : Nat.Prime p).pos _))

/-- The translated polynomial is irreducible over the p-adic field. -/
theorem padicCyclotomicTotallyRamifiedShiftedCyclotomicPadic_irreducible
    (p k : ℕ) [Fact p.Prime] :
    Irreducible
      ((cyclotomic (p ^ (k + 1)) ℚ_[p]).comp (X + 1)) := by
  let G := padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k
  have hG : Irreducible G :=
    padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt_irreducible p k
  have hGmonic : G.Monic := (cyclotomic.monic _ ℤ_[p]).comp_X_add_C 1
  have hmap : Irreducible (G.map (algebraMap ℤ_[p] ℚ_[p])) :=
    hGmonic.irreducible_iff_irreducible_map_fraction_map.mp hG
  simpa [G, padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt,
    Polynomial.map_comp] using hmap

/-- The prime-power cyclotomic polynomial is irreducible over `ℚ_[p]`.
This supplies the local irreducibility input for the ramification analysis. -/
theorem padicCyclotomicPolynomial_irreducible_prime_pow_succ
    (p k : ℕ) [Fact p.Prime] :
    Irreducible (cyclotomic (p ^ (k + 1)) ℚ_[p]) := by
  let F : ℚ_[p][X] := cyclotomic (p ^ (k + 1)) ℚ_[p]
  have hs : Irreducible (F.comp (X + 1)) := by
    simpa [F] using padicCyclotomicTotallyRamifiedShiftedCyclotomicPadic_irreducible p k
  have hb := hs.map (Polynomial.algEquivAevalXAddC (-1 : ℚ_[p]))
  rw [Polynomial.algEquivAevalXAddC_apply, ← comp_eq_aeval] at hb
  simpa [F, comp_assoc] using hb

section CyclotomicExtension

variable {p k : ℕ} [Fact p.Prime]
variable {L : Type u} [Field L] [Algebra ℚ_[p] L]

local instance padicCyclotomicTotallyRamifiedAlgebraPadicInt : Algebra ℤ_[p] L :=
  ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance padicCyclotomicTotallyRamifiedScalarTowerPadicInt :
    IsScalarTower ℤ_[p] ℚ_[p] L :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- A field generated over `ℚ_[p]` by the displayed primitive root is the
corresponding cyclotomic extension.  The generation hypothesis only spells
out the notation `ℚ_[p](ζ)`; none of the totally ramified cyclotomic theorem's conclusions is
assumed. -/
theorem padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    IsCyclotomicExtension {p ^ (k + 1)} ℚ_[p] L := by
  let A := Algebra.adjoin ℚ_[p] ({ζ} : Set L)
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let hA : IsCyclotomicExtension {p ^ (k + 1)} ℚ_[p] A :=
    hζ.adjoin_isCyclotomicExtension ℚ_[p]
  let e : A ≃ₐ[ℚ_[p]] L :=
    (Subalgebra.equivOfEq A ⊤ hgen).trans Subalgebra.topEquiv
  exact IsCyclotomicExtension.equiv {p ^ (k + 1)} ℚ_[p] A e

/-- the totally ramified cyclotomic theorem(i), degree in Euler-totient form. -/
theorem padicCyclotomicTotallyRamified_finrank_eq_totient
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    Module.finrank ℚ_[p] L = Nat.totient (p ^ (k + 1)) := by
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let : IsCyclotomicExtension {p ^ (k + 1)} ℚ_[p] L :=
    padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  exact IsCyclotomicExtension.finrank L
    (padicCyclotomicPolynomial_irreducible_prime_pow_succ p k)

/-- The explicit degree of the totally ramified cyclotomic extension
`(p - 1) * p ^ k`. -/
theorem padicCyclotomic_finrank_eq_prime_sub_one_mul_pow
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    Module.finrank ℚ_[p] L = (p - 1) * p ^ k := by
  rw [padicCyclotomicTotallyRamified_finrank_eq_totient ζ hζ hgen,
    Nat.totient_prime_pow (Fact.out : Nat.Prime p) (Nat.succ_pos k)]
  simp [Nat.mul_comm]

/-- the totally ramified cyclotomic theorem(ii): the full Galois group is the unit group modulo
`p ^ (k + 1)`. -/
noncomputable def padicCyclotomicTotallyRamified_galoisGroupEquivUnits
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    (L ≃ₐ[ℚ_[p]] L) ≃* (ZMod (p ^ (k + 1)))ˣ := by
  letI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  letI : IsCyclotomicExtension {p ^ (k + 1)} ℚ_[p] L :=
    padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  exact IsCyclotomicExtension.autEquivPow L
    (padicCyclotomicPolynomial_irreducible_prime_pow_succ p k)

/-- the totally ramified cyclotomic theorem(iv), including the exceptional order-two case:
the field norm of `1 - ζ` is exactly the rational prime `p`. -/
theorem padicCyclotomic_norm_one_sub_primitiveRoot_eq_prime
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    Algebra.norm ℚ_[p] (1 - ζ) = (p : ℚ_[p]) := by
  let n := p ^ (k + 1)
  let : NeZero n := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let : IsCyclotomicExtension {n} ℚ_[p] L := by
    simpa [n] using padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  let : FiniteDimensional ℚ_[p] L :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ_[p] L
  have hirr : Irreducible (cyclotomic n ℚ_[p]) := by
    simpa [n] using padicCyclotomicPolynomial_irreducible_prime_pow_succ p k
  by_cases hn : n = 2
  · have hp_dvd_two : p ∣ 2 := by
      rw [← hn]
      exact dvd_pow_self p (Nat.succ_ne_zero k)
    have hp2 : p = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp hp_dvd_two).resolve_left
        (Fact.out : Nat.Prime p).ne_one
    have hζ2 : IsPrimitiveRoot ζ 2 := by simpa [n, hn] using hζ
    have hfinrank : Module.finrank ℚ_[p] L = 1 := by
      calc
        Module.finrank ℚ_[p] L = Nat.totient (p ^ (k + 1)) :=
          padicCyclotomicTotallyRamified_finrank_eq_totient ζ hζ hgen
        _ = Nat.totient n := by rfl
        _ = 1 := by rw [hn]; norm_num
    rw [hζ2.eq_neg_one_of_two_right]
    rw [show (1 - (-1 : L)) = algebraMap ℚ_[p] L (2 : ℚ_[p]) by
        calc
          1 - (-1 : L) = (2 : L) := by norm_num
          _ = algebraMap ℚ_[p] L (2 : ℚ_[p]) := by
            simpa using (map_natCast (algebraMap ℚ_[p] L) 2).symm,
      Algebra.norm_algebraMap, hfinrank, pow_one]
    exact_mod_cast hp2.symm
  · have hprimePow : IsPrimePow n := by
      simpa [n] using
        (show IsPrimePow (p ^ (k + 1)) from
          (show IsPrimePow p from (Fact.out : Nat.Prime p).isPrimePow).pow
            (Nat.succ_ne_zero k))
    have hsub : Algebra.norm ℚ_[p] (ζ - 1) = (p : ℚ_[p]) := by
      rw [hζ.sub_one_norm_isPrimePow hprimePow hirr hn,
        show n.minFac = p by
          simpa [n] using
            (Fact.out : Nat.Prime p).pow_minFac (Nat.succ_ne_zero k)]
    have hn_ge_two : 2 ≤ n := by
      exact le_trans (Fact.out : Nat.Prime p).two_le
        (by simpa [n] using Nat.le_pow (a := p) (Nat.succ_pos k))
    have hn_gt_two : 2 < n := lt_of_le_of_ne hn_ge_two (Ne.symm hn)
    have heven : Even (Module.finrank ℚ_[p] L) := by
      rw [padicCyclotomicTotallyRamified_finrank_eq_totient ζ hζ hgen]
      change Even (Nat.totient n)
      exact Nat.totient_even hn_gt_two
    rw [show 1 - ζ = -(ζ - 1) by ring,
      show -(ζ - 1) = algebraMap ℚ_[p] L (-1) * (ζ - 1) by simp,
      map_mul, Algebra.norm_algebraMap, hsub, heven.neg_one_pow, one_mul]

/-- The primitive root is integral over the actual p-adic integer ring. -/
theorem padicCyclotomicTotallyRamified_primitiveRoot_isIntegral_padicInt
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    IsIntegral ℤ_[p] ζ := by
  refine ⟨X ^ (p ^ (k + 1)) - 1,
    monic_X_pow_sub_C 1 (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero), ?_⟩
  simp [hζ.pow_eq_one]

/-- The p-adic-integer minimal polynomial of `ζ - 1` is the Eisenstein
translate `Φ_{p^(k+1)}(X+1)`. -/
theorem padicCyclotomicTotallyRamified_minpoly_sub_one_padicInt
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ (k + 1)))
    (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set L) = ⊤) :
    minpoly ℤ_[p] (ζ - 1) =
      padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt p k := by
  let n := p ^ (k + 1)
  let : NeZero n := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let : IsCyclotomicExtension {n} ℚ_[p] L := by
    simpa [n] using padic_isCyclotomicExtension_of_primitiveRoot_adjoin_eq_top ζ hζ hgen
  have hirr : Irreducible (cyclotomic n ℚ_[p]) := by
    simpa [n] using padicCyclotomicPolynomial_irreducible_prime_pow_succ p k
  have hint : IsIntegral ℤ_[p] (ζ - 1) :=
    (padicCyclotomicTotallyRamified_primitiveRoot_isIntegral_padicInt ζ hζ).sub isIntegral_one
  apply Polynomial.map_injective (algebraMap ℤ_[p] ℚ_[p])
    (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hint,
    hζ.minpoly_sub_one_eq_cyclotomic_comp hirr]
  simp [padicCyclotomicTotallyRamifiedShiftedCyclotomicPadicInt, Polynomial.map_comp]

end CyclotomicExtension

end Valuations
end AlgebraicNumberTheory

end

end
