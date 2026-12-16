-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0160
public import DZ436.P0158
public import DZ436.P0161
public import DZ436.P0156
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0143
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusBaseEquiv
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: the completed Frobenius lift over the Laurent base

The prescribed completed lift is semilinear over the completed maximal
unramified field.  Arithmetic Frobenius on that field fixes the embedded
Laurent base `k((T))`; hence the lift is an actual `k((T))`-automorphism.
-/

noncomputable section

open scoped LaurentSeries PowerSeries

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicCompletedFrobeniusBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

noncomputable local instance equalCharacteristicCompletedFrobeniusLevelAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  RingHom.toAlgebra
    ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)).comp
      (algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)))

local instance equalCharacteristicCompletedFrobeniusScalarTower
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The completed theta-intertwining theorem completed lift fixes every element of the embedded Laurent
base `k((T))`. -/
@[simp]
theorem equalCharacteristicCompletedFrobeniusLiftEquiv_fixesLaurentBase
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (b : F.residueField⸨X⸩) :
    equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicCompletedLevelField F n) b) =
      algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedLevelField F n) b := by
  change equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicCompletedUnramifiedField F.residueField) b)) = _
  rw [equalCharacteristicCompletedFrobeniusLiftEquiv_algebraMap,
    (equalCharacteristicCompletedUnramifiedFrobenius F.residueField).commutes]
  rfl

/-- The prescribed the completed theta-intertwining theorem lift, regarded as an automorphism over the original
Laurent field `k((T))`. -/
noncomputable def equalCharacteristicCompletedFrobeniusAlgEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedLevelField F n ≃ₐ[F.residueField⸨X⸩]
      equalCharacteristicCompletedLevelField F n :=
  AlgEquiv.ofRingEquiv
    (equalCharacteristicCompletedFrobeniusLiftEquiv_fixesLaurentBase F u n)

/-- States the theorem `equalCharacteristicCompletedFrobeniusAlgEquiv_apply`. -/
@[simp]
theorem equalCharacteristicCompletedFrobeniusAlgEquiv_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : equalCharacteristicCompletedLevelField F n) :
    equalCharacteristicCompletedFrobeniusAlgEquiv F u n x =
      equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹ x :=
  rfl

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.DirectThetaFrobeniusFixed
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The completed theta-intertwining theorem: Frobenius fixes the direct theta value

For the direct change of parameter `T -> uT`, the completed
Frobenius lift is prescribed by `[u⁻¹]` on the standard primitive point.
This file proves that it fixes the genuine convergent value `theta(lambda)`.

The proof first transports convergent power-series evaluations through the
semilinear Frobenius lift.  The first theta identity then reduces fixedness to
`[u]([u⁻¹](lambda)) = lambda`, which is the genuine finite bracket action
on the completed division point.
-/

noncomputable section

open Filter
open scoped LaurentSeries NNReal NormedField PowerSeries
  PowerSeries.WithPiTopology Topology Valued WithZero


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

 instance equalCharacteristicDirectThetaFixedLevelCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    CharP (equalCharacteristicCompletedLevelField F n)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)).injective
    F.residueCharacteristic

noncomputable local instance equalCharacteristicDirectThetaFixedBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

noncomputable local instance
    equalCharacteristicDirectThetaFixedBaseValuationIsNontrivial
    (F : LocalField.{u, v} K) :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰).IsNontrivial :=
  equalCharacteristicCompletedBaseValuationIsNontrivial F.residueField

noncomputable local instance
    equalCharacteristicDirectThetaFixedBaseValuationRankOne
    (F : LocalField.{u, v} K) :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰).RankOne :=
  equalCharacteristicCompletedBaseValuationRankOne F.residueField

noncomputable local instance equalCharacteristicDirectThetaFixedBaseNormedField
    (F : LocalField.{u, v} K) :
    NontriviallyNormedField
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  equalCharacteristicCompletedBaseNormedField F.residueField

noncomputable local instance equalCharacteristicDirectThetaFixedLevelNormedField
    (F : LocalField.{u, v} K) (n : ℕ) :
    NontriviallyNormedField (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelNormedField F n

noncomputable local instance equalCharacteristicDirectThetaFixedLevelIsUltrametric
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUltrametricDist (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelIsUltrametric F n

noncomputable local instance equalCharacteristicDirectThetaFixedLevelCompleteSpace
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelCompleteSpace F n

noncomputable local instance equalCharacteristicDirectThetaFixedLevelValued
    (F : LocalField.{u, v} K) (n : ℕ) :
    Valued (equalCharacteristicCompletedLevelField F n) ℝ≥0 :=
  equalCharacteristicCompletedLevelValued F n

noncomputable local instance equalCharacteristicDirectThetaFixedIntegerLinearTopology
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsLinearTopology
      (Valued.integer (equalCharacteristicCompletedLevelField F n))
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerLinearTopology

noncomputable local instance equalCharacteristicDirectThetaFixedIntegerCompleteSpace
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerCompleteSpace

noncomputable local instance equalCharacteristicDirectThetaFixedIntegerUniformAddGroup
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUniformAddGroup
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerIsUniformAddGroup

 noncomputable local instance
    equalCharacteristicDirectThetaFixedCoefficientUniformSpace
    (F : LocalField.{u, v} K) :
    UniformSpace ((AlgebraicClosure F.residueField)⟦X⟧) := ⊥

private theorem equalCharacteristicDirectThetaFixedCoefficientHom_continuous
    (F : LocalField.{u, v} K) (n : ℕ) :
    Continuous (equalCharacteristicCompletedLevelCoefficientHom F n) :=
  continuous_of_discreteTopology

 noncomputable local instance
    equalCharacteristicDirectThetaFixedCoefficientAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra ((AlgebraicClosure F.residueField)⟦X⟧)
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  (equalCharacteristicCompletedLevelCoefficientHom F n).toAlgebra

/-- Restriction of the completed theta-intertwining theorem Frobenius lift to the spectral valuation ring. -/
 noncomputable def equalCharacteristicCompletedIntegerFrobeniusLift
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) →+*
      Valued.integer (equalCharacteristicCompletedLevelField F n) where
  toFun x := ⟨equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹ x, by
    change ‖equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
      (x : equalCharacteristicCompletedLevelField F n)‖₊ ≤ 1
    exact_mod_cast (show
      ‖equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (x : equalCharacteristicCompletedLevelField F n)‖ ≤ 1 by
      rw [equalCharacteristicCompletedFrobeniusLift_norm]
      exact_mod_cast x.property)⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

@[simp]
private theorem equalCharacteristicCompletedIntegerFrobeniusLift_coe
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : Valued.integer (equalCharacteristicCompletedLevelField F n)) :
    ((equalCharacteristicCompletedIntegerFrobeniusLift F u n x :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (x : equalCharacteristicCompletedLevelField F n) :=
  rfl

private theorem equalCharacteristicCompletedIntegerFrobeniusLift_continuous
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Continuous (equalCharacteristicCompletedIntegerFrobeniusLift F u n) := by
  exact
    ((equalCharacteristicCompletedFrobeniusLift_continuous F u n).comp
      continuous_subtype_val).subtype_mk _

private theorem
    equalCharacteristicCompletedIntegerFrobeniusLift_coefficientHom
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (f : (AlgebraicClosure F.residueField)⟦X⟧) :
    equalCharacteristicCompletedIntegerFrobeniusLift F u n
        (equalCharacteristicCompletedLevelCoefficientHom F n f) =
      equalCharacteristicCompletedLevelCoefficientHom F n
        (equalCharacteristicPowerSeriesFrobenius F.residueField f) := by
  apply Subtype.ext
  change equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (algebraMap
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        ((equalCharacteristicPowerSeriesToCompletedInteger F.residueField f :
          Valued.integer
            (equalCharacteristicCompletedUnramifiedField F.residueField)) :
          equalCharacteristicCompletedUnramifiedField F.residueField)) =
    algebraMap
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)
      ((equalCharacteristicPowerSeriesToCompletedInteger F.residueField
        (equalCharacteristicPowerSeriesFrobenius F.residueField f) :
        Valued.integer
          (equalCharacteristicCompletedUnramifiedField F.residueField)) :
        equalCharacteristicCompletedUnramifiedField F.residueField)
  rw [equalCharacteristicCompletedFrobeniusLiftEquiv_algebraMap]
  apply congrArg (algebraMap
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedLevelField F n))
  change
    equalCharacteristicCompletedUnramifiedFrobenius F.residueField
        (algebraMap ((AlgebraicClosure F.residueField)⟦X⟧)
          (equalCharacteristicCompletedUnramifiedField F.residueField) f) =
      algebraMap ((AlgebraicClosure F.residueField)⟦X⟧)
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicPowerSeriesFrobenius F.residueField f)
  exact
    equalCharacteristicCompletedUnramifiedFrobenius_algebraMap_powerSeries
      (k := F.residueField) f

private theorem equalCharacteristicCompletedIntegerFrobeniusLift_hasEval
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (hx : PowerSeries.HasEval x) :
    PowerSeries.HasEval
      (equalCharacteristicCompletedIntegerFrobeniusLift F u n x) := by
  change Tendsto
    (fun m : ℕ ↦
      (equalCharacteristicCompletedIntegerFrobeniusLift F u n x) ^ m)
    atTop (nhds 0)
  have h :=
    ((equalCharacteristicCompletedIntegerFrobeniusLift_continuous F u n).tendsto
      0).comp hx
  have hpow :
      (fun m : ℕ ↦
        (equalCharacteristicCompletedIntegerFrobeniusLift F u n x) ^ m) =
        (equalCharacteristicCompletedIntegerFrobeniusLift F u n) ∘
          (fun m : ℕ ↦ x ^ m) := by
    funext m
    exact (map_pow (equalCharacteristicCompletedIntegerFrobeniusLift F u n)
      x m).symm
  rw [hpow]
  simpa only [map_zero] using h

/-- Convergent evaluation is semilinear for the completed theta-intertwining theorem Frobenius lift. -/
private theorem equalCharacteristicCompletedIntegerFrobeniusLift_evaluation
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (hx : PowerSeries.HasEval x)
    (f : ((AlgebraicClosure F.residueField)⟦X⟧)⟦X⟧) :
    equalCharacteristicCompletedIntegerFrobeniusLift F u n
        (equalCharacteristicCompletedLevelEvaluation F n x hx f) =
      equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicCompletedIntegerFrobeniusLift F u n x)
        (equalCharacteristicCompletedIntegerFrobeniusLift_hasEval F u n x hx)
        (PowerSeries.map
          (equalCharacteristicPowerSeriesFrobenius F.residueField) f) := by
  have hsource : HasSum
      (fun m : ℕ ↦
        equalCharacteristicCompletedLevelCoefficientHom F n
            (PowerSeries.coeff m f) * x ^ m)
      (equalCharacteristicCompletedLevelEvaluation F n x hx f) := by
    rw [equalCharacteristicCompletedLevelEvaluation,
      PowerSeries.coe_eval₂Hom]
    exact PowerSeries.hasSum_eval₂
      (equalCharacteristicDirectThetaFixedCoefficientHom_continuous F n)
      hx f
  have hmapped := hsource.map
    (equalCharacteristicCompletedIntegerFrobeniusLift F u n)
    (equalCharacteristicCompletedIntegerFrobeniusLift_continuous F u n)
  have hmapped' : HasSum
      (fun m : ℕ ↦
        equalCharacteristicCompletedLevelCoefficientHom F n
            (PowerSeries.coeff m
              (PowerSeries.map
                (equalCharacteristicPowerSeriesFrobenius F.residueField) f)) *
          (equalCharacteristicCompletedIntegerFrobeniusLift F u n x) ^ m)
      (equalCharacteristicCompletedIntegerFrobeniusLift F u n
        (equalCharacteristicCompletedLevelEvaluation F n x hx f)) := by
    convert hmapped using 1
    funext m
    simp only [Function.comp_apply, map_mul, map_pow,
      PowerSeries.coeff_map,
      equalCharacteristicCompletedIntegerFrobeniusLift_coefficientHom]
  apply HasSum.unique hmapped'
  rw [equalCharacteristicCompletedLevelEvaluation,
    PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂
    (equalCharacteristicDirectThetaFixedCoefficientHom_continuous F n)
    (equalCharacteristicCompletedIntegerFrobeniusLift_hasEval F u n x hx)
    (PowerSeries.map
      (equalCharacteristicPowerSeriesFrobenius F.residueField) f)

private theorem equalCharacteristicCompletedFrobeniusLift_residueHom
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) (c : F.residueField) :
    equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (equalCharacteristicCompletedLevelResidueHom F n c) =
      equalCharacteristicCompletedLevelResidueHom F n c := by
  rw [equalCharacteristicCompletedLevelResidueHom, RingHom.comp_apply,
    equalCharacteristicCompletedLevelBaseHom, RingHom.comp_apply]
  change equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
      (algebraMap
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          (algebraMap F.residueField F.residueField⸨X⸩ c))) = _
  rw [equalCharacteristicCompletedFrobeniusLiftEquiv_algebraMap]
  congr 1
  exact (equalCharacteristicCompletedUnramifiedFrobenius
    F.residueField).commutes _

private theorem equalCharacteristicCompletedFrobeniusLift_uniformizer
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (equalCharacteristicCompletedLevelUniformizer F n) =
      equalCharacteristicCompletedLevelUniformizer F n := by
  change equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
      (algebraMap
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        (equalCharacteristicCompletedBaseUniformizer F)) = _
  rw [equalCharacteristicCompletedFrobeniusLiftEquiv_algebraMap]
  congr 1
  exact equalCharacteristicCompletedUnramifiedFrobenius_uniformizer
    (k := F.residueField)

private theorem equalCharacteristicCompletedFrobeniusLift_piEnd
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : equalCharacteristicCompletedLevelField F n) :
    equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (equalCharacteristicLubinTateAmbientPiEnd F
          (equalCharacteristicCompletedLevelUniformizer F n) x) =
      equalCharacteristicLubinTateAmbientPiEnd F
        (equalCharacteristicCompletedLevelUniformizer F n)
        (equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹ x) := by
  simp only [equalCharacteristicLubinTateAmbientPiEnd_apply,
    map_add, map_pow, map_mul,
    equalCharacteristicCompletedFrobeniusLift_uniformizer]

private theorem equalCharacteristicCompletedFrobeniusLift_piIterate
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n i : ℕ)
    (x : equalCharacteristicCompletedLevelField F n) :
    equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (equalCharacteristicLubinTateAmbientPiIterate F
          (equalCharacteristicCompletedLevelUniformizer F n) i x) =
      equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicCompletedLevelUniformizer F n) i
        (equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹ x) := by
  induction i generalizing x with
  | zero =>
      rw [equalCharacteristicLubinTateAmbientPiIterate_zero,
        equalCharacteristicLubinTateAmbientPiIterate_zero]
  | succ i ih =>
      rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
        equalCharacteristicLubinTateAmbientPiIterate_succ, ih,
        equalCharacteristicCompletedFrobeniusLift_piEnd]

private theorem equalCharacteristicCompletedFrobeniusLift_ambientBracket
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n m : ℕ)
    (a : F.residueField⟦X⟧)
    (x : equalCharacteristicCompletedLevelField F n) :
    equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicCompletedLevelResidueHom F n)
          (equalCharacteristicCompletedLevelUniformizer F n) m a x) =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicCompletedLevelResidueHom F n)
        (equalCharacteristicCompletedLevelUniformizer F n) m a
        (equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹ x) := by
  rw [equalCharacteristicLubinTateAmbientBracket_apply, map_sum,
    equalCharacteristicLubinTateAmbientBracket_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,
    equalCharacteristicCompletedFrobeniusLift_residueHom,
    equalCharacteristicCompletedFrobeniusLift_piIterate]

/-- The finite bracket `[u]` sends the prescribed Frobenius image
`[u⁻¹](lambda)` back to `lambda`. -/
private theorem
    equalCharacteristicCompletedFrobeniusLift_directBracketAtPrimitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicCompletedLevelResidueHom F n)
      (equalCharacteristicCompletedLevelUniformizer F n) (n + 1)
      (u : F.residueField⟦X⟧)
      (equalCharacteristicCompletedPrimitiveRoot F n)) =
      equalCharacteristicCompletedPrimitiveRoot F n := by
  rw [equalCharacteristicCompletedFrobeniusLift_ambientBracket]
  rw [show equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
      (equalCharacteristicCompletedPrimitiveRoot F n) =
        equalCharacteristicCompletedUnitRoot F n u⁻¹ by
    exact equalCharacteristicCompletedFrobeniusLiftEquiv_primitiveRoot F n u⁻¹]
  rw [equalCharacteristicCompletedUnitRoot]
  rw [← equalCharacteristicLubinTateAmbientBracket_mul_apply_of_torsion
    F (equalCharacteristicCompletedLevelResidueHom F n)
      (equalCharacteristicCompletedLevelUniformizer F n) (n + 1)
      (u : F.residueField⟦X⟧) ((u⁻¹ : F.residueField⟦X⟧ˣ) :
        F.residueField⟦X⟧)
      (equalCharacteristicCompletedPrimitiveRoot F n)
      (equalCharacteristicCompletedPrimitiveRoot_torsion F n)]
  have hu : (u : F.residueField⟦X⟧) *
      ((u⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) = 1 := by
    simp
  rw [hu]
  exact equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion
    F (equalCharacteristicCompletedLevelResidueHom F n)
      (equalCharacteristicCompletedLevelUniformizer F n) (n + 1)
      (equalCharacteristicCompletedPrimitiveRoot F n)
      (equalCharacteristicCompletedPrimitiveRoot_torsion F n)

private theorem equalCharacteristicDirectThetaFixedEvaluation_hasEval_of_hasSubst
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (hx : PowerSeries.HasEval x)
    (a : ((AlgebraicClosure F.residueField)⟦X⟧)⟦X⟧)
    (ha : PowerSeries.HasSubst a) :
    PowerSeries.HasEval
      (equalCharacteristicCompletedLevelEvaluation F n x hx a) := by
  exact ha.hasEval.map
    (φ := equalCharacteristicCompletedLevelEvaluation F n x hx)
    (by
      rw [equalCharacteristicCompletedLevelEvaluation,
        PowerSeries.coe_eval₂Hom]
      exact PowerSeries.continuous_eval₂
        (equalCharacteristicDirectThetaFixedCoefficientHom_continuous F n) hx)

private theorem equalCharacteristicDirectThetaFixedEvaluation_subst
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (hx : PowerSeries.HasEval x)
    (a f : ((AlgebraicClosure F.residueField)⟦X⟧)⟦X⟧)
    (ha : PowerSeries.HasSubst a)
    (haEval : PowerSeries.HasEval
      (equalCharacteristicCompletedLevelEvaluation F n x hx a)) :
    equalCharacteristicCompletedLevelEvaluation F n x hx
        (PowerSeries.subst a f) =
      equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicCompletedLevelEvaluation F n x hx a) haEval f := by
  let R := (AlgebraicClosure F.residueField)⟦X⟧
  let S := Valued.integer (equalCharacteristicCompletedLevelField F n)
  simp only [equalCharacteristicCompletedLevelEvaluation,
    PowerSeries.coe_eval₂Hom]
  change PowerSeries.eval₂ (algebraMap R S) x (PowerSeries.subst a f) =
    PowerSeries.eval₂ (algebraMap R S)
      (PowerSeries.eval₂ (algebraMap R S) x a) f
  simpa only [PowerSeries.eval₂, PowerSeries.subst, Function.const_apply]
    using
      (MvPowerSeries.eval₂_subst
        (R := R) (S := R) (T := S)
        (a := fun _ : Unit ↦ a) ha.const
        (PowerSeries.hasEval hx) f)

private theorem equalCharacteristicDirectThetaFixedEvaluation_eq_of_point_eq
    (F : LocalField.{u, v} K) (n : ℕ)
    (x y : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) :
    equalCharacteristicCompletedLevelEvaluation F n x hx =
      equalCharacteristicCompletedLevelEvaluation F n y hy := by
  subst y
  rfl

private theorem
    equalCharacteristicDirectBracketEvaluationAtPrimitiveRoot_eq_sourceIterate
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧) :
    equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicCompletedPrimitiveRootInteger F n)
        (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n)
        (equalCharacteristicCompletedDirectBracket a) =
      equalCharacteristicCompletedDirectBracketAtSourceIterate F n 0 a := by
  have hpoint : equalCharacteristicDirectThetaSourceIterateInteger F n 0 =
      equalCharacteristicCompletedPrimitiveRootInteger F n := by
    apply Subtype.ext
    change
      equalCharacteristicLubinTateAmbientPiIterate F
          (equalCharacteristicCompletedLevelUniformizer F n) 0
          (equalCharacteristicCompletedPrimitiveRoot F n) =
        equalCharacteristicCompletedPrimitiveRoot F n
    exact equalCharacteristicLubinTateAmbientPiIterate_zero F
      (equalCharacteristicCompletedLevelUniformizer F n)
      (equalCharacteristicCompletedPrimitiveRoot F n)
  rw [equalCharacteristicCompletedDirectBracketAtSourceIterate]
  simp only [equalCharacteristicCompletedLevelEvaluation,
    PowerSeries.coe_eval₂Hom]
  rw [hpoint]

/-- Analytically evaluating `[u]` at the prescribed image
`[u⁻¹](lambda)` returns the original completed primitive point. -/
private theorem
    equalCharacteristicDirectBracketAtCompletedFrobeniusPrimitiveRoot_eq
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicCompletedIntegerFrobeniusLift F u n
          (equalCharacteristicCompletedPrimitiveRootInteger F n))
        (equalCharacteristicCompletedIntegerFrobeniusLift_hasEval F u n
          (equalCharacteristicCompletedPrimitiveRootInteger F n)
          (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n))
        (equalCharacteristicCompletedDirectBracket
          (u : F.residueField⟦X⟧)) =
      equalCharacteristicCompletedPrimitiveRootInteger F n := by
  have hsemi := equalCharacteristicCompletedIntegerFrobeniusLift_evaluation
    F u n (equalCharacteristicCompletedPrimitiveRootInteger F n)
      (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n)
      (equalCharacteristicCompletedDirectBracket (u : F.residueField⟦X⟧))
  have hfixed : PowerSeries.map
      (equalCharacteristicPowerSeriesFrobenius F.residueField)
        (equalCharacteristicCompletedDirectBracket
          (u : F.residueField⟦X⟧)) =
      equalCharacteristicCompletedDirectBracket
        (u : F.residueField⟦X⟧) :=
    equalCharacteristicCompletedDirectBracket_frobenius
      (u : F.residueField⟦X⟧)
  rw [hfixed] at hsemi
  rw [← hsemi]
  apply Subtype.ext
  rw [equalCharacteristicCompletedIntegerFrobeniusLift_coe,
    equalCharacteristicDirectBracketEvaluationAtPrimitiveRoot_eq_sourceIterate,
    equalCharacteristicCompletedDirectBracketAtPrimitiveRoot_eq_ambient]
  exact
    equalCharacteristicCompletedFrobeniusLift_directBracketAtPrimitiveRoot
      F u n

private theorem
    equalCharacteristicCompletedIntegerFrobeniusLift_directThetaFixed
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedIntegerFrobeniusLift F u n
        (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n) =
      equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n := by
  let x := equalCharacteristicCompletedPrimitiveRootInteger F n
  let hx := equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n
  let δx := equalCharacteristicCompletedIntegerFrobeniusLift F u n x
  let hδx := equalCharacteristicCompletedIntegerFrobeniusLift_hasEval
    F u n x hx
  let H := equalCharacteristicCompletedDirectBracket
    (u : F.residueField⟦X⟧)
  let Θ := equalCharacteristicDirectThetaSeries u
  have hsemi := equalCharacteristicCompletedIntegerFrobeniusLift_evaluation
    F u n x hx Θ
  have hfirst : PowerSeries.map
      (equalCharacteristicPowerSeriesFrobenius F.residueField) Θ =
      PowerSeries.subst H Θ := by
    simpa only [H, Θ, equalCharacteristicDirectThetaSeriesFrobenius] using
      (equalCharacteristicDirectThetaSeriesFrobenius_eq_subst_directBracket u)
  have hH : PowerSeries.HasSubst H :=
    equalCharacteristicCompletedDirectBracket_hasSubst
      (u : F.residueField⟦X⟧)
  have hHEval : PowerSeries.HasEval
      (equalCharacteristicCompletedLevelEvaluation F n δx hδx H) :=
    equalCharacteristicDirectThetaFixedEvaluation_hasEval_of_hasSubst
      F n δx hδx H hH
  have hsubst := equalCharacteristicDirectThetaFixedEvaluation_subst
    F n δx hδx H Θ hH hHEval
  have hpoint :
      equalCharacteristicCompletedLevelEvaluation F n δx hδx H = x := by
    simpa only [x, hx, δx, hδx, H] using
      (equalCharacteristicDirectBracketAtCompletedFrobeniusPrimitiveRoot_eq
        F u n)
  have hevaluation :
      equalCharacteristicCompletedLevelEvaluation F n
          (equalCharacteristicCompletedLevelEvaluation F n δx hδx H)
          hHEval Θ =
        equalCharacteristicCompletedLevelEvaluation F n x hx Θ :=
    DFunLike.congr_fun
      (equalCharacteristicDirectThetaFixedEvaluation_eq_of_point_eq F n
        (equalCharacteristicCompletedLevelEvaluation F n δx hδx H)
        x hHEval hx hpoint) Θ
  change equalCharacteristicCompletedIntegerFrobeniusLift F u n
      (equalCharacteristicCompletedLevelEvaluation F n x hx Θ) =
    equalCharacteristicCompletedLevelEvaluation F n x hx Θ
  calc
    _ = equalCharacteristicCompletedLevelEvaluation F n δx hδx
        (PowerSeries.map
          (equalCharacteristicPowerSeriesFrobenius F.residueField) Θ) := hsemi
    _ = equalCharacteristicCompletedLevelEvaluation F n δx hδx
        (PowerSeries.subst H Θ) := by rw [hfirst]
    _ = equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicCompletedLevelEvaluation F n δx hδx H)
        hHEval Θ := hsubst
    _ = equalCharacteristicCompletedLevelEvaluation F n x hx Θ := hevaluation

/-- The completed theta-intertwining theorem in the direct orientation: the completed Frobenius lift
whose action on `lambda` is `[u⁻¹](lambda)` fixes the genuine analytic
theta value `theta(lambda)`. -/
theorem equalCharacteristicCompletedFrobeniusLift_directThetaFixed
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹
        (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n :
          equalCharacteristicCompletedLevelField F n) =
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n :
        equalCharacteristicCompletedLevelField F n) := by
  exact congrArg Subtype.val
    (equalCharacteristicCompletedIntegerFrobeniusLift_directThetaFixed F u n)

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.DirectTargetLevelEmbedding
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: the direct target level inside the completed source level

The analytic value `theta(lambda)` is primitive torsion for the target
parameter `uT`.  We identify `uT` with the changed Laurent uniformizer,
deduce the actual primitive-polynomial equation, and obtain the canonical
embedding of the finite target Lubin--Tate level into the completed field.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicDirectTargetBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

noncomputable local instance equalCharacteristicDirectTargetLevelAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  RingHom.toAlgebra
    ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)).comp
      (algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)))

local instance equalCharacteristicDirectTargetScalarTower
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

 instance equalCharacteristicDirectTargetLevelCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    CharP (equalCharacteristicCompletedLevelField F n)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)).injective
    F.residueCharacteristic

/-- The direct analytic target parameter is exactly the image of the
changed Laurent uniformizer `uT`. -/
theorem equalCharacteristicCompletedLevelBaseHom_changedUniformizer
    (F : LocalField.{u, v} K)
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedLevelBaseHom F n
        (equalCharacteristicChangedLaurentUniformizer F a) =
      equalCharacteristicDirectThetaTargetUniformizer F a n := by
  change algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)
      (algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
          ((a : F.residueField⟦X⟧) * PowerSeries.X))) =
    algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)
      (algebraMap (AlgebraicClosure F.residueField)⟦X⟧
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (PowerSeries.map
            (algebraMap F.residueField (AlgebraicClosure F.residueField))
            (a : F.residueField⟦X⟧) * PowerSeries.X))
  apply congrArg (algebraMap
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedLevelField F n))
  have h := DFunLike.congr_fun
    (equalCharacteristicPowerSeriesLaurent_baseChange_commutes F)
    ((a : F.residueField⟦X⟧) * PowerSeries.X)
  simpa [RingHom.comp_apply, map_mul] using h.symm

/-- The genuine analytic value `theta(lambda)` is a root of the target
primitive polynomial over `k((T))`. -/
theorem equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isRoot_target
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ((equalCharacteristicChangedPrimitivePolynomial F a n).map
      (equalCharacteristicCompletedLevelBaseHom F n)).IsRoot
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n) := by
  apply equalCharacteristicChangedPrimitivePolynomial_isRoot_of_primitive
    F a
  · simpa [equalCharacteristicCompletedLevelBaseHom_changedUniformizer]
      using equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_torsion F a n
  · simpa [equalCharacteristicCompletedLevelBaseHom_changedUniformizer]
      using
        equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_not_torsion_pred
          F a n

/-- The finite target `uT` level embedded into the standard completed level,
sending its chosen generator to the analytic value `theta(lambda)`. -/
noncomputable def equalCharacteristicDirectTargetLevelFieldToCompleted
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedLevelField F a n
      →ₐ[F.residueField⸨X⸩]
        equalCharacteristicCompletedLevelField F n := by
  have hrootAeval : Polynomial.aeval
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n)
      (minpoly F.residueField⸨X⸩
        (chosenEqualCharacteristicChangedPrimitiveRoot F a n)) = 0 := by
    rw [← equalCharacteristicChangedPrimitivePolynomial_eq_minpoly]
    rw [Polynomial.aeval_def,
      IsScalarTower.algebraMap_eq F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)]
    simpa [Polynomial.IsRoot, Polynomial.eval_map,
      equalCharacteristicCompletedLevelBaseHom] using
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isRoot_target
        F a n)
  let baseHom :
      F.residueField⸨X⸩ →ₐ[F.residueField⸨X⸩]
        equalCharacteristicCompletedLevelField F n :=
    Algebra.ofId F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n)
  have hroot :
      Polynomial.eval₂ baseHom
          (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
            equalCharacteristicCompletedLevelField F n)
          (minpoly F.residueField⸨X⸩
            (chosenEqualCharacteristicChangedPrimitiveRoot F a n)) = 0 := by
    simpa [baseHom, Polynomial.aeval_def] using hrootAeval
  let lift :
      AdjoinRoot (minpoly F.residueField⸨X⸩
        (chosenEqualCharacteristicChangedPrimitiveRoot F a n))
        →ₐ[F.residueField⸨X⸩]
          equalCharacteristicCompletedLevelField F n :=
    AdjoinRoot.liftAlgHom _ baseHom
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n) hroot
  exact lift.comp
    (IntermediateField.adjoinRootEquivAdjoin F.residueField⸨X⸩
      (chosenEqualCharacteristicChangedPrimitiveRoot_isIntegral F a n)).symm.toAlgHom

/-- The target-level embedding has the prescribed value on its chosen
primitive generator. -/
@[simp]
theorem equalCharacteristicDirectTargetLevelFieldToCompleted_generator
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicDirectTargetLevelFieldToCompleted F a n
        (equalCharacteristicChangedLevelGenerator F a n) =
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n) := by
  simp only [equalCharacteristicDirectTargetLevelFieldToCompleted,
    equalCharacteristicChangedLevelGenerator]
  rw [AlgHom.comp_apply]
  have hgen :
      (IntermediateField.adjoinRootEquivAdjoin F.residueField⸨X⸩
          (chosenEqualCharacteristicChangedPrimitiveRoot_isIntegral F a n)).symm.toAlgHom
          (IntermediateField.AdjoinSimple.gen F.residueField⸨X⸩
            (chosenEqualCharacteristicChangedPrimitiveRoot F a n)) =
        AdjoinRoot.root
          (minpoly F.residueField⸨X⸩
            (chosenEqualCharacteristicChangedPrimitiveRoot F a n)) :=
    IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen
      F.residueField⸨X⸩
      (chosenEqualCharacteristicChangedPrimitiveRoot_isIntegral F a n)
  rw [hgen, AdjoinRoot.liftAlgHom_root]

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusFixedField
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: the fixed field of the prescribed completed lift

Let `delta` be the completed lift whose action on the standard primitive
point is `[u⁻¹]`.  This file defines the Frobenius fixed field `Sigma`, places
the fixed analytic value `theta(lambda)` in it, and factors the finite
target `uT` Lubin--Tate level through `Sigma`.
-/

noncomputable section

open scoped LaurentSeries PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicCompletedFrobeniusFixedBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

noncomputable local instance equalCharacteristicCompletedFrobeniusFixedLevelAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  RingHom.toAlgebra
    ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)).comp
      (algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedUnramifiedField F.residueField)))

local instance equalCharacteristicCompletedFrobeniusFixedScalarTower
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The cyclic subgroup generated by the completed theta-intertwining theorem completed Frobenius lift. -/
noncomputable def equalCharacteristicCompletedFrobeniusSubgroup
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Subgroup
      (equalCharacteristicCompletedLevelField F n ≃ₐ[F.residueField⸨X⸩]
        equalCharacteristicCompletedLevelField F n) :=
  Subgroup.zpowers
    (equalCharacteristicCompletedFrobeniusAlgEquiv F a n)

/-- The field `Sigma` fixed by the prescribed lift in the completed theta-intertwining theorem. -/
noncomputable def equalCharacteristicCompletedFrobeniusFixedField
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IntermediateField F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  IntermediateField.fixedField
    (equalCharacteristicCompletedFrobeniusSubgroup F a n)

/-- Fixedness under the generator puts `theta(lambda)` in the fixed field
of every integral power of the generator. -/
theorem equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_mem_fixedField
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
        equalCharacteristicCompletedLevelField F n) ∈
      equalCharacteristicCompletedFrobeniusFixedField F a n := by
  rw [equalCharacteristicCompletedFrobeniusFixedField,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  have hfixed :
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
          equalCharacteristicCompletedLevelField F n) ∈
        MulAction.fixedBy
          (equalCharacteristicCompletedLevelField F n)
          (equalCharacteristicCompletedFrobeniusAlgEquiv F a n) := by
    rw [MulAction.mem_fixedBy]
    change equalCharacteristicCompletedFrobeniusAlgEquiv F a n
        (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
          equalCharacteristicCompletedLevelField F n) = _
    rw [equalCharacteristicCompletedFrobeniusAlgEquiv_apply]
    exact
      equalCharacteristicCompletedFrobeniusLift_directThetaFixed F a n
  exact MulAction.mem_fixedBy_zpow hfixed j

private theorem algHom_adjoin_singleton_mem_intermediateField
    {k Omega L : Type*} [Field k] [Field Omega] [Field L]
    [Algebra k Omega] [Algebra k L]
    (r : Omega)
    (ι : (IntermediateField.adjoin k ({r} : Set Omega)) →ₐ[k] L)
    (S : IntermediateField k L)
    (hr : ι
        (⟨r, IntermediateField.subset_adjoin k ({r} : Set Omega)
          (Set.mem_singleton r)⟩ :
          IntermediateField.adjoin k ({r} : Set Omega)) ∈ S)
    (x : IntermediateField.adjoin k ({r} : Set Omega)) :
    ι x ∈ S := by
  let M := IntermediateField.adjoin k ({r} : Set Omega)
  have hall : ∀ y : Omega, ∀ hy : y ∈ M, ι ⟨y, hy⟩ ∈ S := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
        rw [Set.mem_singleton_iff] at hy
        subst y
        exact hr
    | algebraMap c =>
        have hmem : ι (algebraMap k M c) ∈ S := by
          rw [ι.commutes]
          exact S.algebraMap_mem c
        exact hmem
    | add y z hy hz ihy ihz =>
        have hmem : ι ((⟨y, hy⟩ : M) + ⟨z, hz⟩) ∈ S := by
          change ι.toRingHom ((⟨y, hy⟩ : M) + ⟨z, hz⟩) ∈ S
          rw [ι.toRingHom.map_add (⟨y, hy⟩ : M) (⟨z, hz⟩ : M)]
          exact S.add_mem ihy ihz
        exact hmem
    | inv y hy ihy =>
        have hmem : ι ((⟨y, hy⟩ : M)⁻¹) ∈ S := by
          change ι.toRingHom ((⟨y, hy⟩ : M)⁻¹) ∈ S
          rw [map_inv₀ ι.toRingHom (⟨y, hy⟩ : M)]
          exact S.inv_mem ihy
        exact hmem
    | mul y z hy hz ihy ihz =>
        have hmem : ι ((⟨y, hy⟩ : M) * ⟨z, hz⟩) ∈ S := by
          change ι.toRingHom ((⟨y, hy⟩ : M) * ⟨z, hz⟩) ∈ S
          rw [ι.toRingHom.map_mul (⟨y, hy⟩ : M) (⟨z, hz⟩ : M)]
          exact S.mul_mem ihy ihz
        exact hmem
  exact hall x.1 x.2

/-- Every element of the embedded finite target level is fixed by the
prescribed completed lift. -/
theorem equalCharacteristicDirectTargetLevelFieldToCompleted_mem_fixedField
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : equalCharacteristicChangedLevelField F a n) :
    equalCharacteristicDirectTargetLevelFieldToCompleted F a n x ∈
      equalCharacteristicCompletedFrobeniusFixedField F a n := by
  let M := equalCharacteristicChangedLevelField F a n
  let S := equalCharacteristicCompletedFrobeniusFixedField F a n
  let ι := equalCharacteristicDirectTargetLevelFieldToCompleted F a n
  have hrootmem : chosenEqualCharacteristicChangedPrimitiveRoot F a n ∈ M := by
    exact IntermediateField.subset_adjoin F.residueField⸨X⸩
      {chosenEqualCharacteristicChangedPrimitiveRoot F a n} (Set.mem_singleton _)
  have hgen :
      (⟨chosenEqualCharacteristicChangedPrimitiveRoot F a n, hrootmem⟩ : M) =
        equalCharacteristicChangedLevelGenerator F a n := by
    apply Subtype.ext
    rfl
  have hroot : ι
      (⟨chosenEqualCharacteristicChangedPrimitiveRoot F a n, hrootmem⟩ : M) ∈ S := by
    rw [hgen, equalCharacteristicDirectTargetLevelFieldToCompleted_generator]
    exact equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_mem_fixedField
      F a n
  exact algHom_adjoin_singleton_mem_intermediateField
    (chosenEqualCharacteristicChangedPrimitiveRoot F a n) ι S hroot x

/-- The target Lubin--Tate level as an algebra inside the canonical fixed
field `Sigma`. -/
noncomputable def equalCharacteristicDirectTargetLevelFieldToFixedField
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedLevelField F a n
      →ₐ[F.residueField⸨X⸩]
        equalCharacteristicCompletedFrobeniusFixedField F a n :=
  (equalCharacteristicDirectTargetLevelFieldToCompleted F a n).codRestrict
    (equalCharacteristicCompletedFrobeniusFixedField F a n).toSubalgebra
    (equalCharacteristicDirectTargetLevelFieldToCompleted_mem_fixedField
      F a n)

/-- States the theorem `equalCharacteristicDirectTargetLevelFieldToFixedField_generator`. -/
@[simp]
theorem equalCharacteristicDirectTargetLevelFieldToFixedField_generator
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicDirectTargetLevelFieldToFixedField F a n
        (equalCharacteristicChangedLevelGenerator F a n) =
      ⟨(equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F a n :
          equalCharacteristicCompletedLevelField F n),
        equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_mem_fixedField
          F a n⟩ := by
  apply Subtype.ext
  exact equalCharacteristicDirectTargetLevelFieldToCompleted_generator F a n

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusFixedFieldAlgebra
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: the canonical base algebra on the fixed field

This light leaf names the base algebra already determined by the completed
Frobenius action.  Naming it prevents repeated fallback searches through
generic scalar-action instances in later norm calculations.
-/

noncomputable section


open scoped LaurentSeries PowerSeries

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type} [Field K]

noncomputable local instance equalCharacteristicFixedFieldAlgebraBaseAlgebra
    (F : LocalField K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  equalCharacteristicCompletedFrobeniusFixedBaseAlgebra F

noncomputable local instance equalCharacteristicFixedFieldAlgebraLevelAlgebra
    (F : LocalField K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedFrobeniusFixedLevelAlgebra F n

local instance equalCharacteristicFixedFieldAlgebraScalarTower
    (F : LocalField K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The completed Frobenius fixed field, viewed only as a subring of the
completed level.  This lightweight projection lets ring-homomorphism
consumers avoid reconstructing the ambient Laurent-base algebra. -/
noncomputable def equalCharacteristicCompletedFrobeniusFixedFieldSubring
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Subring (equalCharacteristicCompletedLevelField F n) :=
  (equalCharacteristicCompletedFrobeniusFixedField F a n).toSubring

/-- The canonical `k((T))`-algebra structure on the completed theta-intertwining theorem fixed field. -/
@[reducible]
noncomputable def equalCharacteristicCompletedFrobeniusFixedFieldAlgebra
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedFrobeniusFixedField F a n) :=
  Subalgebra.algebra
    (equalCharacteristicCompletedFrobeniusFixedField F a n).toSubalgebra

/-- The scalar action induced by the canonical `k((T))`-algebra structure on
the completed Frobenius fixed field.  Naming it lets downstream files reuse
the same structure without asking typeclass search to unfold the fixed field. -/
@[reducible]
noncomputable def equalCharacteristicCompletedFrobeniusFixedFieldSMul
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    SMul F.residueField⸨X⸩
      (equalCharacteristicCompletedFrobeniusFixedField F a n) :=
  @Algebra.toSMul _ _ _ _
    (equalCharacteristicCompletedFrobeniusFixedFieldAlgebra F a n)

/-- The module structure induced by the canonical `k((T))`-algebra structure
on the completed Frobenius fixed field. -/
@[reducible]
noncomputable def equalCharacteristicCompletedFrobeniusFixedFieldModule
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Module F.residueField⸨X⸩
      (equalCharacteristicCompletedFrobeniusFixedField F a n) :=
  @Algebra.toModule _ _ _ _
    (equalCharacteristicCompletedFrobeniusFixedFieldAlgebra F a n)

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.FreeRankOne
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The primitive-division-module equivalence: equal-characteristic division points are free of rank one

For the standard equal-characteristic Lubin--Tate series, the points killed by
the `(n + 1)`-st iterate form a free rank-one module over
`κ⟦T⟧/(T^(n+1))`.  The shift is intentional: the existing division-tower
The primitive polynomial is indexed by `n`, while its roots lie at division
level `n + 1`.
-/

noncomputable section

open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- All coefficients visible at division level `n + 1`.  In contrast with the
unit parameters used for the primitive roots in the uniformizer norm identity, the constant
coefficient is allowed to vanish; this is necessary to parametrize every
division point. -/
structure equalCharacteristicLubinTateParameter
    (F : LocalField.{u, v} K) (n : ℕ) where
  /-- The coefficients in degrees `0` through `n` of the represented truncated series. -/
  coeff : Fin (n + 1) → F.residueField

/-- A Lubin–Tate parameter evaluates to its finite coefficient function. -/
instance equalCharacteristicLubinTateParameter_coeFun
    (F : LocalField.{u, v} K) (n : ℕ) :
    CoeFun (equalCharacteristicLubinTateParameter F n)
      (fun _ => Fin (n + 1) → F.residueField) :=
  ⟨equalCharacteristicLubinTateParameter.coeff⟩

/-- Construct a finite parameter from its coefficient function. -/
def equalCharacteristicLubinTateParameterOfFunction
    (F : LocalField.{u, v} K) (n : ℕ)
    (coeff : Fin (n + 1) → F.residueField) :
    equalCharacteristicLubinTateParameter F n :=
  ⟨coeff⟩

/-- Comparison with the raw finite coefficient function. -/
def equalCharacteristicLubinTateParameterEquiv
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTateParameter F n ≃
      (Fin (n + 1) → F.residueField) where
  toFun := equalCharacteristicLubinTateParameter.coeff
  invFun := equalCharacteristicLubinTateParameterOfFunction F n
  left_inv a := by cases a; rfl
  right_inv _ := rfl

/-- Lubin–Tate parameters are equal when all their coefficients agree. -/
@[ext]
theorem equalCharacteristicLubinTateParameter_ext
    (F : LocalField.{u, v} K) (n : ℕ)
    {a b : equalCharacteristicLubinTateParameter F n}
    (hcoeff : a.coeff = b.coeff) :
    a = b := by
  cases a
  cases b
  cases hcoeff
  rfl

/-- The finite coefficient parameter space is finite. -/
instance equalCharacteristicLubinTateParameter_finite
    (F : LocalField.{u, v} K) (n : ℕ) :
    Finite (equalCharacteristicLubinTateParameter F n) :=
  Finite.of_equiv (Fin (n + 1) → F.residueField)
    (equalCharacteristicLubinTateParameterEquiv F n).symm

/-- The canonical polynomial representative of a finite parameter. -/
noncomputable def equalCharacteristicLubinTateParameterSeries
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : equalCharacteristicLubinTateParameter F n) :
    F.residueField⟦X⟧ :=
  PowerSeries.mk fun i =>
    if hi : i < n + 1 then a ⟨i, hi⟩ else 0

/-- The parameter power series recovers each stored finite coefficient. -/
@[simp]
theorem equalCharacteristicLubinTateParameterSeries_coeff
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : equalCharacteristicLubinTateParameter F n)
    (i : Fin (n + 1)) :
    PowerSeries.coeff i
        (equalCharacteristicLubinTateParameterSeries F n a) = a i := by
  have hi : ¬ n < (i : ℕ) :=
    Nat.not_lt_of_ge (Nat.le_of_lt_succ i.isLt)
  simp [equalCharacteristicLubinTateParameterSeries, hi]

/-- Evaluation of a finite parameter at the chosen primitive division-level
`n + 1` point. -/
noncomputable def equalCharacteristicLubinTateParameterRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateParameter F n) :
    equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
      (equalCharacteristicSeparableUniformizer F) (n + 1) :=
  ⟨equalCharacteristicLubinTateAmbientBracket F
      (equalCharacteristicSeparableCoefficientHom F)
      (equalCharacteristicSeparableUniformizer F) (n + 1)
      (equalCharacteristicLubinTateParameterSeries F n a)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n),
    equalCharacteristicLubinTateAmbientBracket_torsion F
      (equalCharacteristicSeparableCoefficientHom F)
      (equalCharacteristicSeparableUniformizer F) (n + 1)
      (equalCharacteristicLubinTateParameterSeries F n a)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
      (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n)⟩

/-- The primitive point detects every coefficient modulo `T^(n+1)`. -/
theorem equalCharacteristicLubinTateParameterRoot_injective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Injective (equalCharacteristicLubinTateParameterRoot F n) := by
  intro a b hab
  apply equalCharacteristicLubinTateParameter_ext F n
  funext i
  have hvalue :
      (equalCharacteristicLubinTateParameterRoot F n a).1 =
        (equalCharacteristicLubinTateParameterRoot F n b).1 :=
    congrArg Subtype.val hab
  have hcoeff :=
    chosenEqualCharacteristicLubinTatePrimitiveRoot_bracket_eq_coeff F n
      (equalCharacteristicLubinTateParameterSeries F n a)
      (equalCharacteristicLubinTateParameterSeries F n b) hvalue
      i (Nat.le_of_lt_succ i.isLt)
  simpa using hcoeff

/-- The full finite parameter type has `q^(n+1)` elements. -/
theorem equalCharacteristicLubinTateParameter_natCard
    (F : LocalField.{u, v} K) (n : ℕ) :
    Nat.card (equalCharacteristicLubinTateParameter F n) =
      Nat.card F.residueField ^ (n + 1) := by
  rw [Nat.card_congr (equalCharacteristicLubinTateParameterEquiv F n),
    Nat.card_fun, Nat.card_fin]

/-- Level `n + 1` torsion is exactly the root set of the corresponding
division polynomial. -/
noncomputable def equalCharacteristicLubinTateTorsionEquivRootSet
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
        (equalCharacteristicSeparableUniformizer F) (n + 1) ≃
      (equalCharacteristicLubinTatePiPolynomialIterate F (n + 1)).rootSet
        (SeparableClosure F.residueField⸨X⸩) where
  toFun x := ⟨x.1, by
    have hP : equalCharacteristicLubinTatePiPolynomialIterate F (n + 1) ≠ 0 := by
      apply Polynomial.ne_zero_of_natDegree_gt
      rw [equalCharacteristicLubinTatePiPolynomialIterate_natDegree]
      exact Nat.pow_pos Nat.card_pos
    rw [Polynomial.mem_rootSet_of_ne hP, Polynomial.aeval_def,
      ← equalCharacteristicSeparableBaseHom_eq_algebraMap,
      equalCharacteristicLubinTatePiPolynomialIterate_eval₂]
    exact x.2⟩
  invFun x := ⟨x.1, by
    have hP : equalCharacteristicLubinTatePiPolynomialIterate F (n + 1) ≠ 0 := by
      apply Polynomial.ne_zero_of_natDegree_gt
      rw [equalCharacteristicLubinTatePiPolynomialIterate_natDegree]
      exact Nat.pow_pos Nat.card_pos
    have hx := (Polynomial.mem_rootSet_of_ne hP).mp x.2
    rw [Polynomial.aeval_def,
      ← equalCharacteristicSeparableBaseHom_eq_algebraMap,
      equalCharacteristicLubinTatePiPolynomialIterate_eval₂] at hx
    exact hx⟩
  left_inv x := rfl
  right_inv x := rfl

/-- The ambient Lubin–Tate torsion module at finite level is finite. -/
noncomputable instance equalCharacteristicLubinTateAmbientTorsion_finite
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Finite
      (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
        (equalCharacteristicSeparableUniformizer F) (n + 1)) :=
  Finite.of_injective
    (equalCharacteristicLubinTateTorsionEquivRootSet F n)
    (equalCharacteristicLubinTateTorsionEquivRootSet F n).injective

/-- The level `n + 1` division group has `q^(n+1)` elements. -/
theorem equalCharacteristicLubinTateAmbientTorsion_natCard
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Nat.card
        (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1)) =
      Nat.card F.residueField ^ (n + 1) := by
  rw [Nat.card_congr
      (equalCharacteristicLubinTateTorsionEquivRootSet F n),
    Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree
      (equalCharacteristicLubinTatePiPolynomialIterate_separable F (n + 1))
      (IsSepClosed.splits_codomain
        (equalCharacteristicLubinTatePiPolynomialIterate F (n + 1))
        (equalCharacteristicLubinTatePiPolynomialIterate_separable F (n + 1))),
    equalCharacteristicLubinTatePiPolynomialIterate_natDegree]

/-- Every division-level `n + 1` division point is obtained uniquely by applying
one truncated coefficient series to the chosen primitive point. -/
theorem equalCharacteristicLubinTateParameterRoot_bijective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Bijective (equalCharacteristicLubinTateParameterRoot F n) := by
  let := Fintype.ofFinite (equalCharacteristicLubinTateParameter F n)
  let := Fintype.ofFinite
    (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
      (equalCharacteristicSeparableUniformizer F) (n + 1))
  apply (Fintype.bijective_iff_injective_and_card
    (equalCharacteristicLubinTateParameterRoot F n)).mpr
  refine ⟨equalCharacteristicLubinTateParameterRoot_injective F n, ?_⟩
  calc
    Fintype.card (equalCharacteristicLubinTateParameter F n) =
        Nat.card (equalCharacteristicLubinTateParameter F n) := by
      rw [Nat.card_eq_fintype_card]
    _ = Nat.card F.residueField ^ (n + 1) :=
      equalCharacteristicLubinTateParameter_natCard F n
    _ = Nat.card
        (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1)) :=
      (equalCharacteristicLubinTateAmbientTorsion_natCard F n).symm
    _ = Fintype.card
        (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1)) := by
      rw [Nat.card_eq_fintype_card]

/-- The coefficient ring at division level `n + 1`. -/
def equalCharacteristicLubinTateTruncatedRing
    (F : LocalField.{u, v} K) (n : ℕ) :=
  F.residueField⟦X⟧ ⧸
    Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧)

/-- The commutative ring structure on the named truncated coefficient
ring. -/
instance equalCharacteristicLubinTateTruncatedRing_commRing
    (F : LocalField.{u, v} K) (n : ℕ) :
    CommRing (equalCharacteristicLubinTateTruncatedRing F n) := by
  change CommRing
    (F.residueField⟦X⟧ ⧸
      Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧))
  infer_instance

/-- Comparison with the quotient-ring presentation used by the ring
library. -/
def equalCharacteristicLubinTateTruncatedRingEquiv
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTateTruncatedRing F n ≃+*
      (F.residueField⟦X⟧ ⧸
        Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧)) :=
  RingEquiv.refl _

/-- The canonical projection to the named truncated coefficient ring. -/
def equalCharacteristicLubinTateTruncatedRingMk
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.residueField⟦X⟧ →+* equalCharacteristicLubinTateTruncatedRing F n :=
  Ideal.Quotient.mk
    (Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧))

/-- Two truncated classes agree exactly when their difference is divisible by `X ^ (n + 1)`. -/
@[simp]
theorem equalCharacteristicLubinTateTruncatedRingMk_eq_iff
    (F : LocalField.{u, v} K) (n : ℕ) (a b : F.residueField⟦X⟧) :
    equalCharacteristicLubinTateTruncatedRingMk F n a =
        equalCharacteristicLubinTateTruncatedRingMk F n b ↔
      a - b ∈
        Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧) := by
  change
    Ideal.Quotient.mk
        (Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧)) a =
      Ideal.Quotient.mk
        (Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧)) b ↔ _
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem
    (I := Ideal.span
      ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧)) a b

/-- Every named truncated coefficient has a power-series representative. -/
theorem equalCharacteristicLubinTateTruncatedRingMk_surjective
    (F : LocalField.{u, v} K) (n : ℕ) :
    Function.Surjective (equalCharacteristicLubinTateTruncatedRingMk F n) := by
  change Function.Surjective
    (Ideal.Quotient.mk
      (Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧)))
  exact Ideal.Quotient.mk_surjective

/-- Eliminate two truncated coefficients simultaneously through canonical
representatives. -/
theorem equalCharacteristicLubinTateTruncatedRing_inductionOn₂
    (F : LocalField.{u, v} K) (n : ℕ)
    {motive : equalCharacteristicLubinTateTruncatedRing F n →
      equalCharacteristicLubinTateTruncatedRing F n → Prop}
    (q r : equalCharacteristicLubinTateTruncatedRing F n)
    (mk : ∀ a b : F.residueField⟦X⟧,
      motive (equalCharacteristicLubinTateTruncatedRingMk F n a)
        (equalCharacteristicLubinTateTruncatedRingMk F n b)) :
    motive q r := by
  exact Quotient.inductionOn₂' q r mk

/-- Descend a ring homomorphism through the named truncated coefficient
ring. -/
def equalCharacteristicLubinTateTruncatedRingLift
    {S : Type*} [Semiring S]
    (F : LocalField.{u, v} K) (n : ℕ)
    (f : F.residueField⟦X⟧ →+* S)
    (hf : ∀ a ∈
      Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧),
      f a = 0) :
    equalCharacteristicLubinTateTruncatedRing F n →+* S :=
  (Ideal.Quotient.lift
    (Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧))
    f hf).comp
      (equalCharacteristicLubinTateTruncatedRingEquiv F n).toRingHom

/-- A descended homomorphism evaluates a truncated representative by the original map. -/
@[simp]
theorem equalCharacteristicLubinTateTruncatedRingLift_mk
    {S : Type*} [Semiring S]
    (F : LocalField.{u, v} K) (n : ℕ)
    (f : F.residueField⟦X⟧ →+* S)
    (hf : ∀ a ∈
      Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧),
      f a = 0) (a : F.residueField⟦X⟧) :
    equalCharacteristicLubinTateTruncatedRingLift F n f hf
        (equalCharacteristicLubinTateTruncatedRingMk F n a) = f a :=
  rfl

/-- The canonical scalar multiplication of the truncated coefficient ring on
itself, named to prevent typeclass search from unfolding the quotient. -/
noncomputable local instance equalCharacteristicLubinTateTruncatedSelfSMul
    (F : LocalField.{u, v} K) (n : ℕ) :
    SMul (equalCharacteristicLubinTateTruncatedRing F n)
      (equalCharacteristicLubinTateTruncatedRing F n) where
  smul := (· * ·)

noncomputable local instance equalCharacteristicLubinTateTruncatedSelfModule
    (F : LocalField.{u, v} K) (n : ℕ) :
    Module (equalCharacteristicLubinTateTruncatedRing F n)
      (equalCharacteristicLubinTateTruncatedRing F n) :=
  Semiring.toModule

/-- Genuine Lubin--Tate brackets give a ring action of the full power-series
ring on level `n + 1` torsion. -/
noncomputable def equalCharacteristicLubinTateTorsionEndRingHom
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    F.residueField⟦X⟧ →+*
      AddMonoid.End
        (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1)) where
  toFun a := equalCharacteristicLubinTateAmbientTorsionEnd F
    (equalCharacteristicSeparableCoefficientHom F)
    (equalCharacteristicSeparableUniformizer F) (n + 1) a
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : AddMonoid.End
        (SeparableClosure F.residueField⸨X⸩) =>
      f x.1) (equalCharacteristicLubinTateAmbientBracket_zero F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1))
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    exact equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion F
      (equalCharacteristicSeparableCoefficientHom F)
      (equalCharacteristicSeparableUniformizer F) (n + 1) x.1 x.2
  map_add' a b := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : AddMonoid.End
        (SeparableClosure F.residueField⸨X⸩) => f x.1)
      (equalCharacteristicLubinTateAmbientBracket_add F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1) a b)
  map_mul' a b := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    exact equalCharacteristicLubinTateAmbientBracket_mul_apply_of_torsion F
      (equalCharacteristicSeparableCoefficientHom F)
      (equalCharacteristicSeparableUniformizer F) (n + 1) a b x.1 x.2

/-- `T^(n+1)` acts trivially on division-level `n + 1` division points. -/
theorem equalCharacteristicLubinTateTruncationIdeal_le_ker
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧) ≤
      RingHom.ker (equalCharacteristicLubinTateTorsionEndRingHom F n) := by
  rw [Ideal.span_le]
  intro a ha
  rw [Set.mem_singleton_iff.mp ha]
  change equalCharacteristicLubinTateTorsionEndRingHom F n
      (PowerSeries.X ^ (n + 1)) = 0
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change equalCharacteristicLubinTateAmbientBracket F
      (equalCharacteristicSeparableCoefficientHom F)
      (equalCharacteristicSeparableUniformizer F) (n + 1)
      (PowerSeries.X ^ (n + 1)) x.1 = 0
  rw [equalCharacteristicLubinTateAmbientBracket_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [PowerSeries.coeff_X_pow,
    ite_eq_right (ne_of_lt (Finset.mem_range.mp hi)), map_zero, zero_mul]

/-- The resulting action of the actual quotient
`κ⟦T⟧/(T^(n+1))`. -/
noncomputable def equalCharacteristicLubinTateTruncatedScalarHom
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateTruncatedRing F n →+*
      AddMonoid.End
        (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1)) :=
  equalCharacteristicLubinTateTruncatedRingLift F n
    (equalCharacteristicLubinTateTorsionEndRingHom F n)
    fun _ ha => RingHom.mem_ker.mp
      (equalCharacteristicLubinTateTruncationIdeal_le_ker F n ha)

/-- The quotient-ring scalar action underlying the truncated torsion module. -/
noncomputable instance equalCharacteristicLubinTateTruncatedSMul
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    SMul (equalCharacteristicLubinTateTruncatedRing F n)
      (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
        (equalCharacteristicSeparableUniformizer F) (n + 1)) :=
  SMul.comp
    (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
      (equalCharacteristicSeparableUniformizer F) (n + 1))
    (equalCharacteristicLubinTateTruncatedScalarHom F n)

/-- The canonical `κ⟦T⟧/(T^(n+1))`-module structure on division-level `n + 1`
division points. -/
noncomputable instance equalCharacteristicLubinTateTruncatedModule
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Module (equalCharacteristicLubinTateTruncatedRing F n)
      (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
        (equalCharacteristicSeparableUniformizer F) (n + 1)) :=
  Module.compHom _ (equalCharacteristicLubinTateTruncatedScalarHom F n)

/-- The chosen primitive root, regarded as a division-level `n + 1` division
point. -/
noncomputable def equalCharacteristicLubinTatePrimitiveTorsionPoint
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
      (equalCharacteristicSeparableUniformizer F) (n + 1) :=
  ⟨chosenEqualCharacteristicLubinTatePrimitiveRoot F n,
    chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n⟩

/-- Evaluation at the primitive point is linear for the quotient-ring
action. -/
noncomputable def equalCharacteristicLubinTatePrimitiveEvaluation
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateTruncatedRing F n →ₗ[
      equalCharacteristicLubinTateTruncatedRing F n]
      equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
        (equalCharacteristicSeparableUniformizer F) (n + 1) :=
  LinearMap.toSpanSingleton
    (equalCharacteristicLubinTateTruncatedRing F n)
    (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
      (equalCharacteristicSeparableUniformizer F) (n + 1))
    (equalCharacteristicLubinTatePrimitiveTorsionPoint F n)

/-- Primitive evaluation of a truncated class is bracket evaluation of its representative. -/
@[simp]
theorem equalCharacteristicLubinTatePrimitiveEvaluation_mk
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧) :
    equalCharacteristicLubinTatePrimitiveEvaluation F n
        (equalCharacteristicLubinTateTruncatedRingMk F n a) =
      equalCharacteristicLubinTateAmbientTorsionEnd F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1) a
        (equalCharacteristicLubinTatePrimitiveTorsionPoint F n) := by
  rfl

/-- Evaluation at the primitive torsion point is injective on truncated coefficients. -/
theorem equalCharacteristicLubinTatePrimitiveEvaluation_injective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Injective
      (equalCharacteristicLubinTatePrimitiveEvaluation F n) := by
  intro q r hqr
  revert hqr
  refine equalCharacteristicLubinTateTruncatedRing_inductionOn₂ F n
    (motive := fun q r =>
      equalCharacteristicLubinTatePrimitiveEvaluation F n q =
        equalCharacteristicLubinTatePrimitiveEvaluation F n r → q = r)
    q r ?_
  intro a b hab
  change equalCharacteristicLubinTatePrimitiveEvaluation F n
      (equalCharacteristicLubinTateTruncatedRingMk F n a) =
    equalCharacteristicLubinTatePrimitiveEvaluation F n
      (equalCharacteristicLubinTateTruncatedRingMk F n b) at hab
  rw [equalCharacteristicLubinTatePrimitiveEvaluation_mk,
    equalCharacteristicLubinTatePrimitiveEvaluation_mk] at hab
  apply (equalCharacteristicLubinTateTruncatedRingMk_eq_iff F n a b).2
  rw [Ideal.mem_span_singleton]
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  have hvalue :
      equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1) a
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
        equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1) b
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) := by
    exact congrArg Subtype.val hab
  have hcoeff :=
    chosenEqualCharacteristicLubinTatePrimitiveRoot_bracket_eq_coeff F n a b
      hvalue i (Nat.le_of_lt_succ hi)
  calc
    PowerSeries.coeff i (a - b) =
        PowerSeries.coeff i a - PowerSeries.coeff i b :=
      (PowerSeries.coeff i).map_sub a b
    _ = 0 := sub_eq_zero.mpr hcoeff

/-- Every ambient torsion point is obtained by primitive evaluation. -/
theorem equalCharacteristicLubinTatePrimitiveEvaluation_surjective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Surjective
      (equalCharacteristicLubinTatePrimitiveEvaluation F n) := by
  intro x
  obtain ⟨a, ha⟩ :=
    (equalCharacteristicLubinTateParameterRoot_bijective F n).surjective x
  refine ⟨equalCharacteristicLubinTateTruncatedRingMk F n
      (equalCharacteristicLubinTateParameterSeries F n a), ?_⟩
  rw [equalCharacteristicLubinTatePrimitiveEvaluation_mk]
  calc
    equalCharacteristicLubinTateAmbientTorsionEnd F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (equalCharacteristicLubinTateParameterSeries F n a)
        (equalCharacteristicLubinTatePrimitiveTorsionPoint F n) =
      equalCharacteristicLubinTateParameterRoot F n a := by
        rfl
    _ = x := ha

/-- The public the primitive-division-module equivalence equivalence: at positive division level `n + 1`,
evaluation at a primitive division point identifies `κ⟦T⟧/(T^(n+1))`
with the entire division module. -/
noncomputable def equalCharacteristicLubinTateFreeRankOneEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateTruncatedRing F n ≃ₗ[
      equalCharacteristicLubinTateTruncatedRing F n]
      equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
        (equalCharacteristicSeparableUniformizer F) (n + 1) :=
  LinearEquiv.ofBijective
    (equalCharacteristicLubinTatePrimitiveEvaluation F n)
    ⟨equalCharacteristicLubinTatePrimitiveEvaluation_injective F n,
      equalCharacteristicLubinTatePrimitiveEvaluation_surjective F n⟩

/-- The free rank-one equivalence sends one to the primitive torsion point. -/
@[simp]
theorem equalCharacteristicLubinTateFreeRankOneEquiv_apply_one
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateFreeRankOneEquiv F n 1 =
      equalCharacteristicLubinTatePrimitiveTorsionPoint F n := by
  change (1 : equalCharacteristicLubinTateTruncatedRing F n) •
      equalCharacteristicLubinTatePrimitiveTorsionPoint F n =
    equalCharacteristicLubinTatePrimitiveTorsionPoint F n
  exact one_smul _ _

/-- In particular the division module of the primitive-division-module equivalence is genuinely free.  The
displayed linear equivalence above supplies its one-element basis. -/
noncomputable instance equalCharacteristicLubinTateDivisionModuleFree
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Module.Free (equalCharacteristicLubinTateTruncatedRing F n)
      (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
        (equalCharacteristicSeparableUniformizer F) (n + 1)) :=
  Module.Free.of_equiv'
    (Module.Free.self (equalCharacteristicLubinTateTruncatedRing F n))
    (equalCharacteristicLubinTateFreeRankOneEquiv F n)

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FormalModule.DivisionModuleEndomorphisms
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# The endomorphism-ring equivalence: endomorphisms and automorphisms of division modules

For the standard equal-characteristic Lubin--Tate module, scalar brackets
identify the endomorphism ring of the level-`m` division module with
`κ⟦T⟧/(T^m)`, and its automorphism group with the quotient of `κ⟦T⟧ˣ` by
the `m`-th higher unit subgroup.  The division-tower sources use a primitive
polynomial indexed by `n` for division level `m = n + 1`; every statement below
keeps this shift explicit.
-/

noncomputable section


open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

attribute [local instance]
  equalCharacteristicLubinTateTruncatedSelfSMul
  equalCharacteristicLubinTateTruncatedSelfModule

private theorem scalarConjRingEquiv_apply
    {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (e : R ≃ₗ[R] M) (a : R) (x : M) :
    (((RingEquiv.toOpposite R).trans (RingEquiv.moduleEndSelf R)).trans
      e.conjRingEquiv) a x = a • x := by
  change e (e.symm x * a) = a • x
  calc
    e (e.symm x * a) = e (a * e.symm x) :=
      congrArg e (mul_comm (e.symm x) a)
    _ = e (a • e.symm x) :=
      congrArg e (smul_eq_mul a (e.symm x)).symm
    _ = a • e (e.symm x) := e.map_smul a (e.symm x)
    _ = a • x := congrArg (fun y => a • y) (e.apply_symm_apply x)

/-- The public ring isomorphism `a ↦ [a]_F` of the endomorphism-ring equivalence. -/
noncomputable def equalCharacteristicLubinTateScalarEndomorphismRingEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateTruncatedRing F n ≃+*
      Module.End (equalCharacteristicLubinTateTruncatedRing F n)
        (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1)) :=
  ((RingEquiv.toOpposite
      (equalCharacteristicLubinTateTruncatedRing F n)).trans
    (RingEquiv.moduleEndSelf
      (equalCharacteristicLubinTateTruncatedRing F n))).trans
    (equalCharacteristicLubinTateFreeRankOneEquiv F n).conjRingEquiv

/-- The orientation printed in the endomorphism-ring equivalence:
`End_{κ⟦T⟧}(F[n+1]) ≃ κ⟦T⟧/(T^(n+1))`. -/
noncomputable def equalCharacteristicLubinTateEndomorphismRingEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Module.End (equalCharacteristicLubinTateTruncatedRing F n)
        (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1)) ≃+*
      equalCharacteristicLubinTateTruncatedRing F n :=
  (equalCharacteristicLubinTateScalarEndomorphismRingEquiv F n).symm

/-- The scalar-endomorphism equivalence sends a truncated scalar to its action map. -/
@[simp]
theorem equalCharacteristicLubinTateScalarEndomorphismRingEquiv_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateTruncatedRing F n)
    (x : equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
      (equalCharacteristicSeparableUniformizer F) (n + 1)) :
    equalCharacteristicLubinTateScalarEndomorphismRingEquiv F n a x = a • x := by
  exact scalarConjRingEquiv_apply
    (equalCharacteristicLubinTateFreeRankOneEquiv F n) a x

/-- On a power-series representative, the scalar endomorphism is the
genuine finite Lubin--Tate bracket. -/
theorem equalCharacteristicLubinTateScalarEndomorphismRingEquiv_mk_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧)
    (x : equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
      (equalCharacteristicSeparableUniformizer F) (n + 1)) :
    (equalCharacteristicLubinTateScalarEndomorphismRingEquiv F n
        (equalCharacteristicLubinTateTruncatedRingMk F n a)
        x).1 =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1) a x.1 := by
  rw [equalCharacteristicLubinTateScalarEndomorphismRingEquiv_apply]
  rfl

/-- Units of `κ⟦T⟧/(T^(n+1))` are precisely the linear automorphisms of the
division-level `n + 1` division module. -/
noncomputable def equalCharacteristicLubinTateTruncatedUnitsAutomorphismEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicLubinTateTruncatedRing F n)ˣ ≃*
      (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1) ≃ₗ[
        equalCharacteristicLubinTateTruncatedRing F n]
        equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1)) :=
  (Units.mapEquiv
      (equalCharacteristicLubinTateScalarEndomorphismRingEquiv F n).toMulEquiv).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv
      (equalCharacteristicLubinTateTruncatedRing F n)
      (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
        (equalCharacteristicSeparableUniformizer F) (n + 1)))

/-- A truncated unit acts on the division module by scalar multiplication. -/
@[simp]
theorem equalCharacteristicLubinTateTruncatedUnitsAutomorphismEquiv_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : (equalCharacteristicLubinTateTruncatedRing F n)ˣ)
    (x : equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
      (equalCharacteristicSeparableUniformizer F) (n + 1)) :
    equalCharacteristicLubinTateTruncatedUnitsAutomorphismEquiv F n a x =
      (a : equalCharacteristicLubinTateTruncatedRing F n) • x := by
  exact equalCharacteristicLubinTateScalarEndomorphismRingEquiv_apply
    F n (a : equalCharacteristicLubinTateTruncatedRing F n) x

/-- Reduction of integral coefficients modulo `T^(n+1)`. -/
noncomputable def equalCharacteristicLubinTateTruncatedQuotientMap
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.residueField⟦X⟧ →+* equalCharacteristicLubinTateTruncatedRing F n :=
  equalCharacteristicLubinTateTruncatedRingMk F n

/-- Reduction of integral units modulo `T^(n+1)`. -/
noncomputable def equalCharacteristicLubinTateUnitReduction
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.residueField⟦X⟧ˣ →*
      (equalCharacteristicLubinTateTruncatedRing F n)ˣ :=
  Units.map (equalCharacteristicLubinTateTruncatedQuotientMap F n)

/-- The value of a reduced unit is the truncated class of its power series. -/
@[simp]
theorem equalCharacteristicLubinTateUnitReduction_val
    (F : LocalField.{u, v} K) (n : ℕ)
    (u : F.residueField⟦X⟧ˣ) :
    (equalCharacteristicLubinTateUnitReduction F n u :
        equalCharacteristicLubinTateTruncatedRing F n) =
      equalCharacteristicLubinTateTruncatedRingMk F n
        (u : F.residueField⟦X⟧) :=
  rfl

/-- The equal-characteristic realization of the higher unit group
`U_K^(n+1)`: units congruent to one modulo `T^(n+1)`. -/
noncomputable def equalCharacteristicLubinTateHigherUnitSubgroup
    (F : LocalField.{u, v} K) (n : ℕ) :
    Subgroup F.residueField⟦X⟧ˣ :=
  MonoidHom.ker (equalCharacteristicLubinTateUnitReduction F n)

/-- A unit is in the higher-unit kernel exactly when it is one modulo `X ^ (n + 1)`. -/
theorem mem_equalCharacteristicLubinTateHigherUnitSubgroup
    (F : LocalField.{u, v} K) (n : ℕ)
    (u : F.residueField⟦X⟧ˣ) :
    u ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n ↔
      (u : F.residueField⟦X⟧) - 1 ∈
        Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧) := by
  constructor
  · intro hu
    have hval := congrArg Units.val hu
    change equalCharacteristicLubinTateTruncatedQuotientMap F n
        (u : F.residueField⟦X⟧) = 1 at hval
    rw [← map_one (equalCharacteristicLubinTateTruncatedQuotientMap F n)] at hval
    exact (equalCharacteristicLubinTateTruncatedRingMk_eq_iff
      F n (u : F.residueField⟦X⟧) 1).mp hval
  · intro hu
    apply Units.ext
    change equalCharacteristicLubinTateTruncatedQuotientMap F n
        (u : F.residueField⟦X⟧) = 1
    rw [← map_one (equalCharacteristicLubinTateTruncatedQuotientMap F n)]
    exact (equalCharacteristicLubinTateTruncatedRingMk_eq_iff
      F n (u : F.residueField⟦X⟧) 1).mpr hu

 theorem equalCharacteristicLubinTateTruncationIdeal_le_constantCoeff_ker
    (F : LocalField.{u, v} K) (n : ℕ) :
    Ideal.span ({PowerSeries.X ^ (n + 1)} : Set F.residueField⟦X⟧) ≤
      RingHom.ker (PowerSeries.constantCoeff (R := F.residueField)) := by
  rw [Ideal.span_le]
  intro a ha
  rw [Set.mem_singleton_iff.mp ha]
  change PowerSeries.constantCoeff
      (PowerSeries.X ^ (n + 1) : F.residueField⟦X⟧) = 0
  simp

/-- Constant coefficient descends to every positive truncated power-series
ring. -/
noncomputable def equalCharacteristicLubinTateTruncatedConstantCoeff
    (F : LocalField.{u, v} K) (n : ℕ) :
    equalCharacteristicLubinTateTruncatedRing F n →+* F.residueField :=
  equalCharacteristicLubinTateTruncatedRingLift F n
    (PowerSeries.constantCoeff (R := F.residueField))
    fun _ ha => RingHom.mem_ker.mp
      (equalCharacteristicLubinTateTruncationIdeal_le_constantCoeff_ker F n ha)

/-- The descended constant-coefficient map evaluates any truncated representative. -/
@[simp]
theorem equalCharacteristicLubinTateTruncatedConstantCoeff_mk
    (F : LocalField.{u, v} K) (n : ℕ) (f : F.residueField⟦X⟧) :
    equalCharacteristicLubinTateTruncatedConstantCoeff F n
        (equalCharacteristicLubinTateTruncatedRingMk F n f) =
      PowerSeries.constantCoeff f :=
  rfl

/-- Every unit modulo `T^(n+1)` has a power-series unit lift. -/
theorem equalCharacteristicLubinTateUnitReduction_surjective
    (F : LocalField.{u, v} K) (n : ℕ) :
    Function.Surjective (equalCharacteristicLubinTateUnitReduction F n) := by
  intro u
  obtain ⟨f, hf⟩ := equalCharacteristicLubinTateTruncatedRingMk_surjective
    F n (u : equalCharacteristicLubinTateTruncatedRing F n)
  have hconstant : IsUnit (PowerSeries.constantCoeff f) := by
    have hu : IsUnit
        (equalCharacteristicLubinTateTruncatedConstantCoeff F n
          (u : equalCharacteristicLubinTateTruncatedRing F n)) :=
      u.isUnit.map (equalCharacteristicLubinTateTruncatedConstantCoeff F n)
    rw [← hf] at hu
    simpa only [equalCharacteristicLubinTateTruncatedConstantCoeff_mk] using hu
  have hfUnit : IsUnit f :=
    PowerSeries.isUnit_iff_constantCoeff.mpr hconstant
  let fu : F.residueField⟦X⟧ˣ := hfUnit.unit
  refine ⟨fu, ?_⟩
  apply Units.ext
  change equalCharacteristicLubinTateTruncatedQuotientMap F n
      (fu : F.residueField⟦X⟧) =
    (u : equalCharacteristicLubinTateTruncatedRing F n)
  rw [hfUnit.unit_spec]
  exact hf

/-- The canonical first-isomorphism-theorem identification
`U_K/U_K^(n+1) ≃ (κ⟦T⟧/(T^(n+1)))ˣ`. -/
noncomputable def equalCharacteristicLubinTateUnitQuotientEquivTruncatedUnits
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n ≃*
      (equalCharacteristicLubinTateTruncatedRing F n)ˣ :=
  QuotientGroup.quotientKerEquivOfSurjective
    (equalCharacteristicLubinTateUnitReduction F n)
    (equalCharacteristicLubinTateUnitReduction_surjective F n)

/-- The higher-unit quotient equivalence sends a unit class to its truncation. -/
@[simp]
theorem equalCharacteristicLubinTateUnitQuotientEquivTruncatedUnits_mk
    (F : LocalField.{u, v} K) (n : ℕ)
    (u : F.residueField⟦X⟧ˣ) :
    equalCharacteristicLubinTateUnitQuotientEquivTruncatedUnits F n
        (QuotientGroup.mk u) =
      equalCharacteristicLubinTateUnitReduction F n u :=
  rfl

/-- The canonical the endomorphism-ring equivalence map from the higher-unit quotient to linear
automorphisms, induced by `a ↦ [a]_F`. -/
noncomputable def equalCharacteristicLubinTateUnitQuotientAutomorphismEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n ≃*
      (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1) ≃ₗ[
        equalCharacteristicLubinTateTruncatedRing F n]
        equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1)) :=
  (equalCharacteristicLubinTateUnitQuotientEquivTruncatedUnits F n).trans
    (equalCharacteristicLubinTateTruncatedUnitsAutomorphismEquiv F n)

/-- The orientation printed in the endomorphism-ring equivalence:
`Aut_{κ⟦T⟧}(F[n+1]) ≃ U_K/U_K^(n+1)`. -/
noncomputable def equalCharacteristicLubinTateAutomorphismEquivUnitQuotient
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1) ≃ₗ[
        equalCharacteristicLubinTateTruncatedRing F n]
        equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
          (equalCharacteristicSeparableUniformizer F) (n + 1)) ≃*
      F.residueField⟦X⟧ˣ ⧸
        equalCharacteristicLubinTateHigherUnitSubgroup F n :=
  (equalCharacteristicLubinTateUnitQuotientAutomorphismEquiv F n).symm

/-- A representative unit acts through the actual Lubin--Tate bracket, so
the preceding automorphism isomorphism is the canonical one. -/
theorem equalCharacteristicLubinTateUnitQuotientAutomorphismEquiv_mk_apply
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (u : F.residueField⟦X⟧ˣ)
    (x : equalCharacteristicLubinTateAmbientTorsionAddSubgroup F
      (equalCharacteristicSeparableUniformizer F) (n + 1)) :
    (equalCharacteristicLubinTateUnitQuotientAutomorphismEquiv F n
        (QuotientGroup.mk u) x).1 =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (u : F.residueField⟦X⟧) x.1 := by
  rw [equalCharacteristicLubinTateUnitQuotientAutomorphismEquiv,
    MulEquiv.trans_apply,
    equalCharacteristicLubinTateUnitQuotientEquivTruncatedUnits_mk,
    equalCharacteristicLubinTateTruncatedUnitsAutomorphismEquiv_apply]
  rw [equalCharacteristicLubinTateUnitReduction_val]
  have h := equalCharacteristicLubinTateScalarEndomorphismRingEquiv_mk_apply
    F n (u : F.residueField⟦X⟧) x
  rw [equalCharacteristicLubinTateScalarEndomorphismRingEquiv_apply] at h
  exact h

end EqualCharacteristic
end LubinTate

end

end
