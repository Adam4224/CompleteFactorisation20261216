-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0094
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import DZ436.P0097
public import DZ436.P0108
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedPrimitiveIrreducible
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Irreducibility of the completed p-adic primitive polynomial

The standard multiplicative Lubin--Tate primitive polynomial remains
Eisenstein after extending its integer coefficients to the valuation ring of
the completed maximal unramified field.  In particular it remains
irreducible over the completed-unramified fraction field.
-/

noncomputable section

open scoped Polynomial

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField

/-- The image of the canonical p-adic uniformizer is a uniformizer of the
completed-unramified coefficient field. -/
theorem padicCompletedUnramifiedIntegerMap_isUniformizer
    (p : ℕ) [Fact p.Prime] :
    let π :=
      padicIntEquivValuationSubring p (p : ℤ_[p])
    (padicCompletedUnramifiedCompleteDVF p).valuation.IsUniformizer
      ((padicCompletedUnramifiedIntegerMap p π :
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
          padicCompletedUnramifiedField p) := by
  let F := padicLocalField p
  let base := F.toCompleteDVF
  let target := padicCompletedUnramifiedCompleteDVF p
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let πE : target.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p π
  have hπ : base.valuation.IsUniformizer (π : ℚ_[p]) := by
    simpa only [F, base, π] using
      padicMultiplicativeLubinTateSeries_isUniformizer p
  obtain ⟨ϖ, hϖ⟩ := target.exists_uniformizer
  apply hϖ.of_associated
  rw [← Ideal.span_singleton_eq_span_singleton]
  calc
    Ideal.span ({ϖ} : Set target.valuationSubring) =
        target.maximalIdeal :=
      (target.maximalIdeal_eq_span_uniformizer hϖ).symm
    _ =
        Ideal.map (padicCompletedUnramifiedIntegerMap p)
          base.maximalIdeal := by
      simpa only [F, base, target] using
        (padicCompletedUnramifiedIntegerMap_map_maximalIdeal p).symm
    _ =
        Ideal.map (padicCompletedUnramifiedIntegerMap p)
          (Ideal.span
            ({π} : Set (padicLocalField p).valuationSubring)) := by
      exact congrArg (Ideal.map (padicCompletedUnramifiedIntegerMap p))
        (base.maximalIdeal_eq_span_uniformizer hπ)
    _ = Ideal.span ({πE} : Set target.valuationSubring) := by
      rw [Ideal.map_span, Set.image_singleton]

/-- The completed integral primitive polynomial has the same positive degree
as the original finite multiplicative Lubin--Tate polynomial. -/
theorem padicCompletedPrimitivePolynomialInteger_natDegree
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomialInteger p n).natDegree =
      (p - 1) * p ^ n := by
  exact ((padicCompletedPrimitivePolynomialInteger_monic p n).natDegree_map
    (algebraMap
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring
      (padicCompletedUnramifiedField p))).symm.trans
    ((congrArg Polynomial.natDegree
      (padicCompletedPrimitivePolynomialInteger_map p n)).trans
      (padicCompletedPrimitivePolynomial_natDegree p n))

/-- The completed integral primitive polynomial is genuinely Eisenstein at
the maximal ideal of the completed-unramified valuation ring. -/
theorem padicCompletedPrimitivePolynomialInteger_isEisensteinAt
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomialInteger p n).IsEisensteinAt
      (padicCompletedUnramifiedCompleteDVF p).maximalIdeal := by
  let target := padicCompletedUnramifiedCompleteDVF p
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let πE : target.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p π
  have hmonic :
      (padicCompletedPrimitivePolynomialInteger p n).Monic :=
    padicCompletedPrimitivePolynomialInteger_monic p n
  refine hmonic.isEisensteinAt_of_mem_of_notMem
    (IsLocalRing.maximalIdeal.isMaximal target.valuationSubring).ne_top
    ?_ ?_
  · intro i hi
    exact
      (padicCompletedPrimitivePolynomialInteger_isWeaklyEisensteinAt
        p n).mem hi
  · have hπE :
        target.valuation.IsUniformizer
          (πE : padicCompletedUnramifiedField p) := by
      simpa only [target, π, πE] using
        padicCompletedUnramifiedIntegerMap_isUniformizer p
    have hnotMem :
        πE ∉ target.maximalIdeal ^ 2 :=
      target.uniformizer_not_mem_maximalIdeal_sq hπE
    change ((standardLubinTatePrimitivePolynomial (padicLocalField p) π n).map
      (padicCompletedUnramifiedIntegerMap p)).coeff 0 ∉ target.maximalIdeal ^ 2
    rw [Polynomial.coeff_map, standardLubinTatePrimitivePolynomial_coeff_zero]
    exact hnotMem

/-- The completed integral primitive polynomial is irreducible in the
completed-unramified valuation ring. -/
theorem padicCompletedPrimitivePolynomialInteger_irreducible
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (padicCompletedPrimitivePolynomialInteger p n) := by
  apply
    (padicCompletedPrimitivePolynomialInteger_isEisensteinAt p n).irreducible
      (IsLocalRing.maximalIdeal.isMaximal
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring).isPrime
      (padicCompletedPrimitivePolynomialInteger_monic p n).isPrimitive
  rw [padicCompletedPrimitivePolynomialInteger_natDegree]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    (Nat.pow_pos (Fact.out : p.Prime).pos)

/-- The primitive polynomial remains irreducible over the completed maximal
unramified p-adic field. -/
theorem padicCompletedPrimitivePolynomial_irreducible
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (padicCompletedPrimitivePolynomial p n) := by
  have hmap :
      Irreducible
        ((padicCompletedPrimitivePolynomialInteger p n).map
          (algebraMap
            (padicCompletedUnramifiedCompleteDVF p).valuationSubring
            (padicCompletedUnramifiedField p))) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
      (padicCompletedPrimitivePolynomialInteger_monic p n)).mp
      (padicCompletedPrimitivePolynomialInteger_irreducible p n)
  rwa [padicCompletedPrimitivePolynomialInteger_map] at hmap

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedPrimitiveAction
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Primitive unit action on a completed p-adic Lubin--Tate level

The completed level is defined as the splitting field of the standard
primitive Lubin--Tate polynomial over the completed maximal-unramified
field.  This file identifies all of its roots with the genuine finite
unit-parameter quotient of the original p-adic field.

The construction first embeds the ordinary standard Lubin--Tate level into
the completed splitting field by sending its canonical primitive generator
to the chosen completed root.  The already constructed finite-level
unit-parameter automorphisms then give every completed root.  Comparing
cardinalities proves that these are all the roots, and hence that each one
generates the completed splitting field.
-/

noncomputable section

open scoped Polynomial PowerSeries

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

 noncomputable local instance
    padicCompletedActionTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

 noncomputable local instance
    padicCompletedActionTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

 noncomputable local instance
    padicCompletedActionTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

/-- The chosen completed primitive root annihilates the original standard
primitive polynomial over `ℚ_[p]`. -/
theorem padicCompletedPrimitiveRoot_aeval_standardPrimitivePolynomial
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial.aeval (padicCompletedPrimitiveRoot p n)
        (standardLubinTatePrimitivePolynomialOverField
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) n) =
      0 := by
  have hroot := padicCompletedPrimitiveRoot_isRoot p n
  simpa [Polynomial.IsRoot, padicCompletedPrimitivePolynomial,
    standardLubinTatePrimitivePolynomialOverField,
    Polynomial.aeval_def, Polynomial.eval_map, Polynomial.eval₂_map,
    IsScalarTower.algebraMap_eq ℚ_[p]
      (padicCompletedUnramifiedField p) (padicCompletedLevelField p n),
    padicCompletedLevelPadicFieldCoefficientHom] using hroot

/-- The ordinary standard Lubin--Tate level embeds into the completed
splitting field by sending its canonical generator to the chosen completed
root. -/
noncomputable def padicStandardLevelEmbedding
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ :=
      padicMultiplicativeLubinTateSeries_isUniformizer p
    standardLubinTateLevelField hπ n →ₐ[ℚ_[p]]
      padicCompletedLevelField p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  exact
    (standardLubinTateLevelPowerBasis hπ n).lift
      (padicCompletedPrimitiveRoot p n) (by
        exact (congrArg
          (fun f : Polynomial ℚ_[p] =>
            Polynomial.aeval (padicCompletedPrimitiveRoot p n) f)
          (standardLubinTateLevelPowerBasis_minpoly
            (F := padicLocalField p)
            (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n)).trans
          (padicCompletedPrimitiveRoot_aeval_standardPrimitivePolynomial p n))

/-- The standard-level embedding has the prescribed value on the canonical
primitive generator. -/
@[simp]
theorem padicStandardLevelEmbedding_apply_gen
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ :=
      padicMultiplicativeLubinTateSeries_isUniformizer p
    padicStandardLevelEmbedding p n
        (standardLubinTateLevelPowerBasis hπ n).gen =
      padicCompletedPrimitiveRoot p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  simp only [padicStandardLevelEmbedding, PowerBasis.lift_gen]

/-- A finite unit parameter, realized as a root in the completed splitting
field. -/
noncomputable def padicCompletedUnitParameterRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedLevelField p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  exact
    padicStandardLevelEmbedding p n
      (standardLubinTateUnitParameterLevelRoot
        (padicLocalField p) hπ n a)

/-- The identity unit parameter gives the chosen completed primitive root. -/
@[simp]
theorem padicCompletedUnitParameterRoot_one
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedUnitParameterRoot p n 1 =
      padicCompletedPrimitiveRoot p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  exact (congrArg (padicStandardLevelEmbedding p n)
    (standardLubinTateUnitParameterLevelRoot_one (padicLocalField p)
      (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n)).trans
    (padicStandardLevelEmbedding_apply_gen p n)

/-- Distinct finite unit parameters give distinct roots in the completed
level. -/
theorem padicCompletedUnitParameterRoot_injective
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Injective (padicCompletedUnitParameterRoot p n) := by
  intro a b hab
  apply
    standardLubinTateUnitParameterLevelRoot_injective
      (padicLocalField p)
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
  exact (padicStandardLevelEmbedding p n).injective hab

/-- A completed parameter root annihilates the original primitive
polynomial over `ℚ_[p]`. -/
theorem padicCompletedUnitParameterRoot_aeval_standardPrimitivePolynomial
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    Polynomial.aeval (padicCompletedUnitParameterRoot p n a)
        (standardLubinTatePrimitivePolynomialOverField
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) n) =
      0 := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  have hlevel :=
    standardLubinTateUnitParameterLevelRoot_aeval_minpoly
      (padicLocalField p) hπ n a
  have hpoly := congrArg
    (fun f : Polynomial ℚ_[p] => Polynomial.aeval
      (standardLubinTateUnitParameterLevelRoot (padicLocalField p) hπ n a) f)
    (standardLubinTateLevelPowerBasis_minpoly
      (F := padicLocalField p)
      (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n)
  have hmap := congrArg (padicStandardLevelEmbedding p n) (hpoly.symm.trans hlevel)
  simpa only [map_zero, Polynomial.aeval_algHom_apply,
    padicCompletedUnitParameterRoot] using hmap

/-- Every completed finite-parameter point is a root of the genuine
completed primitive polynomial. -/
theorem padicCompletedUnitParameterRoot_isRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    ((padicCompletedPrimitivePolynomial p n).map
      (algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n))).IsRoot
      (padicCompletedUnitParameterRoot p n a) := by
  have hroot :=
    padicCompletedUnitParameterRoot_aeval_standardPrimitivePolynomial
      p n a
  simpa [Polynomial.IsRoot, padicCompletedPrimitivePolynomial,
    standardLubinTatePrimitivePolynomialOverField,
    Polynomial.aeval_def, Polynomial.eval_map, Polynomial.eval₂_map,
    IsScalarTower.algebraMap_eq ℚ_[p]
      (padicCompletedUnramifiedField p) (padicCompletedLevelField p n),
    padicCompletedLevelPadicFieldCoefficientHom] using hroot

private theorem
    padicCompletedStandardScalarEndomorphismValue_congr_point
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    {x y : (padicCompletedLevelCompleteDVF p n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) (a : (padicLocalField p).valuationSubring) :
    padicCompletedStandardScalarEndomorphismValue p n x hx a =
      padicCompletedStandardScalarEndomorphismValue p n y hy a := by
  subst y
  rfl

/-- The direct completed standard Lubin--Tate action of a p-adic unit on
the chosen integral primitive point. -/
noncomputable def padicCompletedStandardPrimitivePointUnitAction
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  padicCompletedStandardScalarEndomorphismValue p n
    (padicCompletedPrimitiveRootInteger p n)
    (padicCompletedPrimitiveRootInteger_hasEval p n)
    (u : (padicLocalField p).valuationSubring)

/-- A direct completed standard unit translate remains a convergent
evaluation point. -/
theorem padicCompletedStandardPrimitivePointUnitAction_hasEval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.HasEval
      (padicCompletedStandardPrimitivePointUnitAction p n u) :=
  padicCompletedStandardScalarEndomorphismValue_hasEval p n
    (padicCompletedPrimitiveRootInteger p n)
    (padicCompletedPrimitiveRootInteger_hasEval p n)
    (u : (padicLocalField p).valuationSubring)

/-- The identity unit fixes the chosen completed standard primitive point. -/
@[simp]
theorem padicCompletedStandardPrimitivePointUnitAction_one
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedStandardPrimitivePointUnitAction p n 1 =
      padicCompletedPrimitiveRootInteger p n := by
  simp [padicCompletedStandardPrimitivePointUnitAction]

/-- A direct completed standard unit translate is killed at level
`n + 1`. -/
theorem
    padicCompletedStandardPrimitivePointUnitAction_iterate_succ_eq_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicCompletedStandardPrimitivePointUnitAction p n u)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) (n + 1)) =
      0 := by
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let x := padicCompletedPrimitiveRootInteger p n
  let hx := padicCompletedPrimitiveRootInteger_hasEval p n
  let y := padicCompletedStandardPrimitivePointUnitAction p n u
  let hy := padicCompletedStandardPrimitivePointUnitAction_hasEval p n u
  have hkill :
      padicCompletedStandardScalarEndomorphismValue p n x hx
          (π ^ (n + 1)) =
        0 := by
    exact
      (padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
        p n x hx (n + 1)).trans (by
          simpa only [x] using
            padicCompletedPrimitiveRootInteger_iterate_succ_eq_zero p n)
  rw [← padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
    p n y hy (n + 1)]
  calc
    padicCompletedStandardScalarEndomorphismValue p n y hy
        (π ^ (n + 1)) =
      padicCompletedStandardScalarEndomorphismValue p n x hx
        (π ^ (n + 1) *
          (u : (padicLocalField p).valuationSubring)) := by
      simpa only [y,
        padicCompletedStandardPrimitivePointUnitAction] using
        (padicCompletedStandardScalarEndomorphismValue_mul
          p n x hx (π ^ (n + 1))
            (u : (padicLocalField p).valuationSubring)).symm
    _ =
      padicCompletedStandardScalarEndomorphismValue p n x hx
        ((u : (padicLocalField p).valuationSubring) *
          π ^ (n + 1)) := by
      rw [mul_comm]
    _ =
      padicCompletedStandardScalarEndomorphismValue p n
        (padicCompletedStandardScalarEndomorphismValue p n x hx
          (π ^ (n + 1)))
        (padicCompletedStandardScalarEndomorphismValue_hasEval
          p n x hx (π ^ (n + 1)))
        (u : (padicLocalField p).valuationSubring) :=
      padicCompletedStandardScalarEndomorphismValue_mul
        p n x hx (u : (padicLocalField p).valuationSubring)
          (π ^ (n + 1))
    _ =
      padicCompletedStandardScalarEndomorphismValue p n
        0 PowerSeries.HasEval.zero
        (u : (padicLocalField p).valuationSubring) := by
      exact
        padicCompletedStandardScalarEndomorphismValue_congr_point
          p n
          (padicCompletedStandardScalarEndomorphismValue_hasEval
            p n x hx (π ^ (n + 1)))
          PowerSeries.HasEval.zero hkill
          (u : (padicLocalField p).valuationSubring)
    _ = 0 :=
      padicCompletedStandardScalarEndomorphismValue_zero p n
        (u : (padicLocalField p).valuationSubring)

/-- A direct completed standard unit translate is not killed one level
early. -/
theorem
    padicCompletedStandardPrimitivePointUnitAction_iterate_ne_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicCompletedStandardPrimitivePointUnitAction p n u)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) n) ≠
      0 := by
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let x := padicCompletedPrimitiveRootInteger p n
  let hx := padicCompletedPrimitiveRootInteger_hasEval p n
  let y := padicCompletedStandardPrimitivePointUnitAction p n u
  let hy := padicCompletedStandardPrimitivePointUnitAction_hasEval p n u
  intro hyzero
  have hyEvalZero :
      padicCompletedStandardScalarEndomorphismValue p n y hy (π ^ n) =
        0 := by
    exact
      (padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
        p n y hy n).trans (by
          simpa only [y] using hyzero)
  let z :=
    padicCompletedStandardScalarEndomorphismValue p n x hx (π ^ n)
  let hz : PowerSeries.HasEval z :=
    padicCompletedStandardScalarEndomorphismValue_hasEval
      p n x hx (π ^ n)
  have huzero :
      padicCompletedStandardScalarEndomorphismValue p n z hz
          (u : (padicLocalField p).valuationSubring) =
        0 := by
    calc
      _ =
          padicCompletedStandardScalarEndomorphismValue p n x hx
            ((u : (padicLocalField p).valuationSubring) * π ^ n) := by
        simpa only [z] using
          (padicCompletedStandardScalarEndomorphismValue_mul
            p n x hx (u : (padicLocalField p).valuationSubring)
              (π ^ n)).symm
      _ =
          padicCompletedStandardScalarEndomorphismValue p n x hx
            (π ^ n * (u : (padicLocalField p).valuationSubring)) := by
        rw [mul_comm]
      _ =
          padicCompletedStandardScalarEndomorphismValue p n y hy
            (π ^ n) := by
        simpa only [y,
          padicCompletedStandardPrimitivePointUnitAction] using
          padicCompletedStandardScalarEndomorphismValue_mul
            p n x hx (π ^ n)
              (u : (padicLocalField p).valuationSubring)
      _ = 0 := hyEvalZero
  have hzzero : z = 0 := by
    apply
      padicCompletedStandardScalarEndomorphismValue_unit_injective
        p n u hz PowerSeries.HasEval.zero
    rw [huzero,
      padicCompletedStandardScalarEndomorphismValue_zero]
  apply padicCompletedPrimitiveRootInteger_iterate_ne_zero p n
  rw [← padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
    p n x hx n]
  exact hzzero

/-- The direct completed standard action of every p-adic unit is a root of
the genuine completed primitive polynomial. -/
theorem padicCompletedStandardPrimitivePointUnitAction_isRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    ((padicCompletedPrimitivePolynomial p n).map
      (algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n))).IsRoot
      ((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n) := by
  let F := padicLocalField p
  let π : F.valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let y := padicCompletedStandardPrimitivePointUnitAction p n u
  have hsucc :=
    padicCompletedStandardPrimitivePointUnitAction_iterate_succ_eq_zero
      p n u
  have hn :=
    padicCompletedStandardPrimitivePointUnitAction_iterate_ne_zero
      p n u
  have hfactor :=
    congrArg
      (Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) y)
      (standardLubinTatePolynomialIterate_succ_factor F π n)
  rw [hsucc, Polynomial.eval₂_mul] at hfactor
  have hprimitive :
      Polynomial.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n) y
          (standardLubinTatePrimitivePolynomial F π n) =
        0 :=
    (mul_eq_zero.mp hfactor.symm).resolve_left hn
  have hcoe := congrArg
    (fun z : (padicCompletedLevelCompleteDVF p n).valuationSubring =>
      (z : padicCompletedLevelField p n)) hprimitive
  change
    ((Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) y
        (standardLubinTatePrimitivePolynomial F π n) :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
        0 at hcoe
  rw [padicCompletedLevelPadicIntegerPolynomialEval_coe] at hcoe
  simpa [Polynomial.IsRoot, padicCompletedPrimitivePolynomial,
    standardLubinTatePrimitivePolynomialOverField,
    Polynomial.eval_map, Polynomial.eval₂_map,
    padicCompletedLevelPadicFieldCoefficientHom, F, π, y] using hcoe

/-- A finite unit parameter, regarded as an element of the full root set in
the completed splitting field. -/
noncomputable def padicCompletedUnitParameterRootSet
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    (padicCompletedPrimitivePolynomial p n).rootSet
      (padicCompletedLevelField p n) :=
  ⟨padicCompletedUnitParameterRoot p n a,
    Polynomial.mem_rootSet.mpr
      ⟨(padicCompletedPrimitivePolynomial_monic p n).ne_zero,
        by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]
          exact padicCompletedUnitParameterRoot_isRoot p n a⟩⟩

/-- The root-set realization of finite unit parameters is injective. -/
theorem padicCompletedUnitParameterRootSet_injective
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Injective (padicCompletedUnitParameterRootSet p n) := by
  intro a b hab
  apply padicCompletedUnitParameterRoot_injective p n
  exact congrArg Subtype.val hab

/-- The completed primitive polynomial has exactly its degree many roots in
the completed splitting field. -/
theorem padicCompletedPrimitiveRootSet_natCard
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card
        ((padicCompletedPrimitivePolynomial p n).rootSet
          (padicCompletedLevelField p n)) =
      (p - 1) * p ^ n := by
  rw [Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree
      (padicCompletedPrimitivePolynomial_separable p n)
      (padicCompletedPrimitivePolynomial_splits p n),
    padicCompletedPrimitivePolynomial_natDegree]

/-- The finite p-adic unit-parameter quotient has the degree of the
completed primitive polynomial. -/
theorem padicStandardUnitParameter_natCard
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nat.card (standardLubinTateUnitParameter (padicLocalField p) n) =
      (p - 1) * p ^ n := by
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  rw [standardLubinTateUnitParameter_natCard, hcard]

/-- Finite p-adic unit parameters enumerate every root of the completed
primitive polynomial. -/
theorem padicCompletedUnitParameterRootSet_bijective
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Bijective (padicCompletedUnitParameterRootSet p n) := by
  apply
    (Nat.bijective_iff_injective_and_card
      (padicCompletedUnitParameterRootSet p n)).mpr
  exact
    ⟨padicCompletedUnitParameterRootSet_injective p n,
      (padicStandardUnitParameter_natCard p n).trans
        (padicCompletedPrimitiveRootSet_natCard p n).symm⟩

/-- A parameter root is itself a power-basis generator of the ordinary
standard level. -/
noncomputable def padicStandardLevelUnitParameterPowerBasis
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    let hπ :=
      padicMultiplicativeLubinTateSeries_isUniformizer p
    PowerBasis ℚ_[p] (standardLubinTateLevelField hπ n) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  exact
    (standardLubinTateLevelPowerBasis hπ n).map
      (standardLubinTateUnitParameterAlgEquiv
        (padicLocalField p) hπ n a)

/-- The generator of the parameter power basis is the corresponding
finite-level parameter root. -/
@[simp]
theorem padicStandardLevelUnitParameterPowerBasis_gen
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    let hπ :=
      padicMultiplicativeLubinTateSeries_isUniformizer p
    (padicStandardLevelUnitParameterPowerBasis p n a).gen =
      standardLubinTateUnitParameterLevelRoot
        (padicLocalField p) hπ n a := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  simp only [padicStandardLevelUnitParameterPowerBasis,
    PowerBasis.map_gen]
  exact standardLubinTateUnitParameterAlgEquiv_apply_gen
    (padicLocalField p)
    (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n a

private theorem padicPolynomialAeval_mem_completedUnramifiedAdjoin
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : padicCompletedLevelField p n) (f : Polynomial ℚ_[p]) :
    Polynomial.aeval x f ∈
      Algebra.adjoin (padicCompletedUnramifiedField p)
        ({x} : Set (padicCompletedLevelField p n)) := by
  let g :=
    f.map (algebraMap ℚ_[p] (padicCompletedUnramifiedField p))
  have hmem :=
    g.aeval_mem_adjoin_singleton (padicCompletedUnramifiedField p) x
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_map,
    IsScalarTower.algebraMap_eq ℚ_[p]
      (padicCompletedUnramifiedField p) (padicCompletedLevelField p n),
    g]
    using hmem

/-- Every completed parameter root is a polynomial expression in any other
completed parameter root, with coefficients in the completed-unramified
base. -/
theorem padicCompletedUnitParameterRoot_mem_adjoin
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a b : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedUnitParameterRoot p n b ∈
      Algebra.adjoin (padicCompletedUnramifiedField p)
        ({padicCompletedUnitParameterRoot p n a} :
          Set (padicCompletedLevelField p n)) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let pb := padicStandardLevelUnitParameterPowerBasis p n a
  let z :=
    standardLubinTateUnitParameterLevelRoot
      (padicLocalField p) hπ n b
  let S : Subalgebra (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
    Algebra.adjoin (padicCompletedUnramifiedField p)
      ({padicCompletedUnitParameterRoot p n a} :
        Set (padicCompletedLevelField p n))
  obtain ⟨f, hf⟩ := pb.exists_eq_aeval' z
  have hgen :
      padicStandardLevelEmbedding p n pb.gen =
        padicCompletedUnitParameterRoot p n a := by
    rw [padicStandardLevelUnitParameterPowerBasis_gen]
    rfl
  have hzimage :
      padicStandardLevelEmbedding p n z =
        Polynomial.aeval (padicCompletedUnitParameterRoot p n a) f := by
    calc
      padicStandardLevelEmbedding p n z =
          padicStandardLevelEmbedding p n
            (Polynomial.aeval pb.gen f) :=
        congrArg (padicStandardLevelEmbedding p n) hf
      _ = Polynomial.aeval
          (padicStandardLevelEmbedding p n pb.gen) f :=
        (Polynomial.aeval_algHom_apply
          (padicStandardLevelEmbedding p n) pb.gen f).symm
      _ = Polynomial.aeval
          (padicCompletedUnitParameterRoot p n a) f := by
        rw [hgen]
  change padicStandardLevelEmbedding p n z ∈ S
  rw [hzimage]
  exact
    padicPolynomialAeval_mem_completedUnramifiedAdjoin
      p n (padicCompletedUnitParameterRoot p n a) f

/-- All roots of the completed primitive polynomial lie in the field
generated by any chosen parameter root. -/
theorem padicCompletedPrimitiveRootSet_subset_adjoin_parameter
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    ((padicCompletedPrimitivePolynomial p n).rootSet
        (padicCompletedLevelField p n) :
      Set (padicCompletedLevelField p n)) ⊆
      Algebra.adjoin (padicCompletedUnramifiedField p)
        ({padicCompletedUnitParameterRoot p n a} :
          Set (padicCompletedLevelField p n)) := by
  intro y hy
  let yroot :
      (padicCompletedPrimitivePolynomial p n).rootSet
        (padicCompletedLevelField p n) :=
    ⟨y, hy⟩
  obtain ⟨b, hb⟩ :=
    (padicCompletedUnitParameterRootSet_bijective p n).surjective yroot
  have hby :
      padicCompletedUnitParameterRoot p n b = y :=
    congrArg Subtype.val hb
  rw [← hby]
  exact padicCompletedUnitParameterRoot_mem_adjoin p n a b

/-- Every completed parameter root generates the completed splitting field
over the completed maximal-unramified base. -/
theorem padicCompletedUnitParameterRoot_adjoin_eq_top
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    Algebra.adjoin (padicCompletedUnramifiedField p)
        ({padicCompletedUnitParameterRoot p n a} :
          Set (padicCompletedLevelField p n)) =
      ⊤ := by
  have hall :
      Algebra.adjoin (padicCompletedUnramifiedField p)
          ((padicCompletedPrimitivePolynomial p n).rootSet
            (padicCompletedLevelField p n) :
            Set (padicCompletedLevelField p n)) ≤
        Algebra.adjoin (padicCompletedUnramifiedField p)
          ({padicCompletedUnitParameterRoot p n a} :
            Set (padicCompletedLevelField p n)) :=
    Algebra.adjoin_le
      (padicCompletedPrimitiveRootSet_subset_adjoin_parameter p n a)
  rw [padicCompletedPrimitivePolynomial_adjoin_rootSet] at hall
  exact top_unique hall

/-- Every direct completed standard unit translate generates the completed
splitting field over the completed maximal-unramified base. -/
theorem
    padicCompletedStandardPrimitivePointUnitAction_adjoin_eq_top
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    Algebra.adjoin (padicCompletedUnramifiedField p)
        ({((padicCompletedStandardPrimitivePointUnitAction p n u :
              (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n)} :
          Set (padicCompletedLevelField p n)) =
      ⊤ := by
  let y : padicCompletedLevelField p n :=
    ((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n)
  let yroot :
      (padicCompletedPrimitivePolynomial p n).rootSet
        (padicCompletedLevelField p n) :=
    ⟨y, Polynomial.mem_rootSet.mpr
      ⟨(padicCompletedPrimitivePolynomial_monic p n).ne_zero,
        by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]
          exact
            padicCompletedStandardPrimitivePointUnitAction_isRoot
              p n u⟩⟩
  obtain ⟨a, ha⟩ :=
    (padicCompletedUnitParameterRootSet_bijective p n).surjective yroot
  have hay :
      padicCompletedUnitParameterRoot p n a = y :=
    congrArg Subtype.val ha
  change
    Algebra.adjoin (padicCompletedUnramifiedField p)
        ({y} : Set (padicCompletedLevelField p n)) =
      ⊤
  rw [← hay]
  exact padicCompletedUnitParameterRoot_adjoin_eq_top p n a

/-- The chosen completed primitive root generates the completed splitting
field. -/
theorem padicCompletedPrimitiveRoot_adjoin_eq_top
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra.adjoin (padicCompletedUnramifiedField p)
        ({padicCompletedPrimitiveRoot p n} :
          Set (padicCompletedLevelField p n)) =
      ⊤ := by
  simpa using
    (padicCompletedUnitParameterRoot_adjoin_eq_top p n
      (1 : standardLubinTateUnitParameter (padicLocalField p) n))

/-- The completed primitive polynomial is the minimal polynomial of the
chosen completed root. -/
theorem padicCompletedPrimitiveRoot_minpoly
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    minpoly (padicCompletedUnramifiedField p)
        (padicCompletedPrimitiveRoot p n) =
      padicCompletedPrimitivePolynomial p n := by
  have hroot :
      Polynomial.aeval (padicCompletedPrimitiveRoot p n)
          (padicCompletedPrimitivePolynomial p n) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact padicCompletedPrimitiveRoot_isRoot p n
  have hmin :=
    minpoly.eq_of_irreducible
      (padicCompletedPrimitivePolynomial_irreducible p n) hroot
  rw [(padicCompletedPrimitivePolynomial_monic p n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

/-- The chosen primitive root is integral over the completed-unramified
field. -/
theorem padicCompletedPrimitiveRoot_isIntegral_over_completedUnramified
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsIntegral (padicCompletedUnramifiedField p)
      (padicCompletedPrimitiveRoot p n) := by
  refine
    ⟨padicCompletedPrimitivePolynomial p n,
      padicCompletedPrimitivePolynomial_monic p n, ?_⟩
  have hroot := padicCompletedPrimitiveRoot_isRoot p n
  simpa [Polynomial.IsRoot, Polynomial.aeval_def,
    Polynomial.eval_map, Polynomial.eval₂_map] using hroot

/-- The power basis of the completed level generated by the chosen
primitive root. -/
noncomputable def padicCompletedPrimitivePowerBasis
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerBasis (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
  PowerBasis.ofAdjoinEqTop
    (padicCompletedPrimitiveRoot_isIntegral_over_completedUnramified p n)
    (padicCompletedPrimitiveRoot_adjoin_eq_top p n)

/-- The generator of the completed primitive power basis is the chosen
completed root. -/
@[simp]
theorem padicCompletedPrimitivePowerBasis_gen
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePowerBasis p n).gen =
      padicCompletedPrimitiveRoot p n :=
  PowerBasis.ofAdjoinEqTop_gen _ _

/-- Every parameter root is integral over the completed-unramified base. -/
theorem padicCompletedUnitParameterRoot_isIntegral
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    IsIntegral (padicCompletedUnramifiedField p)
      (padicCompletedUnitParameterRoot p n a) := by
  refine
    ⟨padicCompletedPrimitivePolynomial p n,
      padicCompletedPrimitivePolynomial_monic p n, ?_⟩
  have hroot := padicCompletedUnitParameterRoot_isRoot p n a
  simpa [Polynomial.IsRoot, Polynomial.aeval_def,
    Polynomial.eval_map, Polynomial.eval₂_map] using hroot

/-- The power basis of the completed level generated by a prescribed finite
unit parameter. -/
noncomputable def padicCompletedUnitParameterPowerBasis
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    PowerBasis (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
  PowerBasis.ofAdjoinEqTop
    (padicCompletedUnitParameterRoot_isIntegral p n a)
    (padicCompletedUnitParameterRoot_adjoin_eq_top p n a)

/-- The generator of a completed unit-parameter power basis is the
corresponding completed root. -/
@[simp]
theorem padicCompletedUnitParameterPowerBasis_gen
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    (padicCompletedUnitParameterPowerBasis p n a).gen =
      padicCompletedUnitParameterRoot p n a :=
  PowerBasis.ofAdjoinEqTop_gen _ _

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedFrobeniusLift
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Frobenius lifts on completed p-adic Lubin--Tate levels

Arithmetic Frobenius on the completed maximal-unramified p-adic field fixes
the standard primitive Lubin--Tate polynomial, since that polynomial descends
to `ℚ_[p]`.  Using the completed primitive power basis, it therefore extends
to a semilinear automorphism of every completed level.  A finite unit
parameter prescribes the image of the primitive root.

The construction is an actual field automorphism.  Surjectivity follows from
the theorem that every completed unit-parameter root generates the completed
level.
-/

noncomputable section

open scoped Polynomial

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

/-- The ordinary completed-base algebra structure on a completed level,
named so it can coexist with the Frobenius-twisted structure. -/
@[reducible]
noncomputable def padicCompletedLevelOriginalAlgebra
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
  inferInstance

/-- The codomain algebra structure whose scalar map is arithmetic
Frobenius followed by the ordinary scalar inclusion. -/
@[reducible]
noncomputable def padicCompletedLevelFrobeniusAlgebra
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
  RingHom.toAlgebra
    ((algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)).comp
      (padicCompletedUnramifiedFrobenius p).toAlgHom.toRingHom)

/-- The twisted level algebra map applies completed Frobenius before scalar
extension. -/
theorem padicCompletedLevelFrobeniusAlgebra_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : padicCompletedUnramifiedField p) :
    @algebraMap
        (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        _ _ (padicCompletedLevelFrobeniusAlgebra p n) a =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (padicCompletedUnramifiedFrobenius p a) :=
  rfl

/-- Arithmetic Frobenius fixes the completed primitive polynomial because
its coefficients descend to `ℚ_[p]`. -/
theorem padicCompletedPrimitivePolynomial_frobenius
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedPrimitivePolynomial p n).map
        (padicCompletedUnramifiedFrobenius p).toAlgHom.toRingHom =
      padicCompletedPrimitivePolynomial p n := by
  unfold padicCompletedPrimitivePolynomial
  have hcomp :
      ((padicCompletedUnramifiedFrobenius p).toAlgHom.toRingHom).comp
          (algebraMap ℚ_[p] (padicCompletedUnramifiedField p)) =
        algebraMap ℚ_[p] (padicCompletedUnramifiedField p) := by
    apply RingHom.ext
    intro a
    exact (padicCompletedUnramifiedFrobenius p).commutes a
  rw [Polynomial.map_map, hcomp]

/-- A completed unit-parameter root annihilates the primitive minimal
polynomial for the Frobenius-twisted codomain algebra structure. -/
theorem padicCompletedUnitParameterRoot_aeval_minpoly_frobenius
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    @Polynomial.aeval
        (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        _ _ (padicCompletedLevelFrobeniusAlgebra p n)
        (padicCompletedUnitParameterRoot p n a)
        (minpoly (padicCompletedUnramifiedField p)
          (padicCompletedPrimitiveRoot p n)) =
      0 := by
  rw [padicCompletedPrimitiveRoot_minpoly]
  change Polynomial.eval₂
      ((algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)).comp
        (padicCompletedUnramifiedFrobenius p).toAlgHom.toRingHom)
      (padicCompletedUnitParameterRoot p n a)
      (padicCompletedPrimitivePolynomial p n) = 0
  rw [← Polynomial.eval₂_map,
    padicCompletedPrimitivePolynomial_frobenius]
  rw [← Polynomial.eval_map]
  exact padicCompletedUnitParameterRoot_isRoot p n a

/-- The semilinear algebra homomorphism extending arithmetic Frobenius and
sending the chosen primitive root to the prescribed unit-parameter root. -/
noncomputable def padicCompletedFrobeniusLiftAlgHom
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    @AlgHom
      (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n)
      (padicCompletedLevelField p n)
      _ _ _
      (padicCompletedLevelOriginalAlgebra p n)
      (padicCompletedLevelFrobeniusAlgebra p n) :=
  @PowerBasis.lift
    (padicCompletedLevelField p n) _
    (padicCompletedUnramifiedField p) _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelField p n) _
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedPrimitivePowerBasis p n)
    (padicCompletedUnitParameterRoot p n a) (by
      rw [padicCompletedPrimitivePowerBasis_gen]
      exact
        padicCompletedUnitParameterRoot_aeval_minpoly_frobenius p n a)

/-- The semilinear Frobenius homomorphism has the prescribed value on the
primitive root. -/
@[simp]
theorem padicCompletedFrobeniusLiftAlgHom_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedFrobeniusLiftAlgHom p n a
        (padicCompletedPrimitiveRoot p n) =
      padicCompletedUnitParameterRoot p n a := by
  change padicCompletedFrobeniusLiftAlgHom p n a
      (padicCompletedPrimitivePowerBasis p n).gen = _
  exact @PowerBasis.lift_gen
    (padicCompletedLevelField p n) _
    (padicCompletedUnramifiedField p) _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelField p n) _
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedPrimitivePowerBasis p n)
    (padicCompletedUnitParameterRoot p n a)
    (padicCompletedUnitParameterRoot_aeval_minpoly_frobenius p n a)

/-- The underlying field homomorphism of the prescribed completed
Frobenius lift. -/
noncomputable def padicCompletedFrobeniusLift
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedLevelField p n →+*
      padicCompletedLevelField p n :=
  @AlgHom.toRingHom
    (padicCompletedUnramifiedField p)
    (padicCompletedLevelField p n)
    (padicCompletedLevelField p n)
    _ _ _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedFrobeniusLiftAlgHom p n a)

/-- A completed Frobenius lift acts on base scalars by arithmetic
Frobenius. -/
@[simp]
theorem padicCompletedFrobeniusLift_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n)
    (b : padicCompletedUnramifiedField p) :
    padicCompletedFrobeniusLift p n a
        (algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) b) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (padicCompletedUnramifiedFrobenius p b) := by
  change padicCompletedFrobeniusLiftAlgHom p n a
      (@algebraMap
        (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        _ _ (padicCompletedLevelOriginalAlgebra p n) b) =
    @algebraMap
      (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n)
      _ _ (padicCompletedLevelFrobeniusAlgebra p n) b
  exact @AlgHom.commutes
    (padicCompletedUnramifiedField p)
    (padicCompletedLevelField p n)
    (padicCompletedLevelField p n)
    _ _ _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedFrobeniusLiftAlgHom p n a) b

/-- A completed Frobenius lift sends the primitive root to its prescribed
unit-parameter transform. -/
@[simp]
theorem padicCompletedFrobeniusLift_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedFrobeniusLift p n a
        (padicCompletedPrimitiveRoot p n) =
      padicCompletedUnitParameterRoot p n a :=
  padicCompletedFrobeniusLiftAlgHom_primitiveRoot p n a

/-- The prescribed completed Frobenius lift is surjective. -/
theorem padicCompletedFrobeniusLift_surjective
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    Function.Surjective (padicCompletedFrobeniusLift p n a) := by
  let E := padicCompletedUnramifiedField p
  let L := padicCompletedLevelField p n
  let σ : L →+* L := padicCompletedFrobeniusLift p n a
  let R : Subring L := σ.range
  have hbase (b : E) : algebraMap E L b ∈ R := by
    refine
      ⟨algebraMap E L
        ((padicCompletedUnramifiedFrobenius p).symm b), ?_⟩
    change σ
        (algebraMap E L
          ((padicCompletedUnramifiedFrobenius p).symm b)) =
      algebraMap E L b
    rw [show σ = padicCompletedFrobeniusLift p n a by rfl,
      padicCompletedFrobeniusLift_algebraMap,
      (padicCompletedUnramifiedFrobenius p).apply_symm_apply]
  let S : Subalgebra E L :=
    { R with
      algebraMap_mem' := hbase }
  have hy : padicCompletedUnitParameterRoot p n a ∈ S := by
    refine ⟨padicCompletedPrimitiveRoot p n, ?_⟩
    exact padicCompletedFrobeniusLift_primitiveRoot p n a
  have hle :
      Algebra.adjoin E
          ({padicCompletedUnitParameterRoot p n a} : Set L) ≤
        S := by
    apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hy
  rw [show Algebra.adjoin E
      ({padicCompletedUnitParameterRoot p n a} : Set L) = ⊤ by
        exact padicCompletedUnitParameterRoot_adjoin_eq_top p n a] at hle
  have hS : S = ⊤ := top_unique hle
  intro z
  have hz : z ∈ S := by rw [hS]; trivial
  exact hz

/-- The actual field automorphism extending arithmetic Frobenius and
having the prescribed action on the completed primitive root. -/
noncomputable def padicCompletedFrobeniusLiftEquiv
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedLevelField p n ≃+*
      padicCompletedLevelField p n :=
  RingEquiv.ofBijective (padicCompletedFrobeniusLift p n a)
    ⟨(padicCompletedFrobeniusLift p n a).injective,
      padicCompletedFrobeniusLift_surjective p n a⟩

/-- The completed Frobenius-lift equivalence acts on base scalars by
arithmetic Frobenius. -/
@[simp]
theorem padicCompletedFrobeniusLiftEquiv_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n)
    (b : padicCompletedUnramifiedField p) :
    padicCompletedFrobeniusLiftEquiv p n a
        (algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) b) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (padicCompletedUnramifiedFrobenius p b) :=
  padicCompletedFrobeniusLift_algebraMap p n a b

/-- The completed Frobenius-lift equivalence has the prescribed value on
the primitive root. -/
@[simp]
theorem padicCompletedFrobeniusLiftEquiv_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : standardLubinTateUnitParameter (padicLocalField p) n) :
    padicCompletedFrobeniusLiftEquiv p n a
        (padicCompletedPrimitiveRoot p n) =
      padicCompletedUnitParameterRoot p n a :=
  padicCompletedFrobeniusLift_primitiveRoot p n a

/-- The direct completed standard unit action annihilates the primitive
minimal polynomial for the Frobenius-twisted codomain structure. -/
theorem
    padicCompletedStandardPrimitivePointUnitAction_aeval_minpoly_frobenius
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    @Polynomial.aeval
        (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        _ _ (padicCompletedLevelFrobeniusAlgebra p n)
        (((padicCompletedStandardPrimitivePointUnitAction p n u :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n))
        (minpoly (padicCompletedUnramifiedField p)
          (padicCompletedPrimitiveRoot p n)) =
      0 := by
  rw [padicCompletedPrimitiveRoot_minpoly]
  change Polynomial.eval₂
      ((algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)).comp
        (padicCompletedUnramifiedFrobenius p).toAlgHom.toRingHom)
      (((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n))
      (padicCompletedPrimitivePolynomial p n) = 0
  rw [← Polynomial.eval₂_map,
    padicCompletedPrimitivePolynomial_frobenius]
  rw [← Polynomial.eval_map]
  exact
    padicCompletedStandardPrimitivePointUnitAction_isRoot p n u

/-- The semilinear algebra homomorphism extending arithmetic Frobenius and
sending the primitive root to its actual completed standard unit action. -/
noncomputable def padicCompletedUnitFrobeniusLiftAlgHom
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    @AlgHom
      (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n)
      (padicCompletedLevelField p n)
      _ _ _
      (padicCompletedLevelOriginalAlgebra p n)
      (padicCompletedLevelFrobeniusAlgebra p n) :=
  @PowerBasis.lift
    (padicCompletedLevelField p n) _
    (padicCompletedUnramifiedField p) _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelField p n) _
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedPrimitivePowerBasis p n)
    (((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n)) (by
      rw [padicCompletedPrimitivePowerBasis_gen]
      exact
        padicCompletedStandardPrimitivePointUnitAction_aeval_minpoly_frobenius
          p n u)

/-- The direct unit-indexed semilinear homomorphism sends the primitive
root to the actual completed standard unit action. -/
@[simp]
theorem padicCompletedUnitFrobeniusLiftAlgHom_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedUnitFrobeniusLiftAlgHom p n u
        (padicCompletedPrimitiveRoot p n) =
      (((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n)) := by
  change padicCompletedUnitFrobeniusLiftAlgHom p n u
      (padicCompletedPrimitivePowerBasis p n).gen = _
  exact @PowerBasis.lift_gen
    (padicCompletedLevelField p n) _
    (padicCompletedUnramifiedField p) _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelField p n) _
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedPrimitivePowerBasis p n)
    (((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n))
    (padicCompletedStandardPrimitivePointUnitAction_aeval_minpoly_frobenius
      p n u)

/-- The underlying field homomorphism of the unit-indexed completed
Frobenius lift. -/
noncomputable def padicCompletedUnitFrobeniusLift
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedLevelField p n →+*
      padicCompletedLevelField p n :=
  @AlgHom.toRingHom
    (padicCompletedUnramifiedField p)
    (padicCompletedLevelField p n)
    (padicCompletedLevelField p n)
    _ _ _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedUnitFrobeniusLiftAlgHom p n u)

/-- The direct unit-indexed completed Frobenius lift acts on base scalars
by arithmetic Frobenius. -/
@[simp]
theorem padicCompletedUnitFrobeniusLift_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (b : padicCompletedUnramifiedField p) :
    padicCompletedUnitFrobeniusLift p n u
        (algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) b) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (padicCompletedUnramifiedFrobenius p b) := by
  change padicCompletedUnitFrobeniusLiftAlgHom p n u
      (@algebraMap
        (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        _ _ (padicCompletedLevelOriginalAlgebra p n) b) =
    @algebraMap
      (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n)
      _ _ (padicCompletedLevelFrobeniusAlgebra p n) b
  exact @AlgHom.commutes
    (padicCompletedUnramifiedField p)
    (padicCompletedLevelField p n)
    (padicCompletedLevelField p n)
    _ _ _
    (padicCompletedLevelOriginalAlgebra p n)
    (padicCompletedLevelFrobeniusAlgebra p n)
    (padicCompletedUnitFrobeniusLiftAlgHom p n u) b

/-- The direct unit-indexed completed Frobenius lift has its prescribed
action on the primitive root. -/
@[simp]
theorem padicCompletedUnitFrobeniusLift_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedUnitFrobeniusLift p n u
        (padicCompletedPrimitiveRoot p n) =
      (((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n)) :=
  padicCompletedUnitFrobeniusLiftAlgHom_primitiveRoot p n u

/-- The direct unit-indexed completed Frobenius lift is surjective. -/
theorem padicCompletedUnitFrobeniusLift_surjective
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    Function.Surjective (padicCompletedUnitFrobeniusLift p n u) := by
  let E := padicCompletedUnramifiedField p
  let L := padicCompletedLevelField p n
  let y : L :=
    ((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) : L)
  let σ : L →+* L := padicCompletedUnitFrobeniusLift p n u
  let R : Subring L := σ.range
  have hbase (b : E) : algebraMap E L b ∈ R := by
    refine
      ⟨algebraMap E L
        ((padicCompletedUnramifiedFrobenius p).symm b), ?_⟩
    change σ
        (algebraMap E L
          ((padicCompletedUnramifiedFrobenius p).symm b)) =
      algebraMap E L b
    rw [show σ = padicCompletedUnitFrobeniusLift p n u by rfl,
      padicCompletedUnitFrobeniusLift_algebraMap,
      (padicCompletedUnramifiedFrobenius p).apply_symm_apply]
  let S : Subalgebra E L :=
    { R with
      algebraMap_mem' := hbase }
  have hy : y ∈ S := by
    refine ⟨padicCompletedPrimitiveRoot p n, ?_⟩
    exact padicCompletedUnitFrobeniusLift_primitiveRoot p n u
  have hle : Algebra.adjoin E ({y} : Set L) ≤ S := by
    apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hy
  rw [show Algebra.adjoin E ({y} : Set L) = ⊤ by
        simpa only [E, L, y] using
          padicCompletedStandardPrimitivePointUnitAction_adjoin_eq_top
            p n u] at hle
  have hS : S = ⊤ := top_unique hle
  intro z
  have hz : z ∈ S := by rw [hS]; trivial
  exact hz

/-- The actual field automorphism extending arithmetic Frobenius and acting
on the primitive root by the direct completed standard unit action. -/
noncomputable def padicCompletedUnitFrobeniusLiftEquiv
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedLevelField p n ≃+*
      padicCompletedLevelField p n :=
  RingEquiv.ofBijective (padicCompletedUnitFrobeniusLift p n u)
    ⟨(padicCompletedUnitFrobeniusLift p n u).injective,
      padicCompletedUnitFrobeniusLift_surjective p n u⟩

/-- The unit-indexed Frobenius-lift equivalence acts on completed base
scalars by arithmetic Frobenius. -/
@[simp]
theorem padicCompletedUnitFrobeniusLiftEquiv_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (b : padicCompletedUnramifiedField p) :
    padicCompletedUnitFrobeniusLiftEquiv p n u
        (algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) b) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (padicCompletedUnramifiedFrobenius p b) :=
  padicCompletedUnitFrobeniusLift_algebraMap p n u b

/-- The unit-indexed Frobenius-lift equivalence acts on the primitive root
by the direct completed standard unit action. -/
@[simp]
theorem padicCompletedUnitFrobeniusLiftEquiv_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedUnitFrobeniusLiftEquiv p n u
        (padicCompletedPrimitiveRoot p n) =
      (((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n)) :=
  padicCompletedUnitFrobeniusLift_primitiveRoot p n u

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedChangedUniformizerPrimitive
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Primitive changed-uniformizer points in the completed p-adic level

For a p-adic valuation-ring unit `u`, the primitive polynomial attached to
the changed uniformizer `u * p` remains Eisenstein after extension to the
completed-unramified Witt valuation ring.  Consequently the genuine theta
value constructed in the standard completed level has the changed
primitive polynomial as its minimal polynomial and generates the whole
completed level over the completed-unramified coefficient field.
-/

noncomputable section

open scoped Polynomial

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField

/-- The integral primitive polynomial for the changed uniformizer `u * p`
over the completed-unramified Witt valuation ring. -/
noncomputable def padicChangedCompletedPrimitivePolynomialInteger
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Polynomial
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring :=
  (standardLubinTatePrimitivePolynomial
      (padicLocalField p)
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).map
    (padicCompletedUnramifiedIntegerMap p)

/-- The field-valued changed primitive polynomial after extension from
`ℚ_[p]` to the completed-unramified fraction field. -/
noncomputable def padicChangedCompletedPrimitivePolynomial
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Polynomial (padicCompletedUnramifiedField p) :=
  (standardLubinTatePrimitivePolynomialOverField
      (padicLocalField p)
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).map
    (algebraMap ℚ_[p] (padicCompletedUnramifiedField p))

/-- Passing the integral changed primitive polynomial to the fraction field
gives the field-valued changed primitive polynomial. -/
theorem padicChangedCompletedPrimitivePolynomialInteger_map
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomialInteger p u n).map
        (algebraMap
          (padicCompletedUnramifiedCompleteDVF p).valuationSubring
          (padicCompletedUnramifiedField p)) =
      padicChangedCompletedPrimitivePolynomial p u n := by
  let O := (padicLocalField p).valuationSubring
  let A := (padicCompletedUnramifiedCompleteDVF p).valuationSubring
  let E := padicCompletedUnramifiedField p
  let πu :=
    standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u
  let Q :=
    standardLubinTatePrimitivePolynomial
      (padicLocalField p) πu n
  have hmaps :
      (algebraMap A E).comp
          (padicCompletedUnramifiedIntegerMap p) =
        (algebraMap ℚ_[p] E).comp (algebraMap O ℚ_[p]) := by
    ext z
    exact padicCompletedUnramifiedIntegerMap_coe p z
  change
    (Q.map (padicCompletedUnramifiedIntegerMap p)).map
        (algebraMap A E) =
      (Q.map (algebraMap O ℚ_[p])).map
        (algebraMap ℚ_[p] E)
  rw [Polynomial.map_map, Polynomial.map_map, hmaps]

/-- The integral changed primitive polynomial is monic. -/
theorem padicChangedCompletedPrimitivePolynomialInteger_monic
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomialInteger p u n).Monic :=
  (standardLubinTatePrimitivePolynomial_monic
    (padicLocalField p)
    (standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).map _

/-- The field-valued changed primitive polynomial is monic. -/
theorem padicChangedCompletedPrimitivePolynomial_monic
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomial p u n).Monic :=
  (standardLubinTatePrimitivePolynomialOverField_monic
    (padicLocalField p)
    (standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).map _

/-- The integral changed primitive polynomial has degree
`(p - 1) * p ^ n`. -/
theorem padicChangedCompletedPrimitivePolynomialInteger_natDegree
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomialInteger p u n).natDegree =
      (p - 1) * p ^ n := by
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  rw [padicChangedCompletedPrimitivePolynomialInteger,
    (standardLubinTatePrimitivePolynomial_monic
      (padicLocalField p)
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).natDegree_map,
    standardLubinTatePrimitivePolynomial_natDegree, hcard]

/-- The changed primitive polynomial has degree `(p - 1) * p ^ n`. -/
theorem padicChangedCompletedPrimitivePolynomial_natDegree
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomial p u n).natDegree =
      (p - 1) * p ^ n := by
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  rw [padicChangedCompletedPrimitivePolynomial,
    (standardLubinTatePrimitivePolynomialOverField_monic
      (padicLocalField p)
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).natDegree_map,
    standardLubinTatePrimitivePolynomialOverField_natDegree, hcard]

/-- The image of the changed uniformizer `u * p` is a uniformizer of the
completed-unramified coefficient field. -/
theorem padicChangedCompletedUniformizer_isUniformizer
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    let π :=
      padicIntEquivValuationSubring p (p : ℤ_[p])
    let πu :=
      standardLubinTateChangedUniformizer
        (padicLocalField p) π u
    (padicCompletedUnramifiedCompleteDVF p).valuation.IsUniformizer
      ((padicCompletedUnramifiedIntegerMap p πu :
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
          padicCompletedUnramifiedField p) := by
  let target := padicCompletedUnramifiedCompleteDVF p
  let π := padicIntEquivValuationSubring p (p : ℤ_[p])
  let πu :=
    standardLubinTateChangedUniformizer
      (padicLocalField p) π u
  let πE : target.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p π
  let uE : target.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p
      (u : (padicLocalField p).valuationSubring)
  have hπ :
      target.valuation.IsUniformizer
        (πE : padicCompletedUnramifiedField p) := by
    simpa only [target, π, πE] using
      padicCompletedUnramifiedIntegerMap_isUniformizer p
  have huE : IsUnit uE :=
    u.isUnit.map (padicCompletedUnramifiedIntegerMap p)
  apply hπ.of_associated
  have hmul : padicCompletedUnramifiedIntegerMap p πu = uE * πE :=
    map_mul (padicCompletedUnramifiedIntegerMap p)
      (u : (padicLocalField p).valuationSubring) π
  exact hmul.symm ▸ (associated_unit_mul_right πE uE huE)

/-- The integral changed primitive polynomial is weakly Eisenstein after
base change to the completed-unramified valuation ring. -/
theorem
    padicChangedCompletedPrimitivePolynomialInteger_isWeaklyEisensteinAt
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomialInteger p u n).IsWeaklyEisensteinAt
      (padicCompletedUnramifiedCompleteDVF p).maximalIdeal := by
  rw [← padicCompletedUnramifiedIntegerMap_map_maximalIdeal p]
  exact
    (standardLubinTatePrimitivePolynomial_isEisensteinAt
      (standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u)
      n).isWeaklyEisensteinAt.map
        (padicCompletedUnramifiedIntegerMap p)

/-- The integral changed primitive polynomial is genuinely Eisenstein over
the completed-unramified valuation ring. -/
theorem padicChangedCompletedPrimitivePolynomialInteger_isEisensteinAt
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedCompletedPrimitivePolynomialInteger p u n).IsEisensteinAt
      (padicCompletedUnramifiedCompleteDVF p).maximalIdeal := by
  let target := padicCompletedUnramifiedCompleteDVF p
  let π := padicIntEquivValuationSubring p (p : ℤ_[p])
  let πu :=
    standardLubinTateChangedUniformizer
      (padicLocalField p) π u
  let πuE : target.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p πu
  have hmonic :
      (padicChangedCompletedPrimitivePolynomialInteger p u n).Monic :=
    padicChangedCompletedPrimitivePolynomialInteger_monic p u n
  refine hmonic.isEisensteinAt_of_mem_of_notMem
    (IsLocalRing.maximalIdeal.isMaximal target.valuationSubring).ne_top
    ?_ ?_
  · intro i hi
    exact
      (padicChangedCompletedPrimitivePolynomialInteger_isWeaklyEisensteinAt
        p u n).mem hi
  · have hπu :
        target.valuation.IsUniformizer
          (πuE : padicCompletedUnramifiedField p) := by
      simpa only [target, π, πu, πuE] using
        padicChangedCompletedUniformizer_isUniformizer p u
    have hnotMem :
        πuE ∉ target.maximalIdeal ^ 2 :=
      target.uniformizer_not_mem_maximalIdeal_sq hπu
    simpa only [padicChangedCompletedPrimitivePolynomialInteger,
      Polynomial.coeff_map,
      standardLubinTatePrimitivePolynomial_coeff_zero,
      π, πu, πuE] using hnotMem

/-- The integral changed primitive polynomial is irreducible. -/
theorem padicChangedCompletedPrimitivePolynomialInteger_irreducible
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Irreducible
      (padicChangedCompletedPrimitivePolynomialInteger p u n) := by
  apply
    (padicChangedCompletedPrimitivePolynomialInteger_isEisensteinAt
      p u n).irreducible
      (IsLocalRing.maximalIdeal.isMaximal
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring).isPrime
      (padicChangedCompletedPrimitivePolynomialInteger_monic
        p u n).isPrimitive
  rw [padicChangedCompletedPrimitivePolynomialInteger_natDegree]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
    (Nat.pow_pos (Fact.out : p.Prime).pos)

/-- The changed primitive polynomial remains irreducible over the completed
maximal-unramified fraction field. -/
theorem padicChangedCompletedPrimitivePolynomial_irreducible
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Irreducible (padicChangedCompletedPrimitivePolynomial p u n) := by
  have hmap :
      Irreducible
        ((padicChangedCompletedPrimitivePolynomialInteger p u n).map
          (algebraMap
            (padicCompletedUnramifiedCompleteDVF p).valuationSubring
            (padicCompletedUnramifiedField p))) := by
    have hmonic :=
      padicChangedCompletedPrimitivePolynomialInteger_monic p u n
    exact hmonic.irreducible_iff_irreducible_map_fraction_map.mp
        (padicChangedCompletedPrimitivePolynomialInteger_irreducible
          p u n)
  rwa [padicChangedCompletedPrimitivePolynomialInteger_map] at hmap

/-- The theta value is a root of the named changed primitive polynomial
over the completed-unramified field. -/
theorem padicChangedUniformizerThetaValue_isRoot_completedPrimitivePolynomial
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    ((padicChangedCompletedPrimitivePolynomial p u n).map
      (algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n))).IsRoot
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) := by
  simpa only [padicChangedCompletedPrimitivePolynomial,
    Polynomial.map_map,
    IsScalarTower.algebraMap_eq ℚ_[p]
      (padicCompletedUnramifiedField p) (padicCompletedLevelField p n)]
    using
    padicChangedUniformizerThetaValue_field_isRoot p u n

/-- The theta value is integral over the completed-unramified field. -/
theorem padicChangedUniformizerThetaValue_isIntegral_completedBase
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsIntegral (padicCompletedUnramifiedField p)
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) := by
  refine
    ⟨padicChangedCompletedPrimitivePolynomial p u n,
      padicChangedCompletedPrimitivePolynomial_monic p u n, ?_⟩
  rw [← Polynomial.eval_map]
  exact
    padicChangedUniformizerThetaValue_isRoot_completedPrimitivePolynomial
      p u n

/-- The minimal polynomial of the theta value over the completed-unramified
field is the genuine changed primitive polynomial. -/
theorem padicChangedUniformizerThetaValue_minpoly_completedBase
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    minpoly (padicCompletedUnramifiedField p)
        ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n) =
      padicChangedCompletedPrimitivePolynomial p u n := by
  have hroot :
      Polynomial.aeval
          ((padicChangedUniformizerThetaValue p u n :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
              padicCompletedLevelField p n)
          (padicChangedCompletedPrimitivePolynomial p u n) =
        0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact
      padicChangedUniformizerThetaValue_isRoot_completedPrimitivePolynomial
        p u n
  have hmin :=
    minpoly.eq_of_irreducible
      (padicChangedCompletedPrimitivePolynomial_irreducible p u n)
      hroot
  rw [(padicChangedCompletedPrimitivePolynomial_monic
    p u n).leadingCoeff, inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

/-- The fixed theta point generates the entire standard completed level
over the completed-unramified coefficient field. -/
theorem padicChangedUniformizerThetaValue_adjoin_completedBase_eq_top
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IntermediateField.adjoin
        (padicCompletedUnramifiedField p)
        ({((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n)} :
          Set (padicCompletedLevelField p n)) =
      ⊤ := by
  apply
    (Field.primitive_element_iff_minpoly_natDegree_eq
      (padicCompletedUnramifiedField p)
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n)).2
  rw [padicChangedUniformizerThetaValue_minpoly_completedBase,
    padicChangedCompletedPrimitivePolynomial_natDegree]
  let pb := padicCompletedPrimitivePowerBasis p n
  calc
    (p - 1) * p ^ n =
        (padicCompletedPrimitivePolynomial p n).natDegree :=
      (padicCompletedPrimitivePolynomial_natDegree p n).symm
    _ =
        (minpoly (padicCompletedUnramifiedField p) pb.gen).natDegree := by
      rw [show pb.gen = padicCompletedPrimitiveRoot p n by
        exact padicCompletedPrimitivePowerBasis_gen p n]
      rw [padicCompletedPrimitiveRoot_minpoly]
    _ = pb.dim := pb.natDegree_minpoly
    _ =
        Module.finrank (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) :=
      pb.finrank.symm

/-- The theta value supplies a power basis of the completed standard level
over the completed-unramified field. -/
noncomputable def padicChangedUniformizerThetaPowerBasis
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    PowerBasis (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) := by
  apply PowerBasis.ofAdjoinEqTop
    (padicChangedUniformizerThetaValue_isIntegral_completedBase p u n)
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (padicChangedUniformizerThetaValue_isIntegral_completedBase
        p u n).isAlgebraic,
    padicChangedUniformizerThetaValue_adjoin_completedBase_eq_top,
    IntermediateField.top_toSubalgebra]

/-- The generator of the theta power basis is the genuine evaluated theta
value. -/
@[simp]
theorem padicChangedUniformizerThetaPowerBasis_gen
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicChangedUniformizerThetaPowerBasis p u n).gen =
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) :=
  PowerBasis.ofAdjoinEqTop_gen _ _

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedFrobeniusEvaluation
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Semilinear evaluation for completed p-adic Frobenius lifts

The completed unit-indexed Frobenius lift preserves the actual integral
closure valuation ring.  Its restriction is continuous for the maximal-
ideal adic topology and transports convergent Witt-coefficient power-series
evaluation by Witt Frobenius on coefficients.

Applying this to the standard-to-multiplicative comparison identifies the
image of the genuine completed multiplicative primitive point with its
actual multiplicative unit translate.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField

 noncomputable local instance (priority := 50)
    padicCompletedFrobeniusEvaluationWittUniformSpace
    (p : ℕ) [Fact p.Prime] :
    UniformSpace (padicCompletedUnramifiedWittRing p) :=
  ⊥

 noncomputable local instance
    padicCompletedFrobeniusEvaluationTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

 noncomputable local instance
    padicCompletedFrobeniusEvaluationTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

 noncomputable local instance
    padicCompletedFrobeniusEvaluationTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

/-- Arithmetic Frobenius restricted to the valuation ring of the completed
maximal-unramified p-adic field. -/
noncomputable def padicCompletedUnramifiedFrobeniusIntegerEquiv
    (p : ℕ) [Fact p.Prime] :
    (padicCompletedUnramifiedCompleteDVF p).valuationSubring ≃+*
      (padicCompletedUnramifiedCompleteDVF p).valuationSubring where
  toFun x :=
    ⟨padicCompletedUnramifiedFrobenius p
        (x : padicCompletedUnramifiedField p), by
      change
        padicCompletedUnramifiedValuation p
            (padicCompletedUnramifiedFrobenius p
              (x : padicCompletedUnramifiedField p)) ≤ 1
      rw [padicCompletedUnramifiedFrobenius_valuation]
      exact x.property⟩
  invFun x :=
    ⟨(padicCompletedUnramifiedFrobenius p).symm
        (x : padicCompletedUnramifiedField p), by
      change
        padicCompletedUnramifiedValuation p
            ((padicCompletedUnramifiedFrobenius p).symm
              (x : padicCompletedUnramifiedField p)) ≤ 1
      rw [← padicCompletedUnramifiedFrobenius_valuation p
          ((padicCompletedUnramifiedFrobenius p).symm
            (x : padicCompletedUnramifiedField p)),
        (padicCompletedUnramifiedFrobenius p).apply_symm_apply]
      exact x.property⟩
  left_inv x := by
    apply Subtype.ext
    exact (padicCompletedUnramifiedFrobenius p).symm_apply_apply x
  right_inv x := by
    apply Subtype.ext
    exact (padicCompletedUnramifiedFrobenius p).apply_symm_apply x
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul (padicCompletedUnramifiedFrobenius p)
      (x : padicCompletedUnramifiedField p)
      (y : padicCompletedUnramifiedField p)
  map_add' x y := by
    apply Subtype.ext
    exact map_add (padicCompletedUnramifiedFrobenius p)
      (x : padicCompletedUnramifiedField p)
      (y : padicCompletedUnramifiedField p)

/-- Coercion of the integral Frobenius restriction agrees with arithmetic
Frobenius on the completed-unramified fraction field. -/
@[simp]
theorem padicCompletedUnramifiedFrobeniusIntegerEquiv_coe
    (p : ℕ) [Fact p.Prime]
    (x : (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
    ((padicCompletedUnramifiedFrobeniusIntegerEquiv p x :
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
      padicCompletedUnramifiedField p) =
      padicCompletedUnramifiedFrobenius p
        (x : padicCompletedUnramifiedField p) :=
  rfl

/-- Coercion of the inverse integral Frobenius restriction agrees with
inverse arithmetic Frobenius on the fraction field. -/
@[simp]
theorem padicCompletedUnramifiedFrobeniusIntegerEquiv_symm_coe
    (p : ℕ) [Fact p.Prime]
    (x : (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
    (((padicCompletedUnramifiedFrobeniusIntegerEquiv p).symm x :
        (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
      padicCompletedUnramifiedField p) =
      (padicCompletedUnramifiedFrobenius p).symm
        (x : padicCompletedUnramifiedField p) :=
  rfl

/-- The inverse of a unit-indexed completed Frobenius lift acts on base
scalars through inverse arithmetic Frobenius. -/
@[simp]
theorem padicCompletedUnitFrobeniusLiftEquiv_symm_algebraMap
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (b : padicCompletedUnramifiedField p) :
    (padicCompletedUnitFrobeniusLiftEquiv p n u).symm
        (algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) b) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        ((padicCompletedUnramifiedFrobenius p).symm b) := by
  apply (padicCompletedUnitFrobeniusLiftEquiv p n u).injective
  rw [(padicCompletedUnitFrobeniusLiftEquiv p n u).apply_symm_apply,
    padicCompletedUnitFrobeniusLiftEquiv_algebraMap,
    (padicCompletedUnramifiedFrobenius p).apply_symm_apply]

/-- A unit-indexed completed Frobenius lift carries every element of the
selected completed-level valuation ring back into that valuation ring. -/
theorem padicCompletedUnitFrobeniusLiftEquiv_mem_valuationSubring
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : padicCompletedLevelField p n)
    (hx :
      x ∈ (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring) :
    padicCompletedUnitFrobeniusLiftEquiv p n u x ∈
      (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let E := padicCompletedUnramifiedField p
  let L := padicCompletedLevelField p n
  let φ :
      base.valuationSubring ≃+* base.valuationSubring :=
    padicCompletedUnramifiedFrobeniusIntegerEquiv p
  let σ : L ≃+* L :=
    padicCompletedUnitFrobeniusLiftEquiv p n u
  let : IsIntegralClosure target.valuationSubring
      base.valuationSubring L :=
    padicCompletedLevelCompleteDVF_isIntegralClosure p n
  have hxIntegral : IsIntegral base.valuationSubring x :=
    (IsIntegralClosure.isIntegral_iff
      (A := target.valuationSubring)
      (R := base.valuationSubring)
      (B := L)).2 ⟨⟨x, hx⟩, rfl⟩
  have hcomp :
      (algebraMap base.valuationSubring L).comp φ.toRingHom =
        σ.toRingHom.comp (algebraMap base.valuationSubring L) := by
    apply RingHom.ext
    intro b
    change
      algebraMap E L ((φ b : base.valuationSubring) : E) =
        σ (algebraMap E L (b : E))
    rw [show φ = padicCompletedUnramifiedFrobeniusIntegerEquiv p by rfl,
      padicCompletedUnramifiedFrobeniusIntegerEquiv_coe,
      show σ = padicCompletedUnitFrobeniusLiftEquiv p n u by rfl,
      padicCompletedUnitFrobeniusLiftEquiv_algebraMap]
  have hσIntegral : IsIntegral base.valuationSubring (σ x) :=
    IsIntegral.map_of_comp_eq φ.toRingHom σ.toRingHom hcomp hxIntegral
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A := target.valuationSubring)
        (R := base.valuationSubring)
        (B := L)).1 hσIntegral with
    ⟨z, hz⟩
  change target.valuation (σ x) ≤ 1
  rw [← hz]
  exact z.property

/-- The inverse of a unit-indexed completed Frobenius lift also preserves
the selected completed-level valuation ring. -/
theorem padicCompletedUnitFrobeniusLiftEquiv_symm_mem_valuationSubring
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : padicCompletedLevelField p n)
    (hx :
      x ∈ (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring) :
    (padicCompletedUnitFrobeniusLiftEquiv p n u).symm x ∈
      (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let E := padicCompletedUnramifiedField p
  let L := padicCompletedLevelField p n
  let φ :
      base.valuationSubring ≃+* base.valuationSubring :=
    (padicCompletedUnramifiedFrobeniusIntegerEquiv p).symm
  let σ : L ≃+* L :=
    (padicCompletedUnitFrobeniusLiftEquiv p n u).symm
  let : IsIntegralClosure target.valuationSubring
      base.valuationSubring L :=
    padicCompletedLevelCompleteDVF_isIntegralClosure p n
  have hxIntegral : IsIntegral base.valuationSubring x :=
    (IsIntegralClosure.isIntegral_iff
      (A := target.valuationSubring)
      (R := base.valuationSubring)
      (B := L)).2 ⟨⟨x, hx⟩, rfl⟩
  have hcomp :
      (algebraMap base.valuationSubring L).comp φ.toRingHom =
        σ.toRingHom.comp (algebraMap base.valuationSubring L) := by
    apply RingHom.ext
    intro b
    change
      algebraMap E L ((φ b : base.valuationSubring) : E) =
        σ (algebraMap E L (b : E))
    rw [show φ =
        (padicCompletedUnramifiedFrobeniusIntegerEquiv p).symm by rfl,
      padicCompletedUnramifiedFrobeniusIntegerEquiv_symm_coe,
      show σ =
        (padicCompletedUnitFrobeniusLiftEquiv p n u).symm by rfl,
      padicCompletedUnitFrobeniusLiftEquiv_symm_algebraMap]
  have hσIntegral : IsIntegral base.valuationSubring (σ x) :=
    IsIntegral.map_of_comp_eq φ.toRingHom σ.toRingHom hcomp hxIntegral
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A := target.valuationSubring)
        (R := base.valuationSubring)
        (B := L)).1 hσIntegral with
    ⟨z, hz⟩
  change target.valuation (σ x) ≤ 1
  rw [← hz]
  exact z.property

/-- Membership in the selected completed-level valuation ring is invariant
under every unit-indexed completed Frobenius lift. -/
theorem padicCompletedUnitFrobeniusLiftEquiv_mem_valuationSubring_iff
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : padicCompletedLevelField p n) :
    x ∈ (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring ↔
      padicCompletedUnitFrobeniusLiftEquiv p n u x ∈
        (padicCompletedLevelCompleteDVF p n).valuation.valuationSubring := by
  constructor
  · exact padicCompletedUnitFrobeniusLiftEquiv_mem_valuationSubring p n u x
  · intro hx
    have hback :=
      padicCompletedUnitFrobeniusLiftEquiv_symm_mem_valuationSubring
        p n u
        (padicCompletedUnitFrobeniusLiftEquiv p n u x) hx
    simpa using hback

/-- The actual valuation-ring automorphism induced by a unit-indexed
completed Frobenius lift. -/
noncomputable def padicCompletedUnitFrobeniusIntegerEquiv
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring ≃+*
      (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  higherPrincipalUnitGroup.valuationSubringRingEquivOfPreserves
    (padicCompletedLevelCompleteDVF p n)
    (padicCompletedUnitFrobeniusLiftEquiv p n u)
    (padicCompletedUnitFrobeniusLiftEquiv_mem_valuationSubring_iff
      p n u)

/-- Coercion of the integral completed Frobenius restriction agrees with
the ambient field automorphism. -/
@[simp]
theorem padicCompletedUnitFrobeniusIntegerEquiv_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring) :
    ((padicCompletedUnitFrobeniusIntegerEquiv p n u x :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
      padicCompletedUnitFrobeniusLiftEquiv p n u
        (x : padicCompletedLevelField p n) :=
  rfl

/-- Coercion of the inverse integral completed Frobenius restriction agrees
with the inverse ambient field automorphism. -/
@[simp]
theorem padicCompletedUnitFrobeniusIntegerEquiv_symm_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring) :
    (((padicCompletedUnitFrobeniusIntegerEquiv p n u).symm x :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
      (padicCompletedUnitFrobeniusLiftEquiv p n u).symm
        (x : padicCompletedLevelField p n) := by
  apply (padicCompletedUnitFrobeniusLiftEquiv p n u).injective
  rw [(padicCompletedUnitFrobeniusLiftEquiv p n u).apply_symm_apply]
  simpa using
    (padicCompletedUnitFrobeniusIntegerEquiv_coe
      p n u
      ((padicCompletedUnitFrobeniusIntegerEquiv p n u).symm x)).symm

/-- The integral completed Frobenius restriction is continuous for the
maximal-ideal adic topology. -/
theorem padicCompletedUnitFrobeniusIntegerEquiv_continuous
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    Continuous (padicCompletedUnitFrobeniusIntegerEquiv p n u) := by
  let target := padicCompletedLevelCompleteDVF p n
  let σ : padicCompletedLevelField p n ≃+*
      padicCompletedLevelField p n :=
    padicCompletedUnitFrobeniusLiftEquiv p n u
  let hpreserve :
      ∀ x : padicCompletedLevelField p n,
        x ∈ target.valuation.valuationSubring ↔
          σ x ∈ target.valuation.valuationSubring :=
    padicCompletedUnitFrobeniusLiftEquiv_mem_valuationSubring_iff p n u
  let r : target.valuationSubring ≃+* target.valuationSubring :=
    padicCompletedUnitFrobeniusIntegerEquiv p n u
  apply continuous_of_continuousAt_zero r
  rw [ContinuousAt, map_zero]
  have hadic : IsAdic target.maximalIdeal := rfl
  apply (hadic.hasBasis_nhds_zero.tendsto_right_iff).2
  intro m _
  apply (hadic.hasBasis_nhds_zero.mem_iff).2
  refine ⟨m, trivial, ?_⟩
  intro x hx
  exact
    (higherPrincipalUnitGroup.valuationSubringRingEquivOfPreserves_mem_maximalIdeal_pow_iff
        target σ hpreserve m x).2 hx

/-- The integral completed Frobenius restriction transports the canonical
Witt coefficient map by Witt-vector Frobenius. -/
theorem padicCompletedUnitFrobeniusIntegerEquiv_wittCoefficientHom
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (a : padicCompletedUnramifiedWittRing p) :
    padicCompletedUnitFrobeniusIntegerEquiv p n u
        (padicCompletedLevelWittCoefficientHom p n a) =
      padicCompletedLevelWittCoefficientHom p n
        (WittVector.frobenius a) := by
  apply Subtype.ext
  change
    padicCompletedUnitFrobeniusLiftEquiv p n u
        (((padicCompletedLevelWittCoefficientHom p n a :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n)) =
      (((padicCompletedLevelWittCoefficientHom p n
            (WittVector.frobenius a) :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n))
  rw [padicCompletedLevelWittCoefficientHom_apply,
    padicCompletedUnitFrobeniusLiftEquiv_algebraMap,
    padicCompletedUnramifiedFrobenius_algebraMap_witt,
    padicCompletedLevelWittCoefficientHom_apply]

private theorem padicCompletedHasEval_map_continuous
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (r :
      (padicCompletedLevelCompleteDVF p n).valuationSubring →+*
        (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hr : Continuous r)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    PowerSeries.HasEval (r x) :=
  hx.map hr

/-- A convergent completed-level evaluation point remains convergent after
applying the integral completed Frobenius restriction. -/
theorem padicCompletedUnitFrobeniusIntegerEquiv_hasEval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    PowerSeries.HasEval
      (padicCompletedUnitFrobeniusIntegerEquiv p n u x) := by
  exact
    padicCompletedHasEval_map_continuous p n
      (padicCompletedUnitFrobeniusIntegerEquiv p n u).toRingHom
      (padicCompletedUnitFrobeniusIntegerEquiv_continuous p n u) x hx

/-- Convergent completed-level evaluation is semilinear for every
unit-indexed completed Frobenius lift: the point is acted on by the
integral lift and coefficients by Witt Frobenius. -/
theorem padicCompletedUnitFrobeniusIntegerEquiv_evaluation
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (f : PowerSeries (padicCompletedUnramifiedWittRing p)) :
    padicCompletedUnitFrobeniusIntegerEquiv p n u
        (padicCompletedLevelPowerSeriesEval p n x hx f) =
      padicCompletedLevelPowerSeriesEval p n
        (padicCompletedUnitFrobeniusIntegerEquiv p n u x)
        (padicCompletedUnitFrobeniusIntegerEquiv_hasEval p n u x hx)
        (PowerSeries.map WittVector.frobenius f) := by
  have hsource : HasSum
      (fun m : ℕ =>
        padicCompletedLevelWittCoefficientHom p n
            (PowerSeries.coeff m f) * x ^ m)
      (padicCompletedLevelPowerSeriesEval p n x hx f) := by
    rw [padicCompletedLevelPowerSeriesEval,
      PowerSeries.coe_eval₂Hom]
    exact PowerSeries.hasSum_eval₂
      (padicCompletedLevelWittCoefficientHom_continuous p n)
      hx f
  have hmapped := hsource.map
    (padicCompletedUnitFrobeniusIntegerEquiv p n u)
    (padicCompletedUnitFrobeniusIntegerEquiv_continuous p n u)
  have hmapped' : HasSum
      (fun m : ℕ =>
        padicCompletedLevelWittCoefficientHom p n
            (PowerSeries.coeff m
              (PowerSeries.map WittVector.frobenius f)) *
          (padicCompletedUnitFrobeniusIntegerEquiv p n u x) ^ m)
      (padicCompletedUnitFrobeniusIntegerEquiv p n u
        (padicCompletedLevelPowerSeriesEval p n x hx f)) := by
    convert hmapped using 1
    funext m
    simp only [Function.comp_apply, map_mul, map_pow,
      PowerSeries.coeff_map,
      padicCompletedUnitFrobeniusIntegerEquiv_wittCoefficientHom]
  apply HasSum.unique hmapped'
  rw [padicCompletedLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂
    (padicCompletedLevelWittCoefficientHom_continuous p n)
    (padicCompletedUnitFrobeniusIntegerEquiv_hasEval p n u x hx)
    (PowerSeries.map WittVector.frobenius f)

/-- The integral completed Frobenius restriction sends the chosen
primitive point to its actual completed standard unit translate. -/
@[simp]
theorem padicCompletedUnitFrobeniusIntegerEquiv_primitiveRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedUnitFrobeniusIntegerEquiv p n u
        (padicCompletedPrimitiveRootInteger p n) =
      padicCompletedStandardPrimitivePointUnitAction p n u := by
  apply Subtype.ext
  change
    padicCompletedUnitFrobeniusLiftEquiv p n u
        (padicCompletedPrimitiveRoot p n) =
      (((padicCompletedStandardPrimitivePointUnitAction p n u :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n))
  exact padicCompletedUnitFrobeniusLiftEquiv_primitiveRoot p n u

/-- The integral completed Frobenius restriction sends the genuine
multiplicative primitive point to its actual multiplicative unit
translate. -/
theorem
    padicCompletedUnitFrobeniusIntegerEquiv_multiplicativePrimitivePoint
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedUnitFrobeniusIntegerEquiv p n u
        (padicCompletedMultiplicativePrimitivePoint p n) =
      padicCompletedMultiplicativePrimitivePointUnitAction p u n := by
  let lambda := padicCompletedPrimitiveRootInteger p n
  let hlambda := padicCompletedPrimitiveRootInteger_hasEval p n
  let H := padicCompletedStandardToMultiplicativeIntertwiner p
  let r :=
    padicCompletedUnitFrobeniusIntegerEquiv p n u
  have hpoint :
      r lambda =
        padicCompletedStandardPrimitivePointUnitAction p n u := by
    simpa only [r, lambda] using
      padicCompletedUnitFrobeniusIntegerEquiv_primitiveRoot p n u
  calc
    r (padicCompletedMultiplicativePrimitivePoint p n) =
        padicCompletedLevelPowerSeriesEval p n
          (r lambda)
          (padicCompletedUnitFrobeniusIntegerEquiv_hasEval
            p n u lambda hlambda)
          (PowerSeries.map WittVector.frobenius H) := by
      simpa only [r, lambda, hlambda, H,
        padicCompletedMultiplicativePrimitivePoint] using
        (padicCompletedUnitFrobeniusIntegerEquiv_evaluation
          p n u lambda hlambda H)
    _ =
        padicCompletedLevelPowerSeriesEval p n
          (padicCompletedStandardPrimitivePointUnitAction p n u)
          (padicCompletedStandardPrimitivePointUnitAction_hasEval p n u)
          H := by
      rw [padicCompletedStandardToMultiplicativeIntertwiner_frobenius]
      exact
        padicCompletedLevelPowerSeriesEval_congr_point p n
          (padicCompletedUnitFrobeniusIntegerEquiv_hasEval
            p n u lambda hlambda)
          (padicCompletedStandardPrimitivePointUnitAction_hasEval p n u)
          hpoint H
    _ = padicCompletedMultiplicativePrimitivePointUnitAction p u n := by
      simpa only [lambda, hlambda, H,
        padicCompletedStandardPrimitivePointUnitAction,
        padicCompletedMultiplicativePrimitivePointUnitAction,
        padicCompletedMultiplicativeUnitEndomorphism,
        padicCompletedMultiplicativeScalarEndomorphismValue,
        padicCompletedMultiplicativePrimitivePoint] using
        (padicCompletedStandardToMultiplicativeIntertwiner_eval_endomorphism
          p n lambda hlambda
            (u : (padicLocalField p).valuationSubring))

end LubinTate

end

end
